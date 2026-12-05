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

public import Papers.arxiv_2209_05024.QuboIsing
public import Papers.arxiv_2209_05024.TreeCorrespondence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-Constrained Minimum Spanning Tree (DCMST) QUBO Formulation

Formalizes Section 5.2 of Ivan Carvalho, *"QUBO formulations for NP-Hard spanning tree
problems"* (`arXiv:2209.05024v1`): the DCMST variable layout, degree-counter slack encoding,
four-part Hamiltonian `H_{DCMST}`, exact QUBO matrix representation with `\mathcal{O}(|V|^3)`
off-diagonal interactions, invalid-state penalty lower bound and strict gap under
`\lambda_A > \lambda_B |V| W_{\max}`, exact QUBO ground-state optimality theorem, and a
concrete non-vacuity witness on `CompleteGraph (Fin 3)` with `\Delta = 2`.

## Main declarations

- `DCMSTVar`, `dcmstX`, `dcmstY`, `dcmstZ`, `dcmstVec`, `card_dcmstVar`.
- `dcmstCounter`, `dcmstEdgeCost`, `dcmstHTree`, `dcmstHCst1`, `dcmstHCst2`,
  `dcmstDegreePenalty`, `dcmstHCst3`, `dcmstHamiltonian`.
- `dcmstDegreePenalty_nonneg`, `one_le_dcmstDegreePenalty_of_ne_zero`,
  `degree_le_of_dcmstDegreePenalty_eq_zero`,
  `exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero_iff`.
- `dcmstQuboMatrix`, `dcmstQuboLinear`, `dcmstQuboConst`, `dcmstHamiltonian_eq_quboObj`,
  `card_offDiag_dcmstQuboMatrix_le_of_log2_le`, `card_offDiag_dcmstQuboMatrix_le_of_le_card`.
- `IsDegreeConstrainedSpanningTree`, `dcmstHamiltonian_ge_lambdaA_of_invalid`,
  `dcmstHamiltonian_strict_gap_of_invalid`, `dcmst_qubo_sound_and_optimal`,
  `exists_isQUBOMinSol_dcmst`, `dcmst_qubo_example_fin3`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`):

- Section 5.2.1 (`paper.tex:237-254`): DCMST definition, variable layout `(x, y, z)`,
  degree-counter slack `\mathcal{Z}_i`, and total variable count
  `2|V|^2 + |V|\lfloor \log_2 \Delta \rfloor - (\lfloor \log_2 \Delta \rfloor + 1)`.
- Section 5.2.2 (`paper.tex:256-292`): `H_{Tree}`, `H_{Cst}^{(1)}`, `H_{Cst}^{(2)}`,
  `H_{Cst}^{(3)}`, `H_{DCMST}`, penalty threshold `\lambda_A > \lambda_B |V| W_{\max}`,
  and `\mathcal{O}(|V|^3)` interaction bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators
open PaperLib

section VariablesAndCounter

/-- Variable index type for the DCMST QUBO formulation on vertex type `V` with degree bound
`Δ`, indexing position variables `x_{v, i}`, parent-position variables `y_{v, j}`, and
degree-counter bits `z_{i, b}`. -/
abbrev DCMSTVar (V : Type*) [Fintype V] (Δ : ℕ) : Type _ :=
  (V × Fin (Fintype.card V)) ⊕ (V × Fin (Fintype.card V - 1)) ⊕
    (Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1))

/-- Position-variable projection `x_{v, i}` from a DCMST vector `u`. -/
def dcmstX {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (v : V) (i : Fin (Fintype.card V)) : ℝ :=
  u (.inl (v, i))

/-- Parent-position projection `y_{v, j}` from a DCMST vector `u`. -/
def dcmstY {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (v : V) (j : Fin (Fintype.card V - 1)) : ℝ :=
  u (.inr (.inl (v, j)))

/-- Degree-counter bit projection `z_{i, b}` from a DCMST vector `u`. -/
def dcmstZ {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1)) : ℝ :=
  u (.inr (.inr (i, b)))

/-- Assemble `(x, y, z)` into a single vector on `DCMSTVar V Δ`. -/
def dcmstVec {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) : DCMSTVar V Δ → ℝ
  | .inl (v, i) => x v i
  | .inr (.inl (v, j)) => y v j
  | .inr (.inr (i, b)) => z i b

lemma dcmstX_def {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ) :
    dcmstX u = fun v i ↦ u (.inl (v, i)) := by rfl

@[simp] lemma dcmstX_apply {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (v : V) (i : Fin (Fintype.card V)) : dcmstX u v i = u (.inl (v, i)) := by rfl

lemma dcmstY_def {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ) :
    dcmstY u = fun v j ↦ u (.inr (.inl (v, j))) := by rfl

@[simp] lemma dcmstY_apply {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (v : V) (j : Fin (Fintype.card V - 1)) : dcmstY u v j = u (.inr (.inl (v, j))) := by rfl

lemma dcmstZ_def {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ) :
    dcmstZ u = fun i b ↦ u (.inr (.inr (i, b))) := by rfl

@[simp] lemma dcmstZ_apply {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1)) :
    dcmstZ u i b = u (.inr (.inr (i, b))) := by rfl

@[simp] lemma dcmstVec_inl {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ)
    (v : V) (i : Fin (Fintype.card V)) : dcmstVec x y z (.inl (v, i)) = x v i := by rfl

@[simp] lemma dcmstVec_inr_inl {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ)
    (v : V) (j : Fin (Fintype.card V - 1)) : dcmstVec x y z (.inr (.inl (v, j))) = y v j := by rfl

@[simp] lemma dcmstVec_inr_inr {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1)) :
    dcmstVec x y z (.inr (.inr (i, b))) = z i b := by rfl

@[simp] lemma dcmstX_dcmstVec {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstX (dcmstVec x y z) = x := by rfl

@[simp] lemma dcmstY_dcmstVec {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstY (dcmstVec x y z) = y := by rfl

@[simp] lemma dcmstZ_dcmstVec {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstZ (dcmstVec x y z) = z := by rfl

@[simp] lemma dcmstVec_components {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ) :
    dcmstVec (dcmstX u) (dcmstY u) (dcmstZ u) = u := by
  ext p; rcases p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨i, b⟩ <;> simp

/-- A vector on `DCMSTVar V Δ` is binary iff its `(x, y, z)` blocks are binary matrices. -/
theorem isBinaryVec_iff_dcmst {V : Type*} [Fintype V] {Δ : ℕ} (u : DCMSTVar V Δ → ℝ) :
    UnitCommitment.IsBinaryVec u ↔
      IsBinaryMatrix (dcmstX u) ∧ IsBinaryMatrix (dcmstY u) ∧ IsBinaryMatrix (dcmstZ u) := by
  rw [UnitCommitment.isBinaryVec_iff]
  exact ⟨fun h ↦ ⟨fun v i ↦ h (.inl (v, i)), fun v j ↦ h (.inr (.inl (v, j))),
      fun i b ↦ h (.inr (.inr (i, b)))⟩,
    fun ⟨hx, hy, hz⟩ p ↦ match p with
      | .inl (v, i) => hx v i | .inr (.inl (v, j)) => hy v j | .inr (.inr (i, b)) => hz i b⟩

/-- Characterization of `UnitCommitment.IsBinaryVec` for `dcmstVec x y z`. -/
theorem isBinaryVec_dcmstVec_iff {V : Type*} [Fintype V] {Δ : ℕ}
    (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    UnitCommitment.IsBinaryVec (dcmstVec x y z) ↔
      IsBinaryMatrix x ∧ IsBinaryMatrix y ∧ IsBinaryMatrix z := by
  rw [isBinaryVec_iff_dcmst, dcmstX_dcmstVec, dcmstY_dcmstVec, dcmstZ_dcmstVec]

/-- Exact variable count of the DCMST QUBO formulation on a nonempty finite vertex set:
`2|V|^2 + |V| ⌊log_2 Δ⌋ - (⌊log_2 Δ⌋ + 1)`. -/
theorem card_dcmstVar {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V) (Δ : ℕ) :
    Fintype.card (DCMSTVar V Δ) =
      2 * Fintype.card V ^ 2 + Fintype.card V * Nat.log2 Δ - (Nat.log2 Δ + 1) := by
  simp only [DCMSTVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V ≠ 0)
  rw [hm]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact Nat.eq_sub_of_add_eq (by ring :
    (m + 1) * (m + 1) + ((m + 1) * m + m * (Nat.log2 Δ + 1)) + (Nat.log2 Δ + 1) =
      2 * (m + 1) ^ 2 + (m + 1) * Nat.log2 Δ)

/-- Degree-counter expression `\mathcal{Z}_i` at position `i` using the binary-remainder
encoding with `⌊log_2 Δ⌋ + 1` bits. -/
def dcmstCounter {V : Type*} [Fintype V] (Δ : ℕ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ)
    (i : Fin (Fintype.card V - 1)) : ℝ :=
  boundedBinaryVal Δ (z i)

lemma dcmstCounter_def {V : Type*} [Fintype V] (Δ : ℕ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstCounter Δ z = fun i ↦ boundedBinaryVal Δ (z i) := by rfl

@[simp] lemma dcmstCounter_apply {V : Type*} [Fintype V] (Δ : ℕ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ)
    (i : Fin (Fintype.card V - 1)) : dcmstCounter Δ z i = boundedBinaryVal Δ (z i) := by rfl

/-- On binary bits `z`, the degree counter `dcmstCounter Δ z i` is nonnegative. -/
theorem dcmstCounter_nonneg {V : Type*} [Fintype V] {Δ : ℕ}
    {z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ}
    (hz : IsBinaryMatrix z) (i : Fin (Fintype.card V - 1)) : 0 ≤ dcmstCounter Δ z i :=
  boundedBinaryVal_nonneg ((UnitCommitment.isBinaryVec_iff (z i)).mpr (hz i))

/-- For `1 ≤ Δ` and binary bits `z`, `dcmstCounter Δ z i ≤ Δ`. -/
theorem dcmstCounter_le {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ}
    (hz : IsBinaryMatrix z) (i : Fin (Fintype.card V - 1)) : dcmstCounter Δ z i ≤ (Δ : ℝ) :=
  boundedBinaryVal_le hΔ ((UnitCommitment.isBinaryVec_iff (z i)).mpr (hz i))

end VariablesAndCounter

section Hamiltonian

/-- Directed edge-weight cost term in `H_{Tree}` over edges of `G`. -/
def dcmstEdgeCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (x : V → Fin (Fintype.card V) → ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then W u v * dirEdgeIndicator x y u v else 0

lemma dcmstEdgeCost_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (x : V → Fin (Fintype.card V) → ℝ) (y : V → Fin (Fintype.card V - 1) → ℝ) :
    dcmstEdgeCost G W x y =
      ∑ u : V, ∑ v : V, if G.Adj u v then W u v * dirEdgeIndicator x y u v else 0 := by rfl

/-- Tree cost and non-edge penalty Hamiltonian `H_{Tree}`. -/
def dcmstHTree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (lamA lamB : ℝ) (x : V → Fin (Fintype.card V) → ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  lamB * dcmstEdgeCost G W x y + lamA * nonEdgePenalty G x y

lemma dcmstHTree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (lamA lamB : ℝ) (x : V → Fin (Fintype.card V) → ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ) :
    dcmstHTree G W lamA lamB x y =
      lamB * dcmstEdgeCost G W x y + lamA * nonEdgePenalty G x y := by rfl

/-- Permutation bijection penalty Hamiltonian `H_{Cst}^{(1)}`. -/
def dcmstHCst1 {V : Type*} [Fintype V] (lamA : ℝ) (x : V → Fin (Fintype.card V) → ℝ) : ℝ :=
  lamA * permBijectionPenalty x

lemma dcmstHCst1_def {V : Type*} [Fintype V] (lamA : ℝ) (x : V → Fin (Fintype.card V) → ℝ) :
    dcmstHCst1 lamA x = lamA * permBijectionPenalty x := by rfl

/-- Forward-parent and parent-count penalty Hamiltonian `H_{Cst}^{(2)}`. -/
def dcmstHCst2 {V : Type*} [Fintype V] (lamA : ℝ) (x : V → Fin (Fintype.card V) → ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ) : ℝ :=
  lamA * (forwardParentPenalty x y + parentCountPenaltySpanning x y)

lemma dcmstHCst2_def {V : Type*} [Fintype V] (lamA : ℝ) (x : V → Fin (Fintype.card V) → ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ) :
    dcmstHCst2 lamA x y = lamA * (forwardParentPenalty x y + parentCountPenaltySpanning x y) := by
  rfl

/-- Normalized degree-constraint quadratic penalty `H_{Cst}^{(3)} / \lambda_A`. -/
def dcmstDegreePenalty {V : Type*} [Fintype V] (Δ : ℕ)
    (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card V - 1),
    (dcmstCounter Δ z i - (if 0 < i.1 then 1 else 0) - ∑ v : V, y v i) ^ 2

lemma dcmstDegreePenalty_def {V : Type*} [Fintype V] (Δ : ℕ)
    (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstDegreePenalty Δ y z =
      ∑ i : Fin (Fintype.card V - 1),
        (dcmstCounter Δ z i - (if 0 < i.1 then 1 else 0) - ∑ v : V, y v i) ^ 2 := by rfl

/-- Degree-constraint penalty Hamiltonian `H_{Cst}^{(3)}`. -/
def dcmstHCst3 {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) : ℝ :=
  lamA * dcmstDegreePenalty Δ y z

lemma dcmstHCst3_def {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ)
    (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstHCst3 Δ lamA y z = lamA * dcmstDegreePenalty Δ y z := by rfl

/-- Total DCMST Hamiltonian `H_{DCMST} = H_{Tree} + H_{Cst}^{(1)} + H_{Cst}^{(2)} + H_{Cst}^{(3)}`.
-/
def dcmstHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) : ℝ :=
  dcmstHTree G W lamA lamB (dcmstX u) (dcmstY u) + dcmstHCst1 lamA (dcmstX u) +
    dcmstHCst2 lamA (dcmstX u) (dcmstY u) + dcmstHCst3 Δ lamA (dcmstY u) (dcmstZ u)

lemma dcmstHamiltonian_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    dcmstHamiltonian G W Δ lamA lamB u =
      dcmstHTree G W lamA lamB (dcmstX u) (dcmstY u) + dcmstHCst1 lamA (dcmstX u) +
        dcmstHCst2 lamA (dcmstX u) (dcmstY u) + dcmstHCst3 Δ lamA (dcmstY u) (dcmstZ u) := by rfl

private lemma spanningStructuralPenalty_eq {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    spanningStructuralPenalty x y =
      permBijectionPenalty x + forwardParentPenalty x y + parentCountPenaltySpanning x y := by rfl

/-- Rewrite `dcmstHamiltonian` into objective cost plus `lamA` times the sum of penalties. -/
theorem dcmstHamiltonian_eq_split {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    dcmstHamiltonian G W Δ lamA lamB u =
      lamB * dcmstEdgeCost G W (dcmstX u) (dcmstY u) +
        lamA * (nonEdgePenalty G (dcmstX u) (dcmstY u) +
          spanningStructuralPenalty (dcmstX u) (dcmstY u) +
          dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u)) := by
  rw [dcmstHamiltonian_def, dcmstHTree_def, dcmstHCst1_def, dcmstHCst2_def, dcmstHCst3_def,
    spanningStructuralPenalty_eq]
  ring

/-- `dcmstDegreePenalty` is always nonnegative. -/
theorem dcmstDegreePenalty_nonneg {V : Type*} [Fintype V] (Δ : ℕ)
    (y : V → Fin (Fintype.card V - 1) → ℝ)
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    0 ≤ dcmstDegreePenalty Δ y z := by
  rw [dcmstDegreePenalty_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma exists_int_sum_of_binary_vec {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) : ∃ n : ℤ, (∑ a ∈ s, f a) = n := by
  classical
  refine ⟨((s.filter fun a ↦ f a = 1).card : ℤ), ?_⟩
  rw [Finset.card_filter, Nat.cast_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun a ha ↦ by rcases hf a ha with h | h <;> simp [h]

private lemma exists_int_dcmstCounter {V : Type*} [Fintype V] {Δ : ℕ}
    {z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ}
    (hz : IsBinaryMatrix z) (i : Fin (Fintype.card V - 1)) :
    ∃ n : ℤ, dcmstCounter Δ z i = (n : ℝ) := by
  rw [dcmstCounter_apply, boundedBinaryVal_def]
  have hterm : ∀ b : Fin (Nat.log2 Δ + 1),
      ∃ n : ℤ, (boundedBinaryWeight Δ b : ℝ) * z i b = (n : ℝ) := fun b ↦ by
    rcases hz i b with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨(boundedBinaryWeight Δ b : ℤ), by simp [h1]⟩
  choose f hf using hterm
  exact ⟨∑ b : Fin (Nat.log2 Δ + 1), f b, by simp [hf]⟩

/-- Integer quantization lower bound: if `(y, z)` are binary matrices and
`dcmstDegreePenalty Δ y z ≠ 0`, then `1 ≤ dcmstDegreePenalty Δ y z`. -/
theorem one_le_dcmstDegreePenalty_of_ne_zero {V : Type*} [Fintype V] {Δ : ℕ}
    {y : V → Fin (Fintype.card V - 1) → ℝ}
    {z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ}
    (hy : IsBinaryMatrix y) (hz : IsBinaryMatrix z) (hne : dcmstDegreePenalty Δ y z ≠ 0) :
    1 ≤ dcmstDegreePenalty Δ y z := by
  have hint : ∃ n : ℤ, dcmstDegreePenalty Δ y z = (n : ℝ) := by
    rw [dcmstDegreePenalty_def]
    have hterm : ∀ i : Fin (Fintype.card V - 1),
        ∃ n : ℤ, (dcmstCounter Δ z i - (if 0 < i.1 then 1 else 0) - ∑ v : V, y v i) ^ 2 =
          (n : ℝ) := fun i ↦ by
      rcases exists_int_dcmstCounter hz i with ⟨n₁, hn₁⟩
      rcases exists_int_sum_of_binary_vec Finset.univ (fun v ↦ y v i) (fun v _ ↦ hy v i) with
        ⟨n₂, hn₂⟩
      let c : ℤ := if 0 < i.1 then 1 else 0
      refine ⟨(n₁ - c - n₂) * (n₁ - c - n₂), ?_⟩
      have hc : (if 0 < i.1 then (1 : ℝ) else 0) = (c : ℝ) := by dsimp [c]; split_ifs <;> simp
      rw [hn₁, hn₂, hc]; push_cast; ring
    choose f hf using hterm
    exact ⟨∑ i : Fin (Fintype.card V - 1), f i,
      by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ hf i⟩
  have hnonneg := dcmstDegreePenalty_nonneg Δ y z
  rcases hint with ⟨n, hn⟩
  rw [hn] at hnonneg hne ⊢
  exact_mod_cast (lt_of_le_of_ne (by exact_mod_cast hnonneg) (by exact_mod_cast hne.symm) :
    (0 : ℤ) < n)

/-- On a valid spanning-tree witness `w`, `dcmstDegreePenalty Δ (ordParY w) z = 0` iff each
counter `dcmstCounter Δ z i` equals the tree degree of `w.ord i` for `i < |V| - 1`. -/
theorem dcmstDegreePenalty_witness_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}
    (w : RootedTreeOrdering V (Fintype.card V)) [DecidableRel (orderingTree w).Adj]
    (z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ) :
    dcmstDegreePenalty Δ (ordParY w) z = 0 ↔
      ∀ i : Fin (Fintype.card V - 1),
        dcmstCounter Δ z i = ((orderingTree w).degree (w.ord ⟨i.1, by omega⟩) : ℝ) := by
  rw [dcmstDegreePenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall_congr' fun i ↦ ?_
  have hdeg := degree_orderingTree_pos w ⟨i.1, by omega⟩
  have hsub : (∑ v : V, if h : i.1 < Fintype.card V - 1 then ordParY w v ⟨i.1, h⟩ else 0) =
      ∑ v : V, ordParY w v i := Finset.sum_congr rfl fun v _ ↦ by simp [i.2]
  rw [hsub] at hdeg
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- If `1 ≤ Δ`, `z` is binary, and `dcmstDegreePenalty Δ (ordParY w) z = 0`, then every vertex
of `orderingTree w` has degree at most `Δ`. -/
theorem degree_le_of_dcmstDegreePenalty_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (w : RootedTreeOrdering V (Fintype.card V))
    [DecidableRel (orderingTree w).Adj]
    {z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ}
    (hz : IsBinaryMatrix z) (hpen : dcmstDegreePenalty Δ (ordParY w) z = 0) :
    ∀ v : V, (orderingTree w).degree v ≤ Δ := by
  have hmatch := (dcmstDegreePenalty_witness_eq_zero_iff w z).mp hpen
  have hbij : Function.Bijective w.ord :=
    (Fintype.bijective_iff_injective_and_card w.ord).mpr ⟨w.ord.injective, by simp⟩
  intro v
  rcases hbij.surjective v with ⟨j, rfl⟩
  by_cases hj : j.1 < Fintype.card V - 1
  · let i : Fin (Fintype.card V - 1) := ⟨j.1, hj⟩
    have heq : ((orderingTree w).degree (w.ord j) : ℝ) = dcmstCounter Δ z i := by
      simpa [i] using (hmatch i).symm
    exact_mod_cast (heq ▸ dcmstCounter_le hΔ hz i)
  · rcases eq_or_lt_of_le (Nat.one_le_of_lt j.2) with h1 | h2
    · have hj0 : j.1 = 0 := by omega
      have hdeg0 : (orderingTree w).degree (w.ord j) = 0 := by
        exact_mod_cast (by simpa [hj0, h1] using degree_orderingTree_pos w j :
          ((orderingTree w).degree (w.ord j) : ℝ) = 0)
      omega
    · have hj_last : j = ⟨Fintype.card V - 1, by omega⟩ := by ext; dsimp; omega
      have hleaf : (orderingTree w).IsLeaf (w.ord j) := by
        simpa [hj_last] using isLeaf_orderingTree_last h2 w
      have hdeg1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp hleaf
      omega

/-- If every vertex of `orderingTree w` has degree at most `Δ` (`1 ≤ Δ`), there exists a
binary counter matrix `z` annihilating `dcmstDegreePenalty Δ (ordParY w) z`. -/
theorem exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (w : RootedTreeOrdering V (Fintype.card V))
    [DecidableRel (orderingTree w).Adj] (hdeg : ∀ v : V, (orderingTree w).degree v ≤ Δ) :
    ∃ z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ,
      IsBinaryMatrix z ∧ dcmstDegreePenalty Δ (ordParY w) z = 0 := by
  choose z hz_bin hz_val using fun i : Fin (Fintype.card V - 1) ↦
    exists_isBinaryVec_boundedBinaryVal_eq hΔ (hdeg (w.ord ⟨i.1, by omega⟩))
  exact ⟨z, fun i b ↦ (UnitCommitment.isBinaryVec_iff (z i)).mp (hz_bin i) b,
    (dcmstDegreePenalty_witness_eq_zero_iff w z).mpr hz_val⟩

/-- Exact degree characterization for `1 ≤ Δ`: `dcmstDegreePenalty Δ (ordParY w) z = 0` is
satisfiable by binary bits `z` iff every vertex of `orderingTree w` has degree `≤ Δ`. -/
theorem exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero_iff {V : Type*} [Fintype V]
    [DecidableEq V] {Δ : ℕ} (hΔ : 1 ≤ Δ) (w : RootedTreeOrdering V (Fintype.card V))
    [DecidableRel (orderingTree w).Adj] :
    (∃ z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ,
      IsBinaryMatrix z ∧ dcmstDegreePenalty Δ (ordParY w) z = 0) ↔
      ∀ v : V, (orderingTree w).degree v ≤ Δ :=
  ⟨fun ⟨_, hz, hpen⟩ ↦ degree_le_of_dcmstDegreePenalty_eq_zero hΔ w hz hpen,
    exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero hΔ w⟩

end Hamiltonian

section QuboRepresentation

/-- Canonical QUBO matrix `A` for `dcmstHamiltonian`. -/
def dcmstQuboMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) :
    Matrix (DCMSTVar V Δ) (DCMSTVar V Δ) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | .inl (v₁, i₁), .inl (v₂, i₂) =>
      (if v₁ = v₂ then lamA else 0) + (if i₁ = i₂ then lamA else 0) +
        (if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then lamA else 0)
    | .inl (u, i), .inr (.inl (v, j)) =>
      (if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) +
        (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
        (if u = v ∧ i.1 = 0 then 2 * lamA else 0)
    | .inr (.inl (v₁, j₁)), .inr (.inl (v₂, j₂)) =>
      (if v₁ = v₂ then lamA else 0) + (if j₁ = j₂ then lamA else 0)
    | .inr (.inl (_, j)), .inr (.inr (i, b)) =>
      if j = i then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0
    | .inr (.inr (i₁, b₁)), .inr (.inr (i₂, b₂)) =>
      if i₁ = i₂ then
        lamA * (boundedBinaryWeight Δ b₁ : ℝ) * (boundedBinaryWeight Δ b₂ : ℝ)
      else 0
    | _, _ => 0

/-- Canonical linear QUBO coefficient vector `b` for `dcmstHamiltonian`. -/
def dcmstQuboLinear {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ) : DCMSTVar V Δ → ℝ
  | .inl (_, i) => -(4 * lamA) - (if i.1 = 0 then 2 * lamA else 0)
  | .inr (.inl (_, j)) => -(2 * lamA) + (if 0 < j.1 then 2 * lamA else 0)
  | .inr (.inr (i, b)) =>
    if 0 < i.1 then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0

/-- Canonical constant offset `c` for `dcmstHamiltonian`. -/
def dcmstQuboConst {V : Type*} [Fintype V] (lamA : ℝ) : ℝ :=
  lamA * (3 * (Fintype.card V : ℝ) + ∑ i : Fin (Fintype.card V - 1), if 0 < i.1 then 1 else 0)

lemma dcmstQuboConst_def {V : Type*} [Fintype V] (lamA : ℝ) :
    dcmstQuboConst (V := V) lamA =
      lamA * (3 * (Fintype.card V : ℝ) +
        ∑ i : Fin (Fintype.card V - 1), if 0 < i.1 then 1 else 0) := by rfl

@[simp] lemma dcmstQuboMatrix_inl_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (v₁ v₂ : V) (i₁ i₂ : Fin (Fintype.card V)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inl (v₁, i₁)) (.inl (v₂, i₂)) =
      (if v₁ = v₂ then lamA else 0) + (if i₁ = i₂ then lamA else 0) +
        (if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then lamA else 0) := by rfl

@[simp] lemma dcmstQuboMatrix_inl_inr_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (u v : V) (i : Fin (Fintype.card V)) (j : Fin (Fintype.card V - 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inl (u, i)) (.inr (.inl (v, j))) =
      (if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) +
        (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
        (if u = v ∧ i.1 = 0 then 2 * lamA else 0) := by rfl

@[simp] lemma dcmstQuboMatrix_inl_inr_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (u : V) (i : Fin (Fintype.card V)) (k : Fin (Fintype.card V - 1))
    (b : Fin (Nat.log2 Δ + 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inl (u, i)) (.inr (.inr (k, b))) = 0 := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inl_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (v u : V) (j : Fin (Fintype.card V - 1)) (i : Fin (Fintype.card V)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl (v, j))) (.inl (u, i)) = 0 := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inl_inr_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (v₁ v₂ : V) (j₁ j₂ : Fin (Fintype.card V - 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl (v₁, j₁))) (.inr (.inl (v₂, j₂))) =
      (if v₁ = v₂ then lamA else 0) + (if j₁ = j₂ then lamA else 0) := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inl_inr_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (v : V) (j i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl (v, j))) (.inr (.inr (i, b))) =
      if j = i then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0 := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inr_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1))
    (u : V) (k : Fin (Fintype.card V)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr (i, b))) (.inl (u, k)) = 0 := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inr_inr_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1))
    (v : V) (j : Fin (Fintype.card V - 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr (i, b))) (.inr (.inl (v, j))) = 0 := by rfl

@[simp] lemma dcmstQuboMatrix_inr_inr_inr_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (i₁ i₂ : Fin (Fintype.card V - 1)) (b₁ b₂ : Fin (Nat.log2 Δ + 1)) :
    dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr (i₁, b₁))) (.inr (.inr (i₂, b₂))) =
      if i₁ = i₂ then lamA * (boundedBinaryWeight Δ b₁ : ℝ) * (boundedBinaryWeight Δ b₂ : ℝ)
      else 0 := by rfl

@[simp] lemma dcmstQuboLinear_inl {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ)
    (v : V) (i : Fin (Fintype.card V)) :
    dcmstQuboLinear Δ lamA (.inl (v, i)) =
      -(4 * lamA) - (if i.1 = 0 then 2 * lamA else 0) := by rfl

@[simp] lemma dcmstQuboLinear_inr_inl {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ)
    (v : V) (j : Fin (Fintype.card V - 1)) :
    dcmstQuboLinear Δ lamA (.inr (.inl (v, j))) =
      -(2 * lamA) + (if 0 < j.1 then 2 * lamA else 0) := by rfl

@[simp] lemma dcmstQuboLinear_inr_inr {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ)
    (i : Fin (Fintype.card V - 1)) (b : Fin (Nat.log2 Δ + 1)) :
    dcmstQuboLinear Δ lamA (.inr (.inr (i, b))) =
      if 0 < i.1 then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0 := by rfl

private lemma dirEdgeIndicator_eq {V : Type*} {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) (u v : V) :
    dirEdgeIndicator x y u v = ∑ j : Fin (k - 1), x u ⟨j.1, by omega⟩ * y v j := by rfl

private lemma nonEdgePenalty_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    nonEdgePenalty G x y = ∑ u, ∑ v, if ¬G.Adj u v then dirEdgeIndicator x y u v else 0 := by rfl

private lemma permBijectionPenalty_eq {V : Type*} [Fintype V] {k : ℕ} (x : V → Fin k → ℝ) :
    permBijectionPenalty x =
      (∑ v, (1 - ∑ i : Fin k, x v i) ^ 2) + ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 := by rfl

private lemma forwardParentPenalty_eq {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    forwardParentPenalty x y = ∑ u : V, ∑ i : Fin k,
      if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 := by rfl

private lemma parentCountPenaltySpanning_eq {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    parentCountPenaltySpanning x y =
      ∑ v : V, (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 := by
  rfl

private lemma sum_if_eq_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (c : ℝ) (f : α → β → ℝ) :
    (∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, if a₁ = a₂ then c * f a₁ b₁ * f a₂ b₂ else 0) =
      c * ∑ a : α, (∑ b : β, f a b) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have hinner : ∀ b₁ : β, (∑ a₂ : α, ∑ b₂ : β, if a₁ = a₂ then c * f a₁ b₁ * f a₂ b₂ else 0) =
      c * f a₁ b₁ * ∑ b₂ : β, f a₁ b₂ := fun b₁ ↦ by
    rw [Finset.sum_eq_single a₁]
    · simp [Finset.mul_sum, mul_assoc]
    · intro a₂ _ ha₂; simp [ha₂.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, sq]; ring

private lemma sum_if_eq_sq_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (c : ℝ) (f : α → β → ℝ) :
    (∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, if b₁ = b₂ then c * f a₁ b₁ * f a₂ b₂ else 0) =
      c * ∑ b : β, (∑ a : α, f a b) ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun a₂ b₂ ↦ if _ = b₂ then c * f _ _ * f a₂ b₂ else 0)]
  exact sum_if_eq_sq c fun b a ↦ f a b

private lemma sum_fin_eq_zero_ite {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.1 = 0 then f i else 0) = if h : 0 < n then f ⟨0, h⟩ else 0 := by
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    exact Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hi)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)
  · have hf : Fin n → False := fun i ↦ hn (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)
    simp only [hn, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ (hf i).elim

private lemma sum_one_sub_sq {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a : α, (1 - f a) ^ 2) = (Fintype.card α : ℝ) - 2 * (∑ a : α, f a) + ∑ a : α, f a ^ 2 := by
  simp only [(fun _ ↦ by ring : ∀ a : α, (1 - f a) ^ 2 = 1 - 2 * f a + f a ^ 2),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]

private lemma sum_sub_sub_sq {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    (∑ i : ι, (a i - b i - c i) ^ 2) =
      (∑ i : ι, a i ^ 2) + (∑ i : ι, b i ^ 2) + (∑ i : ι, c i ^ 2) -
        2 * (∑ i : ι, b i * a i) - 2 * (∑ i : ι, c i * a i) + 2 * (∑ i : ι, b i * c i) := by
  simp only [(fun _ ↦ by ring : ∀ i : ι, (a i - b i - c i) ^ 2 =
      a i ^ 2 + b i ^ 2 + c i ^ 2 - 2 * (b i * a i) - 2 * (c i * a i) + 2 * (b i * c i)),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma qubo_block_xx {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : V × Fin (Fintype.card V), ∑ q : V × Fin (Fintype.card V),
        dcmstQuboMatrix G W Δ lamA lamB (.inl p) (.inl q) * u (.inl p) * u (.inl q)) =
      lamA * (∑ v : V, (∑ i : Fin (Fintype.card V), dcmstX u v i) ^ 2) +
        lamA * (∑ i : Fin (Fintype.card V), (∑ v : V, dcmstX u v i) ^ 2) +
        lamA * ∑ v : V, (if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0) ^ 2 := by
  simp_rw [Fintype.sum_prod_type, dcmstQuboMatrix_inl_inl, dcmstX_apply]
  have hterm : ∀ v₁ i₁ v₂ i₂,
      ((if v₁ = v₂ then lamA else 0) + (if i₁ = i₂ then lamA else 0) +
        (if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then lamA else 0)) *
          u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) =
        (if v₁ = v₂ then lamA * u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) else 0) +
          (if i₁ = i₂ then lamA * u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) else 0) +
          (if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then
            lamA * u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) else 0) :=
    fun _ _ _ _ ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 := sum_if_eq_sq lamA fun v i ↦ u (.inl (v, i))
  have h2 := sum_if_eq_sq_swap lamA fun v i ↦ u (.inl (v, i))
  have h3 : (∑ v₁ : V, ∑ i₁ : Fin (Fintype.card V), ∑ v₂ : V, ∑ i₂ : Fin (Fintype.card V),
      if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then lamA * u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) else 0) =
      lamA * ∑ v : V, (if h : 0 < Fintype.card V then u (.inl (v, ⟨0, h⟩)) else 0) ^ 2 := by
    have hstep : ∀ v₁ i₁, (∑ v₂ : V, ∑ i₂ : Fin (Fintype.card V),
        if v₁ = v₂ ∧ i₁.1 = 0 ∧ i₂.1 = 0 then lamA * u (.inl (v₁, i₁)) * u (.inl (v₂, i₂)) else 0) =
        if i₁.1 = 0 then ∑ i₂ : Fin (Fintype.card V),
          if i₂.1 = 0 then lamA * u (.inl (v₁, i₁)) * u (.inl (v₁, i₂)) else 0 else 0 :=
      fun v₁ i₁ ↦ by
        by_cases hi₁ : i₁.1 = 0
        · rw [Finset.sum_eq_single v₁]
          · simp [hi₁]
          · intro v₂ _ hv₂; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hv₂.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hi₁]
    simp_rw [hstep, sum_fin_eq_zero_ite]
    by_cases hV : 0 < Fintype.card V <;> simp [hV, Finset.mul_sum, sq, mul_assoc]
  rw [h1, h2, h3]

private lemma qubo_block_xy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : V × Fin (Fintype.card V), ∑ q : V × Fin (Fintype.card V - 1),
        dcmstQuboMatrix G W Δ lamA lamB (.inl p) (.inr (.inl q)) *
          u (.inl p) * u (.inr (.inl q))) =
      dcmstHTree G W lamA lamB (dcmstX u) (dcmstY u) +
        lamA * forwardParentPenalty (dcmstX u) (dcmstY u) +
        2 * lamA * ∑ v : V, (if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0) *
          ∑ j : Fin (Fintype.card V - 1), dcmstY u v j := by
  simp_rw [Fintype.sum_prod_type, dcmstQuboMatrix_inl_inr_inl]
  have hterm : ∀ u₀ i v j,
      ((if i.1 = j.1 then (if G.Adj u₀ v then lamB * W u₀ v else lamA) else 0) +
        (if u₀ = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
        (if u₀ = v ∧ i.1 = 0 then 2 * lamA else 0)) *
          u (.inl (u₀, i)) * u (.inr (.inl (v, j))) =
        (if i.1 = j.1 then (if G.Adj u₀ v then lamB * W u₀ v else lamA) *
          u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) +
          (if u₀ = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then
            lamA * u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) +
          (if u₀ = v ∧ i.1 = 0 then
            2 * lamA * u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) :=
    fun _ _ _ _ ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ u₀ : V, ∑ i : Fin (Fintype.card V), ∑ v : V, ∑ j : Fin (Fintype.card V - 1),
      if i.1 = j.1 then
        (if G.Adj u₀ v then lamB * W u₀ v else lamA) * u (.inl (u₀, i)) * u (.inr (.inl (v, j)))
      else 0) = dcmstHTree G W lamA lamB (dcmstX u) (dcmstY u) := by
    rw [dcmstHTree_def, dcmstEdgeCost_def, nonEdgePenalty_eq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsplit : ∀ v : V,
        (lamB * (if G.Adj u₀ v then W u₀ v * dirEdgeIndicator (dcmstX u) (dcmstY u) u₀ v else 0) +
          lamA * (if ¬G.Adj u₀ v then dirEdgeIndicator (dcmstX u) (dcmstY u) u₀ v else 0)) =
          ∑ j : Fin (Fintype.card V - 1),
            (if G.Adj u₀ v then lamB * W u₀ v else lamA) *
              u (.inl (u₀, ⟨j.1, by omega⟩)) * u (.inr (.inl (v, j))) := by
      intro v; rw [dirEdgeIndicator_eq]; simp_rw [dcmstX_apply, dcmstY_apply]
      by_cases hadj : G.Adj u₀ v <;>
        simp only [hadj, ↓reduceIte, not_true_eq_false, not_false_eq_true, mul_zero,
          add_zero, zero_add, Finset.mul_sum] <;>
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (∑ u₀ : V, ∑ i : Fin (Fintype.card V), ∑ v : V, ∑ j : Fin (Fintype.card V - 1),
      if u₀ = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then
        lamA * u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) =
      lamA * forwardParentPenalty (dcmstX u) (dcmstY u) := by
    rw [forwardParentPenalty_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single u₀]
    · by_cases hi : 1 ≤ i.1
      · simp only [hi, ↓reduceIte, dcmstX_apply, dcmstY_apply, Finset.mul_sum, true_and]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      · simp [hi]
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hv.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h3 : (∑ u₀ : V, ∑ i : Fin (Fintype.card V), ∑ v : V, ∑ j : Fin (Fintype.card V - 1),
      if u₀ = v ∧ i.1 = 0 then 2 * lamA * u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) =
      2 * lamA * ∑ v : V, (if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0) *
        ∑ j : Fin (Fintype.card V - 1), dcmstY u v j := by
    have hstep : ∀ u₀ i, (∑ v : V, ∑ j : Fin (Fintype.card V - 1),
        if u₀ = v ∧ i.1 = 0 then 2 * lamA * u (.inl (u₀, i)) * u (.inr (.inl (v, j))) else 0) =
        if i.1 = 0 then
          2 * lamA * u (.inl (u₀, i)) * ∑ j : Fin (Fintype.card V - 1), u (.inr (.inl (u₀, j)))
        else 0 := fun u₀ i ↦ by
      by_cases hi : i.1 = 0
      · rw [Finset.sum_eq_single u₀]
        · simp [hi, Finset.mul_sum, mul_assoc]
        · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hv.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hi]
    simp_rw [hstep, sum_fin_eq_zero_ite]
    by_cases hV : 0 < Fintype.card V <;> simp [hV, Finset.mul_sum, mul_assoc]
  rw [h1, h2, h3]

private lemma qubo_block_yy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : V × Fin (Fintype.card V - 1), ∑ q : V × Fin (Fintype.card V - 1),
        dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl p)) (.inr (.inl q)) *
          u (.inr (.inl p)) * u (.inr (.inl q))) =
      lamA * (∑ v : V, (∑ j : Fin (Fintype.card V - 1), dcmstY u v j) ^ 2) +
        lamA * (∑ j : Fin (Fintype.card V - 1), (∑ v : V, dcmstY u v j) ^ 2) := by
  simp_rw [Fintype.sum_prod_type, dcmstQuboMatrix_inr_inl_inr_inl, dcmstY_apply]
  have hterm : ∀ v₁ j₁ v₂ j₂,
      ((if v₁ = v₂ then lamA else 0) + (if j₁ = j₂ then lamA else 0)) *
          u (.inr (.inl (v₁, j₁))) * u (.inr (.inl (v₂, j₂))) =
        (if v₁ = v₂ then lamA * u (.inr (.inl (v₁, j₁))) * u (.inr (.inl (v₂, j₂))) else 0) +
          (if j₁ = j₂ then lamA * u (.inr (.inl (v₁, j₁))) * u (.inr (.inl (v₂, j₂))) else 0) :=
    fun _ _ _ _ ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_if_eq_sq lamA fun v j ↦ u (.inr (.inl (v, j))),
    sum_if_eq_sq_swap lamA fun v j ↦ u (.inr (.inl (v, j)))]

private lemma qubo_block_yz {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : V × Fin (Fintype.card V - 1), ∑ q : Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1),
        dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl p)) (.inr (.inr q)) *
          u (.inr (.inl p)) * u (.inr (.inr q))) =
      -2 * lamA * ∑ i : Fin (Fintype.card V - 1),
        (∑ v : V, dcmstY u v i) * dcmstCounter Δ (dcmstZ u) i := by
  simp_rw [Fintype.sum_prod_type, dcmstQuboMatrix_inr_inl_inr_inr, dcmstY_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ v : V,
      (∑ i' : Fin (Fintype.card V - 1), ∑ b : Fin (Nat.log2 Δ + 1),
        (if i = i' then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0) *
          u (.inr (.inl (v, i))) * u (.inr (.inr (i', b)))) =
        -2 * lamA * u (.inr (.inl (v, i))) * dcmstCounter Δ (dcmstZ u) i := by
    intro v
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, dcmstCounter_apply, boundedBinaryVal_def, dcmstZ_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner, ← Finset.sum_mul]
  rw [← Finset.mul_sum, mul_assoc]

private lemma qubo_block_zz {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1),
        ∑ q : Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1),
        dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr p)) (.inr (.inr q)) *
          u (.inr (.inr p)) * u (.inr (.inr q))) =
      lamA * ∑ i : Fin (Fintype.card V - 1), dcmstCounter Δ (dcmstZ u) i ^ 2 := by
  simp_rw [Fintype.sum_prod_type, dcmstQuboMatrix_inr_inr_inr_inr]
  have hcongr : ∀ i₁ b₁ i₂ b₂,
      (if i₁ = i₂ then lamA * (boundedBinaryWeight Δ b₁ : ℝ) * (boundedBinaryWeight Δ b₂ : ℝ)
        else 0) * u (.inr (.inr (i₁, b₁))) * u (.inr (.inr (i₂, b₂))) =
        if i₁ = i₂ then lamA * ((boundedBinaryWeight Δ b₁ : ℝ) * u (.inr (.inr (i₁, b₁)))) *
          ((boundedBinaryWeight Δ b₂ : ℝ) * u (.inr (.inr (i₂, b₂)))) else 0 :=
    fun _ _ _ _ ↦ by split_ifs <;> ring
  simp_rw [hcongr]
  rw [sum_if_eq_sq lamA fun i b ↦ (boundedBinaryWeight Δ b : ℝ) * u (.inr (.inr (i, b)))]
  simp [dcmstCounter_apply, boundedBinaryVal_def, dcmstZ_apply]

private lemma qubo_linear_eq {V : Type*} [Fintype V] (Δ : ℕ) (lamA : ℝ) (u : DCMSTVar V Δ → ℝ) :
    (∑ p : DCMSTVar V Δ, dcmstQuboLinear Δ lamA p * u p) =
      (-4 * lamA * ∑ v : V, ∑ i : Fin (Fintype.card V), dcmstX u v i) -
        2 * lamA * ∑ v : V, (if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0) -
        2 * lamA * ∑ v : V, ∑ j : Fin (Fintype.card V - 1), dcmstY u v j +
        2 * lamA * ∑ i : Fin (Fintype.card V - 1),
          (if 0 < i.1 then (1 : ℝ) else 0) * ∑ v : V, dcmstY u v i -
        2 * lamA * ∑ i : Fin (Fintype.card V - 1),
          (if 0 < i.1 then (1 : ℝ) else 0) * dcmstCounter Δ (dcmstZ u) i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type, dcmstQuboLinear_inl, dcmstQuboLinear_inr_inl,
    dcmstQuboLinear_inr_inr]
  have hx_lin :
      (∑ v : V, ∑ i : Fin (Fintype.card V),
        (-(4 * lamA) - if i.1 = 0 then 2 * lamA else 0) * u (.inl (v, i))) =
        (-4 * lamA * ∑ v : V, ∑ i : Fin (Fintype.card V), dcmstX u v i) -
          2 * lamA * ∑ v : V, (if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0) := by
    have ht : ∀ v i, (-(4 * lamA) - if i.1 = 0 then 2 * lamA else 0) * u (.inl (v, i)) =
        (-4 * lamA) * u (.inl (v, i)) - (if i.1 = 0 then 2 * lamA * u (.inl (v, i)) else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, dcmstX_apply, sum_fin_eq_zero_ite]
    congr 1
    by_cases hV : 0 < Fintype.card V <;> simp [hV, Finset.mul_sum]
  have hy_lin :
      (∑ v : V, ∑ j : Fin (Fintype.card V - 1),
        (-(2 * lamA) + if 0 < j.1 then 2 * lamA else 0) * u (.inr (.inl (v, j)))) =
        -(2 * lamA * ∑ v : V, ∑ j : Fin (Fintype.card V - 1), dcmstY u v j) +
          2 * lamA * ∑ i : Fin (Fintype.card V - 1),
            (if 0 < i.1 then (1 : ℝ) else 0) * ∑ v : V, dcmstY u v i := by
    have ht : ∀ v j, (-(2 * lamA) + if 0 < j.1 then 2 * lamA else 0) * u (.inr (.inl (v, j))) =
        (-(2 * lamA) * u (.inr (.inl (v, j)))) +
          (if 0 < j.1 then 2 * lamA * u (.inr (.inl (v, j))) else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, dcmstY_apply]
    congr 1
    · simp [Finset.mul_sum]
    · rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [Finset.mul_sum]
  have hz_lin :
      (∑ i : Fin (Fintype.card V - 1), ∑ b : Fin (Nat.log2 Δ + 1),
        (if 0 < i.1 then -2 * lamA * (boundedBinaryWeight Δ b : ℝ) else 0) *
          u (.inr (.inr (i, b)))) =
        -(2 * lamA * ∑ i : Fin (Fintype.card V - 1),
          (if 0 < i.1 then (1 : ℝ) else 0) * dcmstCounter Δ (dcmstZ u) i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dcmstCounter_apply, boundedBinaryVal_def]
    split_ifs
    · simp_rw [dcmstZ_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp
  rw [hx_lin, hy_lin, hz_lin]; ring

/-- The DCMST Hamiltonian equals `Optimization.Qubo.quboObj` for `dcmstQuboMatrix`,
`dcmstQuboLinear`, and `dcmstQuboConst` on all real vectors `u : DCMSTVar V Δ → ℝ`. -/
theorem dcmstHamiltonian_eq_quboObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ)
    (u : DCMSTVar V Δ → ℝ) :
    dcmstHamiltonian G W Δ lamA lamB u =
      Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  have hquad :
      (∑ p : DCMSTVar V Δ, ∑ q : DCMSTVar V Δ,
        dcmstQuboMatrix G W Δ lamA lamB p q * u p * u q) =
        (∑ p, ∑ q, dcmstQuboMatrix G W Δ lamA lamB (.inl p) (.inl q) *
          u (.inl p) * u (.inl q)) +
        (∑ p, ∑ q, dcmstQuboMatrix G W Δ lamA lamB (.inl p) (.inr (.inl q)) *
          u (.inl p) * u (.inr (.inl q))) +
        (∑ p, ∑ q, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl p)) (.inr (.inl q)) *
          u (.inr (.inl p)) * u (.inr (.inl q))) +
        (∑ p, ∑ q, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl p)) (.inr (.inr q)) *
          u (.inr (.inl p)) * u (.inr (.inr q))) +
        (∑ p, ∑ q, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr p)) (.inr (.inr q)) *
          u (.inr (.inr p)) * u (.inr (.inr q))) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hz1 : (∑ x, ∑ y, dcmstQuboMatrix G W Δ lamA lamB (.inl x) (.inr (.inr y)) *
        u (.inl x) * u (.inr (.inr y))) = 0 :=
      Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ by simp
    have hz2 : (∑ x, ∑ y, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inl x)) (.inl y) *
        u (.inr (.inl x)) * u (.inl y)) = 0 :=
      Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ by simp
    have hz3 : (∑ x, ∑ y, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr x)) (.inl y) *
        u (.inr (.inr x)) * u (.inl y)) = 0 :=
      Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ by simp
    have hz4 : (∑ x, ∑ y, dcmstQuboMatrix G W Δ lamA lamB (.inr (.inr x)) (.inr (.inl y)) *
        u (.inr (.inr x)) * u (.inr (.inl y))) = 0 :=
      Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ Finset.sum_eq_zero fun ⟨_, _⟩ _ ↦ by simp
    rw [hz1, hz2, hz3, hz4]; ring
  rw [hquad, qubo_block_xx, qubo_block_xy, qubo_block_yy, qubo_block_yz, qubo_block_zz,
    qubo_linear_eq, dcmstQuboConst_def, dcmstHamiltonian_def, dcmstHCst1_def, dcmstHCst2_def,
    dcmstHCst3_def, permBijectionPenalty_eq, parentCountPenaltySpanning_eq, dcmstDegreePenalty_def]
  have hpb1 := sum_one_sub_sq fun v ↦ ∑ i : Fin (Fintype.card V), dcmstX u v i
  have hpb2 := sum_one_sub_sq fun i ↦ ∑ v : V, dcmstX u v i
  rw [Fintype.card_fin, Finset.sum_comm (f := fun i v ↦ dcmstX u v i)] at hpb2
  have hpc := sum_sub_sub_sq (fun _ : V ↦ (1 : ℝ))
    (fun v ↦ if h : 0 < Fintype.card V then dcmstX u v ⟨0, h⟩ else 0)
    (fun v ↦ ∑ j : Fin (Fintype.card V - 1), dcmstY u v j)
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpc
  have hdeg := sum_sub_sub_sq (dcmstCounter Δ (dcmstZ u))
    (fun i : Fin (Fintype.card V - 1) ↦ if 0 < i.1 then (1 : ℝ) else 0)
    (fun i ↦ ∑ v : V, dcmstY u v i)
  have hsq1 : (∑ i : Fin (Fintype.card V - 1), (if 0 < i.1 then (1 : ℝ) else 0) ^ 2) =
      ∑ i : Fin (Fintype.card V - 1), if 0 < i.1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
  rw [hsq1] at hdeg
  rw [hpb1, hpb2, hpc, hdeg]; ring

private abbrev DCMSTSupportIdx (V : Type*) [Fintype V] (Δ : ℕ) : Type _ :=
  ((V × Fin (Fintype.card V) × Fin (Fintype.card V)) ⊕ (Fin (Fintype.card V) × V × V)) ⊕
    ((V × V × Fin (Fintype.card V - 1)) ⊕
      (V × Fin (Fintype.card V) × Fin (Fintype.card V - 1))) ⊕
    ((V × Fin (Fintype.card V - 1) × Fin (Fintype.card V - 1)) ⊕
      (Fin (Fintype.card V - 1) × V × V)) ⊕
    (V × Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1)) ⊕
    (Fin (Fintype.card V - 1) × Fin (Nat.log2 Δ + 1) × Fin (Nat.log2 Δ + 1))

private def dcmstSupportMap {V : Type*} [Fintype V] (Δ : ℕ) :
    DCMSTSupportIdx V Δ → DCMSTVar V Δ × DCMSTVar V Δ
  | .inl (.inl (v, i₁, i₂)) => (.inl (v, i₁), .inl (v, i₂))
  | .inl (.inr (i, v₁, v₂)) => (.inl (v₁, i), .inl (v₂, i))
  | .inr (.inl (.inl (u, v, j))) => (.inl (u, ⟨j.1, by omega⟩), .inr (.inl (v, j)))
  | .inr (.inl (.inr (u, i, j))) => (.inl (u, i), .inr (.inl (u, j)))
  | .inr (.inr (.inl (.inl (v, j₁, j₂)))) => (.inr (.inl (v, j₁)), .inr (.inl (v, j₂)))
  | .inr (.inr (.inl (.inr (j, v₁, v₂)))) => (.inr (.inl (v₁, j)), .inr (.inl (v₂, j)))
  | .inr (.inr (.inr (.inl (v, j, b)))) => (.inr (.inl (v, j)), .inr (.inr (j, b)))
  | .inr (.inr (.inr (.inr (i, b₁, b₂)))) => (.inr (.inr (i, b₁)), .inr (.inr (i, b₂)))

private lemma mem_range_dcmstSupportMap_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : V → V → ℝ} {Δ : ℕ} {lamA lamB : ℝ}
    {pq : DCMSTVar V Δ × DCMSTVar V Δ}
    (hne : dcmstQuboMatrix G W Δ lamA lamB pq.1 pq.2 ≠ 0) :
    pq ∈ Set.range (dcmstSupportMap (V := V) Δ) := by
  rcases pq with ⟨⟨v₁, i₁⟩ | ⟨v₁, j₁⟩ | ⟨i₁, b₁⟩, ⟨v₂, i₂⟩ | ⟨v₂, j₂⟩ | ⟨i₂, b₂⟩⟩ <;>
    simp only [dcmstQuboMatrix_inl_inl, dcmstQuboMatrix_inl_inr_inl,
      dcmstQuboMatrix_inl_inr_inr, dcmstQuboMatrix_inr_inl_inl,
      dcmstQuboMatrix_inr_inl_inr_inl, dcmstQuboMatrix_inr_inl_inr_inr,
      dcmstQuboMatrix_inr_inr_inl, dcmstQuboMatrix_inr_inr_inr_inl,
      dcmstQuboMatrix_inr_inr_inr_inr] at hne
  · by_cases hv : v₁ = v₂
    · subst hv; exact ⟨.inl (.inl (v₁, i₁, i₂)), rfl⟩
    · by_cases hi : i₁ = i₂
      · subst hi; exact ⟨.inl (.inr (i₁, v₁, v₂)), rfl⟩
      · simp [hv, hi] at hne
  · by_cases hij : i₁.1 = j₂.1
    · refine ⟨.inr (.inl (.inl (v₁, v₂, j₂))), ?_⟩
      ext <;> simp [dcmstSupportMap, Fin.ext_iff, hij]
    · by_cases huv : v₁ = v₂
      · subst huv; exact ⟨.inr (.inl (.inr (v₁, i₁, j₂))), rfl⟩
      · simp [hij, huv] at hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · by_cases hv : v₁ = v₂
    · subst hv; exact ⟨.inr (.inr (.inl (.inl (v₁, j₁, j₂)))), rfl⟩
    · by_cases hj : j₁ = j₂
      · subst hj; exact ⟨.inr (.inr (.inl (.inr (j₁, v₁, v₂)))), rfl⟩
      · simp [hv, hj] at hne
  · by_cases hj : j₁ = i₂
    · subst hj; exact ⟨.inr (.inr (.inr (.inl (v₁, j₁, b₂)))), rfl⟩
    · simp [hj] at hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · by_cases hi : i₁ = i₂
    · subst hi; exact ⟨.inr (.inr (.inr (.inr (i₁, b₁, b₂)))), rfl⟩
    · simp [hi] at hne

/-- General off-diagonal nonzero entry count bound for `dcmstQuboMatrix` in terms of
`|V|` and `⌊log_2 Δ⌋`. -/
theorem card_offDiag_dcmstQuboMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (Δ : ℕ) (lamA lamB : ℝ) :
    {pq : DCMSTVar V Δ × DCMSTVar V Δ |
        pq.1 ≠ pq.2 ∧ dcmstQuboMatrix G W Δ lamA lamB pq.1 pq.2 ≠ 0}.ncard ≤
      2 * Fintype.card V ^ 3 +
        2 * Fintype.card V ^ 2 * (Fintype.card V - 1) +
        Fintype.card V * (Fintype.card V - 1) ^ 2 +
        (Fintype.card V - 1) * Fintype.card V ^ 2 +
        Fintype.card V * (Fintype.card V - 1) * (Nat.log2 Δ + 1) +
        (Fintype.card V - 1) * (Nat.log2 Δ + 1) ^ 2 := by
  have hsub : {pq : DCMSTVar V Δ × DCMSTVar V Δ |
      pq.1 ≠ pq.2 ∧ dcmstQuboMatrix G W Δ lamA lamB pq.1 pq.2 ≠ 0} ⊆
      Set.range (dcmstSupportMap (V := V) Δ) :=
    fun _ hpq ↦ mem_range_dcmstSupportMap_of_ne_zero hpq.2
  have hle : (Set.range (dcmstSupportMap (V := V) Δ)).ncard ≤
      Fintype.card (DCMSTSupportIdx V Δ) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by simp [Set.ncard_univ])
  have hcard : Fintype.card (DCMSTSupportIdx V Δ) =
      2 * Fintype.card V ^ 3 +
        2 * Fintype.card V ^ 2 * (Fintype.card V - 1) +
        Fintype.card V * (Fintype.card V - 1) ^ 2 +
        (Fintype.card V - 1) * Fintype.card V ^ 2 +
        Fintype.card V * (Fintype.card V - 1) * (Nat.log2 Δ + 1) +
        (Fintype.card V - 1) * (Nat.log2 Δ + 1) ^ 2 := by
    simp only [DCMSTSupportIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle).trans_eq hcard

/-- Explicit `\mathcal{O}(|V|^3)` interaction bound whenever `⌊log_2 Δ⌋ ≤ |V|`. -/
theorem card_offDiag_dcmstQuboMatrix_le_of_log2_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {Δ : ℕ}
    (hlog : Nat.log2 Δ ≤ Fintype.card V) (lamA lamB : ℝ) :
    {pq : DCMSTVar V Δ × DCMSTVar V Δ |
        pq.1 ≠ pq.2 ∧ dcmstQuboMatrix G W Δ lamA lamB pq.1 pq.2 ≠ 0}.ncard ≤
      12 * Fintype.card V ^ 3 := by
  have hbase := card_offDiag_dcmstQuboMatrix_le G W Δ lamA lamB
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hnpos
  · rw [hn0] at hbase ⊢
    exact hbase.trans_eq (by ring)
  · have hm : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ 1
    have hM : Nat.log2 Δ + 1 ≤ 2 * Fintype.card V := by omega
    have t1 : 2 * Fintype.card V ^ 2 * (Fintype.card V - 1) ≤ 2 * Fintype.card V ^ 3 :=
      (Nat.mul_le_mul_left _ hm).trans_eq (by ring)
    have t2 : Fintype.card V * (Fintype.card V - 1) ^ 2 ≤ Fintype.card V ^ 3 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)).trans_eq (by ring)
    have t3 : (Fintype.card V - 1) * Fintype.card V ^ 2 ≤ Fintype.card V ^ 3 :=
      (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
    have t4 : Fintype.card V * (Fintype.card V - 1) * (Nat.log2 Δ + 1) ≤ 2 * Fintype.card V ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hM).trans_eq (by ring)
    have t5 : (Fintype.card V - 1) * (Nat.log2 Δ + 1) ^ 2 ≤ 4 * Fintype.card V ^ 3 :=
      (Nat.mul_le_mul hm (Nat.pow_le_pow_left hM 2)).trans_eq (by ring)
    omega

private lemma nat_log2_le_self (k : ℕ) : Nat.log2 k ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_trans (Nat.lt_two_pow_self.le) (Nat.log2_self_le (by omega))

/-- Explicit `12 |V|^3` interaction bound whenever `Δ ≤ |V|`. -/
theorem card_offDiag_dcmstQuboMatrix_le_of_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) {Δ : ℕ}
    (hΔ : Δ ≤ Fintype.card V) (lamA lamB : ℝ) :
    {pq : DCMSTVar V Δ × DCMSTVar V Δ |
        pq.1 ≠ pq.2 ∧ dcmstQuboMatrix G W Δ lamA lamB pq.1 pq.2 ≠ 0}.ncard ≤
      12 * Fintype.card V ^ 3 :=
  card_offDiag_dcmstQuboMatrix_le_of_log2_le G W ((nat_log2_le_self Δ).trans hΔ) lamA lamB

end QuboRepresentation

section SoundnessAndOptimality

/-- A subgraph `T` of `G` is a degree-`Δ`-constrained spanning tree of `G` if `T ≤ G`,
`T.IsTree`, and every vertex of `T` has degree at most `Δ`. -/
def IsDegreeConstrainedSpanningTree {V : Type*} (G : SimpleGraph V) (Δ : ℕ)
    (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v : V, Nat.card (T.neighborSet v) ≤ Δ

lemma isDegreeConstrainedSpanningTree_def {V : Type*} (G : SimpleGraph V) (Δ : ℕ)
    (T : SimpleGraph V) :
    IsDegreeConstrainedSpanningTree G Δ T =
      (T ≤ G ∧ T.IsTree ∧ ∀ v : V, Nat.card (T.neighborSet v) ≤ Δ) := by rfl

/-- Decidable-degree characterization of `IsDegreeConstrainedSpanningTree`. -/
theorem isDegreeConstrainedSpanningTree_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Δ : ℕ) (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsDegreeConstrainedSpanningTree G Δ T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.degree v ≤ Δ := by
  rw [isDegreeConstrainedSpanningTree_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree]

private lemma edgeWeightSum_eq {V : Type*} [Fintype V] (W : V → V → ℝ)
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    edgeWeightSum W T = (∑ u : V, ∑ v : V, if T.Adj u v then W u v else 0) / 2 := by rfl

/-- `edgeWeightSum` is independent of the choice of `[DecidableRel T.Adj]`. -/
lemma edgeWeightSum_eq_of_decidableRel {V : Type*} [Fintype V] (W : V → V → ℝ)
    (T : SimpleGraph V) (inst₁ inst₂ : DecidableRel T.Adj) :
    @edgeWeightSum V _ W T inst₁ = @edgeWeightSum V _ W T inst₂ := by
  rw [@edgeWeightSum_eq V _ W T inst₁, @edgeWeightSum_eq V _ W T inst₂]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl

/-- Nonnegativity of `dcmstEdgeCost` on binary `(x, y)` under nonnegative weights on edges of
`G`. -/
theorem dcmstEdgeCost_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : V → V → ℝ} (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v)
    {x : V → Fin (Fintype.card V) → ℝ} {y : V → Fin (Fintype.card V - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    0 ≤ dcmstEdgeCost G W x y := by
  rw [dcmstEdgeCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs with hadj
  · refine mul_nonneg (hWnonneg u v hadj) ?_
    rw [dirEdgeIndicator_eq]
    exact Finset.sum_nonneg fun j _ ↦ hx.mul_nonneg hy u ⟨j.1, by omega⟩ v j
  · exact le_rfl

private lemma dcmstEdgeCost_witness_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u)
    (w : RootedTreeOrdering V (Fintype.card V)) [DecidableRel (orderingTree w).Adj]
    (hle : orderingTree w ≤ G) :
    dcmstEdgeCost G W (ordPosX w) (ordParY w) = edgeWeightSum W (orderingTree w) := by
  rw [dcmstEdgeCost_def]
  have hclean :
      (∑ u₀ : V, ∑ v₀ : V,
        if G.Adj u₀ v₀ then W u₀ v₀ * dirEdgeIndicator (ordPosX w) (ordParY w) u₀ v₀ else 0) =
        ∑ u₀ : V, ∑ v₀ : V, W u₀ v₀ * dirEdgeIndicator (ordPosX w) (ordParY w) u₀ v₀ := by
    refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun v₀ _ ↦ ?_
    split_ifs with hG
    · rfl
    · have h0 : dirEdgeIndicator (ordPosX w) (ordParY w) u₀ v₀ = 0 := by
        rw [dirEdgeIndicator_witness]
        simp only [ite_eq_right_iff]
        rintro ⟨i, hi, hu₀, hv₀⟩
        exact absurd (hle ((orderingTree_adj_iff w u₀ v₀).mpr ⟨i, hi, Or.inl ⟨hu₀, hv₀⟩⟩)) hG
      rw [h0, mul_zero]
  rw [hclean, ← edgeWeightSum_orderingTree w hWsymm]

/-- Upper bound `edgeWeightSum W (orderingTree w) ≤ |V| * Wmax` for any tree witness
`w` contained in `G`. -/
theorem edgeWeightSum_orderingTree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u)
    {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax) (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax)
    (w : RootedTreeOrdering V (Fintype.card V)) [DecidableRel (orderingTree w).Adj]
    (hle : orderingTree w ≤ G) :
    edgeWeightSum W (orderingTree w) ≤ (Fintype.card V : ℝ) * Wmax := by
  classical
  rw [edgeWeightSum_orderingTree w hWsymm, Finset.sum_comm]
  have hbij : Function.Bijective w.ord :=
    (Fintype.bijective_iff_injective_and_card w.ord).mpr ⟨w.ord.injective, by simp⟩
  have hv_le : ∀ v : V,
      (∑ u : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) u v) ≤ Wmax := by
    intro v
    rcases hbij.surjective v with ⟨i, rfl⟩
    by_cases hi : 1 ≤ i.1
    · let u₀ : V := w.ord ⟨(w.par i hi).1, by omega⟩
      have hadj : G.Adj u₀ (w.ord i) :=
        hle ((orderingTree_adj_iff w _ _).mpr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
      have hsum_v :
          (∑ u : V, W u (w.ord i) * dirEdgeIndicator (ordPosX w) (ordParY w) u (w.ord i)) =
            W u₀ (w.ord i) := by
        rw [Finset.sum_eq_single u₀]
        · have hind : dirEdgeIndicator (ordPosX w) (ordParY w) u₀ (w.ord i) = 1 := by
            rw [dirEdgeIndicator_witness]
            simp only [ite_eq_left_iff, not_exists, not_and]
            intro hall; exact False.elim (hall i hi rfl rfl)
          rw [hind, mul_one]
        · intro u _ hu
          have hind : dirEdgeIndicator (ordPosX w) (ordParY w) u (w.ord i) = 0 := by
            rw [dirEdgeIndicator_witness]
            simp only [ite_eq_right_iff]
            rintro ⟨i', _, rfl, heq⟩
            have hieq := w.ord.injective heq
            subst hieq
            exact absurd rfl hu
          rw [hind, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_v]; exact hWmax u₀ (w.ord i) hadj
    · have hsum0 :
          (∑ u : V, W u (w.ord i) * dirEdgeIndicator (ordPosX w) (ordParY w) u (w.ord i)) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hind : dirEdgeIndicator (ordPosX w) (ordParY w) u (w.ord i) = 0 := by
          rw [dirEdgeIndicator_witness]
          simp only [ite_eq_right_iff]
          rintro ⟨i', hi', _, heq⟩
          have hieq := w.ord.injective heq
          subst hieq
          exact absurd hi' hi
        rw [hind, mul_zero]
      rw [hsum0]; exact hWmax_nonneg
  calc
    (∑ v : V, ∑ u : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) u v) ≤
        ∑ _v : V, Wmax := Finset.sum_le_sum fun v _ ↦ hv_le v
    _ = (Fintype.card V : ℝ) * Wmax := by simp

private lemma exists_z_of_natCard_deg_le {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (w : RootedTreeOrdering V (Fintype.card V))
    (hcard : ∀ v : V, Nat.card ((orderingTree w).neighborSet v) ≤ Δ) :
    ∃ z : Fin (Fintype.card V - 1) → Fin (Nat.log2 Δ + 1) → ℝ,
      IsBinaryMatrix z ∧ dcmstDegreePenalty Δ (ordParY w) z = 0 := by
  classical
  refine exists_isBinaryMatrix_dcmstDegreePenalty_eq_zero hΔ w fun v ↦ ?_
  rw [← (orderingTree w).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact hcard v

/-- Lift any degree-`≤ Δ` spanning tree `T` of `G` (`1 ≤ |V|`, `1 ≤ Δ`) to a binary DCMST
QUBO vector `u` with zero penalties and objective `lamB * edgeWeightSum W T`. -/
theorem exists_dcmstVec_of_isDegreeConstrainedSpanningTree {V : Type*} [Fintype V]
    [DecidableEq V] (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u) (lamA lamB : ℝ)
    {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsDegreeConstrainedSpanningTree G Δ T) :
    ∃ (u : DCMSTVar V Δ → ℝ) (w : RootedTreeOrdering V (Fintype.card V)),
      UnitCommitment.IsBinaryVec u ∧ orderingTree w = T ∧
        dcmstX u = ordPosX w ∧ dcmstY u = ordParY w ∧
        dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0 ∧
        Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
          (dcmstQuboConst (V := V) lamA) u = lamB * edgeWeightSum W T := by
  have hKT : IsKTreeSubgraph G (Fintype.card V) Finset.univ T := by
    rcases (isDegreeConstrainedSpanningTree_iff G Δ T).mp hT with ⟨hle, htree, _⟩
    have hiso : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
      { toFun := fun x ↦ x.1, invFun := fun v ↦ ⟨v, by simp⟩,
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨hle, Finset.card_univ, fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hiso.isTree_iff.mpr htree⟩
  rcases exists_validTreeWitness_of_isKTreeSubgraph hV hKT with ⟨w, _, hw_eq⟩
  classical
  have hcard : ∀ v : V, Nat.card ((orderingTree w).neighborSet v) ≤ Δ := by
    simpa [hw_eq] using hT.2.2
  rcases exists_z_of_natCard_deg_le hΔ w hcard with ⟨z, hz_bin, hz_pen⟩
  let u := dcmstVec (ordPosX w) (ordParY w) z
  have hu_bin : UnitCommitment.IsBinaryVec u :=
    (isBinaryVec_dcmstVec_iff (ordPosX w) (ordParY w) z).mpr
      ⟨isBinaryMatrix_ordPosX w, isBinaryMatrix_ordParY w, hz_bin⟩
  have hspan0 : spanningStructuralPenalty (ordPosX w) (ordParY w) = 0 :=
    (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w)
      (isBinaryMatrix_ordParY w)).mpr ⟨w, rfl, rfl⟩
  have hnon0 : nonEdgePenalty G (ordPosX w) (ordParY w) = 0 :=
    (nonEdgePenalty_witness_eq_zero_iff G w).mpr (hw_eq ▸ hT.1)
  have hedge : dcmstEdgeCost G W (ordPosX w) (ordParY w) = edgeWeightSum W T := by
    rw [dcmstEdgeCost_witness_eq hWsymm w (hw_eq ▸ hT.1)]
    subst hw_eq
    exact edgeWeightSum_eq_of_decidableRel W (orderingTree w) _ _
  refine ⟨u, w, hu_bin, hw_eq, rfl, rfl, hz_pen, ?_⟩
  rw [← dcmstHamiltonian_eq_quboObj, dcmstHamiltonian_eq_split]
  simp only [u, dcmstX_dcmstVec, dcmstY_dcmstVec, dcmstZ_dcmstVec, hnon0, hspan0, hz_pen,
    hedge, add_zero, mul_zero]

/-- Invalid-state lower bound: if `u` is binary and does NOT encode a valid degree-`≤ Δ`
spanning tree of `G` with zero degree penalty, then `lamA ≤ dcmstHamiltonian G W Δ lamA lamB u`.
-/
theorem dcmstHamiltonian_ge_lambdaA_of_invalid {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : V → V → ℝ} (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v)
    {lamA lamB : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) {u : DCMSTVar V Δ → ℝ}
    (hu : UnitCommitment.IsBinaryVec u)
    (hnot : ¬∃ w : RootedTreeOrdering V (Fintype.card V),
      dcmstX u = ordPosX w ∧ dcmstY u = ordParY w ∧
        IsDegreeConstrainedSpanningTree G Δ (orderingTree w) ∧
        dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0) :
    lamA ≤ dcmstHamiltonian G W Δ lamA lamB u := by
  rcases (isBinaryVec_iff_dcmst u).mp hu with ⟨hx, hy, hz⟩
  have hcost := dcmstEdgeCost_nonneg G hWnonneg hx hy
  have hnon_nn := nonEdgePenalty_nonneg G hx hy
  have hspan_nn := spanningStructuralPenalty_nonneg hx hy
  have hdeg_nn := dcmstDegreePenalty_nonneg Δ (dcmstY u) (dcmstZ u)
  have hpen_ge :
      1 ≤ nonEdgePenalty G (dcmstX u) (dcmstY u) +
        spanningStructuralPenalty (dcmstX u) (dcmstY u) +
        dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) := by
    by_cases henc : EncodesRootedTreeOrdering (Fintype.card V) (dcmstX u) (dcmstY u)
    · rcases henc with ⟨w, hwx, hwy⟩
      by_cases hle : orderingTree w ≤ G
      · by_cases hzd : dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0
        · exfalso; classical
          have htree : IsDegreeConstrainedSpanningTree G Δ (orderingTree w) :=
            (isDegreeConstrainedSpanningTree_iff G Δ _).mpr
              ⟨hle, isTree_orderingTree_of_card hV rfl w,
                degree_le_of_dcmstDegreePenalty_eq_zero hΔ w hz (hwy ▸ hzd)⟩
          exact hnot ⟨w, hwx, hwy, htree, hzd⟩
        · have := one_le_dcmstDegreePenalty_of_ne_zero hy hz hzd; linarith
      · have h1 := one_le_nonEdgePenalty_of_not_le G w hle
        rw [← hwx, ← hwy] at h1; linarith
    · have := one_le_spanningStructuralPenalty_of_not rfl hx hy henc; linarith
  rw [dcmstHamiltonian_eq_split]
  have hmulB : 0 ≤ lamB * dcmstEdgeCost G W (dcmstX u) (dcmstY u) := mul_nonneg hlamB hcost
  have hmulA : lamA ≤ lamA * (nonEdgePenalty G (dcmstX u) (dcmstY u) +
      spanningStructuralPenalty (dcmstX u) (dcmstY u) +
      dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u)) := by nlinarith
  linarith

/-- Invalid-state strict gap: under `lamA > lamB * |V| * Wmax`, any valid encoding `u₀` of a
degree-`≤ Δ` spanning tree `T₀ ≤ G` has strictly smaller QUBO objective than every invalid
binary assignment `u`. -/
theorem dcmstHamiltonian_strict_gap_of_invalid {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u)
    (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v) {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax)
    (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax) {lamA lamB : ℝ}
    (hlamB : 0 ≤ lamB) (hpen : lamB * (Fintype.card V : ℝ) * Wmax < lamA)
    {T₀ : SimpleGraph V} (hT₀ : IsDegreeConstrainedSpanningTree G Δ T₀)
    {u : DCMSTVar V Δ → ℝ} (hu : UnitCommitment.IsBinaryVec u)
    (hnot : ¬∃ w : RootedTreeOrdering V (Fintype.card V),
      dcmstX u = ordPosX w ∧ dcmstY u = ordParY w ∧
        IsDegreeConstrainedSpanningTree G Δ (orderingTree w) ∧
        dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0) :
    ∃ u₀ : DCMSTVar V Δ → ℝ, UnitCommitment.IsBinaryVec u₀ ∧
      Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u₀ <
      Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u := by
  classical
  have hlamA_nonneg : 0 ≤ lamA := by
    have hprod : 0 ≤ lamB * (Fintype.card V : ℝ) * Wmax := by positivity
    linarith
  rcases exists_dcmstVec_of_isDegreeConstrainedSpanningTree hV G hΔ hWsymm lamA lamB hT₀ with
    ⟨u₀, w₀, hu₀_bin, hw₀_eq, _, _, _, hu₀_val⟩
  have hle_wt := edgeWeightSum_orderingTree_le hWsymm hWmax_nonneg hWmax w₀ (hw₀_eq ▸ hT₀.1)
  have hT₀_wt : edgeWeightSum W T₀ ≤ (Fintype.card V : ℝ) * Wmax := by
    have heq : edgeWeightSum W T₀ = edgeWeightSum W (orderingTree w₀) := by
      subst hw₀_eq; exact edgeWeightSum_eq_of_decidableRel W (orderingTree w₀) _ _
    exact heq.trans_le hle_wt
  have hu₀_lt :
      Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u₀ < lamA := by
    rw [hu₀_val]
    have := mul_le_mul_of_nonneg_left hT₀_wt hlamB; linarith
  have hge_u := dcmstHamiltonian_ge_lambdaA_of_invalid hV G hΔ hWnonneg hlamA_nonneg hlamB hu hnot
  rw [dcmstHamiltonian_eq_quboObj] at hge_u
  exact ⟨u₀, hu₀_bin, lt_of_lt_of_le hu₀_lt hge_u⟩

private lemma dcmst_valid_eval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) {W : V → V → ℝ}
    (hWsymm : ∀ u v, W u v = W v u) (lamA lamB : ℝ)
    (u' : DCMSTVar V Δ → ℝ) (w' : RootedTreeOrdering V (Fintype.card V))
    [DecidableRel (orderingTree w').Adj]
    (hwx : dcmstX u' = ordPosX w') (hwy : dcmstY u' = ordParY w')
    (htree : IsDegreeConstrainedSpanningTree G Δ (orderingTree w'))
    (hzpen : dcmstDegreePenalty Δ (dcmstY u') (dcmstZ u') = 0) :
    Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
      (dcmstQuboConst (V := V) lamA) u' = lamB * edgeWeightSum W (orderingTree w') := by
  rw [← dcmstHamiltonian_eq_quboObj, dcmstHamiltonian_eq_split, hwx, hwy]
  have hspan0 : spanningStructuralPenalty (ordPosX w') (ordParY w') = 0 :=
    (spanningStructuralPenalty_eq_zero_iff rfl (isBinaryMatrix_ordPosX w')
      (isBinaryMatrix_ordParY w')).mpr ⟨w', rfl, rfl⟩
  have hnon0 : nonEdgePenalty G (ordPosX w') (ordParY w') = 0 :=
    (nonEdgePenalty_witness_eq_zero_iff G w').mpr htree.1
  have hcost := dcmstEdgeCost_witness_eq hWsymm w' htree.1
  rw [hwy] at hzpen
  rw [hnon0, hspan0, hzpen, hcost, add_zero, add_zero, mul_zero, add_zero]

/-- Soundness and optimality of the DCMST QUBO formulation (`arXiv:2209.05024v1`, Section 5.2):
under `1 ≤ |V|`, `1 ≤ Δ`, nonnegative symmetric edge weights bounded by `Wmax ≥ 0`,
`lamA > lamB * |V| * Wmax > 0`, and feasibility of `G`, a vector `u : DCMSTVar V Δ → ℝ` is an
optimal QUBO solution iff `u` is binary, encodes a degree-`≤ Δ` spanning tree `orderingTree w`
of `G` with zero degree penalty, and minimizes `edgeWeightSum W` among all degree-`≤ Δ`
spanning trees of `G`. -/
theorem dcmst_qubo_sound_and_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u)
    (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v) {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax)
    (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax) {lamA lamB : ℝ}
    (hlamB : 0 < lamB) (hpen : lamB * (Fintype.card V : ℝ) * Wmax < lamA)
    (hfeas : ∃ T : SimpleGraph V, IsDegreeConstrainedSpanningTree G Δ T)
    (u : DCMSTVar V Δ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u ↔
      UnitCommitment.IsBinaryVec u ∧
        ∃ w : RootedTreeOrdering V (Fintype.card V),
          dcmstX u = ordPosX w ∧ dcmstY u = ordParY w ∧
            dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0 ∧
            IsDegreeConstrainedSpanningTree G Δ (orderingTree w) ∧
            ∀ (T : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel (orderingTree w).Adj],
              IsDegreeConstrainedSpanningTree G Δ T →
                edgeWeightSum W (orderingTree w) ≤ edgeWeightSum W T := by
  have hlamA_pos : 0 < lamA := by
    have hprod : 0 ≤ lamB * (Fintype.card V : ℝ) * Wmax := by positivity
    linarith
  constructor
  · intro hmin
    have hu_bin := hmin.isBinaryVec
    have hex_w : ∃ w : RootedTreeOrdering V (Fintype.card V),
        dcmstX u = ordPosX w ∧ dcmstY u = ordParY w ∧
          IsDegreeConstrainedSpanningTree G Δ (orderingTree w) ∧
          dcmstDegreePenalty Δ (dcmstY u) (dcmstZ u) = 0 := by
      by_contra hnot
      rcases hfeas with ⟨T₀, hT₀⟩
      rcases dcmstHamiltonian_strict_gap_of_invalid hV G hΔ hWsymm hWnonneg hWmax_nonneg hWmax
          hlamB.le hpen hT₀ hu_bin hnot with ⟨u₀, hu₀_bin, hlt⟩
      have := hmin.le_of_isBinaryVec hu₀_bin; linarith
    rcases hex_w with ⟨w, hwx, hwy, htree, hzpen⟩
    refine ⟨hu_bin, w, hwx, hwy, hzpen, htree, fun T _ _ hT ↦ ?_⟩
    rcases exists_dcmstVec_of_isDegreeConstrainedSpanningTree hV G hΔ hWsymm lamA lamB hT with
      ⟨uT, _, huT_bin, _, _, _, _, huT_val⟩
    have hle := hmin.le_of_isBinaryVec huT_bin
    rw [dcmst_valid_eval G Δ hWsymm lamA lamB u w hwx hwy htree hzpen, huT_val] at hle
    exact le_of_mul_le_mul_left hle hlamB
  · rintro ⟨hu_bin, w, hwx, hwy, hzpen, htree, hopt⟩
    rw [Optimization.Qubo.isQUBOMinSol_def]
    refine ⟨hu_bin, fun u' hu'_bin ↦ ?_⟩
    classical
    have hu_val := dcmst_valid_eval G Δ hWsymm lamA lamB u w hwx hwy htree hzpen
    by_cases hvalid' : ∃ w' : RootedTreeOrdering V (Fintype.card V),
        dcmstX u' = ordPosX w' ∧ dcmstY u' = ordParY w' ∧
          IsDegreeConstrainedSpanningTree G Δ (orderingTree w') ∧
          dcmstDegreePenalty Δ (dcmstY u') (dcmstZ u') = 0
    · rcases hvalid' with ⟨w', hwx', hwy', htree', hzpen'⟩
      rw [hu_val, dcmst_valid_eval G Δ hWsymm lamA lamB u' w' hwx' hwy' htree' hzpen']
      exact mul_le_mul_of_nonneg_left (hopt (orderingTree w') htree') hlamB.le
    · have hu_lt :
          Optimization.Qubo.quboObj (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
            (dcmstQuboConst (V := V) lamA) u < lamA := by
        rw [hu_val]
        have hwt_le := edgeWeightSum_orderingTree_le hWsymm hWmax_nonneg hWmax w htree.1
        have := mul_le_mul_of_nonneg_left hwt_le hlamB.le; linarith
      have hge' := dcmstHamiltonian_ge_lambdaA_of_invalid hV G hΔ hWnonneg hlamA_pos.le hlamB.le
        hu'_bin hvalid'
      rw [dcmstHamiltonian_eq_quboObj] at hge'
      exact le_of_lt (lt_of_lt_of_le hu_lt hge')

/-- Existence of an optimal QUBO ground state solving the DCMST problem on any feasible graph. -/
theorem exists_isQUBOMinSol_dcmst {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : V → V → ℝ} (hWsymm : ∀ u v, W u v = W v u)
    (hWnonneg : ∀ u v, G.Adj u v → 0 ≤ W u v) {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax)
    (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax) {lamA lamB : ℝ}
    (hlamB : 0 < lamB) (hpen : lamB * (Fintype.card V : ℝ) * Wmax < lamA)
    (hfeas : ∃ T : SimpleGraph V, IsDegreeConstrainedSpanningTree G Δ T) :
    ∃ (u : DCMSTVar V Δ → ℝ) (w : RootedTreeOrdering V (Fintype.card V)),
      Optimization.Qubo.IsQUBOMinSol (dcmstQuboMatrix G W Δ lamA lamB) (dcmstQuboLinear Δ lamA)
        (dcmstQuboConst (V := V) lamA) u ∧
      IsDegreeConstrainedSpanningTree G Δ (orderingTree w) ∧
      ∀ (T : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel (orderingTree w).Adj],
        IsDegreeConstrainedSpanningTree G Δ T →
          edgeWeightSum W (orderingTree w) ≤ edgeWeightSum W T := by
  rcases Optimization.Qubo.exists_isQUBOMinSol (dcmstQuboMatrix G W Δ lamA lamB)
      (dcmstQuboLinear Δ lamA) (dcmstQuboConst (V := V) lamA) with ⟨u, hu⟩
  rcases (dcmst_qubo_sound_and_optimal hV G hΔ hWsymm hWnonneg hWmax_nonneg hWmax hlamB hpen hfeas
      u).mp hu with ⟨_, w, _, _, _, htree, hopt⟩
  exact ⟨u, w, hu, htree, hopt⟩

end SoundnessAndOptimality

section NonVacuityWitness

private def fin3PathOrdering : RootedTreeOrdering (Fin 3) 3 where
  ord := Function.Embedding.refl (Fin 3)
  par i hi := ⟨i.1 - 1, by omega⟩
  par_lt i hi := by simp; omega

private lemma fin3Path_isDegreeConstrained :
    IsDegreeConstrainedSpanningTree (⊤ : SimpleGraph (Fin 3)) 2
      (orderingTree fin3PathOrdering) := by
  classical
  refine (isDegreeConstrainedSpanningTree_iff _ 2 _).mpr
    ⟨le_top, isTree_orderingTree_of_card (by omega : 1 ≤ 3) (by simp) fin3PathOrdering, fun v ↦ ?_⟩
  have hlt := (orderingTree fin3PathOrdering).degree_lt_card_verts v
  simp only [Fintype.card_fin] at hlt; omega

/-- Concrete non-vacuity witness: on `CompleteGraph (Fin 3)` with `Δ = 2`, unit weights
`W = 1`, `Wmax = 1`, `lamB = 1`, `lamA = 4`, all hypotheses of `dcmst_qubo_sound_and_optimal`
hold jointly, `DCMSTVar (Fin 3) 2` has `19` variables, and an explicit ground state achieves
QUBO energy `2`. -/
theorem dcmst_qubo_example_fin3 :
    Fintype.card (DCMSTVar (Fin 3) 2) = 19 ∧
      ∃ u₀ : DCMSTVar (Fin 3) 2 → ℝ,
        Optimization.Qubo.IsQUBOMinSol
          (dcmstQuboMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1) 2 4 1)
          (dcmstQuboLinear 2 4) (dcmstQuboConst (V := Fin 3) 4) u₀ ∧
        Optimization.Qubo.quboObj
          (dcmstQuboMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1) 2 4 1)
          (dcmstQuboLinear 2 4) (dcmstQuboConst (V := Fin 3) 4) u₀ = 2 := by
  refine ⟨by
      rw [card_dcmstVar (by simp : 1 ≤ Fintype.card (Fin 3)) 2, (by decide : Nat.log2 2 = 1)]
      norm_num, ?_⟩
  classical
  rcases exists_dcmstVec_of_isDegreeConstrainedSpanningTree (by simp : 1 ≤ Fintype.card (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) (by omega : 1 ≤ 2) (W := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
      (4 : ℝ) (1 : ℝ) fin3Path_isDegreeConstrained with
    ⟨u₀, w, hu₀_bin, hw_eq, hwx, hwy, hzpen, hu₀_val⟩
  have hedge_unit : ∀ (T : SimpleGraph (Fin 3)) [DecidableRel T.Adj], T.IsTree →
      edgeWeightSum (fun _ _ ↦ (1 : ℝ)) T = 2 := by
    intro T _ htree
    rw [edgeWeightSum_eq]
    have hsum : (∑ u : Fin 3, ∑ v : Fin 3, if T.Adj u v then (1 : ℝ) else 0) =
        ∑ u : Fin 3, (T.degree u : ℝ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← T.card_neighborFinset_eq_degree,
        (by ext v; simp : T.neighborFinset u = Finset.univ.filter (fun v ↦ T.Adj u v)),
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    have hdeg_sum : (∑ u : Fin 3, (T.degree u : ℝ)) = 2 * (T.edgeFinset.card : ℝ) := by
      exact_mod_cast T.sum_degrees_eq_twice_card_edges
    have hcard_e := htree.card_edgeFinset
    have hcard_e2 : (T.edgeFinset.card : ℝ) = 2 := by
      have : T.edgeFinset.card = 2 := by simp at hcard_e; omega
      exact_mod_cast this
    rw [hsum, hdeg_sum, hcard_e2]; norm_num
  refine ⟨u₀, ?_, ?_⟩
  · rw [dcmst_qubo_sound_and_optimal (by simp : 1 ≤ Fintype.card (Fin 3))
      (⊤ : SimpleGraph (Fin 3)) (by omega : 1 ≤ 2) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by norm_num)
      (by norm_num) (fun _ _ _ ↦ le_rfl) (by norm_num) (by norm_num)
      ⟨orderingTree fin3PathOrdering, fin3Path_isDegreeConstrained⟩ u₀]
    refine ⟨hu₀_bin, w, hwx, hwy, hzpen, hw_eq ▸ fin3Path_isDegreeConstrained, fun T _ _ hT ↦ ?_⟩
    rw [hedge_unit (orderingTree w) (hw_eq ▸ fin3Path_isDegreeConstrained.2.1),
      hedge_unit T hT.2.1]
  · rw [hu₀_val, hedge_unit (orderingTree fin3PathOrdering) fin3Path_isDegreeConstrained.2.1]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2209_05024
