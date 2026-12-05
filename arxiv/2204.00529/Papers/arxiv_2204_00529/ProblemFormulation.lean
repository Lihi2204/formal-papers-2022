module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tu Anh-Nguyen, César A. Uribe, "On
   Distributed Exact Sparse Linear Regression over Networks", arXiv:2204.00529 (v1),
   https://arxiv.org/abs/2204.00529. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Problem Formulation, Big-M QIP Equivalence, and Lagrangian Duality

Formalizes the centralized exact sparse linear regression problem, its distributed big-M
mixed-integer quadratic programming (QIP) reformulation over a connected undirected network,
weak Lagrangian duality, and the exact saddle-point condition for zero duality gap from Sections 1
and 2 of Tu Anh-Nguyen and César A. Uribe, *On Distributed Exact Sparse Linear Regression over
Networks* (`arXiv:2204.00529v1`).

## Main declarations

* `Papers.arxiv_2204_00529.l0Norm`: the $\ell_0$ support cardinality $\|w\|_0$.
* `Papers.arxiv_2204_00529.sparsityPatternSet`: the binary sparsity pattern set
  $S^p_k = \{s \in \{0, 1\}^p \mid \mathbf{1}^T s \le k\}$.
* `Papers.arxiv_2204_00529.centralizedObj`, `Papers.arxiv_2204_00529.centralizedOptVal`:
  objective and optimal value of the centralized $\ell_0$-constrained Tikhonov regression problem.
* `Papers.arxiv_2204_00529.qipObj`, `Papers.arxiv_2204_00529.IsQipFeasible`,
  `Papers.arxiv_2204_00529.qipOptVal`: objective, feasibility predicate, and optimal value
  $z_{\mathrm{QIP}}$ of the distributed big-M QIP reformulation.
* `Papers.arxiv_2204_00529.lapMatrix_mulVec_featureVec_eq_zero_iff`: consensus equivalence
  $L v^j = 0 \iff w^1 = \dots = w^N$ on a connected graph.
* `Papers.arxiv_2204_00529.qipOptVal_eq_centralizedOptVal`: exact equivalence between the
  centralized problem and the big-M QIP for sufficiently large $M$.
* `Papers.arxiv_2204_00529.lagrangian`, `Papers.arxiv_2204_00529.dualFunc`: the Lagrangian
  $f(w, y)$ and dual function $\phi(y)$.
* `Papers.arxiv_2204_00529.dualFunc_le_qipOptVal`: unconditional weak duality
  $\phi(y) \le z_{\mathrm{QIP}}$.
* `Papers.arxiv_2204_00529.zero_duality_gap_iff_saddle`: exact saddle-point equivalence for
  zero duality gap $\sup_y \phi(y) = z_{\mathrm{QIP}}$.

## Source correspondence

* `root.tex`, Equation `\eqref{eq: sparse linear regression}`
  (lines 118–124): `centralizedObj`, `centralizedOptVal`.
* `root.tex`, Equation `\eqref{eq: qip}` (lines 175–186):
  `qipObj`, `IsQipFeasible`, `qipOptVal`, `qipOptVal_eq_centralizedOptVal`.
* `root.tex`, Lemma `\ref{lemma: zero gap}` / `\eqref{eq:phi}`
  (lines 193–240): `lagrangian`, `dualFunc`, `dualFunc_le_qipOptVal`,
  `zero_duality_gap_iff_saddle`.

## Formalization Notes

Lemma `\ref{lemma: zero gap}` (`root.tex:193-204`) asserts $\max_y \phi(y) = z_{\mathrm{QIP}}$
unconditionally, swapping $\min_{s \in (S^p_k)^N}$ and $\max_y$ via an invalid identity
(`root.tex:215-217`). Unconditionally only weak duality $\sup_y \phi(y) \le z_{\mathrm{QIP}}$ holds
(`dualFunc_le_qipOptVal`), and strong duality holds if and only if $f$ admits a primal-dual saddle
point (`zero_duality_gap_iff_saddle`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix SimpleGraph Topology

namespace Papers.arxiv_2204_00529

/-! ### Sparsity Patterns and Big-M Boxes -/

section Sparsity

/-- The $\ell_0$ pseudo-norm $\|w\|_0$, counting nonzero coordinates of $w \in \mathbb{R}^p$. -/
def l0Norm {p : ℕ} (w : Fin p → ℝ) : ℕ :=
  (Finset.univ.filter fun j ↦ w j ≠ 0).card

lemma l0Norm_def {p : ℕ} (w : Fin p → ℝ) :
    l0Norm w = (Finset.univ.filter fun j ↦ w j ≠ 0).card :=
  rfl

@[simp]
lemma l0Norm_zero (p : ℕ) : l0Norm (0 : Fin p → ℝ) = 0 := by
  simp [l0Norm]

lemma l0Norm_le {p : ℕ} (w : Fin p → ℝ) : l0Norm w ≤ p := by
  simpa [l0Norm] using Finset.card_filter_le Finset.univ (fun j ↦ w j ≠ 0)

/-- The set $S^p_k = \{s \in \{0, 1\}^p \mid \mathbf{1}^T s \le k\}$ of binary sparsity patterns
with at most $k$ active features. -/
def sparsityPatternSet (p k : ℕ) : Set (Fin p → ℝ) :=
  {s | (∀ j : Fin p, s j = 0 ∨ s j = 1) ∧ ∑ j : Fin p, s j ≤ (k : ℝ)}

lemma sparsityPatternSet_def (p k : ℕ) :
    sparsityPatternSet p k =
      {s | (∀ j : Fin p, s j = 0 ∨ s j = 1) ∧ ∑ j : Fin p, s j ≤ (k : ℝ)} :=
  rfl

@[simp]
lemma mem_sparsityPatternSet_iff {p k : ℕ} {s : Fin p → ℝ} :
    s ∈ sparsityPatternSet p k ↔
      (∀ j : Fin p, s j = 0 ∨ s j = 1) ∧ ∑ j : Fin p, s j ≤ (k : ℝ) :=
  Iff.rfl

lemma zero_mem_sparsityPatternSet (p k : ℕ) :
    (0 : Fin p → ℝ) ∈ sparsityPatternSet p k := by
  simp [sparsityPatternSet]

lemma nonempty_sparsityPatternSet (p k : ℕ) :
    (sparsityPatternSet p k).Nonempty :=
  ⟨0, zero_mem_sparsityPatternSet p k⟩

theorem finite_sparsityPatternSet (p k : ℕ) :
    (sparsityPatternSet p k).Finite := by
  have hsub : sparsityPatternSet p k ⊆ Set.pi Set.univ fun _ : Fin p ↦ ({0, 1} : Set ℝ) := by
    intro s hs j _
    simpa using hs.1 j
  exact (Set.Finite.pi fun _ ↦ by simp).subset hsub

theorem isCompact_sparsityPatternSet (p k : ℕ) :
    IsCompact (sparsityPatternSet p k) :=
  (finite_sparsityPatternSet p k).isCompact

/-- Indicator vector $s \in S^p_k$ supported on the nonzero entries of $w$ when
$\|w\|_0 \le k$. -/
def supportIndicator {p : ℕ} (w : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ if w j = 0 then 0 else 1

lemma supportIndicator_def {p : ℕ} (w : Fin p → ℝ) :
    supportIndicator w = fun j ↦ if w j = 0 then 0 else 1 :=
  rfl

@[simp]
lemma supportIndicator_apply {p : ℕ} (w : Fin p → ℝ) (j : Fin p) :
    supportIndicator w j = if w j = 0 then 0 else 1 :=
  rfl

theorem supportIndicator_mem_sparsityPatternSet {p k : ℕ} {w : Fin p → ℝ}
    (hw : l0Norm w ≤ k) : supportIndicator w ∈ sparsityPatternSet p k := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases h : w j = 0 <;> simp [h]
  · have hsum : ∑ j : Fin p, supportIndicator w j =
        ∑ j : Fin p, if w j ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : w j = 0 <;> simp [supportIndicator, h]
    rw [hsum]
    simp only [Finset.sum_boole]
    exact Nat.cast_le.2 hw

/-- The big-M box constraint set $\{w \mid \forall i, j,\; -M s^i_j \le w^i_j \le M s^i_j\}$. -/
def bigMBox {N p : ℕ} (M : ℝ) (s : Fin N → Fin p → ℝ) : Set (Fin N → Fin p → ℝ) :=
  {w | ∀ (i : Fin N) (j : Fin p), -M * s i j ≤ w i j ∧ w i j ≤ M * s i j}

lemma bigMBox_def {N p : ℕ} (M : ℝ) (s : Fin N → Fin p → ℝ) :
    bigMBox M s = {w | ∀ (i : Fin N) (j : Fin p), -M * s i j ≤ w i j ∧ w i j ≤ M * s i j} :=
  rfl

@[simp]
lemma mem_bigMBox_iff {N p : ℕ} {M : ℝ} {s w : Fin N → Fin p → ℝ} :
    w ∈ bigMBox M s ↔ ∀ (i : Fin N) (j : Fin p), -M * s i j ≤ w i j ∧ w i j ≤ M * s i j :=
  Iff.rfl

lemma zero_mem_bigMBox {N p : ℕ} {M : ℝ} (hM : 0 ≤ M) {s : Fin N → Fin p → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) : (0 : Fin N → Fin p → ℝ) ∈ bigMBox M s := by
  intro i j
  simp only [Pi.zero_apply]
  have h1 : 0 ≤ M * s i j := mul_nonneg hM (hs i j)
  exact ⟨by linarith, h1⟩

theorem convex_bigMBox {N p : ℕ} (M : ℝ) (s : Fin N → Fin p → ℝ) :
    Convex ℝ (bigMBox M s) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab i j
  have h₁ := hw₁ i j
  have h₂ := hw₂ i j
  have heq : a * (-M * s i j) + b * (-M * s i j) = -M * s i j := by
    calc
      a * (-M * s i j) + b * (-M * s i j) = (a + b) * (-M * s i j) := by ring
      _ = -M * s i j := by rw [hab, one_mul]
  have heq' : a * (M * s i j) + b * (M * s i j) = M * s i j := by
    calc
      a * (M * s i j) + b * (M * s i j) = (a + b) * (M * s i j) := by ring
      _ = M * s i j := by rw [hab, one_mul]
  refine ⟨?_, ?_⟩
  · dsimp
    nlinarith
  · dsimp
    nlinarith

theorem isCompact_bigMBox {N p : ℕ} (M : ℝ) (s : Fin N → Fin p → ℝ) :
    IsCompact (bigMBox M s) := by
  have heq : bigMBox M s =
      Set.pi Set.univ fun i : Fin N ↦ Set.pi Set.univ fun j : Fin p ↦
        Set.Icc (-M * s i j) (M * s i j) := by
    ext w
    simp only [bigMBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem l0Norm_le_of_mem_bigMBox {N p k : ℕ} {M : ℝ}
    {s w : Fin N → Fin p → ℝ} (hs : ∀ i, s i ∈ sparsityPatternSet p k)
    (hw : w ∈ bigMBox M s) (i : Fin N) : l0Norm (w i) ≤ k := by
  have hsub : (Finset.univ.filter fun j : Fin p ↦ w i j ≠ 0) ⊆
      (Finset.univ.filter fun j : Fin p ↦ s i j = 1) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    rcases (hs i).1 j with hs0 | hs1
    · exfalso
      have hbox := hw i j
      simp only [hs0, mul_zero] at hbox
      exact hj.2 (le_antisymm hbox.2 hbox.1)
    · exact hs1
  have hcard : (l0Norm (w i) : ℝ) ≤ (k : ℝ) := by
    calc
      (l0Norm (w i) : ℝ) ≤ ((Finset.univ.filter fun j : Fin p ↦ s i j = 1).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
      _ = ∑ j : Fin p, s i j := by
        have hsum : ∑ j : Fin p, s i j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ s i j = 1), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases (hs i).1 j with hs0 | hs1
          · simp [hs0]
          · simp [hs1]
        simp [hsum]
      _ ≤ (k : ℝ) := (hs i).2
  exact Nat.cast_le.1 hcard

end Sparsity

/-! ### Centralized Objective and Distributed Big-M QIP Reformulation -/

section Objectives

/-- Feature vector $v^j = (w^1_j, \dots, w^N_j)^T \in \mathbb{R}^N$ collecting the $j$-th
coordinate across all $N$ agents. -/
def featureVec {N p : ℕ} (w : Fin N → Fin p → ℝ) (j : Fin p) : Fin N → ℝ :=
  fun i ↦ w i j

lemma featureVec_def {N p : ℕ} (w : Fin N → Fin p → ℝ) (j : Fin p) :
    featureVec w j = fun i ↦ w i j :=
  rfl

@[simp]
lemma featureVec_apply {N p : ℕ} (w : Fin N → Fin p → ℝ) (j : Fin p) (i : Fin N) :
    featureVec w j i = w i j :=
  rfl

/-- Centralized $\ell_2$-regularized least-squares objective
$\frac{1}{2} \sum_{i=1}^N \|Y^i - X^i w\|_2^2 + \frac{1}{\gamma} \|w\|_2^2$
from `\eqref{eq: sparse linear regression}`. -/
def centralizedObj {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (w : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ r : Fin (n i), (Y i r - (X i *ᵥ w) r) ^ 2 +
    (1 / γ) * ∑ j : Fin p, w j ^ 2

lemma centralizedObj_def {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (w : Fin p → ℝ) :
    centralizedObj X Y γ w =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ r : Fin (n i), (Y i r - (X i *ᵥ w) r) ^ 2 +
        (1 / γ) * ∑ j : Fin p, w j ^ 2 :=
  rfl

theorem centralizedObj_nonneg {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ) (w : Fin p → ℝ) :
    0 ≤ centralizedObj X Y γ w := by
  unfold centralizedObj
  have h1 : 0 ≤ ∑ i : Fin N, ∑ r : Fin (n i), (Y i r - (X i *ᵥ w) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin p, w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

theorem continuous_centralizedObj {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) :
    Continuous (centralizedObj X Y γ) := by
  unfold centralizedObj
  simp_rw [Matrix.mulVec, dotProduct]
  fun_prop

/-- Optimal value of the centralized exact sparse linear regression problem
`\eqref{eq: sparse linear regression}` with sparsity budget $k$. -/
def centralizedOptVal {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  sInf (centralizedObj X Y γ '' {w : Fin p → ℝ | l0Norm w ≤ k})

lemma centralizedOptVal_def {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (k : ℕ) :
    centralizedOptVal X Y γ k =
      sInf (centralizedObj X Y γ '' {w : Fin p → ℝ | l0Norm w ≤ k}) :=
  rfl

theorem bddBelow_centralizedObj_image {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    BddBelow (centralizedObj X Y γ '' {w : Fin p → ℝ | l0Norm w ≤ k}) :=
  ⟨0, by rintro _ ⟨w, _, rfl⟩; exact centralizedObj_nonneg X Y hγ w⟩

theorem centralizedOptVal_le {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ) {k : ℕ}
    {w : Fin p → ℝ} (hw : l0Norm w ≤ k) :
    centralizedOptVal X Y γ k ≤ centralizedObj X Y γ w :=
  csInf_le (bddBelow_centralizedObj_image X Y hγ k) ⟨w, hw, rfl⟩

/-- Distributed QIP objective
$\sum_{i=1}^N \left(\frac{1}{2}\|Y^i - X^i w^i\|_2^2 + \frac{1}{\gamma N}\|w^i\|_2^2\right)$
from `\eqref{eq: qip}`. -/
def qipObj {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (w : Fin N → Fin p → ℝ) : ℝ :=
  ∑ i : Fin N,
    ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w i) r) ^ 2 +
      (1 / (γ * (N : ℝ))) * ∑ j : Fin p, w i j ^ 2)

lemma qipObj_def {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (w : Fin N → Fin p → ℝ) :
    qipObj X Y γ w =
      ∑ i : Fin N,
        ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w i) r) ^ 2 +
          (1 / (γ * (N : ℝ))) * ∑ j : Fin p, w i j ^ 2) :=
  rfl

theorem qipObj_const {N p : ℕ} {n : Fin N → ℕ} [NeZero N]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (w₀ : Fin p → ℝ) :
    qipObj X Y γ (fun _ ↦ w₀) = centralizedObj X Y γ w₀ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold qipObj centralizedObj
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  congr 1
  field_simp [hN]

theorem qipObj_nonneg {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ) (w : Fin N → Fin p → ℝ) :
    0 ≤ qipObj X Y γ w := by
  unfold qipObj
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 0 ≤ ∑ r : Fin (n i), (Y i r - (X i *ᵥ w i) r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin p, w i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

theorem continuous_qipObj {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) :
    Continuous (qipObj X Y γ) := by
  unfold qipObj
  simp_rw [Matrix.mulVec, dotProduct]
  fun_prop

/-- Feasibility predicate for the distributed big-M QIP `\eqref{eq: qip}`: Laplacian consensus
$L v^j = 0$, big-M box bounds $-M s^i \le w^i \le M s^i$, and sparsity $s^i \in S^p_k$. -/
def IsQipFeasible {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (M : ℝ) (k : ℕ) (w : Fin N → Fin p → ℝ) (s : Fin N → Fin p → ℝ) : Prop :=
  (∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w j = 0) ∧
    w ∈ bigMBox M s ∧
    ∀ i : Fin N, s i ∈ sparsityPatternSet p k

lemma isQipFeasible_def {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (M : ℝ) (k : ℕ) (w : Fin N → Fin p → ℝ) (s : Fin N → Fin p → ℝ) :
    IsQipFeasible G M k w s =
      ((∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w j = 0) ∧
        w ∈ bigMBox M s ∧
        ∀ i : Fin N, s i ∈ sparsityPatternSet p k) :=
  rfl

@[simp]
lemma isQipFeasible_iff {N p : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {M : ℝ} {k : ℕ} {w s : Fin N → Fin p → ℝ} :
    IsQipFeasible G M k w s ↔
      (∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w j = 0) ∧
        w ∈ bigMBox M s ∧
        ∀ i : Fin N, s i ∈ sparsityPatternSet p k :=
  Iff.rfl

theorem zero_isQipFeasible {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    IsQipFeasible G M k (0 : Fin N → Fin p → ℝ) (0 : Fin N → Fin p → ℝ) := by
  refine ⟨fun j ↦ ?_, zero_mem_bigMBox hM (fun _ _ ↦ le_rfl),
    fun _ ↦ zero_mem_sparsityPatternSet p k⟩
  have hv : featureVec (0 : Fin N → Fin p → ℝ) j = 0 := rfl
  rw [hv, Matrix.mulVec_zero]

/-- Optimal value $z_{\mathrm{QIP}}$ of the distributed big-M QIP `\eqref{eq: qip}`. -/
def qipOptVal {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ w s, IsQipFeasible G M k w s ∧ qipObj X Y γ w = z}

lemma qipOptVal_def {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ) :
    qipOptVal G X Y γ M k =
      sInf {z : ℝ | ∃ w s, IsQipFeasible G M k w s ∧ qipObj X Y γ w = z} :=
  rfl

theorem bddBelow_qipObj_feasible {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ) (M : ℝ) (k : ℕ) :
    BddBelow {z : ℝ | ∃ w s, IsQipFeasible G M k w s ∧ qipObj X Y γ w = z} :=
  ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact qipObj_nonneg X Y hγ w⟩

theorem qipOptVal_le_of_feasible {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hγ : 0 < γ) {k : ℕ}
    {w s : Fin N → Fin p → ℝ} (hfeas : IsQipFeasible G M k w s) :
    qipOptVal G X Y γ M k ≤ qipObj X Y γ w :=
  csInf_le (bddBelow_qipObj_feasible G X Y hγ M k) ⟨w, s, hfeas, rfl⟩

theorem le_qipOptVal_of_forall {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ : ℝ} {M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    {b : ℝ} (hb : ∀ w s, IsQipFeasible G M k w s → b ≤ qipObj X Y γ w) :
    b ≤ qipOptVal G X Y γ M k := by
  refine le_csInf ⟨qipObj X Y γ 0, (0 : Fin N → Fin p → ℝ), (0 : Fin N → Fin p → ℝ),
    zero_isQipFeasible G hM k, rfl⟩ ?_
  rintro _ ⟨w, s, hfeas, rfl⟩
  exact hb w s hfeas

end Objectives

/-! ### Connected Graph Consensus and Equivalence of Centralized and QIP Formulations -/

section Equivalence

/-- On a connected undirected graph $G$, the Laplacian kernel condition $L v^j = 0$ for all
$j \in \llbracket p \rrbracket$ holds if and only if all agents share a common regressor
$w^{i_1} = w^{i_2}$. -/
theorem lapMatrix_mulVec_featureVec_eq_zero_iff {N p : ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (w : Fin N → Fin p → ℝ) :
    (∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w j = 0) ↔
      ∀ i₁ i₂ : Fin N, w i₁ = w i₂ := by
  simp_rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable, featureVec_apply]
  refine ⟨fun h i₁ i₂ ↦ funext fun j ↦ h j i₁ i₂ (hG i₁ i₂), fun h j i₁ i₂ _ ↦ ?_⟩
  exact congrFun (h i₁ i₂) j

/-- Any regressor $w$ whose centralized objective does not exceed the zero-vector objective
satisfies $|w_j| \le \sqrt{\frac{\gamma}{2} \sum_{i=1}^N \|Y^i\|_2^2}$. -/
theorem abs_le_sqrt_of_centralizedObj_le_zero {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {w : Fin p → ℝ} (hw : centralizedObj X Y γ w ≤ centralizedObj X Y γ 0)
    (j : Fin p) :
    |w j| ≤ Real.sqrt ((γ / 2) * ∑ i : Fin N, ∑ r : Fin (n i), Y i r ^ 2) := by
  have h0 : centralizedObj X Y γ 0 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ r : Fin (n i), Y i r ^ 2 := by
    simp [centralizedObj]
  have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ r : Fin (n i), (Y i r - (X i *ᵥ w) r) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hwj_le : (1 / γ) * w j ^ 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ r : Fin (n i), Y i r ^ 2 := by
    have hsum : w j ^ 2 ≤ ∑ m : Fin p, w m ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hmul : (1 / γ) * w j ^ 2 ≤ (1 / γ) * ∑ m : Fin p, w m ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith [centralizedObj_def X Y γ w]
  have hwj_sq : w j ^ 2 ≤ (γ / 2) * ∑ i : Fin N, ∑ r : Fin (n i), Y i r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hwj_le hγ.le
    have hcancel : γ * ((1 / γ) * w j ^ 2) = w j ^ 2 := by field_simp [hγ.ne']
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hwj_sq

/-- Exact equivalence of optimal values between the centralized problem
`\eqref{eq: sparse linear regression}` and the distributed big-M QIP `\eqref{eq: qip}` on a
connected network whenever $M \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$. -/
theorem qipOptVal_eq_centralizedOptVal {N p : ℕ} {n : Fin N → ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) {γ M : ℝ} (hγ : 0 < γ)
    (hM : Real.sqrt ((γ / 2) * ∑ i : Fin N, ∑ r : Fin (n i), Y i r ^ 2) ≤ M) (k : ℕ) :
    qipOptVal G X Y γ M k = centralizedOptVal X Y γ k := by
  have hM0 : 0 ≤ M := le_trans (Real.sqrt_nonneg _) hM
  apply le_antisymm
  · refine le_csInf ⟨centralizedObj X Y γ 0, 0, by simp, rfl⟩ ?_
    rintro _ ⟨w₀, hw₀, rfl⟩
    by_cases hbetter : centralizedObj X Y γ w₀ ≤ centralizedObj X Y γ 0
    · let w : Fin N → Fin p → ℝ := fun _ ↦ w₀
      let s : Fin N → Fin p → ℝ := fun _ ↦ supportIndicator w₀
      have hfeas : IsQipFeasible G M k w s := by
        refine ⟨(lapMatrix_mulVec_featureVec_eq_zero_iff hG w).2 fun _ _ ↦ rfl, ?_, ?_⟩
        · intro i j
          by_cases hwj : w₀ j = 0
          · simp [w, s, hwj]
          · have habs := le_trans (abs_le_sqrt_of_centralizedObj_le_zero X Y hγ hbetter j) hM
            rw [abs_le] at habs
            simp [w, s, hwj, habs.1, habs.2]
        · intro _
          exact supportIndicator_mem_sparsityPatternSet hw₀
      calc
        qipOptVal G X Y γ M k ≤ qipObj X Y γ w := qipOptVal_le_of_feasible hγ hfeas
        _ = centralizedObj X Y γ w₀ := qipObj_const X Y γ w₀
    · push Not at hbetter
      have hfeas0 : IsQipFeasible G M k (0 : Fin N → Fin p → ℝ) (0 : Fin N → Fin p → ℝ) :=
        zero_isQipFeasible G hM0 k
      calc
        qipOptVal G X Y γ M k ≤ qipObj X Y γ 0 := qipOptVal_le_of_feasible hγ hfeas0
        _ = centralizedObj X Y γ 0 := qipObj_const X Y γ 0
        _ ≤ centralizedObj X Y γ w₀ := hbetter.le
  · refine le_qipOptVal_of_forall hM0 fun w s hfeas ↦ ?_
    have hcons : ∀ i₁ i₂ : Fin N, w i₁ = w i₂ :=
      (lapMatrix_mulVec_featureVec_eq_zero_iff hG w).1 hfeas.1
    let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    have hw_eq : w = fun _ ↦ w i₀ := funext fun i ↦ hcons i i₀
    have hsp : l0Norm (w i₀) ≤ k := l0Norm_le_of_mem_bigMBox hfeas.2.2 hfeas.2.1 i₀
    calc
      centralizedOptVal X Y γ k ≤ centralizedObj X Y γ (w i₀) := centralizedOptVal_le X Y hγ hsp
      _ = qipObj X Y γ (fun _ ↦ w i₀) := (qipObj_const X Y γ (w i₀)).symm
      _ = qipObj X Y γ w := by rw [← hw_eq]

end Equivalence

/-! ### Lagrangian Function, Dual Function, Weak Duality, and Saddle-Point Criterion -/

section Duality

/-- The Lagrangian function $f(w, y)$ of `\eqref{eq: qip}` with $\bar{\gamma} = \gamma N$,
dualizing the Laplacian consensus constraints $L v^j = 0$:
$$f(w, y) = \sum_{i=1}^N \left(\frac{1}{2}\|Y^i - X^i w^i\|_2^2 +
  \frac{1}{\gamma N}\|w^i\|_2^2\right) + \sum_{j=1}^p \langle y^j, L v^j \rangle.$$ -/
def lagrangian {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w : Fin N → Fin p → ℝ) (y : Fin p → Fin N → ℝ) : ℝ :=
  qipObj X Y γ w + ∑ j : Fin p, dotProduct (y j) (G.lapMatrix ℝ *ᵥ featureVec w j)

lemma lagrangian_def {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w : Fin N → Fin p → ℝ) (y : Fin p → Fin N → ℝ) :
    lagrangian G X Y γ w y =
      qipObj X Y γ w + ∑ j : Fin p, dotProduct (y j) (G.lapMatrix ℝ *ᵥ featureVec w j) :=
  rfl

theorem lagrangian_eq_qipObj_of_consensus {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    {w : Fin N → Fin p → ℝ} (hcons : ∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w j = 0)
    (y : Fin p → Fin N → ℝ) :
    lagrangian G X Y γ w y = qipObj X Y γ w := by
  simp [lagrangian, hcons]

theorem continuous_lagrangian_left {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) (y : Fin p → Fin N → ℝ) :
    Continuous fun w : Fin N → Fin p → ℝ ↦ lagrangian G X Y γ w y := by
  unfold lagrangian
  refine (continuous_qipObj X Y γ).add ?_
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, featureVec]
  fun_prop

/-- The inner feasible set
$\{(w, s) \mid \forall i,\, s^i \in S^p_k \;\wedge\; w \in \mathrm{bigMBox}\ M\ s\}$
of the Lagrangian subproblem `\eqref{eq:phi}`. -/
def dualSubproblemSet {N p : ℕ} (M : ℝ) (k : ℕ) :
    Set ((Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ)) :=
  {q | (∀ i : Fin N, q.2 i ∈ sparsityPatternSet p k) ∧ q.1 ∈ bigMBox M q.2}

lemma dualSubproblemSet_def {N p : ℕ} (M : ℝ) (k : ℕ) :
    dualSubproblemSet (N := N) (p := p) M k =
      {q | (∀ i : Fin N, q.2 i ∈ sparsityPatternSet p k) ∧ q.1 ∈ bigMBox M q.2} :=
  rfl

@[simp]
lemma mem_dualSubproblemSet_iff {N p : ℕ} {M : ℝ} {k : ℕ}
    {q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ)} :
    q ∈ dualSubproblemSet M k ↔
      (∀ i : Fin N, q.2 i ∈ sparsityPatternSet p k) ∧ q.1 ∈ bigMBox M q.2 :=
  Iff.rfl

theorem zero_mem_dualSubproblemSet {N p : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    ((0, 0) : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ)) ∈ dualSubproblemSet M k :=
  ⟨fun _ ↦ zero_mem_sparsityPatternSet p k, zero_mem_bigMBox hM fun _ _ ↦ le_rfl⟩

theorem nonempty_dualSubproblemSet (N p : ℕ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    (dualSubproblemSet (N := N) (p := p) M k).Nonempty :=
  ⟨(0, 0), zero_mem_dualSubproblemSet hM k⟩

theorem isCompact_dualSubproblemSet (N p : ℕ) (M : ℝ) (k : ℕ) :
    IsCompact (dualSubproblemSet (N := N) (p := p) M k) := by
  let Sprod : Set (Fin N → Fin p → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ sparsityPatternSet p k
  have hSfin : Sprod.Finite := Set.Finite.pi fun _ ↦ finite_sparsityPatternSet p k
  have heq : dualSubproblemSet (N := N) (p := p) M k =
      ⋃ s ∈ Sprod, bigMBox M s ×ˢ ({s} : Set (Fin N → Fin p → ℝ)) := by
    ext ⟨w, s⟩
    simp only [dualSubproblemSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, exists_prop, Sprod, Set.mem_univ_pi]
    exact ⟨fun ⟨hs, hw⟩ ↦ ⟨s, hs, hw, rfl⟩, fun ⟨s', hs', hw, hss'⟩ ↦ ⟨hss' ▸ hs', hss' ▸ hw⟩⟩
  rw [heq]
  exact hSfin.isCompact_biUnion fun s _ ↦ (isCompact_bigMBox M s).prod isCompact_singleton

/-- The Lagrangian dual function
$\phi(y) = \min_{s^i \in S^p_k,\, -M s^i \le w^i \le M s^i} f(w, y)$
from `\eqref{eq:phi}`. -/
def dualFunc {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    (y : Fin p → Fin N → ℝ) : ℝ :=
  sInf ((fun q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) ↦ lagrangian G X Y γ q.1 y) ''
    dualSubproblemSet M k)

lemma dualFunc_def {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    (y : Fin p → Fin N → ℝ) :
    dualFunc G X Y γ M k y =
      sInf ((fun q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) ↦ lagrangian G X Y γ q.1 y) ''
        dualSubproblemSet M k) :=
  rfl

/-- Attainment of the inner Lagrangian minimum defining $\phi(y)$ for every dual multiplier $y$. -/
theorem exists_minimizer_dualFunc {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (y : Fin p → Fin N → ℝ) :
    ∃ (w s : Fin N → Fin p → ℝ),
      (w, s) ∈ dualSubproblemSet M k ∧
      lagrangian G X Y γ w y = dualFunc G X Y γ M k y := by
  have hcont : Continuous fun q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) ↦
      lagrangian G X Y γ q.1 y :=
    (continuous_lagrangian_left G X Y γ y).comp continuous_fst
  obtain ⟨⟨w, s⟩, hmem, hmin⟩ :=
    (isCompact_dualSubproblemSet N p M k).exists_isMinOn
      (nonempty_dualSubproblemSet N p hM k) hcont.continuousOn
  refine ⟨w, s, hmem, le_antisymm ?_ ?_⟩
  · exact le_csInf ((nonempty_dualSubproblemSet N p hM k).image _)
      (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)
  · exact csInf_le ((isCompact_dualSubproblemSet N p M k).image hcont).bddBelow
      ⟨(w, s), hmem, rfl⟩

theorem dualFunc_le_lagrangian {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    {w s : Fin N → Fin p → ℝ} (hmem : (w, s) ∈ dualSubproblemSet M k)
    (y : Fin p → Fin N → ℝ) :
    dualFunc G X Y γ M k y ≤ lagrangian G X Y γ w y := by
  have hcont : Continuous fun q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) ↦
      lagrangian G X Y γ q.1 y :=
    (continuous_lagrangian_left G X Y γ y).comp continuous_fst
  exact csInf_le ((isCompact_dualSubproblemSet N p M k).image hcont).bddBelow
    ⟨(w, s), hmem, rfl⟩

/-- Unconditional weak Lagrangian duality: $\phi(y) \le z_{\mathrm{QIP}}$ for every dual
multiplier $y \in \mathbb{R}^{p \times N}$. -/
theorem dualFunc_le_qipOptVal {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (y : Fin p → Fin N → ℝ) :
    dualFunc G X Y γ M k y ≤ qipOptVal G X Y γ M k := by
  refine le_qipOptVal_of_forall hM fun w s hfeas ↦ ?_
  have hmem : (w, s) ∈ dualSubproblemSet M k := ⟨hfeas.2.2, hfeas.2.1⟩
  calc
    dualFunc G X Y γ M k y ≤ lagrangian G X Y γ w y :=
      dualFunc_le_lagrangian G X Y γ M k hmem y
    _ = qipObj X Y γ w := lagrangian_eq_qipObj_of_consensus X Y γ hfeas.1 y

/-- Exact saddle-point characterization of zero duality gap: if $(\hat{w}, \hat{s})$ is primal
optimal for `\eqref{eq: qip}` and $\hat{y}$ is a dual multiplier, then
$\phi(\hat{y}) = z_{\mathrm{QIP}}$ if and only if $(\hat{w}, \hat{s})$ minimizes the Lagrangian
$f(\cdot, \hat{y})$ over the sparsity-pattern big-M domain. -/
theorem zero_duality_gap_iff_saddle {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ : ℝ} {M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    {w_hat s_hat : Fin N → Fin p → ℝ}
    (hfeas : IsQipFeasible G M k w_hat s_hat)
    (hopt : qipObj X Y γ w_hat = qipOptVal G X Y γ M k)
    (y_hat : Fin p → Fin N → ℝ) :
    dualFunc G X Y γ M k y_hat = qipOptVal G X Y γ M k ↔
      ∀ (w s : Fin N → Fin p → ℝ), (w, s) ∈ dualSubproblemSet M k →
        lagrangian G X Y γ w_hat y_hat ≤ lagrangian G X Y γ w y_hat := by
  have hmem_hat : (w_hat, s_hat) ∈ dualSubproblemSet M k := ⟨hfeas.2.2, hfeas.2.1⟩
  have hlag_hat : lagrangian G X Y γ w_hat y_hat = qipOptVal G X Y γ M k := by
    rw [lagrangian_eq_qipObj_of_consensus X Y γ hfeas.1 y_hat, hopt]
  refine ⟨fun hgap w s hmem ↦ ?_, fun hmin ↦ ?_⟩
  · rw [hlag_hat, ← hgap]
    exact dualFunc_le_lagrangian G X Y γ M k hmem y_hat
  · refine le_antisymm (dualFunc_le_qipOptVal G X Y γ hM k y_hat) ?_
    rw [← hlag_hat]
    refine le_csInf ((nonempty_dualSubproblemSet N p hM k).image _) ?_
    rintro _ ⟨⟨w, s⟩, hmem, rfl⟩
    exact hmin w s hmem

end Duality

end Papers.arxiv_2204_00529
