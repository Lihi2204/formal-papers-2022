module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Bara, Paolo Turrini, Giulia
   Andrighetto, "Enabling Imitation-Based Cooperation in Dynamic Social Networks",
   arXiv:2202.03972 (v1), https://arxiv.org/abs/2202.03972. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# CANDY Framework: Graph Payoffs and Continuous-Time Mean-Field Dynamics

Formalization of Section 2 ("Theoretical Model" and "CANDY Framework") of
*Enabling Imitation-Based Cooperation in Dynamic Social Networks* (`arXiv:2202.03972v1`).

## Main declarations

* `modifiedLaplacian`: Modified Laplacian matrix $L' = c K - b A$ on a finite simple graph.
* `payoffVec`: Prisoner's Dilemma payoff vector $\bm{\pi} = -L' \bm{s}$.
* `cooperatorCount`, `avgPayoff`: Total cooperator count $C$ and average payoff $\bar{\pi}$.
* `avgPayoff_eq_dotProduct_deg`, `avgPayoff_eq_sum_adjMatrix`: Aggregate payoff identities.
* `expectedAvgPayoff`, `rateField`: Continuous-time expected payoff and transition-rate field.
* `hasDerivAt_cooperatorCount`, `hasDerivAt_expectedAvgPayoff`,
  `hasDerivAt_expectedAvgPayoff_of_symm`: Differential equations for $dC/dt$ and $d\bar{\pi}/dt$.
* `rateField_ode_mem_Icc`: Positive invariance of $[0, 1]$ under nonnegative transition-rate ODEs.

## Source correspondence

* `modifiedLaplacian`, `payoffVec`: `main.tex`
  (`eq:modified_laplacian`, `eq:payoff_vector`).
* `cooperatorCount`, `avgPayoff_eq_dotProduct_deg`, `avgPayoff_eq_sum_adjMatrix`:
  `main.tex` (`eq:C`, `eq:pibar`).
* `rateField`, `hasDerivAt_cooperatorCount`, `hasDerivAt_expectedAvgPayoff_of_symm`:
  `main.tex` (`eq:f_g-general`, `eq:f_s-general`,
  `eq:dcdt`, `eq:dpidt`).

## Formalization Notes

None in Section 2 (`arXiv:2202.03972v1`); note that `eq:dpidt` uses the undirected symmetry
$a_{ij} = a_{ji}$ and $f^g_{ij} = f^g_{ji}$ to rewrite $\tilde{s}_j$ and $f^s_j$ with index `i`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_03972

open Finset Matrix

section GraphPayoffs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The modified graph Laplacian $L' = c K - b A$ parameterized by neighbor benefit $b$ and
cooperation cost $c$ per neighbor. -/
def modifiedLaplacian (b c : ℝ) : Matrix V V ℝ :=
  c • G.degMatrix ℝ - b • G.adjMatrix ℝ

theorem modifiedLaplacian_def (b c : ℝ) :
    modifiedLaplacian G b c = c • G.degMatrix ℝ - b • G.adjMatrix ℝ :=
  rfl

@[simp]
theorem modifiedLaplacian_apply (b c : ℝ) (i j : V) :
    modifiedLaplacian G b c i j = c * G.degMatrix ℝ i j - b * G.adjMatrix ℝ i j := by
  simp [modifiedLaplacian_def]

/-- When $b = c = 1$, the modified Laplacian reduces to the standard graph Laplacian. -/
theorem modifiedLaplacian_one_one :
    modifiedLaplacian G 1 1 = G.lapMatrix ℝ := by
  simp [modifiedLaplacian_def, SimpleGraph.lapMatrix]

/-- The modified Laplacian of a simple graph is symmetric. -/
theorem isSymm_modifiedLaplacian (b c : ℝ) :
    (modifiedLaplacian G b c).IsSymm :=
  (G.isSymm_degMatrix ℝ).smul c |>.sub ((G.isSymm_adjMatrix (α := ℝ)).smul b)

/-- The Prisoner's Dilemma payoff vector $\bm{\pi} = -L' \bm{s}$ on a simple graph $G$
for strategy vector $s : V \to \mathbb{R}$. -/
def payoffVec (b c : ℝ) (s : V → ℝ) : V → ℝ :=
  -(modifiedLaplacian G b c *ᵥ s)

theorem payoffVec_def (b c : ℝ) (s : V → ℝ) :
    payoffVec G b c s = -(modifiedLaplacian G b c *ᵥ s) :=
  rfl

@[simp]
theorem payoffVec_apply (b c : ℝ) (s : V → ℝ) (i : V) :
    payoffVec G b c s i =
      b * ∑ j : V, G.adjMatrix ℝ i j * s j - c * (G.degree i : ℝ) * s i := by
  simp only [payoffVec_def, Pi.neg_apply, modifiedLaplacian_def, sub_mulVec, smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, SimpleGraph.degMatrix_mulVec_apply]
  have hAdj : (G.adjMatrix ℝ *ᵥ s) i = ∑ j : V, G.adjMatrix ℝ i j * s j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hAdj]
  ring

/-- Payoff of vertex `i` expressed directly as a sum over `G.neighborFinset i`. -/
theorem payoffVec_apply_neighborFinset (b c : ℝ) (s : V → ℝ) (i : V) :
    payoffVec G b c s i =
      b * ∑ j ∈ G.neighborFinset i, s j - c * (G.degree i : ℝ) * s i := by
  rw [payoffVec_apply]
  congr 2
  have hsum : ∑ j : V, G.adjMatrix ℝ i j * s j =
      ∑ j : V, (if G.Adj i j then s j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter, SimpleGraph.neighborFinset_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborSet]

/-- For a cooperator ($s_i = 1$), the payoff is $b$ times the sum of neighbor strategies minus
$c$ times the degree. -/
theorem payoffVec_apply_cooperator {s : V → ℝ} {i : V} (hs : s i = 1) (b c : ℝ) :
    payoffVec G b c s i = ∑ j ∈ G.neighborFinset i, (b * s j - c) := by
  rw [payoffVec_apply_neighborFinset, hs, mul_one, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]

/-- For a defector ($s_i = 0$), the payoff is $b$ times the sum of neighbor strategies. -/
theorem payoffVec_apply_defector {s : V → ℝ} {i : V} (hs : s i = 0) (b c : ℝ) :
    payoffVec G b c s i = b * ∑ j ∈ G.neighborFinset i, s j := by
  rw [payoffVec_apply_neighborFinset, hs, mul_zero, sub_zero]

/-- Total number (or expected number) of cooperators $C = \sum_{i \in V} s_i$. -/
def cooperatorCount {W : Type*} [Fintype W] (s : W → ℝ) : ℝ :=
  ∑ i : W, s i

theorem cooperatorCount_def {W : Type*} [Fintype W] (s : W → ℝ) :
    cooperatorCount s = ∑ i : W, s i :=
  rfl

/-- Average payoff per node $\bar{\pi} = \frac{1}{|V|} \sum_{i \in V} \pi_i$. -/
def avgPayoff (b c : ℝ) (s : V → ℝ) : ℝ :=
  (∑ i : V, payoffVec G b c s i) / (Fintype.card V : ℝ)

theorem avgPayoff_def (b c : ℝ) (s : V → ℝ) :
    avgPayoff G b c s = (∑ i : V, payoffVec G b c s i) / (Fintype.card V : ℝ) :=
  rfl

/-- Aggregate payoff identity in terms of vertex degrees:
$\bar{\pi} = \frac{b - c}{|V|} (\bm{k} \cdot \bm{s})$. -/
theorem avgPayoff_eq_dotProduct_deg (b c : ℝ) (s : V → ℝ) :
    avgPayoff G b c s =
      (b - c) / (Fintype.card V : ℝ) * ((fun i ↦ (G.degree i : ℝ)) ⬝ᵥ s) := by
  have hsymm : ∀ i j : V, G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := fun i j ↦ by
    have h := congr_fun (congr_fun (G.isSymm_adjMatrix (α := ℝ)).eq j) i
    simpa [Matrix.transpose_apply] using h
  have hdouble :
      ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s j = ∑ j : V, (G.degree j : ℝ) * s j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ i : V, G.adjMatrix ℝ i j * s j = (∑ i : V, G.adjMatrix ℝ j i) * s j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsymm i j]
      _ = (G.degree j : ℝ) * s j := by
        congr 1
        simp_rw [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]
  rw [avgPayoff_def]
  simp_rw [payoffVec_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hdouble]
  have hsum : b * ∑ j : V, (G.degree j : ℝ) * s j - ∑ i : V, c * (G.degree i : ℝ) * s i =
      (b - c) * ((fun i ↦ (G.degree i : ℝ)) ⬝ᵥ s) := by
    have hcsum : ∑ i : V, c * (G.degree i : ℝ) * s i =
        c * ∑ i : V, (G.degree i : ℝ) * s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcsum, dotProduct]
    ring
  rw [hsum]
  ring

/-- Aggregate payoff identity in terms of the adjacency matrix:
$\bar{\pi} = \frac{b - c}{|V|} \sum_{i, j \in V} a_{ij} s_j$. -/
theorem avgPayoff_eq_sum_adjMatrix (b c : ℝ) (s : V → ℝ) :
    avgPayoff G b c s =
      (b - c) / (Fintype.card V : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * s j := by
  have hsymm : ∀ i j : V, G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := fun i j ↦ by
    have h := congr_fun (congr_fun (G.isSymm_adjMatrix (α := ℝ)).eq j) i
    simpa [Matrix.transpose_apply] using h
  rw [avgPayoff_eq_dotProduct_deg, dotProduct]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (G.degree j : ℝ) * s j = (∑ i : V, G.adjMatrix ℝ j i) * s j := by
      congr 1
      simp_rw [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]
    _ = ∑ i : V, G.adjMatrix ℝ i j * s j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsymm i j]

end GraphPayoffs

section MeanFieldCandy

variable {V : Type*}

/-- Predicate stating that every entry of a strategy vector is binary (`0` or `1`). -/
def IsBinaryVec (s : V → ℝ) : Prop :=
  ∀ i : V, s i = 0 ∨ s i = 1

@[simp]
theorem isBinaryVec_iff {s : V → ℝ} :
    IsBinaryVec s ↔ ∀ i : V, s i = 0 ∨ s i = 1 :=
  Iff.rfl

theorem IsBinaryVec.mul_self {s : V → ℝ} (hs : IsBinaryVec s) (i : V) :
    s i * s i = s i := by
  rcases hs i with h | h <;> simp [h]

theorem IsBinaryVec.sq_eq_self {s : V → ℝ} (hs : IsBinaryVec s) (i : V) :
    s i ^ 2 = s i := by
  simpa [sq] using hs.mul_self i

/-- Predicate stating that every strategy probability lies in `[0, 1]`. -/
def InUnitIntervalVec (s : V → ℝ) : Prop :=
  ∀ i : V, s i ∈ Set.Icc (0 : ℝ) 1

@[simp]
theorem inUnitIntervalVec_iff {s : V → ℝ} :
    InUnitIntervalVec s ↔ ∀ i : V, s i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

theorem IsBinaryVec.inUnitIntervalVec {s : V → ℝ} (hs : IsBinaryVec s) :
    InUnitIntervalVec s := fun i ↦ by
  rcases hs i with h | h <;> simp [h]

/-- Predicate stating that every expected adjacency entry lies in `[0, 1]`. -/
def InUnitIntervalMat (A : Matrix V V ℝ) : Prop :=
  ∀ i j : V, A i j ∈ Set.Icc (0 : ℝ) 1

@[simp]
theorem inUnitIntervalMat_iff {A : Matrix V V ℝ} :
    InUnitIntervalMat A ↔ ∀ i j : V, A i j ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Predicate stating that an expected adjacency matrix is symmetric with zero diagonal
(corresponding to an undirected simple graph with no self-loops). -/
def IsZeroDiagSymm (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ ∀ i : V, A i i = 0

@[simp]
theorem isZeroDiagSymm_iff {A : Matrix V V ℝ} :
    IsZeroDiagSymm A ↔ A.IsSymm ∧ ∀ i : V, A i i = 0 :=
  Iff.rfl

theorem inUnitIntervalMat_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    InUnitIntervalMat (G.adjMatrix ℝ) := fun i j ↦ by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem isZeroDiagSymm_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsZeroDiagSymm (G.adjMatrix ℝ) :=
  ⟨G.isSymm_adjMatrix, fun i ↦ by simp⟩

variable [Fintype V]

/-- Mean degree $k_i = \sum_{j \in V} \tilde{a}_{ij}$ of vertex `i` under expected adjacency
matrix `A`. -/
def meanDegree (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j : V, A i j

theorem meanDegree_def (A : Matrix V V ℝ) (i : V) :
    meanDegree A i = ∑ j : V, A i j :=
  rfl

theorem meanDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    meanDegree (G.adjMatrix ℝ) i = G.degree i := by
  simp_rw [meanDegree_def, SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]

/-- Mean-field expected average payoff
$\bar{\pi}(\tilde{A}, \tilde{s}) = \frac{b - c}{|V|} \sum_{i, j \in V} \tilde{a}_{ij} \tilde{s}_j$.
-/
def expectedAvgPayoff (A : Matrix V V ℝ) (b c : ℝ) (s : V → ℝ) : ℝ :=
  (b - c) / (Fintype.card V : ℝ) * ∑ i : V, ∑ j : V, A i j * s j

theorem expectedAvgPayoff_def (A : Matrix V V ℝ) (b c : ℝ) (s : V → ℝ) :
    expectedAvgPayoff A b c s =
      (b - c) / (Fintype.card V : ℝ) * ∑ i : V, ∑ j : V, A i j * s j :=
  rfl

theorem expectedAvgPayoff_adjMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c : ℝ) (s : V → ℝ) :
    expectedAvgPayoff (G.adjMatrix ℝ) b c s = avgPayoff G b c s :=
  (avgPayoff_eq_sum_adjMatrix G b c s).symm

/-- Canonical Markov transition-rate vector field
$r_{01}(1 - x) - r_{10} x$ appearing in Eqs. `eq:f_g-general` and `eq:f_s-general`. -/
def rateField (r₀₁ r₁₀ x : ℝ) : ℝ :=
  r₀₁ * (1 - x) - r₁₀ * x

theorem rateField_def (r₀₁ r₁₀ x : ℝ) :
    rateField r₀₁ r₁₀ x = r₀₁ * (1 - x) - r₁₀ * x :=
  rfl

theorem rateField_nonneg_at_zero {r₀₁ r₁₀ : ℝ} (h₀₁ : 0 ≤ r₀₁) :
    0 ≤ rateField r₀₁ r₁₀ 0 := by
  simpa [rateField_def] using h₀₁

theorem rateField_nonpos_at_one {r₀₁ r₁₀ : ℝ} (h₁₀ : 0 ≤ r₁₀) :
    rateField r₀₁ r₁₀ 1 ≤ 0 := by
  simp [rateField_def, h₁₀]

/-- Positive invariance of `[0, 1]` under any transition-rate ODE with nonnegative rates on
`[0, ∞)`. -/
theorem rateField_ode_mem_Icc {x r₀₁ r₁₀ : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (rateField (r₀₁ t) (r₁₀ t) (x t)) t)
    (hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hr₀₁ : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r₀₁ t)
    (hr₁₀ : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r₁₀ t) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ Set.Icc (0 : ℝ) 1 := by
  have hupper : ∀ t ∈ Set.Ici (0 : ℝ), x t ≤ 1 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hx_cont
      (fun t ht ↦ (hx_deriv t ht).hasDerivWithinAt) hx0.2
      (fun t ht hgt ↦ by
        rw [rateField_def]
        have h1 : r₀₁ t * (1 - x t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hr₀₁ t ht) (by linarith)
        have h2 : 0 ≤ r₁₀ t * x t := mul_nonneg (hr₁₀ t ht) (by linarith)
        linarith)
  have hlower : ∀ t ∈ Set.Ici (0 : ℝ), -x t ≤ 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hx_cont.neg
      (fun t ht ↦ (hx_deriv t ht).neg.hasDerivWithinAt) (by linarith [hx0.1])
      (fun t ht hgt ↦ by
        rw [rateField_def]
        have hxlt : x t < 0 := by linarith
        have h1 : 0 ≤ r₀₁ t * (1 - x t) :=
          mul_nonneg (hr₀₁ t ht) (by linarith)
        have h2 : r₁₀ t * x t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hr₁₀ t ht) hxlt.le
        linarith)
  intro t ht
  exact ⟨by linarith [hlower t ht], hupper t ht⟩

/-- Derivative of total expected cooperators $dC/dt = \sum_{i \in V} f^s_i$ (Eq. `eq:dcdt`). -/
theorem hasDerivAt_cooperatorCount {s fs : ℝ → V → ℝ} {t : ℝ}
    (hs : ∀ i : V, HasDerivAt (fun τ ↦ s τ i) (fs t i) t) :
    HasDerivAt (fun τ ↦ cooperatorCount (s τ)) (∑ i : V, fs t i) t := by
  simpa [cooperatorCount_def] using HasDerivAt.fun_sum fun i _ ↦ hs i

/-- General derivative of expected average payoff $\bar{\pi}(t)$ without assuming symmetry of `A`
or `fg`. -/
theorem hasDerivAt_expectedAvgPayoff {A fg : ℝ → Matrix V V ℝ} {s fs : ℝ → V → ℝ}
    (b c : ℝ) {t : ℝ}
    (hA : ∀ i j : V, HasDerivAt (fun τ ↦ A τ i j) (fg t i j) t)
    (hs : ∀ i : V, HasDerivAt (fun τ ↦ s τ i) (fs t i) t) :
    HasDerivAt (fun τ ↦ expectedAvgPayoff (A τ) b c (s τ))
      ((b - c) / (Fintype.card V : ℝ) *
        ∑ i : V, ∑ j : V, (fg t i j * s t j + A t i j * fs t j)) t := by
  simp only [expectedAvgPayoff_def]
  refine HasDerivAt.const_mul ((b - c) / (Fintype.card V : ℝ)) ?_
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact (hA i j).mul (hs j)

/-- Derivative of expected average payoff $\bar{\pi}(t)$ for undirected (symmetric) adjacency
matrix and vector field, matching Eq. `eq:dpidt`:
$\frac{d\bar{\pi}}{dt} = \frac{b-c}{|V|} \sum_{i,j} (f^g_{ij} \tilde{s}_i + \tilde{a}_{ij} f^s_i)$.
-/
theorem hasDerivAt_expectedAvgPayoff_of_symm {A fg : ℝ → Matrix V V ℝ} {s fs : ℝ → V → ℝ}
    (b c : ℝ) {t : ℝ}
    (hA : ∀ i j : V, HasDerivAt (fun τ ↦ A τ i j) (fg t i j) t)
    (hs : ∀ i : V, HasDerivAt (fun τ ↦ s τ i) (fs t i) t)
    (hAsymm : (A t).IsSymm) (hfgsymm : (fg t).IsSymm) :
    HasDerivAt (fun τ ↦ expectedAvgPayoff (A τ) b c (s τ))
      ((b - c) / (Fintype.card V : ℝ) *
        ∑ i : V, ∑ j : V, (fg t i j * s t i + A t i j * fs t i)) t := by
  have hraw := hasDerivAt_expectedAvgPayoff b c hA hs
  convert hraw using 2
  have h1 : ∑ i : V, ∑ j : V, fg t i j * s t i = ∑ i : V, ∑ j : V, fg t i j * s t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hfg : fg t j i = fg t i j := by
      have h := congr_fun (congr_fun hfgsymm.eq i) j
      simpa [Matrix.transpose_apply] using h
    rw [hfg]
  have h2 : ∑ i : V, ∑ j : V, A t i j * fs t i = ∑ i : V, ∑ j : V, A t i j * fs t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hAt : A t j i = A t i j := by
      have h := congr_fun (congr_fun hAsymm.eq i) j
      simpa [Matrix.transpose_apply] using h
    rw [hAt]
  simp only [Finset.sum_add_distrib]
  rw [h1, h2]

end MeanFieldCandy

end Papers.arxiv_2202_03972
