module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
   solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs", arXiv:2202.09546,
   https://arxiv.org/abs/2202.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2202_09546.WeightedGraphSobolev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# First Bogomol'nyi-Prasad-Sommerfeld System on Finite Weighted Graphs

This module formalizes under standard Lean axioms the analysis of the first coupled
Bogomol'nyi-Prasad-Sommerfeld (BPS) vortex system on a connected finite weighted graph from
Section 2 and Section 3 of Yuanyang Hu's paper (`arXiv:2202.09546v2`, `BPSairxiv.tex`).

Given a finite graph $G = (V, E)$ with vertex measure $\mu : V \to (0, \infty)$, symmetric positive
edge weights $w_{xy} > 0$, component count $l \in \mathbb{N}$, vortex multiplicities
$N_1, \dots, N_l$, and vortex points $p_{j,s} \in V$, the first BPS system reads
$$
  \Delta u_j = e^{u_j} + \sum_{i=1}^l e^{u_i} - (l + 1) + 4\pi \sum_{s=1}^{N_j} \delta_{p_{j,s}},
  \qquad j = 1, \dots, l.
$$

## Main declarations

* `Papers.arxiv_2202_09546.IsFirstBPSSolution`,
  `Papers.arxiv_2202_09546.firstBackground`,
  `Papers.arxiv_2202_09546.IsFirstTransformedSolution`,
  `Papers.arxiv_2202_09546.isFirstBPSSolution_add_iff`: the first BPS vortex system, its
  componentwise mean-zero Green background $u^0$, and the background-subtracted system for
  $v = u - u^0$.
* `Papers.arxiv_2202_09546.firstIntegralConst`,
  `Papers.arxiv_2202_09546.graphIntegral_exp_of_isFirstBPSSolution`,
  `Papers.arxiv_2202_09546.firstIntegralConst_pos_of_isFirstBPSSolution`,
  `Papers.arxiv_2202_09546.firstBPS_lt_of_exists_solution`,
  `Papers.arxiv_2202_09546.firstBPS_sup_lt_of_exists_solution`: weighted exponential integral
  identity $\int_V e^{u_j}\,d\mu = K_j$ and necessary vortex bounds.
* `Papers.arxiv_2202_09546.firstCouplingMatrix`,
  `Papers.arxiv_2202_09546.firstCholeskyMatrix`,
  `Papers.arxiv_2202_09546.firstCholeskyMatrix_mul_transpose`,
  `Papers.arxiv_2202_09546.isUnit_det_firstCholeskyMatrix`,
  `Papers.arxiv_2202_09546.firstPhiVector`,
  `Papers.arxiv_2202_09546.firstGVector`,
  `Papers.arxiv_2202_09546.sum_volume_inv_transpose_firstGVector_eq_firstIntegralConst`,
  `Papers.arxiv_2202_09546.IsFirstCholeskySolution`,
  `Papers.arxiv_2202_09546.firstEnergyFunctional`: explicit lower-triangular Cholesky
  factorization $A = B B^T$, Cholesky-transformed system, and coercive variational functional
  $I(\mathbf{q})$.
* `Papers.arxiv_2202_09546.exists_firstBPSSolution_of_bound`,
  `Papers.arxiv_2202_09546.firstBPSSolution_unique`,
  `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_iff`,
  `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_iff_of_const_vortex`,
  `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_fin1_iff`: sharp existence, uniqueness,
  necessary and sufficient characterization, and equal-multiplicity / single-component recovery.
* `Papers.arxiv_2202_09546.firstBPS_max_bound_not_sufficient_counterexample`,
  `Papers.arxiv_2202_09546.existsUnique_firstBPSSolution_k3_example`: explicit $l = 2$
  counterexample on $K_3$ to sufficiency of the uncoupled maximum bound and non-vacuous existence
  witness on $K_3$.

## Source correspondence

* Section 2 first BPS equation (Eq. (3), `BPSairxiv.tex:117–120`) and Theorem 2.1
  (`BPSairxiv.tex:132–134`): `IsFirstBPSSolution`, `existsUnique_firstBPSSolution_iff`,
  `existsUnique_firstBPSSolution_iff_of_const_vortex`, `existsUnique_firstBPSSolution_fin1_iff`.
* Section 3 Green background (Eq. (7), `BPSairxiv.tex:169–172`) and transformed equation (Eq. (8),
  `BPSairxiv.tex:174–176`): `firstBackground`, `graphLaplacian_firstBackground`,
  `IsFirstTransformedSolution`, `isFirstBPSSolution_add_iff`.
* Section 3 integral identity (Eq. (11), `BPSairxiv.tex:201–203`) and necessary condition
  (Lemma 3.1, `BPSairxiv.tex:179–181`): `firstIntegralConst`,
  `graphIntegral_exp_of_isFirstBPSSolution`, `firstBPS_lt_of_exists_solution`,
  `firstBPS_sup_lt_of_exists_solution`.
* Section 3 Cholesky factorization, transformed PDE (Eqs. (12)–(20), `BPSairxiv.tex:232–297`),
  energy functional $I(\mathbf{q})$ (Eq. (21), `BPSairxiv.tex:300–305`), and existence (Lemma 3.2,
  `BPSairxiv.tex:227–229`): `firstCouplingMatrix`, `firstCholeskyMatrix`,
  `firstCholeskyMatrix_mul_transpose`, `IsFirstCholeskySolution`, `firstEnergyFunctional`,
  `exists_firstBPSSolution_of_bound`.
* Section 3 uniqueness (`BPSairxiv.tex:374`): `firstBPSSolution_unique`.

## Formalization Notes

In `arXiv:2202.09546v2` (`BPSairxiv.tex`), integrating Eq. (8) (`BPSairxiv.tex:174–176`) over $V$
yields Eq. (11) (`BPSairxiv.tex:201–203`):
$$
  \int_V e^{u_j}\,d\mu = |V| - 4\pi N_j + \frac{4\pi}{l + 1} \sum_{i=1}^l N_i =: K_j,
  \qquad j = 1, \dots, l.
$$
Coercivity of the variational functional $I(\mathbf{q})$ and existence of a solution hold if and
only if $K_j > 0$ for every $j = 1, \dots, l$, equivalently
$$
  N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i, \qquad j = 1, \dots, l.
$$
Summing $K_i > 0$ over $i = 1, \dots, l$ shows that $K_j > 0$ for all $j$ implies the weaker bound
$\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ stated in Lemma 3.1 (`BPSairxiv.tex:179–181`).
In the proof of Lemma 3.2 (`BPSairxiv.tex:227–229`, line 330) and the sufficiency half of
Theorem 2.1 (`BPSairxiv.tex:132–134`), the converse implication from
$\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$ to $K_i > 0$ holds when $N_1 = \dots = N_l$
(in particular for $l = 1$), but does not hold in general for $l \ge 2$: on $K_3$ with $l = 2$,
constant vertex weight $\mu \equiv 10/3$ ($|V| = 10$), unit edge weights, $(N_1, N_2) = (2, 1)$,
and distinct vortex vertices, $\max\{N_1, N_2\} = 2 < \frac{30}{4\pi}$, yet
$K_1 = 10 - 4\pi < 0$, so no solution exists (`firstBPS_max_bound_not_sufficient_counterexample`).
We formalize both the sharp componentwise characterization (`existsUnique_firstBPSSolution_iff`)
and the equal-multiplicity / $l = 1$ specializations
(`existsUnique_firstBPSSolution_iff_of_const_vortex`, `existsUnique_firstBPSSolution_fin1_iff`).
Also, `BPSairxiv.tex:250` writes $i < j$ instead of $j < i$ in the piecewise formula for the
lower-triangular Cholesky matrix $B$ (as confirmed by $B^{-1}$ on `BPSairxiv.tex:257–263` and
Eqs. (18)–(20) on `BPSairxiv.tex:281–296`).
-/

public section

namespace Papers.arxiv_2202_09546

open scoped Matrix

/-! ### First BPS system, Green background, and background-subtracted system -/

/-- Pointwise solution predicate for the first $l$-component BPS vortex system
$\Delta u_j(x) = e^{u_j(x)} + \sum_{i=1}^l e^{u_i(x)} - (l + 1)
  + 4\pi \sum_{s=1}^{N_j} \delta_{p_{j,s}}(x)$ on a finite weighted graph. -/
def IsFirstBPSSolution {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ)
    (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V)
    (u : Fin l → V → ℝ) : Prop :=
  ∀ (j : Fin l) (x : V),
    graphLaplacian G μ w (u j) x =
      Real.exp (u j x) + (∑ i : Fin l, Real.exp (u i x)) - ((l : ℝ) + 1) +
        4 * Real.pi * ∑ s : Fin (N j), diracMass μ (p j s) x

theorem isFirstBPSSolution_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ)
    (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V)
    (u : Fin l → V → ℝ) :
    IsFirstBPSSolution G μ w N p u =
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (u j) x =
          Real.exp (u j x) + (∑ i : Fin l, Real.exp (u i x)) - ((l : ℝ) + 1) +
            4 * Real.pi * ∑ s : Fin (N j), diracMass μ (p j s) x := by
  rfl

@[simp, grind =]
theorem isFirstBPSSolution_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : V → ℝ}
    {w : V → V → ℝ} {l : ℕ} {N : Fin l → ℕ} {p : (j : Fin l) → Fin (N j) → V}
    {u : Fin l → V → ℝ} :
    IsFirstBPSSolution G μ w N p u ↔
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (u j) x =
          Real.exp (u j x) + (∑ i : Fin l, Real.exp (u i x)) - ((l : ℝ) + 1) +
            4 * Real.pi * ∑ s : Fin (N j), diracMass μ (p j s) x := by
  rfl

/-- Componentwise mean-zero Green background potential $u_j^0$ solving
$\Delta u_j^0 = 4\pi \sum_{s=1}^{N_j} \delta_{p_{j,s}} - \frac{4\pi N_j}{|V|}$ for each
$j \in \{1, \dots, l\}$. -/
noncomputable def firstBackground {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) (j : Fin l) : V → ℝ :=
  greenBackground G hG hμ hw_symm hw_pos (p j)

theorem firstBackground_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) (j : Fin l) :
    firstBackground G hG hμ hw_symm hw_pos N p j =
      greenBackground G hG hμ hw_symm hw_pos (p j) := by
  rfl

@[simp, grind =]
theorem graphIntegral_firstBackground {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) (j : Fin l) :
    graphIntegral μ (firstBackground G hG hμ hw_symm hw_pos N p j) = 0 := by
  rw [firstBackground_def, graphIntegral_greenBackground]

/-- Each component $u_j^0$ of `firstBackground` solves the discrete vortex Poisson equation
$\Delta u_j^0(x) = 4\pi \sum_{s=1}^{N_j} \delta_{p_{j,s}}(x) - \frac{4\pi N_j}{|V|}$. -/
theorem graphLaplacian_firstBackground {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) (j : Fin l) (x : V) :
    graphLaplacian G μ w (firstBackground G hG hμ hw_symm hw_pos N p j) x =
      4 * Real.pi * (∑ s : Fin (N j), diracMass μ (p j s) x) -
        4 * Real.pi * (N j : ℝ) / graphVolume μ := by
  rw [firstBackground_def, graphLaplacian_greenBackground, vortexSource_def]

/-- Uniqueness of the background potential up to a constant vector: any tuple $u^1$ satisfying the
same discrete vortex Poisson equations differs from `firstBackground` by a constant vector
$C \in \mathbb{R}^l$. -/
theorem exists_const_of_graphLaplacian_eq_firstBackground {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) {u₁ : Fin l → V → ℝ}
    (hu₁ : ∀ (j : Fin l) (x : V),
      graphLaplacian G μ w (u₁ j) x =
        4 * Real.pi * (∑ s : Fin (N j), diracMass μ (p j s) x) -
          4 * Real.pi * (N j : ℝ) / graphVolume μ) :
    ∃ C : Fin l → ℝ, ∀ (j : Fin l) (x : V),
      u₁ j x - firstBackground G hG hμ hw_symm hw_pos N p j x = C j := by
  have hcomp : ∀ j : Fin l, ∃ c : ℝ, ∀ x : V,
      u₁ j x - firstBackground G hG hμ hw_symm hw_pos N p j x = c := fun j ↦
    exists_const_of_graphLaplacian_eq hG hμ hw_symm hw_pos fun x ↦ by
      rw [hu₁ j x, graphLaplacian_firstBackground]
  choose C hC using hcomp
  exact ⟨C, hC⟩

/-- Pointwise solution predicate for the background-subtracted first BPS system
$\Delta v_j(x) = e^{u_j^0(x) + v_j(x)} + \sum_{i=1}^l e^{u_i^0(x) + v_i(x)} - (l + 1)
  + \frac{4\pi N_j}{|V|}$. -/
def IsFirstTransformedSolution {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ)
    (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (v : Fin l → V → ℝ) : Prop :=
  ∀ (j : Fin l) (x : V),
    graphLaplacian G μ w (v j) x =
      Real.exp (u₀ j x + v j x) + (∑ i : Fin l, Real.exp (u₀ i x + v i x)) -
        ((l : ℝ) + 1) + 4 * Real.pi * (N j : ℝ) / graphVolume μ

theorem isFirstTransformedSolution_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (v : Fin l → V → ℝ) :
    IsFirstTransformedSolution G μ w N u₀ v =
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (v j) x =
          Real.exp (u₀ j x + v j x) + (∑ i : Fin l, Real.exp (u₀ i x + v i x)) -
            ((l : ℝ) + 1) + 4 * Real.pi * (N j : ℝ) / graphVolume μ := by
  rfl

@[simp, grind =]
theorem isFirstTransformedSolution_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} {l : ℕ} {N : Fin l → ℕ} {u₀ : Fin l → V → ℝ}
    {v : Fin l → V → ℝ} :
    IsFirstTransformedSolution G μ w N u₀ v ↔
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (v j) x =
          Real.exp (u₀ j x + v j x) + (∑ i : Fin l, Real.exp (u₀ i x + v i x)) -
            ((l : ℝ) + 1) + 4 * Real.pi * (N j : ℝ) / graphVolume μ := by
  rfl

/-- Decomposing $u_j = u_j^0 + v_j$ around `firstBackground` transforms `IsFirstBPSSolution`
equivalently into `IsFirstTransformedSolution`. -/
theorem isFirstBPSSolution_add_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) (v : Fin l → V → ℝ) :
    IsFirstBPSSolution G μ w N p
        (fun j x ↦ firstBackground G hG hμ hw_symm hw_pos N p j x + v j x) ↔
      IsFirstTransformedSolution G μ w N
        (firstBackground G hG hμ hw_symm hw_pos N p) v := by
  simp only [isFirstBPSSolution_iff, isFirstTransformedSolution_iff]
  refine ⟨fun hu j x ↦ ?_, fun hv j x ↦ ?_⟩
  · have h := hu j x
    rw [graphLaplacian_add, graphLaplacian_firstBackground] at h
    linarith
  · rw [graphLaplacian_add, graphLaplacian_firstBackground, hv j x]
    ring

/-! ### Exponential integral identity and necessary vortex bounds -/

/-- Componentwise exponential integral constant
$K_j = |V| - 4\pi N_j + \frac{4\pi}{l + 1} \sum_{i=1}^l N_i$ for the first BPS system. -/
noncomputable def firstIntegralConst {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) : ℝ :=
  graphVolume μ - 4 * Real.pi * (N j : ℝ) +
    (4 * Real.pi / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ)

theorem firstIntegralConst_def {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) :
    firstIntegralConst μ N j =
      graphVolume μ - 4 * Real.pi * (N j : ℝ) +
        (4 * Real.pi / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
  rfl

/-- Strict positivity $K_j > 0$ is equivalent to the sharp componentwise vortex bound
$N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$. -/
theorem firstIntegralConst_pos_iff {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) :
    0 < firstIntegralConst μ N j ↔
      (N j : ℝ) < graphVolume μ / (4 * Real.pi) +
        (1 / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hfactor : firstIntegralConst μ N j =
      (4 * Real.pi) * ((graphVolume μ / (4 * Real.pi) +
        (1 / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ)) - (N j : ℝ)) := by
    rw [firstIntegralConst_def]
    field_simp [hpi.ne', hl.ne']
    ring
  rw [hfactor, mul_pos_iff_of_pos_left hpi, sub_pos]

/-- Sum of the exponential integral constants across all components:
$\sum_{i=1}^l K_i = l |V| - \frac{4\pi}{l + 1} \sum_{i=1}^l N_i$. -/
theorem sum_firstIntegralConst {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) :
    (∑ i : Fin l, firstIntegralConst μ N i) =
      (l : ℝ) * graphVolume μ -
        (4 * Real.pi / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
  have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
  simp only [firstIntegralConst_def, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  field_simp [hl]
  ring

private lemma eq_firstIntegralConst_of_linear_balance {V : Type*} [Fintype V]
    (μ : V → ℝ) {l : ℕ} (N : Fin l → ℕ) {E : Fin l → ℝ}
    (hcomp : ∀ k : Fin l,
      E k + (∑ i : Fin l, E i) - ((l : ℝ) + 1) * graphVolume μ +
        4 * Real.pi * (N k : ℝ) = 0)
    (j : Fin l) :
    E j = firstIntegralConst μ N j := by
  have hsum : (∑ k : Fin l, (E k + (∑ i : Fin l, E i) - ((l : ℝ) + 1) * graphVolume μ +
      4 * Real.pi * (N k : ℝ))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hcomp k
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hsumE : (∑ i : Fin l, E i) =
      (l : ℝ) * graphVolume μ - (4 * Real.pi / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
    have hmul : ((l : ℝ) + 1) * (∑ i : Fin l, E i) =
        ((l : ℝ) + 1) * (l : ℝ) * graphVolume μ -
          4 * Real.pi * ∑ i : Fin l, (N i : ℝ) := by linarith
    calc
      (∑ i : Fin l, E i) = (((l : ℝ) + 1) * ∑ i : Fin l, E i) / ((l : ℝ) + 1) := by
        field_simp [hl_pos.ne']
      _ = (((l : ℝ) + 1) * (l : ℝ) * graphVolume μ -
            4 * Real.pi * ∑ i : Fin l, (N i : ℝ)) / ((l : ℝ) + 1) := by rw [hmul]
      _ = (l : ℝ) * graphVolume μ -
            (4 * Real.pi / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
        field_simp [hl_pos.ne']
  rw [firstIntegralConst_def]
  linarith [hcomp j]

/-- Integrating the first BPS system over $V$ yields
$\int_V e^{u_j}\,d\mu = |V| - 4\pi N_j + \frac{4\pi}{l + 1} \sum_{i=1}^l N_i = K_j$ for every
component $j$. -/
theorem graphIntegral_exp_of_isFirstBPSSolution {V : Type*} [Fintype V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} {N : Fin l → ℕ}
    {p : (j : Fin l) → Fin (N j) → V} {u : Fin l → V → ℝ}
    (hu : IsFirstBPSSolution G μ w N p u) (j : Fin l) :
    graphIntegral μ (fun x ↦ Real.exp (u j x)) = firstIntegralConst μ N j := by
  refine eq_firstIntegralConst_of_linear_balance μ N
    (E := fun i ↦ graphIntegral μ (fun x ↦ Real.exp (u i x))) (fun k ↦ ?_) j
  have hint : graphIntegral μ (graphLaplacian G μ w (u k)) = 0 :=
    graphIntegral_graphLaplacian G hμ hw_symm (u k)
  rw [funext (hu k), graphIntegral_add, graphIntegral_sub, graphIntegral_add, graphIntegral_sum,
    graphIntegral_const, graphIntegral_const_mul, graphIntegral_sum_diracMass hμ (p k)] at hint
  exact hint

/-- Integrating the transformed first BPS system over $V$ yields
$\int_V e^{u_j^0 + v_j}\,d\mu = K_j$ for every component $j$. -/
theorem graphIntegral_exp_of_isFirstTransformedSolution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} {N : Fin l → ℕ} {u₀ v : Fin l → V → ℝ}
    (hv : IsFirstTransformedSolution G μ w N u₀ v) (j : Fin l) :
    graphIntegral μ (fun x ↦ Real.exp (u₀ j x + v j x)) = firstIntegralConst μ N j := by
  refine eq_firstIntegralConst_of_linear_balance μ N
    (E := fun i ↦ graphIntegral μ (fun x ↦ Real.exp (u₀ i x + v i x))) (fun k ↦ ?_) j
  have hint : graphIntegral μ (graphLaplacian G μ w (v k)) = 0 :=
    graphIntegral_graphLaplacian G hμ hw_symm (v k)
  rw [funext (hv k), graphIntegral_add, graphIntegral_sub, graphIntegral_add, graphIntegral_sum,
    graphIntegral_const, graphIntegral_const,
    div_mul_cancel₀ _ (graphVolume_ne_zero hμ)] at hint
  exact hint

/-- On a nonempty finite weighted graph, any solution of the first BPS system satisfies
$K_j > 0$ for every component $j$. -/
theorem firstIntegralConst_pos_of_isFirstBPSSolution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} {N : Fin l → ℕ}
    {p : (j : Fin l) → Fin (N j) → V} {u : Fin l → V → ℝ}
    (hu : IsFirstBPSSolution G μ w N p u) (j : Fin l) :
    0 < firstIntegralConst μ N j := by
  rw [← graphIntegral_exp_of_isFirstBPSSolution hμ hw_symm hu j]
  exact graphIntegral_pos_of_pos hμ fun x ↦ Real.exp_pos (u j x)

/-- Sharp necessary vortex bound for the first BPS system: if a solution exists, then
$N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$ for every component $j$. -/
theorem firstBPS_sharp_bound_of_exists_solution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} {N : Fin l → ℕ}
    {p : (j : Fin l) → Fin (N j) → V} (hex : ∃ u, IsFirstBPSSolution G μ w N p u)
    (j : Fin l) :
    (N j : ℝ) < graphVolume μ / (4 * Real.pi) +
      (1 / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
  obtain ⟨u, hu⟩ := hex
  exact (firstIntegralConst_pos_iff μ N j).mp
    (firstIntegralConst_pos_of_isFirstBPSSolution hμ hw_symm hu j)

/-- Necessary uncoupled vortex bound: if the first BPS system admits a solution on a nonempty
finite weighted graph, then $N_j < \frac{l + 1}{4\pi} |V|$ for every component $j$. -/
theorem firstBPS_lt_of_exists_solution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} {N : Fin l → ℕ}
    {p : (j : Fin l) → Fin (N j) → V} (hex : ∃ u, IsFirstBPSSolution G μ w N p u)
    (j : Fin l) :
    (N j : ℝ) < (((l : ℝ) + 1) / (4 * Real.pi)) * graphVolume μ := by
  obtain ⟨u, hu⟩ := hex
  have hK : ∀ i : Fin l, 0 < firstIntegralConst μ N i :=
    firstIntegralConst_pos_of_isFirstBPSSolution hμ hw_symm hu
  have hsum_pos : 0 < ∑ i : Fin l, firstIntegralConst μ N i :=
    Finset.sum_pos (fun i _ ↦ hK i) ⟨j, Finset.mem_univ j⟩
  rw [sum_firstIntegralConst] at hsum_pos
  have hj_pos : 0 < firstIntegralConst μ N j := hK j
  rw [firstIntegralConst_def] at hj_pos
  have hmul : 4 * Real.pi * (N j : ℝ) < ((l : ℝ) + 1) * graphVolume μ := by linarith
  have hpi : 0 < 4 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpi, mul_comm]
  linarith

/-- Necessary maximum vortex bound for $l > 0$: if the first BPS system admits a solution, then
$\max_{1 \le j \le l} N_j < \frac{l + 1}{4\pi} |V|$. -/
theorem firstBPS_sup_lt_of_exists_solution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} (hl : 0 < l) {N : Fin l → ℕ}
    {p : (j : Fin l) → Fin (N j) → V} (hex : ∃ u, IsFirstBPSSolution G μ w N p u) :
    ((Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ N : ℕ) : ℝ) <
      (((l : ℝ) + 1) / (4 * Real.pi)) * graphVolume μ := by
  obtain ⟨j, _, hj_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ N
  rw [hj_eq]
  exact firstBPS_lt_of_exists_solution hμ hw_symm hex j

/-! ### Coupling matrix $A$, Cholesky factor $B$, transformed PDE, and energy functional -/

/-- Symmetric $l \times l$ coupling matrix $A = I_l + \mathbf{1}\mathbf{1}^T$ with diagonal entries
$2$ and off-diagonal entries $1$. -/
def firstCouplingMatrix (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

theorem firstCouplingMatrix_def (l : ℕ) :
    firstCouplingMatrix l = Matrix.of fun i j ↦ if i = j then 2 else 1 := by
  rfl

@[simp, grind =]
theorem firstCouplingMatrix_apply (l : ℕ) (i j : Fin l) :
    firstCouplingMatrix l i j = if i = j then 2 else 1 := by
  rfl

@[simp]
theorem transpose_firstCouplingMatrix (l : ℕ) :
    (firstCouplingMatrix l).transpose = firstCouplingMatrix l := by
  ext i j
  simp [eq_comm]

theorem firstCouplingMatrix_mulVec_apply {l : ℕ} (v : Fin l → ℝ) (j : Fin l) :
    (firstCouplingMatrix l *ᵥ v) j = v j + ∑ i : Fin l, v i := by
  classical
  simp only [Matrix.mulVec, dotProduct, firstCouplingMatrix_apply]
  have hsplit : ∀ i : Fin l, (if j = i then (2 : ℝ) else 1) * v i =
      (if i = j then v i else 0) + v i := fun i ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp; ring
    · simp [hij, hij.symm]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Explicit lower-triangular $l \times l$ Cholesky factor $B$ of `firstCouplingMatrix` with
0-indexed entries $B_{i,i} = \sqrt{\frac{i + 2}{i + 1}}$,
$B_{i,j} = \sqrt{\frac{1}{(j + 1)(j + 2)}}$ for $j < i$, and $B_{i,j} = 0$ for $i < j$. -/
noncomputable def firstCholeskyMatrix (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1))
    else if j < i then Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)))
    else 0

theorem firstCholeskyMatrix_def (l : ℕ) :
    firstCholeskyMatrix l = Matrix.of fun i j ↦
      if i = j then Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1))
      else if j < i then Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)))
      else 0 := by
  rfl

theorem firstCholeskyMatrix_apply (l : ℕ) (i j : Fin l) :
    firstCholeskyMatrix l i j =
      if i = j then Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1))
      else if j < i then Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)))
      else 0 := by
  rfl

@[simp, grind =]
theorem firstCholeskyMatrix_apply_diag {l : ℕ} (i : Fin l) :
    firstCholeskyMatrix l i i = Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) := by
  simp [firstCholeskyMatrix_apply]

theorem firstCholeskyMatrix_apply_of_lt {l : ℕ} {i j : Fin l} (hji : j < i) :
    firstCholeskyMatrix l i j =
      Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
  rw [firstCholeskyMatrix_apply]
  simp [hji.ne', hji]

theorem firstCholeskyMatrix_apply_of_gt {l : ℕ} {i j : Fin l} (hij : i < j) :
    firstCholeskyMatrix l i j = 0 := by
  rw [firstCholeskyMatrix_apply]
  simp [hij.ne, not_lt_of_gt hij]

/-- `firstCholeskyMatrix l` is lower triangular. -/
theorem isLowerTriangular_firstCholeskyMatrix (l : ℕ) :
    (firstCholeskyMatrix l).IsLowerTriangular :=
  fun _ _ hij ↦ firstCholeskyMatrix_apply_of_gt hij

private lemma sum_inv_mul_succ_range (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hcast : ((↑(m + 1) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    field_simp [h1, h2]
    ring

private lemma sum_inv_mul_succ_fin_lt {l : ℕ} (i : Fin l) :
    (∑ k ∈ Finset.univ.filter (· < i),
        (1 : ℝ) / (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) =
      1 - 1 / ((i.val : ℝ) + 1) := by
  rw [← sum_inv_mul_succ_range i.val]
  refine Finset.sum_bij (fun (k : Fin l) _ ↦ k.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ heq
    exact Fin.ext heq
  · intro n hn
    have hni : n < i.val := Finset.mem_range.mp hn
    refine ⟨⟨n, lt_trans hni i.isLt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩

private lemma cholesky_row_dot_of_lt {l : ℕ} {i j : Fin l} (hji : j < i) :
    (∑ k : Fin l, firstCholeskyMatrix l i k * firstCholeskyMatrix l j k) = 1 := by
  have hsub : (∑ k : Fin l, firstCholeskyMatrix l i k * firstCholeskyMatrix l j k) =
      ∑ k ∈ insert j (Finset.univ.filter (· < j)),
        firstCholeskyMatrix l i k * firstCholeskyMatrix l j k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hk
    have hjk : j < k := lt_of_le_of_ne hk.2 (Ne.symm hk.1)
    rw [firstCholeskyMatrix_apply_of_gt hjk, mul_zero]
  have hj_not_mem : j ∉ Finset.univ.filter (· < j) := by simp
  rw [hsub, Finset.sum_insert hj_not_mem]
  have hhead : firstCholeskyMatrix l i j * firstCholeskyMatrix l j j =
      1 / ((j.val : ℝ) + 1) := by
    rw [firstCholeskyMatrix_apply_of_lt hji, firstCholeskyMatrix_apply_diag]
    have hj1 : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j.val : ℝ) + 2 := by positivity
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : 1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) *
        (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) = (1 / ((j.val : ℝ) + 1)) ^ 2 := by
      field_simp [hj1.ne', hj2.ne']
    rw [hprod, Real.sqrt_sq (by positivity)]
  have htail : (∑ k ∈ Finset.univ.filter (· < j),
        firstCholeskyMatrix l i k * firstCholeskyMatrix l j k) =
      1 - 1 / ((j.val : ℝ) + 1) := by
    rw [← sum_inv_mul_succ_fin_lt j]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := (Finset.mem_filter.mp hk).2
    rw [firstCholeskyMatrix_apply_of_lt (lt_trans hkj hji),
      firstCholeskyMatrix_apply_of_lt hkj, ← sq, Real.sq_sqrt (by positivity)]
  rw [hhead, htail]
  ring

/-- Exact Cholesky factorization $B B^T = A$ for the first BPS coupling matrix. -/
theorem firstCholeskyMatrix_mul_transpose (l : ℕ) :
    firstCholeskyMatrix l * (firstCholeskyMatrix l).transpose = firstCouplingMatrix l := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstCouplingMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte]
    simpa only [mul_comm] using cholesky_row_dot_of_lt hij
  · simp only [↓reduceIte]
    have hsub : (∑ k : Fin l, firstCholeskyMatrix l i k * firstCholeskyMatrix l i k) =
        ∑ k ∈ insert i (Finset.univ.filter (· < i)),
          firstCholeskyMatrix l i k * firstCholeskyMatrix l i k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hk
      have hik : i < k := lt_of_le_of_ne hk.2 (Ne.symm hk.1)
      rw [firstCholeskyMatrix_apply_of_gt hik, mul_zero]
    have hi_not_mem : i ∉ Finset.univ.filter (· < i) := by simp
    rw [hsub, Finset.sum_insert hi_not_mem]
    have hi1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hhead : firstCholeskyMatrix l i i * firstCholeskyMatrix l i i =
        ((i.val : ℝ) + 2) / ((i.val : ℝ) + 1) := by
      rw [firstCholeskyMatrix_apply_diag, ← sq, Real.sq_sqrt (by positivity)]
    have htail : (∑ k ∈ Finset.univ.filter (· < i),
          firstCholeskyMatrix l i k * firstCholeskyMatrix l i k) =
        1 - 1 / ((i.val : ℝ) + 1) := by
      rw [← sum_inv_mul_succ_fin_lt i]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      rw [firstCholeskyMatrix_apply_of_lt hki, ← sq, Real.sq_sqrt (by positivity)]
    rw [hhead, htail]
    field_simp [hi1.ne']
    ring
  · simp only [hji.ne', ↓reduceIte]
    exact cholesky_row_dot_of_lt hji

/-- The determinant of `firstCholeskyMatrix l` is strictly positive. -/
theorem det_firstCholeskyMatrix_pos (l : ℕ) : 0 < (firstCholeskyMatrix l).det := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_firstCholeskyMatrix l)]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [firstCholeskyMatrix_apply_diag]
  exact Real.sqrt_pos.mpr (by positivity)

/-- `firstCholeskyMatrix l` has invertible determinant. -/
theorem isUnit_det_firstCholeskyMatrix (l : ℕ) : IsUnit (firstCholeskyMatrix l).det :=
  isUnit_iff_ne_zero.mpr (det_firstCholeskyMatrix_pos l).ne'

/-- Constant source vector $\boldsymbol{\Phi}_j = (l + 1) - \frac{4\pi N_j}{|V|}$ in the vector
form $\Delta \mathbf{v} = A \mathbf{E} - \boldsymbol{\Phi}$ of the transformed first BPS system. -/
noncomputable def firstPhiVector {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) : ℝ :=
  ((l : ℝ) + 1) - 4 * Real.pi * (N j : ℝ) / graphVolume μ

theorem firstPhiVector_def {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) :
    firstPhiVector μ N j = ((l : ℝ) + 1) - 4 * Real.pi * (N j : ℝ) / graphVolume μ := by
  rfl

@[simp, grind =]
theorem firstPhiVector_apply {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) (j : Fin l) :
    firstPhiVector μ N j = ((l : ℝ) + 1) - 4 * Real.pi * (N j : ℝ) / graphVolume μ := by
  rfl

/-- Matrix-vector reformulation $\Delta \mathbf{v} = A \mathbf{E} - \boldsymbol{\Phi}$ of
`IsFirstTransformedSolution`. -/
theorem isFirstTransformedSolution_iff_couplingMatrix {V : Type*} [Fintype V]
    {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ} {l : ℕ} {N : Fin l → ℕ}
    {u₀ v : Fin l → V → ℝ} :
    IsFirstTransformedSolution G μ w N u₀ v ↔
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (v j) x =
          (firstCouplingMatrix l *ᵥ (fun i ↦ Real.exp (u₀ i x + v i x))) j -
            firstPhiVector μ N j := by
  simp only [isFirstTransformedSolution_iff, firstCouplingMatrix_mulVec_apply,
    firstPhiVector_apply]
  refine ⟨fun h j x ↦ by linarith [h j x], fun h j x ↦ by linarith [h j x]⟩

/-- Cholesky-transformed linear source vector $\mathbf{g} = B^{-1} \boldsymbol{\Phi}$. -/
noncomputable def firstGVector {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ}
    (N : Fin l → ℕ) : Fin l → ℝ :=
  (firstCholeskyMatrix l)⁻¹ *ᵥ firstPhiVector μ N

theorem firstGVector_def {V : Type*} [Fintype V] (μ : V → ℝ) {l : ℕ} (N : Fin l → ℕ) :
    firstGVector μ N = (firstCholeskyMatrix l)⁻¹ *ᵥ firstPhiVector μ N := by
  rfl

@[simp]
theorem firstCholeskyMatrix_mulVec_firstGVector {V : Type*} [Fintype V] (μ : V → ℝ)
    {l : ℕ} (N : Fin l → ℕ) :
    firstCholeskyMatrix l *ᵥ firstGVector μ N = firstPhiVector μ N := by
  rw [firstGVector_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_firstCholeskyMatrix l), Matrix.one_mulVec]

/-- Explicit identity $|V| ((B^T)^{-1} \mathbf{g})_i = K_i$ linking the Cholesky variational
coercivity constants to `firstIntegralConst`. -/
theorem sum_volume_inv_transpose_firstGVector_eq_firstIntegralConst {V : Type*} [Fintype V]
    [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {l : ℕ} (N : Fin l → ℕ) (i : Fin l) :
    (∑ j : Fin l, graphVolume μ *
        (((firstCholeskyMatrix l).transpose)⁻¹ i j * firstGVector μ N j)) =
      firstIntegralConst μ N i := by
  let B := firstCholeskyMatrix l
  have hB : IsUnit B.det := isUnit_det_firstCholeskyMatrix l
  have hBT : IsUnit B.transpose.det := by simpa only [Matrix.det_transpose] using hB
  have hA_det : IsUnit (firstCouplingMatrix l).det := by
    rw [← firstCholeskyMatrix_mul_transpose l, Matrix.det_mul]
    exact hB.mul hBT
  let lhsVec : Fin l → ℝ := fun k ↦
    ∑ j : Fin l, graphVolume μ * ((B.transpose)⁻¹ k j * firstGVector μ N j)
  have hlhs_eq : lhsVec = graphVolume μ • ((B.transpose)⁻¹ *ᵥ firstGVector μ N) := by
    ext k
    simp only [lhsVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hA_lhs : firstCouplingMatrix l *ᵥ lhsVec = graphVolume μ • firstPhiVector μ N := by
    rw [← firstCholeskyMatrix_mul_transpose l, hlhs_eq, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBT,
      Matrix.mul_one, firstCholeskyMatrix_mulVec_firstGVector]
  have hA_rhs : firstCouplingMatrix l *ᵥ firstIntegralConst μ N =
      graphVolume μ • firstPhiVector μ N := by
    ext k
    rw [firstCouplingMatrix_mulVec_apply, sum_firstIntegralConst, firstIntegralConst_def,
      Pi.smul_apply, smul_eq_mul, firstPhiVector_def]
    have hvol : graphVolume μ ≠ 0 := graphVolume_ne_zero hμ
    field_simp [hvol]
    ring
  have heq : lhsVec = firstIntegralConst μ N := by
    have hmul := congrArg ((firstCouplingMatrix l)⁻¹ *ᵥ ·) (hA_lhs.trans hA_rhs.symm)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
      using hmul
  exact congrFun heq i

/-- Explicit row formula for $(B \mathbf{q})_i$ matching the exponential arguments in the Cholesky
system and energy functional. -/
theorem firstCholeskyMatrix_mulVec_apply {l : ℕ} (q : Fin l → ℝ) (i : Fin l) :
    (firstCholeskyMatrix l *ᵥ q) i =
      (∑ k ∈ Finset.univ.filter (· < i),
          q k / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
        Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i := by
  simp only [Matrix.mulVec, dotProduct]
  have hsub : (∑ k : Fin l, firstCholeskyMatrix l i k * q k) =
      ∑ k ∈ insert i (Finset.univ.filter (· < i)), firstCholeskyMatrix l i k * q k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hk
    rw [firstCholeskyMatrix_apply_of_gt (lt_of_le_of_ne hk.2 (Ne.symm hk.1)), zero_mul]
  have hi_not_mem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [hsub, Finset.sum_insert hi_not_mem, firstCholeskyMatrix_apply_diag, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [firstCholeskyMatrix_apply_of_lt (Finset.mem_filter.mp hk).2, Real.sqrt_div zero_le_one,
    Real.sqrt_one, one_div_mul_eq_div]

/-- Explicit column formula for $(B^T \mathbf{E})_j$ matching the right-hand side of the Cholesky
Euler-Lagrange equations. -/
theorem transpose_firstCholeskyMatrix_mulVec_apply {l : ℕ} (E : Fin l → ℝ) (j : Fin l) :
    ((firstCholeskyMatrix l).transpose *ᵥ E) j =
      Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) * E j +
        Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) *
          ∑ i ∈ Finset.univ.filter (j < ·), E i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hsub : (∑ i : Fin l, firstCholeskyMatrix l i j * E i) =
      ∑ i ∈ insert j (Finset.univ.filter (j < ·)), firstCholeskyMatrix l i j * E i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hi
    rw [firstCholeskyMatrix_apply_of_gt (lt_of_le_of_ne hi.2 hi.1), zero_mul]
  have hj_not_mem : j ∉ Finset.univ.filter (j < ·) := by simp
  rw [hsub, Finset.sum_insert hj_not_mem, firstCholeskyMatrix_apply_diag, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [firstCholeskyMatrix_apply_of_lt (Finset.mem_filter.mp hi).2]

/-- Pointwise solution predicate for the Cholesky-transformed first BPS system in
$\mathbf{q} = B^{-1} \mathbf{v}$. -/
def IsFirstCholeskySolution {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ)
    (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (q : Fin l → V → ℝ) : Prop :=
  ∀ (j : Fin l) (x : V),
    graphLaplacian G μ w (q j) x =
      Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) *
        Real.exp (u₀ j x +
          (∑ k ∈ Finset.univ.filter (· < j),
              q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
            Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) * q j x) +
      Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) *
        (∑ i ∈ Finset.univ.filter (j < ·),
          Real.exp (u₀ i x +
            (∑ k ∈ Finset.univ.filter (· < i),
                q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
              Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i x)) -
      firstGVector μ N j

theorem isFirstCholeskySolution_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (q : Fin l → V → ℝ) :
    IsFirstCholeskySolution G μ w N u₀ q =
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (q j) x =
          Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) *
            Real.exp (u₀ j x +
              (∑ k ∈ Finset.univ.filter (· < j),
                  q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
                Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) * q j x) +
          Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) *
            (∑ i ∈ Finset.univ.filter (j < ·),
              Real.exp (u₀ i x +
                (∑ k ∈ Finset.univ.filter (· < i),
                    q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
                  Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i x)) -
          firstGVector μ N j := by
  rfl

@[simp, grind =]
theorem isFirstCholeskySolution_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} {l : ℕ} {N : Fin l → ℕ} {u₀ q : Fin l → V → ℝ} :
    IsFirstCholeskySolution G μ w N u₀ q ↔
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (q j) x =
          Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) *
            Real.exp (u₀ j x +
              (∑ k ∈ Finset.univ.filter (· < j),
                  q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
                Real.sqrt (((j.val : ℝ) + 2) / ((j.val : ℝ) + 1)) * q j x) +
          Real.sqrt (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) *
            (∑ i ∈ Finset.univ.filter (j < ·),
              Real.exp (u₀ i x +
                (∑ k ∈ Finset.univ.filter (· < i),
                    q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
                  Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i x)) -
          firstGVector μ N j := by
  rfl

/-- Matrix-vector characterization $\Delta \mathbf{q} = B^T e^{u^0 + B \mathbf{q}} - \mathbf{g}$
of `IsFirstCholeskySolution`. -/
theorem isFirstCholeskySolution_iff_choleskyMatrix {V : Type*} [Fintype V]
    {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ} {l : ℕ} {N : Fin l → ℕ}
    {u₀ q : Fin l → V → ℝ} :
    IsFirstCholeskySolution G μ w N u₀ q ↔
      ∀ (j : Fin l) (x : V),
        graphLaplacian G μ w (q j) x =
          ((firstCholeskyMatrix l).transpose *ᵥ
            (fun i ↦ Real.exp (u₀ i x + (firstCholeskyMatrix l *ᵥ (fun k ↦ q k x)) i))) j -
            firstGVector μ N j := by
  simp only [isFirstCholeskySolution_iff, transpose_firstCholeskyMatrix_mulVec_apply,
    firstCholeskyMatrix_mulVec_apply, add_assoc]

private lemma graphLaplacian_matrix_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (q : Fin l → V → ℝ) (i : Fin l) (x : V) :
    graphLaplacian G μ w (fun y ↦ (M *ᵥ (fun k ↦ q k y)) i) x =
      (M *ᵥ (fun k ↦ graphLaplacian G μ w (q k) x)) i := by
  have hfn : (fun y ↦ (M *ᵥ (fun k ↦ q k y)) i) =
      fun y ↦ ∑ k ∈ Finset.univ, (M i k • q k) y := by
    ext y
    simp [Matrix.mulVec, dotProduct]
  rw [hfn, graphLaplacian_sum]
  simp only [Matrix.mulVec, dotProduct, graphLaplacian_smul]

/-- Under the invertible linear change of variables $\mathbf{v}(x) = B \mathbf{q}(x)$,
`IsFirstTransformedSolution` holds for $\mathbf{v}$ if and only if `IsFirstCholeskySolution`
holds for $\mathbf{q}$. -/
theorem isFirstTransformedSolution_mulVec_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {μ : V → ℝ} {w : V → V → ℝ} {l : ℕ} (N : Fin l → ℕ)
    (u₀ : Fin l → V → ℝ) (q : Fin l → V → ℝ) :
    IsFirstTransformedSolution G μ w N u₀
        (fun i x ↦ (firstCholeskyMatrix l *ᵥ (fun k ↦ q k x)) i) ↔
      IsFirstCholeskySolution G μ w N u₀ q := by
  rw [isFirstTransformedSolution_iff_couplingMatrix, isFirstCholeskySolution_iff_choleskyMatrix]
  let B := firstCholeskyMatrix l
  have hB : IsUnit B.det := isUnit_det_firstCholeskyMatrix l
  refine ⟨fun hv j x ↦ ?_, fun hq i x ↦ ?_⟩
  · have hvec : (fun i ↦ graphLaplacian G μ w (fun y ↦ (B *ᵥ (fun k ↦ q k y)) i) x) =
        fun i ↦ (firstCouplingMatrix l *ᵥ
          (fun r ↦ Real.exp (u₀ r x + (B *ᵥ (fun k ↦ q k x)) r))) i -
          firstPhiVector μ N i :=
      funext fun i ↦ hv i x
    have hmul := congrArg (fun z ↦ (B⁻¹ *ᵥ z) j) hvec
    have hlhs : (B⁻¹ *ᵥ fun i ↦ graphLaplacian G μ w (fun y ↦ (B *ᵥ (fun k ↦ q k y)) i) x) j =
        graphLaplacian G μ w (q j) x := by
      simp only [graphLaplacian_matrix_mulVec]
      change (B⁻¹ *ᵥ (B *ᵥ (fun k ↦ graphLaplacian G μ w (q k) x))) j = _
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
    have hrhs : (B⁻¹ *ᵥ fun i ↦ (firstCouplingMatrix l *ᵥ
          (fun r ↦ Real.exp (u₀ r x + (B *ᵥ (fun k ↦ q k x)) r))) i -
          firstPhiVector μ N i) j =
        (B.transpose *ᵥ (fun r ↦ Real.exp (u₀ r x + (B *ᵥ (fun k ↦ q k x)) r))) j -
          firstGVector μ N j := by
      change (B⁻¹ *ᵥ ((firstCouplingMatrix l *ᵥ
          (fun r ↦ Real.exp (u₀ r x + (B *ᵥ (fun k ↦ q k x)) r))) -
          firstPhiVector μ N)) j = _
      rw [Matrix.mulVec_sub, Pi.sub_apply, ← firstCholeskyMatrix_mul_transpose l,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul,
        firstGVector_def]
    exact hlhs ▸ hrhs ▸ hmul
  · rw [graphLaplacian_matrix_mulVec]
    have hvec : (fun j ↦ graphLaplacian G μ w (q j) x) =
        (B.transpose *ᵥ (fun r ↦ Real.exp (u₀ r x + (B *ᵥ (fun k ↦ q k x)) r))) -
          firstGVector μ N :=
      funext fun j ↦ hq j x
    rw [hvec, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec,
      firstCholeskyMatrix_mul_transpose l, firstCholeskyMatrix_mulVec_firstGVector]

/-- Variational energy functional
$$
  I(\mathbf{q}) = \int_V \left\{\frac{1}{2} \sum_{i=1}^l \Gamma(q_i, q_i)
    + \sum_{i=1}^l \left(\exp\!\left(u_i^0 + \sum_{k < i} \frac{q_k}{\sqrt{(k+1)(k+2)}}
      + \sqrt{\frac{i+2}{i+1}}\,q_i\right) - g_i q_i\right)\right\} d\mu
$$
associated with the Cholesky-transformed first BPS system. -/
noncomputable def firstEnergyFunctional {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (q : Fin l → V → ℝ) : ℝ :=
  graphIntegral μ (fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin l, carrDuChamp G μ w (q i) (q i) x) +
      ∑ i : Fin l,
        (Real.exp (u₀ i x +
            (∑ k ∈ Finset.univ.filter (· < i),
                q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
              Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i x) -
          firstGVector μ N i * q i x))

theorem firstEnergyFunctional_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (q : Fin l → V → ℝ) :
    firstEnergyFunctional G μ w N u₀ q =
      graphIntegral μ (fun x ↦
        (1 / 2 : ℝ) * (∑ i : Fin l, carrDuChamp G μ w (q i) (q i) x) +
          ∑ i : Fin l,
            (Real.exp (u₀ i x +
                (∑ k ∈ Finset.univ.filter (· < i),
                    q k x / Real.sqrt (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) +
                  Real.sqrt (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) * q i x) -
              firstGVector μ N i * q i x)) := by
  rfl

/-- `firstEnergyFunctional` coincides with `choleskyExpFunctional` instantiated at
`firstCholeskyMatrix l` and `firstGVector μ N`. -/
theorem firstEnergyFunctional_eq_choleskyExpFunctional {V : Type*} [Fintype V]
    (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) {l : ℕ} (N : Fin l → ℕ)
    (u₀ : Fin l → V → ℝ) (q : Fin l → V → ℝ) :
    firstEnergyFunctional G μ w N u₀ q =
      choleskyExpFunctional G μ w (firstCholeskyMatrix l) u₀ (firstGVector μ N) q := by
  rw [firstEnergyFunctional_def, choleskyExpFunctional_def]
  congr 1
  ext x
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [firstCholeskyMatrix_mulVec_apply, add_assoc]

/-- Every global minimizer of `firstEnergyFunctional` solves `IsFirstCholeskySolution`. -/
theorem isFirstCholeskySolution_of_forall_le_firstEnergyFunctional {V : Type*} [Fintype V]
    (G : SimpleGraph V) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    {q_min : Fin l → V → ℝ}
    (hmin : ∀ q, firstEnergyFunctional G μ w N u₀ q_min ≤
      firstEnergyFunctional G μ w N u₀ q) :
    IsFirstCholeskySolution G μ w N u₀ q_min := by
  rw [isFirstCholeskySolution_iff_choleskyMatrix]
  refine graphLaplacian_eq_of_forall_le_choleskyExpFunctional G hμ hw_symm
    (firstCholeskyMatrix l) u₀ (firstGVector μ N) fun q ↦ ?_
  simpa only [← firstEnergyFunctional_eq_choleskyExpFunctional] using hmin q

/-- Coercive existence of a global minimizer for `firstEnergyFunctional` whenever $K_i > 0$ for
all $i$. -/
theorem exists_minimizer_firstEnergyFunctional {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ)
    (hK : ∀ i : Fin l, 0 < firstIntegralConst μ N i) :
    ∃ q_min : Fin l → V → ℝ, ∀ q : Fin l → V → ℝ,
      firstEnergyFunctional G μ w N u₀ q_min ≤ firstEnergyFunctional G μ w N u₀ q := by
  have hV : Nonempty V := hG.nonempty
  simp only [firstEnergyFunctional_eq_choleskyExpFunctional]
  refine exists_minimizer_choleskyExpFunctional hG hμ hw_symm hw_pos (firstCholeskyMatrix l)
    (isUnit_det_firstCholeskyMatrix l) u₀ (firstGVector μ N) fun i ↦ ?_
  rw [sum_volume_inv_transpose_firstGVector_eq_firstIntegralConst hμ N i]
  exact hK i

/-- Uniqueness of solutions to `IsFirstCholeskySolution`. -/
theorem firstCholeskySolution_unique {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (u₀ : Fin l → V → ℝ) {q₁ q₂ : Fin l → V → ℝ}
    (hq₁ : IsFirstCholeskySolution G μ w N u₀ q₁)
    (hq₂ : IsFirstCholeskySolution G μ w N u₀ q₂) :
    q₁ = q₂ :=
  eq_of_graphLaplacian_eq_choleskyExp G hμ hw_symm hw_pos (firstCholeskyMatrix l)
    (isUnit_det_firstCholeskyMatrix l) u₀ (firstGVector μ N)
    (isFirstCholeskySolution_iff_choleskyMatrix.mp hq₁)
    (isFirstCholeskySolution_iff_choleskyMatrix.mp hq₂)

/-! ### Existence, uniqueness, main equivalence, equal-vortex recovery, and $K_3$ witnesses -/

/-- Sharp sufficient condition for existence of a solution to the first BPS system on a connected
finite weighted graph: if $N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$ for every
component $j$, then `IsFirstBPSSolution G μ w N p u` admits a solution $u$. -/
theorem exists_firstBPSSolution_of_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V)
    (hbound : ∀ j : Fin l,
      (N j : ℝ) < graphVolume μ / (4 * Real.pi) +
        (1 / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ)) :
    ∃ u, IsFirstBPSSolution G μ w N p u := by
  let u₀ := firstBackground G hG hμ hw_symm hw_pos N p
  have hK : ∀ i : Fin l, 0 < firstIntegralConst μ N i := fun i ↦
    (firstIntegralConst_pos_iff μ N i).mpr (hbound i)
  obtain ⟨q_min, hq_min⟩ :=
    exists_minimizer_firstEnergyFunctional hG hμ hw_symm hw_pos N u₀ hK
  have hchol : IsFirstCholeskySolution G μ w N u₀ q_min :=
    isFirstCholeskySolution_of_forall_le_firstEnergyFunctional G hμ hw_symm N u₀ hq_min
  have htrans : IsFirstTransformedSolution G μ w N u₀
      (fun i x ↦ (firstCholeskyMatrix l *ᵥ (fun k ↦ q_min k x)) i) :=
    (isFirstTransformedSolution_mulVec_iff N u₀ q_min).mpr hchol
  exact ⟨fun i x ↦ u₀ i x + (firstCholeskyMatrix l *ᵥ (fun k ↦ q_min k x)) i,
    (isFirstBPSSolution_add_iff hG hμ hw_symm hw_pos N p _).mpr htrans⟩

/-- Uniqueness of solutions to the first BPS system on a finite weighted graph with positive
vertex weights and symmetric positive edge weights. -/
theorem firstBPSSolution_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} {N : Fin l → ℕ} {p : (j : Fin l) → Fin (N j) → V}
    {u₁ u₂ : Fin l → V → ℝ}
    (hu₁ : IsFirstBPSSolution G μ w N p u₁)
    (hu₂ : IsFirstBPSSolution G μ w N p u₂) :
    u₁ = u₂ := by
  let B := firstCholeskyMatrix l
  have hB : IsUnit B.det := isUnit_det_firstCholeskyMatrix l
  let q₁ : Fin l → V → ℝ := fun j x ↦ (B⁻¹ *ᵥ (fun k ↦ u₁ k x)) j
  let q₂ : Fin l → V → ℝ := fun j x ↦ (B⁻¹ *ᵥ (fun k ↦ u₂ k x)) j
  have hBq₁ : ∀ (x : V) (i : Fin l), (B *ᵥ (fun j ↦ q₁ j x)) i = u₁ i x := fun x i ↦ by
    change (B *ᵥ (B⁻¹ *ᵥ (fun k ↦ u₁ k x))) i = u₁ i x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  have hBq₂ : ∀ (x : V) (i : Fin l), (B *ᵥ (fun j ↦ q₂ j x)) i = u₂ i x := fun x i ↦ by
    change (B *ᵥ (B⁻¹ *ᵥ (fun k ↦ u₂ k x))) i = u₂ i x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  have hlhs_le : (∑ j : Fin l, graphIntegral μ (fun x ↦
      (q₁ j x - q₂ j x) * graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x)) ≤ 0 :=
    Finset.sum_nonpos fun _ _ ↦ by
      rw [graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm]
      exact neg_nonpos.mpr (graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦
        carrDuChamp_self_nonneg G _ (hμ x) fun y hy ↦ (hw_pos x y hy).le)
  have hlap_qdiff : ∀ (j : Fin l) (x : V),
      graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x =
        (B.transpose *ᵥ (fun i ↦ Real.exp (u₁ i x) - Real.exp (u₂ i x))) j := fun j x ↦ by
    have hqdiff_fn : (fun y ↦ q₁ j y - q₂ j y) =
        fun y ↦ (B⁻¹ *ᵥ (fun k ↦ u₁ k y - u₂ k y)) j :=
      funext fun y ↦ by
        change (B⁻¹ *ᵥ (fun k ↦ u₁ k y)) j - (B⁻¹ *ᵥ (fun k ↦ u₂ k y)) j = _
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
    rw [hqdiff_fn, graphLaplacian_matrix_mulVec]
    have hudiff : (fun k ↦ graphLaplacian G μ w (fun y ↦ u₁ k y - u₂ k y) x) =
        firstCouplingMatrix l *ᵥ (fun i ↦ Real.exp (u₁ i x) - Real.exp (u₂ i x)) := by
      ext k
      rw [graphLaplacian_sub, hu₁ k x, hu₂ k x, firstCouplingMatrix_mulVec_apply,
        Finset.sum_sub_distrib]
      ring
    rw [hudiff, ← firstCholeskyMatrix_mul_transpose l, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
  have heq_rhs : (∑ j : Fin l, graphIntegral μ (fun x ↦
      (q₁ j x - q₂ j x) * graphLaplacian G μ w (fun y ↦ q₁ j y - q₂ j y) x)) =
      ∑ x : V, μ x * ∑ i : Fin l,
        (u₁ i x - u₂ i x) * (Real.exp (u₁ i x) - Real.exp (u₂ i x)) := by
    simp only [graphIntegral_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [hlap_qdiff, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc
      (∑ j : Fin l, (q₁ j x - q₂ j x) *
          ∑ i : Fin l, B i j * (Real.exp (u₁ i x) - Real.exp (u₂ i x))) =
          ∑ j : Fin l, ∑ i : Fin l,
            (B i j * (q₁ j x - q₂ j x)) * (Real.exp (u₁ i x) - Real.exp (u₂ i x)) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin l, (∑ j : Fin l, B i j * (q₁ j x - q₂ j x)) *
            (Real.exp (u₁ i x) - Real.exp (u₂ i x)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin l, (u₁ i x - u₂ i x) * (Real.exp (u₁ i x) - Real.exp (u₂ i x)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        have hsub_mul : (∑ j : Fin l, B i j * (q₁ j x - q₂ j x)) =
            (B *ᵥ (fun j ↦ q₁ j x)) i - (B *ᵥ (fun j ↦ q₂ j x)) i := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        rw [hsub_mul, hBq₁ x i, hBq₂ x i]
  have hterm_nn : ∀ (i : Fin l) (x : V),
      0 ≤ (u₁ i x - u₂ i x) * (Real.exp (u₁ i x) - Real.exp (u₂ i x)) := fun i x ↦ by
    rcases le_total (u₂ i x) (u₁ i x) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
  have hrhs_zero : (∑ x : V, μ x * ∑ i : Fin l,
      (u₁ i x - u₂ i x) * (Real.exp (u₁ i x) - Real.exp (u₂ i x))) = 0 :=
    le_antisymm (by linarith [hlhs_le, heq_rhs])
      (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (hμ x).le (Finset.sum_nonneg fun i _ ↦ hterm_nn i x))
  ext i x
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg (hμ y).le (Finset.sum_nonneg fun i' _ ↦ hterm_nn i' y)).mp
      hrhs_zero x (Finset.mem_univ x)
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hterm_nn i' x).mp
    ((mul_eq_zero.mp hx_zero).resolve_left (hμ x).ne') i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi_zero with hdiff | hexp_diff
  · linarith
  · exact Real.exp_injective (sub_eq_zero.mp hexp_diff)

/-- Sharp necessary and sufficient condition for existence and uniqueness of a solution to the
first BPS system on a connected finite weighted graph: a unique solution exists if and only if
$N_j < \frac{|V|}{4\pi} + \frac{1}{l + 1} \sum_{i=1}^l N_i$ for every $j \in \{1, \dots, l\}$. -/
theorem existsUnique_firstBPSSolution_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V) :
    (∃! u, IsFirstBPSSolution G μ w N p u) ↔
      ∀ j : Fin l,
        (N j : ℝ) < graphVolume μ / (4 * Real.pi) +
          (1 / ((l : ℝ) + 1)) * ∑ i : Fin l, (N i : ℝ) := by
  have hV : Nonempty V := hG.nonempty
  refine ⟨fun ⟨u, hu, _⟩ j ↦ ?_, fun hbound ↦ ?_⟩
  · exact firstBPS_sharp_bound_of_exists_solution hμ hw_symm ⟨u, hu⟩ j
  · obtain ⟨u, hu⟩ := exists_firstBPSSolution_of_bound hG hμ hw_symm hw_pos N p hbound
    exact ⟨u, hu, fun u' hu' ↦ firstBPSSolution_unique hμ hw_symm hw_pos hu' hu⟩

/-- Equal-vortex specialization: when all components carry the same vortex multiplicity
($N_i = N_j$ for all $i, j$), the first BPS system admits a unique solution if and only if
$N_j < \frac{l + 1}{4\pi} |V|$ for every $j$. -/
theorem existsUnique_firstBPSSolution_iff_of_const_vortex {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {l : ℕ} (N : Fin l → ℕ) (p : (j : Fin l) → Fin (N j) → V)
    (hconst : ∀ i j : Fin l, N i = N j) :
    (∃! u, IsFirstBPSSolution G μ w N p u) ↔
      ∀ j : Fin l, (N j : ℝ) < (((l : ℝ) + 1) / (4 * Real.pi)) * graphVolume μ := by
  rw [existsUnique_firstBPSSolution_iff hG hμ hw_symm hw_pos N p]
  refine forall_congr' fun j ↦ ?_
  have hsum : (∑ i : Fin l, (N i : ℝ)) = (l : ℝ) * (N j : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg Nat.cast (hconst i j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hpi : 0 < 4 * Real.pi := by positivity
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hlhs_eq : (graphVolume μ / (4 * Real.pi) +
      (1 / ((l : ℝ) + 1)) * ((l : ℝ) * (N j : ℝ))) - (N j : ℝ) =
      (1 / ((l : ℝ) + 1)) * ((((l : ℝ) + 1) / (4 * Real.pi)) * graphVolume μ - (N j : ℝ)) := by
    field_simp [hpi.ne', hl.ne']
    ring
  rw [← sub_pos, hlhs_eq, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Single-component ($l = 1$) specialization: the literal uncoupled bound
$N_0 < \frac{1 + 1}{4\pi} |V|$ is both necessary and sufficient. -/
theorem existsUnique_firstBPSSolution_fin1_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    (N : Fin 1 → ℕ) (p : (j : Fin 1) → Fin (N j) → V) :
    (∃! u, IsFirstBPSSolution G μ w N p u) ↔
      ∀ j : Fin 1, (N j : ℝ) < (((1 : ℝ) + 1) / (4 * Real.pi)) * graphVolume μ := by
  simpa using existsUnique_firstBPSSolution_iff_of_const_vortex hG hμ hw_symm hw_pos N p
    fun i j ↦ congrArg N (Subsingleton.elim i j)

/-- Distinct two-component vortex configuration on $K_3$ (`Fin 3`) with multiplicities
$N = (2, 1)$, placing the two vortices of component $0$ at vertices $0, 1$ and the single vortex
of component $1$ at vertex $2$. -/
def k3FirstVortexPoints : (j : Fin 2) → Fin (![2, 1] j) → Fin 3 :=
  Fin.cases (![0, 1] : Fin 2 → Fin 3) (Fin.cases (![2] : Fin 1 → Fin 3) fun i ↦ i.elim0)

@[simp, grind =]
theorem k3FirstVortexPoints_zero : k3FirstVortexPoints 0 = ![0, 1] := by
  rfl

@[simp, grind =]
theorem k3FirstVortexPoints_one : k3FirstVortexPoints 1 = ![2] := by
  rfl

/-- All three vortex locations in `k3FirstVortexPoints` are pairwise distinct vertices of $K_3$. -/
theorem injective_uncurry_k3FirstVortexPoints :
    Function.Injective (Sigma.uncurry k3FirstVortexPoints) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
  fin_cases j₁ <;> fin_cases s₁ <;> fin_cases j₂ <;> fin_cases s₂ <;>
    simp [Sigma.uncurry] at heq ⊢

/-- Counterexample on $K_3$ with $l = 2$, $\mu \equiv 10/3$ ($|V| = 10$), unit edge weights,
$N = (2, 1)$, and distinct vortex vertices: all standing graph, weight, positivity, and
distinct-vertex hypotheses hold and every $N_j < \frac{2 + 1}{4\pi} |V|$, yet no solution to
`IsFirstBPSSolution` exists because $K_0 = 10 - 4\pi < 0$. -/
theorem firstBPS_max_bound_not_sufficient_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      ((∀ x : Fin 3, 0 < (fun _ : Fin 3 ↦ (10 / 3 : ℝ)) x) ∧
        (∀ x y : Fin 3,
          (fun _ _ : Fin 3 ↦ (1 : ℝ)) x y = (fun _ _ : Fin 3 ↦ (1 : ℝ)) y x) ∧
        (∀ x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj x y →
          0 < (fun _ _ : Fin 3 ↦ (1 : ℝ)) x y)) ∧
      ((∀ j : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) j) ∧
        (∀ j : Fin 2, Function.Injective (k3FirstVortexPoints j))) ∧
      (∀ j : Fin 2,
        ((![2, 1] : Fin 2 → ℕ) j : ℝ) <
          (((2 : ℝ) + 1) / (4 * Real.pi)) *
            graphVolume (fun _ : Fin 3 ↦ (10 / 3 : ℝ))) ∧
      ¬ ∃ u, IsFirstBPSSolution (⊤ : SimpleGraph (Fin 3))
          (fun _ : Fin 3 ↦ (10 / 3 : ℝ)) (fun _ _ : Fin 3 ↦ (1 : ℝ))
          ![2, 1] k3FirstVortexPoints u := by
  have hvol : graphVolume (fun _ : Fin 3 ↦ (10 / 3 : ℝ)) = 10 := by
    rw [graphVolume_def]
    norm_num
  refine ⟨SimpleGraph.connected_top, ⟨fun _ ↦ by norm_num, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j s₁ s₂ hs
    exact Sigma.mk.inj_iff.mp
      (injective_uncurry_k3FirstVortexPoints (by simpa [Sigma.uncurry] using hs)) |>.2 |> eq_of_heq
  · intro j
    rw [hvol]
    have hpi_pos : 0 < 4 * Real.pi := by positivity
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpi_pos]
    fin_cases j <;> simp <;> linarith
  · rintro ⟨u, hu⟩
    have hK0_pos : 0 < firstIntegralConst (fun _ : Fin 3 ↦ (10 / 3 : ℝ)) ![2, 1] 0 :=
      firstIntegralConst_pos_of_isFirstBPSSolution (fun _ ↦ by norm_num) (fun _ _ ↦ rfl) hu 0
    rw [firstIntegralConst_def, hvol, Fin.sum_univ_two] at hK0_pos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_ofNat, Nat.cast_one] at hK0_pos
    linarith [Real.pi_gt_three]

/-- Non-vacuous existence and uniqueness witness on $K_3$ with $l = 2$, $N = (2, 1)$, distinct
vortex vertices `k3FirstVortexPoints`, unit edge weights, and vertex measure $\mu \equiv 5$
($|V| = 15 > 4\pi$). -/
theorem existsUnique_firstBPSSolution_k3_example :
    ∃! u, IsFirstBPSSolution (⊤ : SimpleGraph (Fin 3))
      (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ _ : Fin 3 ↦ (1 : ℝ))
      ![2, 1] k3FirstVortexPoints u := by
  rw [existsUnique_firstBPSSolution_iff SimpleGraph.connected_top
    (fun _ ↦ by norm_num) (fun _ _ ↦ rfl) (fun _ _ _ ↦ by norm_num)]
  have hvol : graphVolume (fun _ : Fin 3 ↦ (5 : ℝ)) = 15 := by
    rw [graphVolume_def]
    norm_num
  intro j
  rw [hvol, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_ofNat, Nat.cast_one]
  have hpi_pos : 0 < 4 * Real.pi := by positivity
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hfrac : (1 : ℝ) < 15 / (4 * Real.pi) := (lt_div_iff₀ hpi_pos).mpr (by linarith)
  fin_cases j <;> simp <;> linarith

end Papers.arxiv_2202_09546
