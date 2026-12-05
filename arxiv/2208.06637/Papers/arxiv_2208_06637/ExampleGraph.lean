module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.Eigenvalues

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Concrete Five-Vertex Example Graph and Exact Dirichlet Spectrum (`arxiv-2208.06637`)

Formalization of the concrete five-vertex weighted graph
$\bar{\Omega} = \Omega \cup \partial\Omega$ with interior $\Omega = \{x_1, x_2, x_3\}$ (indexed by
`0, 1, 2 : Fin 5`), boundary $\partial\Omega = \{x_4, x_5\}$ (indexed by `3, 4 : Fin 5`), undirected
edges $\{x_4, x_1\}, \{x_1, x_3\}, \{x_3, x_5\}, \{x_1, x_2\}, \{x_2, x_3\}$, unit edge weights,
and degree vertex measure $\mu(x) = \sum_{y \sim x} \omega_{xy}$.

We prove `IsWeightedGraph` and `IsSubgraphDomain`, construct explicit nonzero Dirichlet
eigenfunctions of $-\Delta_\Omega$ vanishing on $\partial\Omega$, identify all three ascending
Dirichlet eigenvalues $(5 - \sqrt{13})/6 < 4/3 < (5 + \sqrt{13})/6$, and establish the threshold
inequalities $0.1 < \lambda_1 < 1.8$ for the Dirichlet logistic parabolic model.

## Main declarations

- **Graph & data**: `exampleGraph`, `exampleOmega`, `exampleWeight`, `exampleMeasure`,
  `exampleInit`.
- **Graph & domain properties**: `isWeightedGraph_exampleGraph`, `vertexBoundary_exampleOmega`,
  `subgraphClosure_exampleOmega`, `isSubgraphDomain_exampleOmega`, `exampleOmega_card`.
- **Explicit eigenpairs**: `exampleEig1`, `exampleEig2`, `exampleEig3`, `exampleEigenvector1`,
  `exampleEigenvector2`, `exampleEigenvector3`, `laplacianOmega_exampleEigenvector1`,
  `laplacianOmega_exampleEigenvector2`, `laplacianOmega_exampleEigenvector3`.
- **Exact Dirichlet spectrum & thresholds**: `dirichletEigenvalue_example_zero`,
  `dirichletEigenvalue_example_one`, `dirichletEigenvalue_example_two`,
  `dirichlet_eigenvalue_mem_example`, `example_a_small_lt_eig1`, `example_eig1_lt_a_large`.

## Source correspondence

Example `\label{61}` (lines 1980–2031) of `sx1f.tex`, built under
standard Lean axioms.

## Formalization Notes

None (note that `sx1f.tex` lists the three Dirichlet eigenvalues as
$(5 - \sqrt{13})/6, (5 + \sqrt{13})/6, 4/3$, whereas their ascending order is
$(5 - \sqrt{13})/6 < 4/3 < (5 + \sqrt{13})/6$).
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph

/-! ### Graph Definition, Weight, Degree Measure, Subdomain, and Initial Data -/

section GraphData

/-- Five-vertex undirected host graph with interior triangle `{0, 1, 2}` and pendant boundary
edges `{3, 0}` and `{2, 4}`. -/
def exampleGraph : SimpleGraph (Fin 5) where
  Adj x y :=
    (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  symm := ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

/-- Adjacency characterization of `exampleGraph`. -/
lemma exampleGraph_adj_iff (x y : Fin 5) :
    exampleGraph.Adj x y ↔
      (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

/-- Decidability of adjacency in `exampleGraph`. -/
instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun x y ↦ by rw [exampleGraph_adj_iff]; infer_instance

/-- Interior subdomain `Ω = {0, 1, 2}` of `exampleGraph`. -/
def exampleOmega : Finset (Fin 5) := {0, 1, 2}

/-- Definitional unfolding of `exampleOmega`. -/
lemma exampleOmega_def : exampleOmega = {0, 1, 2} := rfl

/-- The interior subdomain `exampleOmega` has cardinality `3`. -/
@[simp] theorem exampleOmega_card : exampleOmega.card = 3 := by decide

/-- Unit edge weight `ω(x, y) = 1` if `x ~ y` in `exampleGraph` and `0` otherwise. -/
def exampleWeight (x y : Fin 5) : ℝ := if exampleGraph.Adj x y then 1 else 0

/-- Definitional unfolding of `exampleWeight`. -/
lemma exampleWeight_def :
    exampleWeight = fun x y ↦ if exampleGraph.Adj x y then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `exampleWeight`. -/
@[simp, grind =] lemma exampleWeight_apply (x y : Fin 5) :
    exampleWeight x y = if exampleGraph.Adj x y then 1 else 0 := rfl

/-- Degree vertex measure `μ(x) = ∑ y, ω(x, y)` on `exampleGraph`. -/
def exampleMeasure (x : Fin 5) : ℝ := ∑ y : Fin 5, exampleWeight x y

/-- Definitional unfolding of `exampleMeasure`. -/
lemma exampleMeasure_def : exampleMeasure = fun x ↦ ∑ y : Fin 5, exampleWeight x y := rfl

/-- Pointwise expansion of `exampleMeasure`. -/
lemma exampleMeasure_apply (x : Fin 5) :
    exampleMeasure x = ∑ y : Fin 5, exampleWeight x y := rfl

/-- Degree of vertex `0` in `exampleGraph`. -/
@[simp] lemma exampleMeasure_zero : exampleMeasure 0 = 3 := by
  rw [exampleMeasure_apply, Fin.sum_univ_five]; simp [exampleGraph_adj_iff]; norm_num
/-- Degree of vertex `1` in `exampleGraph`. -/
@[simp] lemma exampleMeasure_one : exampleMeasure 1 = 2 := by
  rw [exampleMeasure_apply, Fin.sum_univ_five]; simp [exampleGraph_adj_iff]; norm_num
/-- Degree of vertex `2` in `exampleGraph`. -/
@[simp] lemma exampleMeasure_two : exampleMeasure 2 = 3 := by
  rw [exampleMeasure_apply, Fin.sum_univ_five]; simp [exampleGraph_adj_iff]; norm_num
/-- Degree of vertex `3` in `exampleGraph`. -/
@[simp] lemma exampleMeasure_three : exampleMeasure 3 = 1 := by
  rw [exampleMeasure_apply, Fin.sum_univ_five]; simp [exampleGraph_adj_iff]
/-- Degree of vertex `4` in `exampleGraph`. -/
@[simp] lemma exampleMeasure_four : exampleMeasure 4 = 1 := by
  rw [exampleMeasure_apply, Fin.sum_univ_five]; simp [exampleGraph_adj_iff]

/-- Initial datum `u₀` on `exampleGraph`: `(8, 1, 1/2)` on `{0, 1, 2}` and `0` on `{3, 4}`. -/
noncomputable def exampleInit : Fin 5 → ℝ
  | 0 => 8 | 1 => 1 | 2 => 1 / 2 | 3 => 0 | 4 => 0

/-- Definitional unfolding of `exampleInit`. -/
lemma exampleInit_def : exampleInit =
    fun | (0 : Fin 5) => (8 : ℝ) | 1 => 1 | 2 => 1 / 2 | 3 => 0 | 4 => 0 := rfl

/-- Value of `exampleInit` at vertex `0`. -/
@[simp] lemma exampleInit_zero : exampleInit 0 = 8 := rfl
/-- Value of `exampleInit` at vertex `1`. -/
@[simp] lemma exampleInit_one : exampleInit 1 = 1 := rfl
/-- Value of `exampleInit` at vertex `2`. -/
@[simp] lemma exampleInit_two : exampleInit 2 = 1 / 2 := rfl
/-- Value of `exampleInit` at vertex `3`. -/
@[simp] lemma exampleInit_three : exampleInit 3 = 0 := rfl
/-- Value of `exampleInit` at vertex `4`. -/
@[simp] lemma exampleInit_four : exampleInit 4 = 0 := rfl

/-- The initial datum `exampleInit` is nonnegative on every vertex. -/
lemma exampleInit_nonneg (x : Fin 5) : 0 ≤ exampleInit x := by fin_cases x <;> norm_num

/-- The initial datum `exampleInit` is strictly positive on `exampleOmega`. -/
lemma exampleInit_pos_on_omega {x : Fin 5} (hx : x ∈ exampleOmega) : 0 < exampleInit x := by
  rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with
    rfl | rfl | rfl <;> norm_num

end GraphData

/-! ### Weighted-Graph and Subgraph-Domain Properties -/

section DomainProperties

private lemma exampleGraph_reachable_zero (x : Fin 5) : exampleGraph.Reachable 0 x := by
  fin_cases x <;> dsimp only
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp [exampleGraph_adj_iff])
  · exact SimpleGraph.Adj.reachable (by simp [exampleGraph_adj_iff])
  · exact SimpleGraph.Adj.reachable (by simp [exampleGraph_adj_iff])
  · exact (SimpleGraph.Adj.reachable (u := (0 : Fin 5)) (v := 2)
      (by simp [exampleGraph_adj_iff])).trans
      (SimpleGraph.Adj.reachable (u := (2 : Fin 5)) (v := 4) (by simp [exampleGraph_adj_iff]))

/-- `exampleGraph` equipped with unit weights and degree measure is a connected weighted
graph. -/
theorem isWeightedGraph_exampleGraph :
    IsWeightedGraph exampleGraph exampleWeight exampleMeasure := by
  refine ⟨⟨fun x y ↦ (exampleGraph_reachable_zero x).symm.trans (exampleGraph_reachable_zero y)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y; rw [exampleWeight_apply]; split_ifs <;> norm_num
  · intro x y; simp only [exampleWeight_apply, exampleGraph.adj_comm x y]
  · intro x y; rw [exampleWeight_apply]; split_ifs with h <;> simp [h]
  · intro x; fin_cases x <;> norm_num

/-- The vertex boundary of `exampleOmega` in `exampleGraph` is `{3, 4}`. -/
theorem vertexBoundary_exampleOmega : vertexBoundary exampleGraph exampleOmega = {3, 4} := by
  ext z; rw [mem_vertexBoundary_iff]
  fin_cases z <;> simp [exampleOmega_def, exampleGraph_adj_iff]

/-- The subgraph closure of `exampleOmega` in `exampleGraph` is all of `Fin 5`. -/
theorem subgraphClosure_exampleOmega :
    subgraphClosure exampleGraph exampleOmega = Finset.univ := by
  ext x; rw [mem_subgraphClosure_iff, vertexBoundary_exampleOmega]
  fin_cases x <;> simp [exampleOmega_def]

/-- `exampleOmega` is a connected induced subgraph domain of `exampleGraph` with nonempty
boundary. -/
theorem isSubgraphDomain_exampleOmega : IsSubgraphDomain exampleGraph exampleOmega := by
  rw [isSubgraphDomain_iff, vertexBoundary_exampleOmega]
  refine ⟨⟨3, by simp⟩, ?_⟩
  have h0 : (0 : Fin 5) ∈ (exampleOmega : Set (Fin 5)) := by simp [exampleOmega_def]
  have _ : Nonempty {x : Fin 5 // x ∈ (exampleOmega : Set (Fin 5))} := ⟨⟨0, h0⟩⟩
  have hreach : ∀ a : {x : Fin 5 // x ∈ (exampleOmega : Set (Fin 5))},
      (exampleGraph.induce (exampleOmega : Set (Fin 5))).Reachable ⟨0, h0⟩ a := by
    rintro ⟨x, hx⟩
    rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [exampleGraph_adj_iff])
    · exact SimpleGraph.Adj.reachable (by simp [exampleGraph_adj_iff])
  exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩

/-- The initial datum `exampleInit` vanishes on the vertex boundary of `exampleOmega`. -/
lemma exampleInit_boundary_zero {z : Fin 5} (hz : z ∈ vertexBoundary exampleGraph exampleOmega) :
    exampleInit z = 0 := by
  rw [vertexBoundary_exampleOmega] at hz
  rcases (by simpa using hz : z = 3 ∨ z = 4) with rfl | rfl <;> rfl

end DomainProperties

/-! ### Explicit Dirichlet Eigenfunctions and Exact Eigenvalues -/

section DirichletSpectrum

/-- First (principal) Dirichlet eigenvalue `(5 - √13) / 6` of `-Δ_Ω` on `exampleGraph`. -/
noncomputable def exampleEig1 : ℝ := (5 - Real.sqrt 13) / 6
/-- Second Dirichlet eigenvalue `4 / 3` of `-Δ_Ω` on `exampleGraph`. -/
noncomputable def exampleEig2 : ℝ := 4 / 3
/-- Third Dirichlet eigenvalue `(5 + √13) / 6` of `-Δ_Ω` on `exampleGraph`. -/
noncomputable def exampleEig3 : ℝ := (5 + Real.sqrt 13) / 6

/-- Definitional unfolding of `exampleEig1`. -/
lemma exampleEig1_def : exampleEig1 = (5 - Real.sqrt 13) / 6 := rfl
/-- Definitional unfolding of `exampleEig2`. -/
lemma exampleEig2_def : exampleEig2 = 4 / 3 := rfl
/-- Definitional unfolding of `exampleEig3`. -/
lemma exampleEig3_def : exampleEig3 = (5 + Real.sqrt 13) / 6 := rfl

private lemma three_lt_sqrt_thirteen : (3 : ℝ) < Real.sqrt 13 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_thirteen_lt_four : Real.sqrt 13 < 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict ordering `exampleEig1 < exampleEig2`. -/
theorem exampleEig1_lt_exampleEig2 : exampleEig1 < exampleEig2 := by
  rw [exampleEig1_def, exampleEig2_def]; linarith [three_lt_sqrt_thirteen]

/-- Strict ordering `exampleEig2 < exampleEig3`. -/
theorem exampleEig2_lt_exampleEig3 : exampleEig2 < exampleEig3 := by
  rw [exampleEig2_def, exampleEig3_def]; linarith [three_lt_sqrt_thirteen]

/-- Explicit nonzero Dirichlet eigenfunction associated with `exampleEig1`. -/
noncomputable def exampleEigenvector1 : Fin 5 → ℝ
  | 0 => 1 | 1 => (-1 + Real.sqrt 13) / 2 | 2 => 1 | 3 => 0 | 4 => 0

/-- Definitional unfolding of `exampleEigenvector1`. -/
lemma exampleEigenvector1_def : exampleEigenvector1 = fun
    | (0 : Fin 5) => (1 : ℝ) | 1 => (-1 + Real.sqrt 13) / 2 | 2 => 1 | 3 => 0 | 4 => 0 := rfl

/-- Explicit nonzero Dirichlet eigenfunction associated with `exampleEig2`. -/
def exampleEigenvector2 : Fin 5 → ℝ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 0

/-- Definitional unfolding of `exampleEigenvector2`. -/
lemma exampleEigenvector2_def : exampleEigenvector2 = fun
    | (0 : Fin 5) => (1 : ℝ) | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 0 := rfl

/-- Explicit nonzero Dirichlet eigenfunction associated with `exampleEig3`. -/
noncomputable def exampleEigenvector3 : Fin 5 → ℝ
  | 0 => 1 | 1 => (-1 - Real.sqrt 13) / 2 | 2 => 1 | 3 => 0 | 4 => 0

/-- Definitional unfolding of `exampleEigenvector3`. -/
lemma exampleEigenvector3_def : exampleEigenvector3 = fun
    | (0 : Fin 5) => (1 : ℝ) | 1 => (-1 - Real.sqrt 13) / 2 | 2 => 1 | 3 => 0 | 4 => 0 := rfl

/-- `exampleEigenvector1` vanishes on `∂Ω = {3, 4}`. -/
lemma exampleEigenvector1_boundary_zero {z : Fin 5}
    (hz : z ∈ vertexBoundary exampleGraph exampleOmega) : exampleEigenvector1 z = 0 := by
  rw [vertexBoundary_exampleOmega] at hz
  rcases (by simpa using hz : z = 3 ∨ z = 4) with rfl | rfl <;> rfl

/-- `exampleEigenvector2` vanishes on `∂Ω = {3, 4}`. -/
lemma exampleEigenvector2_boundary_zero {z : Fin 5}
    (hz : z ∈ vertexBoundary exampleGraph exampleOmega) : exampleEigenvector2 z = 0 := by
  rw [vertexBoundary_exampleOmega] at hz
  rcases (by simpa using hz : z = 3 ∨ z = 4) with rfl | rfl <;> rfl

/-- `exampleEigenvector3` vanishes on `∂Ω = {3, 4}`. -/
lemma exampleEigenvector3_boundary_zero {z : Fin 5}
    (hz : z ∈ vertexBoundary exampleGraph exampleOmega) : exampleEigenvector3 z = 0 := by
  rw [vertexBoundary_exampleOmega] at hz
  rcases (by simpa using hz : z = 3 ∨ z = 4) with rfl | rfl <;> rfl

private lemma neg_laplacianOmega_example_zero (u : Fin 5 → ℝ) (h3 : u 3 = 0) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure u 0 =
      (3 * u 0 - u 1 - u 2) / 3 := by
  rw [laplacianOmega_def, subgraphClosure_exampleOmega, Fin.sum_univ_five]
  simp [exampleGraph_adj_iff, h3]; ring

private lemma neg_laplacianOmega_example_one (u : Fin 5 → ℝ) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure u 1 =
      (2 * u 1 - u 0 - u 2) / 2 := by
  rw [laplacianOmega_def, subgraphClosure_exampleOmega, Fin.sum_univ_five]
  simp [exampleGraph_adj_iff]; ring

private lemma neg_laplacianOmega_example_two (u : Fin 5 → ℝ) (h4 : u 4 = 0) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure u 2 =
      (3 * u 2 - u 0 - u 1) / 3 := by
  rw [laplacianOmega_def, subgraphClosure_exampleOmega, Fin.sum_univ_five]
  simp [exampleGraph_adj_iff, h4]; ring

/-- `exampleEigenvector1` solves the Dirichlet eigenvalue equation with eigenvalue
`exampleEig1`. -/
theorem laplacianOmega_exampleEigenvector1 {x : Fin 5} (hx : x ∈ exampleOmega) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure exampleEigenvector1 x =
      exampleEig1 * exampleEigenvector1 x := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · rw [neg_laplacianOmega_example_zero _ rfl, exampleEig1_def]
    simp only [exampleEigenvector1]; ring
  · rw [neg_laplacianOmega_example_one, exampleEig1_def]
    simp only [exampleEigenvector1]; linear_combination (1 / 12 : ℝ) * hsq
  · rw [neg_laplacianOmega_example_two _ rfl, exampleEig1_def]
    simp only [exampleEigenvector1]; ring

/-- `exampleEigenvector2` solves the Dirichlet eigenvalue equation with eigenvalue
`exampleEig2`. -/
theorem laplacianOmega_exampleEigenvector2 {x : Fin 5} (hx : x ∈ exampleOmega) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure exampleEigenvector2 x =
      exampleEig2 * exampleEigenvector2 x := by
  rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · rw [neg_laplacianOmega_example_zero _ rfl, exampleEig2_def]
    simp only [exampleEigenvector2]; norm_num
  · rw [neg_laplacianOmega_example_one, exampleEig2_def]
    simp only [exampleEigenvector2]; norm_num
  · rw [neg_laplacianOmega_example_two _ rfl, exampleEig2_def]
    simp only [exampleEigenvector2]; norm_num

/-- `exampleEigenvector3` solves the Dirichlet eigenvalue equation with eigenvalue
`exampleEig3`. -/
theorem laplacianOmega_exampleEigenvector3 {x : Fin 5} (hx : x ∈ exampleOmega) :
    -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure exampleEigenvector3 x =
      exampleEig3 * exampleEigenvector3 x := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · rw [neg_laplacianOmega_example_zero _ rfl, exampleEig3_def]
    simp only [exampleEigenvector3]; ring
  · rw [neg_laplacianOmega_example_one, exampleEig3_def]
    simp only [exampleEigenvector3]; linear_combination (1 / 12 : ℝ) * hsq
  · rw [neg_laplacianOmega_example_two _ rfl, exampleEig3_def]
    simp only [exampleEigenvector3]; ring

private lemma graphIntegral_mul_laplacianOmega_of_eig {lam : ℝ} {f g : Fin 5 → ℝ}
    (hg : ∀ x ∈ exampleOmega,
      -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure g x = lam * g x) :
    graphIntegral exampleMeasure exampleOmega
      (fun x ↦ f x * laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure g x) =
      -(lam * graphIntegral exampleMeasure exampleOmega (fun x ↦ f x * g x)) := by
  have hcongr : graphIntegral exampleMeasure exampleOmega
      (fun x ↦ f x * laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure g x) =
      graphIntegral exampleMeasure exampleOmega ((-lam) • (fun x ↦ f x * g x)) :=
    graphIntegral_congr fun x hx ↦ by
      have hlap : laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure g x =
          -(lam * g x) := by linarith [hg x hx]
      rw [hlap, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr, graphIntegral_smul, neg_mul]

private lemma exists_dirichletEigenvalue_eq_of_eigenpair {lam : ℝ} {u : Fin 5 → ℝ}
    (hbdry : ∀ z ∈ vertexBoundary exampleGraph exampleOmega, u z = 0)
    (heig : ∀ x ∈ exampleOmega,
      -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure u x = lam * u x)
    (hne : ∃ x ∈ exampleOmega, u x ≠ 0) :
    ∃ j : Fin exampleOmega.card,
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure j = lam := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hexp := dirichlet_spectral_expansion isWeightedGraph_exampleGraph u hx₀
  have hex_j : ∃ j : Fin exampleOmega.card, graphIntegral exampleMeasure exampleOmega
      (fun y ↦ u y * dirichletEigenvec exampleGraph exampleOmega exampleWeight
        exampleMeasure j y) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hux₀ (hexp.trans (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_mul]))
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨j, ?_⟩
  let φ := dirichletEigenvec exampleGraph exampleOmega exampleWeight exampleMeasure j
  let ev := dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure j
  have hsymm := graphIntegral_mul_laplacianOmega_symm_of_boundary isWeightedGraph_exampleGraph
    exampleOmega .dirichlet (u := u) (v := φ) (fun z hz ↦ by simp [hbdry z hz])
    (fun z hz ↦ by
      simp [φ, dirichletEigenvec_boundary_zero exampleGraph exampleOmega exampleWeight
        exampleMeasure j hz])
  have hlhs := graphIntegral_mul_laplacianOmega_of_eig (f := u) (g := φ) (lam := ev)
    (fun _ hx ↦ laplacianOmega_dirichletEigenvec isWeightedGraph_exampleGraph j hx)
  have hrhs := graphIntegral_mul_laplacianOmega_of_eig (f := φ) (g := u) (lam := lam) heig
  rw [hlhs, hrhs, graphIntegral_congr (fun x _ ↦ mul_comm (φ x) (u x))] at hsymm
  have hmul : (ev - lam) * graphIntegral exampleMeasure exampleOmega (fun x ↦ u x * φ x) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hj)

private lemma eq_of_mem_three_mono {a b c x y z : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hxy : x < y) (hyz : y < z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    a = x ∧ b = y ∧ c = z := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with h1 | h1 | h1 <;>
    rcases hz with h2 | h2 | h2 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma dirichletEigenvalue_example_mem_triple (j : Fin exampleOmega.card) :
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure j =
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨0, by rw [exampleOmega_card]; norm_num⟩ ∨
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure j =
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨1, by rw [exampleOmega_card]; norm_num⟩ ∨
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure j =
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨2, by rw [exampleOmega_card]; norm_num⟩ := by
  have hj : j.val < 3 := by rw [← exampleOmega_card]; exact j.isLt
  interval_cases h : j.val
  · left; congr 1; exact Fin.ext h
  · right; left; congr 1; exact Fin.ext h
  · right; right; congr 1; exact Fin.ext h

private lemma dirichletEigenvalue_example_triple :
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨0, by rw [exampleOmega_card]; norm_num⟩ = exampleEig1 ∧
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨1, by rw [exampleOmega_card]; norm_num⟩ = exampleEig2 ∧
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨2, by rw [exampleOmega_card]; norm_num⟩ = exampleEig3 := by
  have hmono := dirichletEigenvalue_mono exampleGraph exampleOmega exampleWeight exampleMeasure
  have hab := hmono (show (⟨0, by rw [exampleOmega_card]; norm_num⟩ : Fin exampleOmega.card) ≤
    ⟨1, by rw [exampleOmega_card]; norm_num⟩ by simp [Fin.le_def])
  have hbc := hmono (show (⟨1, by rw [exampleOmega_card]; norm_num⟩ : Fin exampleOmega.card) ≤
    ⟨2, by rw [exampleOmega_card]; norm_num⟩ by simp [Fin.le_def])
  obtain ⟨j₁, hj₁⟩ := exists_dirichletEigenvalue_eq_of_eigenpair
    (fun _ hz ↦ exampleEigenvector1_boundary_zero hz)
    (fun _ hx ↦ laplacianOmega_exampleEigenvector1 hx)
    ⟨0, by simp [exampleOmega_def], by norm_num [exampleEigenvector1]⟩
  obtain ⟨j₂, hj₂⟩ := exists_dirichletEigenvalue_eq_of_eigenpair
    (fun _ hz ↦ exampleEigenvector2_boundary_zero hz)
    (fun _ hx ↦ laplacianOmega_exampleEigenvector2 hx)
    ⟨0, by simp [exampleOmega_def], by norm_num [exampleEigenvector2]⟩
  obtain ⟨j₃, hj₃⟩ := exists_dirichletEigenvalue_eq_of_eigenpair
    (fun _ hz ↦ exampleEigenvector3_boundary_zero hz)
    (fun _ hx ↦ laplacianOmega_exampleEigenvector3 hx)
    ⟨0, by simp [exampleOmega_def], by norm_num [exampleEigenvector3]⟩
  exact eq_of_mem_three_mono hab hbc exampleEig1_lt_exampleEig2 exampleEig2_lt_exampleEig3
    (hj₁ ▸ dirichletEigenvalue_example_mem_triple j₁)
    (hj₂ ▸ dirichletEigenvalue_example_mem_triple j₂)
    (hj₃ ▸ dirichletEigenvalue_example_mem_triple j₃)

/-- Exact principal (smallest) Dirichlet eigenvalue of `-Δ_Ω` on `exampleGraph`. -/
theorem dirichletEigenvalue_example_zero :
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
      ⟨0, by rw [exampleOmega_card]; norm_num⟩ = (5 - Real.sqrt 13) / 6 :=
  dirichletEigenvalue_example_triple.1

/-- Exact second Dirichlet eigenvalue of `-Δ_Ω` on `exampleGraph`. -/
theorem dirichletEigenvalue_example_one :
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
      ⟨1, by rw [exampleOmega_card]; norm_num⟩ = 4 / 3 :=
  dirichletEigenvalue_example_triple.2.1

/-- Exact third (largest) Dirichlet eigenvalue of `-Δ_Ω` on `exampleGraph`. -/
theorem dirichletEigenvalue_example_two :
    dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
      ⟨2, by rw [exampleOmega_card]; norm_num⟩ = (5 + Real.sqrt 13) / 6 :=
  dirichletEigenvalue_example_triple.2.2

/-- Every Dirichlet eigenvalue of `-Δ_Ω` on `exampleGraph` belongs to
`{exampleEig1, exampleEig2, exampleEig3}`. -/
theorem dirichlet_eigenvalue_mem_example {lam : ℝ} {u : Fin 5 → ℝ}
    (hbdry : ∀ z ∈ vertexBoundary exampleGraph exampleOmega, u z = 0)
    (heig : ∀ x ∈ exampleOmega,
      -laplacianOmega exampleGraph exampleOmega exampleWeight exampleMeasure u x = lam * u x)
    (hne : ∃ x ∈ exampleOmega, u x ≠ 0) :
    lam = exampleEig1 ∨ lam = exampleEig2 ∨ lam = exampleEig3 := by
  obtain ⟨j, hj⟩ := exists_dirichletEigenvalue_eq_of_eigenpair hbdry heig hne
  have hmem := dirichletEigenvalue_example_mem_triple j
  rw [hj, dirichletEigenvalue_example_zero, dirichletEigenvalue_example_one,
    dirichletEigenvalue_example_two] at hmem
  exact hmem

/-- Extinction regime parameter bound `0.1 < λ₁`. -/
theorem example_a_small_lt_eig1 : (1 / 10 : ℝ) < (5 - Real.sqrt 13) / 6 := by
  linarith [sqrt_thirteen_lt_four]

/-- Establishment regime parameter bound `λ₁ < 1.8`. -/
theorem example_eig1_lt_a_large : (5 - Real.sqrt 13) / 6 < (9 / 5 : ℝ) := by
  linarith [three_lt_sqrt_thirteen]

end DirichletSpectrum

end Papers.arxiv_2208_06637
