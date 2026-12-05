module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Piet Van Mieghem, "Linear
   Clustering Process on Networks", arXiv:2209.11617 (v1), https://arxiv.org/abs/2209.11617.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11617.SpectralConvergence
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complexity, Deflated Matrices, and Continuous-Time LCP

Formalizes Section 6.1.1 (Algorithm 2 and the `A ⊙ A^2` triangle-counting complexity),
Section 6.1.2 (deflated operators for computing `y_2`), and Appendix B (continuous-time LCP) of
Jokić and Van Mieghem (`arXiv:2209.11617v1`) under standard Lean axioms.

Equations involving `Δ⁻¹` carry `∀ i, 0 < G.degree i`. See `README.md` (Formalization Notes) for
details on the Section 6.1.2 deflated generator spectrum, the closed continuous-time weight
bounds `[-((d_i + d_j)/2 - 1)/(d_i d_j), τ / d_i]`, and the sufficient parameter condition
`τ > d_max - 1` for steady-state convergence on connected graphs with `2 ≤ |V|`.
-/

public section

open Filter Finset Matrix SimpleGraph
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2209_11617

section ComplexityAndTriangles

section Algorithm2

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Upper-triangular intermediate matrix `A_s` constructed by Algorithm
`\ref{alg:adjacency-squared}` (`2`-hop walks `i → j → m` with `i < m` and `G.Adj i m`). -/
noncomputable def algAdjacencySquaredUpper : Matrix V V ℝ :=
  ∑ i : V, ∑ j ∈ G.neighborFinset i,
    ∑ m ∈ (G.neighborFinset j \ Finset.univ.filter (· ≤ i)) ∩ G.neighborFinset i,
      Matrix.of fun a b ↦ if a = i ∧ b = m then (1 : ℝ) else 0

/-- Definitional expansion of `algAdjacencySquaredUpper`. -/
theorem algAdjacencySquaredUpper_def : algAdjacencySquaredUpper G =
    ∑ i : V, ∑ j ∈ G.neighborFinset i,
      ∑ m ∈ (G.neighborFinset j \ Finset.univ.filter (· ≤ i)) ∩ G.neighborFinset i,
        Matrix.of fun a b ↦ if a = i ∧ b = m then (1 : ℝ) else 0 := by rfl

/-- Symmetrized output `A_s + A_sᵀ` of Algorithm `\ref{alg:adjacency-squared}`. -/
noncomputable def algAdjacencySquared : Matrix V V ℝ :=
  algAdjacencySquaredUpper G + (algAdjacencySquaredUpper G)ᵀ

/-- Definitional expansion of `algAdjacencySquared`. -/
theorem algAdjacencySquared_def :
    algAdjacencySquared G = algAdjacencySquaredUpper G + (algAdjacencySquaredUpper G)ᵀ := by rfl

/-- Entrywise evaluation of `algAdjacencySquaredUpper`. -/
@[simp]
theorem algAdjacencySquaredUpper_apply (i m : V) :
    algAdjacencySquaredUpper G i m =
      if i < m ∧ G.Adj i m then ((commonNeighborFinset G i m).card : ℝ) else 0 := by
  rw [algAdjacencySquaredUpper_def]; simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hi' ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi'.symm]]
  have hinner : ∀ j ∈ G.neighborFinset i,
      (∑ m' ∈ (G.neighborFinset j \ Finset.univ.filter (· ≤ i)) ∩ G.neighborFinset i,
        if i = i ∧ m = m' then (1 : ℝ) else 0) =
        if m ∈ (G.neighborFinset j \ Finset.univ.filter (· ≤ i)) ∩ G.neighborFinset i
        then 1 else 0 := fun j _ ↦ by
    split_ifs with hm
    · rw [Finset.sum_eq_single_of_mem m hm fun m' _ hm' ↦ by simp [hm'.symm]]; simp
    · exact Finset.sum_eq_zero fun m' hm' ↦ by simp [show m ≠ m' from fun h ↦ hm (h ▸ hm')]
  rw [Finset.sum_congr rfl hinner]; split_ifs with him
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, commonNeighborFinset_def]
    congr 2; ext j
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_neighborFinset, not_le]
    exact ⟨fun ⟨hij, ⟨hmj, _⟩, _⟩ ↦ ⟨hij, hmj.symm⟩,
      fun ⟨hij, hmj⟩ ↦ ⟨hij, ⟨⟨hmj.symm, him.1⟩, him.2⟩⟩⟩
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hmem ↦ by
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_neighborFinset, not_le] at hmem
      exact (him ⟨hmem.1.2, hmem.2⟩).elim

/-- Correctness of Algorithm `\ref{alg:adjacency-squared}`:
`algAdjacencySquared G = G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)`. -/
theorem algAdjacencySquared_eq_adjMatrix_hadamard_sq :
    algAdjacencySquared G = G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2) := by
  ext i j
  rw [algAdjacencySquared_def, Matrix.add_apply, Matrix.transpose_apply,
    algAdjacencySquaredUpper_apply, algAdjacencySquaredUpper_apply, Matrix.hadamard_apply]
  by_cases hij : G.Adj i j
  · rw [← card_commonNeighborFinset_eq_adjMatrix_sq G i j, SimpleGraph.adjMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h hij).elim), one_mul]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬(j < i ∧ G.Adj j i) := fun h ↦ absurd (lt_trans hlt h.1) (lt_irrefl i)
      simp [hlt, hij, hnot]
    · exact absurd rfl (G.ne_of_adj hij)
    · have hnot : ¬(i < j ∧ G.Adj i j) := fun h ↦ absurd (lt_trans hgt h.1) (lt_irrefl j)
      simp [hnot, hgt, hij.symm, commonNeighborFinset_comm]
  · have h2 : ¬(j < i ∧ G.Adj j i) := fun h ↦ hij h.2.symm
    simp [h2, SimpleGraph.adjMatrix_apply, hij]

end Algorithm2

section ComplexityAndEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Operation-count sum `uᵀ (A ⊙ A^2) u` equals `tr(A^3)`. -/
theorem sum_adjMatrix_hadamard_sq_eq_trace_cube :
    ∑ i : V, ∑ j : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) i j =
      (G.adjMatrix ℝ ^ 3).trace := by
  have hsym : (G.adjMatrix ℝ ^ 2).IsSymm := by
    rw [Matrix.IsSymm, pow_two, Matrix.transpose_mul, G.transpose_adjMatrix]
  rw [Matrix.sum_hadamard_eq, hsym.eq, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]

/-- Equation `\eqref{Eq:A_squared_complexity_solution}`: `tr(A^3) = ∑ i, λ_i^3`. -/
theorem trace_adjMatrix_cube_eq_sum_eigenvalues (hA : (G.adjMatrix ℝ).IsHermitian) :
    (G.adjMatrix ℝ ^ 3).trace = ∑ i : V, hA.eigenvalues i ^ 3 := by
  have hpow : G.adjMatrix ℝ ^ 3 = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ)
      hA.eigenvectorUnitary ((Matrix.diagonal hA.eigenvalues) ^ 3) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow]; rfl
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_pow]
  simp [Matrix.trace]

/-- Spectral expansion `\eqref{Eq:A_squared_complexity}` of `uᵀ (A ⊙ A^2) u`. -/
theorem sum_adjMatrix_hadamard_sq_eq_spectral_sum (hA : (G.adjMatrix ℝ).IsHermitian) :
    ∑ a : V, ∑ b : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) a b =
      ∑ i : V, ∑ j : V, hA.eigenvalues i * hA.eigenvalues j ^ 2 *
        (((1 : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j))) *
          ((⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j)) ⬝ᵥ (1 : V → ℝ))) := by
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hconj : ∀ (k : ℕ) (a b : V), (G.adjMatrix ℝ ^ k) a b =
      ∑ i : V, hA.eigenvalues i ^ k * hA.eigenvectorBasis i a *
        hA.eigenvectorBasis i b := fun k a b ↦ by
    have hpow : G.adjMatrix ℝ ^ k = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ)
        hA.eigenvectorUnitary (Matrix.diagonal (fun j ↦ hA.eigenvalues j ^ k)) := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [← map_pow, Matrix.diagonal_pow]; congr 1
    rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal]
    have hstar : (star U) i b = U b i := by simp [Matrix.star_apply]
    change (U a i * hA.eigenvalues i ^ k) * (star U) i b = _
    rw [hstar]; simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]; ring
  have hlhs : ∑ a : V, ∑ b : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) a b =
      ∑ p : V × V, ∑ q : V × V, hA.eigenvalues q.1 * hA.eigenvalues q.2 ^ 2 *
        ((hA.eigenvectorBasis q.1 p.1 * hA.eigenvectorBasis q.2 p.1) *
          (hA.eigenvectorBasis q.1 p.2 * hA.eigenvectorBasis q.2 p.2)) := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 := hconj 1 a b; rw [pow_one] at h1
    rw [Matrix.hadamard_apply, h1, hconj 2 a b, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, dotProduct, Pi.mul_apply, Pi.one_apply,
    one_mul, mul_one]

/-- Reduction of `\eqref{Eq:A_squared_complexity}` to `\eqref{Eq:A_squared_complexity_solution}`
via eigenvector orthogonality. -/
theorem sum_eigenvalues_hadamard_sq_eq_sum_cube (hA : (G.adjMatrix ℝ).IsHermitian) :
    ∑ i : V, ∑ j : V, hA.eigenvalues i * hA.eigenvalues j ^ 2 *
        (((1 : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j))) *
          ((⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j)) ⬝ᵥ (1 : V → ℝ))) =
      ∑ i : V, hA.eigenvalues i ^ 3 := by
  have horth : ∀ i j : V,
      ((1 : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j))) =
        if i = j then 1 else 0 := fun i j ↦ by
    have hdot : ((1 : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j))) =
        ⟪hA.eigenvectorBasis j, hA.eigenvectorBasis i⟫_ℝ := by
      simp [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hdot]; split_ifs with hij
    · subst hij; simp [hA.eigenvectorBasis.orthonormal.1 i]
    · simp [hA.eigenvectorBasis.orthonormal.2 (Ne.symm hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : V, hA.eigenvalues i * hA.eigenvalues j ^ 2 *
        (((1 : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j))) *
          ((⇑(hA.eigenvectorBasis i) * ⇑(hA.eigenvectorBasis j)) ⬝ᵥ (1 : V → ℝ))) =
        if i = j then hA.eigenvalues i ^ 3 else 0 := fun j ↦ by
    rw [dotProduct_comm _ (1 : V → ℝ), horth]; by_cases hij : i = j <;> simp [hij]; ring
  simp [hterm]

/-- Triangle-trace identity: `tr(A^3)` equals `6` times the number of `3`-cliques in `G`. -/
theorem trace_adjMatrix_cube_eq_six_mul_card_triangles :
    (G.adjMatrix ℝ ^ 3).trace = 6 * ((G.cliqueFinset 3).card : ℝ) := by
  let T : Finset (V × V × V) :=
    Finset.univ.filter fun p ↦ G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1
  have htr : (G.adjMatrix ℝ ^ 3).trace = (T.card : ℝ) := by
    have hsum : (G.adjMatrix ℝ ^ 3).trace = ∑ p : V × V × V,
        G.adjMatrix ℝ p.1 p.2.1 * G.adjMatrix ℝ p.2.1 p.2.2 * G.adjMatrix ℝ p.2.2 p.1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    have hboole : ∀ p : V × V × V,
        G.adjMatrix ℝ p.1 p.2.1 * G.adjMatrix ℝ p.2.1 p.2.2 * G.adjMatrix ℝ p.2.2 p.1 =
          if G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1 then (1 : ℝ) else 0 :=
      fun p ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp_all
    rw [hsum]; simp_rw [hboole]; rw [Finset.sum_boole]
  let toTri : V × V × V → Finset V := fun p ↦ {p.1, p.2.1, p.2.2}
  have hmap : ∀ p ∈ T, toTri p ∈ G.cliqueFinset 3 := fun p hp ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨hp.1, hp.2.2.symm, hp.2.1⟩
  have hcard6 : ∀ s ∈ G.cliqueFinset 3, #{p ∈ T | toTri p = s} = 6 := fun s hs ↦ by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    rcases hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
    let F : Finset (V × V × V) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have heq : {p ∈ T | toTri p = {a, b, c}} = F := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, F, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hp, hset⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · have hm : ∀ w ∈ toTri (x, y, z), w ∈ ({a, b, c} : Finset V) := fun _ hw ↦ hset ▸ hw
        have hx : x ∈ ({a, b, c} : Finset V) := hm x (by simp [toTri])
        have hy : y ∈ ({a, b, c} : Finset V) := hm y (by simp [toTri])
        have hz : z ∈ ({a, b, c} : Finset V) := hm z (by simp [toTri])
        have hne := (⟨G.ne_of_adj hp.1, G.ne_of_adj hp.2.1, G.ne_of_adj hp.2.2⟩ :
          x ≠ y ∧ y ≠ z ∧ z ≠ x)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · rcases hmem with h | h | h | h | h | h <;> cases h
        · exact ⟨⟨hab, hbc, hac.symm⟩, rfl⟩
        all_goals exact ⟨⟨by simp_all [G.adj_comm], by simp_all [G.adj_comm],
          by simp_all [G.adj_comm]⟩,
          by (ext v; simp only [toTri, Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
    rw [heq]; simp [F, hab.ne, hab.ne.symm, hac.ne, hac.ne.symm, hbc.ne, hbc.ne.symm]
  rw [htr, Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hcard6,
    Finset.sum_const, smul_eq_mul, mul_comm]; push_cast; rfl

/-- Complexity bound `O(d_max * L)` for Algorithm `\ref{alg:adjacency-squared}`:
`∑ i, ∑ j, (A ⊙ A^2)_{ij} ≤ 2 * d_max * L`. -/
theorem sum_adjMatrix_hadamard_sq_le_two_mul_maxDegree_mul_edges :
    ∑ i : V, ∑ j : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) i j ≤
      2 * (G.maxDegree : ℝ) * (G.edgeFinset.card : ℝ) := by
  have hrow : ∀ i : V, ∑ j : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) i j ≤
      (G.degree i : ℝ) * (G.maxDegree : ℝ) := fun i ↦ by
    have hsplit : ∑ j : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) i j =
        ∑ j ∈ G.neighborFinset i, ((commonNeighborFinset G i j).card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mem_neighborFinset] at hj; rw [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), one_mul,
          card_commonNeighborFinset_eq_adjMatrix_sq]
      · intro j _ hj; rw [mem_neighborFinset] at hj
        simp [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply, hj]
    rw [hsplit]
    calc ∑ j ∈ G.neighborFinset i, ((commonNeighborFinset G i j).card : ℝ)
        ≤ ∑ _j ∈ G.neighborFinset i, (G.maxDegree : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [commonNeighborFinset_def]
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
            (by rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree i)
      _ = (G.degree i : ℝ) * (G.maxDegree : ℝ) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  calc ∑ i : V, ∑ j : V, (G.adjMatrix ℝ ⊙ (G.adjMatrix ℝ ^ 2)) i j
      ≤ ∑ i : V, (G.degree i : ℝ) * (G.maxDegree : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : V, (G.degree i : ℝ)) * (G.maxDegree : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (G.maxDegree : ℝ) * (G.edgeFinset.card : ℝ) := by
        have hdeg : ∑ i : V, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [hdeg]; ring

end ComplexityAndEigenvalues

end ComplexityAndTriangles

section DeflatedOperators

private lemma inv_card_smul_vecMulVec_one_mulVec {V : Type*} [Fintype V] :
    ((Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec (1 : V → ℝ) (1 : V → ℝ)) *ᵥ (1 : V → ℝ) = 1 := by
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  by_cases hV : Nonempty V
  · have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i; simp [dotProduct, hN]
  · ext i; exact (not_nonempty_iff.mp hV).elim i

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deflated discrete-time LCP operator `I + W - diag(W u) - N⁻¹ u uᵀ` (`\ref{SubSubSec:y_2}`).
-/
noncomputable def lcpDeflatedOperator (α δ : ℝ) : Matrix V V ℝ :=
  lcpOperator G α δ - (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec 1 1

/-- Definitional expansion of `lcpDeflatedOperator`. -/
theorem lcpDeflatedOperator_def (α δ : ℝ) : lcpDeflatedOperator G α δ =
    lcpOperator G α δ - (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec 1 1 := by rfl

/-- Deflated LCP generator `W - diag(W u) - N⁻¹ u uᵀ` (`\ref{SubSubSec:y_2}`). -/
noncomputable def lcpDeflatedGenerator (α δ : ℝ) : Matrix V V ℝ :=
  lcpGenerator G α δ - (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec 1 1

/-- Definitional expansion of `lcpDeflatedGenerator`. -/
theorem lcpDeflatedGenerator_def (α δ : ℝ) : lcpDeflatedGenerator G α δ =
    lcpGenerator G α δ - (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec 1 1 := by rfl

/-- Symmetry of `lcpDeflatedOperator G α δ`. -/
theorem isSymm_lcpDeflatedOperator (α δ : ℝ) : (lcpDeflatedOperator G α δ).IsSymm := by
  rw [lcpDeflatedOperator_def]
  exact (isSymm_lcpOperator G α δ).sub
    ((by ext i j; simp [Matrix.vecMulVec_apply] : (Matrix.vecMulVec (1 : V → ℝ) 1).IsSymm).smul _)

/-- Hermiticity of `lcpDeflatedOperator G α δ`. -/
theorem isHermitian_lcpDeflatedOperator (α δ : ℝ) : (lcpDeflatedOperator G α δ).IsHermitian :=
  isSymm_lcpDeflatedOperator G α δ

/-- Symmetry of `lcpDeflatedGenerator G α δ`. -/
theorem isSymm_lcpDeflatedGenerator (α δ : ℝ) : (lcpDeflatedGenerator G α δ).IsSymm := by
  rw [lcpDeflatedGenerator_def]
  exact (isSymm_lcpGenerator G α δ).sub
    ((by ext i j; simp [Matrix.vecMulVec_apply] : (Matrix.vecMulVec (1 : V → ℝ) 1).IsSymm).smul _)

/-- Hermiticity of `lcpDeflatedGenerator G α δ`. -/
theorem isHermitian_lcpDeflatedGenerator (α δ : ℝ) : (lcpDeflatedGenerator G α δ).IsHermitian :=
  isSymm_lcpDeflatedGenerator G α δ

/-- Relation `lcpDeflatedOperator G α δ = 1 + lcpDeflatedGenerator G α δ`. -/
theorem lcpDeflatedOperator_eq_one_add_lcpDeflatedGenerator (α δ : ℝ) :
    lcpDeflatedOperator G α δ = 1 + lcpDeflatedGenerator G α δ := by
  rw [lcpDeflatedOperator_def, lcpDeflatedGenerator_def, lcpOperator_def]; abel

/-- Deflating `lcpOperator G α δ` sends `1` to eigenvalue `0`. -/
@[simp]
theorem lcpDeflatedOperator_mulVec_one (α δ : ℝ) : lcpDeflatedOperator G α δ *ᵥ 1 = 0 := by
  rw [lcpDeflatedOperator_def, Matrix.sub_mulVec, lcpOperator_mulVec_one,
    inv_card_smul_vecMulVec_one_mulVec, sub_self]

/-- Deflating `lcpGenerator G α δ` sends `1` to eigenvalue `-1`. -/
@[simp]
theorem lcpDeflatedGenerator_mulVec_one (α δ : ℝ) : lcpDeflatedGenerator G α δ *ᵥ 1 = -1 := by
  rw [lcpDeflatedGenerator_def, Matrix.sub_mulVec, lcpGenerator_mulVec_one,
    inv_card_smul_vecMulVec_one_mulVec, zero_sub]

/-- On any mean-zero vector (`1 ⬝ᵥ v = 0`), `lcpDeflatedOperator` agrees with `lcpOperator`. -/
theorem lcpDeflatedOperator_mulVec_eq_of_dotProduct_eq_zero (α δ : ℝ) {v : V → ℝ}
    (hv : (1 : V → ℝ) ⬝ᵥ v = 0) :
    lcpDeflatedOperator G α δ *ᵥ v = lcpOperator G α δ *ᵥ v := by
  rw [lcpDeflatedOperator_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    hv, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]

/-- On any eigenvector `v` of `lcpOperator` with `1 ⬝ᵥ v = 0`, `lcpDeflatedOperator` preserves
`(v, μ)`. -/
theorem lcpDeflatedOperator_mulVec_of_dotProduct_eq_zero (α δ μ : ℝ) {v : V → ℝ}
    (hv : (1 : V → ℝ) ⬝ᵥ v = 0) (heig : lcpOperator G α δ *ᵥ v = μ • v) :
    lcpDeflatedOperator G α δ *ᵥ v = μ • v := by
  rw [lcpDeflatedOperator_mulVec_eq_of_dotProduct_eq_zero G α δ hv, heig]

/-- On any mean-zero vector (`1 ⬝ᵥ v = 0`), `lcpDeflatedGenerator` agrees with `lcpGenerator`. -/
theorem lcpDeflatedGenerator_mulVec_eq_of_dotProduct_eq_zero (α δ : ℝ) {v : V → ℝ}
    (hv : (1 : V → ℝ) ⬝ᵥ v = 0) :
    lcpDeflatedGenerator G α δ *ᵥ v = lcpGenerator G α δ *ᵥ v := by
  rw [lcpDeflatedGenerator_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    hv, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]

/-- On any eigenvector `v` of `lcpGenerator` with `1 ⬝ᵥ v = 0`, `lcpDeflatedGenerator` preserves
`(v, β)`. -/
theorem lcpDeflatedGenerator_mulVec_of_dotProduct_eq_zero (α δ β : ℝ) {v : V → ℝ}
    (hv : (1 : V → ℝ) ⬝ᵥ v = 0) (heig : lcpGenerator G α δ *ᵥ v = β • v) :
    lcpDeflatedGenerator G α δ *ᵥ v = β • v := by
  rw [lcpDeflatedGenerator_mulVec_eq_of_dotProduct_eq_zero G α δ hv, heig]

end DeflatedOperators

section ContinuousLCP

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Normalized continuous-time LCP weight matrix `W` with effective attraction rate `τ = α / δ`. -/
noncomputable def lcpContinuousWeightMatrix (τ : ℝ) : Matrix V V ℝ := lcpWeightMatrix G τ 1

/-- Definitional expansion of `lcpContinuousWeightMatrix`. -/
theorem lcpContinuousWeightMatrix_def (τ : ℝ) :
    lcpContinuousWeightMatrix G τ = lcpWeightMatrix G τ 1 := by rfl

/-- Normalized continuous-time LCP generator `A ⊙ W - diag((A ⊙ W) *ᵥ 1)`. -/
noncomputable def lcpContinuousGenerator (τ : ℝ) : Matrix V V ℝ :=
  G.adjMatrix ℝ ⊙ lcpContinuousWeightMatrix G τ -
    Matrix.diagonal ((G.adjMatrix ℝ ⊙ lcpContinuousWeightMatrix G τ) *ᵥ 1)

/-- Definitional expansion of `lcpContinuousGenerator`. -/
theorem lcpContinuousGenerator_def (τ : ℝ) : lcpContinuousGenerator G τ =
    G.adjMatrix ℝ ⊙ lcpContinuousWeightMatrix G τ -
      Matrix.diagonal ((G.adjMatrix ℝ ⊙ lcpContinuousWeightMatrix G τ) *ᵥ 1) := by rfl

/-- Non-adjacent entries of `lcpContinuousWeightMatrix G τ` vanish. -/
@[simp]
theorem lcpContinuousWeightMatrix_apply_of_not_adj (τ : ℝ) {i j : V} (hij : ¬G.Adj i j) :
    lcpContinuousWeightMatrix G τ i j = 0 := lcpWeightMatrix_apply_of_not_adj G τ 1 hij

/-- Diagonal entries of `lcpContinuousWeightMatrix G τ` vanish. -/
theorem lcpContinuousWeightMatrix_diag (τ : ℝ) (i : V) :
    lcpContinuousWeightMatrix G τ i i = 0 := lcpWeightMatrix_diag G τ 1 i

/-- Entrywise formula for `lcpContinuousWeightMatrix G τ` on adjacent vertices. -/
theorem lcpContinuousWeightMatrix_apply_of_adj (hdeg : ∀ i : V, 0 < G.degree i) (τ : ℝ)
    {i j : V} (hij : G.Adj i j) :
    lcpContinuousWeightMatrix G τ i j =
      (τ * (((commonNeighborFinset G j i).card : ℝ) + 1) -
        ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
        ((G.degree i : ℝ) * (G.degree j : ℝ)) := by
  rw [lcpContinuousWeightMatrix_def, lcpWeightMatrix_apply_of_adj G hdeg τ 1 hij, one_mul]

/-- Symmetry of `lcpContinuousWeightMatrix G τ`. -/
theorem isSymm_lcpContinuousWeightMatrix (τ : ℝ) : (lcpContinuousWeightMatrix G τ).IsSymm :=
  isSymm_lcpWeightMatrix G τ 1

/-- Hermiticity of `lcpContinuousWeightMatrix G τ`. -/
theorem isHermitian_lcpContinuousWeightMatrix (τ : ℝ) :
    (lcpContinuousWeightMatrix G τ).IsHermitian := isSymm_lcpContinuousWeightMatrix G τ

/-- Time-rescaling identity `W(α, δ) = δ • W_cont(α / δ)` for `δ ≠ 0`. -/
theorem lcpWeightMatrix_eq_smul_continuous (α : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    lcpWeightMatrix G α δ = δ • lcpContinuousWeightMatrix G (α / δ) := by
  rw [lcpContinuousWeightMatrix_def, lcpWeightMatrix_def, lcpWeightMatrix_def, smul_sub,
    smul_smul, smul_smul, show δ * (α / δ + 1) = α + δ by field_simp [hδ],
    show δ * (1 / 2) = δ / 2 by ring]

private lemma adjMatrix_hadamard_lcpContinuousWeightMatrix (τ : ℝ) :
    G.adjMatrix ℝ ⊙ lcpContinuousWeightMatrix G τ = lcpContinuousWeightMatrix G τ := by
  ext i j
  by_cases hij : G.Adj i j <;> simp [Matrix.hadamard_apply, SimpleGraph.adjMatrix_apply, hij]

/-- Identification of `lcpContinuousGenerator G τ` with `lcpGenerator G τ 1`. -/
theorem lcpContinuousGenerator_eq_lcpGenerator (τ : ℝ) :
    lcpContinuousGenerator G τ = lcpGenerator G τ 1 := by
  rw [lcpContinuousGenerator_def, adjMatrix_hadamard_lcpContinuousWeightMatrix,
    lcpContinuousWeightMatrix_def, lcpGenerator_def]

/-- `lcpContinuousGenerator G τ` equals `-(lcpContinuousWeightMatrix G τ).outLaplacian`. -/
theorem lcpContinuousGenerator_eq_neg_outLaplacian (τ : ℝ) :
    lcpContinuousGenerator G τ = -(lcpContinuousWeightMatrix G τ).outLaplacian := by
  rw [lcpContinuousGenerator_eq_lcpGenerator, lcpGenerator_eq_neg_outLaplacian,
    lcpContinuousWeightMatrix_def]

/-- Symmetry of `lcpContinuousGenerator G τ`. -/
theorem isSymm_lcpContinuousGenerator (τ : ℝ) : (lcpContinuousGenerator G τ).IsSymm := by
  rw [lcpContinuousGenerator_eq_lcpGenerator]; exact isSymm_lcpGenerator G τ 1

/-- Hermiticity of `lcpContinuousGenerator G τ`. -/
theorem isHermitian_lcpContinuousGenerator (τ : ℝ) : (lcpContinuousGenerator G τ).IsHermitian :=
  isSymm_lcpContinuousGenerator G τ

/-- The all-ones vector lies in the kernel of `lcpContinuousGenerator G τ`. -/
@[simp]
theorem lcpContinuousGenerator_mulVec_one (τ : ℝ) : lcpContinuousGenerator G τ *ᵥ 1 = 0 := by
  rw [lcpContinuousGenerator_eq_lcpGenerator, lcpGenerator_mulVec_one]

private lemma degree_pair_add_eq {i j : V} :
    (G.degree j : ℝ) + (G.degree i : ℝ) = ((diffNeighbors G j i).card : ℝ) +
      (diffNeighbors G i j).card + 2 * ((commonNeighborFinset G j i).card : ℝ) := by
  have hj : (G.degree j : ℝ) = ((diffNeighbors G j i).card : ℝ) +
      ((commonNeighborFinset G j i).card : ℝ) := by
    exact_mod_cast degree_eq_card_diff_add_card_common G j i
  have hi : (G.degree i : ℝ) = ((diffNeighbors G i j).card : ℝ) +
      ((commonNeighborFinset G j i).card : ℝ) := by
    rw [commonNeighborFinset_comm]; exact_mod_cast degree_eq_card_diff_add_card_common G i j
  linarith

private lemma lcpContinuousWeightMatrix_adj_ident (hdeg : ∀ k : V, 0 < G.degree k) (τ : ℝ)
    {i j : V} (hij : G.Adj i j) :
    lcpContinuousWeightMatrix G τ i j - (-((((G.degree i : ℝ) + (G.degree j : ℝ)) / 2 - 1) /
        ((G.degree i : ℝ) * (G.degree j : ℝ)))) =
      (τ * (((commonNeighborFinset G j i).card : ℝ) + 1) +
        ((commonNeighborFinset G j i).card : ℝ)) / ((G.degree i : ℝ) * (G.degree j : ℝ)) ∧
    τ / (G.degree i : ℝ) - lcpContinuousWeightMatrix G τ i j =
      (τ * ((G.degree j : ℝ) - (((commonNeighborFinset G j i).card : ℝ) + 1)) +
        ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
        ((G.degree i : ℝ) * (G.degree j : ℝ)) := by
  have hdi : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr (hdeg i)
  have hdj : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr (hdeg j)
  have hadd := degree_pair_add_eq G (i := i) (j := j)
  rw [lcpContinuousWeightMatrix_apply_of_adj G hdeg τ hij]
  refine ⟨by field_simp [hdi.ne', hdj.ne']; linarith, by field_simp [hdi.ne', hdj.ne']; ring⟩

/-- **Repaired continuous-time entry bounds** (Appendix `\ref{Sec_Continuous_time}`): for
adjacent `i, j` and `0 ≤ τ`, `w_{ij}` lies in `[-((d_i + d_j)/2 - 1)/(d_i d_j), τ / d_i]`. -/
theorem lcpContinuousWeightMatrix_bounds_of_adj (hdeg : ∀ k : V, 0 < G.degree k) {τ : ℝ}
    (hτ : 0 ≤ τ) {i j : V} (hij : G.Adj i j) :
    -((((G.degree i : ℝ) + (G.degree j : ℝ)) / 2 - 1) /
        ((G.degree i : ℝ) * (G.degree j : ℝ))) ≤ lcpContinuousWeightMatrix G τ i j ∧
      lcpContinuousWeightMatrix G τ i j ≤ τ / (G.degree i : ℝ) := by
  obtain ⟨hl, hu⟩ := lcpContinuousWeightMatrix_adj_ident G hdeg τ hij
  have hden : 0 < (G.degree i : ℝ) * (G.degree j : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (hdeg i)) (Nat.cast_pos.mpr (hdeg j))
  have hc : (0 : ℝ) ≤ ((commonNeighborFinset G j i).card : ℝ) := Nat.cast_nonneg _
  have hdj : ((commonNeighborFinset G j i).card : ℝ) + 1 ≤ (G.degree j : ℝ) := by
    have h := card_commonNeighborFinset_add_one_le_degree G hij
    rw [commonNeighborFinset_comm] at h; exact_mod_cast h
  have htwo : (2 : ℝ) ≤ ((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card := by
    exact_mod_cast two_le_card_diffNeighbors_add_of_adj G hij
  refine ⟨sub_nonneg.mp (hl ▸ div_nonneg (add_nonneg (mul_nonneg hτ (by linarith)) hc) hden.le),
    sub_nonneg.mp (hu ▸ div_nonneg
      (add_nonneg (mul_nonneg hτ (sub_nonneg.mpr hdj)) (by linarith)) hden.le)⟩

/-- Strict-interior continuous-time entry bounds when `0 < |N_i ∩ N_j|` and
`2 < |N_j \ N_i| + |N_i \ N_j|`. -/
theorem lcpContinuousWeightMatrix_strict_bounds_of_adj (hdeg : ∀ k : V, 0 < G.degree k) {τ : ℝ}
    (hτ : 0 ≤ τ) {i j : V} (hij : G.Adj i j) (hc : 0 < (commonNeighborFinset G i j).card)
    (hdiff : 2 < (diffNeighbors G j i).card + (diffNeighbors G i j).card) :
    -((((G.degree i : ℝ) + (G.degree j : ℝ)) / 2 - 1) /
        ((G.degree i : ℝ) * (G.degree j : ℝ))) < lcpContinuousWeightMatrix G τ i j ∧
      lcpContinuousWeightMatrix G τ i j < τ / (G.degree i : ℝ) := by
  obtain ⟨hl, hu⟩ := lcpContinuousWeightMatrix_adj_ident G hdeg τ hij
  have hden : 0 < (G.degree i : ℝ) * (G.degree j : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (hdeg i)) (Nat.cast_pos.mpr (hdeg j))
  have hc_pos : (0 : ℝ) < ((commonNeighborFinset G j i).card : ℝ) := by
    rw [commonNeighborFinset_comm]; exact_mod_cast hc
  have hdj : ((commonNeighborFinset G j i).card : ℝ) + 1 ≤ (G.degree j : ℝ) := by
    have h := card_commonNeighborFinset_add_one_le_degree G hij
    rw [commonNeighborFinset_comm] at h; exact_mod_cast h
  have htwo : (2 : ℝ) < ((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card := by
    exact_mod_cast hdiff
  refine ⟨sub_pos.mp (hl ▸ div_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg hτ (by linarith)) hc_pos) hden),
    sub_pos.mp (hu ▸ div_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg hτ (sub_nonneg.mpr hdj)) (by linarith)) hden)⟩

/-- Continuous-time LCP trajectory `x(t) = exp(t • H) *ᵥ x₀`. -/
noncomputable def lcpContinuousTrajectory (τ : ℝ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  NormedSpace.exp (t • lcpContinuousGenerator G τ) *ᵥ x₀

/-- Definitional expansion of `lcpContinuousTrajectory`. -/
theorem lcpContinuousTrajectory_def (τ : ℝ) (x₀ : V → ℝ) (t : ℝ) :
    lcpContinuousTrajectory G τ x₀ t =
      NormedSpace.exp (t • lcpContinuousGenerator G τ) *ᵥ x₀ := by rfl

/-- At `t = 0`, the continuous-time trajectory equals `x₀`. -/
@[simp]
theorem lcpContinuousTrajectory_zero (τ : ℝ) (x₀ : V → ℝ) :
    lcpContinuousTrajectory G τ x₀ 0 = x₀ := by simp [lcpContinuousTrajectory_def]

private lemma hasDerivAt_exp_smul_mulVec {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (x : W → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ NormedSpace.exp (u • A) *ᵥ x)
      ((NormedSpace.exp (t • A) * A) *ᵥ x) t := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix W W ℝ →L[ℝ] (W → ℝ) :=
    { toFun := (· *ᵥ x), map_add' := fun M N ↦ Matrix.add_mulVec M N x,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M x,
      cont := continuous_id.matrix_mulVec continuous_const }
  open scoped Matrix.Norms.Operator in
  exact φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private lemma exp_smul_mulVec_of_eigenvector {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℝ} {v : W → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ v = Real.exp (t * μ) • v := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ Real.exp (-u * μ) • (NormedSpace.exp (u • A) *ᵥ v)) 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-u * μ)) (-μ * Real.exp (-s * μ)) s := by
      simpa [Real.exp_eq_exp_ℝ, mul_comm, neg_mul] using hasDerivAt_exp_smul_const (-μ) s
    have h2 : HasDerivAt (fun u ↦ NormedSpace.exp (u • A) *ᵥ v)
        (μ • (NormedSpace.exp (s • A) *ᵥ v)) s := by
      have h := hasDerivAt_exp_smul_mulVec A v s
      rwa [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul] at h
    convert h1.smul h2 using 1
    rw [smul_smul, ← add_smul, show Real.exp (-s * μ) * μ + -μ * Real.exp (-s * μ) = 0 by ring,
      zero_smul]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mulVec] at hconst
  calc NormedSpace.exp (t • A) *ᵥ v
      = (Real.exp (t * μ) * Real.exp (-t * μ)) • (NormedSpace.exp (t • A) *ᵥ v) := by
        rw [← Real.exp_add, show t * μ + -t * μ = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (t * μ) • (Real.exp (-t * μ) • (NormedSpace.exp (t • A) *ᵥ v)) :=
        (smul_smul _ _ _).symm
    _ = Real.exp (t * μ) • v := by rw [hconst]

/-- Matrix differential equation `\eqref{law_continuous_time_matrix}`. -/
theorem hasDerivAt_lcpContinuousTrajectory (τ : ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (lcpContinuousTrajectory G τ x₀)
      (lcpContinuousGenerator G τ *ᵥ lcpContinuousTrajectory G τ x₀ t) t := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix V V ℝ →L[ℝ] (V → ℝ) :=
    { toFun := (· *ᵥ x₀), map_add' := fun A B ↦ Matrix.add_mulVec A B x₀,
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A x₀,
      cont := continuous_id.matrix_mulVec continuous_const }
  open scoped Matrix.Norms.Operator in
  have hcomp : HasDerivAt (lcpContinuousTrajectory G τ x₀)
      (φ (lcpContinuousGenerator G τ * NormedSpace.exp (t • lcpContinuousGenerator G τ))) t :=
    φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (lcpContinuousGenerator G τ) t)
  have hder : φ (lcpContinuousGenerator G τ * NormedSpace.exp (t • lcpContinuousGenerator G τ)) =
      lcpContinuousGenerator G τ *ᵥ lcpContinuousTrajectory G τ x₀ t := by
    simp [φ, lcpContinuousTrajectory_def, Matrix.mulVec_mulVec]
  rwa [hder] at hcomp

/-- Componentwise normalized continuous-time LCP ODE `\eqref{law_continuous_time_normalized}`. -/
theorem hasDerivAt_lcpContinuousTrajectory_apply (hdeg : ∀ k : V, 0 < G.degree k)
    (τ : ℝ) (x₀ : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ lcpContinuousTrajectory G τ x₀ s i)
      (∑ j ∈ G.neighborFinset i,
        ((τ * (((commonNeighborFinset G j i).card : ℝ) + 1) -
          ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
          ((G.degree i : ℝ) * (G.degree j : ℝ))) *
        (lcpContinuousTrajectory G τ x₀ t j - lcpContinuousTrajectory G τ x₀ t i)) t := by
  let eval : (V → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply i }
  have hcomp := eval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lcpContinuousTrajectory G τ x₀ t)
  have hrhs : (lcpContinuousGenerator G τ *ᵥ lcpContinuousTrajectory G τ x₀ t) i =
      ∑ j ∈ G.neighborFinset i,
        ((τ * (((commonNeighborFinset G j i).card : ℝ) + 1) -
          ((((diffNeighbors G j i).card : ℝ) + (diffNeighbors G i j).card) / 2 - 1)) /
          ((G.degree i : ℝ) * (G.degree j : ℝ))) *
        (lcpContinuousTrajectory G τ x₀ t j - lcpContinuousTrajectory G τ x₀ t i) := by
    rw [lcpContinuousGenerator_eq_neg_outLaplacian, Matrix.neg_mulVec, Pi.neg_apply,
      Matrix.outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib,
      ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mem_neighborFinset] at hj; rw [lcpContinuousWeightMatrix_apply_of_adj G hdeg τ hj]; ring
    · intro j _ hj; rw [mem_neighborFinset] at hj
      rw [lcpContinuousWeightMatrix_apply_of_not_adj G τ hj, zero_mul, neg_zero]
  change HasDerivAt (fun s ↦ lcpContinuousTrajectory G τ x₀ s i)
    ((lcpContinuousGenerator G τ *ᵥ lcpContinuousTrajectory G τ x₀ t) i) t at hcomp
  rwa [hrhs] at hcomp

/-- Constant steady state of `1` in continuous time: `lcpContinuousTrajectory G τ 1 t = 1`. -/
theorem lcpContinuousTrajectory_one (τ : ℝ) (t : ℝ) : lcpContinuousTrajectory G τ 1 t = 1 := by
  simpa [lcpContinuousTrajectory_def] using exp_smul_mulVec_of_eigenvector
    ((lcpContinuousGenerator_mulVec_one G τ).trans (zero_smul ℝ (1 : V → ℝ)).symm) t

/-- Shift invariance of the continuous-time LCP trajectory. -/
theorem lcpContinuousTrajectory_add_const (τ : ℝ) (x₀ : V → ℝ) (s : ℝ) (t : ℝ) :
    lcpContinuousTrajectory G τ (fun i ↦ x₀ i + s) t =
      fun i ↦ lcpContinuousTrajectory G τ x₀ t i + s := by
  rw [show (fun i ↦ x₀ i + s) = x₀ + s • (1 : V → ℝ) by ext; simp, lcpContinuousTrajectory_def,
    Matrix.mulVec_add, Matrix.mulVec_smul, ← lcpContinuousTrajectory_def,
    ← lcpContinuousTrajectory_def, lcpContinuousTrajectory_one]
  ext; simp

/-- Spectral characterization for continuous-time convergence when `G` is connected (`2 ≤ |V|`)
and `τ > G.maxDegree - 1`. -/
theorem lcpContinuousGenerator_eigenvalues_of_connected (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {τ : ℝ} (hτ : (G.maxDegree : ℝ) - 1 < τ) :
    (lcpContinuousWeightMatrix G τ).supportSimpleGraph = G ∧
      (isHermitian_lcpContinuousGenerator G τ).eigenvalues₀
          ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ = 0 ∧
      (∀ k : Fin (Fintype.card V), 0 < k.1 →
        (isHermitian_lcpContinuousGenerator G τ).eigenvalues₀ k < 0) ∧
      (∀ v : V → ℝ, lcpContinuousGenerator G τ *ᵥ v = 0 → ∃ c : ℝ, v = fun _ ↦ c) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hcard)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ i : V, 0 < G.degree i := fun i ↦ hconn.preconnected.degree_pos_of_nontrivial i
  have hmax_ge : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (hdeg i) (G.degree_le_maxDegree i))
  have hW_adj_pos : ∀ u v : V, G.Adj u v → 0 < lcpContinuousWeightMatrix G τ u v :=
    fun u v huv ↦ by
      rw [lcpContinuousWeightMatrix_apply_of_adj G hdeg τ huv]
      refine div_pos ?_ (mul_pos (Nat.cast_pos.mpr (hdeg u)) (Nat.cast_pos.mpr (hdeg v)))
      have hadd := degree_pair_add_eq G (i := u) (j := v)
      have hdu : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
      have hdv : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
      have hc : (0 : ℝ) ≤ ((commonNeighborFinset G v u).card : ℝ) := Nat.cast_nonneg _
      have hτ_le : τ ≤ τ * (((commonNeighborFinset G v u).card : ℝ) + 1) := by nlinarith
      linarith
  have hsupp : (lcpContinuousWeightMatrix G τ).supportSimpleGraph = G := by
    ext u v; rw [(isSymm_lcpContinuousWeightMatrix G τ).supportSimpleGraph_adj]
    refine ⟨fun ⟨_, hpos⟩ ↦ by_contra fun hnot ↦ ?_,
      fun huv ↦ ⟨G.ne_of_adj huv, hW_adj_pos u v huv⟩⟩
    rw [lcpContinuousWeightMatrix_apply_of_not_adj G τ hnot] at hpos; exact lt_irrefl 0 hpos
  have hW_nn : ∀ u v : V, 0 ≤ lcpContinuousWeightMatrix G τ u v := fun u v ↦ by
    by_cases huv : G.Adj u v
    · exact (hW_adj_pos u v huv).le
    · rw [lcpContinuousWeightMatrix_apply_of_not_adj G τ huv]
  have hW_symm := isSymm_lcpContinuousWeightMatrix G τ
  have hsimple : ∀ v : V → ℝ, lcpContinuousGenerator G τ *ᵥ v = 0 → ∃ c : ℝ, v = fun _ ↦ c :=
    fun v hv ↦ by
      rw [lcpContinuousGenerator_eq_neg_outLaplacian, Matrix.neg_mulVec, neg_eq_zero] at hv
      exact Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hW_nn
        (hW_symm.isStronglyConnected_iff_connected.mpr (by rwa [hsupp])) hv
  have hpsd : (lcpContinuousWeightMatrix G τ).outLaplacian.PosSemidef := by
    rw [← Matrix.symOutLaplacian_eq_of_isSymm hW_symm]
    exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hW_nn hW_symm.isWeightBalanced
  have hH := isHermitian_lcpContinuousGenerator G τ
  have heig_le : ∀ j : V, hH.eigenvalues j ≤ 0 := fun j ↦ by
    rw [hH.eigenvalues_eq j]; simp only [RCLike.re_to_real, star_trivial,
      lcpContinuousGenerator_eq_neg_outLaplacian, Matrix.neg_mulVec, dotProduct_neg]
    exact neg_nonpos.mpr (hpsd.dotProduct_mulVec_nonneg _)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have he_eq : ∀ k : Fin (Fintype.card V), hH.eigenvalues₀ k = hH.eigenvalues (e k) := fun k ↦ by
    simp [Matrix.IsHermitian.eigenvalues, e]
  have h0_eq : hH.eigenvalues₀ ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩ = 0 := by
    refine le_antisymm (by rw [he_eq]; exact heig_le _) ?_
    by_contra hlt; push Not at hlt
    let u1 : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
    have hzero : ∀ j : V, ⟪hH.eigenvectorBasis j, u1⟫_ℝ = 0 := fun j ↦ by
      have h1 : ⇑(hH.eigenvectorBasis j) ⬝ᵥ (lcpContinuousGenerator G τ *ᵥ (1 : V → ℝ)) = 0 := by
        rw [lcpContinuousGenerator_mulVec_one, dotProduct_zero]
      have h2 : ⇑(hH.eigenvectorBasis j) ⬝ᵥ (lcpContinuousGenerator G τ *ᵥ (1 : V → ℝ)) =
          hH.eigenvalues j * (⇑(hH.eigenvectorBasis j) ⬝ᵥ (1 : V → ℝ)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (isSymm_lcpContinuousGenerator G τ).eq, hH.mulVec_eigenvectorBasis j, smul_dotProduct,
          smul_eq_mul]
      simpa [u1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
        (mul_eq_zero.mp (h2.symm.trans h1)).resolve_left
          (lt_of_le_of_lt (hH.eigenvalues₀_antitone (Fin.zero_le _)) hlt).ne
    have hnorm0 : ‖u1‖ ^ 2 = 0 := by
      rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right u1]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))) (Classical.arbitrary V))
  refine ⟨hsupp, h0_eq, fun k hk ↦ lt_of_le_of_ne (by rw [he_eq]; exact heig_le _) fun hk_eq ↦ ?_,
    hsimple⟩
  let idx₀ : Fin (Fintype.card V) := ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩
  have hj_ne : e k ≠ e idx₀ := fun heq ↦ by
    have : k.1 = 0 := congrArg Fin.val (e.injective heq); omega
  obtain ⟨c₀, hc₀⟩ := hsimple _ (by rw [hH.mulVec_eigenvectorBasis (e idx₀), ← he_eq, h0_eq,
    zero_smul])
  obtain ⟨ck, hck⟩ := hsimple _ (by rw [hH.mulVec_eigenvectorBasis (e k), ← he_eq, hk_eq,
    zero_smul])
  have horth : ⟪hH.eigenvectorBasis (e idx₀), hH.eigenvectorBasis (e k)⟫_ℝ = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hj_ne.symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc₀, hck] at horth
  have hN : (Fintype.card V : ℝ) * (ck * c₀) = 0 := by
    simpa [dotProduct, Finset.sum_const, nsmul_eq_mul, mul_assoc] using horth
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left
      (Nat.cast_pos.mpr Fintype.card_pos).ne') with rfl | rfl
  · exact hH.eigenvectorBasis.orthonormal.ne_zero (e k) (WithLp.ofLp_injective _ hck)
  · exact hH.eigenvectorBasis.orthonormal.ne_zero (e idx₀) (WithLp.ofLp_injective _ hc₀)

private lemma tendsto_finset_sum_nhds {α β ι : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {f : ι → α → β} {l : Filter α} {s : Finset ι}
    {b : ι → β} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Repaired continuous-time convergence** (Appendix `\ref{Sec_Continuous_time}`): for a
connected graph `G` with `2 ≤ |V|` and `τ > G.maxDegree - 1`, `lcpContinuousTrajectory G τ x₀ t`
converges as `t → ∞` to `((1 ⬝ᵥ x₀) / N) • 1`. -/
theorem tendsto_lcpContinuousTrajectory (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {τ : ℝ} (hτ : (G.maxDegree : ℝ) - 1 < τ) (x₀ : V → ℝ) :
    Tendsto (lcpContinuousTrajectory G τ x₀) atTop
      (𝓝 ((((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hcard)
  let hH := isHermitian_lcpContinuousGenerator G τ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx₀ : Fin (Fintype.card V) := ⟨0, Nat.lt_of_lt_of_le (by decide) hcard⟩
  let j₀ : V := e idx₀
  obtain ⟨_, h0_eq, hneg, hsimple⟩ :=
    lcpContinuousGenerator_eigenvalues_of_connected G hconn hcard hτ
  have heig_j₀ : hH.eigenvalues j₀ = 0 := by
    simpa [j₀, idx₀, Matrix.IsHermitian.eigenvalues, e] using h0_eq
  have heig_neg : ∀ j : V, j ≠ j₀ → hH.eigenvalues j < 0 := fun j hj ↦
    hneg (e.symm j) (Nat.pos_of_ne_zero fun h0 ↦
      hj (by rw [← e.apply_symm_apply j, (Fin.ext h0 : e.symm j = idx₀)]))
  have hx₀_repr : x₀ = ∑ j : V, (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀) • ⇑(hH.eigenvectorBasis j) := by
    have hof := congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x₀))
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hof.symm
  have hj₀_proj : (⇑(hH.eigenvectorBasis j₀) ⬝ᵥ x₀) • ⇑(hH.eigenvectorBasis j₀) =
      (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
    obtain ⟨c, hc⟩ := hsimple _ (by rw [hH.mulVec_eigenvectorBasis j₀, heig_j₀, zero_smul])
    have hnorm : (⇑(hH.eigenvectorBasis j₀) : V → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j₀) = 1 := by
      have hn : ‖hH.eigenvectorBasis j₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 j₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hn
    rw [hc] at hnorm
    have hNc : (Fintype.card V : ℝ) * c ^ 2 = 1 := by
      simpa [dotProduct, Finset.sum_const, nsmul_eq_mul, sq] using hnorm
    have hcsq : c ^ 2 = (Fintype.card V : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    rw [hc]; ext v
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, one_mul,
      div_eq_mul_inv, ← Finset.mul_sum]
    calc (c * ∑ i : V, x₀ i) * c = (∑ i : V, x₀ i) * c ^ 2 := by ring
      _ = (∑ i : V, x₀ i) * (Fintype.card V : ℝ)⁻¹ := by rw [hcsq]
  have hterm0 : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase j₀,
      (Real.exp (t * hH.eigenvalues j) * (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀)) •
        ⇑(hH.eigenvectorBasis j)) atTop (𝓝 0) := by
    rw [show (0 : V → ℝ) = ∑ _j ∈ Finset.univ.erase j₀, (0 : V → ℝ) by simp]
    refine tendsto_finset_sum_nhds fun j hj ↦ ?_
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (t * hH.eigenvalues j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (heig_neg j (Finset.mem_erase.mp hj).1))
    have hlim : Tendsto (fun t : ℝ ↦ (Real.exp (t * hH.eigenvalues j) *
        (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀)) • ⇑(hH.eigenvectorBasis j)) atTop
        (𝓝 ((0 * (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀)) • ⇑(hH.eigenvectorBasis j))) :=
      (hexp0.mul tendsto_const_nhds).smul tendsto_const_nhds
    rwa [zero_mul, zero_smul] at hlim
  have hsplit : lcpContinuousTrajectory G τ x₀ = fun t : ℝ ↦
      (((1 : V → ℝ) ⬝ᵥ x₀) / (Fintype.card V : ℝ)) • (1 : V → ℝ) +
        ∑ j ∈ Finset.univ.erase j₀,
          (Real.exp (t * hH.eigenvalues j) * (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀)) •
            ⇑(hH.eigenvectorBasis j) := by
    ext t i
    have hsum : lcpContinuousTrajectory G τ x₀ t =
        ∑ j : V, (Real.exp (t * hH.eigenvalues j) * (⇑(hH.eigenvectorBasis j) ⬝ᵥ x₀)) •
          ⇑(hH.eigenvectorBasis j) := by
      rw [lcpContinuousTrajectory_def]
      conv_lhs => rhs; rw [hx₀_repr]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mulVec_smul, exp_smul_mulVec_of_eigenvector (hH.mulVec_eigenvectorBasis j) t,
          smul_smul, mul_comm]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), heig_j₀, mul_zero,
      Real.exp_zero, one_mul, hj₀_proj]
  rw [hsplit]; simpa using tendsto_const_nhds.add hterm0

end ContinuousLCP

end Papers.arxiv_2209_11617
