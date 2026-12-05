module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.SemigraphMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Bounds and Moment Identities for Semigraphs

This module formalizes Section 3 (*Bounds on eigenvalues*, pp. 10–12, lines 514–652) of
Pralhad M. Shinde, *Adjacency Spectra of Semigraphs* (`arXiv:2205.00715`), under standard Lean
axioms:

- **Rayleigh quotient and maximum-degree bounds**: spectral decomposition of the real symmetric
  quadratic form `x ⬝ᵥ (G.adjMatrix *ᵥ x)`, unit eigenvector existence for all ordered eigenvalues
  and `G.largestEigenvalue`, Rayleigh quotient upper and lower bounds, and the maximum-degree bound
  `G.largestEigenvalue ≤ max_v G.degree v`.
- **Rank–skeleton degree and minimum-degree bounds**: vertex-degree inequality
  `G.degree v ≤ r(r - 1)/2 · Δ^S`, largest-eigenvalue upper bound
  `G.largestEigenvalue ≤ r(r - 1)/2 · Δ^S`, average-degree and minimum-degree lower bounds
  `δ ≤ G.largestEigenvalue`, and specialization to ordinary simple graphs (`IsGraph`).
- **Degree-sum and eigenvalue-square-sum identities**: exact closed forms `sum_degree_eq` for
  `∑ v, G.degree v` and `sum_eigenvalues_sq_eq` for `∑ i, (G.eigenvalues i)²` across the four-way
  edge decomposition `(m₁, m₂, m₃, m₄)`, together with specializations to `m₃ = m₄ = 0` and
  ordinary simple graphs (`2m`).
- **Square-root spectral upper bounds**: trace-zero Cauchy–Schwarz bound
  `λ₁² ≤ (∑ λᵢ²)(n - 1)/n`, the sharp repaired upper bound `largestEigenvalue_le_sqrt_sharp`, the
  verbatim printed upper bound `largestEigenvalue_le_sqrt`, and the ordinary-graph specialization
  `λ₁ ≤ √(2m(n - 1)/n)`.

## Main declarations

- `Papers.arxiv_2205_00715.Semigraph.dotProduct_adjMatrix_mulVec_le_largestEigenvalue`,
  `Papers.arxiv_2205_00715.Semigraph.rayleighQuotient_le_largestEigenvalue`,
  `Papers.arxiv_2205_00715.Semigraph.exists_unit_eigenvector_largestEigenvalue`,
  `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue_le_max_degree`: Rayleigh quotient and
  row-sum bounds on `λ₁`.
- `Papers.arxiv_2205_00715.Semigraph.degree_le_natCast_rank_mul_maxSkeletonDegree`,
  `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue_le_rank_mul_maxSkeletonDegree`,
  `Papers.arxiv_2205_00715.Semigraph.minDegree_le_largestEigenvalue`,
  `Papers.arxiv_2205_00715.Semigraph.IsGraph.largestEigenvalue_le_maxSkeletonDegree`:
  degree and rank–skeleton bounds on `λ₁` (together with combined statements).
- `Papers.arxiv_2205_00715.Semigraph.sum_degree_eq`,
  `Papers.arxiv_2205_00715.Semigraph.IsGraph.sum_degree_eq_two_mul_edgeCount`,
  `Papers.arxiv_2205_00715.Semigraph.degree_sum_printed_formula_counterexample`: sharp degree-sum
  identity, graph specialization, and connected 4-vertex counterexample to the printed `m₃, m₄`
  coefficients.
- `Papers.arxiv_2205_00715.Semigraph.sum_eigenvalues_sq_eq`,
  `Papers.arxiv_2205_00715.Semigraph.IsGraph.sum_eigenvalues_sq_eq_two_mul_edgeCount`,
  `Papers.arxiv_2205_00715.Semigraph.eigenvalues_sq_sum_printed_formula_counterexample`: sharp
  eigenvalue-square-sum identity, graph specialization, and connected 4-vertex counterexample to
  the printed `m₃, m₄` coefficients.
- `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue_sq_le_sum_eigenvalues_sq_mul`,
  `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue_le_sqrt_sharp`,
  `Papers.arxiv_2205_00715.Semigraph.largestEigenvalue_le_sqrt`,
  `Papers.arxiv_2205_00715.Semigraph.IsGraph.largestEigenvalue_le_sqrt_two_mul_edgeCount`: sharp
  and printed square-root upper bounds on `λ₁`.

## Source correspondence

- Section 3, first theorem and graph consequence (p. 10, lines 521–548):
  `Semigraph.largestEigenvalue_le_natCast_rank_mul_maxSkeletonDegree`,
  `Semigraph.largestEigenvalue_le_rank_mul_maxSkeletonDegree`,
  `Semigraph.minDegree_le_largestEigenvalue`,
  `Semigraph.minDegree_le_largestEigenvalue_and_le_rank_maxSkeletonDegree`,
  `Semigraph.IsGraph.minDegree_le_largestEigenvalue_and_le_maxSkeletonDegree`.
- Section 3, `\label{lemma:1}` and graph consequence (pp. 10–11, lines 554–584):
  `Semigraph.sum_degree_eq`, `Semigraph.sum_degree_eq_of_halfEdge_counts_eq_zero`,
  `Semigraph.IsGraph.sum_degree_eq_two_mul_edgeCount`,
  `Semigraph.degree_sum_printed_formula_counterexample`.
- Section 3, `\label{lemma:2}` and graph consequence (p. 11, lines 586–617):
  `Semigraph.trace_adjMatrix_sq_eq`, `Semigraph.sum_eigenvalues_sq_eq`,
  `Semigraph.sum_eigenvalues_sq_eq_of_halfEdge_counts_eq_zero`,
  `Semigraph.IsGraph.sum_eigenvalues_sq_eq_two_mul_edgeCount`,
  `Semigraph.eigenvalues_sq_sum_printed_formula_counterexample`.
- Section 3, second theorem and graph consequence (pp. 11–12, lines 621–651):
  `Semigraph.largestEigenvalue_sq_le_sum_eigenvalues_sq_mul`,
  `Semigraph.largestEigenvalue_le_sqrt_sharp`,
  `Semigraph.largestEigenvalue_le_sqrt`,
  `Semigraph.IsGraph.largestEigenvalue_le_sqrt_two_mul_edgeCount`.

## Formalization Notes

In `arXiv:2205.00715v1`, `\label{lemma:1}` (p. 10, line 555) and `\label{lemma:2}` (p. 11,
line 587) count only one directed entry `(u, v)` instead of both symmetric entries `(u, v)` and
`(v, u)` of `A(G)` for each partial half edge:

1. In `\label{lemma:1}` (lines 555, 577–579), each partial half edge replaces two off-diagonal
   unit distances by `1/2`, reducing `∑ v, d(v)` by `2 · (1 - 1/2) = 1` rather than `1/2`. Thus
   edges counted by `m₃` (one partial half edge) subtract `m₃` rather than `(1/2) m₃`, and edges
   counted by `m₄` (two partial half edges, length `≥ 3`) subtract `2 m₄` rather than `m₄`
   (`Semigraph.sum_degree_eq`, `Semigraph.degree_sum_printed_formula_counterexample`).
2. In `\label{lemma:2}` (lines 587, 610–612), each partial half edge replaces two off-diagonal
   squared unit entries `1² = 1` by `(1/2)² = 1/4`, reducing `tr(A²)` by `2 · (1 - 1/4) = 3/2`
   rather than `3/4` (and two partial half edges on `m₄` reduce `tr(A²)` by `4 · (3/4) = 3` rather
   than `1/2`). Thus the exact coefficients are `-(3/2) m₃ - 3 m₄`
   (`Semigraph.sum_eigenvalues_sq_eq`,
   `Semigraph.eigenvalues_sq_sum_printed_formula_counterexample`).
3. Because `-(3/2) m₃ - 3 m₄ ≤ -(3/4) m₃ - (1/2) m₄` for all `m₃, m₄ ≥ 0`, the printed upper bound
   in the second theorem of Section 3 (line 622) remains valid as stated
   (`Semigraph.largestEigenvalue_le_sqrt`), strengthened by the sharp bound
   `Semigraph.largestEigenvalue_le_sqrt_sharp`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00715

namespace Semigraph

variable {V : Type*}

/-! ### 1. Rayleigh Quotient and Row-Sum Bounds on the Largest Eigenvalue -/

section Rayleigh

variable [Fintype V] [DecidableEq V]

private lemma dotProduct_adjMatrix_mulVec_eq_sum_eigenvalues (G : Semigraph V) (x : V → ℝ) :
    ∃ w : Fin (Fintype.card V) → ℝ,
      (∀ i, 0 ≤ w i) ∧
      x ⬝ᵥ (G.adjMatrix *ᵥ x) = ∑ i : Fin (Fintype.card V), G.eigenvalues i * w i ∧
      ∑ i : Fin (Fintype.card V), w i = x ⬝ᵥ x := by
  let hH := G.isHermitian_adjMatrix
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V :=
    finrank_euclideanSpace
  let b := hS.eigenvectorBasis hdim
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  refine ⟨fun i ↦ ‖b.repr xL i‖ ^ 2, fun _ ↦ sq_nonneg _, ?_, ?_⟩
  · have hinner : RCLike.re (inner ℝ (Matrix.toEuclideanLin G.adjMatrix xL) xL) =
        x ⬝ᵥ (G.adjMatrix *ᵥ x) := by
      simp [xL, PiLp.inner_apply, dotProduct]
    have hre := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hdim xL
    rw [hinner] at hre
    rw [hre, G.eigenvalues_def]
    rfl
  · have hb := b.sum_sq_norm_inner_right xL
    simp only [← b.repr_apply_apply] at hb
    rw [hb, PiLp.norm_sq_eq_of_L2]
    simp [xL, dotProduct, Real.norm_eq_abs, sq]

/-- Every ordered adjacency eigenvalue `G.eigenvalues k` of `G` admits a real unit eigenvector. -/
theorem exists_unit_eigenvector_eigenvalues (G : Semigraph V) (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ G.adjMatrix *ᵥ u = G.eigenvalues k • u := by
  let hH := G.isHermitian_adjMatrix
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hH.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hH.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  · have h := hH.mulVec_eigenvectorBasis (e k)
    rwa [hH.eigenvalues_apply_equivOfCardEq, ← G.eigenvalues_def] at h

section NonemptyRayleigh

variable [Nonempty V]

/-- Existence of a unit eigenvector for the largest adjacency eigenvalue `G.largestEigenvalue`. -/
theorem exists_unit_eigenvector_largestEigenvalue (G : Semigraph V) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ G.adjMatrix *ᵥ u = G.largestEigenvalue • u := by
  rw [G.largestEigenvalue_def]
  exact G.exists_unit_eigenvector_eigenvalues ⟨0, Fintype.card_pos⟩

/-- Rayleigh quadratic-form upper bound: `x ⬝ᵥ (G.adjMatrix *ᵥ x) ≤ G.largestEigenvalue * (x ⬝ᵥ x)`
for every `x : V → ℝ`. -/
theorem dotProduct_adjMatrix_mulVec_le_largestEigenvalue (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix *ᵥ x) ≤ G.largestEigenvalue * (x ⬝ᵥ x) := by
  obtain ⟨w, hw_nn, hquad, hnorm⟩ := G.dotProduct_adjMatrix_mulVec_eq_sum_eigenvalues x
  rw [hquad, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [G.largestEigenvalue_def]
  exact mul_le_mul_of_nonneg_right (G.eigenvalues_antitone (Fin.zero_le i)) (hw_nn i)

/-- Rayleigh quotient upper bound: `(x ⬝ᵥ (G.adjMatrix *ᵥ x)) / (x ⬝ᵥ x) ≤ G.largestEigenvalue`
for every nonzero vector `x : V → ℝ`. -/
theorem rayleighQuotient_le_largestEigenvalue (G : Semigraph V) {x : V → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ (G.adjMatrix *ᵥ x)) / (x ⬝ᵥ x) ≤ G.largestEigenvalue := by
  have hpos : 0 < x ⬝ᵥ x := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
    have hnn : ∀ v : V, 0 ≤ x v * x v := fun v ↦ mul_self_nonneg (x v)
    have hv₀_pos : 0 < x v₀ * x v₀ := mul_self_pos.mpr hv₀
    exact lt_of_lt_of_le hv₀_pos
      (Finset.single_le_sum (fun v _ ↦ hnn v) (Finset.mem_univ v₀))
  exact (div_le_iff₀ hpos).mpr (G.dotProduct_adjMatrix_mulVec_le_largestEigenvalue x)

/-- Row-sum (maximum-degree) upper bound on the largest adjacency eigenvalue:
`G.largestEigenvalue ≤ max_v G.degree v`. -/
theorem largestEigenvalue_le_max_degree (G : Semigraph V) :
    G.largestEigenvalue ≤ Finset.univ.sup' Finset.univ_nonempty G.degree := by
  obtain ⟨u, hu1, hueig⟩ := G.exists_unit_eigenvector_largestEigenvalue
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun v : V ↦ |u v|)
    Finset.univ_nonempty
  have huk_pos : 0 < |u k| := by
    by_contra hnp
    have hall : ∀ v : V, u v = 0 := fun v ↦
      abs_eq_zero.mp (le_antisymm ((hkmax v (Finset.mem_univ v)).trans (not_lt.mp hnp))
        (abs_nonneg _))
    have h0 : u ⬝ᵥ u = 0 := by simp [dotProduct, hall]
    linarith
  have hlhs : G.largestEigenvalue * |u k| = |(G.adjMatrix *ᵥ u) k| := by
    have hk := congrArg abs (congrFun hueig k)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg G.largestEigenvalue_nonneg] at hk
    exact hk.symm
  have hrhs : |(G.adjMatrix *ᵥ u) k| ≤
      (Finset.univ.sup' Finset.univ_nonempty G.degree) * |u k| := by
    calc
      |(G.adjMatrix *ᵥ u) k| = |∑ j : V, G.adjMatrix k j * u j| := rfl
      _ ≤ ∑ j : V, |G.adjMatrix k j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, G.adjMatrix k j * |u j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (G.adjMatrix_nonneg k j)]
      _ ≤ ∑ j : V, G.adjMatrix k j * |u k| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_univ j)) (G.adjMatrix_nonneg k j)
      _ = (∑ j : V, G.adjMatrix k j) * |u k| := (Finset.sum_mul _ _ _).symm
      _ = G.degree k * |u k| := by rw [G.degree_eq_sum_adjMatrix k]
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty G.degree) * |u k| :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' G.degree (Finset.mem_univ k)) huk_pos.le
  exact le_of_mul_le_mul_right (hlhs.le.trans hrhs) huk_pos

end NonemptyRayleigh

end Rayleigh

/-! ### 2. Rank–Skeleton Degree Upper Bound and Minimum-Degree Lower Bound -/

private lemma natCast_mul_pred (r : ℕ) :
    ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_abs_sub_fin_single_le :
    ∀ (s : ℕ) (iv : Fin s),
      (∑ j : Fin s, (Int.natAbs ((iv : ℤ) - (j : ℤ)) : ℝ)) ≤ (s : ℝ) * ((s : ℝ) - 1) / 2
  | 0, iv => Fin.elim0 iv
  | n + 1, iv => by
    rw [Fin.sum_univ_castSucc]
    cases iv using Fin.lastCases with
    | last =>
      have hsum :
          (∑ j : Fin n, (Int.natAbs ((Fin.last n : ℤ) - (j.castSucc : ℤ)) : ℝ)) =
            ∑ j : Fin n, ((n : ℝ) - (j.1 : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle : j.1 ≤ n := j.2.le
        have habs : Int.natAbs ((n : ℤ) - (j.1 : ℤ)) = n - j.1 := by omega
        simp [Fin.val_last, habs, Nat.cast_sub hle]
      have hval : (∑ j : Fin n, (j.1 : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        clear hsum
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
          rw [ihm]
          ring
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hval]
      simp only [Fin.val_last, sub_self, Int.natAbs_zero, Nat.cast_zero, add_zero, Nat.cast_add,
        Nat.cast_one]
      ring_nf
      exact le_rfl
    | cast i =>
      have ih := sum_abs_sub_fin_single_le n i
      have hcast :
          (∑ j : Fin n, (Int.natAbs ((i.castSucc : ℤ) - (j.castSucc : ℤ)) : ℝ)) =
            ∑ j : Fin n, (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := rfl
      have hlast :
          (Int.natAbs ((i.castSucc : ℤ) - (Fin.last n : ℤ)) : ℝ) = (n : ℝ) - (i.1 : ℝ) := by
        have hle : i.1 ≤ n := i.2.le
        have habs : Int.natAbs ((i.1 : ℤ) - (n : ℤ)) = n - i.1 := by omega
        simp [Fin.val_last, habs, Nat.cast_sub hle]
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      rw [hcast, hlast]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

private lemma hasOrder_verts_eq_map [DecidableEq V] {e : SemigraphEdge V} {r : ℕ}
    {f : Fin r ↪ V} (hf : e.HasOrder f) :
    e.verts = Finset.univ.map f := by
  ext x
  simp [SemigraphEdge.mem_verts, hf.mem_iff]

private lemma adjMatrix_le_dist_of_mem_edge {G : Semigraph V} {e : SemigraphEdge V}
    (he : e ∈ G.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    G.adjMatrix u v ≤ (e.dist u v : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv
    simp
  rw [G.adjMatrix_of_mem_edge he hu hv huv]
  have hd_pos : 1 ≤ e.dist u v := SemigraphEdge.dist_pos_iff.mpr ⟨hu, hv, huv⟩
  have hd_real : (1 : ℝ) ≤ (e.dist u v : ℝ) := by exact_mod_cast hd_pos
  split_ifs
  · linarith
  · linarith
  · exact le_rfl

section VertexDegreeRankBound

variable [Fintype V]

/-- Sharp vertex-degree upper bound in terms of semigraph rank `r` and vertex skeleton degree:
`G.degree v ≤ (r(r - 1) / 2) * G.skeletonDegree v`. -/
theorem degree_le_natCast_rank_mul_skeletonDegree (G : Semigraph V) (v : V) :
    G.degree v ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * G.skeletonDegree v := by
  classical
  let I : Finset (SemigraphEdge V) := G.edgeFinset.filter fun e ↦ v ∈ e
  let N : SemigraphEdge V → Finset V := fun e ↦ e.verts.erase v
  have hdisj : (I : Set (SemigraphEdge V)).PairwiseDisjoint N := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have he₁_mem : e₁ ∈ G.edges := G.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
    have hv₁ : v ∈ e₁ := (Finset.mem_filter.mp he₁).2
    have he₂_mem : e₂ ∈ G.edges := G.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1
    have hv₂ : v ∈ e₂ := (Finset.mem_filter.mp he₂).2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw₁).1
    have hwe₁ : w ∈ e₁ := SemigraphEdge.mem_verts.mp (Finset.mem_erase.mp hw₁).2
    have hwe₂ : w ∈ e₂ := SemigraphEdge.mem_verts.mp (Finset.mem_erase.mp hw₂).2
    exact hne (G.eq_of_mem_edges_of_mem_of_mem he₁_mem he₂_mem hwv.symm hv₁ hwe₁ hv₂ hwe₂)
  have hdeg_decomp : G.degree v = ∑ e ∈ I, ∑ w ∈ N e, G.adjMatrix v w := by
    rw [G.degree_eq_sum_adjMatrix, ← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot ↦ ?_
    refine G.adjMatrix_eq_zero_of_not_adj fun hadj ↦ hnot ?_
    obtain ⟨hvw, e, he, hv, hw⟩ := G.adj_iff.mp hadj
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, hv⟩,
      Finset.mem_erase.mpr ⟨hvw.symm, SemigraphEdge.mem_verts.mpr hw⟩⟩
  have hsk_decomp : G.skeletonDegree v = ∑ e ∈ I, ∑ w ∈ N e, G.skeletonAdjMatrix v w := by
    rw [G.skeletonDegree_def, ← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot ↦ ?_
    rw [G.skeletonAdjMatrix_def]
    split_ifs with hcon
    · exfalso
      obtain ⟨hvw, e, he, hv, hw⟩ := G.adj_iff.mp hcon.adj
      exact hnot (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, hv⟩,
        Finset.mem_erase.mpr ⟨hvw.symm, SemigraphEdge.mem_verts.mpr hw⟩⟩)
    · rfl
  rw [hdeg_decomp, hsk_decomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun e heI ↦ ?_
  have he : e ∈ G.edges := G.mem_edgeFinset.mp (Finset.mem_filter.mp heI).1
  have hv : v ∈ e := (Finset.mem_filter.mp heI).2
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hv
  have hsum_adj : ∑ w ∈ N e, G.adjMatrix (f iv) w ≤
      (e.length : ℝ) * ((e.length : ℝ) - 1) / 2 := by
    have herase : ∑ w ∈ N e, G.adjMatrix (f iv) w = ∑ w ∈ e.verts, G.adjMatrix (f iv) w := by
      have hmem : f iv ∈ e.verts := SemigraphEdge.mem_verts.mpr hv
      have hadd := Finset.add_sum_erase e.verts (fun w ↦ G.adjMatrix (f iv) w) hmem
      rw [G.adjMatrix_self, zero_add] at hadd
      exact hadd
    rw [herase, hasOrder_verts_eq_map hf, Finset.sum_map]
    calc
      ∑ j : Fin e.length, G.adjMatrix (f iv) (f j) ≤
          ∑ j : Fin e.length, (e.dist (f iv) (f j) : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ adjMatrix_le_dist_of_mem_edge he hv (hf.mem_iff.mpr ⟨j, rfl⟩)
      _ = ∑ j : Fin e.length, (Int.natAbs ((iv : ℤ) - (j : ℤ)) : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hf.dist_eq]
      _ ≤ (e.length : ℝ) * ((e.length : ℝ) - 1) / 2 := sum_abs_sub_fin_single_le e.length iv
  have hrank_le : e.length * (e.length - 1) ≤ G.rank * (G.rank - 1) :=
    Nat.mul_le_mul (G.length_le_rank he) (Nat.sub_le_sub_right (G.length_le_rank he) 1)
  have hrank_real :
      (e.length : ℝ) * ((e.length : ℝ) - 1) / 2 ≤
        ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 := by
    rw [← natCast_mul_pred]
    have hcast : ((e.length * (e.length - 1) : ℕ) : ℝ) ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) := by
      exact_mod_cast hrank_le
    linarith
  have hsk_one : 1 ≤ ∑ w ∈ N e, G.skeletonAdjMatrix (f iv) w := by
    have h2 : 2 ≤ e.length := e.two_le_length
    let jw : Fin e.length := if iv.1 = 0 then ⟨1, by omega⟩ else ⟨iv.1 - 1, by omega⟩
    have hd1 : e.dist (f iv) (f jw) = 1 := by
      rw [hf.dist_eq]
      by_cases h0 : iv.1 = 0
      · simp only [jw, h0, ↓reduceIte]
        omega
      · simp only [jw, h0, ↓reduceIte]
        have hiv_lt := iv.2
        omega
    have hjw_ne : f jw ≠ f iv :=
      (SemigraphEdge.ne_of_dist_pos (by rw [hd1]; exact Nat.one_pos)).symm
    have hjw_mem : f jw ∈ N e :=
      Finset.mem_erase.mpr ⟨hjw_ne, SemigraphEdge.mem_verts.mpr (hf.mem_iff.mpr ⟨jw, rfl⟩)⟩
    have hcon : G.ConsecAdj (f iv) (f jw) := ⟨e, he, hd1⟩
    have hval : G.skeletonAdjMatrix (f iv) (f jw) = 1 := by
      rw [G.skeletonAdjMatrix_def]
      simp only [hcon, ↓reduceIte]
    have hnn : ∀ w ∈ N e, 0 ≤ G.skeletonAdjMatrix (f iv) w := by
      intro w _
      rw [G.skeletonAdjMatrix_def]
      split_ifs <;> norm_num
    exact hval ▸ Finset.single_le_sum hnn hjw_mem
  have hcoef_nn : 0 ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 := by positivity
  calc
    ∑ w ∈ N e, G.adjMatrix (f iv) w ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 :=
      hsum_adj.trans hrank_real
    _ = ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * 1 := (mul_one _).symm
    _ ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * ∑ w ∈ N e, G.skeletonAdjMatrix (f iv) w :=
      mul_le_mul_of_nonneg_left hsk_one hcoef_nn

/-- Real-cast form of `degree_le_natCast_rank_mul_skeletonDegree`:
`G.degree v ≤ r(r - 1) / 2 * G.skeletonDegree v`. -/
theorem degree_le_rank_mul_skeletonDegree (G : Semigraph V) (v : V) :
    G.degree v ≤ (G.rank : ℝ) * ((G.rank : ℝ) - 1) / 2 * G.skeletonDegree v := by
  rw [← natCast_mul_pred]
  exact G.degree_le_natCast_rank_mul_skeletonDegree v

/-- Vertex-degree upper bound in terms of `G.rank` and `G.maxSkeletonDegree` (`ℕ`-cast form). -/
theorem degree_le_natCast_rank_mul_maxSkeletonDegree [Nonempty V] (G : Semigraph V) (v : V) :
    G.degree v ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * (G.maxSkeletonDegree : ℝ) := by
  classical
  have hsk : G.skeletonDegree v ≤ (G.maxSkeletonDegree : ℝ) := by
    rw [G.skeletonDegree_eq_natCast_degree v]
    exact_mod_cast G.skeleton_degree_le_maxSkeletonDegree v
  exact (G.degree_le_natCast_rank_mul_skeletonDegree v).trans
    (mul_le_mul_of_nonneg_left hsk (by positivity))

/-- Vertex-degree upper bound in terms of `G.rank` and `G.maxSkeletonDegree` (real form). -/
theorem degree_le_rank_mul_maxSkeletonDegree [Nonempty V] (G : Semigraph V) (v : V) :
    G.degree v ≤ (G.rank : ℝ) * ((G.rank : ℝ) - 1) / 2 * (G.maxSkeletonDegree : ℝ) := by
  rw [← natCast_mul_pred]
  exact G.degree_le_natCast_rank_mul_maxSkeletonDegree v

end VertexDegreeRankBound

section FirstEigenvalueBounds

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- Largest-eigenvalue upper bound in terms of semigraph rank `r` and maximum skeleton degree
`Δ^S` (`ℕ`-cast form): `G.largestEigenvalue ≤ ((r(r - 1) : ℕ) : ℝ) / 2 * Δ^S`. -/
theorem largestEigenvalue_le_natCast_rank_mul_maxSkeletonDegree (G : Semigraph V) :
    G.largestEigenvalue ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * (G.maxSkeletonDegree : ℝ) :=
  G.largestEigenvalue_le_max_degree.trans
    (Finset.sup'_le _ _ fun v _ ↦ G.degree_le_natCast_rank_mul_maxSkeletonDegree v)

/-- Largest-eigenvalue upper bound in terms of semigraph rank `r` and maximum skeleton degree
`Δ^S`: `G.largestEigenvalue ≤ r(r - 1) / 2 * Δ^S`. -/
theorem largestEigenvalue_le_rank_mul_maxSkeletonDegree (G : Semigraph V) :
    G.largestEigenvalue ≤ (G.rank : ℝ) * ((G.rank : ℝ) - 1) / 2 * (G.maxSkeletonDegree : ℝ) := by
  rw [← natCast_mul_pred]
  exact G.largestEigenvalue_le_natCast_rank_mul_maxSkeletonDegree

/-- Average-degree lower bound on the largest adjacency eigenvalue:
`(∑ v, G.degree v) / |V| ≤ G.largestEigenvalue`. -/
theorem avgDegree_le_largestEigenvalue (G : Semigraph V) :
    (∑ v : V, G.degree v) / (Fintype.card V : ℝ) ≤ G.largestEigenvalue := by
  let ones : V → ℝ := 1
  have hne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have hv₀ := congrFun h0 v₀
    simp [ones] at hv₀
  have hray := G.rayleighQuotient_le_largestEigenvalue hne
  have hnum : ones ⬝ᵥ (G.adjMatrix *ᵥ ones) = ∑ v : V, G.degree v := by
    simp only [ones, dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_congr rfl fun v _ ↦ (G.degree_eq_mulVec_one v).symm
  have hden : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [ones, dotProduct]
  rwa [hnum, hden] at hray

/-- Minimum-degree lower bound on the largest adjacency eigenvalue:
`G.minDegree ≤ G.largestEigenvalue`. -/
theorem minDegree_le_largestEigenvalue (G : Semigraph V) :
    G.minDegree ≤ G.largestEigenvalue := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card V : ℝ) * G.minDegree ≤ ∑ v : V, G.degree v := by
    calc
      (Fintype.card V : ℝ) * G.minDegree = ∑ _v : V, G.minDegree := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
  have hdiv : G.minDegree ≤ (∑ v : V, G.degree v) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hcard_pos, mul_comm]
    exact hsum
  exact hdiv.trans G.avgDegree_le_largestEigenvalue

/-- Combined minimum-degree lower bound and rank–skeleton upper bound on `G.largestEigenvalue`:
`δ ≤ λ₁ ≤ r(r - 1)/2 · Δ^S`. -/
theorem minDegree_le_largestEigenvalue_and_le_rank_maxSkeletonDegree (G : Semigraph V) :
    G.minDegree ≤ G.largestEigenvalue ∧
      G.largestEigenvalue ≤
        (G.rank : ℝ) * ((G.rank : ℝ) - 1) / 2 * (G.maxSkeletonDegree : ℝ) :=
  ⟨G.minDegree_le_largestEigenvalue, G.largestEigenvalue_le_rank_mul_maxSkeletonDegree⟩

/-- For an ordinary simple graph (`G.IsGraph`), `G.largestEigenvalue ≤ G.maxSkeletonDegree`. -/
theorem IsGraph.largestEigenvalue_le_maxSkeletonDegree {G : Semigraph V} (hG : G.IsGraph) :
    G.largestEigenvalue ≤ (G.maxSkeletonDegree : ℝ) := by
  have hrank_le : G.rank ≤ 2 := by
    rw [G.rank_def]
    by_cases hne : (SemigraphEdge.length '' G.edges).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨e, he, rfl⟩
      exact (G.isGraph_iff.mp hG e he).le
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hprod : G.rank * (G.rank - 1) ≤ 2 :=
    Nat.mul_le_mul hrank_le (Nat.sub_le_sub_right hrank_le 1)
  have hcoef : ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 ≤ 1 := by
    have hcast : ((G.rank * (G.rank - 1) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hprod
    linarith
  calc
    G.largestEigenvalue ≤ ((G.rank * (G.rank - 1) : ℕ) : ℝ) / 2 * (G.maxSkeletonDegree : ℝ) :=
      G.largestEigenvalue_le_natCast_rank_mul_maxSkeletonDegree
    _ ≤ 1 * (G.maxSkeletonDegree : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ = (G.maxSkeletonDegree : ℝ) := one_mul _

/-- Specialization of the degree and skeleton bounds on `G.largestEigenvalue` to ordinary simple
graphs (`G.IsGraph`): `δ ≤ λ₁ ≤ Δ^S`. -/
theorem IsGraph.minDegree_le_largestEigenvalue_and_le_maxSkeletonDegree {G : Semigraph V}
    (hG : G.IsGraph) :
    G.minDegree ≤ G.largestEigenvalue ∧ G.largestEigenvalue ≤ (G.maxSkeletonDegree : ℝ) :=
  ⟨G.minDegree_le_largestEigenvalue, hG.largestEigenvalue_le_maxSkeletonDegree⟩

end FirstEigenvalueBounds

/-! ### 3. Edge-Partition Decomposition of Matrix Entry Sums -/

section EdgeEntrySums

private lemma sum_adjMatrix_comp_eq_sum_edgeFinset [Fintype V] [DecidableEq V] (G : Semigraph V)
    (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) :
    (∑ u : V, ∑ v : V, φ (G.adjMatrix u v)) =
      ∑ e ∈ G.edgeFinset, ∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (G.adjMatrix u v) := by
  let S : SemigraphEdge V → Finset (V × V) :=
    fun e ↦ (e.verts ×ˢ e.verts).filter fun p ↦ p.1 ≠ p.2
  have hdisj : (G.edgeFinset : Set (SemigraphEdge V)).PairwiseDisjoint S := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have he₁_mem : e₁ ∈ G.edges := G.mem_edgeFinset.mp he₁
    have he₂_mem : e₂ ∈ G.edges := G.mem_edgeFinset.mp he₂
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp₁).2
    have h1 : p ∈ e₁.verts ×ˢ e₁.verts := (Finset.mem_filter.mp hp₁).1
    have h2 : p ∈ e₂.verts ×ˢ e₂.verts := (Finset.mem_filter.mp hp₂).1
    exact hne (G.eq_of_mem_edges_of_mem_of_mem he₁_mem he₂_mem hp_ne
      (SemigraphEdge.mem_verts.mp (Finset.mem_product.mp h1).1)
      (SemigraphEdge.mem_verts.mp (Finset.mem_product.mp h1).2)
      (SemigraphEdge.mem_verts.mp (Finset.mem_product.mp h2).1)
      (SemigraphEdge.mem_verts.mp (Finset.mem_product.mp h2).2))
  have hlhs :
      (∑ u : V, ∑ v : V, φ (G.adjMatrix u v)) =
        ∑ e ∈ G.edgeFinset, ∑ p ∈ S e, φ (G.adjMatrix p.1 p.2) := by
    rw [← Finset.sum_product', ← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnot ↦ ?_
    have hnot_adj : ¬ G.Adj p.1 p.2 := by
      intro hadj
      obtain ⟨hne, e, he, hu, hv⟩ := G.adj_iff.mp hadj
      exact hnot (Finset.mem_biUnion.mpr ⟨e, G.mem_edgeFinset.mpr he,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨SemigraphEdge.mem_verts.mpr hu,
          SemigraphEdge.mem_verts.mpr hv⟩, hne⟩⟩)
    rw [G.adjMatrix_eq_zero_of_not_adj hnot_adj, hφ0]
  rw [hlhs]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
  have heq : p.1 = p.2 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
  rw [heq, G.adjMatrix_self, hφ0]

private lemma sum_verts_adjMatrix_comp_of_isQuarterEdge [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} (hq : G.IsQuarterEdge e) (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) :
    (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (G.adjMatrix u v)) = 2 * φ (1 / 4) := by
  obtain ⟨he, hl2, _⟩ := G.isQuarterEdge_iff.mp hq
  obtain ⟨a, b, hab, hverts⟩ := Finset.card_eq_two.mp (e.card_verts_eq_length.trans hl2)
  have ha : a ∈ e := SemigraphEdge.mem_verts.mp (hverts ▸ Finset.mem_insert_self a {b})
  have hb : b ∈ e := SemigraphEdge.mem_verts.mp (hverts ▸ by simp)
  have hab_val : G.adjMatrix a b = 1 / 4 := by
    rw [G.adjMatrix_of_mem_edge he ha hb hab]; simp [hq]
  have hba_val : G.adjMatrix b a = 1 / 4 := (G.adjMatrix_comm b a).trans hab_val
  rw [hverts, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab,
    G.adjMatrix_self, G.adjMatrix_self, hab_val, hba_val, hφ0]
  ring

private lemma sum_verts_adjMatrix_comp_of_not_isQuarterEdge [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} (he : e ∈ G.edges) (hnq : ¬ G.IsQuarterEdge e) (φ : ℝ → ℝ) :
    let P := fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2
    let _ := Classical.decPred P
    (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (G.adjMatrix u v)) =
      (∑ i : Fin e.length, ∑ j : Fin e.length, φ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) -
        (((e.verts ×ˢ e.verts).filter P).card : ℝ) * (φ 1 - φ (1 / 2)) := by
  classical
  intro P _
  have hentry : ∀ u ∈ e.verts, ∀ v ∈ e.verts,
      φ (G.adjMatrix u v) =
        φ (e.dist u v : ℝ) - (if P (u, v) then φ 1 - φ (1 / 2) else 0) := by
    intro u hu v hv
    have hu' : u ∈ e := SemigraphEdge.mem_verts.mp hu
    have hv' : v ∈ e := SemigraphEdge.mem_verts.mp hv
    by_cases huv : u = v
    · subst huv
      have hnp : ¬ P (u, u) := fun hp ↦ by
        have hd := (G.isPartialHalfEdgeOf_iff.mp hp).2.1; simp at hd
      simp [hnp]
    · rw [G.adjMatrix_of_mem_edge he hu' hv' huv]
      simp only [hnq, ↓reduceIte]
      by_cases hp : G.IsPartialHalfEdgeOf e u v
      · have hd1 : e.dist u v = 1 := (G.isPartialHalfEdgeOf_iff.mp hp).2.1
        have hp' : P (u, v) := hp
        simp only [hp, hp', hd1, Nat.cast_one, ↓reduceIte]; ring
      · have hp' : ¬ P (u, v) := hp
        simp [hp, hp']
  have hsum1 :
      (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (G.adjMatrix u v)) =
        (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (e.dist u v : ℝ)) -
          ∑ u ∈ e.verts, ∑ v ∈ e.verts, (if P (u, v) then φ 1 - φ (1 / 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ hentry u hu v hv
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  have hdist_sum :
      (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (e.dist u v : ℝ)) =
        ∑ i : Fin e.length, ∑ j : Fin e.length, φ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := by
    rw [hasOrder_verts_eq_map hf, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf.dist_eq]
  have hph_sum :
      (∑ u ∈ e.verts, ∑ v ∈ e.verts, (if P (u, v) then φ 1 - φ (1 / 2) else 0)) =
        (((e.verts ×ˢ e.verts).filter P).card : ℝ) * (φ 1 - φ (1 / 2)) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1, hdist_sum, hph_sum]

private lemma card_partialHalfEdges_prod_eq_map [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} {r : ℕ} {f : Fin r ↪ V} (hf : e.HasOrder f)
    [DecidablePred fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2]
    [DecidablePred fun p : Fin r × Fin r ↦ G.IsPartialHalfEdgeOf e (f p.1) (f p.2)] :
    ((e.verts ×ˢ e.verts).filter (fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2)).card =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).filter
        (fun p ↦ G.IsPartialHalfEdgeOf e (f p.1) (f p.2))).card := by
  let fp : Fin r × Fin r ↪ V × V :=
    ⟨fun p ↦ (f p.1, f p.2), fun p₁ p₂ h ↦
      Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  have hmap :
      (e.verts ×ˢ e.verts).filter (fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2) =
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).filter
          (fun p ↦ G.IsPartialHalfEdgeOf e (f p.1) (f p.2))).map fp := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, SemigraphEdge.mem_verts, Finset.mem_map,
      Finset.mem_univ, true_and, fp]
    constructor
    · rintro ⟨⟨hu, hv⟩, hp⟩
      obtain ⟨i, rfl⟩ := hf.mem_iff.mp hu
      obtain ⟨j, rfl⟩ := hf.mem_iff.mp hv
      exact ⟨(i, j), hp, rfl⟩
    · rintro ⟨⟨i, j⟩, hp, hpair⟩
      cases hpair
      exact ⟨⟨hf.mem_iff.mpr ⟨i, rfl⟩, hf.mem_iff.mpr ⟨j, rfl⟩⟩, hp⟩
  rw [hmap, Finset.card_map]

private lemma card_ordered_partialHalfEdges_of_isFullEdge [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} (hf : G.IsFullEdge e)
    [DecidablePred fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2] :
    ((e.verts ×ˢ e.verts).filter (fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hp ↦ G.isFullEdge_not_isHalfEdge e hf (G.isPartialHalfEdgeOf_iff.mp hp).1

private lemma exists_hasOrder_first_of_isEndVertex {e : SemigraphEdge V} {v : V}
    (hv : e.IsEndVertex v) :
    ∃ f : Fin e.length ↪ V, e.HasOrder f ∧ f ⟨0, by have := e.two_le_length; omega⟩ = v := by
  have h2 := e.two_le_length
  obtain ⟨f₀, hf₀⟩ := e.exists_hasOrder
  obtain ⟨iv, rfl⟩ := hf₀.mem_iff.mp hv.mem
  rcases (hf₀.isEndVertex_iff iv).mp hv with h0 | hlast
  · exact ⟨f₀, hf₀, congrArg f₀ (Fin.ext h0.symm)⟩
  · refine ⟨Fin.revPerm.toEmbedding.trans f₀, hf₀.rev, ?_⟩
    change f₀ (Fin.revPerm ⟨0, by omega⟩) = f₀ iv
    congr 1; ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega

private lemma card_ordered_partialHalfEdges_of_isHalfEdgeOne [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} (h1 : G.IsHalfEdgeOne e)
    [DecidablePred fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2] :
    ((e.verts ×ˢ e.verts).filter (fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2)).card = 2 := by
  classical
  have h2 : 2 ≤ e.length := e.two_le_length
  have hh : G.IsHalfEdge e := (G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h1)
  obtain ⟨_, ⟨v, hv_end, hv_mid⟩, ⟨w, hw_end, hw_pure⟩⟩ := G.isHalfEdgeOne_iff.mp h1
  obtain ⟨f, hf, hfv⟩ := exists_hasOrder_first_of_isEndVertex hv_end
  let i0 : Fin e.length := ⟨0, by omega⟩
  let i1 : Fin e.length := ⟨1, by omega⟩
  have hfv' : f i0 = v := hfv
  obtain ⟨iw, rfl⟩ := hf.mem_iff.mp hw_end.mem
  have hiw_ne0 : iw.1 ≠ 0 := fun h0 ↦
    G.isPureEndVertex_not_isMiddleEndVertex v (((congrArg f (Fin.ext h0)).trans hfv') ▸ hw_pure)
      hv_mid
  have hiw_last : iw.1 = e.length - 1 :=
    ((hf.isEndVertex_iff iw).mp hw_end).resolve_left hiw_ne0
  have hend_mid_iff : ∀ k : Fin e.length,
      e.IsEndVertex (f k) ∧ G.IsMiddleEndVertex (f k) ↔ k = i0 := fun k ↦ by
    refine ⟨fun ⟨hk_end, hk_mid⟩ ↦ ?_, fun hk ↦ hk ▸ hfv' ▸ ⟨hv_end, hv_mid⟩⟩
    rcases (hf.isEndVertex_iff k).mp hk_end with hk0 | hklast
    · exact Fin.ext hk0
    · exact False.elim (G.isPureEndVertex_not_isMiddleEndVertex (f iw) hw_pure
        (Fin.ext (hklast.trans hiw_last.symm) ▸ hk_mid))
  rw [card_partialHalfEdges_prod_eq_map hf]
  have hset :
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin e.length × Fin e.length)).filter
        (fun p ↦ G.IsPartialHalfEdgeOf e (f p.1) (f p.2))) = {(i0, i1), (i1, i0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      G.isPartialHalfEdgeOf_iff, hh, hf.dist_eq, hend_mid_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    have hi0_val : (i0 : ℤ) = 0 := rfl
    constructor
    · rintro ⟨hd, rfl | rfl⟩
      · exact Or.inl ⟨rfl, Fin.ext (by change j.1 = 1; rw [hi0_val] at hd; omega)⟩
      · exact Or.inr ⟨Fin.ext (by change i.1 = 1; rw [hi0_val] at hd; omega), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by change Int.natAbs ((0 : ℤ) - 1) = 1; omega, Or.inl rfl⟩
      · exact ⟨by change Int.natAbs ((1 : ℤ) - 0) = 1; omega, Or.inr rfl⟩
  rw [hset, Finset.card_pair]
  exact fun heq ↦ by
    have h01 : (0 : ℕ) = 1 := congrArg (fun p : Fin e.length × Fin e.length ↦ p.1.1) heq; omega

private lemma card_ordered_partialHalfEdges_of_isHalfEdgeTwo [DecidableEq V] {G : Semigraph V}
    {e : SemigraphEdge V} (h2 : G.IsHalfEdgeTwo e)
    [DecidablePred fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2] :
    ((e.verts ×ˢ e.verts).filter (fun p : V × V ↦ G.IsPartialHalfEdgeOf e p.1 p.2)).card = 4 := by
  classical
  obtain ⟨_, h3, hall⟩ := G.isHalfEdgeTwo_iff.mp h2
  have hh : G.IsHalfEdge e := (G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h2)
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  let i0 : Fin e.length := ⟨0, by omega⟩
  let i1 : Fin e.length := ⟨1, by omega⟩
  let iprev : Fin e.length := ⟨e.length - 2, by omega⟩
  let ilast : Fin e.length := ⟨e.length - 1, by omega⟩
  have hend_mid_iff : ∀ k : Fin e.length,
      e.IsEndVertex (f k) ∧ G.IsMiddleEndVertex (f k) ↔ k.1 = 0 ∨ k.1 = e.length - 1 := fun k ↦
    ⟨fun ⟨hk, _⟩ ↦ (hf.isEndVertex_iff k).mp hk, fun hk ↦
      let hke := (hf.isEndVertex_iff k).mpr hk; ⟨hke, hall (f k) hke⟩⟩
  rw [card_partialHalfEdges_prod_eq_map hf]
  have hset :
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin e.length × Fin e.length)).filter
        (fun p ↦ G.IsPartialHalfEdgeOf e (f p.1) (f p.2))) =
        {(i0, i1), (i1, i0), (ilast, iprev), (iprev, ilast)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      G.isPartialHalfEdgeOf_iff, hh, hf.dist_eq, hend_mid_iff, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    have hi_lt := i.2; have hj_lt := j.2
    constructor
    · rintro ⟨hd, (hi0 | hil) | (hj0 | hjl)⟩
      · exact Or.inl ⟨Fin.ext hi0, Fin.ext (by change j.1 = 1; omega)⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext hil, Fin.ext (by change j.1 = e.length - 2; omega)⟩))
      · exact Or.inr (Or.inl ⟨Fin.ext (by change i.1 = 1; omega), Fin.ext hj0⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext (by change i.1 = e.length - 2; omega), Fin.ext hjl⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by change Int.natAbs ((0 : ℤ) - 1) = 1; omega, Or.inl (Or.inl rfl)⟩
      · exact ⟨by change Int.natAbs ((1 : ℤ) - 0) = 1; omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by change Int.natAbs (((e.length - 1 : ℕ) : ℤ) - ((e.length - 2 : ℕ) : ℤ)) = 1
                  omega,
          Or.inl (Or.inr rfl)⟩
      · exact ⟨by change Int.natAbs (((e.length - 2 : ℕ) : ℤ) - ((e.length - 1 : ℕ) : ℤ)) = 1
                  omega,
          Or.inr (Or.inr rfl)⟩
  rw [hset]
  have hn1 : (i0, i1) ∉ ({(i1, i0), (ilast, iprev), (iprev, ilast)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, i0, i1, ilast,
      iprev]; omega
  have hn2 : (i1, i0) ∉ ({(ilast, iprev), (iprev, ilast)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, i0, i1, ilast,
      iprev]; omega
  have hn3 : (ilast, iprev) ∉ ({(iprev, ilast)} : Finset _) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, ilast, iprev]; omega
  rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
    Finset.card_insert_of_notMem hn3, Finset.card_singleton]

private lemma sum_edgeFinset_boole_eq_ncard [Fintype V] (G : Semigraph V)
    (P : SemigraphEdge V → Prop) [DecidablePred P] (hP : ∀ e, P e → e ∈ G.edges) :
    (∑ e ∈ G.edgeFinset, (if P e then (1 : ℝ) else 0)) = ({e | P e}.ncard : ℝ) := by
  have hset : {e : SemigraphEdge V | P e} = ↑(G.edgeFinset.filter P) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, G.mem_edgeFinset]
    exact ⟨fun h ↦ ⟨hP e h, h⟩, fun h ↦ h.2⟩
  rw [hset, Set.ncard_coe_finset, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_adjMatrix_comp_eq [Fintype V] (G : Semigraph V) (φ : ℝ → ℝ) (hφ0 : φ 0 = 0)
    (S : ℕ → ℝ)
    (hS : ∀ r : ℕ,
      (∑ i : Fin r, ∑ j : Fin r, φ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)) = S r) :
    (∑ u : V, ∑ v : V, φ (G.adjMatrix u v)) =
      (∑ e ∈ G.edgeFinset, S e.length) -
        (S 2 - 2 * φ (1 / 4)) * (G.quarterEdgeCount : ℝ) -
        (2 * (φ 1 - φ (1 / 2))) * (G.halfEdgeOneCount : ℝ) -
        (4 * (φ 1 - φ (1 / 2))) * (G.halfEdgeTwoCount : ℝ) := by
  classical
  rw [sum_adjMatrix_comp_eq_sum_edgeFinset G φ hφ0]
  have hedge : ∀ e ∈ G.edgeFinset,
      (∑ u ∈ e.verts, ∑ v ∈ e.verts, φ (G.adjMatrix u v)) =
        S e.length -
          (S 2 - 2 * φ (1 / 4)) * (if G.IsQuarterEdge e then (1 : ℝ) else 0) -
          (2 * (φ 1 - φ (1 / 2))) * (if G.IsHalfEdgeOne e then (1 : ℝ) else 0) -
          (4 * (φ 1 - φ (1 / 2))) * (if G.IsHalfEdgeTwo e then (1 : ℝ) else 0) := by
    intro e heF
    have he : e ∈ G.edges := G.mem_edgeFinset.mp heF
    have hnh_iff : ¬ G.IsHalfEdge e ↔ ¬ G.IsHalfEdgeOne e ∧ ¬ G.IsHalfEdgeTwo e := by
      rw [G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo]; tauto
    rcases G.edge_classification he with hf | hq | h1 | h2
    · have hnq : ¬ G.IsQuarterEdge e := G.isFullEdge_not_isQuarterEdge e hf
      obtain ⟨hn1, hn2⟩ := hnh_iff.mp (G.isFullEdge_not_isHalfEdge e hf)
      have hval := sum_verts_adjMatrix_comp_of_not_isQuarterEdge he hnq φ
      dsimp only at hval
      rw [hval, hS, card_ordered_partialHalfEdges_of_isFullEdge hf]
      simp only [hnq, hn1, hn2, ↓reduceIte, Nat.cast_zero]; ring
    · obtain ⟨hn1, hn2⟩ := hnh_iff.mp (G.isQuarterEdge_not_isHalfEdge e hq)
      rw [sum_verts_adjMatrix_comp_of_isQuarterEdge hq φ hφ0, (G.isQuarterEdge_iff.mp hq).2.1]
      simp only [hq, hn1, hn2, ↓reduceIte]; ring
    · have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ G.isQuarterEdge_not_isHalfEdge e hq
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h1))
      have hn2 : ¬ G.IsHalfEdgeTwo e := G.isHalfEdgeOne_not_isHalfEdgeTwo e h1
      have hval := sum_verts_adjMatrix_comp_of_not_isQuarterEdge he hnq φ
      dsimp only at hval
      rw [hval, hS, card_ordered_partialHalfEdges_of_isHalfEdgeOne h1]
      simp only [hnq, h1, hn2, ↓reduceIte, Nat.cast_ofNat]; ring
    · have hnq : ¬ G.IsQuarterEdge e := fun hq ↦ G.isQuarterEdge_not_isHalfEdge e hq
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h2))
      have hn1 : ¬ G.IsHalfEdgeOne e := fun h1 ↦ G.isHalfEdgeOne_not_isHalfEdgeTwo e h1 h2
      have hval := sum_verts_adjMatrix_comp_of_not_isQuarterEdge he hnq φ
      dsimp only at hval
      rw [hval, hS, card_ordered_partialHalfEdges_of_isHalfEdgeTwo h2]
      simp only [hnq, hn1, h2, ↓reduceIte, Nat.cast_ofNat]; ring
  rw [Finset.sum_congr rfl hedge, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_edgeFinset_boole_eq_ncard G G.IsQuarterEdge fun _ h ↦ (G.isQuarterEdge_iff.mp h).1,
    sum_edgeFinset_boole_eq_ncard G G.IsHalfEdgeOne fun _ h ↦ (G.isHalfEdgeOne_iff.mp h).1,
    sum_edgeFinset_boole_eq_ncard G G.IsHalfEdgeTwo fun _ h ↦ (G.isHalfEdgeTwo_iff.mp h).1,
    ← G.quarterEdgeCount_def, ← G.halfEdgeOneCount_def, ← G.halfEdgeTwoCount_def]

end EdgeEntrySums

/-! ### 4. Degree-Sum Identity and Ordinary-Graph Specialization -/

section DegreeSum

/-- Sharp degree-sum identity for any finite semigraph `G`:
`∑ v, G.degree v = (1/3) ∑_{e ∈ E} r_e (r_e² - 1) - (3/2) m₂ - m₃ - 2 m₄`. -/
theorem sum_degree_eq [Fintype V] (G : Semigraph V) :
    ∑ v : V, G.degree v =
      (1 / 3 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) -
        (3 / 2 : ℝ) * (G.quarterEdgeCount : ℝ) -
        (G.halfEdgeOneCount : ℝ) -
        2 * (G.halfEdgeTwoCount : ℝ) := by
  have hlhs : ∑ v : V, G.degree v = ∑ u : V, ∑ v : V, G.adjMatrix u v :=
    Finset.sum_congr rfl fun u _ ↦ G.degree_eq_sum_adjMatrix u
  rw [hlhs, sum_adjMatrix_comp_eq G (fun x ↦ x) rfl
    (fun r ↦ (1 / 3 : ℝ) * ((r : ℝ) * ((r : ℝ) ^ 2 - 1)))
    (fun r ↦ by rw [sum_abs_sub_fin]; ring), Finset.mul_sum]
  ring

/-- When `G` has no half edges (`m₃ = 0` and `m₄ = 0`), the degree sum reduces to
`(1/3) ∑_{e ∈ E} r_e (r_e² - 1) - (3/2) m₂`. -/
theorem sum_degree_eq_of_halfEdge_counts_eq_zero [Fintype V] (G : Semigraph V)
    (h₁ : G.halfEdgeOneCount = 0) (h₂ : G.halfEdgeTwoCount = 0) :
    ∑ v : V, G.degree v =
      (1 / 3 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) -
        (3 / 2 : ℝ) * (G.quarterEdgeCount : ℝ) := by
  rw [G.sum_degree_eq, h₁, h₂]; ring

/-- Handshaking identity for a semigraph that is an ordinary simple graph (`G.IsGraph`):
`∑ v, G.degree v = 2 * m`. -/
theorem IsGraph.sum_degree_eq_two_mul_edgeCount [Fintype V] {G : Semigraph V} (hG : G.IsGraph) :
    ∑ v : V, G.degree v = 2 * (G.edgeCount : ℝ) := by
  rw [G.sum_degree_eq, hG.quarterEdgeCount_eq_zero, hG.halfEdgeOneCount_eq_zero,
    hG.halfEdgeTwoCount_eq_zero]
  have hsum :
      (∑ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) =
        6 * (G.edgeCount : ℝ) := by
    have h6 : ∀ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1) = 6 := fun e he ↦ by
      rw [G.isGraph_iff.mp hG e (G.mem_edgeFinset.mp he)]; norm_num
    rw [Finset.sum_congr rfl h6, Finset.sum_const, nsmul_eq_mul, ← G.edgeCount_eq_card_edgeFinset]
    ring
  rw [hsum]; ring

end DegreeSum

/-! ### 5. Eigenvalue Square-Sum Identity and Ordinary-Graph Specialization -/

section EigenvalueSqSum

variable [Fintype V] [DecidableEq V]

/-- Sharp closed form for `tr(A(G)²)` across the four-way edge decomposition:
`(G.adjMatrix ^ 2).trace = (1/6) ∑_{e ∈ E} r_e² (r_e² - 1) - (15/8) m₂ - (3/2) m₃ - 3 m₄`. -/
theorem trace_adjMatrix_sq_eq (G : Semigraph V) :
    (G.adjMatrix ^ 2).trace =
      (1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
        (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
        (3 / 2 : ℝ) * (G.halfEdgeOneCount : ℝ) -
        3 * (G.halfEdgeTwoCount : ℝ) := by
  rw [G.trace_adjMatrix_sq_eq_sum_sq, sum_adjMatrix_comp_eq G (fun x ↦ x ^ 2) (by norm_num)
    (fun r ↦ (1 / 6 : ℝ) * ((r : ℝ) ^ 2 * ((r : ℝ) ^ 2 - 1)))
    (fun r ↦ by rw [sum_sq_abs_sub_fin]; ring), Finset.mul_sum]
  ring

/-- Sharp eigenvalue-square-sum identity for any finite semigraph `G`:
`∑ i, (G.eigenvalues i)² = (1/6) ∑_{e ∈ E} r_e² (r_e² - 1) - (15/8) m₂ - (3/2) m₃ - 3 m₄`. -/
theorem sum_eigenvalues_sq_eq (G : Semigraph V) :
    ∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2 =
      (1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
        (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
        (3 / 2 : ℝ) * (G.halfEdgeOneCount : ℝ) -
        3 * (G.halfEdgeTwoCount : ℝ) := by
  rw [G.sum_eigenvalues_sq_eq_trace_sq, G.trace_adjMatrix_sq_eq]

/-- When `G` has no half edges (`m₃ = 0` and `m₄ = 0`), the eigenvalue square sum reduces to
`(1/6) ∑_{e ∈ E} r_e² (r_e² - 1) - (15/8) m₂`. -/
theorem sum_eigenvalues_sq_eq_of_halfEdge_counts_eq_zero (G : Semigraph V)
    (h₁ : G.halfEdgeOneCount = 0) (h₂ : G.halfEdgeTwoCount = 0) :
    ∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2 =
      (1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
        (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) := by
  rw [G.sum_eigenvalues_sq_eq, h₁, h₂]; ring

/-- Eigenvalue square-sum specialization for an ordinary simple graph (`G.IsGraph`):
`∑ i, (G.eigenvalues i)² = 2 * m`. -/
theorem IsGraph.sum_eigenvalues_sq_eq_two_mul_edgeCount {G : Semigraph V} (hG : G.IsGraph) :
    ∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2 = 2 * (G.edgeCount : ℝ) := by
  rw [G.sum_eigenvalues_sq_eq, hG.quarterEdgeCount_eq_zero, hG.halfEdgeOneCount_eq_zero,
    hG.halfEdgeTwoCount_eq_zero]
  have hsum :
      (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) =
        12 * (G.edgeCount : ℝ) := by
    have h12 : ∀ e ∈ G.edgeFinset,
        (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1) = 12 := fun e he ↦ by
      rw [G.isGraph_iff.mp hG e (G.mem_edgeFinset.mp he)]; norm_num
    rw [Finset.sum_congr rfl h12, Finset.sum_const, nsmul_eq_mul, ← G.edgeCount_eq_card_edgeFinset]
    ring
  rw [hsum]; ring

end EigenvalueSqSum

/-! ### 6. Connected 4-Vertex Witness Refuting the Printed `m₃` Coefficients -/

section CounterexampleWitness

private def witnessTripleEdge : SemigraphEdge (Fin 4) :=
  SemigraphEdge.tripleEdge 1 0 2 (by decide) (by decide) (by decide)

private def witnessPairEdge : SemigraphEdge (Fin 4) :=
  SemigraphEdge.pairEdge 0 3 (by decide)

private lemma witnessTripleEdge_ne_witnessPairEdge :
    witnessTripleEdge ≠ witnessPairEdge := fun heq ↦ by
  have hlen := congrArg SemigraphEdge.length heq
  simp [witnessTripleEdge, witnessPairEdge] at hlen

private def witnessSemigraph : Semigraph (Fin 4) where
  edges := {witnessTripleEdge, witnessPairEdge}
  inter_subsingleton := by
    intro e₁ he₁ e₂ he₂ hne x hx y hy
    have hmem_zero : ∀ z : Fin 4, z ∈ witnessTripleEdge ∧ z ∈ witnessPairEdge → z = 0 := by
      intro z ⟨hz₁, hz₂⟩; fin_cases z <;> simp_all [witnessTripleEdge, witnessPairEdge]
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact False.elim (hne rfl)
    · exact (hmem_zero x hx).trans (hmem_zero y hy).symm
    · exact (hmem_zero x ⟨hx.2, hx.1⟩).trans (hmem_zero y ⟨hy.2, hy.1⟩).symm
    · exact False.elim (hne rfl)

private lemma witnessSemigraph_connected : witnessSemigraph.Connected := by
  rw [witnessSemigraph.connected_iff_skeleton_connected]
  have hr : ∀ v : Fin 4, witnessSemigraph.skeleton.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (witnessSemigraph.skeleton_adj.mpr
        ⟨witnessTripleEdge, Or.inl rfl, by simp [witnessTripleEdge]⟩)
    · exact SimpleGraph.Adj.reachable (witnessSemigraph.skeleton_adj.mpr
        ⟨witnessTripleEdge, Or.inl rfl, by simp [witnessTripleEdge]⟩)
    · exact SimpleGraph.Adj.reachable (witnessSemigraph.skeleton_adj.mpr
        ⟨witnessPairEdge, Or.inr rfl, by simp [witnessPairEdge]⟩)
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private lemma witnessSemigraph_sums_and_counts :
    (∑ e ∈ witnessSemigraph.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) = 30 ∧
    (∑ e ∈ witnessSemigraph.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) = 84 ∧
    witnessSemigraph.quarterEdgeCount = 0 ∧
    witnessSemigraph.halfEdgeOneCount = 1 ∧
    witnessSemigraph.halfEdgeTwoCount = 0 := by
  classical
  have hef : witnessSemigraph.edgeFinset = {witnessTripleEdge, witnessPairEdge} := by
    ext e; simp [witnessSemigraph]
  have h0_mid : witnessSemigraph.IsMiddleEndVertex 0 :=
    witnessSemigraph.isMiddleEndVertex_iff.mpr
      ⟨⟨witnessTripleEdge, Or.inl rfl, by simp [witnessTripleEdge]⟩,
        ⟨witnessPairEdge, Or.inr rfl, by simp [witnessPairEdge]⟩⟩
  have h1_pure : witnessSemigraph.IsPureEndVertex 1 :=
    witnessSemigraph.isPureEndVertex_iff.mpr
      ⟨⟨witnessTripleEdge, Or.inl rfl, by simp [witnessTripleEdge]⟩, by
        rintro e (rfl | rfl) hm <;> simp_all [witnessTripleEdge, witnessPairEdge]⟩
  have h2_pure : witnessSemigraph.IsPureEndVertex 2 :=
    witnessSemigraph.isPureEndVertex_iff.mpr
      ⟨⟨witnessTripleEdge, Or.inl rfl, by simp [witnessTripleEdge]⟩, by
        rintro e (rfl | rfl) hm <;> simp_all [witnessTripleEdge, witnessPairEdge]⟩
  have h3_pure : witnessSemigraph.IsPureEndVertex 3 :=
    witnessSemigraph.isPureEndVertex_iff.mpr
      ⟨⟨witnessPairEdge, Or.inr rfl, by simp [witnessPairEdge]⟩, by
        rintro e (rfl | rfl) hm <;> simp_all [witnessTripleEdge, witnessPairEdge]⟩
  have he1_full : witnessSemigraph.IsFullEdge witnessTripleEdge := by
    rw [witnessSemigraph.isFullEdge_iff]
    refine ⟨Or.inl rfl, fun v hv ↦ ?_⟩
    simp only [witnessTripleEdge, SemigraphEdge.isEndVertex_tripleEdge] at hv
    rcases hv with rfl | rfl; exacts [h1_pure, h2_pure]
  have he2_h1 : witnessSemigraph.IsHalfEdgeOne witnessPairEdge :=
    witnessSemigraph.isHalfEdgeOne_iff.mpr
      ⟨Or.inr rfl, ⟨0, by simp [witnessPairEdge], h0_mid⟩,
        ⟨3, by simp [witnessPairEdge], h3_pure⟩⟩
  have he1_nh : ¬ witnessSemigraph.IsHalfEdge witnessTripleEdge :=
    witnessSemigraph.isFullEdge_not_isHalfEdge _ he1_full
  have he2_hh : witnessSemigraph.IsHalfEdge witnessPairEdge :=
    (witnessSemigraph.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo _).mpr (Or.inl he2_h1)
  have hq_empty : {e : SemigraphEdge (Fin 4) | witnessSemigraph.IsQuarterEdge e} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hq
    rcases (witnessSemigraph.isQuarterEdge_iff.mp hq).1 with rfl | rfl
    · exact witnessSemigraph.isFullEdge_not_isQuarterEdge _ he1_full hq
    · exact witnessSemigraph.isQuarterEdge_not_isHalfEdge _ hq he2_hh
  have hh1_set :
      {e : SemigraphEdge (Fin 4) | witnessSemigraph.IsHalfEdgeOne e} = {witnessPairEdge} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hh1 ↦ ?_, fun heq ↦ heq ▸ he2_h1⟩
    rcases (witnessSemigraph.isHalfEdgeOne_iff.mp hh1).1 with rfl | rfl
    · exact False.elim (he1_nh
        ((witnessSemigraph.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo _).mpr (Or.inl hh1)))
    · rfl
  have hh2_empty : {e : SemigraphEdge (Fin 4) | witnessSemigraph.IsHalfEdgeTwo e} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hh2
    rcases (witnessSemigraph.isHalfEdgeTwo_iff.mp hh2).1 with rfl | rfl
    · exact he1_nh
        ((witnessSemigraph.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo _).mpr (Or.inr hh2))
    · exact witnessSemigraph.isHalfEdgeOne_not_isHalfEdgeTwo _ he2_h1 hh2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hef, Finset.sum_pair witnessTripleEdge_ne_witnessPairEdge]
    simp only [witnessTripleEdge, witnessPairEdge, SemigraphEdge.length_tripleEdge,
      SemigraphEdge.length_pairEdge]; norm_num
  · rw [hef, Finset.sum_pair witnessTripleEdge_ne_witnessPairEdge]
    simp only [witnessTripleEdge, witnessPairEdge, SemigraphEdge.length_tripleEdge,
      SemigraphEdge.length_pairEdge]; norm_num
  · rw [witnessSemigraph.quarterEdgeCount_def, hq_empty, Set.ncard_empty]
  · rw [witnessSemigraph.halfEdgeOneCount_def, hh1_set, Set.ncard_singleton]
  · rw [witnessSemigraph.halfEdgeTwoCount_def, hh2_empty, Set.ncard_empty]

/-- Connected 4-vertex semigraph witness (`S^3_{2,1}`) showing that `∑ v, G.degree v = 9`, whereas
the printed degree-sum formula with `-(1/2) m₃ - m₄` evaluates to `19/2`. -/
theorem degree_sum_printed_formula_counterexample :
    ∃ G : Semigraph (Fin 4),
      G.Connected ∧
      ∑ v : Fin 4, G.degree v = 9 ∧
      (1 / 3 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) -
        (3 / 2 : ℝ) * (G.quarterEdgeCount : ℝ) -
        (1 / 2 : ℝ) * (G.halfEdgeOneCount : ℝ) -
        (G.halfEdgeTwoCount : ℝ) = 19 / 2 ∧
      ∑ v : Fin 4, G.degree v ≠
        (1 / 3 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) * ((e.length : ℝ) ^ 2 - 1)) -
          (3 / 2 : ℝ) * (G.quarterEdgeCount : ℝ) -
          (1 / 2 : ℝ) * (G.halfEdgeOneCount : ℝ) -
          (G.halfEdgeTwoCount : ℝ) := by
  obtain ⟨hsum1, _, hq, hh1, hh2⟩ := witnessSemigraph_sums_and_counts
  refine ⟨witnessSemigraph, witnessSemigraph_connected, ?_, ?_, ?_⟩
  · rw [witnessSemigraph.sum_degree_eq, hsum1, hq, hh1, hh2]; norm_num
  · rw [hsum1, hq, hh1, hh2]; norm_num
  · rw [witnessSemigraph.sum_degree_eq, hsum1, hq, hh1, hh2]; norm_num

/-- Connected 4-vertex semigraph witness (`S^3_{2,1}`) showing that
`∑ i, (G.eigenvalues i)² = 25/2`, whereas the printed formula with `-(3/4) m₃ - (1/2) m₄`
evaluates to `53/4`. -/
theorem eigenvalues_sq_sum_printed_formula_counterexample :
    ∃ G : Semigraph (Fin 4),
      G.Connected ∧
      ∑ i : Fin (Fintype.card (Fin 4)), (G.eigenvalues i) ^ 2 = 25 / 2 ∧
      (1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
        (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
        (3 / 4 : ℝ) * (G.halfEdgeOneCount : ℝ) -
        (1 / 2 : ℝ) * (G.halfEdgeTwoCount : ℝ) = 53 / 4 ∧
      ∑ i : Fin (Fintype.card (Fin 4)), (G.eigenvalues i) ^ 2 ≠
        (1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
          (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
          (3 / 4 : ℝ) * (G.halfEdgeOneCount : ℝ) -
          (1 / 2 : ℝ) * (G.halfEdgeTwoCount : ℝ) := by
  obtain ⟨_, hsum2, hq, hh1, hh2⟩ := witnessSemigraph_sums_and_counts
  refine ⟨witnessSemigraph, witnessSemigraph_connected, ?_, ?_, ?_⟩
  · rw [witnessSemigraph.sum_eigenvalues_sq_eq, hsum2, hq, hh1, hh2]; norm_num
  · rw [hsum2, hq, hh1, hh2]; norm_num
  · rw [witnessSemigraph.sum_eigenvalues_sq_eq, hsum2, hq, hh1, hh2]; norm_num

end CounterexampleWitness

/-! ### 7. Second Eigenvalue Upper Bound (Sharp and Printed Forms) -/

section SecondEigenvalueBound

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2) =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
    have hterm : ∀ i ∈ s,
        (∑ j ∈ s, (g i - g j) ^ 2) =
          (s.card : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2 := fun i _ ↦ by
      calc
        (∑ j ∈ s, (g i - g j) ^ 2) = ∑ j ∈ s, ((g i) ^ 2 - 2 * g i * g j + (g j) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _j ∈ s, (g i) ^ 2) - (∑ j ∈ s, 2 * g i * g j) + ∑ j ∈ s, (g j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j)) = 2 * (∑ i ∈ s, g i) ^ 2 := by
      calc
        (∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j)) = ∑ i ∈ s, 2 * (g i * ∑ j ∈ s, g j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 2 * ∑ i ∈ s, g i * ∑ j ∈ s, g j := (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ i ∈ s, g i) ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hmid]; ring
  linarith

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- Trace-zero Cauchy–Schwarz bound on the squared largest eigenvalue of `G`:
`G.largestEigenvalue ^ 2 ≤ (∑ i, (G.eigenvalues i) ^ 2) * ((|V| - 1) / |V|)`. -/
theorem largestEigenvalue_sq_le_sum_eigenvalues_sq_mul (G : Semigraph V) :
    G.largestEigenvalue ^ 2 ≤
      (∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2) *
        (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let s : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hsum0 : G.largestEigenvalue + ∑ i ∈ s, G.eigenvalues i = 0 := by
    rw [G.largestEigenvalue_def]
    exact (Finset.add_sum_erase Finset.univ G.eigenvalues (Finset.mem_univ i₀)).trans
      G.sum_eigenvalues_eq_zero
  have hsum_sq_split :
      G.largestEigenvalue ^ 2 + ∑ i ∈ s, (G.eigenvalues i) ^ 2 =
        ∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2 := by
    rw [G.largestEigenvalue_def]
    exact Finset.add_sum_erase Finset.univ (fun i ↦ (G.eigenvalues i) ^ 2) (Finset.mem_univ i₀)
  have hcard : (s.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hc : s.card = Fintype.card V - 1 := by
      simp [s, Finset.card_erase_of_mem]
    rw [hc, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hcs := sq_sum_le_card_mul_sum_sq s G.eigenvalues
  have hlhs_sq : (∑ i ∈ s, G.eigenvalues i) ^ 2 = G.largestEigenvalue ^ 2 := by
    have hneg : ∑ i ∈ s, G.eigenvalues i = -G.largestEigenvalue := eq_neg_of_add_eq_zero_right hsum0
    rw [hneg, neg_sq]
  rw [hlhs_sq, hcard] at hcs
  have hmul :
      (Fintype.card V : ℝ) * G.largestEigenvalue ^ 2 ≤
        (∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2) * ((Fintype.card V : ℝ) - 1) := by
    nlinarith [hcs, hsum_sq_split]
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_div_assoc', le_div_iff₀ hpos, mul_comm]
  exact hmul

/-- Square-root upper bound on `G.largestEigenvalue` in terms of `∑ i, (G.eigenvalues i)²`. -/
theorem largestEigenvalue_le_sqrt_sum_eigenvalues_sq (G : Semigraph V) :
    G.largestEigenvalue ≤
      Real.sqrt
        ((∑ i : Fin (Fintype.card V), (G.eigenvalues i) ^ 2) *
          (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) := by
  rw [← Real.sqrt_sq G.largestEigenvalue_nonneg]
  exact Real.sqrt_le_sqrt G.largestEigenvalue_sq_le_sum_eigenvalues_sq_mul

/-- Sharp upper bound on `G.largestEigenvalue` obtained from the exact eigenvalue-square-sum
identity `sum_eigenvalues_sq_eq`. -/
theorem largestEigenvalue_le_sqrt_sharp (G : Semigraph V) :
    G.largestEigenvalue ≤
      Real.sqrt
        (((1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
            (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
            (3 / 2 : ℝ) * (G.halfEdgeOneCount : ℝ) -
            3 * (G.halfEdgeTwoCount : ℝ)) *
          (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) := by
  simpa only [G.sum_eigenvalues_sq_eq] using G.largestEigenvalue_le_sqrt_sum_eigenvalues_sq

/-- Verbatim printed upper bound on `G.largestEigenvalue` with `-(3/4) m₃ - (1/2) m₄`, valid
unconditionally because `-(3/2) m₃ - 3 m₄ ≤ -(3/4) m₃ - (1/2) m₄`. -/
theorem largestEigenvalue_le_sqrt (G : Semigraph V) :
    G.largestEigenvalue ≤
      Real.sqrt
        (((1 / 6 : ℝ) * (∑ e ∈ G.edgeFinset, (e.length : ℝ) ^ 2 * ((e.length : ℝ) ^ 2 - 1)) -
            (15 / 8 : ℝ) * (G.quarterEdgeCount : ℝ) -
            (3 / 4 : ℝ) * (G.halfEdgeOneCount : ℝ) -
            (1 / 2 : ℝ) * (G.halfEdgeTwoCount : ℝ)) *
          (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) := by
  refine G.largestEigenvalue_le_sqrt_sharp.trans (Real.sqrt_le_sqrt ?_)
  have hm3 : (0 : ℝ) ≤ (G.halfEdgeOneCount : ℝ) := Nat.cast_nonneg _
  have hm4 : (0 : ℝ) ≤ (G.halfEdgeTwoCount : ℝ) := Nat.cast_nonneg _
  have hfac_nn : 0 ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    exact div_nonneg (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ hfac_nn
  linarith

/-- Specialization of the square-root eigenvalue upper bound to ordinary simple graphs
(`G.IsGraph`): `G.largestEigenvalue ≤ √(2m (|V| - 1) / |V|)`. -/
theorem IsGraph.largestEigenvalue_le_sqrt_two_mul_edgeCount {G : Semigraph V} (hG : G.IsGraph) :
    G.largestEigenvalue ≤
      Real.sqrt
        (2 * (G.edgeCount : ℝ) * (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) := by
  simpa only [hG.sum_eigenvalues_sq_eq_two_mul_edgeCount] using
    G.largestEigenvalue_le_sqrt_sum_eigenvalues_sq

end SecondEigenvalueBound

end Semigraph

end Papers.arxiv_2205_00715
