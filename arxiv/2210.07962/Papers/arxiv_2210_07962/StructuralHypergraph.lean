module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Duttweiler, Sally W. Thurston, Anthony
   Almudevar, "Spectral Bayesian Network Theory", arXiv:2210.07962 (v1),
   https://arxiv.org/abs/2210.07962. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_07962.MoralGraph
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Bayesian Networks, Structural Hypergraphs, Precision Laplacians, and Moral-Tree Bounds

This module formalizes the probabilistic, matrix-analytic, and hypergraph-spectral core of
*Spectral Bayesian Network Theory* (`arXiv:2210.07962v1`) in `Papers.arxiv_2210_07962`:
1. **Linear Bayesian networks (`Papers.arxiv_2210_07962.LinearBayesianNetwork`)**: linear
   structural equation models $X = A^\top X + \epsilon$ over a finite weighted DAG with independent
   zero-mean `L²` errors of positive variance; reduced form $X = (I - A^\top)^{-1} \epsilon$, local
   Markov predecessor-error independence, product-Gaussian realizations, and $\Sigma$, $\Omega$
   APIs.
2. **Structural hypergraphs (`WeightedDAG.structuralHypergraphOfStdDev`,
   `LinearBayesianNetwork.structuralHypergraph`)**: closed-parent-family hyperedges
   $e_k = \{k\} \cup \mathrm{pa}_G(k)$ and identities
   $H(G_{ST}) = (I - A) \Sigma_\epsilon^{-1/2}$, $\Sigma^{-1} = K(G_{ST})$,
   $\Omega = L(G_{ST}) = I - C(G_{ST})$.
3. **Moral-forest hyperedge-size equivalence and eigenvalue bound**:
   $G_M.\mathrm{IsAcyclic} \iff \nabla_{ST} \le 2$, giving $\lambda_1(\Omega) \le 2$ on moral
   forests and trees.
4. **Edge faithfulness and moral-graph support bridges (`HypergraphIsEdgeFaithful`,
   `LinearBayesianNetwork.IsEdgeFaithful`)**: automatic edge faithfulness on moral forests,
   moral-edge weight characterization, and $(C(G_{ST}))_{ij} = 0 \iff (A_M)_{ij} = 0$.
5. **Intended-domain `Fin 3` witnesses**: Gaussian path moral-tree witness and collider
   counterexample (`0 → 2 ← 1`, weights $1/2$) where $\lambda_1(\Omega) \le 2$ with cyclic $G_M$.

## Main declarations

- `LinearBayesianNetwork`, `LinearBayesianNetwork.ofErr`,
  `LinearBayesianNetwork.obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err`,
  `LinearBayesianNetwork.obs_apply_eq_sum_lt_add_err`, `LinearBayesianNetwork.indepFun_err_obs_lt`,
  `LinearBayesianNetwork.errStdDev`, `LinearBayesianNetwork.errCovMatrix`,
  `LinearBayesianNetwork.covMatrix`, `LinearBayesianNetwork.covMatrix_eq`,
  `LinearBayesianNetwork.inv_covMatrix_eq`, `LinearBayesianNetwork.normInvCovMatrix`,
  `WeightedDAG.gaussianNoiseMeasure`, `WeightedDAG.gaussianLinearBN`
- `WeightedDAG.structuralHypergraphOfStdDev`, `LinearBayesianNetwork.structuralHypergraph`,
  `LinearBayesianNetwork.structuralHypergraph_incMatrix_eq`,
  `LinearBayesianNetwork.inv_covMatrix_eq_kirchhoffLaplacian`,
  `LinearBayesianNetwork.normInvCovMatrix_eq_normLaplacian`,
  `LinearBayesianNetwork.normInvCovMatrix_eq_one_sub_normAdjMatrix`,
  `LinearBayesianNetwork.moralGraph_isAcyclic_iff_maxEdgeSize_le_two`,
  `LinearBayesianNetwork.moralGraph_isTree_iff_maxEdgeSize_le_two_of_connected`,
  `LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic`,
  `LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree`,
  `LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_le_isTree`
- `HypergraphIsEdgeFaithful`, `LinearBayesianNetwork.IsEdgeFaithful`,
  `LinearBayesianNetwork.isEdgeFaithful_of_moralGraph_isAcyclic`,
  `LinearBayesianNetwork.moralGraph_adj_iff_exists_weight_mul_ne_zero`,
  `LinearBayesianNetwork.moralGraph_adjMatrix_eq_one_iff_exists_weight_mul_ne_zero`,
  `LinearBayesianNetwork.IsEdgeFaithful.normAdjMatrix_eq_zero_iff_moralGraph_adjMatrix_eq_zero`,
  `WeightedDAG.weightedPathFinThree_gaussianLinearBN_witness`,
  `WeightedDAG.weightedColliderFinThree`,
  `WeightedDAG.weightedColliderFinThree_gaussianLinearBN_converse_counterexample`

## Source correspondence

`main.tex`:
- Section 2.3 (lines 253–282): `LinearBayesianNetwork`, `ofErr`, `obs_apply_eq_sum_lt_add_err`,
  `indepFun_err_obs_lt`, `errStdDev`, `errCovMatrix`, `covMatrix`, `normInvCovMatrix`,
  `gaussianNoiseMeasure`, `gaussianLinearBN`.
- Section 3.1,  &  (lines 313–401):
  `structuralHypergraphOfStdDev`, `ncard_range_structuralHypergraphOfStdDev_edgeVertSet`,
  `structuralHypergraph`, `ncard_range_structuralHypergraph_edgeVertSet`, `covMatrix_eq`,
  `inv_covMatrix_eq`, `structuralHypergraph_incMatrix_eq`, `inv_covMatrix_eq_kirchhoffLaplacian`,
  `normInvCovMatrix_eq_normLaplacian`, `normInvCovMatrix_eq_one_sub_normAdjMatrix`.
- Section 4.1,  & Appendix A.2–A.3,  (lines 424–435,
  626–659): `moralGraph_isAcyclic_iff_maxEdgeSize_le_two`,
  `moralGraph_isTree_iff_maxEdgeSize_le_two_of_connected`,
  `eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic`,
  `eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree`,
  `eigenvalues₀_zero_normInvCovMatrix_le_two_of_le_isTree`,
  `weightedColliderFinThree_gaussianLinearBN_converse_counterexample`.
- Section 4.2,  & Appendix B.2, ,
  (lines 440–448, 698–747): `HypergraphIsEdgeFaithful`,
  `LinearBayesianNetwork.IsEdgeFaithful`, `moralGraph_adj_iff_exists_weight_mul_ne_zero`,
  `moralGraph_adjMatrix_eq_one_iff_exists_weight_mul_ne_zero`,
  `IsEdgeFaithful.normAdjMatrix_eq_zero_iff_moralGraph_adjMatrix_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open MeasureTheory Matrix ProbabilityTheory SimpleGraph

/-! ### 1. Linear Bayesian Networks, Reduced Form, Covariance, and Normalized Precision -/

/-- A *linear Bayesian network* (linear structural equation model) on a finite vertex type `V` over
a measure space `(Ω₀, μ)`, consisting of a real-weighted DAG `dag`, an observed random vector
`obs : Ω₀ → V → ℝ`, and a mutually independent, square-integrable, zero-mean, strictly
positive-variance error vector `err : Ω₀ → V → ℝ` satisfying
`obs ω = dag.adjMatrixᵀ *ᵥ obs ω + err ω` pointwise. -/
structure LinearBayesianNetwork (Ω₀ : Type*) [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    (V : Type*) [Fintype V] where
  /-- The underlying real-weighted directed acyclic graph $G = (V, E, \beta)$. -/
  dag : WeightedDAG V
  /-- The observed $V$-indexed random vector $X : \Omega_0 \to V \to \mathbb{R}$. -/
  obs : Ω₀ → V → ℝ
  /-- The $V$-indexed structural error vector $\epsilon : \Omega_0 \to V \to \mathbb{R}$. -/
  err : Ω₀ → V → ℝ
  /-- Pointwise linear structural equation $X(\omega) = A^\top X(\omega) + \epsilon(\omega)$. -/
  structural_eq : ∀ ω : Ω₀, obs ω = dag.adjMatrixᵀ *ᵥ obs ω + err ω
  /-- Mutual independence of the coordinate error variables $(\epsilon_v)_{v \in V}$ under `μ`. -/
  indep_err : iIndepFun (fun v ω ↦ err ω v) μ
  /-- Square-integrability (`L²`) of each coordinate error variable $\epsilon_v$ under `μ`. -/
  memLp_err : ∀ v : V, MemLp (fun ω ↦ err ω v) 2 μ
  /-- Zero-mean centering $\mathbb{E}[\epsilon_v] = 0$ of each error variable under `μ`. -/
  mean_err_eq_zero : ∀ v : V, ∫ ω, err ω v ∂μ = 0
  /-- Strictly positive error variance $\mathrm{Var}(\epsilon_v) > 0$ at every vertex `v : V`. -/
  variance_err_pos : ∀ v : V, 0 < Var[fun ω ↦ err ω v; μ]

namespace LinearBayesianNetwork

section Basic
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

/-- Mutual independence of the error coordinates forces `μ` to be a probability measure. -/
theorem isProbabilityMeasure (B : LinearBayesianNetwork Ω₀ μ V) : IsProbabilityMeasure μ :=
  B.indep_err.isProbabilityMeasure
/-- Coordinatewise structural equation
$X_i(\omega) = \sum_j \beta_{ji} X_j(\omega) + \epsilon_i(\omega)$. -/
theorem structural_eq_apply (B : LinearBayesianNetwork Ω₀ μ V) (ω : Ω₀) (i : V) :
    B.obs ω i = ∑ j : V, B.dag.weight j i * B.obs ω j + B.err ω i := by
  simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    WeightedDAG.adjMatrix_apply] using congrFun (B.structural_eq ω) i
/-- Pointwise expression of the structural error as `obs ω - dag.adjMatrixᵀ *ᵥ obs ω`. -/
theorem err_eq_obs_sub_adjMatrix_transpose_mulVec (B : LinearBayesianNetwork Ω₀ μ V) (ω : Ω₀) :
    B.err ω = B.obs ω - B.dag.adjMatrixᵀ *ᵥ B.obs ω :=
  eq_sub_of_add_eq' (B.structural_eq ω).symm

/-- Two linear Bayesian networks over `(Ω₀, μ)` and `V` coincide iff they share the same weighted
DAG and observed random vector, since `err` is uniquely determined by `structural_eq`. -/
@[ext] theorem ext {B₁ B₂ : LinearBayesianNetwork Ω₀ μ V} (hdag : B₁.dag = B₂.dag)
    (hobs : ∀ ω v, B₁.obs ω v = B₂.obs ω v) : B₁ = B₂ := by
  have hobs' : B₁.obs = B₂.obs := funext₂ hobs
  have herr : B₁.err = B₂.err := funext fun ω ↦ by
    rw [B₁.err_eq_obs_sub_adjMatrix_transpose_mulVec,
      B₂.err_eq_obs_sub_adjMatrix_transpose_mulVec, hdag, hobs']
  cases B₁; cases B₂; congr

/-- Construct a `LinearBayesianNetwork` from `W : WeightedDAG V` and mutually independent,
square-integrable, zero-mean, positive-variance noise `ε : Ω₀ → V → ℝ` via
`obs ω := (1 - W.adjMatrixᵀ)⁻¹ *ᵥ ε ω`. -/
@[expose]
def ofErr [DecidableEq V] (W : WeightedDAG V) (ε : Ω₀ → V → ℝ)
    (hindep : iIndepFun (fun v ω ↦ ε ω v) μ) (hmemLp : ∀ v : V, MemLp (fun ω ↦ ε ω v) 2 μ)
    (hmean : ∀ v : V, ∫ ω, ε ω v ∂μ = 0) (hvar : ∀ v : V, 0 < Var[fun ω ↦ ε ω v; μ]) :
    LinearBayesianNetwork Ω₀ μ V where
  dag := W
  obs ω := (1 - W.adjMatrixᵀ)⁻¹ *ᵥ ε ω
  err := ε
  structural_eq ω := by
    have h := congrArg (· *ᵥ ε ω) W.one_sub_adjMatrix_transpose_mul_inv
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  indep_err := hindep
  memLp_err := hmemLp
  mean_err_eq_zero := hmean
  variance_err_pos := hvar
/-- Definitional unfolding of `LinearBayesianNetwork.ofErr`. -/
lemma ofErr_def [DecidableEq V] (W : WeightedDAG V) (ε : Ω₀ → V → ℝ)
    (hindep : iIndepFun (fun v ω ↦ ε ω v) μ) (hmemLp : ∀ v : V, MemLp (fun ω ↦ ε ω v) 2 μ)
    (hmean : ∀ v : V, ∫ ω, ε ω v ∂μ = 0) (hvar : ∀ v : V, 0 < Var[fun ω ↦ ε ω v; μ]) :
    ofErr W ε hindep hmemLp hmean hvar =
      ⟨W, fun ω ↦ (1 - W.adjMatrixᵀ)⁻¹ *ᵥ ε ω, ε,
        (ofErr W ε hindep hmemLp hmean hvar).structural_eq, hindep, hmemLp, hmean, hvar⟩ := rfl
/-- Underlying weighted DAG of `LinearBayesianNetwork.ofErr`. -/
@[simp, grind =] theorem ofErr_dag [DecidableEq V] (W : WeightedDAG V) (ε : Ω₀ → V → ℝ)
    (hindep : iIndepFun (fun v ω ↦ ε ω v) μ) (hmemLp : ∀ v : V, MemLp (fun ω ↦ ε ω v) 2 μ)
    (hmean : ∀ v : V, ∫ ω, ε ω v ∂μ = 0) (hvar : ∀ v : V, 0 < Var[fun ω ↦ ε ω v; μ]) :
    (ofErr W ε hindep hmemLp hmean hvar).dag = W := rfl
/-- Error vector of `LinearBayesianNetwork.ofErr`. -/
@[simp, grind =] theorem ofErr_err [DecidableEq V] (W : WeightedDAG V) (ε : Ω₀ → V → ℝ)
    (hindep : iIndepFun (fun v ω ↦ ε ω v) μ) (hmemLp : ∀ v : V, MemLp (fun ω ↦ ε ω v) 2 μ)
    (hmean : ∀ v : V, ∫ ω, ε ω v ∂μ = 0) (hvar : ∀ v : V, 0 < Var[fun ω ↦ ε ω v; μ]) :
    (ofErr W ε hindep hmemLp hmean hvar).err = ε := rfl
/-- Observed random vector of `LinearBayesianNetwork.ofErr`. -/
@[simp, grind =] theorem ofErr_obs [DecidableEq V] (W : WeightedDAG V) (ε : Ω₀ → V → ℝ)
    (hindep : iIndepFun (fun v ω ↦ ε ω v) μ) (hmemLp : ∀ v : V, MemLp (fun ω ↦ ε ω v) 2 μ)
    (hmean : ∀ v : V, ∫ ω, ε ω v ∂μ = 0) (hvar : ∀ v : V, 0 < Var[fun ω ↦ ε ω v; μ]) (ω : Ω₀) :
    (ofErr W ε hindep hmemLp hmean hvar).obs ω = (1 - W.adjMatrixᵀ)⁻¹ *ᵥ ε ω := rfl

/-- Rearranged structural equation `(I - Aᵀ) X(ω) = ε(ω)`. -/
theorem one_sub_adjMatrix_transpose_mulVec_obs [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) (ω : Ω₀) :
    (1 - B.dag.adjMatrixᵀ) *ᵥ B.obs ω = B.err ω := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← B.err_eq_obs_sub_adjMatrix_transpose_mulVec]

/-- Reduced-form representation `X(ω) = (I - Aᵀ)⁻¹ ε(ω)` of the observed random vector. -/
theorem obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) (ω : Ω₀) :
    B.obs ω = (1 - B.dag.adjMatrixᵀ)⁻¹ *ᵥ B.err ω := by
  rw [← B.one_sub_adjMatrix_transpose_mulVec_obs ω, Matrix.mulVec_mulVec,
    B.dag.inv_mul_one_sub_adjMatrix_transpose, Matrix.one_mulVec]

/-- Every observed coordinate `ω ↦ B.obs ω v` belongs to `L²(μ)`. -/
theorem memLp_obs (B : LinearBayesianNetwork Ω₀ μ V) (v : V) :
    MemLp (fun ω ↦ B.obs ω v) 2 μ := by
  classical
  have hfun : (fun ω ↦ B.obs ω v) =
      ∑ j : V, fun ω ↦ (1 - B.dag.adjMatrixᵀ)⁻¹ v j * B.err ω j := funext fun ω ↦ by
    simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct] using
      congrFun (B.obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err ω) v
  rw [hfun]; exact memLp_finsetSum' Finset.univ fun j _ ↦ (B.memLp_err j).const_mul _

/-- Every observed coordinate `ω ↦ B.obs ω v` has mean zero under `μ`. -/
theorem mean_obs_eq_zero (B : LinearBayesianNetwork Ω₀ μ V) (v : V) :
    ∫ ω, B.obs ω v ∂μ = 0 := by
  have := B.isProbabilityMeasure
  classical
  have hfun : (fun ω ↦ B.obs ω v) =
      fun ω ↦ ∑ j : V, (1 - B.dag.adjMatrixᵀ)⁻¹ v j * B.err ω j := funext fun ω ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      congrFun (B.obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err ω) v
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦
    ((B.memLp_err j).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, B.mean_err_eq_zero j, mul_zero]

/-- Under any linear order `<` on `V` compatible with `B.dag.dag` (`u → v` implies `u < v`), each
observed variable `B.obs ω i` depends structurally only on predecessors `j < i` and `B.err ω i`. -/
theorem obs_apply_eq_sum_lt_add_err [LinearOrder V] (B : LinearBayesianNetwork Ω₀ μ V)
    (htop : ∀ u v : V, B.dag.dag.Adj u v → u < v) (ω : Ω₀) (i : V) :
    B.obs ω i = (∑ j ∈ Finset.univ.filter (· < i), B.dag.weight j i * B.obs ω j) + B.err ω i := by
  rw [B.structural_eq_apply ω i, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i), B.dag.weight j i * B.obs ω j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [(B.dag.weight_eq_zero_iff j i).mpr fun hadj ↦ (Finset.mem_filter.mp hj).2 (htop j i hadj),
        zero_mul]
  rw [h0, add_zero]

/-- **Pearl local Markov error independence**: under any linear order `<` on `V` compatible with
`B.dag.dag`, the structural noise `B.err · i` at vertex `i` is independent of the tuple of strictly
preceding observed variables `fun ω (u : {u : V // u < i}) ↦ B.obs ω u.1`. -/
theorem indepFun_err_obs_lt [LinearOrder V] (B : LinearBayesianNetwork Ω₀ μ V)
    (htop : ∀ u v : V, B.dag.dag.Adj u v → u < v) (i : V) :
    IndepFun (fun ω ↦ B.err ω i) (fun ω (u : {u : V // u < i}) ↦ B.obs ω u.1) μ := by
  let M : Matrix V V ℝ := 1 - B.dag.adjMatrixᵀ
  have hAt_lower : B.dag.adjMatrixᵀ.IsLowerTriangular := fun u w huw ↦ by
    rw [OrderDual.toDual_lt_toDual] at huw
    simpa only [Matrix.transpose_apply, WeightedDAG.adjMatrix_apply] using
      (B.dag.weight_eq_zero_iff w u).mpr fun hadj ↦ lt_asymm huw (htop w u hadj)
  have hM_lower : M.IsLowerTriangular :=
    (Matrix.blockTriangular_one : (1 : Matrix V V ℝ).IsLowerTriangular).sub hAt_lower
  let _ : Invertible M :=
    Matrix.invertibleOfIsUnitDet M B.dag.isUnit_det_one_sub_adjMatrix_transpose
  have hMinv_lower : M⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hM_lower
  let S : Finset V := {i}
  let T : Finset V := Finset.univ.erase i
  have hindep_ST :
      IndepFun (fun ω (s : S) ↦ B.err ω s.1) (fun ω (t : T) ↦ B.err ω t.1) μ :=
    B.indep_err.indepFun_finset₀ S T
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _))
      fun v ↦ (B.memLp_err v).aemeasurable
  let ψ : (T → ℝ) → ({u : V // u < i} → ℝ) := fun z u ↦ ∑ t : T, M⁻¹ u.1 t.1 * z t
  have hcomp := hindep_ST.comp
    (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : S)) (by fun_prop : Measurable ψ)
  have hright : ψ ∘ (fun ω (t : T) ↦ B.err ω t.1) =
      fun ω (u : {u : V // u < i}) ↦ B.obs ω u.1 := funext₂ fun ω u ↦ by
    change ∑ t : T, M⁻¹ u.1 t.1 * B.err ω t.1 = B.obs ω u.1
    rw [Finset.univ_eq_attach, Finset.sum_attach T fun w ↦ M⁻¹ u.1 w * B.err ω w]
    have hsum : ∑ w ∈ T, M⁻¹ u.1 w * B.err ω w = ∑ w : V, M⁻¹ u.1 w * B.err ω w := by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ M⁻¹ u.1 w * B.err ω w) (Finset.mem_univ i),
        hMinv_lower u.2, zero_mul, zero_add]
    rw [hsum, B.obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err ω]; rfl
  rw [hright] at hcomp; exact hcomp

end Basic

section CovarianceAndPrecision
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

/-- Error standard deviation $\sigma_v = \sqrt{\mathrm{Var}(\epsilon_v)}$ at vertex `v : V`. -/
@[expose]
def errStdDev (B : LinearBayesianNetwork Ω₀ μ V) (v : V) : ℝ :=
  Real.sqrt (Var[fun ω ↦ B.err ω v; μ])
/-- Definitional unfolding of `LinearBayesianNetwork.errStdDev`. -/
lemma errStdDev_def (B : LinearBayesianNetwork Ω₀ μ V) (v : V) :
    B.errStdDev v = Real.sqrt (Var[fun ω ↦ B.err ω v; μ]) := rfl
/-- Every error standard deviation `B.errStdDev v` is strictly positive. -/
theorem errStdDev_pos (B : LinearBayesianNetwork Ω₀ μ V) (v : V) : 0 < B.errStdDev v :=
  Real.sqrt_pos.mpr (B.variance_err_pos v)
/-- Every error standard deviation `B.errStdDev v` is nonzero. -/
theorem errStdDev_ne_zero (B : LinearBayesianNetwork Ω₀ μ V) (v : V) : B.errStdDev v ≠ 0 :=
  (B.errStdDev_pos v).ne'
/-- Squaring `B.errStdDev v` recovers the error variance `Var[fun ω ↦ B.err ω v; μ]`. -/
@[simp, grind =] theorem sq_errStdDev (B : LinearBayesianNetwork Ω₀ μ V) (v : V) :
    B.errStdDev v ^ 2 = Var[fun ω ↦ B.err ω v; μ] := Real.sq_sqrt (variance_nonneg _ _)

/-- The error covariance matrix $\Sigma_\epsilon \in \mathbb{R}^{V \times V}$ with entries
$(\Sigma_\epsilon)_{ij} = \mathrm{Cov}(\epsilon_i, \epsilon_j)$. -/
@[expose]
def errCovMatrix (B : LinearBayesianNetwork Ω₀ μ V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ B.err ω i, fun ω ↦ B.err ω j; μ]
/-- Definitional unfolding of `LinearBayesianNetwork.errCovMatrix`. -/
lemma errCovMatrix_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.errCovMatrix = Matrix.of fun i j ↦ cov[fun ω ↦ B.err ω i, fun ω ↦ B.err ω j; μ] := rfl
/-- Entrywise evaluation of `LinearBayesianNetwork.errCovMatrix`. -/
@[simp, grind =] theorem errCovMatrix_apply (B : LinearBayesianNetwork Ω₀ μ V) (i j : V) :
    B.errCovMatrix i j = cov[fun ω ↦ B.err ω i, fun ω ↦ B.err ω j; μ] := rfl

/-- Mutual independence diagonalizes `B.errCovMatrix` into
`Matrix.diagonal (fun v ↦ Var[fun ω ↦ B.err ω v; μ])`. -/
theorem errCovMatrix_eq_diagonal_variance [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.errCovMatrix = Matrix.diagonal fun v ↦ Var[fun ω ↦ B.err ω v; μ] := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [errCovMatrix_apply, Matrix.diagonal_apply_eq, covariance_self (B.memLp_err i).aemeasurable]
  · rw [errCovMatrix_apply, Matrix.diagonal_apply_ne _ hij]
    exact (B.indep_err.indepFun hij).covariance_eq_zero (B.memLp_err i) (B.memLp_err j)
/-- Diagonal representation $\Sigma_\epsilon = \mathrm{diag}(\sigma_v^2)$ of `B.errCovMatrix`. -/
theorem errCovMatrix_eq_diagonal_sq_errStdDev [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.errCovMatrix = Matrix.diagonal fun v ↦ B.errStdDev v ^ 2 := by
  simp_rw [B.sq_errStdDev]; exact B.errCovMatrix_eq_diagonal_variance
/-- Positive definiteness of the error covariance matrix `B.errCovMatrix`. -/
theorem posDef_errCovMatrix (B : LinearBayesianNetwork Ω₀ μ V) : B.errCovMatrix.PosDef := by
  classical rw [B.errCovMatrix_eq_diagonal_variance, Matrix.posDef_diagonal_iff]
  exact B.variance_err_pos

/-- The observed covariance matrix $\Sigma \in \mathbb{R}^{V \times V}$ with entries
$\Sigma_{ij} = \mathrm{Cov}(X_i, X_j)$. -/
@[expose]
def covMatrix (B : LinearBayesianNetwork Ω₀ μ V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ B.obs ω i, fun ω ↦ B.obs ω j; μ]
/-- Definitional unfolding of `LinearBayesianNetwork.covMatrix`. -/
lemma covMatrix_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix = Matrix.of fun i j ↦ cov[fun ω ↦ B.obs ω i, fun ω ↦ B.obs ω j; μ] := rfl
/-- Entrywise evaluation of `LinearBayesianNetwork.covMatrix`. -/
@[simp, grind =] theorem covMatrix_apply (B : LinearBayesianNetwork Ω₀ μ V) (i j : V) :
    B.covMatrix i j = cov[fun ω ↦ B.obs ω i, fun ω ↦ B.obs ω j; μ] := rfl
/-- `B.covMatrix` coincides with `TauCeti.covMatrix` of the Euclidean pushforward law of `B.obs`. -/
theorem covMatrix_eq_tauCetiCovMatrix (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix = TauCeti.covMatrix (μ.map fun ω ↦ WithLp.toLp 2 (B.obs ω)) := by
  ext i j
  rw [covMatrix_apply, TauCeti.covMatrix_apply, covariance_map_fun]
  · exact (EuclideanSpace.proj i).continuous.measurable.aestronglyMeasurable
  · exact (EuclideanSpace.proj j).continuous.measurable.aestronglyMeasurable
  · exact (MemLp.of_eval_piLp B.memLp_obs).aemeasurable
/-- Symmetry of the observed covariance matrix `B.covMatrix`. -/
theorem isSymm_covMatrix (B : LinearBayesianNetwork Ω₀ μ V) : B.covMatrix.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, covMatrix_apply]; exact covariance_comm _ _
/-- Hermiticity of the observed covariance matrix `B.covMatrix` over `ℝ`. -/
theorem isHermitian_covMatrix (B : LinearBayesianNetwork Ω₀ μ V) : B.covMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact B.isSymm_covMatrix

/-- Reduced-form covariance congruence identity
$\Sigma = (I - A^\top)^{-1} \Sigma_\epsilon (I - A)^{-1}$. -/
theorem covMatrix_eq [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix = (1 - B.dag.adjMatrixᵀ)⁻¹ * B.errCovMatrix * (1 - B.dag.adjMatrix)⁻¹ := by
  have := B.isProbabilityMeasure
  ext i j
  have hobs : ∀ v : V, (fun ω ↦ B.obs ω v) =
      fun ω ↦ ∑ k : V, (1 - B.dag.adjMatrixᵀ)⁻¹ v k * B.err ω k := fun v ↦ funext fun ω ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      congrFun (B.obs_eq_inv_one_sub_adjMatrix_transpose_mulVec_err ω) v
  rw [covMatrix_apply, hobs i, hobs j,
    covariance_fun_sum_fun_sum (fun k ↦ (B.memLp_err k).const_mul _)
      (fun l ↦ (B.memLp_err l).const_mul _)]
  simp only [Matrix.mul_apply, errCovMatrix_apply, covariance_const_mul_left,
    covariance_const_mul_right, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : (1 - B.dag.adjMatrix)⁻¹ l j = (1 - B.dag.adjMatrixᵀ)⁻¹ j l := by
    rw [← B.dag.transpose_inv_one_sub_adjMatrix, Matrix.transpose_apply]
  rw [htr]; ring

/-- Positive definiteness of the observed covariance matrix `B.covMatrix`. -/
theorem posDef_covMatrix (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix.PosDef := by
  classical
  have hU : IsUnit (1 - B.dag.adjMatrix)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff).mpr B.dag.isUnit_one_sub_adjMatrix
  have hstar : star (1 - B.dag.adjMatrix)⁻¹ = (1 - B.dag.adjMatrixᵀ)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      B.dag.transpose_inv_one_sub_adjMatrix]
  rw [B.covMatrix_eq, ← hstar]
  exact hU.posDef_star_left_conjugate_iff.mpr B.posDef_errCovMatrix

/-- Invertibility (`IsUnit`) of the observed covariance matrix `B.covMatrix`. -/
theorem isUnit_covMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    IsUnit B.covMatrix := B.posDef_covMatrix.isUnit
/-- Invertibility of the determinant `B.covMatrix.det`. -/
theorem isUnit_det_covMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    IsUnit B.covMatrix.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit_covMatrix

/-- Explicit precision matrix factorization
$\Sigma^{-1} = (I - A) \, \mathrm{diag}(\sigma_v^{-2}) \, (I - A^\top)$. -/
theorem inv_covMatrix_eq [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix⁻¹ =
      (1 - B.dag.adjMatrix) * Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹) *
        (1 - B.dag.adjMatrixᵀ) := by
  let N : Matrix V V ℝ :=
    (1 - B.dag.adjMatrix) * Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹) *
      (1 - B.dag.adjMatrixᵀ)
  have hdiag : Matrix.diagonal (fun v ↦ B.errStdDev v ^ 2) *
      Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹) = (1 : Matrix V V ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := V) (α := ℝ) with v
    exact mul_inv_cancel₀ (pow_ne_zero 2 (B.errStdDev_ne_zero v))
  have hmul : B.covMatrix * N = 1 := by
    rw [B.covMatrix_eq, B.errCovMatrix_eq_diagonal_sq_errStdDev]
    calc (1 - B.dag.adjMatrixᵀ)⁻¹ * Matrix.diagonal (fun v ↦ B.errStdDev v ^ 2) *
          (1 - B.dag.adjMatrix)⁻¹ * N
        = (1 - B.dag.adjMatrixᵀ)⁻¹ * (Matrix.diagonal (fun v ↦ B.errStdDev v ^ 2) *
            (((1 - B.dag.adjMatrix)⁻¹ * (1 - B.dag.adjMatrix)) *
              (Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹) *
                (1 - B.dag.adjMatrixᵀ)))) := by simp only [N, Matrix.mul_assoc]
      _ = (1 - B.dag.adjMatrixᵀ)⁻¹ * ((Matrix.diagonal (fun v ↦ B.errStdDev v ^ 2) *
            Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹)) * (1 - B.dag.adjMatrixᵀ)) := by
          rw [B.dag.inv_mul_one_sub_adjMatrix, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.one_mul, B.dag.inv_mul_one_sub_adjMatrix_transpose]
  calc B.covMatrix⁻¹
      = B.covMatrix⁻¹ * (B.covMatrix * N) := by rw [hmul, Matrix.mul_one]
    _ = (B.covMatrix⁻¹ * B.covMatrix) * N := (Matrix.mul_assoc _ _ _).symm
    _ = N := by rw [Matrix.nonsing_inv_mul _ B.isUnit_det_covMatrix, Matrix.one_mul]
/-- Positive definiteness of the precision matrix `B.covMatrix⁻¹`. -/
theorem posDef_inv_covMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix⁻¹.PosDef := B.posDef_covMatrix.inv
/-- Every diagonal entry of the precision matrix `B.covMatrix⁻¹` is strictly positive. -/
theorem inv_covMatrix_diag_pos [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) (v : V) :
    0 < B.covMatrix⁻¹ v v :=
  B.posDef_inv_covMatrix.diag_pos

/-- Normalized inverse covariance (normalized precision) matrix
$\Omega = \mathrm{diag}(\Sigma^{-1})^{-1/2} \Sigma^{-1} \mathrm{diag}(\Sigma^{-1})^{-1/2}$,
with nonpositive diagonal entries guarded to `0`. -/
@[expose]
def normInvCovMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) : Matrix V V ℝ :=
  let d := Matrix.diagonal fun v ↦
    if B.covMatrix⁻¹ v v ≤ 0 then 0 else (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹
  d * B.covMatrix⁻¹ * d
/-- Definitional unfolding of `LinearBayesianNetwork.normInvCovMatrix`. -/
lemma normInvCovMatrix_def [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix =
      Matrix.diagonal
          (fun v ↦ if B.covMatrix⁻¹ v v ≤ 0 then 0 else (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹) *
        B.covMatrix⁻¹ *
      Matrix.diagonal
          (fun v ↦ if B.covMatrix⁻¹ v v ≤ 0 then 0 else (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹) := rfl
/-- Since `B.covMatrix⁻¹ v v > 0` for all `v`, the nonpositivity guard in `B.normInvCovMatrix`
simplifies away to `(Real.sqrt (B.covMatrix⁻¹ v v))⁻¹`. -/
theorem normInvCovMatrix_eq_diagonal_mul [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix =
      Matrix.diagonal (fun v ↦ (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹) * B.covMatrix⁻¹ *
        Matrix.diagonal (fun v ↦ (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹) := by
  have hd : (fun v ↦ if B.covMatrix⁻¹ v v ≤ 0 then 0 else (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹) =
      fun v ↦ (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹ := funext fun v ↦ by
    simp [not_le.mpr (B.inv_covMatrix_diag_pos v)]
  rw [normInvCovMatrix_def, hd]
/-- Symmetry of the normalized inverse covariance matrix `B.normInvCovMatrix`. -/
theorem isSymm_normInvCovMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix.IsSymm := by
  rw [Matrix.IsSymm, normInvCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_nonsing_inv, B.isSymm_covMatrix.eq,
    Matrix.mul_assoc]
/-- Hermiticity of the normalized inverse covariance matrix `B.normInvCovMatrix` over `ℝ`. -/
theorem isHermitian_normInvCovMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact B.isSymm_normInvCovMatrix
/-- Positive definiteness of the normalized inverse covariance matrix `B.normInvCovMatrix`. -/
theorem posDef_normInvCovMatrix [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix.PosDef := by
  let D : Matrix V V ℝ := Matrix.diagonal fun v ↦ (Real.sqrt (B.covMatrix⁻¹ v v))⁻¹
  have hD_pos : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun v ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (B.inv_covMatrix_diag_pos v))
  have hstar : star D = D := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  rw [B.normInvCovMatrix_eq_diagonal_mul]; change (D * B.covMatrix⁻¹ * D).PosDef; nth_rw 1 [← hstar]
  exact hD_pos.isUnit.posDef_star_left_conjugate_iff.mpr B.posDef_inv_covMatrix

end CovarianceAndPrecision
end LinearBayesianNetwork

/-! ### 1b. Canonical Product-Gaussian Realization on `WeightedDAG` -/

namespace WeightedDAG
section GaussianRealization
variable {V : Type*} [Fintype V]

/-- Product measure $\bigotimes_{v \in V} \mathcal{N}(0, \sigma_v^2)$ on `V → ℝ` realizing
mutually independent zero-mean Gaussian structural errors with variances `σSq v > 0`. -/
@[expose]
def gaussianNoiseMeasure (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) : Measure (V → ℝ) :=
  Measure.pi fun v ↦ gaussianReal 0 ⟨σSq v, (hσSq v).le⟩
/-- Definitional unfolding of `WeightedDAG.gaussianNoiseMeasure`. -/
lemma gaussianNoiseMeasure_def (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) :
    gaussianNoiseMeasure σSq hσSq =
      Measure.pi fun v ↦ gaussianReal 0 ⟨σSq v, (hσSq v).le⟩ := rfl
/-- `WeightedDAG.gaussianNoiseMeasure` is a probability measure on `V → ℝ`. -/
scoped instance instIsProbabilityMeasureGaussianNoiseMeasure (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) :
    IsProbabilityMeasure (gaussianNoiseMeasure σSq hσSq) := by
  have : ∀ v : V, IsProbabilityMeasure (gaussianReal 0 ⟨σSq v, (hσSq v).le⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  rw [gaussianNoiseMeasure_def]; infer_instance

/-- Canonical Gaussian linear Bayesian network on `Ω₀ = (V → ℝ)` associated to a finite weighted
DAG `W` and strictly positive error variances `σSq : V → ℝ`. -/
@[expose]
def gaussianLinearBN [DecidableEq V] (W : WeightedDAG V) (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) :
    LinearBayesianNetwork (V → ℝ) (gaussianNoiseMeasure σSq hσSq) V := by
  have : ∀ v : V, IsProbabilityMeasure (gaussianReal 0 ⟨σSq v, (hσSq v).le⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hlaw : ∀ v : V, HasLaw (Function.eval v) (gaussianReal 0 ⟨σSq v, (hσSq v).le⟩)
      (gaussianNoiseMeasure σSq hσSq) := fun v ↦ by
    rw [gaussianNoiseMeasure_def]
    exact (measurePreserving_eval (fun j ↦ gaussianReal 0 ⟨σSq j, (hσSq j).le⟩) v).hasLaw
  exact LinearBayesianNetwork.ofErr W (fun ω v ↦ ω v)
    (by rw [gaussianNoiseMeasure_def]
        exact iIndepFun_pi (μ := fun j ↦ gaussianReal 0 ⟨σSq j, (hσSq j).le⟩)
          (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    (fun v ↦ (hlaw v).memLp (memLp_id_gaussianReal 2))
    (fun v ↦ (hlaw v).integral_eq.trans integral_id_gaussianReal)
    (fun v ↦ by
      have hv : Var[fun ω : V → ℝ ↦ ω v; gaussianNoiseMeasure σSq hσSq] = σSq v :=
        (hlaw v).variance_eq.trans variance_id_gaussianReal
      rw [hv]; exact hσSq v)

/-- Underlying weighted DAG of `W.gaussianLinearBN σSq hσSq`. -/
@[simp, grind =] theorem gaussianLinearBN_dag [DecidableEq V] (W : WeightedDAG V) (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) : (W.gaussianLinearBN σSq hσSq).dag = W := rfl
/-- Error vector of `W.gaussianLinearBN σSq hσSq`. -/
@[simp, grind =] theorem gaussianLinearBN_err [DecidableEq V] (W : WeightedDAG V) (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) : (W.gaussianLinearBN σSq hσSq).err = fun ω v ↦ ω v := rfl
/-- Observed vector of `W.gaussianLinearBN σSq hσSq`. -/
@[simp, grind =] theorem gaussianLinearBN_obs [DecidableEq V] (W : WeightedDAG V) (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) (ω : V → ℝ) :
    (W.gaussianLinearBN σSq hσSq).obs ω = (1 - W.adjMatrixᵀ)⁻¹ *ᵥ ω := rfl
/-- Coordinate error variance of `W.gaussianLinearBN σSq hσSq` equals `σSq v`. -/
theorem gaussianLinearBN_variance_err [DecidableEq V] (W : WeightedDAG V) (σSq : V → ℝ)
    (hσSq : ∀ v : V, 0 < σSq v) (v : V) :
    Var[fun ω ↦ (W.gaussianLinearBN σSq hσSq).err ω v; gaussianNoiseMeasure σSq hσSq] = σSq v := by
  have : ∀ j : V, IsProbabilityMeasure (gaussianReal 0 ⟨σSq j, (hσSq j).le⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  rw [gaussianLinearBN_err, gaussianNoiseMeasure_def]
  exact ((measurePreserving_eval
    (fun j ↦ gaussianReal 0 ⟨σSq j, (hσSq j).le⟩) v).hasLaw).variance_eq.trans
    variance_id_gaussianReal
/-- Error standard deviation of `W.gaussianLinearBN σSq hσSq` at `v` equals `Real.sqrt (σSq v)`. -/
@[simp, grind =] theorem gaussianLinearBN_errStdDev [DecidableEq V] (W : WeightedDAG V)
    (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) (v : V) :
    (W.gaussianLinearBN σSq hσSq).errStdDev v = Real.sqrt (σSq v) := by
  rw [LinearBayesianNetwork.errStdDev_def, gaussianLinearBN_variance_err]

end GaussianRealization

/-! ### 2. Structural Hypergraphs and Precision-Laplacian Factorization -/

section StructuralHypergraphOfStdDev
variable {V : Type*}

/-- Pure-parameter structural hypergraph $G_{ST}$ associated to a weighted DAG `W` and strictly
positive noise standard deviations `σ : V → ℝ`, with hyperedges $e_k = \{k\} \cup \mathrm{pa}_W(k)$
and weights $\omega_{ST}(k, k) = 1/\sigma_k$ and $\omega_{ST}(i, k) = -\beta_{ik}/\sigma_k$ for
$i \neq k$. -/
@[expose]
def structuralHypergraphOfStdDev (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) : IncidenceWeightedHypergraph V V where
  inc i k := i ∈ insert k (W.dag.inNeighborSet k)
  weight i k := @ite ℝ (i = k) (Classical.propDecidable _) (1 / σ k) (-W.weight i k / σ k)
  weight_ne_zero_iff i k := by
    by_cases hik : i = k
    · subst hik; simp [(hσ i).ne']
    · simp [hik, (hσ k).ne', W.weight_ne_zero_iff i k]
/-- Definitional unfolding of `WeightedDAG.structuralHypergraphOfStdDev`. -/
lemma structuralHypergraphOfStdDev_def (W : WeightedDAG V) (σ : V → ℝ) (hσ : ∀ v : V, 0 < σ v) :
    W.structuralHypergraphOfStdDev σ hσ =
      { inc := fun i k ↦ i ∈ insert k (W.dag.inNeighborSet k)
        weight := fun i k ↦
          @ite ℝ (i = k) (Classical.propDecidable _) (1 / σ k) (-W.weight i k / σ k)
        weight_ne_zero_iff := (W.structuralHypergraphOfStdDev σ hσ).weight_ne_zero_iff } := rfl
/-- Incidence characterization in `W.structuralHypergraphOfStdDev σ hσ`. -/
@[simp, grind =] theorem structuralHypergraphOfStdDev_inc_iff (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) (i k : V) :
    (W.structuralHypergraphOfStdDev σ hσ).inc i k ↔ i = k ∨ W.dag.Adj i k := by
  simp [structuralHypergraphOfStdDev_def]
/-- Incident vertex set of hyperedge `k` in `W.structuralHypergraphOfStdDev σ hσ`. -/
@[simp, grind =] theorem structuralHypergraphOfStdDev_edgeVertSet (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) (k : V) :
    (W.structuralHypergraphOfStdDev σ hσ).edgeVertSet k = insert k (W.dag.inNeighborSet k) := by
  ext i; simp
/-- Diagonal incidence weight $\omega_{ST}(k, k) = 1 / \sigma_k$. -/
@[simp, grind =] theorem structuralHypergraphOfStdDev_weight_self (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) (k : V) :
    (W.structuralHypergraphOfStdDev σ hσ).weight k k = 1 / σ k := by
  simp [structuralHypergraphOfStdDev_def]
/-- Off-diagonal incidence weight $\omega_{ST}(i, k) = -\beta_{ik} / \sigma_k$ for `i ≠ k`. -/
@[simp, grind =] theorem structuralHypergraphOfStdDev_weight_of_ne (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) {i k : V} (hik : i ≠ k) :
    (W.structuralHypergraphOfStdDev σ hσ).weight i k = -W.weight i k / σ k := by
  simp [structuralHypergraphOfStdDev_def, hik]
/-- Every vertex has strictly positive magnitude in `W.structuralHypergraphOfStdDev σ hσ`. -/
theorem structuralHypergraphOfStdDev_mag_pos [Fintype V] (W : WeightedDAG V) (σ : V → ℝ)
    (hσ : ∀ v : V, 0 < σ v) (i : V) : 0 < (W.structuralHypergraphOfStdDev σ hσ).mag i := by
  rw [IncidenceWeightedHypergraph.mag_pos_iff]; exact ⟨i, by simp⟩
/-- Hyperedge `k` in `W.structuralHypergraphOfStdDev σ hσ` has size `W.dag.inDegree k + 1`. -/
@[simp, grind =] theorem structuralHypergraphOfStdDev_edgeSize [Fintype V] (W : WeightedDAG V)
    (σ : V → ℝ) (hσ : ∀ v : V, 0 < σ v) (k : V) :
    (W.structuralHypergraphOfStdDev σ hσ).edgeSize k = W.dag.inDegree k + 1 := by
  rw [IncidenceHypergraph.edgeSize_def, structuralHypergraphOfStdDev_edgeVertSet,
    ncard_insert_inNeighborSet W.is_acyclic]
/-- Distinct vertices yield distinct closed parent families, so the family of hyperedge vertex sets
of `W.structuralHypergraphOfStdDev σ hσ` has cardinality `Fintype.card V`. -/
theorem ncard_range_structuralHypergraphOfStdDev_edgeVertSet [Fintype V] (W : WeightedDAG V)
    (σ : V → ℝ) (hσ : ∀ v : V, 0 < σ v) :
    (Set.range (W.structuralHypergraphOfStdDev σ hσ).edgeVertSet).ncard = Fintype.card V := by
  rw [funext (W.structuralHypergraphOfStdDev_edgeVertSet σ hσ), ← Set.image_univ,
    Set.ncard_image_of_injective _ (injective_insert_inNeighborSet W.is_acyclic),
    Set.ncard_univ, Nat.card_eq_fintype_card]

end StructuralHypergraphOfStdDev
end WeightedDAG

namespace LinearBayesianNetwork
section StructuralHypergraph
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

/-- The *structural hypergraph* $G_{ST}$ of a linear Bayesian network `B`, constructed from `B.dag`
and the error standard deviations `B.errStdDev`. -/
@[expose]
def structuralHypergraph (B : LinearBayesianNetwork Ω₀ μ V) : IncidenceWeightedHypergraph V V :=
  B.dag.structuralHypergraphOfStdDev B.errStdDev B.errStdDev_pos
/-- Definitional unfolding of `LinearBayesianNetwork.structuralHypergraph`. -/
lemma structuralHypergraph_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.structuralHypergraph = B.dag.structuralHypergraphOfStdDev B.errStdDev B.errStdDev_pos := rfl
/-- Incidence characterization in `B.structuralHypergraph`. -/
@[simp, grind =] theorem structuralHypergraph_inc_iff (B : LinearBayesianNetwork Ω₀ μ V)
    (i k : V) : B.structuralHypergraph.inc i k ↔ i = k ∨ B.dag.dag.Adj i k :=
  B.dag.structuralHypergraphOfStdDev_inc_iff B.errStdDev B.errStdDev_pos i k
/-- Incident vertex set of hyperedge `k` in `B.structuralHypergraph`. -/
@[simp, grind =] theorem structuralHypergraph_edgeVertSet (B : LinearBayesianNetwork Ω₀ μ V)
    (k : V) : B.structuralHypergraph.edgeVertSet k = insert k (B.dag.dag.inNeighborSet k) :=
  B.dag.structuralHypergraphOfStdDev_edgeVertSet B.errStdDev B.errStdDev_pos k
/-- Diagonal incidence weight $\omega_{ST}(k, k) = 1 / \sigma_k$ in `B.structuralHypergraph`. -/
@[simp, grind =] theorem structuralHypergraph_weight_self (B : LinearBayesianNetwork Ω₀ μ V)
    (k : V) : B.structuralHypergraph.weight k k = 1 / B.errStdDev k :=
  B.dag.structuralHypergraphOfStdDev_weight_self B.errStdDev B.errStdDev_pos k
/-- Off-diagonal incidence weight $\omega_{ST}(i, k) = -\beta_{ik} / \sigma_k$ (`i ≠ k`) in
`B.structuralHypergraph`. -/
@[simp, grind =] theorem structuralHypergraph_weight_of_ne (B : LinearBayesianNetwork Ω₀ μ V)
    {i k : V} (hik : i ≠ k) :
    B.structuralHypergraph.weight i k = -B.dag.weight i k / B.errStdDev k :=
  B.dag.structuralHypergraphOfStdDev_weight_of_ne B.errStdDev B.errStdDev_pos hik
/-- Every vertex in `B.structuralHypergraph` has strictly positive magnitude. -/
theorem structuralHypergraph_mag_pos (B : LinearBayesianNetwork Ω₀ μ V) (i : V) :
    0 < B.structuralHypergraph.mag i :=
  B.dag.structuralHypergraphOfStdDev_mag_pos B.errStdDev B.errStdDev_pos i
/-- Hyperedge `k` in `B.structuralHypergraph` has combinatorial size `B.dag.dag.inDegree k + 1`. -/
@[simp, grind =] theorem structuralHypergraph_edgeSize (B : LinearBayesianNetwork Ω₀ μ V)
    (k : V) : B.structuralHypergraph.edgeSize k = B.dag.dag.inDegree k + 1 :=
  B.dag.structuralHypergraphOfStdDev_edgeSize B.errStdDev B.errStdDev_pos k
/-- The set of distinct hyperedge vertex sets of `B.structuralHypergraph` has cardinality
`Fintype.card V`. -/
theorem ncard_range_structuralHypergraph_edgeVertSet (B : LinearBayesianNetwork Ω₀ μ V) :
    (Set.range B.structuralHypergraph.edgeVertSet).ncard = Fintype.card V :=
  B.dag.ncard_range_structuralHypergraphOfStdDev_edgeVertSet B.errStdDev B.errStdDev_pos

/-- Matrix factorization $H(G_{ST}) = (I - A) \, \mathrm{diag}(\sigma_k^{-1})$ of `incMatrix`. -/
theorem structuralHypergraph_incMatrix_eq [DecidableEq V] (B : LinearBayesianNetwork Ω₀ μ V) :
    B.structuralHypergraph.incMatrix =
      (1 - B.dag.adjMatrix) * Matrix.diagonal fun k ↦ (B.errStdDev k)⁻¹ := by
  ext i k
  rw [IncidenceWeightedHypergraph.incMatrix_apply, Matrix.mul_diagonal, Matrix.sub_apply]
  by_cases hik : i = k
  · subst hik
    rw [B.structuralHypergraph_weight_self, Matrix.one_apply_eq, B.dag.adjMatrix_diag_eq_zero,
      sub_zero, one_mul, one_div]
  · rw [B.structuralHypergraph_weight_of_ne hik, Matrix.one_apply_ne hik,
      WeightedDAG.adjMatrix_apply, zero_sub, div_eq_mul_inv]

/-- **Precision–Kirchhoff Laplacian identity**: `B.covMatrix⁻¹` equals the Kirchhoff Laplacian
`B.structuralHypergraph.kirchhoffLaplacian` ($K(G_{ST})$). -/
theorem inv_covMatrix_eq_kirchhoffLaplacian [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) :
    B.covMatrix⁻¹ = B.structuralHypergraph.kirchhoffLaplacian := by
  have hd : Matrix.diagonal (fun v ↦ (B.errStdDev v ^ 2)⁻¹) =
      Matrix.diagonal fun k ↦ (B.errStdDev k)⁻¹ * (B.errStdDev k)⁻¹ :=
    congrArg Matrix.diagonal (funext fun v ↦ by rw [sq, mul_inv])
  rw [B.inv_covMatrix_eq, B.structuralHypergraph.kirchhoffLaplacian_eq_incMatrix_mul_transpose,
    B.structuralHypergraph_incMatrix_eq, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_sub, Matrix.transpose_one, hd, ← Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]

/-- **Normalized precision–Laplacian identity**: `B.normInvCovMatrix` ($\Omega$) equals
`B.structuralHypergraph.normLaplacian` ($L(G_{ST})$). -/
theorem normInvCovMatrix_eq_normLaplacian [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix = B.structuralHypergraph.normLaplacian := by
  have hd :
      Matrix.diagonal (fun v ↦ (Real.sqrt (B.structuralHypergraph.kirchhoffLaplacian v v))⁻¹) =
        B.structuralHypergraph.invSqrtMagMatrix := by
    rw [IncidenceWeightedHypergraph.invSqrtMagMatrix_def]; congr 1; funext v
    rw [IncidenceWeightedHypergraph.kirchhoffLaplacian_diag,
      B.structuralHypergraph.invSqrtMag_of_pos (B.structuralHypergraph_mag_pos v)]
  rw [B.normInvCovMatrix_eq_diagonal_mul, B.inv_covMatrix_eq_kirchhoffLaplacian, hd,
    IncidenceWeightedHypergraph.normLaplacian_def]

/-- Decomposition $\Omega = I - C(G_{ST})$ of `B.normInvCovMatrix` in terms of `normAdjMatrix`. -/
theorem normInvCovMatrix_eq_one_sub_normAdjMatrix [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) :
    B.normInvCovMatrix = 1 - B.structuralHypergraph.normAdjMatrix := by
  rw [B.normInvCovMatrix_eq_normLaplacian,
    B.structuralHypergraph.normLaplacian_eq_one_sub_normAdjMatrix B.structuralHypergraph_mag_pos]

end StructuralHypergraph

/-! ### 3. Moral-Forest Hyperedge-Size Equivalence and Largest-Eigenvalue Bound -/

section MoralForestAndEigenvalueBound
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

private lemma isHermitian_eigenvalues₀_congr [DecidableEq V] {M₁ M₂ : Matrix V V ℝ} (h : M₁ = M₂)
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (k : Fin (Fintype.card V)) :
    h₁.eigenvalues₀ k = h₂.eigenvalues₀ k := by subst h; rfl
/-- Ordered eigenvalues of `B.normInvCovMatrix` coincide with those of
`B.structuralHypergraph.normLaplacian`. -/
theorem eigenvalues₀_normInvCovMatrix_eq [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) (k : Fin (Fintype.card V)) :
    B.isHermitian_normInvCovMatrix.eigenvalues₀ k =
      B.structuralHypergraph.isHermitian_normLaplacian.eigenvalues₀ k :=
  isHermitian_eigenvalues₀_congr B.normInvCovMatrix_eq_normLaplacian
    B.isHermitian_normInvCovMatrix B.structuralHypergraph.isHermitian_normLaplacian k
/-- **Moral forest–hyperedge-size equivalence**: `B.dag.dag.moralGraph` is acyclic (a forest) if
and only if `B.structuralHypergraph.maxEdgeSize ≤ 2`. -/
theorem moralGraph_isAcyclic_iff_maxEdgeSize_le_two (B : LinearBayesianNetwork Ω₀ μ V) :
    B.dag.dag.moralGraph.IsAcyclic ↔ B.structuralHypergraph.maxEdgeSize ≤ 2 := by
  rw [moralGraph_isAcyclic_iff_forall_inDegree_le_one B.dag.is_acyclic,
    IncidenceHypergraph.maxEdgeSize_def, Finset.sup_le_iff]
  refine ⟨fun h v _ ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h v; rw [B.structuralHypergraph_edgeSize]; omega
  · have hv := h v (Finset.mem_univ v); rw [B.structuralHypergraph_edgeSize] at hv; omega
/-- **Connected moral tree–hyperedge-size equivalence**: when `B.dag.dag.moralGraph` is connected,
it is a tree if and only if `B.structuralHypergraph.maxEdgeSize ≤ 2`. -/
theorem moralGraph_isTree_iff_maxEdgeSize_le_two_of_connected (B : LinearBayesianNetwork Ω₀ μ V)
    (hconn : B.dag.dag.moralGraph.Connected) :
    B.dag.dag.moralGraph.IsTree ↔ B.structuralHypergraph.maxEdgeSize ≤ 2 := by
  rw [SimpleGraph.isTree_iff, and_iff_right hconn, B.moralGraph_isAcyclic_iff_maxEdgeSize_le_two]
/-- **Spectral upper bound for moral forests**: on any nonempty finite vertex type `V`, if
`B.dag.dag.moralGraph` is acyclic, then $\lambda_1(\Omega) \le 2$. -/
theorem eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic [Nonempty V] [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V)
    (hM : B.dag.dag.moralGraph.IsAcyclic) :
    B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 := by
  rw [B.eigenvalues₀_normInvCovMatrix_eq]
  exact B.structuralHypergraph.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize.trans
    (by exact_mod_cast B.moralGraph_isAcyclic_iff_maxEdgeSize_le_two.mp hM)
/-- **Spectral upper bound for moral trees**: on any nonempty finite vertex type `V`, if
`B.dag.dag.moralGraph` is a tree, then $\lambda_1(\Omega) \le 2$. -/
theorem eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree [Nonempty V] [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V)
    (hM : B.dag.dag.moralGraph.IsTree) :
    B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 :=
  B.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic hM.isAcyclic
/-- **Spectral upper bound for subgraphs of moral trees**: on any nonempty finite vertex type
`V`, if `B.dag.dag.moralGraph ≤ T` for some tree `T`, then $\lambda_1(\Omega) \le 2$. -/
theorem eigenvalues₀_zero_normInvCovMatrix_le_two_of_le_isTree [Nonempty V] [DecidableEq V]
    (B : LinearBayesianNetwork Ω₀ μ V) {T : SimpleGraph V}
    (hT : T.IsTree) (hle : B.dag.dag.moralGraph ≤ T) :
    B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 :=
  B.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic (hT.isAcyclic.anti hle)

end MoralForestAndEigenvalueBound
end LinearBayesianNetwork

/-! ### 4. Edge Faithfulness and Moral-Graph Adjacency Bridges -/

section EdgeFaithful
variable {V E : Type*} [Fintype E]

/-- An incidence-weighted hypergraph `G` is *edge-faithful* if off-diagonal Gram inner products
experience no accidental multi-hyperedge cancellation: whenever `i ≠ j` and
`∑ e, G.weight i e * G.weight j e = 0`, every product `G.weight i e * G.weight j e` vanishes. -/
@[expose]
def HypergraphIsEdgeFaithful (G : IncidenceWeightedHypergraph V E) : Prop :=
  ∀ i j : V, i ≠ j → ∑ e : E, G.weight i e * G.weight j e = 0 →
    ∀ e : E, G.weight i e * G.weight j e = 0
/-- Definitional unfolding of `HypergraphIsEdgeFaithful`. -/
lemma hypergraphIsEdgeFaithful_def (G : IncidenceWeightedHypergraph V E) :
    HypergraphIsEdgeFaithful G = (∀ i j : V, i ≠ j →
      ∑ e : E, G.weight i e * G.weight j e = 0 →
      ∀ e : E, G.weight i e * G.weight j e = 0) := rfl
/-- Characterization of `HypergraphIsEdgeFaithful`. -/
@[simp, grind =] theorem hypergraphIsEdgeFaithful_iff {G : IncidenceWeightedHypergraph V E} :
    HypergraphIsEdgeFaithful G ↔ ∀ i j : V, i ≠ j →
      ∑ e : E, G.weight i e * G.weight j e = 0 →
      ∀ e : E, G.weight i e * G.weight j e = 0 := .rfl

end EdgeFaithful

namespace LinearBayesianNetwork
section EdgeFaithfulnessAndMoralBridges
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

/-- A linear Bayesian network `B` is *edge-faithful* if `B.structuralHypergraph` satisfies
`HypergraphIsEdgeFaithful`. -/
@[expose]
def IsEdgeFaithful (B : LinearBayesianNetwork Ω₀ μ V) : Prop :=
  HypergraphIsEdgeFaithful B.structuralHypergraph
/-- Definitional unfolding of `LinearBayesianNetwork.IsEdgeFaithful`. -/
lemma isEdgeFaithful_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.IsEdgeFaithful = HypergraphIsEdgeFaithful B.structuralHypergraph := rfl
/-- Pointwise characterization of `LinearBayesianNetwork.IsEdgeFaithful`. -/
@[simp, grind =] theorem isEdgeFaithful_iff {B : LinearBayesianNetwork Ω₀ μ V} :
    B.IsEdgeFaithful ↔ ∀ i j : V, i ≠ j →
      ∑ e : V, B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e = 0 →
      ∀ e : V, B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e = 0 := .rfl

/-- Every linear Bayesian network whose moral graph is acyclic automatically satisfies
`B.IsEdgeFaithful`, because each pair `i ≠ j` can lie in at most one hyperedge of size `≤ 2`. -/
theorem isEdgeFaithful_of_moralGraph_isAcyclic {B : LinearBayesianNetwork Ω₀ μ V}
    (hM : B.dag.dag.moralGraph.IsAcyclic) : B.IsEdgeFaithful := by
  classical
  have hle :=
    (moralGraph_isAcyclic_iff_forall_ncard_insert_inNeighborSet_le_two B.dag.is_acyclic).mp hM
  intro i j hij hsum e
  by_contra hne
  have hmem : ∀ e' : V,
      B.structuralHypergraph.weight i e' * B.structuralHypergraph.weight j e' ≠ 0 →
      ({i, j} : Set V) = insert e' (B.dag.dag.inNeighborSet e') := fun e' hne' ↦ by
    obtain ⟨hwi, hwj⟩ := mul_ne_zero_iff.mp hne'
    have hi : i ∈ insert e' (B.dag.dag.inNeighborSet e') := by
      rw [← B.structuralHypergraph_edgeVertSet, IncidenceHypergraph.mem_edgeVertSet_iff]
      exact (B.structuralHypergraph.weight_ne_zero_iff i e').mp hwi
    have hj : j ∈ insert e' (B.dag.dag.inNeighborSet e') := by
      rw [← B.structuralHypergraph_edgeVertSet, IncidenceHypergraph.mem_edgeVertSet_iff]
      exact (B.structuralHypergraph.weight_ne_zero_iff j e').mp hwj
    exact Set.eq_of_subset_of_ncard_le (fun _ hx ↦ by rcases hx with rfl | rfl <;> assumption)
      ((hle e').trans_eq (Set.ncard_pair hij).symm) (Set.toFinite _)
  have hsingle : ∑ e' : V,
      B.structuralHypergraph.weight i e' * B.structuralHypergraph.weight j e' =
      B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e :=
    Finset.sum_eq_single e
      (fun e' _ he' ↦ Classical.not_not.mp fun hne' ↦
        he' (injective_insert_inNeighborSet B.dag.is_acyclic
          ((hmem e' hne').symm.trans (hmem e hne))))
      (fun h ↦ absurd (Finset.mem_univ e) h)
  exact hne (hsingle.symm.trans hsum)

/-- For distinct vertices `i ≠ j`, `B.dag.dag.moralGraph.Adj i j` holds iff at least one hyperedge
`e : V` has `B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e ≠ 0`. -/
theorem moralGraph_adj_iff_exists_weight_mul_ne_zero (B : LinearBayesianNetwork Ω₀ μ V)
    {i j : V} (hij : i ≠ j) :
    B.dag.dag.moralGraph.Adj i j ↔
      ∃ e : V, B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e ≠ 0 := by
  rw [moralGraph_adj_iff_exists_mem_insert_inNeighborSet, and_iff_right hij]
  refine exists_congr fun e ↦ ?_
  rw [mul_ne_zero_iff, B.structuralHypergraph.weight_ne_zero_iff,
    B.structuralHypergraph.weight_ne_zero_iff, ← IncidenceHypergraph.mem_edgeVertSet_iff,
    ← IncidenceHypergraph.mem_edgeVertSet_iff, B.structuralHypergraph_edgeVertSet]
/-- Off-diagonal adjacency-matrix bridge: for `i ≠ j`, `(A_M)_{ij} = 1` iff
`ω_{ST}(i, e) ω_{ST}(j, e) ≠ 0` for at least one hyperedge `e : V`. -/
theorem moralGraph_adjMatrix_eq_one_iff_exists_weight_mul_ne_zero
    (B : LinearBayesianNetwork Ω₀ μ V) [DecidableRel B.dag.dag.moralGraph.Adj]
    {i j : V} (hij : i ≠ j) :
    B.dag.dag.moralGraph.adjMatrix ℝ i j = 1 ↔
      ∃ e : V, B.structuralHypergraph.weight i e * B.structuralHypergraph.weight j e ≠ 0 := by
  rw [moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary,
    mem_markovBoundary_iff_moralGraph_adj,
    B.moralGraph_adj_iff_exists_weight_mul_ne_zero hij]

/-- **Zero-pattern equivalence under edge faithfulness**: if `B.IsEdgeFaithful`, then for all
vertices `i, j : V` (both diagonal and off-diagonal), `B.structuralHypergraph.normAdjMatrix i j = 0`
holds if and only if `B.dag.dag.moralGraph.adjMatrix ℝ i j = 0`. -/
theorem IsEdgeFaithful.normAdjMatrix_eq_zero_iff_moralGraph_adjMatrix_eq_zero [DecidableEq V]
    {B : LinearBayesianNetwork Ω₀ μ V}
    (hB : B.IsEdgeFaithful) [DecidableRel B.dag.dag.moralGraph.Adj] (i j : V) :
    B.structuralHypergraph.normAdjMatrix i j = 0 ↔
      B.dag.dag.moralGraph.adjMatrix ℝ i j = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [B.structuralHypergraph.normAdjMatrix_diag,
      (moralGraph_adjMatrix_eq_zero_iff_notMem_markovBoundary B.dag.dag i i).mpr
        (notMem_markovBoundary_self B.dag.dag i)]
  · rw [B.structuralHypergraph.normAdjMatrix_eq_zero_iff_of_ne hij,
      moralGraph_adjMatrix_eq_zero_iff_notMem_markovBoundary,
      mem_markovBoundary_iff_moralGraph_adj,
      B.moralGraph_adj_iff_exists_weight_mul_ne_zero hij, not_exists]
    simp only [Classical.not_not]
    exact ⟨hB i j hij, fun hall ↦ Finset.sum_eq_zero fun e _ ↦ hall e⟩

end EdgeFaithfulnessAndMoralBridges
end LinearBayesianNetwork

/-! ### 5. Intended-Domain `Fin 3` Witnesses and Converse-Failure Counterexample -/

namespace WeightedDAG
section FinThreeWitnesses

/-- Joint non-vacuity witness on `weightedPathFinThree.gaussianLinearBN (fun _ ↦ 1) ...`: its
underlying DAG has a nonempty arc set, its moral graph is a tree, edge faithfulness holds,
$\Sigma^{-1} = K(G_{ST})$, $\Omega = L(G_{ST})$, and $\lambda_1(\Omega) \le 2$ hold jointly. -/
theorem weightedPathFinThree_gaussianLinearBN_witness :
    let B := weightedPathFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos
    B.dag.dag.arcSet.Nonempty ∧ B.dag.dag.moralGraph.IsTree ∧ B.IsEdgeFaithful ∧
      B.covMatrix⁻¹ = B.structuralHypergraph.kirchhoffLaplacian ∧
      B.normInvCovMatrix = B.structuralHypergraph.normLaplacian ∧
      B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 := by
  let B := weightedPathFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos
  obtain ⟨harc, _, _, htree, _, _, _⟩ := moralGraph_weightedPathFinThree_isTree_and_isBipartite
  have htreeB : B.dag.dag.moralGraph.IsTree := by simpa only [B, gaussianLinearBN_dag] using htree
  exact ⟨by simpa only [B, gaussianLinearBN_dag] using harc, htreeB,
    B.isEdgeFaithful_of_moralGraph_isAcyclic htreeB.isAcyclic,
    B.inv_covMatrix_eq_kirchhoffLaplacian, B.normInvCovMatrix_eq_normLaplacian,
    B.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree htreeB⟩

/-- Three-vertex collider weighted DAG `0 → 2 ← 1` on `Fin 3` with edge weights
$\beta_{02} = \beta_{12} = 1/2$, witnessing that $\lambda_1(\Omega) \le 2$ does not imply moral
acyclicity. -/
@[expose]
def weightedColliderFinThree : WeightedDAG (Fin 3) where
  dag := ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩
  is_acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  weight u v := if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) then (1 / 2 : ℝ) else 0
  weight_ne_zero_iff u v := by fin_cases u <;> fin_cases v <;> norm_num
/-- Definitional unfolding of `WeightedDAG.weightedColliderFinThree`. -/
lemma weightedColliderFinThree_def :
    weightedColliderFinThree.weight =
      fun u v : Fin 3 ↦ if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) then (1 / 2 : ℝ) else 0 := rfl

/-- **Converse-failure witness for the moral-tree eigenvalue bound**: on the `Fin 3` collider
Gaussian network `0 → 2 ← 1` with weights `1 / 2` and unit error variances,
$\lambda_1(\Omega) \le 2$ (and `B.IsEdgeFaithful`) holds while $G_M$ is neither acyclic nor a
tree. -/
theorem weightedColliderFinThree_gaussianLinearBN_converse_counterexample :
    let B := weightedColliderFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos
    B.dag.dag.arcSet.Nonempty ∧ B.IsEdgeFaithful ∧
      B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 ∧
      ¬ B.dag.dag.moralGraph.IsAcyclic ∧ ¬ B.dag.dag.moralGraph.IsTree := by
  let B := weightedColliderFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos
  have hw : ∀ i k : Fin 3, B.structuralHypergraph.weight i k =
      if i = k then 1 else if (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 2) then -(1 / 2 : ℝ) else 0 := by
    intro i k; fin_cases i <;> fin_cases k <;>
      simp [B, LinearBayesianNetwork.structuralHypergraph_def, structuralHypergraphOfStdDev_def,
        weightedColliderFinThree_def]
  have hmag0 : B.structuralHypergraph.mag 0 = 5 / 4 := by
    rw [IncidenceWeightedHypergraph.mag_def, Fin.sum_univ_three, hw, hw, hw]; norm_num
  have hmag1 : B.structuralHypergraph.mag 1 = 5 / 4 := by
    rw [IncidenceWeightedHypergraph.mag_def, Fin.sum_univ_three, hw, hw, hw]; norm_num
  have hmag2 : B.structuralHypergraph.mag 2 = 1 := by
    rw [IncidenceWeightedHypergraph.mag_def, Fin.sum_univ_three, hw, hw, hw]; norm_num
  have hfaith : B.IsEdgeFaithful := by
    rw [LinearBayesianNetwork.isEdgeFaithful_iff]; intro i j hij hsum e
    have he0 : B.structuralHypergraph.weight i 0 * B.structuralHypergraph.weight j 0 = 0 := by
      rw [hw, hw]; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have he1 : B.structuralHypergraph.weight i 1 * B.structuralHypergraph.weight j 1 = 0 := by
      rw [hw, hw]; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [Fin.sum_univ_three, he0, he1, zero_add, zero_add] at hsum
    fin_cases e
    · exact he0
    · exact he1
    · exact hsum
  have hlam : B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 := by
    rw [B.eigenvalues₀_normInvCovMatrix_eq,
      B.structuralHypergraph.isHermitian_normLaplacian.eigenvalues₀_zero_le_iff]
    intro x hx
    rw [Matrix.rayleighQuotient_le_iff hx, B.structuralHypergraph.dotProduct_normLaplacian_mulVec]
    simp only [Fin.sum_univ_three, dotProduct, IncidenceWeightedHypergraph.invSqrtMag_def,
      hmag0, hmag1, hmag2, hw]
    have hsqrt4 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    norm_num [hsqrt4]
    have hterm2 : (-(1 / 2 : ℝ) * (2 / Real.sqrt 5) * x 0 +
        -(1 / 2 : ℝ) * (2 / Real.sqrt 5) * x 1 + x 2) ^ 2 ≤
        2 * x 2 ^ 2 + (4 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hlin : -(1 / 2 : ℝ) * (2 / Real.sqrt 5) * x 0 +
          -(1 / 2 : ℝ) * (2 / Real.sqrt 5) * x 1 + x 2 =
          x 2 - (x 0 + x 1) / Real.sqrt 5 := by field_simp [hs5_ne]; ring
      rw [hlin]; nlinarith [sq_nonneg (x 2 + (x 0 + x 1) / Real.sqrt 5), sq_nonneg (x 0 - x 1),
        show ((x 0 + x 1) / Real.sqrt 5) ^ 2 = (x 0 + x 1) ^ 2 / 5 by rw [div_pow, hsq5]]
    have hterm0 : ((2 / Real.sqrt 5) * x 0) ^ 2 = (4 / 5 : ℝ) * x 0 ^ 2 := by
      rw [mul_pow, div_pow, hsq5]; ring
    have hterm1 : ((2 / Real.sqrt 5) * x 1) ^ 2 = (4 / 5 : ℝ) * x 1 ^ 2 := by
      rw [mul_pow, div_pow, hsq5]; ring
    nlinarith [hterm0, hterm1, hterm2, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hnot_acyc : ¬ B.dag.dag.moralGraph.IsAcyclic := fun hacyc ↦
    absurd ((moralGraph_isAcyclic_iff_inNeighborSet_subsingleton B.dag.is_acyclic).mp hacyc 2
      (.inl ⟨rfl, rfl⟩ : (0 : Fin 3) ∈ B.dag.dag.inNeighborSet 2)
      (.inr ⟨rfl, rfl⟩ : (1 : Fin 3) ∈ B.dag.dag.inNeighborSet 2)) (by decide)
  exact ⟨⟨(0, 2), .inl ⟨rfl, rfl⟩⟩, hfaith, hlam, hnot_acyc, fun htree ↦ hnot_acyc htree.isAcyclic⟩

end FinThreeWitnesses
end WeightedDAG

end Papers.arxiv_2210_07962

end
