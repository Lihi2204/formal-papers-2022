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

public import Papers.arxiv_2210_07962.Genericity
public import Papers.arxiv_2210_07962.SpectralSymmetry
public import Papers.arxiv_2210_07962.StructuralHypergraph

/-!
# Eigenvalue Symmetry, Faithfulness Genericity, and Counterexample Repairs (`arXiv:2210.07962v1`)

This module formalizes Section 4.2 and Appendix B of *Spectral Bayesian Network Theory*
(`arXiv:2210.07962v1`) in `namespace Papers.arxiv_2210_07962`, completing the spectral
characterization of moral forests and moral trees via the normalized precision matrix
$\Omega = I - C(G_{ST})$:

1. **Odd-trace diagonal faithfulness, triangle faithfulness, and arc-weight bridges**:
   `HypergraphSatisfiesOddTraceZeroDiag` and `LinearBayesianNetwork.SatisfiesOddTraceZeroDiag`
   (Assumption 2), `HypergraphIsTriangleFaithful` and `LinearBayesianNetwork.IsTriangleFaithful`,
   unconditional satisfaction for $\lvert V \rvert \le 4$
   (`hypergraphIsTriangleFaithful_of_card_le_four`,
   `LinearBayesianNetwork.isTriangleFaithful_of_card_le_four`), moral-graph support and odd-power
   diagonal vanishing (`LinearBayesianNetwork.normAdjMatrix_support_moralGraph`,
   `LinearBayesianNetwork.normAdjMatrix_pow_diag_eq_zero_of_moralGraph_isBipartite`,
   `LinearBayesianNetwork.satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic`,
   `LinearBayesianNetwork.isTriangleFaithful_of_moralGraph_isAcyclic`), and parametric sub-DAG /
   structural-hypergraph bridges (`weightedDAGOfArcWeights`,
   `LinearBayesianNetwork.structuralHypergraph_eq_arcWeightHypergraph`).
2. **Probabilistic genericity of Assumptions 1 and 2**:
   almost-sure satisfaction of `dag = D`, `IsEdgeFaithful`, and `SatisfiesOddTraceZeroDiag` across
   linear Bayesian network families with mutually independent atomless (or `HasPDF`) arc weights and
   independent error standard deviations (`ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
   `ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`, and Gaussian specializations).
3. **Forward spectral symmetry on moral forests and trees**:
   ordered eigenvalue reflection $\lambda_k(\Omega) = 1 - \lambda_{p - 1 - k}(C(G_{ST}))$
   (`LinearBayesianNetwork.eigenvalues₀_normInvCovMatrix_eq_one_sub`), equivalence between symmetry
   about `1` of $\Omega$ and about `0` of $C(G_{ST})$
   (`LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff`), and forward
   symmetry on moral forests and trees.
4. **Compiling counterexamples to the literal unrepaired converse**:
   `Fin 3` disconnected moral-forest Gaussian network (`WeightedDAG.disconnectedForestFinThree`,
   `WeightedDAG.disconnectedForestCounterexampleBN`) and `Fin 6` connected Paley conference Gaussian
   network (`WeightedDAG.paleyCompleteFinSix`, `WeightedDAG.paleyCounterexampleBN`), refuting both
   literal `IsTree` and connected `IsTree` / `IsAcyclic` under Assumptions 1 and 2 alone.
5. **Sharp repaired converses and full spectral symmetry characterizations**:
   general finite-`V` characterizations under `IsTriangleFaithful`, unconditional $\lvert V \rvert
   \le 4$ characterizations under Assumptions 1 and 2 alone, and almost-sure generic biconditionals
   for arbitrary finite `V` under independent atomless random arc weights.
6. **Joint intended-domain non-vacuity witnesses**:
   `WeightedDAG.weightedPathFinThree_joint_main_theorems_witness` and
   `colliderDigraphFinThree_randomGaussianArcWeights_witness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2210_07962`:

- `HypergraphSatisfiesOddTraceZeroDiag`, `HypergraphIsTriangleFaithful`,
  `hypergraphIsTriangleFaithful_of_card_le_four`, `LinearBayesianNetwork.SatisfiesOddTraceZeroDiag`,
  `LinearBayesianNetwork.IsTriangleFaithful`,
  `LinearBayesianNetwork.isTriangleFaithful_of_card_le_four`,
  `LinearBayesianNetwork.normAdjMatrix_support_moralGraph`,
  `LinearBayesianNetwork.normAdjMatrix_pow_diag_eq_zero_of_moralGraph_isBipartite`,
  `LinearBayesianNetwork.satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic`,
  `LinearBayesianNetwork.isTriangleFaithful_of_moralGraph_isAcyclic`
- `weightedDAGOfArcWeights`, `weightedDAGOfArcWeights_structuralHypergraphOfStdDev`,
  `LinearBayesianNetwork.structuralHypergraph_eq_arcWeightHypergraph_of_weight_eq`,
  `LinearBayesianNetwork.structuralHypergraph_eq_arcWeightHypergraph`
- `ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
  `ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`,
  `ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
  `ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`
- `LinearBayesianNetwork.eigenvalues₀_normInvCovMatrix_eq_one_sub`,
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff`,
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`,
  `LinearBayesianNetwork.isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`
  (and the `isTree` counterparts
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree` and
  `LinearBayesianNetwork.isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree`)
- `WeightedDAG.disconnectedForestFinThree`, `WeightedDAG.disconnectedForestCounterexampleBN`,
  `WeightedDAG.disconnectedForestCounterexampleBN_properties`,
  `LinearBayesianNetwork.not_forall_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`,
  `WeightedDAG.paleyCompleteFinSix`, `WeightedDAG.paleyCounterexampleBN`,
  `WeightedDAG.paleyCounterexampleBN_properties`,
  `LinearBayesianNetwork.not_forall_moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`,
  `LinearBayesianNetwork.not_forall_connected_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`
- `LinearBayesianNetwork.moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`,
  `LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`,
  `LinearBayesianNetwork.moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected`,
  `LinearBayesianNetwork.moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`,
  `LinearBayesianNetwork.moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one_of_card_le_four`,
  `LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one_of_card_le_four`,
  connected `isTree` specializations
  `moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four` and
  `moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four`,
  `ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`,
  `ae_moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`,
  `ae_gaussianLinearBN_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`
- `WeightedDAG.weightedPathFinThree_joint_main_theorems_witness`,
  `colliderDigraphFinThree_randomGaussianArcWeights_witness`

## Source correspondence

`main.tex`:
- Section 4.2, Assumption 2 (, lines 450–452):
  `HypergraphSatisfiesOddTraceZeroDiag`, `LinearBayesianNetwork.SatisfiesOddTraceZeroDiag`,
  `LinearBayesianNetwork.satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic`.
- Section 4.2, Lemma 1 (, lines 456–463) and Appendix B.1
  (lines 669–695): `ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
  `ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`,
  `ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
  `ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`.
- Section 4.2, Theorem 3(a) (, line 470) and Appendix B.4 (lines 771–802):
  `LinearBayesianNetwork.eigenvalues₀_normInvCovMatrix_eq_one_sub`,
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff`,
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`,
  set-level `isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`,
  `LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree`,
  `LinearBayesianNetwork.isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree`.
- Section 4.2, Theorem 3(b) (, line 471) and Appendix B.4 (lines 805–826):
  counterexamples in Section 4 and repaired theorems in Section 5.

## Formalization notes

- **Section 4.2, Theorem 3(b) (, `main.tex:471`, `arXiv:2210.07962v1`) and
  Appendix B.4 (`main.tex:805–826`)**:
  1. *Source location*: Section 4.2, Theorem 3(b) (line 471) and Appendix B.4 proof (lines 805–826),
     interacting with the set-level eigenvalue symmetry definition (line 193) and Lemma B.3.1
     (`main.tex:751–765`).
  2. *Mathematical explanation*: Three subtleties separate the literal unrepaired statement from
     its sharp true versions:
     - **Disconnected moral forests**: By line 214 (`SimpleGraph.IsTree`), a tree must be connected
       as well as acyclic; disconnected moral forests (such as `0 → 1` with isolated `2` on `Fin 3`)
       satisfy Assumptions 1 and 2 and `IsSpectrumSymmetricAbout 1` while failing `IsTree`.
     - **Multiplicity vs. set-level eigenvalue symmetry**: Line 193 defines additive eigenvalue
       symmetry without multiplicity (`IsSetEigenvalueSymmetricAbout`), whereas lines 809–814 use
       $\sum_{r=1}^{p_V} \lambda_r^s = 0$ for odd $s$, which requires `IsSpectrumSymmetricAbout` and
       fails under set-level symmetry alone on `Fin 7`
       (`exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`).
     - **Signed odd-walk cancellation on connected moral graphs ($\lvert V \rvert \ge 6$)**:
       Line 825 asserts that $\mathrm{diag}(C(G_{ST})^s) = 0$ for all odd $s$ together with
       Assumption 1 forces $\mathrm{diag}(A_M^s) = 0$. While Assumption 1 prevents single-entry
       cancellation, $(C(G_{ST})^s)_{ii}$ for odd $s \ge 3$ sums signed products over all closed
       walks of length $s$; on `Fin 6`, the complete-DAG Gaussian network with $C(G_{ST}) =
       \frac{1}{3} S$ satisfies `IsEdgeFaithful`, `SatisfiesOddTraceZeroDiag`, `Connected` ($G_M =
       K_6$), and `IsSpectrumSymmetricAbout 1`, yet $G_M = K_6$ is neither bipartite, acyclic, nor a
       tree.
  3. *Compiling counterexamples*:
     - `Fin 3` disconnected moral forest: `WeightedDAG.disconnectedForestFinThree`,
       `WeightedDAG.disconnectedForestCounterexampleBN`,
       `WeightedDAG.disconnectedForestCounterexampleBN_properties`, and
       `LinearBayesianNetwork.not_forall_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`.
     - `Fin 6` connected Paley conference Gaussian network: `WeightedDAG.paleyCompleteFinSix`,
       `WeightedDAG.paleyCounterexampleBN`, `WeightedDAG.paleyCounterexampleBN_properties`,
       `LinearBayesianNetwork.not_forall_moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`, and
       connected `not_forall_connected_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`.
  4. *Sharp repaired theorems*:
     - **General finite `V` with triangle non-cancellation (`IsTriangleFaithful`)**:
       `LinearBayesianNetwork.moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`,
       `LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`, and connected
       tree equivalents
       `LinearBayesianNetwork.moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected` and
       `LinearBayesianNetwork.moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`.
     - **Unconditional small-network theorem ($\lvert V \rvert \le 4$)**:
       `LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one_of_card_le_four`
       and connected
       `moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four`.
     - **Almost-sure generic biconditional for arbitrary finite `V` (Lemma 1 setting)**:
       `ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`,
       `ae_moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`, and
       `ae_gaussianLinearBN_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open MeasureTheory Matrix ProbabilityTheory SimpleGraph
open scoped WeightedDAG

/-! ### 1. Odd-Trace Diagonal Faithfulness, Triangle Faithfulness, and Arc-Weight Bridges -/

section FaithfulnessPredicates
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- An incidence-weighted hypergraph `G` satisfies *odd-trace zero-diagonal faithfulness* if for
every odd exponent `s : ℕ`, vanishing of `(G.normAdjMatrix ^ s).trace` forces every diagonal entry
`(G.normAdjMatrix ^ s) i i` to vanish. -/
@[expose]
def HypergraphSatisfiesOddTraceZeroDiag (G : IncidenceWeightedHypergraph V E) : Prop :=
  ∀ s : ℕ, Odd s → (G.normAdjMatrix ^ s).trace = 0 → ∀ i : V, (G.normAdjMatrix ^ s) i i = 0
/-- Definitional unfolding of `HypergraphSatisfiesOddTraceZeroDiag`. -/
lemma hypergraphSatisfiesOddTraceZeroDiag_def (G : IncidenceWeightedHypergraph V E) :
    HypergraphSatisfiesOddTraceZeroDiag G =
      (∀ s : ℕ, Odd s → (G.normAdjMatrix ^ s).trace = 0 →
        ∀ i : V, (G.normAdjMatrix ^ s) i i = 0) := rfl
@[simp, grind =] theorem hypergraphSatisfiesOddTraceZeroDiag_iff
    {G : IncidenceWeightedHypergraph V E} :
    HypergraphSatisfiesOddTraceZeroDiag G ↔
      ∀ s : ℕ, Odd s → (G.normAdjMatrix ^ s).trace = 0 →
        ∀ i : V, (G.normAdjMatrix ^ s) i i = 0 := .rfl

/-- An incidence-weighted hypergraph `G` is *triangle-faithful* if vanishing of the entire diagonal
of `G.normAdjMatrix ^ 3` forces every cyclic triangle product
`G.normAdjMatrix i j * G.normAdjMatrix j k * G.normAdjMatrix k i` to vanish. -/
@[expose]
def HypergraphIsTriangleFaithful (G : IncidenceWeightedHypergraph V E) : Prop :=
  (∀ v : V, (G.normAdjMatrix ^ 3) v v = 0) →
    ∀ i j k : V, G.normAdjMatrix i j * G.normAdjMatrix j k * G.normAdjMatrix k i = 0
/-- Definitional unfolding of `HypergraphIsTriangleFaithful`. -/
lemma hypergraphIsTriangleFaithful_def (G : IncidenceWeightedHypergraph V E) :
    HypergraphIsTriangleFaithful G =
      ((∀ v : V, (G.normAdjMatrix ^ 3) v v = 0) →
        ∀ i j k : V, G.normAdjMatrix i j * G.normAdjMatrix j k * G.normAdjMatrix k i = 0) := rfl
@[simp, grind =] theorem hypergraphIsTriangleFaithful_iff
    {G : IncidenceWeightedHypergraph V E} :
    HypergraphIsTriangleFaithful G ↔
      (∀ v : V, (G.normAdjMatrix ^ 3) v v = 0) →
        ∀ i j k : V, G.normAdjMatrix i j * G.normAdjMatrix j k * G.normAdjMatrix k i = 0 := .rfl
/-- Every incidence-weighted hypergraph on at most `4` vertices is unconditionally
triangle-faithful. -/
theorem hypergraphIsTriangleFaithful_of_card_le_four (G : IncidenceWeightedHypergraph V E)
    (hcard : Fintype.card V ≤ 4) : HypergraphIsTriangleFaithful G :=
  fun hcube i j k ↦
    mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four G.isSymm_normAdjMatrix
      G.normAdjMatrix_diag hcard hcube i j k

end FaithfulnessPredicates

section WeightedDAGBridge
variable {V : Type*}

/-- Canonical `WeightedDAG` constructed from an acyclic digraph `D` and an assignment of real
weights `b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ`, retaining arcs where `b` is nonzero. -/
@[expose]
def weightedDAGOfArcWeights {D : Digraph V} (hD : D.IsAcyclic)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) : WeightedDAG V where
  dag := ⟨fun u v ↦ ∃ h : D.Adj u v, b ⟨(u, v), h⟩ ≠ 0⟩
  is_acyclic := hD.anti fun _ _ ⟨hadj, _⟩ ↦ hadj
  weight u v :=
    @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ b ⟨(u, v), h⟩) (fun _ ↦ 0)
  weight_ne_zero_iff u v := by by_cases h : D.Adj u v <;> simp [h]
/-- Definitional unfolding of `weightedDAGOfArcWeights`. -/
lemma weightedDAGOfArcWeights_def {D : Digraph V} (hD : D.IsAcyclic)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) :
    weightedDAGOfArcWeights hD b =
      { dag := ⟨fun u v ↦ ∃ h : D.Adj u v, b ⟨(u, v), h⟩ ≠ 0⟩
        is_acyclic := hD.anti fun _ _ ⟨hadj, _⟩ ↦ hadj
        weight := fun u v ↦
          @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ b ⟨(u, v), h⟩) (fun _ ↦ 0)
        weight_ne_zero_iff := (weightedDAGOfArcWeights hD b).weight_ne_zero_iff } := rfl
/-- Evaluation of `(weightedDAGOfArcWeights hD b).weight u v` on an arc `h : D.Adj u v`. -/
theorem weightedDAGOfArcWeights_weight_of_adj {D : Digraph V} (hD : D.IsAcyclic)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) {u v : V} (h : D.Adj u v) :
    (weightedDAGOfArcWeights hD b).weight u v = b ⟨(u, v), h⟩ := by
  simp [weightedDAGOfArcWeights_def, h]
/-- Evaluation of `(weightedDAGOfArcWeights hD b).weight u v` off the arcs of `D`. -/
theorem weightedDAGOfArcWeights_weight_of_not_adj {D : Digraph V} (hD : D.IsAcyclic)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) {u v : V} (h : ¬ D.Adj u v) :
    (weightedDAGOfArcWeights hD b).weight u v = 0 := by
  simp [weightedDAGOfArcWeights_def, h]
/-- Whenever every arc weight `b e` is nonzero, `(weightedDAGOfArcWeights hD b).dag = D`. -/
theorem weightedDAGOfArcWeights_dag_eq_of_forall_ne_zero {D : Digraph V} (hD : D.IsAcyclic)
    {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ} (hb : ∀ e, b e ≠ 0) :
    (weightedDAGOfArcWeights hD b).dag = D := by
  ext u v
  change (∃ h : D.Adj u v, b ⟨(u, v), h⟩ ≠ 0) ↔ D.Adj u v
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hb ⟨(u, v), h⟩⟩⟩
/-- For every arc-weight vector `b` and strictly positive standard deviations `σ`, the structural
hypergraph of `weightedDAGOfArcWeights hD b` coincides with `arcWeightHypergraph D b σ`. -/
@[simp, grind =]
theorem weightedDAGOfArcWeights_structuralHypergraphOfStdDev {D : Digraph V} (hD : D.IsAcyclic)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) (hσ : ∀ v : V, 0 < σ v) :
    (weightedDAGOfArcWeights hD b).structuralHypergraphOfStdDev σ hσ =
      arcWeightHypergraph D b σ := by
  ext i k; by_cases hik : i = k
  · subst hik; simp [arcWeightHypergraph_weight_self]
  · rw [WeightedDAG.structuralHypergraphOfStdDev_weight_of_ne _ σ hσ hik]
    by_cases hadj : D.Adj i k
    · rw [weightedDAGOfArcWeights_weight_of_adj hD b hadj,
        arcWeightHypergraph_weight_of_ne_of_adj b σ hik hadj]
    · rw [weightedDAGOfArcWeights_weight_of_not_adj hD b hadj,
        arcWeightHypergraph_weight_of_ne_of_not_adj b σ hik hadj, neg_zero, zero_div]

end WeightedDAGBridge

namespace LinearBayesianNetwork

section ArcWeightBridges
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V]

/-- If the edge weights of `B.dag` are given on `D.Adj` by `b` and vanish outside `D.Adj`, then
`B.structuralHypergraph` equals `arcWeightHypergraph D b B.errStdDev`. -/
theorem structuralHypergraph_eq_arcWeightHypergraph_of_weight_eq
    (B : LinearBayesianNetwork Ω₀ μ V) {D : Digraph V} {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ}
    (hw : ∀ u v : V, B.dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ b ⟨(u, v), h⟩) (fun _ ↦ 0)) :
    B.structuralHypergraph = arcWeightHypergraph D b B.errStdDev := by
  ext i k; by_cases hik : i = k
  · subst hik; simp [arcWeightHypergraph_weight_self]
  · rw [B.structuralHypergraph_weight_of_ne hik, hw i k]
    by_cases hadj : D.Adj i k
    · simp [hadj, arcWeightHypergraph_weight_of_ne_of_adj b B.errStdDev hik hadj]
    · simp [hadj, arcWeightHypergraph_weight_of_ne_of_not_adj b B.errStdDev hik hadj]
/-- If the edge weights of `B.dag` match `b` on `D.Adj`, vanish outside `D.Adj`, and satisfy
`∀ e, b e ≠ 0`, then `B.dag.dag = D`. -/
theorem dag_eq_of_weight_eq_of_forall_ne_zero
    (B : LinearBayesianNetwork Ω₀ μ V) {D : Digraph V} {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ}
    (hw : ∀ u v : V, B.dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ b ⟨(u, v), h⟩) (fun _ ↦ 0))
    (hb : ∀ e, b e ≠ 0) : B.dag.dag = D := by
  ext u v; rw [← B.dag.weight_ne_zero_iff u v, hw u v]
  by_cases hadj : D.Adj u v <;> simp [hadj, hb]
/-- Representation of `B.structuralHypergraph` as `arcWeightHypergraph` over `B.dag.dag`. -/
theorem structuralHypergraph_eq_arcWeightHypergraph (B : LinearBayesianNetwork Ω₀ μ V) :
    B.structuralHypergraph =
      arcWeightHypergraph B.dag.dag (fun e ↦ B.dag.weight e.1.1 e.1.2) B.errStdDev :=
  B.structuralHypergraph_eq_arcWeightHypergraph_of_weight_eq fun u v ↦ by
    by_cases hadj : B.dag.dag.Adj u v
    · simp [hadj]
    · simp [hadj, (B.dag.weight_eq_zero_iff u v).mpr hadj]

end ArcWeightBridges

section FaithfulnessAndMoralSupport
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V] [DecidableEq V]

/-- A linear Bayesian network `B` satisfies *odd-trace zero-diagonal faithfulness* if
`B.structuralHypergraph` satisfies `HypergraphSatisfiesOddTraceZeroDiag`. -/
@[expose]
def SatisfiesOddTraceZeroDiag (B : LinearBayesianNetwork Ω₀ μ V) : Prop :=
  HypergraphSatisfiesOddTraceZeroDiag B.structuralHypergraph
/-- Definitional unfolding of `LinearBayesianNetwork.SatisfiesOddTraceZeroDiag`. -/
lemma satisfiesOddTraceZeroDiag_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.SatisfiesOddTraceZeroDiag =
      HypergraphSatisfiesOddTraceZeroDiag B.structuralHypergraph := rfl
@[simp, grind =] theorem satisfiesOddTraceZeroDiag_iff {B : LinearBayesianNetwork Ω₀ μ V} :
    B.SatisfiesOddTraceZeroDiag ↔
      ∀ s : ℕ, Odd s → (B.structuralHypergraph.normAdjMatrix ^ s).trace = 0 →
        ∀ i : V, (B.structuralHypergraph.normAdjMatrix ^ s) i i = 0 := .rfl

/-- A linear Bayesian network `B` is *triangle-faithful* if `B.structuralHypergraph` satisfies
`HypergraphIsTriangleFaithful`. -/
@[expose]
def IsTriangleFaithful (B : LinearBayesianNetwork Ω₀ μ V) : Prop :=
  HypergraphIsTriangleFaithful B.structuralHypergraph
/-- Definitional unfolding of `LinearBayesianNetwork.IsTriangleFaithful`. -/
lemma isTriangleFaithful_def (B : LinearBayesianNetwork Ω₀ μ V) :
    B.IsTriangleFaithful = HypergraphIsTriangleFaithful B.structuralHypergraph := rfl
@[simp, grind =] theorem isTriangleFaithful_iff {B : LinearBayesianNetwork Ω₀ μ V} :
    B.IsTriangleFaithful ↔
      (∀ v : V, (B.structuralHypergraph.normAdjMatrix ^ 3) v v = 0) →
        ∀ i j k : V, B.structuralHypergraph.normAdjMatrix i j *
          B.structuralHypergraph.normAdjMatrix j k *
          B.structuralHypergraph.normAdjMatrix k i = 0 := .rfl
/-- Every linear Bayesian network on at most `4` vertices is unconditionally triangle-faithful. -/
theorem isTriangleFaithful_of_card_le_four (B : LinearBayesianNetwork Ω₀ μ V)
    (hcard : Fintype.card V ≤ 4) : B.IsTriangleFaithful :=
  hypergraphIsTriangleFaithful_of_card_le_four B.structuralHypergraph hcard
/-- Every nonzero entry of `B.structuralHypergraph.normAdjMatrix` lies on an undirected edge of
`B.dag.dag.moralGraph`. -/
theorem normAdjMatrix_support_moralGraph (B : LinearBayesianNetwork Ω₀ μ V) {u v : V}
    (h : B.structuralHypergraph.normAdjMatrix u v ≠ 0) : B.dag.dag.moralGraph.Adj u v := by
  rw [B.structuralHypergraph_eq_arcWeightHypergraph] at h
  exact arcWeightHypergraph_normAdjMatrix_support B.dag.dag _ _ h

/-- Whenever `B.dag.dag.moralGraph` is bipartite, every odd power of
`B.structuralHypergraph.normAdjMatrix` has identically zero diagonal. -/
theorem normAdjMatrix_pow_diag_eq_zero_of_moralGraph_isBipartite
    (B : LinearBayesianNetwork Ω₀ μ V) (hbip : B.dag.dag.moralGraph.IsBipartite)
    {s : ℕ} (hs : Odd s) (i : V) :
    (B.structuralHypergraph.normAdjMatrix ^ s) i i = 0 := by
  let C := B.structuralHypergraph.normAdjMatrix
  obtain ⟨d, hd, hsim⟩ :=
    exists_sign_diagonal_similarity_of_isBipartite_support hbip
      B.structuralHypergraph.normAdjMatrix_diag fun u v _ ↦ B.normAdjMatrix_support_moralGraph
  let D_mat : Matrix V V ℝ := Matrix.diagonal d
  have hDD : D_mat * D_mat = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext v; rcases hd v with hv | hv <;> simp [hv]
  have hconj : D_mat * C * D_mat = -C := by
    simpa only [C, D_mat, Matrix.inv_eq_right_inv hDD] using hsim.symm
  have hpow : ∀ n : ℕ, D_mat * C ^ n * D_mat = (-C) ^ n := fun n ↦ by
    induction n with
    | zero => simp [hDD]
    | succ n ih =>
      calc D_mat * C ^ (n + 1) * D_mat
          = (D_mat * C ^ n * D_mat) * (D_mat * C * D_mat) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]; congr 2
            rw [← Matrix.mul_assoc D_mat D_mat, hDD, Matrix.one_mul]
        _ = (-C) ^ (n + 1) := by rw [ih, hconj, ← pow_succ]
  have hentry := congrFun (congrFun (hpow s) i) i
  rw [hs.neg_pow, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  have hdi_sq : d i * d i = 1 := by rcases hd i with hi | hi <;> simp [hi]
  have hlhs : d i * (C ^ s) i i * d i = (C ^ s) i i := by
    calc d i * (C ^ s) i i * d i = (d i * d i) * (C ^ s) i i := by ring
      _ = (C ^ s) i i := by rw [hdi_sq, one_mul]
  linarith

/-- Every linear Bayesian network whose moral graph is acyclic satisfies
`B.SatisfiesOddTraceZeroDiag`. -/
theorem satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsAcyclic) :
    B.SatisfiesOddTraceZeroDiag :=
  fun _ hs _ i ↦ B.normAdjMatrix_pow_diag_eq_zero_of_moralGraph_isBipartite hM.isBipartite hs i
/-- Every linear Bayesian network whose moral graph is acyclic satisfies `B.IsTriangleFaithful`. -/
theorem isTriangleFaithful_of_moralGraph_isAcyclic
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsAcyclic) :
    B.IsTriangleFaithful := by
  obtain ⟨col⟩ := hM.isBipartite
  intro _ i j k; by_contra hne
  have h1 := col.valid (B.normAdjMatrix_support_moralGraph
    (left_ne_zero_of_mul (left_ne_zero_of_mul hne)))
  have h2 := col.valid (B.normAdjMatrix_support_moralGraph
    (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))
  have h3 := col.valid (B.normAdjMatrix_support_moralGraph (right_ne_zero_of_mul hne))
  omega

end FaithfulnessAndMoralSupport
end LinearBayesianNetwork

/-! ### 2. Almost-Sure Genericity of Faithfulness Assumptions on Random Bayesian Networks -/

section RandomBNGenericity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Genericity of faithfulness properties on linear Bayesian network families**: for an acyclic
digraph `D`, mutually independent atomless real arc weights `β`, and a family `B` of linear
Bayesian networks matching `β` almost surely on `D.Adj` with independent error standard deviations,
almost surely `(B ω).dag.dag = D`, `(B ω).IsEdgeFaithful`, and `(B ω).SatisfiesOddTraceZeroDiag`. -/
theorem ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    {Ω_obs : Ω_param → Type*} [∀ ω, MeasurableSpace (Ω_obs ω)]
    {μ_obs : (ω : Ω_param) → Measure (Ω_obs ω)}
    (B : (ω : Ω_param) → LinearBayesianNetwork (Ω_obs ω) (μ_obs ω) V)
    (hB_weight : ∀ᵐ ω ∂ℙ_param, ∀ u v : V, (B ω).dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ β ⟨(u, v), h⟩ ω) (fun _ ↦ 0))
    (hσ_meas : AEMeasurable (fun ω ↦ (B ω).errStdDev) ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) (fun ω ↦ (B ω).errStdDev) ℙ_param) :
    ∀ᵐ ω ∂ℙ_param,
      (B ω).dag.dag = D ∧ (B ω).IsEdgeFaithful ∧ (B ω).SatisfiesOddTraceZeroDiag := by
  have hae_ne : ∀ᵐ ω ∂ℙ_param, ∀ e, β e ω ≠ 0 := ae_forall_arcWeight_ne_zero ℙ_param hβ_meas
  have hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < (B ω).errStdDev v :=
    Filter.Eventually.of_forall fun ω ↦ (B ω).errStdDev_pos
  have hae_one :=
    ae_assumption_one_arcWeightHypergraph hD ℙ_param hβ_indep hβ_meas hσ_meas hindep hσ_pos
  have hae_two :=
    ae_assumption_two_arcWeightHypergraph hD ℙ_param hβ_indep hβ_meas hσ_meas hindep hσ_pos
  filter_upwards [hB_weight, hae_ne, hae_one, hae_two] with ω hw hne hone htwo
  have hst : (B ω).structuralHypergraph = arcWeightHypergraph D (β · ω) (B ω).errStdDev :=
    (B ω).structuralHypergraph_eq_arcWeightHypergraph_of_weight_eq hw
  refine ⟨(B ω).dag_eq_of_weight_eq_of_forall_ne_zero hw hne, ?_, ?_⟩
  · rw [(B ω).isEdgeFaithful_def, hst]; exact hone
  · rw [(B ω).satisfiesOddTraceZeroDiag_def, hst]; exact htwo

/-- Continuous-density (`HasPDF`) specialization of
`ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`. -/
theorem ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) [∀ e, HasPDF (β e) ℙ_param volume]
    {Ω_obs : Ω_param → Type*} [∀ ω, MeasurableSpace (Ω_obs ω)]
    {μ_obs : (ω : Ω_param) → Measure (Ω_obs ω)}
    (B : (ω : Ω_param) → LinearBayesianNetwork (Ω_obs ω) (μ_obs ω) V)
    (hB_weight : ∀ᵐ ω ∂ℙ_param, ∀ u v : V, (B ω).dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ β ⟨(u, v), h⟩ ω) (fun _ ↦ 0))
    (hσ_meas : AEMeasurable (fun ω ↦ (B ω).errStdDev) ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) (fun ω ↦ (B ω).errStdDev) ℙ_param) :
    ∀ᵐ ω ∂ℙ_param,
      (B ω).dag.dag = D ∧ (B ω).IsEdgeFaithful ∧ (B ω).SatisfiesOddTraceZeroDiag := by
  have hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param := fun e ↦ HasPDF.aemeasurable (β e) ℙ_param volume
  have : ∀ e, NullSingletonClass (ℙ_param.map (β e)) := fun e ↦ by
    have hac : ℙ_param.map (β e) ≪ volume := HasPDF.absolutelyContinuous
    exact ⟨fun x ↦ hac (measure_singleton x)⟩
  exact ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag hD ℙ_param hβ_indep hβ_meas B hB_weight
    hσ_meas hindep

/-- Canonical Gaussian specialization of
`ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag` for fixed positive error
variances `σSq : V → ℝ` and mutually independent atomless arc weights `β`. -/
theorem ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag
    {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) :
    let B := fun ω ↦ (weightedDAGOfArcWeights hD (β · ω)).gaussianLinearBN σSq hσSq
    ∀ᵐ ω ∂ℙ_param,
      (B ω).dag.dag = D ∧ (B ω).IsEdgeFaithful ∧ (B ω).SatisfiesOddTraceZeroDiag := by
  let B := fun ω ↦ (weightedDAGOfArcWeights hD (β · ω)).gaussianLinearBN σSq hσSq
  have hσ_eq : (fun ω ↦ (B ω).errStdDev) = fun _ v ↦ Real.sqrt (σSq v) :=
    funext₂ fun ω v ↦ WeightedDAG.gaussianLinearBN_errStdDev _ σSq hσSq v
  exact ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag hD ℙ_param hβ_indep hβ_meas B
    (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
    (hσ_eq ▸ aemeasurable_const) (hσ_eq ▸ indepFun_const_right _ _)

/-- Continuous-density (`HasPDF`) Gaussian specialization of
`ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`. -/
theorem ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF
    {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) [∀ e, HasPDF (β e) ℙ_param volume]
    (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) :
    let B := fun ω ↦ (weightedDAGOfArcWeights hD (β · ω)).gaussianLinearBN σSq hσSq
    ∀ᵐ ω ∂ℙ_param,
      (B ω).dag.dag = D ∧ (B ω).IsEdgeFaithful ∧ (B ω).SatisfiesOddTraceZeroDiag := by
  have hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param := fun e ↦ HasPDF.aemeasurable (β e) ℙ_param volume
  have : ∀ e, NullSingletonClass (ℙ_param.map (β e)) := fun e ↦ by
    have hac : ℙ_param.map (β e) ≪ volume := HasPDF.absolutelyContinuous
    exact ⟨fun x ↦ hac (measure_singleton x)⟩
  exact ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag hD ℙ_param hβ_indep
    hβ_meas σSq hσSq

end RandomBNGenericity

/-! ### 3. Forward Eigenvalue Symmetry on Moral Forests and Moral Trees -/

private lemma isHermitian_eigenvalues₀_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M₁ M₂ : Matrix V V ℝ} (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian)
    (k : Fin (Fintype.card V)) : h₁.eigenvalues₀ k = h₂.eigenvalues₀ k := by
  subst h; rfl

namespace LinearBayesianNetwork
section ForwardEigenvalueSymmetry
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered eigenvalue reversal identity for the normalized precision matrix:
$\lambda_k(\Omega) = 1 - \lambda_{p - 1 - k}(C(G_{ST}))$. -/
theorem eigenvalues₀_normInvCovMatrix_eq_one_sub
    (B : LinearBayesianNetwork Ω₀ μ V) (k : Fin (Fintype.card V)) :
    B.isHermitian_normInvCovMatrix.eigenvalues₀ k =
      1 - B.structuralHypergraph.isHermitian_normAdjMatrix.eigenvalues₀ k.rev := by
  rw [isHermitian_eigenvalues₀_congr_eq B.normInvCovMatrix_eq_one_sub_normAdjMatrix
    B.isHermitian_normInvCovMatrix
    (Matrix.isHermitian_one.sub B.structuralHypergraph.isHermitian_normAdjMatrix) k]
  exact eigenvalues₀_one_sub B.structuralHypergraph.isHermitian_normAdjMatrix k

/-- The ordered spectrum of `B.normInvCovMatrix` is symmetric about `1` if and only if the ordered
spectrum of `B.structuralHypergraph.normAdjMatrix` is symmetric about `0`. -/
@[grind =]
theorem isSpectrumSymmetricAbout_one_normInvCovMatrix_iff (B : LinearBayesianNetwork Ω₀ μ V) :
    IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 ↔
      IsSpectrumSymmetricAbout B.structuralHypergraph.isHermitian_normAdjMatrix 0 := by
  rw [isSpectrumSymmetricAbout_iff, isSpectrumSymmetricAbout_iff]
  refine forall_congr' fun k ↦ ?_
  rw [B.eigenvalues₀_normInvCovMatrix_eq_one_sub k,
    B.eigenvalues₀_normInvCovMatrix_eq_one_sub k.rev, Fin.rev_rev]
  constructor <;> intro h <;> linarith

/-- **Forward eigenvalue symmetry for moral forests**: if `B.dag.dag.moralGraph` is acyclic, then
the ordered spectrum of `B.normInvCovMatrix` is additively symmetric about `1` with multiplicity. -/
theorem isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsAcyclic) :
    IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 := by
  rw [B.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff]
  have hC := B.structuralHypergraph.isHermitian_normAdjMatrix
  exact isSpectrumSymmetricAbout_zero_of_isBipartite_support hC hM.isBipartite
    fun _ _ ↦ B.normAdjMatrix_support_moralGraph
/-- Set-level eigenvalue symmetry about `1` of `B.normInvCovMatrix` whenever `B.dag.dag.moralGraph`
is acyclic. -/
theorem isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsAcyclic) :
    IsSetEigenvalueSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  (B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic
    hM).isSetEigenvalueSymmetricAbout
/-- **Forward eigenvalue symmetry for moral trees**: if `B.dag.dag.moralGraph` is a tree, then the
ordered spectrum of `B.normInvCovMatrix` is additively symmetric about `1` with multiplicity. -/
theorem isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsTree) :
    IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic hM.isAcyclic
/-- Set-level eigenvalue symmetry about `1` of `B.normInvCovMatrix` whenever `B.dag.dag.moralGraph`
is a tree. -/
theorem isSetEigenvalueSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree
    (B : LinearBayesianNetwork Ω₀ μ V) (hM : B.dag.dag.moralGraph.IsTree) :
    IsSetEigenvalueSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  (B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree
    hM).isSetEigenvalueSymmetricAbout

end ForwardEigenvalueSymmetry
end LinearBayesianNetwork

/-! ### 4. Compiling Counterexamples Disproving the Literal Unrepaired Converse -/

namespace WeightedDAG
section Counterexamples

/-- Disconnected three-vertex weighted forest on `Fin 3` with single arc `0 → 1` of weight `1` and
isolated vertex `2`. -/
@[expose]
def disconnectedForestFinThree : WeightedDAG (Fin 3) where
  dag := disconnectedMoralCounterexample
  is_acyclic := isAcyclic_disconnectedMoralCounterexample
  weight u v := if u = 0 ∧ v = 1 then 1 else 0
  weight_ne_zero_iff u v := by simp [disconnectedMoralCounterexample_adj]
/-- Definitional unfolding of `WeightedDAG.disconnectedForestFinThree`. -/
lemma disconnectedForestFinThree_def :
    disconnectedForestFinThree.weight = fun u v : Fin 3 ↦ if u = 0 ∧ v = 1 then 1 else 0 := rfl

/-- Canonical unit-variance Gaussian linear Bayesian network on `disconnectedForestFinThree`,
refuting the literal `IsTree` converse on disconnected moral forests. -/
@[expose]
def disconnectedForestCounterexampleBN :
    LinearBayesianNetwork (Fin 3 → ℝ)
      (gaussianNoiseMeasure (fun _ ↦ 1) fun _ ↦ one_pos) (Fin 3) :=
  disconnectedForestFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos
/-- Definitional unfolding of `WeightedDAG.disconnectedForestCounterexampleBN`. -/
lemma disconnectedForestCounterexampleBN_def :
    disconnectedForestCounterexampleBN =
      disconnectedForestFinThree.gaussianLinearBN (fun _ ↦ 1) fun _ ↦ one_pos := rfl

/-- **Disconnected moral-forest counterexample properties**: `disconnectedForestCounterexampleBN`
has a nonempty arc set, satisfies `IsEdgeFaithful`, `SatisfiesOddTraceZeroDiag`,
`IsTriangleFaithful`, and `IsSpectrumSymmetricAbout 1`, and has an acyclic moral graph that is
disconnected and therefore not a tree. -/
theorem disconnectedForestCounterexampleBN_properties :
    let B := disconnectedForestCounterexampleBN
    B.dag.dag.arcSet.Nonempty ∧ B.IsEdgeFaithful ∧ B.SatisfiesOddTraceZeroDiag ∧
      B.IsTriangleFaithful ∧ IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 ∧
      B.dag.dag.moralGraph.IsAcyclic ∧ ¬ B.dag.dag.moralGraph.Connected ∧
      ¬ B.dag.dag.moralGraph.IsTree := by
  let B := disconnectedForestCounterexampleBN
  have hdag : B.dag.dag = disconnectedMoralCounterexample := rfl
  have hacyc : B.dag.dag.moralGraph.IsAcyclic :=
    hdag ▸ isAcyclic_moralGraph_disconnectedMoralCounterexample
  exact ⟨hdag ▸ nonempty_arcSet_disconnectedMoralCounterexample,
    B.isEdgeFaithful_of_moralGraph_isAcyclic hacyc,
    B.satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic hacyc,
    B.isTriangleFaithful_of_moralGraph_isAcyclic hacyc,
    B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic hacyc,
    hacyc, hdag ▸ not_connected_moralGraph_disconnectedMoralCounterexample,
    hdag ▸ not_isTree_moralGraph_disconnectedMoralCounterexample⟩

/-- Complete transitive weighted DAG on `Fin 6` (`i → j` iff `i < j`) equipped with the rational
Paley Cholesky arc weights `paleyDagWeightSix`. -/
@[expose]
def paleyCompleteFinSix : WeightedDAG (Fin 6) where
  dag := ⟨fun i j ↦ i < j⟩
  is_acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩
  weight := paleyDagWeightSix
  weight_ne_zero_iff := paleyDagWeightSix_ne_zero_iff
/-- Definitional unfolding of `WeightedDAG.paleyCompleteFinSix`. -/
lemma paleyCompleteFinSix_def : paleyCompleteFinSix.weight = paleyDagWeightSix := rfl

/-- Canonical Gaussian linear Bayesian network on `Fin 6` built from `paleyCompleteFinSix` and
error variances `paleyErrVarSix`, refuting the unrepaired eigenvalue-symmetry converse even
on connected moral graphs. -/
@[expose]
def paleyCounterexampleBN :
    LinearBayesianNetwork (Fin 6 → ℝ)
      (gaussianNoiseMeasure paleyErrVarSix paleyErrVarSix_pos) (Fin 6) :=
  paleyCompleteFinSix.gaussianLinearBN paleyErrVarSix paleyErrVarSix_pos
/-- Definitional unfolding of `WeightedDAG.paleyCounterexampleBN`. -/
lemma paleyCounterexampleBN_def :
    paleyCounterexampleBN =
      paleyCompleteFinSix.gaussianLinearBN paleyErrVarSix paleyErrVarSix_pos := rfl

/-- Precision matrix identity for `paleyCounterexampleBN`: $\Sigma^{-1} = I - \frac{1}{3} S$. -/
theorem paleyCounterexampleBN_inv_covMatrix :
    paleyCounterexampleBN.covMatrix⁻¹ = 1 - (1 / 3 : ℝ) • paleyConferenceSix := by
  rw [paleyCounterexampleBN.inv_covMatrix_eq]
  have hadj : paleyCounterexampleBN.dag.adjMatrix = Matrix.of paleyDagWeightSix := rfl
  have hdiag : Matrix.diagonal (fun v ↦ (paleyCounterexampleBN.errStdDev v ^ 2)⁻¹) =
      Matrix.diagonal (fun k ↦ (paleyErrVarSix k)⁻¹) := by
    congr 1; ext k
    rw [paleyCounterexampleBN.sq_errStdDev, paleyCounterexampleBN_def,
      gaussianLinearBN_variance_err]
  have htr : (1 : Matrix (Fin 6) (Fin 6) ℝ) - (Matrix.of paleyDagWeightSix)ᵀ =
      (1 - Matrix.of paleyDagWeightSix)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [hadj, hdiag, htr]
  exact one_sub_paleyDagWeightSix_mul_diagonal_inv_mul_transpose
/-- Kirchhoff Laplacian identity for `paleyCounterexampleBN`: $K(G_{ST}) = I - \frac{1}{3} S$. -/
theorem paleyCounterexampleBN_kirchhoffLaplacian :
    paleyCounterexampleBN.structuralHypergraph.kirchhoffLaplacian =
      1 - (1 / 3 : ℝ) • paleyConferenceSix := by
  rw [← paleyCounterexampleBN.inv_covMatrix_eq_kirchhoffLaplacian,
    paleyCounterexampleBN_inv_covMatrix]
/-- Every vertex of `paleyCounterexampleBN.structuralHypergraph` has unit magnitude `mag i = 1`. -/
theorem paleyCounterexampleBN_mag (i : Fin 6) :
    paleyCounterexampleBN.structuralHypergraph.mag i = 1 := by
  rw [← IncidenceWeightedHypergraph.kirchhoffLaplacian_diag,
    paleyCounterexampleBN_kirchhoffLaplacian]; simp
/-- Normalized adjacency matrix identity for `paleyCounterexampleBN`:
$C(G_{ST}) = \frac{1}{3} S$. -/
theorem paleyCounterexampleBN_normAdjMatrix :
    paleyCounterexampleBN.structuralHypergraph.normAdjMatrix =
      (1 / 3 : ℝ) • paleyConferenceSix := by
  have hinv_mat : paleyCounterexampleBN.structuralHypergraph.invSqrtMagMatrix = 1 := by
    rw [IncidenceWeightedHypergraph.invSqrtMagMatrix_def, ← Matrix.diagonal_one]
    congr 1; ext i; rw [IncidenceWeightedHypergraph.invSqrtMag_def, paleyCounterexampleBN_mag]
    norm_num
  have hlap : paleyCounterexampleBN.structuralHypergraph.normLaplacian =
      1 - (1 / 3 : ℝ) • paleyConferenceSix := by
    rw [IncidenceWeightedHypergraph.normLaplacian_def, hinv_mat, Matrix.one_mul, Matrix.mul_one,
      paleyCounterexampleBN_kirchhoffLaplacian]
  rw [paleyCounterexampleBN.structuralHypergraph.normLaplacian_eq_one_sub_normAdjMatrix
    paleyCounterexampleBN.structuralHypergraph_mag_pos] at hlap
  exact sub_right_inj.mp hlap
/-- Normalized precision matrix identity for `paleyCounterexampleBN`:
$\Omega = I - \frac{1}{3} S$. -/
theorem paleyCounterexampleBN_normInvCovMatrix :
    paleyCounterexampleBN.normInvCovMatrix = 1 - (1 / 3 : ℝ) • paleyConferenceSix := by
  rw [paleyCounterexampleBN.normInvCovMatrix_eq_one_sub_normAdjMatrix,
    paleyCounterexampleBN_normAdjMatrix]
/-- `paleyCounterexampleBN` satisfies edge faithfulness (`IsEdgeFaithful`). -/
theorem paleyCounterexampleBN_isEdgeFaithful : paleyCounterexampleBN.IsEdgeFaithful := by
  rw [LinearBayesianNetwork.isEdgeFaithful_iff]
  intro i j hij hsum; exfalso
  rw [← IncidenceWeightedHypergraph.kirchhoffLaplacian_apply,
    paleyCounterexampleBN_kirchhoffLaplacian] at hsum
  simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
    zero_sub, neg_eq_zero, mul_eq_zero] at hsum
  rcases hsum with h13 | hS
  · norm_num at h13
  · exact paleyConferenceSix_ne_zero_of_ne hij hS
/-- `paleyCounterexampleBN` satisfies `SatisfiesOddTraceZeroDiag`. -/
theorem paleyCounterexampleBN_satisfiesOddTraceZeroDiag :
    paleyCounterexampleBN.SatisfiesOddTraceZeroDiag := by
  rw [LinearBayesianNetwork.satisfiesOddTraceZeroDiag_iff, paleyCounterexampleBN_normAdjMatrix]
  exact fun _ hs _ i ↦ smul_paleyConferenceSix_pow_diag_eq_zero_of_odd hs i
/-- The ordered spectrum of `paleyCounterexampleBN.normInvCovMatrix` is additively symmetric about
`1` with multiplicity (`1 + √5 / 3` three times and `1 - √5 / 3` three times). -/
theorem paleyCounterexampleBN_isSpectrumSymmetricAbout_one :
    IsSpectrumSymmetricAbout paleyCounterexampleBN.isHermitian_normInvCovMatrix 1 := by
  rw [paleyCounterexampleBN.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff,
    isSpectrumSymmetricAbout_iff]
  intro k
  rw [isHermitian_eigenvalues₀_congr_eq paleyCounterexampleBN_normAdjMatrix
      paleyCounterexampleBN.structuralHypergraph.isHermitian_normAdjMatrix
      isHermitian_third_smul_paleyConferenceSix k,
    isHermitian_eigenvalues₀_congr_eq paleyCounterexampleBN_normAdjMatrix
      paleyCounterexampleBN.structuralHypergraph.isHermitian_normAdjMatrix
      isHermitian_third_smul_paleyConferenceSix k.rev]
  exact isSpectrumSymmetricAbout_iff.mp
    isSpectrumSymmetricAbout_zero_third_smul_paleyConferenceSix k
/-- Set-level eigenvalue symmetry about `1` of `paleyCounterexampleBN.normInvCovMatrix`. -/
theorem paleyCounterexampleBN_isSetEigenvalueSymmetricAbout_one :
    IsSetEigenvalueSymmetricAbout paleyCounterexampleBN.isHermitian_normInvCovMatrix 1 :=
  paleyCounterexampleBN_isSpectrumSymmetricAbout_one.isSetEigenvalueSymmetricAbout
/-- The moral graph of `paleyCounterexampleBN` is the complete graph `⊤` ($K_6$) on `Fin 6`. -/
theorem paleyCounterexampleBN_moralGraph_eq_top :
    paleyCounterexampleBN.dag.dag.moralGraph = ⊤ := by
  ext i j; simp only [Digraph.moralGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, ?_⟩⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact .inl hlt
  · exact (hij rfl).elim
  · exact .inr (.inl hgt)

/-- **Connected `Fin 6` Paley counterexample properties**: `paleyCounterexampleBN` has connected
complete moral graph $K_6$, satisfies `IsEdgeFaithful`, `SatisfiesOddTraceZeroDiag`,
`IsSpectrumSymmetricAbout 1`, and `IsSetEigenvalueSymmetricAbout 1`, yet fails `IsBipartite`,
`IsAcyclic`, `IsTree`, and `IsTriangleFaithful`. -/
theorem paleyCounterexampleBN_properties :
    let B := paleyCounterexampleBN
    B.dag.dag.moralGraph = ⊤ ∧ B.dag.dag.moralGraph.Connected ∧
      B.IsEdgeFaithful ∧ B.SatisfiesOddTraceZeroDiag ∧
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 ∧
      IsSetEigenvalueSymmetricAbout B.isHermitian_normInvCovMatrix 1 ∧
      ¬ B.dag.dag.moralGraph.IsBipartite ∧ ¬ B.dag.dag.moralGraph.IsAcyclic ∧
      ¬ B.dag.dag.moralGraph.IsTree ∧ ¬ B.IsTriangleFaithful := by
  have htop := paleyCounterexampleBN_moralGraph_eq_top
  have hconn : paleyCounterexampleBN.dag.dag.moralGraph.Connected := by
    rw [htop]; refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 6, (⊤ : SimpleGraph (Fin 6)).Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [Ne.symm hx])
    exact (h0 u).symm.trans (h0 v)
  have hnot_bip : ¬ paleyCounterexampleBN.dag.dag.moralGraph.IsBipartite := by
    rw [htop]; rintro ⟨col⟩
    have h01 : col 0 ≠ col 1 := col.valid (by simp)
    have h12 : col 1 ≠ col 2 := col.valid (by simp)
    have h02 : col 0 ≠ col 2 := col.valid (by simp)
    omega
  have hnot_acyc : ¬ paleyCounterexampleBN.dag.dag.moralGraph.IsAcyclic :=
    fun h ↦ hnot_bip h.isBipartite
  have hnot_tri : ¬ paleyCounterexampleBN.IsTriangleFaithful := by
    rw [LinearBayesianNetwork.isTriangleFaithful_iff, paleyCounterexampleBN_normAdjMatrix]
    intro htri
    have h0 := htri (smul_paleyConferenceSix_pow_diag_eq_zero_of_odd ⟨1, rfl⟩) 0 1 2
    norm_num [paleyConferenceSix_apply] at h0
    revert h0; decide
  exact ⟨htop, hconn, paleyCounterexampleBN_isEdgeFaithful,
    paleyCounterexampleBN_satisfiesOddTraceZeroDiag,
    paleyCounterexampleBN_isSpectrumSymmetricAbout_one,
    paleyCounterexampleBN_isSetEigenvalueSymmetricAbout_one,
    hnot_bip, hnot_acyc, fun h ↦ hnot_acyc h.isAcyclic, hnot_tri⟩

end Counterexamples
end WeightedDAG

namespace LinearBayesianNetwork
section ConverseCounterexamples

/-- **Disproof of literal `IsTree` converse on `Fin 3`**: there exists a Gaussian linear Bayesian
network on `Fin 3` satisfying `IsEdgeFaithful`, `SatisfiesOddTraceZeroDiag`, and
`IsSpectrumSymmetricAbout 1` whose moral graph is a disconnected forest and not a tree. -/
theorem not_forall_moralGraph_isTree_of_isSpectrumSymmetricAbout_one :
    ¬ ∀ B : LinearBayesianNetwork (Fin 3 → ℝ)
          (WeightedDAG.gaussianNoiseMeasure (fun _ ↦ 1) fun _ ↦ one_pos) (Fin 3),
        B.IsEdgeFaithful → B.SatisfiesOddTraceZeroDiag →
          IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 →
          B.dag.dag.moralGraph.IsTree := fun hall ↦ by
  obtain ⟨_, hedge, hodd, _, hsym, _, _, hnot_tree⟩ :=
    WeightedDAG.disconnectedForestCounterexampleBN_properties
  exact hnot_tree (hall WeightedDAG.disconnectedForestCounterexampleBN hedge hodd hsym)

/-- **Disproof of moral-forest (`IsAcyclic`) converse on `Fin 6` under `IsEdgeFaithful` and
`SatisfiesOddTraceZeroDiag` alone**: there exists a Gaussian network on `Fin 6` satisfying both
properties and `IsSpectrumSymmetricAbout 1` whose moral graph is not acyclic. -/
theorem not_forall_moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one :
    ¬ ∀ B : LinearBayesianNetwork (Fin 6 → ℝ)
          (WeightedDAG.gaussianNoiseMeasure paleyErrVarSix paleyErrVarSix_pos) (Fin 6),
        B.IsEdgeFaithful → B.SatisfiesOddTraceZeroDiag →
          IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 →
          B.dag.dag.moralGraph.IsAcyclic := fun hall ↦ by
  obtain ⟨_, _, hedge, hodd, hsym, _, _, hnot_acyc, _, _⟩ :=
    WeightedDAG.paleyCounterexampleBN_properties
  exact hnot_acyc (hall WeightedDAG.paleyCounterexampleBN hedge hodd hsym)

/-- **Disproof of connected moral-tree (`IsTree`) converse on `Fin 6` under `IsEdgeFaithful` and
`SatisfiesOddTraceZeroDiag` alone**: even with `B.dag.dag.moralGraph.Connected` and
`IsSpectrumSymmetricAbout 1`, `B.dag.dag.moralGraph.IsTree` need not hold. -/
theorem not_forall_connected_moralGraph_isTree_of_isSpectrumSymmetricAbout_one :
    ¬ ∀ B : LinearBayesianNetwork (Fin 6 → ℝ)
          (WeightedDAG.gaussianNoiseMeasure paleyErrVarSix paleyErrVarSix_pos) (Fin 6),
        B.dag.dag.moralGraph.Connected → B.IsEdgeFaithful → B.SatisfiesOddTraceZeroDiag →
          IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 →
          B.dag.dag.moralGraph.IsTree := fun hall ↦ by
  obtain ⟨_, hconn, hedge, hodd, hsym, _, _, _, hnot_tree, _⟩ :=
    WeightedDAG.paleyCounterexampleBN_properties
  exact hnot_tree (hall WeightedDAG.paleyCounterexampleBN hconn hedge hodd hsym)

end ConverseCounterexamples

/-! ### 5. Sharp Repaired Converses and Full Spectral Symmetry Characterizations -/

section RepairedSpectralSymmetry
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Repaired converse for arbitrary finite `V` (forest form)**: under `B.IsEdgeFaithful`,
`B.SatisfiesOddTraceZeroDiag`, and `B.IsTriangleFaithful`, if the ordered spectrum of
`B.normInvCovMatrix` is additively symmetric about `1`, then `B.dag.dag.moralGraph` is acyclic. -/
theorem moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one {B : LinearBayesianNetwork Ω₀ μ V}
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) (hTri : B.IsTriangleFaithful)
    (hSym : IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1) :
    B.dag.dag.moralGraph.IsAcyclic := by
  classical
  have hSym0 := B.isSpectrumSymmetricAbout_one_normInvCovMatrix_iff.mp hSym
  have htri0 := hTri (hOdd 3 ⟨1, rfl⟩ (hSym0.trace_pow_eq_zero_of_odd ⟨1, rfl⟩))
  rw [(moralGraph_isAcyclic_iff_inNeighborSet_subsingleton B.dag.is_acyclic)]
  intro k u₁ hu₁ u₂ hu₂; by_contra hne
  have hm₁₂ : B.dag.dag.moralGraph.Adj u₁ u₂ := ⟨hne, .inr (.inr ⟨k, hu₁, hu₂⟩)⟩
  have hm₂k : B.dag.dag.moralGraph.Adj u₂ k :=
    ⟨B.dag.is_acyclic.isLoopless.ne_of_adj hu₂, .inl hu₂⟩
  have hmk₁ : B.dag.dag.moralGraph.Adj k u₁ :=
    ⟨(B.dag.is_acyclic.isLoopless.ne_of_adj hu₁).symm, .inr (.inl hu₁)⟩
  have hne_of_adj : ∀ {x y : V}, B.dag.dag.moralGraph.Adj x y →
      B.structuralHypergraph.normAdjMatrix x y ≠ 0 := fun {x y} hxy hc0 ↦ by
    have hadj0 := (hEdge.normAdjMatrix_eq_zero_iff_moralGraph_adjMatrix_eq_zero x y).mp hc0
    have hadj1 := (moralGraph_adjMatrix_eq_one_iff_mem_markovBoundary B.dag.dag x y).mpr
      (mem_markovBoundary_iff_moralGraph_adj.mpr hxy)
    exact one_ne_zero (hadj1.symm.trans hadj0)
  exact mul_ne_zero (mul_ne_zero (hne_of_adj hm₁₂) (hne_of_adj hm₂k)) (hne_of_adj hmk₁)
    (htri0 u₁ u₂ k)
/-- **Full spectral symmetry characterization of moral forests**: under `B.IsEdgeFaithful`,
`B.SatisfiesOddTraceZeroDiag`, and `B.IsTriangleFaithful`, `B.dag.dag.moralGraph` is acyclic if and
only if `IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1`. -/
theorem moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one {B : LinearBayesianNetwork Ω₀ μ V}
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) (hTri : B.IsTriangleFaithful) :
    B.dag.dag.moralGraph.IsAcyclic ↔
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  ⟨B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic,
    moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one hEdge hOdd hTri⟩
/-- **Repaired converse for connected moral graphs**: when `B.dag.dag.moralGraph` is connected and
`B.IsEdgeFaithful`, `B.SatisfiesOddTraceZeroDiag`, and `B.IsTriangleFaithful` hold, additive
symmetry of `B.normInvCovMatrix` about `1` implies `B.dag.dag.moralGraph.IsTree`. -/
theorem moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected
    {B : LinearBayesianNetwork Ω₀ μ V} (hconn : B.dag.dag.moralGraph.Connected)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) (hTri : B.IsTriangleFaithful)
    (hSym : IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1) :
    B.dag.dag.moralGraph.IsTree :=
  ⟨hconn, moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one hEdge hOdd hTri hSym⟩
/-- **Full spectral symmetry characterization of connected moral trees**: when
`B.dag.dag.moralGraph` is connected and `B.IsEdgeFaithful`, `B.SatisfiesOddTraceZeroDiag`, and
`B.IsTriangleFaithful` hold, `B.dag.dag.moralGraph` is a tree if and only if
`IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1`. -/
theorem moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected
    {B : LinearBayesianNetwork Ω₀ μ V} (hconn : B.dag.dag.moralGraph.Connected)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) (hTri : B.IsTriangleFaithful) :
    B.dag.dag.moralGraph.IsTree ↔
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  ⟨B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree,
    moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected hconn hEdge hOdd hTri⟩

/-- **Small-network converse (`Fintype.card V ≤ 4`, zero extra faithfulness assumptions)**: on at
most `4` vertices, `B.IsEdgeFaithful`, `B.SatisfiesOddTraceZeroDiag`, and
`IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1` imply `B.dag.dag.moralGraph.IsAcyclic`.
-/
theorem moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one_of_card_le_four
    {B : LinearBayesianNetwork Ω₀ μ V} (hcard : Fintype.card V ≤ 4)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag)
    (hSym : IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1) :
    B.dag.dag.moralGraph.IsAcyclic :=
  moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one hEdge hOdd
    (B.isTriangleFaithful_of_card_le_four hcard) hSym
/-- **Small-network moral-forest characterization (`Fintype.card V ≤ 4`)**: on at most `4` vertices,
under `B.IsEdgeFaithful` and `B.SatisfiesOddTraceZeroDiag` alone, `B.dag.dag.moralGraph` is acyclic
if and only if `IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1`. -/
theorem moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one_of_card_le_four
    {B : LinearBayesianNetwork Ω₀ μ V} (hcard : Fintype.card V ≤ 4)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) :
    B.dag.dag.moralGraph.IsAcyclic ↔
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one hEdge hOdd
    (B.isTriangleFaithful_of_card_le_four hcard)
/-- **Small-network connected moral-tree converse (`Fintype.card V ≤ 4`)**: on at most `4` vertices
with connected moral graph, `B.IsEdgeFaithful`, `B.SatisfiesOddTraceZeroDiag`, and
`IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1` imply `B.dag.dag.moralGraph.IsTree`. -/
theorem moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four
    {B : LinearBayesianNetwork Ω₀ μ V} (hcard : Fintype.card V ≤ 4)
    (hconn : B.dag.dag.moralGraph.Connected)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag)
    (hSym : IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1) :
    B.dag.dag.moralGraph.IsTree :=
  moralGraph_isTree_of_isSpectrumSymmetricAbout_one_of_connected hconn hEdge hOdd
    (B.isTriangleFaithful_of_card_le_four hcard) hSym
/-- **Small-network connected moral-tree characterization (`Fintype.card V ≤ 4`)**: on at most `4`
vertices with connected moral graph, under `B.IsEdgeFaithful` and `B.SatisfiesOddTraceZeroDiag`
alone, `B.dag.dag.moralGraph` is a tree if and only if
`IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1`. -/
theorem moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four
    {B : LinearBayesianNetwork Ω₀ μ V} (hcard : Fintype.card V ≤ 4)
    (hconn : B.dag.dag.moralGraph.Connected)
    (hEdge : B.IsEdgeFaithful) (hOdd : B.SatisfiesOddTraceZeroDiag) :
    B.dag.dag.moralGraph.IsTree ↔
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 :=
  moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected hconn hEdge hOdd
    (B.isTriangleFaithful_of_card_le_four hcard)

end RepairedSpectralSymmetry
end LinearBayesianNetwork

section AlmostSureSpectralCharacterization
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Almost-sure spectral symmetry characterization for arbitrary finite `V`**: for any acyclic
digraph `D` with mutually independent atomless random arc weights `β` and any family `B` of linear
Bayesian networks matching `β` almost surely on `D.Adj` with independent error standard deviations,
almost surely `(B ω).dag.dag = D` and `(B ω).dag.dag.moralGraph.IsAcyclic` holds if and only if
`IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1` (with zero extra assumptions). -/
theorem ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    {Ω_obs : Ω_param → Type*} [∀ ω, MeasurableSpace (Ω_obs ω)]
    {μ_obs : (ω : Ω_param) → Measure (Ω_obs ω)}
    (B : (ω : Ω_param) → LinearBayesianNetwork (Ω_obs ω) (μ_obs ω) V)
    (hB_weight : ∀ᵐ ω ∂ℙ_param, ∀ u v : V, (B ω).dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ β ⟨(u, v), h⟩ ω) (fun _ ↦ 0))
    (hσ_meas : AEMeasurable (fun ω ↦ (B ω).errStdDev) ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) (fun ω ↦ (B ω).errStdDev) ℙ_param) :
    ∀ᵐ ω ∂ℙ_param, (B ω).dag.dag = D ∧
      ((B ω).dag.dag.moralGraph.IsAcyclic ↔
        IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1) := by
  have hae_ne : ∀ᵐ ω ∂ℙ_param, ∀ e, β e ω ≠ 0 := ae_forall_arcWeight_ne_zero ℙ_param hβ_meas
  by_cases hacyc : D.moralGraph.IsAcyclic
  · filter_upwards [hB_weight, hae_ne] with ω hw hne
    have hdag : (B ω).dag.dag = D := (B ω).dag_eq_of_weight_eq_of_forall_ne_zero hw hne
    exact ⟨hdag,
      ⟨(B ω).isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic,
        fun _ ↦ hdag ▸ hacyc⟩⟩
  · have hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < (B ω).errStdDev v :=
      Filter.Eventually.of_forall fun ω ↦ (B ω).errStdDev_pos
    have hae_tr := ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic hD hacyc ℙ_param
      hβ_indep hβ_meas hσ_meas hindep hσ_pos
    filter_upwards [hB_weight, hae_ne, hae_tr] with ω hw hne htr_ne
    have hst : (B ω).structuralHypergraph = arcWeightHypergraph D (β · ω) (B ω).errStdDev :=
      (B ω).structuralHypergraph_eq_arcWeightHypergraph_of_weight_eq hw
    refine ⟨(B ω).dag_eq_of_weight_eq_of_forall_ne_zero hw hne,
      ⟨(B ω).isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic,
        fun hsym ↦ False.elim ?_⟩⟩
    have hsym0 := (B ω).isSpectrumSymmetricAbout_one_normInvCovMatrix_iff.mp hsym
    have htr0 : ((B ω).structuralHypergraph.normAdjMatrix ^ 3).trace = 0 :=
      hsym0.trace_pow_eq_zero_of_odd ⟨1, rfl⟩
    rw [hst] at htr0; exact htr_ne 3 ⟨1, rfl⟩ (by decide) htr0

/-- **Almost-sure connected moral-tree spectral characterization**: when `D.moralGraph` is
connected, under mutually independent atomless random arc weights `β` and independent error standard
deviations, almost surely `(B ω).dag.dag = D` and `(B ω).dag.dag.moralGraph.IsTree` holds if and
only if `IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1`. -/
theorem ae_moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.moralGraph.Connected)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    {Ω_obs : Ω_param → Type*} [∀ ω, MeasurableSpace (Ω_obs ω)]
    {μ_obs : (ω : Ω_param) → Measure (Ω_obs ω)}
    (B : (ω : Ω_param) → LinearBayesianNetwork (Ω_obs ω) (μ_obs ω) V)
    (hB_weight : ∀ᵐ ω ∂ℙ_param, ∀ u v : V, (B ω).dag.weight u v =
      @dite ℝ (D.Adj u v) (Classical.propDecidable _) (fun h ↦ β ⟨(u, v), h⟩ ω) (fun _ ↦ 0))
    (hσ_meas : AEMeasurable (fun ω ↦ (B ω).errStdDev) ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) (fun ω ↦ (B ω).errStdDev) ℙ_param) :
    ∀ᵐ ω ∂ℙ_param, (B ω).dag.dag = D ∧
      ((B ω).dag.dag.moralGraph.IsTree ↔
        IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1) := by
  filter_upwards [ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one hD ℙ_param hβ_indep
    hβ_meas B hB_weight hσ_meas hindep] with ω ⟨hdag, hiff⟩
  refine ⟨hdag, ?_⟩; rw [SimpleGraph.isTree_iff, and_iff_right (hdag ▸ hconn), hiff]

/-- Canonical Gaussian specialization of
`ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`. -/
theorem ae_gaussianLinearBN_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one
    {D : Digraph V} (hD : D.IsAcyclic)
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param] {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    (σSq : V → ℝ) (hσSq : ∀ v : V, 0 < σSq v) :
    let B := fun ω ↦ (weightedDAGOfArcWeights hD (β · ω)).gaussianLinearBN σSq hσSq
    ∀ᵐ ω ∂ℙ_param, (B ω).dag.dag = D ∧
      ((B ω).dag.dag.moralGraph.IsAcyclic ↔
        IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1) := by
  let B := fun ω ↦ (weightedDAGOfArcWeights hD (β · ω)).gaussianLinearBN σSq hσSq
  have hσ_eq : (fun ω ↦ (B ω).errStdDev) = fun _ v ↦ Real.sqrt (σSq v) :=
    funext₂ fun ω v ↦ WeightedDAG.gaussianLinearBN_errStdDev _ σSq hσSq v
  exact ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one hD ℙ_param hβ_indep hβ_meas B
    (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
    (hσ_eq ▸ aemeasurable_const) (hσ_eq ▸ indepFun_const_right _ _)

end AlmostSureSpectralCharacterization

/-! ### 6. Joint Intended-Domain Non-Vacuity Witnesses -/

namespace WeightedDAG
section JointWitness

/-- Non-uniform strictly positive error variances `![1, 2, 1 / 2]` on `Fin 3` for the joint
intended-domain witness on `weightedPathFinThree`. -/
@[expose]
def weightedPathFinThreeErrVar : Fin 3 → ℝ := ![1, 2, 1 / 2]
/-- Definitional unfolding of `WeightedDAG.weightedPathFinThreeErrVar`. -/
lemma weightedPathFinThreeErrVar_def : weightedPathFinThreeErrVar = ![1, 2, 1 / 2] := rfl
/-- Strict positivity of `WeightedDAG.weightedPathFinThreeErrVar` at every vertex of `Fin 3`. -/
theorem weightedPathFinThreeErrVar_pos (v : Fin 3) : 0 < weightedPathFinThreeErrVar v := by
  fin_cases v <;> norm_num [weightedPathFinThreeErrVar]

/-- **Joint intended-domain non-vacuity witness**: on the connected three-vertex Gaussian network
`weightedPathFinThree.gaussianLinearBN ![1, 2, 1 / 2] ...` (with signed arc weights `2` and `-3` and
non-uniform error variances `1, 2, 1 / 2` along `0 → 1 → 2`), all hypotheses and conclusions of the
structural-hypergraph, largest-eigenvalue, faithfulness, and eigenvalue-symmetry theorems hold
simultaneously. -/
theorem weightedPathFinThree_joint_main_theorems_witness :
    let B := weightedPathFinThree.gaussianLinearBN
      weightedPathFinThreeErrVar weightedPathFinThreeErrVar_pos
    B.dag.dag.arcSet.Nonempty ∧ B.dag.adjMatrix ≠ 0 ∧
      B.dag.dag.moralGraph.Connected ∧ B.dag.dag.moralGraph.IsTree ∧
      B.IsEdgeFaithful ∧ B.SatisfiesOddTraceZeroDiag ∧ B.IsTriangleFaithful ∧
      B.covMatrix⁻¹ = B.structuralHypergraph.kirchhoffLaplacian ∧
      B.normInvCovMatrix = B.structuralHypergraph.normLaplacian ∧
      B.isHermitian_normInvCovMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 ∧
      IsSpectrumSymmetricAbout B.isHermitian_normInvCovMatrix 1 := by
  let B := weightedPathFinThree.gaussianLinearBN
    weightedPathFinThreeErrVar weightedPathFinThreeErrVar_pos
  obtain ⟨harc, _, hconn, htree, _, hne_adj, _⟩ :=
    moralGraph_weightedPathFinThree_isTree_and_isBipartite
  have htreeB : B.dag.dag.moralGraph.IsTree := by simpa only [B, gaussianLinearBN_dag] using htree
  exact ⟨by simpa only [B, gaussianLinearBN_dag] using harc,
    by simpa only [B, gaussianLinearBN_dag] using hne_adj,
    by simpa only [B, gaussianLinearBN_dag] using hconn, htreeB,
    B.isEdgeFaithful_of_moralGraph_isAcyclic htreeB.isAcyclic,
    B.satisfiesOddTraceZeroDiag_of_moralGraph_isAcyclic htreeB.isAcyclic,
    B.isTriangleFaithful_of_moralGraph_isAcyclic htreeB.isAcyclic,
    B.inv_covMatrix_eq_kirchhoffLaplacian, B.normInvCovMatrix_eq_normLaplacian,
    B.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree htreeB,
    B.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree htreeB⟩

end JointWitness
end WeightedDAG

section RandomColliderWitness

open Digraph

/-- Local decidable arc relation for `colliderDigraphFinThree`. -/
local instance instDecidableRelColliderDigraphFinThreeAdj :
    DecidableRel colliderDigraphFinThree.Adj := fun u v ↦
  decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)) (colliderDigraphFinThree_adj u v).symm

/-- **Probabilistic intended-domain witness on the `Fin 3` collider (`0 → 1 ← 2`)**: under
independent standard Gaussian arc weights `Measure.pi (fun _ ↦ gaussianReal 0 1)` on the arcs of
`colliderDigraphFinThree` and unit error variances, almost surely `(B ω).dag.dag =
colliderDigraphFinThree`, `(B ω).IsEdgeFaithful` and `(B ω).SatisfiesOddTraceZeroDiag` hold, and
`¬ IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1`. -/
theorem colliderDigraphFinThree_randomGaussianArcWeights_witness :
    let E_arc := {uv : Fin 3 × Fin 3 // colliderDigraphFinThree.Adj uv.1 uv.2}
    let ℙ_param : Measure (E_arc → ℝ) := Measure.pi fun _ : E_arc ↦ gaussianReal 0 1
    let B := fun ω : E_arc → ℝ ↦
      (weightedDAGOfArcWeights isAcyclic_colliderDigraphFinThree ω).gaussianLinearBN
        (fun _ ↦ 1) (fun _ ↦ one_pos)
    ∀ᵐ ω ∂ℙ_param, (B ω).dag.dag = colliderDigraphFinThree ∧
      (B ω).IsEdgeFaithful ∧ (B ω).SatisfiesOddTraceZeroDiag ∧
      ¬ IsSpectrumSymmetricAbout (B ω).isHermitian_normInvCovMatrix 1 := by
  let E_arc := {uv : Fin 3 × Fin 3 // colliderDigraphFinThree.Adj uv.1 uv.2}
  let ℙ_param : Measure (E_arc → ℝ) := Measure.pi fun _ : E_arc ↦ gaussianReal 0 1
  let β : E_arc → (E_arc → ℝ) → ℝ := fun e ω ↦ ω e
  have hβ_indep : iIndepFun β ℙ_param :=
    iIndepFun_pi (μ := fun _ : E_arc ↦ gaussianReal 0 1)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hβ_meas : ∀ e : E_arc, AEMeasurable (β e) ℙ_param :=
    fun e ↦ (measurable_pi_apply e).aemeasurable
  have : ∀ e : E_arc, NullSingletonClass (ℙ_param.map (β e)) := fun e ↦ by
    rw [(measurePreserving_eval (fun _ : E_arc ↦ gaussianReal 0 1) e).map_eq]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have hD := isAcyclic_colliderDigraphFinThree
  have hae1 := ae_gaussianLinearBN_isEdgeFaithful_and_satisfiesOddTraceZeroDiag hD
    ℙ_param (β := β) hβ_indep hβ_meas (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hae2 := ae_gaussianLinearBN_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one hD
    ℙ_param (β := β) hβ_indep hβ_meas (fun _ ↦ 1) (fun _ ↦ one_pos)
  filter_upwards [hae1, hae2] with ω ⟨hdag, hedge, hodd⟩ ⟨_, hiff⟩
  refine ⟨hdag, hedge, hodd, fun hsym ↦ ?_⟩
  have hacyc_ω := hiff.mpr hsym
  rw [hdag] at hacyc_ω
  exact not_isBipartite_moralGraph_colliderDigraphFinThree.2 hacyc_ω

end RandomColliderWitness

end Papers.arxiv_2210_07962

end

end
