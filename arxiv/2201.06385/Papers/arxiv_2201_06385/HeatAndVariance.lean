/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2201_06385.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Average Resistance Distance, Heat Diffusion, and Variance (`arXiv:2201.06385v3`)

Formalization of Section 3.2 (average resistance distance characterization, heat-diffusion limits,
and variance growth), the `Q Ω` matrix identity, the Steinerberger equilibrium relation, and all
of Appendix B (alternative distance, equilibrium, Fiedler hyperacute simplex, variational, and
heat-diffusion characterizations of node and link resistance curvature) from Devriendt & Lambiotte,
*Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`).

## Main declarations

- **Matrix & variance definitions and `Q Ω` identity**:
  `Papers.arxiv_2201_06385.IsGraphDistribution`,
  `Papers.arxiv_2201_06385.resistanceMatrix`, `Papers.arxiv_2201_06385.nodeCurvatureVec`,
  `Papers.arxiv_2201_06385.distributionVariance`, `Papers.arxiv_2201_06385.sigmaSq`,
  `Papers.arxiv_2201_06385.laplacianMatrix_mul_resistanceMatrix`,
  `Papers.arxiv_2201_06385.resistanceMatrix_mul_laplacianMatrix`.
- **Distance characterizations (Appendix B.1)**:
  `Papers.arxiv_2201_06385.nodeCurvature_eq_half_laplacianMatrix_mul_resistanceMatrix_diag`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_distance_diff`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_half_sub_neighbor_pair`,
  `Papers.arxiv_2201_06385.sigmaSq_eq_eighth_sum_sq`,
  `Papers.arxiv_2201_06385.sigmaSq_eq_quarter_sum_sym2_sq`.
- **Equilibrium, Bapat's inverse & Steinerberger relation (Appendix B.2 & §4.2)**:
  `Papers.arxiv_2201_06385.laplacianMatrix_mulVec_resistanceMatrix_mulVec_nodeCurvatureVec`,
  `Papers.arxiv_2201_06385.resistanceMatrix_mulVec_nodeCurvatureVec`,
  `Papers.arxiv_2201_06385.sigmaSq_pos`,
  `Papers.arxiv_2201_06385.resistanceMatrix_mul_bapatInv`,
  `Papers.arxiv_2201_06385.isUnit_resistanceMatrix`,
  `Papers.arxiv_2201_06385.resistanceMatrix_inv_eq_bapat`,
  `Papers.arxiv_2201_06385.sigmaSq_eq_inv_two_mul_dotProduct_resistanceMatrix_inv`,
  `Papers.arxiv_2201_06385.nodeCurvatureVec_eq_inv_dotProduct_smul_resistanceMatrix_inv`,
`Papers.arxiv_2201_06385.eq_inv_two_mul_sigmaSq_smul_nodeCurvatureVec_of_resistanceMatrix_mulVec`.
- **Fiedler's hyperacute simplex & circumsphere (Appendix B.3)**:
  `Papers.arxiv_2201_06385.fiedlerEmbedding`,
  `Papers.arxiv_2201_06385.fiedlerLinearExtension`,
  `Papers.arxiv_2201_06385.fiedlerFacetNormal`,
  `Papers.arxiv_2201_06385.fiedlerEmbedding_mem_orthogonal_allOnes`,
  `Papers.arxiv_2201_06385.span_fiedlerEmbedding_eq_orthogonal_allOnes`,
  `Papers.arxiv_2201_06385.finrank_span_fiedlerEmbedding`,
  `Papers.arxiv_2201_06385.norm_fiedlerEmbedding_sub_sq`,
  `Papers.arxiv_2201_06385.affineIndependent_fiedlerEmbedding`,
  `Papers.arxiv_2201_06385.fiedlerFacetNormal_hyperacute_of_connected`,
  `Papers.arxiv_2201_06385.norm_fiedlerLinearExtension_nodeCurvatureVec_sub_sq`.
- **Variational characterization (Appendix B.4)**:
  `Papers.arxiv_2201_06385.distributionVariance_le_sigmaSq`,
  `Papers.arxiv_2201_06385.distributionVariance_eq_sigmaSq_iff`.
- **Average distance & heat-diffusion curvature limits (§3.2 & Appendix B.5)**:
  `Papers.arxiv_2201_06385.avgResistanceDist`,
  `Papers.arxiv_2201_06385.heatDiffusionDistribution`,
  `Papers.arxiv_2201_06385.isGraphDistribution_heatDiffusionDistribution`,
  `Papers.arxiv_2201_06385.tendsto_nodeCurvature_of_avgResistanceDist`,
  `Papers.arxiv_2201_06385.tendsto_nodeCurvature_of_distributionVariance`,
  `Papers.arxiv_2201_06385.tendsto_linkCurvature_of_avgResistanceDist`,
  `Papers.arxiv_2201_06385.tendsto_linkCurvature_of_adj`.
- **Intended-domain & errata witnesses**:
  `Papers.arxiv_2201_06385.exists_P3_curvature_and_errata_witness`,
  `Papers.arxiv_2201_06385.exists_weighted_triangle_heat_variance_witness`,
  `Papers.arxiv_2201_06385.exists_fin4_bridge_heat_variance_witness`.

## Source correspondence

`main_arXiv.tex`:
- §3.2 (`Average distance characterization`, L295–318): Equation (4),
  Proposition 1, and Equation (7).
- §4.2.3 (L417): Steinerberger relation `D w = u` vs `Ω p = 2 σ² u`.
- App. A.2 (Equation (19), L628–633): `Q Ω = -2 I + 2 p uᵀ`.
- App. B (`Alternative definitions for the resistance curvature`, §§B.1–B.5, L664–749): distance,
  equilibrium (Bapat's `Ω⁻¹`), Fiedler hyperacute simplex/circumsphere, variational max,
  heat-diffusion limits.

## Formalization Notes

Two typographical errata in `main_arXiv.tex` are disproved on `P_3`
in `Papers.arxiv_2201_06385.exists_P3_curvature_and_errata_witness` and proved in repaired
form:
1. Line 669 repeats Equation (19) as `Q Ω = -2 I + 2 u pᵀ` instead of `Q Ω = -2 I + 2 p uᵀ`
   (as at line 630). On `P_3`, `(Q Ω)₀₁ = 1 ≠ 0 = (-2 I + 2 u pᵀ)₀₁`.
2. Line 691 writes `σ² = (1 / 4) ∑_{j ~ i} c_{ij} (ω_{ix} - ω_{jx})²` with `i` fixed instead of
   summing over all links `(1 / 4) ∑_{e ∈ L} c_e (ω_{e₁ x} - ω_{e₂ x})²` (equivalently
   `(1 / 8) ∑_{i, j} c_{ij} (ω_{ix} - ω_{jx})²`). On `P_3` at `i = 0, x = 2`, `1 / 4 ≠ 1 / 2`.
-/

public section

namespace Papers.arxiv_2201_06385

open Filter Topology ElectricalNetwork
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Graph Distributions, Resistance Matrix, Variance, and `Q Ω` Identity -/

/-- A probability distribution on a finite node set `V`: a nonnegative vector `f : V → ℝ` with
unit sum `∑ i, f i = 1`. -/
def IsGraphDistribution {V : Type*} [Fintype V] (f : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ f i) ∧ ∑ i : V, f i = 1

theorem isGraphDistribution_def {V : Type*} [Fintype V] (f : V → ℝ) :
    IsGraphDistribution f ↔ (∀ i : V, 0 ≤ f i) ∧ ∑ i : V, f i = 1 := by
  unfold IsGraphDistribution; rfl

@[simp, grind =]
theorem isGraphDistribution_iff {V : Type*} [Fintype V] (f : V → ℝ) :
    IsGraphDistribution f ↔ (∀ i : V, 0 ≤ f i) ∧ ∑ i : V, f i = 1 := by
  unfold IsGraphDistribution; rfl

private lemma vecMulVec_mulVec_real {V : Type*} [Fintype V] (a b c : V → ℝ) :
    (Matrix.vecMulVec a b).mulVec c = (b ⬝ᵥ c) • a := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

private lemma dotProduct_single_one_left {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (v : V → ℝ) : Pi.single x (1 : ℝ) ⬝ᵥ v = v x := by simp [dotProduct, Pi.single_apply]

private lemma mulVec_single_one_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x i : V) : M.mulVec (Pi.single x (1 : ℝ)) i = M i x := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma vecMul_single_one_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x j : V) : Matrix.vecMul (Pi.single x (1 : ℝ)) M j = M x j := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

section CoreDefinitions

variable {V : Type*} [Fintype V]

/-- Pairwise effective resistance matrix `Ω` with entries `Ω i j = N.effectiveResistance i j`. -/
noncomputable def resistanceMatrix (N : ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ N.effectiveResistance i j

theorem resistanceMatrix_def (N : ResistorNetwork V) :
    resistanceMatrix N = Matrix.of fun i j ↦ N.effectiveResistance i j := by
  unfold resistanceMatrix; rfl

@[simp, grind =]
theorem resistanceMatrix_apply (N : ResistorNetwork V) (i j : V) :
    resistanceMatrix N i j = N.effectiveResistance i j := by rw [resistanceMatrix_def]; rfl

theorem resistanceMatrix_transpose (N : ResistorNetwork V) :
    (resistanceMatrix N)ᵀ = resistanceMatrix N := by
  ext i j; simp only [Matrix.transpose_apply, resistanceMatrix_apply, N.effectiveResistance_symm]

theorem isHermitian_resistanceMatrix (N : ResistorNetwork V) :
    (resistanceMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact resistanceMatrix_transpose N

theorem resistanceMatrix_diag (N : ResistorNetwork V) (i : V) : resistanceMatrix N i i = 0 := by
  rw [resistanceMatrix_apply, N.effectiveResistance_self]

private lemma dotProduct_resistanceMatrix_mulVec_comm (N : ResistorNetwork V) (a b : V → ℝ) :
    a ⬝ᵥ (resistanceMatrix N).mulVec b = b ⬝ᵥ (resistanceMatrix N).mulVec a := by
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, resistanceMatrix_transpose N,
    Matrix.dotProduct_mulVec]

/-- The node resistance curvature vector `p` with entries `p i = nodeCurvature N i`. -/
noncomputable def nodeCurvatureVec (N : ResistorNetwork V) : V → ℝ := fun i ↦ nodeCurvature N i

theorem nodeCurvatureVec_def (N : ResistorNetwork V) :
    nodeCurvatureVec N = nodeCurvature N := by
  unfold nodeCurvatureVec; rfl

@[simp, grind =]
theorem nodeCurvatureVec_apply (N : ResistorNetwork V) (i : V) :
    nodeCurvatureVec N i = nodeCurvature N i := by rw [nodeCurvatureVec_def]

private lemma dotProduct_ones_nodeCurvatureVec {N : ResistorNetwork V} (hconn : N.Connected) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ nodeCurvatureVec N = 1 := by
  simpa [dotProduct, nodeCurvatureVec_apply] using sum_nodeCurvature_of_connected hconn

/-- Graph variance `(1 / 2) * fᵀ Ω f` of a node function `f : V → ℝ`. -/
noncomputable def distributionVariance (N : ResistorNetwork V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f ⬝ᵥ (resistanceMatrix N).mulVec f)

theorem distributionVariance_def (N : ResistorNetwork V) (f : V → ℝ) :
    distributionVariance N f = (1 / 2 : ℝ) * (f ⬝ᵥ (resistanceMatrix N).mulVec f) := by
  unfold distributionVariance; rfl

/-- The resistance-curvature variance invariant `σ² = (1 / 2) * pᵀ Ω p`. -/
noncomputable def sigmaSq (N : ResistorNetwork V) : ℝ :=
  (1 / 2 : ℝ) * (nodeCurvatureVec N ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N))

theorem sigmaSq_def (N : ResistorNetwork V) : sigmaSq N =
    (1 / 2 : ℝ) * (nodeCurvatureVec N ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N)) := by
  unfold sigmaSq; rfl

theorem sigmaSq_eq_distributionVariance (N : ResistorNetwork V) :
    sigmaSq N = distributionVariance N (nodeCurvatureVec N) := by
  rw [sigmaSq_def, distributionVariance_def]

end CoreDefinitions

section QOmegaSection

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma resistanceMatrix_eq_vecMulVec_sub {N : ResistorNetwork V} (hconn : N.Connected) :
    let ζ : V → ℝ := fun i ↦ N.laplacianMatrix.hermitianPseudoInverse i i
    let u : V → ℝ := fun _ ↦ 1
    resistanceMatrix N = Matrix.vecMulVec ζ u + Matrix.vecMulVec u ζ -
      (2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse := by
  intro ζ u; ext i j
  simp only [resistanceMatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, ζ, u, mul_one, one_mul]
  rw [← N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn i j,
    N.mpEffectiveResistance_eq_entry]

private lemma laplacianMatrix_mul_resistanceMatrix_diag (N : ResistorNetwork V) (i : V) :
    (N.laplacianMatrix * resistanceMatrix N) i i = 2 * nodeCurvature N i - 2 := by
  rw [Matrix.mul_apply, nodeCurvature_def]
  have hterm : ∀ k : V,
      N.laplacianMatrix i k * resistanceMatrix N k i = -relativeResistance N i k := fun k ↦ by
    by_cases hki : i = k
    · subst hki; simp [resistanceMatrix_apply]
    · rw [N.laplacianMatrix_apply_ne hki, resistanceMatrix_apply, N.effectiveResistance_symm,
        relativeResistance_def]; ring
  simp_rw [hterm, Finset.sum_neg_distrib]; ring

/-- Diagonal characterization of node resistance curvature: `p_i = (1 / 2) * (Q Ω)_{ii} + 1`. -/
theorem nodeCurvature_eq_half_laplacianMatrix_mul_resistanceMatrix_diag
    (N : ResistorNetwork V) (i : V) :
    nodeCurvature N i = (1 / 2 : ℝ) * (N.laplacianMatrix * resistanceMatrix N) i i + 1 := by
  rw [laplacianMatrix_mul_resistanceMatrix_diag]; ring

/-- **Fundamental `Q Ω` identity:** on any connected finite resistor network,
`Q Ω = -2 I + 2 p uᵀ`. -/
theorem laplacianMatrix_mul_resistanceMatrix {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix * resistanceMatrix N = (-2 : ℝ) • (1 : Matrix V V ℝ) +
      (2 : ℝ) • Matrix.vecMulVec (nodeCurvatureVec N) (fun _ : V ↦ (1 : ℝ)) := by
  have : Nonempty V := hconn.nonempty
  set L := N.laplacianMatrix; set P := L.hermitianPseudoInverse
  let ζ : V → ℝ := fun i ↦ P i i; let u : V → ℝ := fun _ ↦ 1; let n : ℝ := (Fintype.card V : ℝ)
  have hLP : L * P = (1 : Matrix V V ℝ) - n⁻¹ • allOnesMatrix V := by
    have h := N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn
    rw [Matrix.hermitianRangeProj_def] at h; exact eq_sub_of_add_eq h
  have hJ : allOnesMatrix V = Matrix.vecMulVec u u := by
    ext a b; simp [allOnesMatrix_apply, Matrix.vecMulVec_apply, u]
  have hQΩ_aux : L * resistanceMatrix N =
      (-2 : ℝ) • (1 : Matrix V V ℝ) + Matrix.vecMulVec (L.mulVec ζ + (2 * n⁻¹) • u) u := by
    calc L * resistanceMatrix N
        = L * (Matrix.vecMulVec ζ u + Matrix.vecMulVec u ζ - (2 : ℝ) • P) := by
          rw [resistanceMatrix_eq_vecMulVec_sub hconn]
      _ = Matrix.vecMulVec (L.mulVec ζ) u + Matrix.vecMulVec (L.mulVec u) ζ -
            (2 : ℝ) • ((1 : Matrix V V ℝ) - n⁻¹ • Matrix.vecMulVec u u) := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec,
            Matrix.mul_vecMulVec, hLP, hJ]
      _ = (-2 : ℝ) • (1 : Matrix V V ℝ) +
            (Matrix.vecMulVec (L.mulVec ζ) u + Matrix.vecMulVec ((2 * n⁻¹) • u) u) := by
          rw [N.laplacianMatrix_mulVec_const 1, Matrix.zero_vecMulVec, add_zero, smul_sub,
            smul_smul, ← Matrix.smul_vecMulVec, neg_smul]; abel
      _ = (-2 : ℝ) • (1 : Matrix V V ℝ) + Matrix.vecMulVec (L.mulVec ζ + (2 * n⁻¹) • u) u := by
          rw [Matrix.add_vecMulVec]
  have hcoeff : L.mulVec ζ + (2 * n⁻¹) • u = (2 : ℝ) • nodeCurvatureVec N := by
    funext i
    have hii := congrFun (congrFun hQΩ_aux i) i
    rw [laplacianMatrix_mul_resistanceMatrix_diag] at hii
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_one, u] at hii
    simp only [Pi.smul_apply, smul_eq_mul, nodeCurvatureVec_apply]; linarith
  rw [hQΩ_aux, hcoeff, Matrix.smul_vecMulVec]

/-- Transpose `Ω Q` identity on any connected finite resistor network: `Ω Q = -2 I + 2 u pᵀ`. -/
theorem resistanceMatrix_mul_laplacianMatrix {N : ResistorNetwork V} (hconn : N.Connected) :
    resistanceMatrix N * N.laplacianMatrix = (-2 : ℝ) • (1 : Matrix V V ℝ) +
      (2 : ℝ) • Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (nodeCurvatureVec N) := by
  have h := congrArg Matrix.transpose (laplacianMatrix_mul_resistanceMatrix hconn)
  rwa [Matrix.transpose_mul, resistanceMatrix_transpose N, N.laplacianMatrix_transpose,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec] at h

end QOmegaSection

/-! ### 2. Distance and Equilibrium Characterizations (Appendices B.1–B.2 & Steinerberger) -/

section DistanceAndEquilibrium

variable {V : Type*} [Fintype V]

/-- Every vertex in a connected network on at least two vertices has strictly positive weighted
degree. -/
theorem weightedDegree_pos_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (i : V) : 0 < weightedDegree N i := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hxi⟩ := exists_ne i
  obtain ⟨w⟩ := hconn.preconnected i x
  cases w with | nil => exact absurd rfl hxi | cons hadj _ => exact weightedDegree_pos_of_adj hadj

/-- **Distance-difference characterization:** for connected `N` with `|V| ≥ 2` and any `x ≠ i`,
`p_i = (k_i / 2) * (ω_{ix} - ∑_j (c_{ij} / k_i) * ω_{jx})`. -/
theorem nodeCurvature_eq_distance_diff {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) {i x : V} (hxi : x ≠ i) :
    nodeCurvature N i = (weightedDegree N i / 2) * (N.effectiveResistance i x -
      ∑ j : V, (N.conductance i j / weightedDegree N i) * N.effectiveResistance j x) := by
  classical
  have hk_pos : 0 < weightedDegree N i := weightedDegree_pos_of_connected hconn hcard i
  have hix := congrFun (congrFun (laplacianMatrix_mul_resistanceMatrix hconn) i) x
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxi.symm,
    Matrix.vecMulVec_apply, nodeCurvatureVec_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
    at hix
  have hterm : ∀ j : V, N.laplacianMatrix i j * resistanceMatrix N j x =
      (if j = i then weightedDegree N i * N.effectiveResistance i x else 0) -
        N.conductance i j * N.effectiveResistance j x := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [weightedDegree_def, N.conductance_self]
    · simp [hji, Ne.symm hji]
  rw [Matrix.mul_apply] at hix
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hix
  have hsum_div : ∑ j : V, (N.conductance i j / weightedDegree N i) * N.effectiveResistance j x =
      (∑ j : V, N.conductance i j * N.effectiveResistance j x) / weightedDegree N i := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_div]; field_simp [hk_pos.ne']; linarith

/-- **Neighbor-pair characterization:** for connected `N` with `|V| ≥ 2`,
`p_i = 1 / 2 - (1 / 4) * ∑ k, ∑ j, (c_{ij} c_{ik} / k_i) ω_{kj}`. -/
theorem nodeCurvature_eq_half_sub_neighbor_pair {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (i : V) :
    nodeCurvature N i = 1 / 2 - (1 / 4 : ℝ) * ∑ k : V, ∑ j : V,
      (N.conductance i j * N.conductance i k / weightedDegree N i) *
        N.effectiveResistance k j := by
  have hk_pos : 0 < weightedDegree N i := weightedDegree_pos_of_connected hconn hcard i
  have hx_term : ∀ x : V, N.conductance i x * nodeCurvature N i = (N.conductance i x / 2) *
      (weightedDegree N i * N.effectiveResistance i x -
        ∑ j : V, N.conductance i j * N.effectiveResistance j x) := fun x ↦ by
    by_cases hxi : x = i
    · subst hxi; simp [N.conductance_self]
    · have hdd := nodeCurvature_eq_distance_diff hconn hcard hxi
      have hdiv : ∑ j : V, (N.conductance i j / weightedDegree N i) * N.effectiveResistance j x =
          (∑ j : V, N.conductance i j * N.effectiveResistance j x) / weightedDegree N i := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdiv] at hdd
      have hc : 2 * nodeCurvature N i = weightedDegree N i * N.effectiveResistance i x -
          ∑ j : V, N.conductance i j * N.effectiveResistance j x := by
        field_simp [hk_pos.ne'] at hdd; linarith
      rw [show nodeCurvature N i = (2 * nodeCurvature N i) / 2 by ring, hc]; ring
  have hsum_all := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hx_term x
  simp_rw [← Finset.sum_mul, ← weightedDegree_def] at hsum_all
  have hsplit : ∀ x : V, (N.conductance i x / 2) *
      (weightedDegree N i * N.effectiveResistance i x -
        ∑ j : V, N.conductance i j * N.effectiveResistance j x) =
      (weightedDegree N i / 2) * (N.conductance i x * N.effectiveResistance i x) -
        (1 / 2 : ℝ) * ∑ j : V,
          N.conductance i j * N.conductance i x * N.effectiveResistance x j := fun x ↦ by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [N.effectiveResistance_symm j x]; ring
  have hrel : ∑ x : V, N.conductance i x * N.effectiveResistance i x =
      2 * (1 - nodeCurvature N i) := by
    have h := nodeCurvature_def N i; simp_rw [relativeResistance_def] at h; linarith
  have hdiv : ∑ k : V, ∑ j : V,
      (N.conductance i j * N.conductance i k / weightedDegree N i) * N.effectiveResistance k j =
      (∑ k : V, ∑ j : V, N.conductance i j * N.conductance i k * N.effectiveResistance k j) /
        weightedDegree N i := by
    simp_rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hrel] at hsum_all
  rw [hdiv]; field_simp [hk_pos.ne']; linarith

/-- For connected `N`, `Q *ᵥ (Ω *ᵥ p) = 0`. -/
theorem laplacianMatrix_mulVec_resistanceMatrix_mulVec_nodeCurvatureVec
    [DecidableEq V] {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix.mulVec ((resistanceMatrix N).mulVec (nodeCurvatureVec N)) = 0 := by
  rw [Matrix.mulVec_mulVec, laplacianMatrix_mul_resistanceMatrix hconn, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_real,
    dotProduct_ones_nodeCurvatureVec hconn, one_smul]
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

/-- **Equilibrium identity:** for connected `N`, `Ω *ᵥ p = (2 σ²) • u`. -/
theorem resistanceMatrix_mulVec_nodeCurvatureVec {N : ResistorNetwork V} (hconn : N.Connected) :
    (resistanceMatrix N).mulVec (nodeCurvatureVec N) =
      (2 * sigmaSq N) • (fun _ : V ↦ (1 : ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp
    (laplacianMatrix_mulVec_resistanceMatrix_mulVec_nodeCurvatureVec hconn)
  have hdot : nodeCurvatureVec N ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N) = c := by
    simp only [dotProduct, hc, ← Finset.sum_mul, nodeCurvatureVec_apply,
      sum_nodeCurvature_of_connected hconn, one_mul]
  have hc_eq : c = 2 * sigmaSq N := by rw [sigmaSq_def, hdot]; ring
  funext i; simp only [hc i, hc_eq, Pi.smul_apply, smul_eq_mul, mul_one]

/-- **Link-sum variance identity:** for any connected `N` and ANY `x : V`,
`σ² = (1 / 8) * ∑ i, ∑ j, c_{ij} * (ω_{ix} - ω_{jx})²`. -/
theorem sigmaSq_eq_eighth_sum_sq {N : ResistorNetwork V} (hconn : N.Connected) (x : V) :
    sigmaSq N = (1 / 8 : ℝ) * ∑ i : V, ∑ j : V,
      N.conductance i j * (N.effectiveResistance i x - N.effectiveResistance j x) ^ 2 := by
  classical
  let v : V → ℝ := fun i ↦ N.effectiveResistance i x
  have hv_eq : v = (resistanceMatrix N).mulVec (Pi.single x (1 : ℝ)) :=
    funext fun i ↦ (mulVec_single_one_apply (resistanceMatrix N) x i).symm
  have hv_row : Matrix.vecMul (Pi.single x (1 : ℝ)) (resistanceMatrix N) = v := by
    funext j; rw [vecMul_single_one_apply, resistanceMatrix_apply, N.effectiveResistance_symm]
  have hquad : v ⬝ᵥ N.laplacianMatrix.mulVec v =
      (resistanceMatrix N * N.laplacianMatrix * resistanceMatrix N) x x := by
    calc v ⬝ᵥ N.laplacianMatrix.mulVec v
        = Matrix.vecMul (Pi.single x (1 : ℝ)) (resistanceMatrix N) ⬝ᵥ
            N.laplacianMatrix.mulVec ((resistanceMatrix N).mulVec (Pi.single x (1 : ℝ))) := by
          conv_lhs => arg 1; rw [← hv_row]
          conv_lhs => arg 2; arg 2; rw [hv_eq]
      _ = (Pi.single x (1 : ℝ)) ⬝ᵥ ((resistanceMatrix N * N.laplacianMatrix *
            resistanceMatrix N).mulVec (Pi.single x (1 : ℝ))) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = (resistanceMatrix N * N.laplacianMatrix * resistanceMatrix N) x x := by
          rw [dotProduct_single_one_left, mulVec_single_one_apply]
  have hpΩ : Matrix.vecMul (nodeCurvatureVec N) (resistanceMatrix N) =
      (2 * sigmaSq N) • (fun _ : V ↦ (1 : ℝ)) := by
    rw [← resistanceMatrix_transpose N, Matrix.vecMul_transpose]
    exact resistanceMatrix_mulVec_nodeCurvatureVec hconn
  have hmat :
      (resistanceMatrix N * N.laplacianMatrix * resistanceMatrix N) x x = 4 * sigmaSq N := by
    rw [resistanceMatrix_mul_laplacianMatrix hconn, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.vecMulVec_mul, hpΩ]
    simp only [Matrix.add_apply, Matrix.smul_apply, resistanceMatrix_diag,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_one]; ring
  rw [N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq] at hquad; linarith

private lemma sum_sym2_mul_two (f : V → V → ℝ) (hsymm : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
    ∑ i : V, ∑ j : V, f i j = 2 * ∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e := by
  classical
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (Sym2 V))) (g := g) (f := fun p ↦ f p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← Fintype.sum_prod_type', ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hz : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ g p = s(u, u)), f p.1 p.2 = 0 := by
        rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdiag _
      rw [Finset.sum_eq_zero hz, Sym2.lift_mk]; simp [hdiag]
    · have hfilt : Finset.univ.filter (fun p : V × V ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rw [hfilt, Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h)), Sym2.lift_mk]
      dsimp only; rw [← hsymm u v]; ring

/-- Unordered-pair (`Sym2 V`) version of the link-sum variance identity:
`σ² = (1 / 4) * ∑ e : Sym2 V, c_e * (ω_{e₁ x} - ω_{e₂ x})²`. -/
theorem sigmaSq_eq_quarter_sum_sym2_sq {N : ResistorNetwork V} (hconn : N.Connected) (x : V) :
    sigmaSq N = (1 / 4 : ℝ) * ∑ e : Sym2 V, N.conductanceSym2 e *
      Sym2.lift ⟨fun i j ↦ (N.effectiveResistance i x - N.effectiveResistance j x) ^ 2,
        fun i j ↦ by ring⟩ e := by
  let f : V → V → ℝ := fun i j ↦
    N.conductance i j * (N.effectiveResistance i x - N.effectiveResistance j x) ^ 2
  have hsymm : ∀ i j : V, f i j = f j i := fun i j ↦ by simp only [f, N.conductance_symm]; ring
  have hlhs : ∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e = ∑ e : Sym2 V, N.conductanceSym2 e *
      Sym2.lift ⟨fun i j ↦ (N.effectiveResistance i x - N.effectiveResistance j x) ^ 2,
        fun i j ↦ by ring⟩ e :=
    Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ i j => simp [f]
  rw [sigmaSq_eq_eighth_sum_sq hconn x,
    sum_sym2_mul_two f hsymm (fun i ↦ by simp [f, N.conductance_self]), hlhs]; ring

/-- Nonnegativity of `sigmaSq N` on any connected network. -/
theorem sigmaSq_nonneg {N : ResistorNetwork V} (hconn : N.Connected) : 0 ≤ sigmaSq N := by
  obtain ⟨x⟩ := hconn.nonempty; rw [sigmaSq_eq_eighth_sum_sq hconn x]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (N.conductance_nonneg i j) (sq_nonneg _)

/-- Strict positivity `0 < σ²` on any connected network with at least two vertices. -/
theorem sigmaSq_pos {N : ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < sigmaSq N := by
  obtain ⟨x⟩ := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hyx⟩ := exists_ne x; obtain ⟨w⟩ := hconn.preconnected x y
  cases w with
  | nil => exact absurd rfl hyx
  | @cons _ j _ hadj _ =>
    let g : V → V → ℝ := fun i k ↦
      N.conductance i k * (N.effectiveResistance i x - N.effectiveResistance k x) ^ 2
    have hterm_pos : 0 < g x j := by
      simp only [g, N.effectiveResistance_self, zero_sub, neg_sq]
      exact mul_pos ((N.supportGraph_adj x j).mp hadj) (sq_pos_of_pos
        (N.effectiveResistance_pos_of_ne_of_reachable hadj.ne.symm (hconn.preconnected j x)))
    have hle : g x j ≤ ∑ i : V, ∑ k : V, g i k :=
      (Finset.single_le_sum (f := g x) (fun k _ ↦ mul_nonneg (N.conductance_nonneg x k)
        (sq_nonneg _)) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i ↦ ∑ k : V, g i k) (fun i _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (N.conductance_nonneg i k) (sq_nonneg _)) (Finset.mem_univ x))
    rw [sigmaSq_eq_eighth_sum_sq hconn x]; change 0 < (1 / 8 : ℝ) * ∑ i : V, ∑ k : V, g i k
    linarith

section BapatAndSteinerberger

variable [DecidableEq V]

/-- Right-inverse identity `Ω * (-(1/2) Q + (2 σ²)⁻¹ p pᵀ) = 1` (**Bapat's inverse formula**). -/
theorem resistanceMatrix_mul_bapatInv {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    resistanceMatrix N * (-(1 / 2 : ℝ) • N.laplacianMatrix +
      (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N)) = 1 := by
  have h2σ : 2 * sigmaSq N ≠ 0 := (mul_pos zero_lt_two (sigmaSq_pos hconn hcard)).ne'
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    resistanceMatrix_mul_laplacianMatrix hconn, Matrix.mul_vecMulVec,
    resistanceMatrix_mulVec_nodeCurvatureVec hconn, Matrix.smul_vecMulVec, smul_smul,
    inv_mul_cancel₀ h2σ, one_smul, smul_add, smul_smul, smul_smul,
    show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, show -(1 / 2 : ℝ) * (2 : ℝ) = -1 by norm_num,
    one_smul, neg_one_smul, add_assoc, neg_add_cancel, add_zero]

/-- Left-inverse identity `(-(1/2) Q + (2 σ²)⁻¹ p pᵀ) * Ω = 1`. -/
theorem bapatInv_mul_resistanceMatrix {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (-(1 / 2 : ℝ) • N.laplacianMatrix +
      (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N)) *
        resistanceMatrix N = 1 := by
  have h := congrArg Matrix.transpose (resistanceMatrix_mul_bapatInv hconn hcard)
  rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, N.laplacianMatrix_transpose, resistanceMatrix_transpose N,
    Matrix.transpose_one] at h

/-- Invertibility of the resistance matrix `Ω` for any connected network on `≥ 2` vertices. -/
theorem isUnit_resistanceMatrix {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) : IsUnit (resistanceMatrix N) :=
  ⟨⟨resistanceMatrix N, -(1 / 2 : ℝ) • N.laplacianMatrix +
      (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N),
    resistanceMatrix_mul_bapatInv hconn hcard, bapatInv_mul_resistanceMatrix hconn hcard⟩, rfl⟩

/-- **Bapat's identity:** `Ω⁻¹ = -(1/2) Q + (2 σ²)⁻¹ p pᵀ`. -/
theorem resistanceMatrix_inv_eq_bapat {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (resistanceMatrix N)⁻¹ = -(1 / 2 : ℝ) • N.laplacianMatrix +
      (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N) :=
  Matrix.inv_eq_right_inv (resistanceMatrix_mul_bapatInv hconn hcard)

private lemma resistanceMatrix_inv_mulVec_ones {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (resistanceMatrix N)⁻¹.mulVec (fun _ : V ↦ (1 : ℝ)) =
      (2 * sigmaSq N)⁻¹ • nodeCurvatureVec N := by
  rw [resistanceMatrix_inv_eq_bapat hconn hcard, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, N.laplacianMatrix_mulVec_const, smul_zero, zero_add, vecMulVec_mulVec_real,
    dotProduct_comm, dotProduct_ones_nodeCurvatureVec hconn, one_smul]

/-- Formula `σ² = (2 * uᵀ Ω⁻¹ u)⁻¹`. -/
theorem sigmaSq_eq_inv_two_mul_dotProduct_resistanceMatrix_inv {N : ResistorNetwork V}
    (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) :
    sigmaSq N = (2 * ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ
      (resistanceMatrix N)⁻¹.mulVec (fun _ : V ↦ (1 : ℝ))))⁻¹ := by
  have h2σ : 2 * sigmaSq N ≠ 0 := (mul_pos zero_lt_two (sigmaSq_pos hconn hcard)).ne'
  rw [resistanceMatrix_inv_mulVec_ones hconn hcard, dotProduct_smul, smul_eq_mul,
    dotProduct_ones_nodeCurvatureVec hconn, mul_one]; field_simp [h2σ]

/-- Equilibrium curvature formula `p = (uᵀ Ω⁻¹ u)⁻¹ • (Ω⁻¹ u)`. -/
theorem nodeCurvatureVec_eq_inv_dotProduct_smul_resistanceMatrix_inv {N : ResistorNetwork V}
    (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) :
    nodeCurvatureVec N =
      ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (resistanceMatrix N)⁻¹.mulVec (fun _ : V ↦ (1 : ℝ)))⁻¹ •
        (resistanceMatrix N)⁻¹.mulVec (fun _ : V ↦ (1 : ℝ)) := by
  have h2σ : 2 * sigmaSq N ≠ 0 := (mul_pos zero_lt_two (sigmaSq_pos hconn hcard)).ne'
  rw [resistanceMatrix_inv_mulVec_ones hconn hcard, dotProduct_smul, smul_eq_mul,
    dotProduct_ones_nodeCurvatureVec hconn, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h2σ,
    one_smul]

end BapatAndSteinerberger

/-- **Steinerberger relation:** on a connected network with `|V| ≥ 2`, if `Ω w = u` then
`w = (2 σ²)⁻¹ • p`. -/
theorem eq_inv_two_mul_sigmaSq_smul_nodeCurvatureVec_of_resistanceMatrix_mulVec
    {N : ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) {w : V → ℝ}
    (hw : (resistanceMatrix N).mulVec w = fun _ : V ↦ (1 : ℝ)) :
    w = (2 * sigmaSq N)⁻¹ • nodeCurvatureVec N := by
  classical
  have h := congrArg (resistanceMatrix N)⁻¹.mulVec hw
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_resistanceMatrix hconn hcard)), Matrix.one_mulVec] at h
  exact h.trans (resistanceMatrix_inv_mulVec_ones hconn hcard)

/-- Conversely, `w = (2 σ²)⁻¹ • p` solves the Steinerberger equation `Ω w = u`. -/
theorem resistanceMatrix_mulVec_inv_two_mul_sigmaSq_smul_nodeCurvatureVec
    {N : ResistorNetwork V} (hconn : N.Connected) (hcard : 2 ≤ Fintype.card V) :
    (resistanceMatrix N).mulVec ((2 * sigmaSq N)⁻¹ • nodeCurvatureVec N) =
      fun _ : V ↦ (1 : ℝ) := by
  have h2σ : 2 * sigmaSq N ≠ 0 := (mul_pos zero_lt_two (sigmaSq_pos hconn hcard)).ne'
  rw [Matrix.mulVec_smul, resistanceMatrix_mulVec_nodeCurvatureVec hconn, smul_smul,
    inv_mul_cancel₀ h2σ, one_smul]

end DistanceAndEquilibrium

/-! ### 3. Geometric & Variational Characterizations (Appendices B.3–B.4) -/

section FiedlerSimplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fiedler's Euclidean embedding `φ : V → EuclideanSpace ℝ V` via `CFC.sqrt (L_N⁺) e_i`. -/
noncomputable def fiedlerEmbedding (N : ResistorNetwork V) (i : V) : EuclideanSpace ℝ V :=
  (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
    (WithLp.toLp 2 (Pi.single i (1 : ℝ)))

theorem fiedlerEmbedding_def (N : ResistorNetwork V) (i : V) :
    fiedlerEmbedding N i = (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by unfold fiedlerEmbedding; rfl

/-- Linear extension of Fiedler's embedding to node functions `f : V → ℝ`:
`φ_lin f = ∑ i, f i • φ i`. -/
noncomputable def fiedlerLinearExtension (N : ResistorNetwork V) (f : V → ℝ) :
    EuclideanSpace ℝ V := ∑ i : V, f i • fiedlerEmbedding N i

theorem fiedlerLinearExtension_def (N : ResistorNetwork V) (f : V → ℝ) :
    fiedlerLinearExtension N f = ∑ i : V, f i • fiedlerEmbedding N i := by
  unfold fiedlerLinearExtension; rfl

private lemma toLp_eq_sum_single (f : V → ℝ) :
    WithLp.toLp 2 f = ∑ i : V, f i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
  ext j; simp [Pi.single_apply]

theorem fiedlerLinearExtension_eq_toEuclideanLin (N : ResistorNetwork V) (f : V → ℝ) :
    fiedlerLinearExtension N f =
      (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin (WithLp.toLp 2 f) := by
  rw [fiedlerLinearExtension_def]
  simp_rw [fiedlerEmbedding_def, ← map_smul, ← map_sum, ← toLp_eq_sum_single]

@[simp, grind =]
theorem fiedlerLinearExtension_single (N : ResistorNetwork V) (i : V) :
    fiedlerLinearExtension N (Pi.single i (1 : ℝ)) = fiedlerEmbedding N i := by
  rw [fiedlerLinearExtension_eq_toEuclideanLin, fiedlerEmbedding_def]

/-- Inward facet normal vector `n_i = (CFC.sqrt Q) e_i` of Fiedler's simplex opposite vertex
`i`. -/
noncomputable def fiedlerFacetNormal (N : ResistorNetwork V) (i : V) : EuclideanSpace ℝ V :=
  (CFC.sqrt N.laplacianMatrix).toEuclideanLin (WithLp.toLp 2 (Pi.single i (1 : ℝ)))

theorem fiedlerFacetNormal_def (N : ResistorNetwork V) (i : V) : fiedlerFacetNormal N i =
    (CFC.sqrt N.laplacianMatrix).toEuclideanLin (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  unfold fiedlerFacetNormal; rfl

private lemma inner_toEuclideanLin_cfc_sqrt {A : Matrix V V ℝ} (hA : A.PosSemidef) (x y : V → ℝ) :
    ⟪(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x),
        (CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ = x ⬝ᵥ A.mulVec y := by
  have hS_h : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_h, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma norm_sq_fiedlerLinearExtension (N : ResistorNetwork V) (f : V → ℝ) :
    ‖fiedlerLinearExtension N f‖ ^ 2 =
      f ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec f := by
  rw [fiedlerLinearExtension_eq_toEuclideanLin, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_cfc_sqrt
      (Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix)]

private lemma dotProduct_hermitianPseudoInverse_eq_of_sum_eq_zero {N : ResistorNetwork V}
    (hconn : N.Connected) {d : V → ℝ} (hd : ∑ i : V, d i = 0) :
    d ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec d =
      -(1 / 2 : ℝ) * (d ⬝ᵥ (resistanceMatrix N).mulVec d) := by
  set P := N.laplacianMatrix.hermitianPseudoInverse
  let ζ : V → ℝ := fun i ↦ P i i; let u : V → ℝ := fun _ ↦ 1
  have hdu : d ⬝ᵥ u = 0 := by simpa [dotProduct, u] using hd
  have hud : u ⬝ᵥ d = 0 := by simpa [dotProduct, u] using hd
  have hmul : d ⬝ᵥ (resistanceMatrix N).mulVec d = -2 * (d ⬝ᵥ P.mulVec d) := by
    calc d ⬝ᵥ (resistanceMatrix N).mulVec d
        = d ⬝ᵥ (Matrix.vecMulVec ζ u + Matrix.vecMulVec u ζ - (2 : ℝ) • P).mulVec d := by
          rw [resistanceMatrix_eq_vecMulVec_sub hconn]
      _ = -2 * (d ⬝ᵥ P.mulVec d) := by
          rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
            dotProduct_add, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_real,
            vecMulVec_mulVec_real, hud, zero_smul, dotProduct_zero, zero_add, dotProduct_smul,
            smul_eq_mul, hdu, mul_zero, zero_sub]; ring
  rw [hmul]; ring

/-- Every vertex of Fiedler's embedding is orthogonal to the all-ones vector `u`. -/
theorem inner_fiedlerEmbedding_allOnes (N : ResistorNetwork V) (i : V) :
    ⟪fiedlerEmbedding N i, WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ = 0 := by
  let u : V → ℝ := fun _ ↦ 1
  have hLu : N.laplacianMatrix.hermitianPseudoInverse.mulVec u = 0 := funext fun j ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u] using
      congrFun (congrFun N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes j) i
  have hS_psd := Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix
  have hSu : (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
      (WithLp.toLp 2 u) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_cfc_sqrt hS_psd, hLu,
        dotProduct_zero]))
  have hS_h : (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  rw [fiedlerEmbedding_def, Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_h, hSu, inner_zero_right]

/-- Every vertex of Fiedler's embedding lies in the hyperplane orthogonal to `u`. -/
theorem fiedlerEmbedding_mem_orthogonal_allOnes (N : ResistorNetwork V) (i : V) :
    fiedlerEmbedding N i ∈ (Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact inner_fiedlerEmbedding_allOnes N i

/-- Isometric embedding of the square-root resistance distance:
`‖φ i - φ j‖² = ω_{ij}` for all `i, j : V` on connected `N`. -/
theorem norm_fiedlerEmbedding_sub_sq {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    ‖fiedlerEmbedding N i - fiedlerEmbedding N j‖ ^ 2 = N.effectiveResistance i j := by
  rw [fiedlerEmbedding_def, fiedlerEmbedding_def, ← map_sub, ← WithLp.toLp_sub,
    ← unitDemand_eq_single_sub_single, ← N.mpEffectiveResistance_eq_norm_sq_cfc_sqrt i j,
    N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]

private lemma fiedlerLinearExtension_eq_zero_iff_of_sum_eq_zero {N : ResistorNetwork V}
    (hconn : N.Connected) {d : V → ℝ} (hd : ∑ i : V, d i = 0) :
    fiedlerLinearExtension N d = 0 ↔ d = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, fiedlerLinearExtension_eq_toEuclideanLin]; simp⟩
  have hS_eq : (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
      (WithLp.toLp 2 d) = 0 := by rwa [← fiedlerLinearExtension_eq_toEuclideanLin]
  have hP_eq : N.laplacianMatrix.hermitianPseudoInverse.toEuclideanLin (WithLp.toLp 2 d) = 0 := by
    have hsq := congrArg (CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin hS_eq
    rwa [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, CFC.sqrt_mul_sqrt_self _
      (Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix).nonneg] at hsq
  have hR_eq : N.laplacianMatrix.hermitianRangeProj.toEuclideanLin (WithLp.toLp 2 d) = 0 := by
    rw [Matrix.hermitianRangeProj_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hP_eq,
      map_zero]
  have hJ_eq : (allOnesMatrix V).toEuclideanLin (WithLp.toLp 2 d) = 0 := by
    ext i; simp [Matrix.toLpLin_apply, hd]
  have hres := congrArg (fun M : Matrix V V ℝ ↦ M.toEuclideanLin (WithLp.toLp 2 d))
    (N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hR_eq, hJ_eq, smul_zero,
    add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hres
  funext i; exact congrArg (fun x : EuclideanSpace ℝ V ↦ x i) hres.symm

/-- **Affine independence of Fiedler's simplex:** for connected `N`, `φ : V → EuclideanSpace ℝ V`
is affinely independent. -/
theorem affineIndependent_fiedlerEmbedding {N : ResistorNetwork V} (hconn : N.Connected) :
    AffineIndependent ℝ (fiedlerEmbedding N) := by
  rw [affineIndependent_iff_of_fintype]; intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw] at hs
  have hd : fiedlerLinearExtension N w = 0 := hs
  rw [fiedlerLinearExtension_eq_zero_iff_of_sum_eq_zero hconn hw] at hd; exact congrFun hd i

/-- For connected `N`, Fiedler's vertices span the entire `(n - 1)`-dimensional hyperplane
orthogonal to the all-ones vector `u`. -/
theorem span_fiedlerEmbedding_eq_orthogonal_allOnes {N : ResistorNetwork V}
    (hconn : N.Connected) : Submodule.span ℝ (Set.range (fiedlerEmbedding N)) =
      (Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))})ᗮ := by
  obtain ⟨i₀⟩ := hconn.nonempty
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let K : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ {u}
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun x : EuclideanSpace ℝ V ↦ x i₀) h0)
  have hle : Submodule.span ℝ (Set.range (fiedlerEmbedding N)) ≤ Kᗮ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact fiedlerEmbedding_mem_orthogonal_allOnes N i
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ (fiedlerEmbedding N) i₀).mp
    (affineIndependent_fiedlerEmbedding hconn)
  have hsub_le : Submodule.span ℝ
      (Set.range (fun j : {x : V // x ≠ i₀} ↦
        fiedlerEmbedding N j.1 - fiedlerEmbedding N i₀)) ≤
      Submodule.span ℝ (Set.range (fiedlerEmbedding N)) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j.1, rfl⟩) (Submodule.subset_span ⟨i₀, rfl⟩)
  have hfin_ge : Fintype.card V - 1 ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fiedlerEmbedding N))) := by
    calc Fintype.card V - 1 = Fintype.card {x : V // x ≠ i₀} := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range
            (fun j : {x : V // x ≠ i₀} ↦ fiedlerEmbedding N j.1 - fiedlerEmbedding N i₀))) :=
          (finrank_span_eq_card hlin).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fiedlerEmbedding N))) :=
          Submodule.finrank_mono hsub_le
  have hK_orth_fin : Module.finrank ℝ Kᗮ = Fintype.card V - 1 := by
    have hsum := K.finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace] at hsum; omega
  exact Submodule.eq_of_le_of_finrank_le hle (hK_orth_fin ▸ hfin_ge)

/-- Dimension of the span of Fiedler's embedding: `dim span(range φ) = |V| - 1`. -/
theorem finrank_span_fiedlerEmbedding {N : ResistorNetwork V} (hconn : N.Connected) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fiedlerEmbedding N))) =
      Fintype.card V - 1 := by
  obtain ⟨i₀⟩ := hconn.nonempty
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun x : EuclideanSpace ℝ V ↦ x i₀) h0)
  rw [span_fiedlerEmbedding_eq_orthogonal_allOnes hconn]
  have hsum := (Submodule.span ℝ {u}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu_ne, finrank_euclideanSpace] at hsum; dsimp only [u] at hsum; omega

/-- Inner product of facet normals equals the Laplacian matrix entry: `⟪n_i, n_j⟫ = Q_{ij}`. -/
theorem inner_fiedlerFacetNormal_eq_laplacianMatrix (N : ResistorNetwork V) (i j : V) :
    ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ = N.laplacianMatrix i j := by
  rw [fiedlerFacetNormal_def, fiedlerFacetNormal_def,
    inner_toEuclideanLin_cfc_sqrt N.posSemidef_laplacianMatrix, dotProduct_single_one_left,
    mulVec_single_one_apply]

theorem inner_fiedlerFacetNormal_of_ne (N : ResistorNetwork V) {i j : V} (hij : i ≠ j) :
    ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ = -N.conductance i j := by
  rw [inner_fiedlerFacetNormal_eq_laplacianMatrix, N.laplacianMatrix_apply_ne hij]

theorem inner_fiedlerFacetNormal_nonpos_of_ne (N : ResistorNetwork V) {i j : V} (hij : i ≠ j) :
    ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ ≤ 0 := by
  rw [inner_fiedlerFacetNormal_of_ne N hij]; exact neg_nonpos.mpr (N.conductance_nonneg i j)

private lemma cfc_sqrt_laplacianMatrix_mul_cfc_sqrt_pseudoinverse (N : ResistorNetwork V) :
    CFC.sqrt N.laplacianMatrix * CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse =
      N.laplacianMatrix.hermitianRangeProj := by
  set L := N.laplacianMatrix; have hL_psd := N.posSemidef_laplacianMatrix
  have h2 : CFC.sqrt L.hermitianPseudoInverse = cfc (fun t : ℝ ↦ Real.sqrt t⁻¹) L := by
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt (Matrix.posSemidef_hermitianPseudoInverse hL_psd),
      Matrix.hermitianPseudoInverse_def, ← cfc_comp' Real.sqrt (·⁻¹) L
        ((L.finite_real_spectrum.image _).continuousOn _)
        (L.finite_real_spectrum.continuousOn _) hL_psd.isHermitian.isSelfAdjoint]
  rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hL_psd, h2,
    ← cfc_mul _ _ L (L.finite_real_spectrum.continuousOn _)
      (L.finite_real_spectrum.continuousOn _),
    Matrix.hermitianRangeProj_eq_cfc_indicator hL_psd.isHermitian]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hL_psd.nonneg ht
  by_cases hz : t = 0
  · subst hz; simp
  · simp [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hz),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ht0 (Ne.symm hz)))]

/-- Pairing a facet normal `n_i` against any edge vector `φ x - φ y` in a connected network. -/
theorem inner_fiedlerFacetNormal_fiedlerEmbedding_sub {N : ResistorNetwork V} (hconn : N.Connected)
    (i x y : V) :
    ⟪fiedlerFacetNormal N i, fiedlerEmbedding N x - fiedlerEmbedding N y⟫_ℝ =
      (if x = i then (1 : ℝ) else 0) - (if y = i then 1 else 0) := by
  have hS_h : (CFC.sqrt N.laplacianMatrix).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hJ : (allOnesMatrix V).toEuclideanLin (WithLp.toLp 2 (unitDemand x y)) = 0 := by
    ext a; simp [Matrix.toLpLin_apply, sum_unitDemand]
  have hP : N.laplacianMatrix.hermitianRangeProj.toEuclideanLin
      (WithLp.toLp 2 (unitDemand x y)) = WithLp.toLp 2 (unitDemand x y) := by
    have hres := congrArg (fun M : Matrix V V ℝ ↦
        M.toEuclideanLin (WithLp.toLp 2 (unitDemand x y)))
      (N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn)
    simpa [map_add, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, hJ] using hres
  rw [fiedlerFacetNormal_def, fiedlerEmbedding_def, fiedlerEmbedding_def, ← map_sub,
    ← WithLp.toLp_sub, ← unitDemand_eq_single_sub_single,
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_h, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, cfc_sqrt_laplacianMatrix_mul_cfc_sqrt_pseudoinverse, hP]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, unitDemand_def, eq_comm (a := i)]

/-- **Hyperacute simplex theorem:** for connected `N` with `|V| ≥ 3`, the inward facet normals
`n_i` are nonzero, orthogonal to the opposite facet `{φ j | j ≠ i}`, point strictly inward
(`⟪n_i, φ i - φ j⟫ = 1 > 0`), and satisfy `⟪n_i, n_j⟫ = -c_{ij} ≤ 0` (nonobtuse interior dihedral
angles). -/
theorem fiedlerFacetNormal_hyperacute_of_connected {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    (∀ i : V, fiedlerFacetNormal N i ≠ 0) ∧
    (∀ i j : V, j ≠ i →
      ⟪fiedlerFacetNormal N i, fiedlerEmbedding N i - fiedlerEmbedding N j⟫_ℝ = 1) ∧
    (∀ i j k : V, j ≠ i → k ≠ i →
      ⟪fiedlerFacetNormal N i, fiedlerEmbedding N j - fiedlerEmbedding N k⟫_ℝ = 0) ∧
    (∀ i j : V, i ≠ j →
      ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ = -N.conductance i j ∧
        ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ ≤ 0) := by
  refine ⟨fun i h0 ↦ ?_, fun i j hji ↦ ?_, fun i j k hji hki ↦ ?_, fun i j hij ↦
    ⟨inner_fiedlerFacetNormal_of_ne N hij, inner_fiedlerFacetNormal_nonpos_of_ne N hij⟩⟩
  · have hk := weightedDegree_pos_of_connected hconn (by omega) i
    have hnorm := inner_fiedlerFacetNormal_eq_laplacianMatrix N i i
    rw [h0, inner_zero_left, N.laplacianMatrix_apply_diag, ← weightedDegree_def] at hnorm
    linarith
  · rw [inner_fiedlerFacetNormal_fiedlerEmbedding_sub hconn i i j]; simp [hji]
  · rw [inner_fiedlerFacetNormal_fiedlerEmbedding_sub hconn i j k]; simp [hji, hki]

theorem norm_fiedlerLinearExtension_sub_sq {N : ResistorNetwork V} (hconn : N.Connected)
    {f : V → ℝ} (hf : ∑ j : V, f j = 1) (i : V) :
    ‖fiedlerLinearExtension N f - fiedlerEmbedding N i‖ ^ 2 =
      ((resistanceMatrix N).mulVec f) i - distributionVariance N f := by
  let d : V → ℝ := f - Pi.single i 1
  have hd_sum : ∑ j : V, d j = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, hf, Fintype.sum_pi_single', sub_self]
  have hsub : fiedlerLinearExtension N f - fiedlerEmbedding N i =
      fiedlerLinearExtension N d := by
    rw [fiedlerLinearExtension_eq_toEuclideanLin, fiedlerEmbedding_def,
      fiedlerLinearExtension_eq_toEuclideanLin, ← map_sub, ← WithLp.toLp_sub]
  rw [hsub, norm_sq_fiedlerLinearExtension,
    dotProduct_hermitianPseudoInverse_eq_of_sum_eq_zero hconn hd_sum]
  have hexp : d ⬝ᵥ (resistanceMatrix N).mulVec d = f ⬝ᵥ (resistanceMatrix N).mulVec f -
      2 * (Pi.single i (1 : ℝ) ⬝ᵥ (resistanceMatrix N).mulVec f) +
      Pi.single i (1 : ℝ) ⬝ᵥ (resistanceMatrix N).mulVec (Pi.single i (1 : ℝ)) := by
    simp only [d, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      dotProduct_resistanceMatrix_mulVec_comm N (Pi.single i 1) f]; ring
  rw [hexp, dotProduct_single_one_left, dotProduct_single_one_left, mulVec_single_one_apply,
    resistanceMatrix_diag, distributionVariance_def]; ring

/-- **Circumsphere property:** the node curvature vector `p` is the barycentric coordinate of the
circumcenter of Fiedler's simplex, with squared circumradius `σ²`:
`‖φ_lin p - φ i‖² = σ²` for all `i : V`. -/
theorem norm_fiedlerLinearExtension_nodeCurvatureVec_sub_sq {N : ResistorNetwork V}
    (hconn : N.Connected) (i : V) :
    ‖fiedlerLinearExtension N (nodeCurvatureVec N) - fiedlerEmbedding N i‖ ^ 2 = sigmaSq N := by
  have hp : ∑ j : V, nodeCurvatureVec N j = 1 := by
    simpa only [nodeCurvatureVec_apply] using sum_nodeCurvature_of_connected hconn
  rw [norm_fiedlerLinearExtension_sub_sq hconn hp i,
    resistanceMatrix_mulVec_nodeCurvatureVec hconn, ← sigmaSq_eq_distributionVariance]
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]; ring

/-- Exact variance deficit identity for unit-sum functions `f`:
`var(f) = σ² - ‖φ_lin (f - p)‖²`. -/
theorem distributionVariance_eq_sigmaSq_sub {N : ResistorNetwork V} (hconn : N.Connected)
    {f : V → ℝ} (hf : ∑ i : V, f i = 1) : distributionVariance N f =
      sigmaSq N - ‖fiedlerLinearExtension N (f - nodeCurvatureVec N)‖ ^ 2 := by
  let d : V → ℝ := f - nodeCurvatureVec N
  have hd_sum : ∑ i : V, d i = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, hf, nodeCurvatureVec_apply,
      sum_nodeCurvature_of_connected hconn, sub_self]
  have hcross : d ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N) = 0 := by
    rw [resistanceMatrix_mulVec_nodeCurvatureVec hconn, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, hd_sum]
  have hquad : f ⬝ᵥ (resistanceMatrix N).mulVec f =
      nodeCurvatureVec N ⬝ᵥ (resistanceMatrix N).mulVec (nodeCurvatureVec N) +
        d ⬝ᵥ (resistanceMatrix N).mulVec d := by
    conv_lhs => rw [show f = nodeCurvatureVec N + d from funext fun i ↦ by simp [d]]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_resistanceMatrix_mulVec_comm N (nodeCurvatureVec N) d, hcross]; ring
  rw [distributionVariance_def, hquad, mul_add, ← sigmaSq_def, norm_sq_fiedlerLinearExtension,
    dotProduct_hermitianPseudoInverse_eq_of_sum_eq_zero hconn hd_sum]
  change sigmaSq N + (1 / 2 : ℝ) * (d ⬝ᵥ (resistanceMatrix N).mulVec d) =
    sigmaSq N - -(1 / 2 : ℝ) * (d ⬝ᵥ (resistanceMatrix N).mulVec d); ring

end FiedlerSimplex

section Variational

variable {V : Type*} [Fintype V]

/-- **Variational upper bound:** for connected `N` and any unit-sum `f : V → ℝ`, `var(f) ≤ σ²`. -/
theorem distributionVariance_le_sigmaSq {N : ResistorNetwork V} (hconn : N.Connected)
    {f : V → ℝ} (hf : ∑ i : V, f i = 1) : distributionVariance N f ≤ sigmaSq N := by
  classical
  rw [distributionVariance_eq_sigmaSq_sub hconn hf]
  linarith [sq_nonneg ‖fiedlerLinearExtension N (f - nodeCurvatureVec N)‖]

/-- **Variational characterization:** on connected `N`, a unit-sum `f : V → ℝ` achieves the
maximum variance `σ²` if and only if `f = nodeCurvature N`. -/
theorem distributionVariance_eq_sigmaSq_iff {N : ResistorNetwork V} (hconn : N.Connected)
    {f : V → ℝ} (hf : ∑ i : V, f i = 1) :
    distributionVariance N f = sigmaSq N ↔ f = nodeCurvature N := by
  classical
  have hd_sum : ∑ i : V, (f - nodeCurvatureVec N) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf, nodeCurvatureVec_apply,
      sum_nodeCurvature_of_connected hconn, sub_self]
  rw [distributionVariance_eq_sigmaSq_sub hconn hf, sub_eq_self, sq_eq_zero_iff, norm_eq_zero,
    fiedlerLinearExtension_eq_zero_iff_of_sum_eq_zero hconn hd_sum, sub_eq_zero,
    nodeCurvatureVec_def]

end Variational

/-! ### 4. Average Distance, Heat Diffusion Semigroup, and Curvature Limits (§3.2 & App. B.5) -/

section HeatAndAverageDistance

variable {V : Type*} [Fintype V]

/-- Average resistance distance `𝔼(ω_{NM}) = ∑ i, ∑ j, f i * g j * ω_{ij}` between two
distributions `f, g : V → ℝ`. -/
noncomputable def avgResistanceDist (N : ResistorNetwork V) (f g : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, f i * g j * N.effectiveResistance i j

theorem avgResistanceDist_def (N : ResistorNetwork V) (f g : V → ℝ) :
    avgResistanceDist N f g = ∑ i : V, ∑ j : V, f i * g j * N.effectiveResistance i j := by
  unfold avgResistanceDist; rfl

theorem avgResistanceDist_eq_dotProduct (N : ResistorNetwork V) (f g : V → ℝ) :
    avgResistanceDist N f g = f ⬝ᵥ (resistanceMatrix N).mulVec g := by
  simp only [avgResistanceDist_def, dotProduct, Matrix.mulVec, resistanceMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem distributionVariance_eq_half_avgResistanceDist (N : ResistorNetwork V) (f : V → ℝ) :
    distributionVariance N f = (1 / 2 : ℝ) * avgResistanceDist N f f := by
  rw [distributionVariance_def, avgResistanceDist_eq_dotProduct]

variable [DecidableEq V]

/-- Heat diffusion distribution `ρ_{t, i} = exp(-t Q) e_i` at time `t` starting at node `i`. -/
noncomputable def heatDiffusionDistribution (N : ResistorNetwork V) (t : ℝ) (i : V) : V → ℝ :=
  (NormedSpace.exp (-t • N.laplacianMatrix)).mulVec (Pi.single i (1 : ℝ))

theorem heatDiffusionDistribution_def (N : ResistorNetwork V) (t : ℝ) (i : V) :
    heatDiffusionDistribution N t i =
      (NormedSpace.exp (-t • N.laplacianMatrix)).mulVec (Pi.single i (1 : ℝ)) := by
  unfold heatDiffusionDistribution; rfl

@[simp, grind =]
theorem heatDiffusionDistribution_apply (N : ResistorNetwork V) (t : ℝ) (i j : V) :
    heatDiffusionDistribution N t i j = NormedSpace.exp (-t • N.laplacianMatrix) j i := by
  rw [heatDiffusionDistribution_def, mulVec_single_one_apply]

private lemma matrix_pow_nonneg_entries {A : Matrix V V ℝ} (hA : ∀ i j : V, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : V), 0 ≤ (A ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (matrix_pow_nonneg_entries hA k i m) (hA m j)

private lemma exp_nonneg_entries {A : Matrix V V ℝ} (hA : ∀ i j : V, 0 ≤ A i j) (i j : V) :
    0 ≤ NormedSpace.exp A i j := by
  refine hasSum_le (fun k ↦ ?_) hasSum_zero (Matrix.exp_series_hasSum_exp_apply A i j)
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  exact mul_nonneg (by positivity) (matrix_pow_nonneg_entries hA k i j)

private lemma sum_col_laplacianMatrix (N : ResistorNetwork V) (a : V) :
    ∑ j : V, N.laplacianMatrix j a = 0 := by
  have hsym : ∑ j : V, N.laplacianMatrix j a = ∑ j : V, N.laplacianMatrix a j :=
    Finset.sum_congr rfl fun j _ ↦ by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun N.laplacianMatrix_transpose.symm j) a
  rw [hsym]; simpa [Matrix.mulVec, dotProduct] using congrFun (N.laplacianMatrix_mulVec_const 1) a

/-- For every `t ≥ 0` and initial vertex `i`, `heatDiffusionDistribution N t i` is a genuine
probability distribution (`IsGraphDistribution`) on `V`. -/
theorem isGraphDistribution_heatDiffusionDistribution (N : ResistorNetwork V) {t : ℝ}
    (ht : 0 ≤ t) (i : V) : IsGraphDistribution (heatDiffusionDistribution N t i) := by
  rw [isGraphDistribution_iff]
  let Q := N.laplacianMatrix; let m : ℝ := Q.trace; let P : Matrix V V ℝ := m • 1 - Q
  have hP_nn : ∀ a b : V, 0 ≤ P a b := fun a b ↦ by
    simp only [P, Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, mul_one, N.laplacianMatrix_apply_diag,
        N.trace_laplacianMatrix]
      linarith [Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) ↦
        Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) ↦ N.conductance_nonneg x y)
        (Finset.mem_univ a)]
    · rw [Matrix.one_apply_ne hab, mul_zero, zero_sub, N.laplacianMatrix_apply_ne hab, neg_neg]
      exact N.conductance_nonneg a b
  have hsplit : -t • Q = (-t * m) • (1 : Matrix V V ℝ) + t • P := by
    ext a b
    simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hexp_one : NormedSpace.exp ((-t * m) • (1 : Matrix V V ℝ)) =
      Real.exp (-t * m) • (1 : Matrix V V ℝ) := by
    have hdiag : (-t * m) • (1 : Matrix V V ℝ) = Matrix.diagonal (fun _ : V ↦ -t * m) := by
      ext a b; by_cases h : a = b <;> simp [h]
    rw [hdiag, Matrix.exp_diagonal]
    ext a b; by_cases h : a = b <;> simp [h, Real.exp_eq_exp_ℝ]
  have hnonneg : ∀ j : V, 0 ≤ heatDiffusionDistribution N t i j := fun j ↦ by
    rw [heatDiffusionDistribution_apply]; change 0 ≤ NormedSpace.exp (-t • Q) j i
    rw [hsplit, Matrix.exp_add_of_commute _ _ (((Commute.one_left P).smul_left (-t * m)).smul_right
      t), hexp_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le
      (exp_nonneg_entries (fun a b ↦ mul_nonneg ht (hP_nn a b)) j i)
  have hsum_one : ∑ j : V, heatDiffusionDistribution N t i j = 1 := by
    simp_rw [heatDiffusionDistribution_apply]
    have hseries := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      Matrix.exp_series_hasSum_exp_apply (-t • Q) j i
    have hpow_sum : ∀ k : ℕ, (∑ j : V, (k.factorial⁻¹ : ℚ) • ((-t • Q) ^ k) j i) =
        if k = 0 then (1 : ℝ) else 0 := fun k ↦ by
      cases k with
      | zero => simp [Matrix.one_apply]
      | succ n =>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h n.succ_ne_zero)]
        have hent : ∀ j : V, ((-t • Q) ^ (n + 1)) j i = ∑ a : V, -t * Q j a * ((-t • Q) ^ n) a i :=
          fun j ↦ by rw [pow_succ', Matrix.mul_apply]; simp [Matrix.smul_apply]
        have hzero : ∑ j : V, ((-t • Q) ^ (n + 1)) j i = 0 := by
          simp_rw [hent]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hfac : (∑ j : V, -t * Q j a * ((-t • Q) ^ n) a i) =
              (-t * ((-t • Q) ^ n) a i) * ∑ j : V, Q j a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hfac, show ∑ j : V, Q j a = 0 from sum_col_laplacianMatrix N a, mul_zero]
        simp only [Rat.smul_def, ← Finset.mul_sum, hzero, mul_zero]
    simp_rw [hpow_sum] at hseries; exact hseries.unique (hasSum_ite_eq 0 (1 : ℝ))
  exact ⟨hnonneg, hsum_one⟩

private lemma avgResistanceDist_heatDiffusion (N : ResistorNetwork V) (t : ℝ) (i j : V) :
    avgResistanceDist N (heatDiffusionDistribution N t i) (heatDiffusionDistribution N t j) =
      (NormedSpace.exp (-t • N.laplacianMatrix) * resistanceMatrix N *
        NormedSpace.exp (-t • N.laplacianMatrix)) i j := by
  let E := NormedSpace.exp (-t • N.laplacianMatrix)
  have hE_sym : Eᵀ = E := (show (-t • N.laplacianMatrix).IsSymm by
    rw [Matrix.IsSymm, Matrix.transpose_smul, N.laplacianMatrix_transpose]).exp
  rw [avgResistanceDist_def, Matrix.mul_apply]
  simp_rw [heatDiffusionDistribution_apply, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hEai : E a i = E i a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hE_sym i) a
  change E a i * E b j * N.effectiveResistance a b = E i a * resistanceMatrix N a b * E b j
  rw [hEai, resistanceMatrix_apply]; ring

private lemma toEuclideanCLM_exp_real (A : Matrix V V ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  open scoped Matrix.Norms.Operator in
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h2 := h1.map (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)).toAddMonoidHom
    (Matrix.continuous_toEuclideanCLM (ι := V) (𝕜 := ℝ))
  refine (h2.congr_fun fun k ↦ ?_).unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)
  change (k.factorial⁻¹ : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) A ^ k =
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((k.factorial⁻¹ : ℝ) • A ^ k)
  rw [map_smul, map_pow]

private lemma inner_single_toEuclideanCLM (M : Matrix V V ℝ) (i j : V) :
    ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)),
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 (Pi.single j (1 : ℝ)))⟫_ℝ = M i j := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]

private lemma hasDerivAt_heat_sandwich (N : ResistorNetwork V) (i j : V) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (-t • N.laplacianMatrix) * resistanceMatrix N *
        NormedSpace.exp (-t • N.laplacianMatrix)) i j)
      (-(N.laplacianMatrix * resistanceMatrix N + resistanceMatrix N * N.laplacianMatrix) i j)
      0 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) N.laplacianMatrix
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (resistanceMatrix N)
  let ei : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  let ej : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hE : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-t • L)) (-L) 0 := by
    simpa only [neg_smul, smul_neg, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (-L) (0 : ℝ)
  have hmat : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-t • L) * R * NormedSpace.exp (-t • L))
      (-(L * R + R * L)) 0 := by
    refine ((hE.mul_const R).mul hE).congr_deriv ?_
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, neg_mul, mul_neg]
    abel
  have hfn : (fun t : ℝ ↦ (NormedSpace.exp (-t • N.laplacianMatrix) * resistanceMatrix N *
      NormedSpace.exp (-t • N.laplacianMatrix)) i j) =
      fun t : ℝ ↦ ⟪ei, (NormedSpace.exp (-t • L) * R * NormedSpace.exp (-t • L)) ej⟫_ℝ := by
    funext t
    rw [← inner_single_toEuclideanCLM (NormedSpace.exp (-t • N.laplacianMatrix) *
      resistanceMatrix N * NormedSpace.exp (-t • N.laplacianMatrix)) i j, map_mul, map_mul,
      toEuclideanCLM_exp_real, map_smul]
  have hderiv := (hasDerivAt_const (0 : ℝ) ei).inner ℝ (hmat.clm_apply (hasDerivAt_const 0 ej))
  have hop : -(L * R + R * L) = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (-(N.laplacianMatrix * resistanceMatrix N + resistanceMatrix N * N.laplacianMatrix)) := by
    rw [map_neg, map_add, map_mul, map_mul]
  rw [hfn]; refine hderiv.congr_deriv ?_
  simp only [inner_zero_left, map_zero, add_zero]
  change ⟪ei, (-(L * R + R * L)) ej⟫_ℝ = _
  rw [hop, inner_single_toEuclideanCLM]; rfl

private lemma hasDerivAt_avgResistanceDist_heatDiffusion {N : ResistorNetwork V}
    (hconn : N.Connected) (i j : V) : HasDerivAt (fun t : ℝ ↦
      avgResistanceDist N (heatDiffusionDistribution N t i) (heatDiffusionDistribution N t j))
      (if i = j then 4 * (1 - nodeCurvature N i)
      else -2 * (nodeCurvature N i + nodeCurvature N j)) 0 := by
  have hcongr : (fun t : ℝ ↦ avgResistanceDist N (heatDiffusionDistribution N t i)
      (heatDiffusionDistribution N t j)) = fun t : ℝ ↦
        (NormedSpace.exp (-t • N.laplacianMatrix) * resistanceMatrix N *
          NormedSpace.exp (-t • N.laplacianMatrix)) i j :=
    funext fun t ↦ avgResistanceDist_heatDiffusion N t i j
  have hval : -(N.laplacianMatrix * resistanceMatrix N +
      resistanceMatrix N * N.laplacianMatrix) i j =
      if i = j then 4 * (1 - nodeCurvature N i)
      else -2 * (nodeCurvature N i + nodeCurvature N j) := by
    rw [laplacianMatrix_mul_resistanceMatrix hconn, resistanceMatrix_mul_laplacianMatrix hconn]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      nodeCurvatureVec_apply, mul_one, one_mul]
    split_ifs with hij
    · subst hij; simp only [Matrix.one_apply_eq]; ring
    · simp only [Matrix.one_apply_ne hij]; ring
  rw [hcongr, ← hval]; exact hasDerivAt_heat_sandwich N i j

/-- **Node curvature via average resistance distance:** on connected `N`,
`1 - (1 / (4t)) 𝔼(ω_{N_t M_t}) → p_i` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_nodeCurvature_of_avgResistanceDist {N : ResistorNetwork V} (hconn : N.Connected)
    (i : V) :
    Tendsto
      (fun t : ℝ ↦ 1 - (1 / (4 * t)) *
        avgResistanceDist N (heatDiffusionDistribution N t i) (heatDiffusionDistribution N t i))
      (𝓝[≠] 0) (𝓝 (nodeCurvature N i)) := by
  have hderiv := hasDerivAt_avgResistanceDist_heatDiffusion hconn i i
  simp only [↓reduceIte, hasDerivAt_iff_tendsto_slope] at hderiv
  have h0 : avgResistanceDist N (heatDiffusionDistribution N 0 i)
      (heatDiffusionDistribution N 0 i) = 0 := by rw [avgResistanceDist_heatDiffusion]; simp
  have hlim : Tendsto (fun x : ℝ ↦ 1 - (1 / 4 : ℝ) * x)
      (𝓝 (4 * (1 - nodeCurvature N i))) (𝓝 (nodeCurvature N i)) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - (1 / 4 : ℝ) * x) := by fun_prop
    convert hcont.continuousAt.tendsto using 2; ring
  refine (hlim.comp hderiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, slope_def_module, sub_zero, h0, smul_eq_mul]; field_simp [ht]

/-- **Diffusion variance curvature limit:** on connected `N`,
`1 - (1 / (2t)) var(ρ_{t, i}) → p_i` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_nodeCurvature_of_distributionVariance {N : ResistorNetwork V} (hconn : N.Connected)
    (i : V) : Tendsto
      (fun t : ℝ ↦ 1 - (1 / (2 * t)) *
        distributionVariance N (heatDiffusionDistribution N t i))
      (𝓝[≠] 0) (𝓝 (nodeCurvature N i)) := by
  refine (tendsto_nodeCurvature_of_avgResistanceDist hconn i).congr fun t ↦ ?_
  rw [distributionVariance_eq_half_avgResistanceDist]; ring

/-- **Link curvature via average resistance distance:** for `i ≠ j` in connected `N`,
`(1 / t) (1 - 𝔼(ω_{N_t M_t}) / ω_{ij}) → 2 (p_i + p_j) / ω_{ij}` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_linkCurvature_of_avgResistanceDist {N : ResistorNetwork V} (hconn : N.Connected)
    {i j : V} (hij : i ≠ j) :
    Tendsto (fun t : ℝ ↦ (1 / t) * (1 - avgResistanceDist N (heatDiffusionDistribution N t i)
        (heatDiffusionDistribution N t j) / N.effectiveResistance i j))
      (𝓝[≠] 0) (𝓝 (2 * (nodeCurvature N i + nodeCurvature N j) /
        N.effectiveResistance i j)) := by
  have hderiv := hasDerivAt_avgResistanceDist_heatDiffusion hconn i j
  simp only [hij, ↓reduceIte, hasDerivAt_iff_tendsto_slope] at hderiv
  have h0 : avgResistanceDist N (heatDiffusionDistribution N 0 i)
      (heatDiffusionDistribution N 0 j) = N.effectiveResistance i j := by
    rw [avgResistanceDist_heatDiffusion]; simp
  have hR : N.effectiveResistance i j ≠ 0 :=
    (N.effectiveResistance_pos_of_ne_of_reachable hij (hconn.preconnected i j)).ne'
  have hlim : Tendsto (fun x : ℝ ↦ -(N.effectiveResistance i j)⁻¹ * x)
      (𝓝 (-2 * (nodeCurvature N i + nodeCurvature N j)))
      (𝓝 (2 * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j)) := by
    have hcont : Continuous (fun x : ℝ ↦ -(N.effectiveResistance i j)⁻¹ * x) := by fun_prop
    convert hcont.continuousAt.tendsto using 2; ring
  refine (hlim.comp hderiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, slope_def_module, sub_zero, h0, smul_eq_mul]
  field_simp [ht, hR]; ring

/-- Link-curvature specialization on active edges `N.supportGraph.Adj i j`:
`(1 / t) (1 - 𝔼(ω_{N_t M_t}) / ω_{ij}) → κ_{ij}` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_linkCurvature_of_adj {N : ResistorNetwork V} (hconn : N.Connected) {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    Tendsto (fun t : ℝ ↦ (1 / t) * (1 - avgResistanceDist N (heatDiffusionDistribution N t i)
        (heatDiffusionDistribution N t j) / N.effectiveResistance i j))
      (𝓝[≠] 0) (𝓝 (linkCurvature N i j)) := by
  rw [linkCurvature_eq_of_adj hadj]
  exact tendsto_linkCurvature_of_avgResistanceDist hconn hadj.ne

end HeatAndAverageDistance

/-! ### 5. Intended-Domain Witnesses and Source Discrepancy Disproofs -/

section Witnesses

private lemma effRes_fin {n : ℕ} (N : ResistorNetwork (Fin n)) (s t : Fin n) (φ : Fin n → ℝ)
    (h : ∀ x : Fin n, ∑ y : Fin n, N.conductance x y * (φ x - φ y) = unitDemand s t x) :
    N.effectiveResistance s t = φ s - φ t :=
  N.effectiveResistance_eq_of_isUnitPotential fun x ↦ by rw [N.netCurrent_apply]; exact h x

private lemma fin3_quad_eval (N : ResistorNetwork (Fin 3)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (resistanceMatrix N).mulVec v =
      2 * (v 0 * v 1 * N.effectiveResistance 0 1 + v 0 * v 2 * N.effectiveResistance 0 2 +
        v 1 * v 2 * N.effectiveResistance 1 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, resistanceMatrix_apply,
    N.effectiveResistance_self, N.effectiveResistance_symm 1 0, N.effectiveResistance_symm 2 0,
    N.effectiveResistance_symm 2 1]; ring

private lemma fin4_quad_eval (N : ResistorNetwork (Fin 4)) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (resistanceMatrix N).mulVec v =
      2 * (v 0 * v 1 * N.effectiveResistance 0 1 + v 0 * v 2 * N.effectiveResistance 0 2 +
        v 0 * v 3 * N.effectiveResistance 0 3 + v 1 * v 2 * N.effectiveResistance 1 2 +
        v 1 * v 3 * N.effectiveResistance 1 3 + v 2 * v 3 * N.effectiveResistance 2 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, resistanceMatrix_apply,
    N.effectiveResistance_self, N.effectiveResistance_symm 1 0, N.effectiveResistance_symm 2 0,
    N.effectiveResistance_symm 2 1, N.effectiveResistance_symm 3 0,
    N.effectiveResistance_symm 3 1, N.effectiveResistance_symm 3 2]; ring

/-- Path graph `P_3` witness verifying `Q Ω`, `σ² = 1/2`, Bapat's `Ω⁻¹`, Fiedler's circumsphere,
variational maximization, heat limits, and the two concrete inequalities:
1. The transposed expression `Q Ω = -2 I + 2 u pᵀ` fails at entry `(0, 1)` (`1 ≠ 0`);
2. Fixing `i = 0` and `x = 2` in `(1 / 4) ∑_{j ~ i} c_{ij} (ω_{ix} - ω_{jx})²` gives
   `1 / 4 ≠ 1 / 2 = σ²`, whereas summing over all edges gives `σ²`. -/
theorem exists_P3_curvature_and_errata_witness :
    let w : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
    N.Connected ∧ nodeCurvature N 0 = 1 / 2 ∧ nodeCurvature N 1 = 0 ∧
      nodeCurvature N 2 = 1 / 2 ∧ sigmaSq N = 1 / 2 ∧
      N.laplacianMatrix * resistanceMatrix N ≠ (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (nodeCurvatureVec N) ∧
      (1 / 4 : ℝ) * ∑ j : Fin 3,
          N.conductance 0 j * (N.effectiveResistance 0 2 - N.effectiveResistance j 2) ^ 2 ≠
        sigmaSq N ∧
      (∀ x : Fin 3, sigmaSq N = (1 / 8 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        N.conductance i j * (N.effectiveResistance i x - N.effectiveResistance j x) ^ 2) ∧
      (resistanceMatrix N)⁻¹ = -(1 / 2 : ℝ) • N.laplacianMatrix +
        (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N) ∧
      (∀ i : Fin 3,
        ‖fiedlerLinearExtension N (nodeCurvatureVec N) - fiedlerEmbedding N i‖ ^ 2 = 1 / 2) ∧
      distributionVariance N (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) < sigmaSq N ∧
      Tendsto (fun t : ℝ ↦ 1 - (1 / (4 * t)) *
        avgResistanceDist N (heatDiffusionDistribution N t 1)
          (heatDiffusionDistribution N t 1)) (𝓝[≠] 0) (𝓝 0) := by
  classical
  let w : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj12 : N.supportGraph.Adj 1 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj02 : ¬ N.supportGraph.Adj 0 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hconn : N.Connected := by
    rw [ResistorNetwork.connected_iff]; refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr : ∀ x : Fin 3, N.supportGraph.Reachable x 1 := fun x ↦ by
      fin_cases x <;> [exact hadj01.reachable; exact .rfl; exact hadj12.symm.reachable]
    exact (hr u).trans (hr v).symm
  have hR01 : N.effectiveResistance 0 1 = 1 := by
    rw [effRes_fin N 0 1 (fun | 0 => 1 | 1 => 0 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 1 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 | 1 => 1 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hR02 : N.effectiveResistance 0 2 = 2 := by
    rw [effRes_fin N 0 2 (fun | 0 => 2 | 1 => 1 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hrel02 : relativeResistance N 0 2 = 0 := relativeResistance_eq_zero_of_not_adj hnadj02
  have hp0 : nodeCurvature N 0 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_self N,
      relativeResistance_def N, hR01, hrel02]; simp [N, w]; norm_num
  have hp1 : nodeCurvature N 1 = 0 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_symm N 1 0,
      relativeResistance_self N, relativeResistance_def N, relativeResistance_def N, hR01, hR12]
    simp [N, w]; norm_num
  have hp2 : nodeCurvature N 2 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_symm N 2 0,
      hrel02, relativeResistance_symm N 2 1, relativeResistance_def N, hR12,
      relativeResistance_self N]; simp [N, w]; norm_num
  have hsig : sigmaSq N = 1 / 2 := by
    rw [sigmaSq_def, fin3_quad_eval]
    simp only [nodeCurvatureVec_apply, hp0, hp1, hp2, hR01, hR02, hR12]; norm_num
  have herr_QOmega : N.laplacianMatrix * resistanceMatrix N ≠
      (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (nodeCurvatureVec N) := by
    intro heq; have h01 := congrFun (congrFun heq 0) 1
    rw [laplacianMatrix_mul_resistanceMatrix hconn] at h01
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), Matrix.vecMulVec_apply,
      nodeCurvatureVec_apply, smul_eq_mul, mul_one, one_mul, hp0, hp1] at h01
    norm_num at h01
  have herr_sig : (1 / 4 : ℝ) * ∑ j : Fin 3,
        N.conductance 0 j * (N.effectiveResistance 0 2 - N.effectiveResistance j 2) ^ 2 ≠
      sigmaSq N := by
    rw [Fin.sum_univ_three, N.conductance_self, zero_mul, zero_add, hR02, hR12,
      N.effectiveResistance_self, hsig]; simp only [N, w]; norm_num
  have hvar_lt : distributionVariance N (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) < sigmaSq N := by
    rw [distributionVariance_def, fin3_quad_eval, hR01, hR02, hR12, hsig]; norm_num
  have hheat := tendsto_nodeCurvature_of_avgResistanceDist hconn 1; rw [hp1] at hheat
  exact ⟨hconn, hp0, hp1, hp2, hsig, herr_QOmega, herr_sig,
    fun x ↦ sigmaSq_eq_eighth_sum_sq hconn x, resistanceMatrix_inv_eq_bapat hconn (by decide),
    fun i ↦ by rw [norm_fiedlerLinearExtension_nodeCurvatureVec_sub_sq hconn i, hsig],
    hvar_lt, hheat⟩

/-- Weighted triangle witness (`w(0,1)=1, w(0,2)=2, w(1,2)=3`) verifying `Q Ω`, `σ² = 15 / 121`,
Bapat's `Ω⁻¹`, Fiedler's hyperacute normals and circumsphere, strict variational gap, and
heat-diffusion curvature limits. -/
theorem exists_weighted_triangle_heat_variance_witness :
    let w : Sym2 (Fin 3) → ℝ := fun e ↦
      if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
    N.Connected ∧ sigmaSq N = 15 / 121 ∧ N.laplacianMatrix * resistanceMatrix N =
        (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (2 : ℝ) • Matrix.vecMulVec (nodeCurvatureVec N) (fun _ : Fin 3 ↦ (1 : ℝ)) ∧
      (resistanceMatrix N)⁻¹ = -(1 / 2 : ℝ) • N.laplacianMatrix +
        (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N) ∧
      (∀ i j : Fin 3, i ≠ j →
        ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ = -N.conductance i j) ∧
      (∀ i : Fin 3,
        ‖fiedlerLinearExtension N (nodeCurvatureVec N) - fiedlerEmbedding N i‖ ^ 2 =
          15 / 121) ∧
      distributionVariance N (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) < sigmaSq N ∧
      Tendsto (fun t : ℝ ↦
        1 - (1 / (2 * t)) * distributionVariance N (heatDiffusionDistribution N t 0))
        (𝓝[≠] 0) (𝓝 (9 / 22)) ∧
      Tendsto (fun t : ℝ ↦ (1 / t) * (1 - avgResistanceDist N (heatDiffusionDistribution N t 0)
        (heatDiffusionDistribution N t 1) / N.effectiveResistance 0 1)) (𝓝[≠] 0)
        (𝓝 (17 / 5)) := by
  classical
  let w : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
  obtain ⟨hconn, hR01, hR02, hR12, _, _, _, hp0, hp1, hp2, hk01, _, _, _⟩ :=
    exists_weighted_triangle_curvature_witness
  have hsig : sigmaSq N = 15 / 121 := by
    rw [sigmaSq_def, fin3_quad_eval]
    simp only [nodeCurvatureVec_apply]
    rw [hp0, hp1, hp2, hR01, hR02, hR12]; norm_num
  have hvar_lt : distributionVariance N (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) < sigmaSq N := by
    rw [distributionVariance_def, fin3_quad_eval, hsig, hR01, hR02, hR12]; norm_num
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hheat0 := tendsto_nodeCurvature_of_distributionVariance hconn 0; rw [hp0] at hheat0
  have hheat01 := tendsto_linkCurvature_of_adj hconn hadj01; rw [hk01] at hheat01
  exact ⟨hconn, hsig, laplacianMatrix_mul_resistanceMatrix hconn,
    resistanceMatrix_inv_eq_bapat hconn (by decide),
    fun i j hij ↦ inner_fiedlerFacetNormal_of_ne N hij,
    fun i ↦ by rw [norm_fiedlerLinearExtension_nodeCurvatureVec_sub_sq hconn i, hsig],
    hvar_lt, hheat0, hheat01⟩

/-- `Fin 4` triangle-plus-bridge witness (triangle `{0,1,2}` of conductance `2`, bridge `{2,3}`
of conductance `3`, where `p_2 = -1/6 < 0`), verifying `Q Ω`, `σ² = 7 / 36`, Bapat's `Ω⁻¹`,
Steinerberger's equilibrium solution, Fiedler's hyperacute simplex and circumsphere, variational
maximization (`p` lies outside the probability simplex yet maximizes variance over unit-sum
vectors), and heat-diffusion limits at both negative-curvature node `2` and active links. -/
theorem exists_fin4_bridge_heat_variance_witness :
    let w : Sym2 (Fin 4) → ℝ := fun e ↦
      if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) then 2 else if e = s(2, 3) then 3 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
    N.Connected ∧ nodeCurvature N 2 = -1 / 6 ∧ sigmaSq N = 7 / 36 ∧
      N.laplacianMatrix * resistanceMatrix N = (-2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        (2 : ℝ) • Matrix.vecMulVec (nodeCurvatureVec N) (fun _ : Fin 4 ↦ (1 : ℝ)) ∧
      (resistanceMatrix N)⁻¹ = -(1 / 2 : ℝ) • N.laplacianMatrix +
        (2 * sigmaSq N)⁻¹ • Matrix.vecMulVec (nodeCurvatureVec N) (nodeCurvatureVec N) ∧
      (resistanceMatrix N).mulVec ((2 * sigmaSq N)⁻¹ • nodeCurvatureVec N) =
        (fun _ : Fin 4 ↦ (1 : ℝ)) ∧
      (∀ i : Fin 4,
        ‖fiedlerLinearExtension N (nodeCurvatureVec N) - fiedlerEmbedding N i‖ ^ 2 = 7 / 36) ∧
      (∀ i j : Fin 4, i ≠ j → ⟪fiedlerFacetNormal N i, fiedlerFacetNormal N j⟫_ℝ ≤ 0) ∧
      distributionVariance N (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) < sigmaSq N ∧
      Tendsto (fun t : ℝ ↦ 1 - (1 / (4 * t)) *
        avgResistanceDist N (heatDiffusionDistribution N t 2)
          (heatDiffusionDistribution N t 2)) (𝓝[≠] 0) (𝓝 (-1 / 6)) ∧
      Tendsto (fun t : ℝ ↦ (1 / t) * (1 - avgResistanceDist N (heatDiffusionDistribution N t 2)
        (heatDiffusionDistribution N t 3) / N.effectiveResistance 2 3)) (𝓝[≠] 0) (𝓝 2) := by
  classical
  let w : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) then 2 else if e = s(2, 3) then 3 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  have hadj02 : N.supportGraph.Adj 0 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj12 : N.supportGraph.Adj 1 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj23 : N.supportGraph.Adj 2 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj03 : ¬ N.supportGraph.Adj 0 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj13 : ¬ N.supportGraph.Adj 1 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hconn : N.Connected := by
    rw [ResistorNetwork.connected_iff]; refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr : ∀ x : Fin 4, N.supportGraph.Reachable x 2 := fun x ↦ by
      fin_cases x <;> [exact hadj02.reachable; exact hadj12.reachable; exact .rfl;
        exact hadj23.symm.reachable]
    exact (hr u).trans (hr v).symm
  have hR01 : N.effectiveResistance 0 1 = 1 / 3 := by
    rw [effRes_fin N 0 1 (fun | 0 => 1 / 3 | 1 => 0 | 2 => 1 / 6 | 3 => 1 / 6) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR02 : N.effectiveResistance 0 2 = 1 / 3 := by
    rw [effRes_fin N 0 2 (fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 1 / 3 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR23 : N.effectiveResistance 2 3 = 1 / 3 := by
    rw [effRes_fin N 2 3 (fun | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 1 / 3 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hR03 : N.effectiveResistance 0 3 = 2 / 3 := by
    rw [effRes_fin N 0 3 (fun | 0 => 2 / 3 | 1 => 1 / 2 | 2 => 1 / 3 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR13 : N.effectiveResistance 1 3 = 2 / 3 := by
    rw [effRes_fin N 1 3 (fun | 0 => 1 / 2 | 1 => 2 / 3 | 2 => 1 / 3 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hrel03 : relativeResistance N 0 3 = 0 := relativeResistance_eq_zero_of_not_adj hnadj03
  have hrel13 : relativeResistance N 1 3 = 0 := relativeResistance_eq_zero_of_not_adj hnadj13
  have hp0 : nodeCurvature N 0 = 1 / 3 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_self N,
      relativeResistance_def N, relativeResistance_def N, hR01, hR02, hrel03]
    simp [N, w]; norm_num
  have hp1 : nodeCurvature N 1 = 1 / 3 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 1 0,
      relativeResistance_self N, relativeResistance_def N, relativeResistance_def N, hR01, hR12,
      hrel13]; simp [N, w]; norm_num
  have hp2 : nodeCurvature N 2 = -1 / 6 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 2 0,
      relativeResistance_symm N 2 1, relativeResistance_self N, relativeResistance_def N,
      relativeResistance_def N, relativeResistance_def N, hR02, hR12, hR23]
    simp [N, w]; norm_num
  have hp3 : nodeCurvature N 3 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 3 0,
      relativeResistance_symm N 3 1, relativeResistance_symm N 3 2, hrel03, hrel13,
      relativeResistance_def N, hR23, relativeResistance_self N]; simp [N, w]; norm_num
  have hsig : sigmaSq N = 7 / 36 := by
    rw [sigmaSq_def, fin4_quad_eval]
    simp only [nodeCurvatureVec_apply, hp0, hp1, hp2, hp3, hR01, hR02, hR03, hR12,
      hR13, hR23]; norm_num
  have hvar_lt : distributionVariance N (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) < sigmaSq N := by
    rw [distributionVariance_def, fin4_quad_eval, hR01, hR02, hR03, hR12, hR13,
      hR23, hsig]; norm_num
  have hheat2 := tendsto_nodeCurvature_of_avgResistanceDist hconn 2; rw [hp2] at hheat2
  have hheat23 : Tendsto (fun t : ℝ ↦ (1 / t) * (1 - avgResistanceDist N
      (heatDiffusionDistribution N t 2) (heatDiffusionDistribution N t 3) /
      N.effectiveResistance 2 3)) (𝓝[≠] 0) (𝓝 2) := by
    have h0 := tendsto_linkCurvature_of_adj hconn hadj23
    convert h0 using 2; rw [linkCurvature_eq_of_adj hadj23, hp2, hp3, hR23]; norm_num
  exact ⟨hconn, hp2, hsig, laplacianMatrix_mul_resistanceMatrix hconn,
    resistanceMatrix_inv_eq_bapat hconn (by decide),
    resistanceMatrix_mulVec_inv_two_mul_sigmaSq_smul_nodeCurvatureVec hconn (by decide),
    fun i ↦ by rw [norm_fiedlerLinearExtension_nodeCurvatureVec_sub_sq hconn i, hsig],
    fun i j hij ↦ inner_fiedlerFacetNormal_nonpos_of_ne N hij, hvar_lt, hheat2, hheat23⟩

end Witnesses

attribute [nolint defsWithUnderscore]
  resistanceMatrix nodeCurvatureVec sigmaSq avgResistanceDist IsGraphDistribution
  distributionVariance fiedlerEmbedding fiedlerFacetNormal fiedlerLinearExtension
  heatDiffusionDistribution

end Papers.arxiv_2201_06385

end
