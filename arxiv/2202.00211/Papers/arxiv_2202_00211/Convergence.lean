module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v3),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00211.Algorithm

/-!
# Convergence Analysis of GNNRank Proximal Gradient Steps

This module formalizes the convergence guarantees for Algorithm 1 (`algo:proximal`) from
Section 3.7 and Appendix C of Yixuan He, Quan Gan, David Wipf, Gesine Reinert, Junchi Yan, and
Mihai Cucuringu, *"GNNRank: Learning Global Rankings from Pairwise Comparisons via Directed Graph
Neural Networks"* (`arXiv:2202.00211v3`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Laplacian Rayleigh & eigenvalue bounds on $[0, 2(n - 1)]$** (Appendix C, lines 876–877):
  `Papers.arxiv_2202_00211.graphLaplacian_quadForm_nonneg`,
  `Papers.arxiv_2202_00211.graphLaplacian_quadForm_le`,
  `Papers.arxiv_2202_00211.reducedMatrix_graphLaplacian_quadForm_mem_Icc`,
  `Papers.arxiv_2202_00211.reducedMatrix_graphLaplacian_eig_mem_Icc`,
  `Papers.arxiv_2202_00211.tangentEigenvalues_reducedMatrix_graphLaplacian_mem_Icc`.
- **Spectral characterization of strict local minima of Problem (5)** (Appendix C, line 891):
  `Papers.arxiv_2202_00211.strictLocalMinOn_problem5_iff_spectral_gap`.
- **Theorem C.1 (`thm:convergence_appendix`)** (Appendix C, lines 830–834):
  `Papers.arxiv_2202_00211.pgdContractionRate_lt_one_of_strictLocalMinOn`,
  `Papers.arxiv_2202_00211.theoremC1_reduced`,
  `Papers.arxiv_2202_00211.theoremC1_proximalLoop`,
  `Papers.arxiv_2202_00211.theoremC1_proximalGradientSteps`.
- **Theorem 3.1 & Theorem C.2 (`thm:convergence`, `thm:convergence_main_result_appendix`)**
  (Section 3.7, lines 475–481 & Appendix C, lines 868–874):
  `Papers.arxiv_2202_00211.theorem3_1_reduced`,
  `Papers.arxiv_2202_00211.theorem3_1_proximalLoop`,
  `Papers.arxiv_2202_00211.theorem3_1_proximalGradientSteps`.
- **Non-vacuity on a concrete 3-node Gaussian RBF graph**:
  `Papers.arxiv_2202_00211.witnessEmbedding`,
  `Papers.arxiv_2202_00211.witnessFiedlerVec_isStrictLocalMinOn`,
  `Papers.arxiv_2202_00211.witness_theorem3_1_jointly_inhabited`.

## Source correspondence

Corresponds to `icml_arxiv.tex`:
- Section 3.7 (, lines 475–481) and Appendix C
  (, lines 868–874):
  `theorem3_1_reduced`, `theorem3_1_proximalLoop`, `theorem3_1_proximalGradientSteps`.
- Appendix C (, lines 830–834):
  `pgdContractionRate_lt_one_of_strictLocalMinOn`, `theoremC1_reduced`,
  `theoremC1_proximalLoop`, `theoremC1_proximalGradientSteps`.
- Appendix C (eigenvalue range $[0, 2(n - 1)]$, lines 876–877, and Fiedler multiplicity-1
  remark, line 891): `graphLaplacian_quadForm_le`,
  `tangentEigenvalues_reducedMatrix_graphLaplacian_mem_Icc`,
  `strictLocalMinOn_problem5_iff_spectral_gap`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00211

/-! ### 1. Laplacian Quadratic Form and Eigenvalue Bounds on `[0, 2(n - 1)]` -/

section LaplacianBounds

/-- For any symmetric entrywise-nonnegative similarity matrix $\mathbf{S}$, the combinatorial
Laplacian quadratic form $\mathbf{x}^\top \mathbf{L} \mathbf{x}$ is nonnegative. -/
theorem graphLaplacian_quadForm_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hnonneg : ∀ i j, 0 ≤ S i j) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ x.ofLp ⬝ᵥ (graphLaplacian S *ᵥ x.ofLp) := by
  rw [graphLaplacian_quadForm_eq_sum_sq hS x]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hnonneg i j) (sq_nonneg _))

/-- For any symmetric similarity matrix $\mathbf{S} \in \mathbb{R}^{n \times n}$ ($n = m + 1$)
with entries in $[0, 1]$, the combinatorial Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$
satisfies $\mathbf{x}^\top \mathbf{L} \mathbf{x} \le 2(n - 1)\|\mathbf{x}\|_2^2$
(Appendix C, line 876). -/
theorem graphLaplacian_quadForm_le {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsSymm) (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x.ofLp ⬝ᵥ (graphLaplacian S *ᵥ x.ofLp) ≤ 2 * (m : ℝ) * ‖x‖ ^ 2 := by
  rw [graphLaplacian_quadForm_eq_sum_sq hS x]
  have hinner_bound : ∀ i : Fin (m + 1),
      ∑ j : Fin (m + 1), S i j * (x i - x j) ^ 2 ≤
        2 * ∑ j ∈ Finset.univ.erase i, (x i ^ 2 + x j ^ 2) := by
    intro i
    have hsplit : ∑ j : Fin (m + 1), S i j * (x i - x j) ^ 2 =
        S i i * (x i - x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, S i j * (x i - x j) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ S i j * (x i - x j) ^ 2)
        (Finset.mem_univ i)).symm
    rw [hsplit, sub_self, sq, mul_zero, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : S i j * (x i - x j) ^ 2 ≤ 1 * (x i - x j) ^ 2 :=
      mul_le_mul_of_nonneg_right (hS_bounds i j).2 (sq_nonneg _)
    have h2 : (x i - x j) ^ 2 ≤ 2 * (x i ^ 2 + x j ^ 2) := by
      nlinarith [sq_nonneg (x i + x j)]
    linarith
  have herase_eval : ∀ i : Fin (m + 1),
      ∑ j ∈ Finset.univ.erase i, (x i ^ 2 + x j ^ 2) =
        (m : ℝ) * x i ^ 2 + ((∑ j : Fin (m + 1), x j ^ 2) - x i ^ 2) := by
    intro i
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    · have hsum_j : x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 = ∑ j : Fin (m + 1), x j ^ 2 :=
        Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i)
      linarith
  have hsum_all : ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, (x i ^ 2 + x j ^ 2) =
      2 * (m : ℝ) * ∑ j : Fin (m + 1), x j ^ 2 := by
    simp_rw [herase_eval, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have htotal : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), S i j * (x i - x j) ^ 2 ≤
      2 * (2 * (m : ℝ) * ∑ j : Fin (m + 1), x j ^ 2) := by
    calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), S i j * (x i - x j) ^ 2
        ≤ ∑ i : Fin (m + 1), 2 * ∑ j ∈ Finset.univ.erase i, (x i ^ 2 + x j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hinner_bound i
      _ = 2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, (x i ^ 2 + x j ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * (2 * (m : ℝ) * ∑ j : Fin (m + 1), x j ^ 2) := by rw [hsum_all]
  rw [EuclideanSpace.real_norm_sq_eq]
  linarith

/-- The reduced Laplacian $\widetilde{\mathbf{L}} = [\mathbf{Q}\mathbf{L}\mathbf{Q}^\top]_{2:n,2:n}$
has Rayleigh quotient in $[0, 2(n - 1)]$ whenever $\mathbf{S}$ is symmetric with entries in
$[0, 1]$ (Appendix C, line 876). -/
theorem reducedMatrix_graphLaplacian_quadForm_mem_Icc {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.IsSymm)
    (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1) (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ y.ofLp ⬝ᵥ (reducedMatrix (graphLaplacian S) *ᵥ y.ofLp) ∧
      y.ofLp ⬝ᵥ (reducedMatrix (graphLaplacian S) *ᵥ y.ofLp) ≤ 2 * (m : ℝ) * ‖y‖ ^ 2 := by
  rw [← quadForm_liftVec, ← norm_sq_liftVec]
  exact ⟨graphLaplacian_quadForm_nonneg hS (fun i j ↦ (hS_bounds i j).1) (liftVec y),
    graphLaplacian_quadForm_le hS hS_bounds (liftVec y)⟩

/-- Any eigenvalue $\rho$ of $\widetilde{\mathbf{L}}$ (equivalently, any nonzero-mode eigenvalue
of $\mathbf{L}$) lies in $[0, 2(n - 1)]$ when $\mathbf{S}$ is symmetric with entries in $[0, 1]$. -/
theorem reducedMatrix_graphLaplacian_eig_mem_Icc {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.IsSymm)
    (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ ^ 2 = 1) {ρ : ℝ} (heig : reducedMatrix (graphLaplacian S) *ᵥ y.ofLp = ρ • y.ofLp) :
    0 ≤ ρ ∧ ρ ≤ 2 * (m : ℝ) := by
  have hq := reducedMatrix_graphLaplacian_quadForm_mem_Icc hS hS_bounds y
  have hval : y.ofLp ⬝ᵥ (reducedMatrix (graphLaplacian S) *ᵥ y.ofLp) = ρ := by
    have hdot : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [heig, dotProduct_smul, smul_eq_mul, hdot, hy, mul_one]
  rw [hval, hy, mul_one] at hq
  exact hq

/-- Every tangent eigenvalue $\lambda_i(\mathbf{y}^*)$ ($1 \le i \le n - 2$) of
$\mathbf{P}\widetilde{\mathbf{L}}\mathbf{P}$ lies in $[0, 2(n - 1)]$ when $\mathbf{S}$ is
symmetric with entries in $[0, 1]$ (Appendix C, lines 876–877). -/
theorem tangentEigenvalues_reducedMatrix_graphLaplacian_mem_Icc {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.IsSymm)
    (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1) {yStar : EuclideanSpace ℝ (Fin m)}
    (hyStar : ‖yStar‖ ^ 2 = 1) (i : Fin (m - 1)) :
    let hL_red := isSymm_reducedMatrix (graphLaplacian_isSymm hS)
    0 ≤ tangentEigenvalues hL_red hyStar i ∧ tangentEigenvalues hL_red hyStar i ≤ 2 * (m : ℝ) := by
  intro hL_red
  let b := tangentEigenvectorBasis hL_red hyStar
  let wi := b i
  have hwi_norm : ‖wi.1‖ ^ 2 = 1 := by
    have h1 : ‖wi‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
    exact h1
  have hwi_quad :
      wi.1.ofLp ⬝ᵥ (reducedMatrix (graphLaplacian S) *ᵥ wi.1.ofLp) =
        tangentEigenvalues hL_red hyStar i := by
    rw [← inner_matrixOp_eq_dotProduct]
    have h1 : ⟪wi, tangentProjectedOperator (reducedMatrix (graphLaplacian S)) hyStar wi⟫_ℝ =
        tangentEigenvalues hL_red hyStar i := by
      have heig :
          tangentProjectedOperator (reducedMatrix (graphLaplacian S)) hyStar wi =
            tangentEigenvalues hL_red hyStar i • wi :=
        (isSymmetric_tangentProjectedOperator hL_red hyStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hyStar) i
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    calc ⟪wi.1, matrixOp (reducedMatrix (graphLaplacian S)) wi.1⟫_ℝ
        = ⟪tangentProj yStar wi.1, matrixOp (reducedMatrix (graphLaplacian S)) wi.1⟫_ℝ := by
          rw [tangentProj_eq_self_of_mem wi.2]
      _ = ⟪wi.1, tangentProj yStar (matrixOp (reducedMatrix (graphLaplacian S)) wi.1)⟫_ℝ :=
          (inner_tangentProj_comm yStar wi.1 _).symm
      _ = ⟪wi.1, (tangentProjectedOperator (reducedMatrix (graphLaplacian S)) hyStar wi).1⟫_ℝ :=
          rfl
      _ = ⟪wi, tangentProjectedOperator (reducedMatrix (graphLaplacian S)) hyStar wi⟫_ℝ := by
          rw [Submodule.coe_inner]
      _ = tangentEigenvalues hL_red hyStar i := h1
  have hq := reducedMatrix_graphLaplacian_quadForm_mem_Icc hS hS_bounds wi.1
  rw [hwi_quad, hwi_norm, mul_one] at hq
  exact hq

end LaplacianBounds

/-! ### 2. Strict Local Minima of Problem (5) and Spectral Gap Equivalence -/

section Problem5Equivalence

/-- Rescaling the homogeneous quadratic form on the sphere by $1 / 2$ preserves strict local
minimality. -/
theorem isStrictLocalMinOn_half_quadForm_iff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (yStar : EuclideanSpace ℝ (Fin m)) :
    Optimization.IsStrictLocalMinOn (fun y ↦ y.ofLp ⬝ᵥ (B *ᵥ y.ofLp)) {y | ‖y‖ ^ 2 = 1} yStar ↔
      Optimization.IsStrictLocalMinOn (sphereQuadObj B 0) {y | ‖y‖ ^ 2 = 1} yStar := by
  simp only [Optimization.isStrictLocalMinOn_iff, sphereQuadObj_def, inner_zero_left, sub_zero,
    inner_matrixOp_eq_dotProduct]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun y hy hys hne ↦ by linarith [hy hys hne],
    fun h ↦ h.mono fun y hy hys hne ↦ by linarith [hy hys hne]⟩

/-- **Spectral characterization of strict local minima of Problem (5)** (Appendix C, lines 844–849
and 891): for $n = m + 1 \ge 3$ and a symmetric matrix $\mathbf{L}$ with $\mathbf{L}\mathbf{1} = 0$,
a unit zero-sum eigenvector $\mathbf{r}^*$ with $\mathbf{L}\mathbf{r}^* = \rho\mathbf{r}^*$ is a
strict local minimizer of Problem (5) if and only if $\rho < \lambda_{n-2}(\mathbf{y}^*)$. -/
theorem strictLocalMinOn_problem5_iff_spectral_gap {m : ℕ} (hm : 2 ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ} (hrStar_eig : L *ᵥ rStar.ofLp = ρ • rStar.ofLp) :
    Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (L *ᵥ r.ofLp))
        {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar ↔
      ρ < tangentEigenvalues (isSymm_reducedMatrix hL)
        ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) ⟨m - 2, by omega⟩ := by
  let yStar := reduceVec rStar
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := (norm_sq_reduceVec hrStar_sum).trans hrStar_norm
  have hyStar_eig : matrixOp (reducedMatrix L) yStar = ρ • yStar := by
    have hmul : reducedMatrix L *ᵥ yStar.ofLp = ρ • yStar.ofLp :=
      (eigenvector_reduceVec_iff hL hL1 hrStar_sum ρ).mpr hrStar_eig
    ext j
    exact congr_fun hmul j
  rw [isStrictLocalMinOn_reduceVec_iff L hrStar_sum,
    isStrictLocalMinOn_half_quadForm_iff (reducedMatrix L) yStar]
  exact vuLemma2_strictLocalMin_iff_of_homogeneous (isSymm_reducedMatrix hL) hm hyStar_norm
    hyStar_eig

end Problem5Equivalence

/-! ### 3. Lifting Reduced Convergence to Ambient Score Space and Theorem C.1 -/

section TheoremC1

/-- Lifting locally uniform convergence on $\mathcal{S}^{n-2}$ (`proximalLoop`) through
`zeroCenter` and `sphereProj` (`proximalInit`) to locally uniform convergence of Algorithm 1
(`proximalGradientSteps`) in $\mathbb{R}^n$. -/
private lemma locallyUniform_proximalGradientSteps_of_proximalLoop {m : ℕ} (hm : 0 < m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {rStar : EuclideanSpace ℝ (Fin (m + 1))}
    (hrStar_norm : ‖rStar‖ ^ 2 = 1) (hrStar_sum : ∑ i, rStar i = 0) {α : ℝ}
    (hloop : ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ y₀ : EuclideanSpace ℝ (Fin m), ‖y₀‖ ^ 2 = 1 → ‖y₀ - reduceVec rStar‖ < δ →
        ∀ Γ ≥ Γ₀, ‖proximalLoop hm L (fun _ ↦ α) y₀ Γ - reduceVec rStar‖ < ε) :
    ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ r' : EuclideanSpace ℝ (Fin (m + 1)), ‖r' - rStar‖ < δ →
        ∀ Γ ≥ Γ₀, ‖proximalGradientSteps hm r' L Γ (fun _ ↦ α) - rStar‖ < ε := by
  obtain ⟨δ₀, hδ₀, hloop'⟩ := hloop
  let yStar := reduceVec rStar
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := (norm_sq_reduceVec hrStar_sum).trans hrStar_norm
  have hyStar_norm1 : ‖yStar‖ = 1 :=
    (sq_eq_one_iff.mp hyStar_norm).resolve_right (by linarith [norm_nonneg yStar])
  have hzeroCenter_rStar : zeroCenter rStar = rStar := by
    ext i
    simp [zeroCenter_apply, hrStar_sum]
  have hzeroCenter_lip : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖zeroCenter v‖ ≤ ‖v‖ := by
    intro v
    have hsq : ‖zeroCenter v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
      have hsum_id :
          ∑ i : Fin (m + 1), (v i - (∑ j, v j) / ((m + 1 : ℕ) : ℝ)) ^ 2 =
            (∑ i : Fin (m + 1), v i ^ 2) - (∑ j, v j) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hne]
        ring
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp_rw [zeroCenter_apply]
      rw [hsum_id]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) hn_pos.le)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨min (1 / 2) (δ₀ / 4), lt_min (by norm_num) (by positivity), fun ε hε ↦ ?_⟩
  obtain ⟨Γ₀, hΓ₀⟩ := hloop' ε hε
  refine ⟨Γ₀, fun r' hr'_dist Γ hΓ ↦ ?_⟩
  let u := reduceVec (zeroCenter r')
  have hu_diff : ‖u - yStar‖ ≤ ‖r' - rStar‖ := by
    have hzc : zeroCenter r' - zeroCenter rStar = zeroCenter (r' - rStar) := by
      ext i; simp [zeroCenter_apply, Finset.sum_sub_distrib]; ring
    have h1 : u - yStar = reduceVec (zeroCenter (r' - rStar)) := by
      calc u - yStar
          = reduceVec (zeroCenter r') - reduceVec (zeroCenter rStar) := by
              dsimp only [u, yStar]
              rw [hzeroCenter_rStar]
        _ = reduceVec (zeroCenter r' - zeroCenter rStar) := (reduceVec_sub _ _).symm
        _ = reduceVec (zeroCenter (r' - rStar)) := by rw [hzc]
    have hrz : reduceVec (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      ext i; simp [reduceVec_apply]
    calc ‖u - yStar‖ = ‖reduceVec (zeroCenter (r' - rStar))‖ := by rw [h1]
      _ ≤ ‖zeroCenter (r' - rStar)‖ := by
          have := dist_reduceVec_le (zeroCenter (r' - rStar)) 0
          simpa [dist_eq_norm, hrz] using this
      _ ≤ ‖r' - rStar‖ := hzeroCenter_lip (r' - rStar)
  have hu_lt_half : ‖u - yStar‖ < 1 / 2 :=
    lt_of_le_of_lt hu_diff (lt_of_lt_of_le hr'_dist (min_le_left _ _))
  have hu_norm_gt : 1 / 2 < ‖u‖ := by
    have := norm_sub_norm_le yStar u
    rw [hyStar_norm1, norm_sub_rev] at this
    linarith
  have hu_pos : 0 < ‖u‖ := lt_trans (by norm_num) hu_norm_gt
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have hinit_dist : ‖proximalInit hm r' - yStar‖ < δ₀ := by
    have hproj_eq : proximalInit hm r' - yStar =
        ‖u‖⁻¹ • (u - yStar) + (‖u‖⁻¹ - 1) • yStar := by
      rw [proximalInit_def hm r']
      change sphereProj hm u - yStar = _
      rw [sphereProj_of_ne_zero hm hu_ne, smul_sub, sub_smul, one_smul]
      abel
    have hnorm_diff : |1 - ‖u‖| ≤ ‖u - yStar‖ := by
      simpa [hyStar_norm1, abs_sub_comm] using abs_norm_sub_norm_le u yStar
    have hinv_le : ‖u‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hu_pos]
      linarith
    have hinv_sub : |‖u‖⁻¹ - 1| ≤ 2 * ‖u - yStar‖ := by
      have heq : ‖u‖⁻¹ - 1 = (1 - ‖u‖) * ‖u‖⁻¹ := by
        have hne : ‖u‖ ≠ 0 := hu_pos.ne'
        field_simp [hne]
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
      calc |1 - ‖u‖| * ‖u‖⁻¹ ≤ ‖u - yStar‖ * 2 :=
            mul_le_mul hnorm_diff hinv_le (inv_nonneg.mpr hu_pos.le) (norm_nonneg _)
        _ = 2 * ‖u - yStar‖ := by ring
    have h4 : ‖proximalInit hm r' - yStar‖ ≤ 4 * ‖u - yStar‖ := by
      calc ‖proximalInit hm r' - yStar‖
          = ‖‖u‖⁻¹ • (u - yStar) + (‖u‖⁻¹ - 1) • yStar‖ := by rw [hproj_eq]
        _ ≤ ‖‖u‖⁻¹ • (u - yStar)‖ + ‖(‖u‖⁻¹ - 1) • yStar‖ := norm_add_le _ _
        _ = ‖u‖⁻¹ * ‖u - yStar‖ + |‖u‖⁻¹ - 1| * ‖yStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
              Real.norm_eq_abs]
        _ ≤ 2 * ‖u - yStar‖ + (2 * ‖u - yStar‖) * 1 := by
            rw [hyStar_norm1]
            linarith [mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (u - yStar))]
        _ = 4 * ‖u - yStar‖ := by ring
    have hr'_δ : ‖r' - rStar‖ < δ₀ / 4 :=
      lt_of_lt_of_le hr'_dist (min_le_right _ _)
    linarith
  have hinit_sph : ‖proximalInit hm r'‖ ^ 2 = 1 := by
    rw [norm_proximalInit, one_pow]
  have hlift_dist :
      ‖proximalGradientSteps hm r' L Γ (fun _ ↦ α) - rStar‖ =
        ‖proximalLoop hm L (fun _ ↦ α) (proximalInit hm r') Γ - yStar‖ := by
    rw [proximalGradientSteps_def]
    dsimp only [yStar]
    conv_lhs => rw [← liftVec_reduceVec hrStar_sum, ← liftVec_sub, norm_liftVec]
  rw [hlift_dist]
  exact hΓ₀ (proximalInit hm r') hinit_sph hinit_dist Γ hΓ

/-- Under strict local minimality of $\mathbf{r}^*$ for Problem (5), any step size $\beta > 0$
satisfying $\beta(\lambda_1 + \rho) < 2$ automatically satisfies $\rho_\beta < 1$. -/
theorem pgdContractionRate_lt_one_of_strictLocalMinOn {m : ℕ} (hm : 2 ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ} (hrStar_eig : L *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (L *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {β : ℝ} (hβ : 0 < β)
    (hβ_sum : β * (tangentEigenvalues (isSymm_reducedMatrix hL)
      ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) ⟨0, by omega⟩ + ρ) < 2) :
    pgdContractionRate (isSymm_reducedMatrix hL)
      ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) β ρ < 1 := by
  let hL_red := isSymm_reducedMatrix hL
  let yStar := reduceVec rStar
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := (norm_sq_reduceVec hrStar_sum).trans hrStar_norm
  have hgap : ρ < tangentEigenvalues hL_red hyStar_norm ⟨m - 2, by omega⟩ :=
    (strictLocalMinOn_problem5_iff_spectral_gap hm hL hL1 hrStar_norm hrStar_sum hrStar_eig).mp
      hrStar_strict
  have hle_top : tangentEigenvalues hL_red hyStar_norm ⟨m - 2, by omega⟩ ≤
      tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ :=
    tangentEigenvalues_antitone hL_red hyStar_norm (Fin.le_def.mpr (Nat.zero_le _))
  have hρ_lt_top : ρ < tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ :=
    lt_of_lt_of_le hgap hle_top
  have hβρ : β * ρ < 1 := by
    have hmul : β * (ρ + ρ) < β * (tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ + ρ) :=
      mul_lt_mul_of_pos_left (by linarith) hβ
    linarith
  exact (pgdContractionRate_lt_one_iff hL_red hyStar_norm hm hβ hβρ hgap).mpr hβ_sum

/-- **Theorem C.1 (`thm:convergence_appendix`, Appendix C, lines 830–834)** in reduced
coordinates (with $\beta = 2\alpha$ as in the proof of Theorem C.1, line 836):
if $\mathbf{r}^*$ is a unit zero-sum eigenvector of $\mathbf{L}$ with eigenvalue $\rho$ that is a
strict local minimizer of Problem (5), and if $\alpha > 0$ and $\alpha(\lambda_1 + \rho) < 1$
(which automatically implies $\rho_\alpha < 1$ by `pgdContractionRate_lt_one_of_strictLocalMinOn`),
then PGD with step size $2\alpha$ converges locally uniformly to
$\mathbf{y}^* = [\mathbf{Q}\mathbf{r}^*]_{2:n}$ on $\mathcal{S}^{n-2}$. -/
theorem theoremC1_reduced {m : ℕ} (hm : 2 ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ} (hrStar_eig : L *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (L *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα : 0 < α)
    (hα_sum : α * (tangentEigenvalues (isSymm_reducedMatrix hL)
      ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) ⟨0, by omega⟩ + ρ) < 1) :
    LocallyUniformPGD (by omega) (reducedMatrix L) 0 (reduceVec rStar) (2 * α) := by
  let hL_red := isSymm_reducedMatrix hL
  let yStar := reduceVec rStar
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := (norm_sq_reduceVec hrStar_sum).trans hrStar_norm
  have hgap : ρ < tangentEigenvalues hL_red hyStar_norm ⟨m - 2, by omega⟩ :=
    (strictLocalMinOn_problem5_iff_spectral_gap hm hL hL1 hrStar_norm hrStar_sum hrStar_eig).mp
      hrStar_strict
  have hstat : matrixOp (reducedMatrix L) yStar - 0 = ρ • yStar := by
    rw [sub_zero]
    ext j
    exact congr_fun ((eigenvector_reduceVec_iff hL hL1 hrStar_sum ρ).mpr hrStar_eig) j
  exact vuThm1_locallyUniform hL_red hm hyStar_norm hstat hgap (by positivity) (by linarith)

/-- **Theorem C.1 (`thm:convergence_appendix`)** for Algorithm 1's `/ n`-scaled `proximalLoop`:
when $\alpha > 0$ and $\frac{\alpha}{n}(\lambda_1 + \rho) < 1$ (which automatically implies
$\rho_{\alpha/n} < 1$), `proximalLoop` converges locally uniformly to $\mathbf{y}^*$. -/
theorem theoremC1_proximalLoop {m : ℕ} (hm : 2 ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ} (hrStar_eig : L *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (L *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα : 0 < α)
    (hα_sum : (α / ((m + 1 : ℕ) : ℝ)) * (tangentEigenvalues (isSymm_reducedMatrix hL)
      ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) ⟨0, by omega⟩ + ρ) < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ y₀ : EuclideanSpace ℝ (Fin m), ‖y₀‖ ^ 2 = 1 → ‖y₀ - reduceVec rStar‖ < δ →
        ∀ Γ ≥ Γ₀, ‖proximalLoop (by omega) L (fun _ ↦ α) y₀ Γ - reduceVec rStar‖ < ε := by
  obtain ⟨δ, hδ, hconv⟩ := theoremC1_reduced hm hL hL1 hrStar_norm hrStar_sum hrStar_eig
    hrStar_strict (div_pos hα (by positivity)) hα_sum
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  obtain ⟨Γ₀, hΓ₀⟩ := hconv ε hε
  refine ⟨Γ₀, fun y₀ hy₀ hdist Γ hΓ ↦ ?_⟩
  rw [proximalLoop_const_eq_pgdIter, mul_div_assoc]
  exact hΓ₀ y₀ hy₀ hdist Γ hΓ

/-- **Theorem C.1 (`thm:convergence_appendix`)** for Algorithm 1 (`proximalGradientSteps`) in
the ambient score space $\mathbb{R}^n$: when $\alpha > 0$ and $\frac{\alpha}{n}(\lambda_1 + \rho)
< 1$, Algorithm 1 converges locally uniformly to $\mathbf{r}^*$ for all initial score vectors
$\mathbf{r}' \in \mathbb{R}^n$ in a neighborhood of $\mathbf{r}^*$. -/
theorem theoremC1_proximalGradientSteps {m : ℕ} (hm : 2 ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ} (hrStar_eig : L *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (L *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα : 0 < α)
    (hα_sum : (α / ((m + 1 : ℕ) : ℝ)) * (tangentEigenvalues (isSymm_reducedMatrix hL)
      ((norm_sq_reduceVec hrStar_sum).trans hrStar_norm) ⟨0, by omega⟩ + ρ) < 1) :
    ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ r' : EuclideanSpace ℝ (Fin (m + 1)), ‖r' - rStar‖ < δ →
        ∀ Γ ≥ Γ₀, ‖proximalGradientSteps (by omega) r' L Γ (fun _ ↦ α) - rStar‖ < ε :=
  locallyUniform_proximalGradientSteps_of_proximalLoop (by omega) L hrStar_norm hrStar_sum
    (theoremC1_proximalLoop hm hL hL1 hrStar_norm hrStar_sum hrStar_eig hrStar_strict hα hα_sum)

end TheoremC1

/-! ### 4. Main Convergence Result: Theorem 3.1 & Theorem C.2 -/

section Theorem3_1

/-- Auxiliary $1$-dimensional ($n = 2$, $m = 1$) locally uniform convergence of spherical PGD
when $0 < \beta < 1 / 2$ and $\rho \in [0, 2]$: on $\mathcal{S}^0 = \{-1, 1\}$, every unit vector
within distance $1$ of $\mathbf{y}^*$ equals $\mathbf{y}^*$, and PGD fixes $\mathbf{y}^*$. -/
private lemma locallyUniformPGD_fin_one {L : Matrix (Fin 2) (Fin 2) ℝ} {ρ β : ℝ}
    (hρ_le : ρ ≤ 2) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    {yStar : EuclideanSpace ℝ (Fin 1)} (hyStar_norm : ‖yStar‖ ^ 2 = 1)
    (hyStar_eig : reducedMatrix L *ᵥ yStar.ofLp = ρ • yStar.ofLp) :
    LocallyUniformPGD (by omega : 0 < 1) (reducedMatrix L) 0 yStar β := by
  have hyStar_sq : (yStar 0) ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq] using hyStar_norm
  have h1βρ : 0 < 1 - β * ρ := by nlinarith
  have hfix : ∀ t : ℕ, pgdIter (by omega : 0 < 1) (reducedMatrix L) 0 β yStar t = yStar := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
        have hop : matrixOp (reducedMatrix L) yStar = ρ • yStar := by
          ext j; exact congr_fun hyStar_eig j
        have hsub : yStar - (β * ρ) • yStar = (1 - β * ρ) • yStar := by rw [sub_smul, one_smul]
        have hy1 : ‖yStar‖ = 1 :=
          (sq_eq_one_iff.mp hyStar_norm).resolve_right (by linarith [norm_nonneg yStar])
        rw [pgdIter_succ, ih, pgdStep_def, sub_zero, hop, ← mul_smul, hsub,
          sphereProj_smul_pos (by omega : 0 < 1) h1βρ yStar,
          sphereProj_eq_self_of_norm_eq_one (by omega : 0 < 1) hy1]
  refine ⟨1, zero_lt_one, fun ε hε ↦ ⟨0, fun y₀ hy₀_norm hdist t _ ↦ ?_⟩⟩
  have hy₀_sq : (y₀ 0) ^ 2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq] using hy₀_norm
  have hcoord_lt : |y₀ 0 - yStar 0| < 1 := by
    have hnorm_eq : ‖y₀ - yStar‖ = |y₀ 0 - yStar 0| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs]
      rfl
    rwa [← hnorm_eq]
  have hy₀_eq : y₀ = yStar := by
    ext ⟨j, hj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    change y₀ 0 = yStar 0
    rcases sq_eq_one_iff.mp hy₀_sq with h0 | h0 <;>
      rcases sq_eq_one_iff.mp hyStar_sq with hs | hs
    · rw [h0, hs]
    · rw [h0, hs] at hcoord_lt; norm_num at hcoord_lt
    · rw [h0, hs] at hcoord_lt; norm_num at hcoord_lt
    · rw [h0, hs]
  rw [hy₀_eq, hfix t, sub_self, norm_zero]
  exact hε

/-- **Theorem 3.1 (`thm:convergence`, Section 3.7, lines 475–481) & Theorem C.2
(`thm:convergence_main_result_appendix`, Appendix C, lines 868–874)** in reduced PGD form
(with $\beta = 2\alpha$ as in the proof of Theorem C.2, line 884):
for any $n = m + 1 \ge 2$ and symmetric similarity matrix $\mathbf{S}$ with entries in $[0, 1]$,
if $\mathbf{r}^*$ is a unit zero-sum eigenvector of $\mathbf{L} = \mathbf{D} - \mathbf{S}$ that is a
strict local minimizer of Problem (5) and $0 < \alpha < \frac{1}{4(n - 1)}$, then PGD converges
locally uniformly to $\mathbf{y}^* = [\mathbf{Q}\mathbf{r}^*]_{2:n}$ on $\mathcal{S}^{n-2}$. -/
theorem theorem3_1_reduced {m : ℕ} (hm : 0 < m)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.IsSymm)
    (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ}
    (hrStar_eig : graphLaplacian S *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn
      (fun r ↦ r.ofLp ⬝ᵥ (graphLaplacian S *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (4 * (m : ℝ))) :
    LocallyUniformPGD hm (reducedMatrix (graphLaplacian S)) 0 (reduceVec rStar) (2 * α) := by
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2α_lt : 2 * α < 1 / (2 * (m : ℝ)) := by
    have h1 : α * (4 * (m : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hα_lt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hL : (graphLaplacian S).IsSymm := graphLaplacian_isSymm hS
  have hL1 : graphLaplacian S *ᵥ (fun _ ↦ 1) = 0 := graphLaplacian_mulVec_one S
  let yStar := reduceVec rStar
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := (norm_sq_reduceVec hrStar_sum).trans hrStar_norm
  have hyStar_eig : reducedMatrix (graphLaplacian S) *ᵥ yStar.ofLp = ρ • yStar.ofLp :=
    (eigenvector_reduceVec_iff hL hL1 hrStar_sum ρ).mpr hrStar_eig
  have hρ_bounds : 0 ≤ ρ ∧ ρ ≤ 2 * (m : ℝ) :=
    reducedMatrix_graphLaplacian_eig_mem_Icc hS hS_bounds hyStar_norm hyStar_eig
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
  · subst hm1
    have hρ2 : ρ ≤ 2 := by simpa using hρ_bounds.2
    have h2α_half : 2 * α < 1 / 2 := by simpa using h2α_lt
    exact locallyUniformPGD_fin_one hρ2 (by positivity) h2α_half hyStar_norm hyStar_eig
  · let hL_red := isSymm_reducedMatrix hL
    have hlam1_bounds := tangentEigenvalues_reducedMatrix_graphLaplacian_mem_Icc hS hS_bounds
      hyStar_norm ⟨0, by omega⟩
    have hsum_le : tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ + ρ ≤ 4 * (m : ℝ) := by
      linarith [hlam1_bounds.2, hρ_bounds.2]
    have hα_sum : α * (tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ + ρ) < 1 := by
      have h1 : α * (4 * (m : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hα_lt
      calc α * (tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩ + ρ)
          ≤ α * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hα_pos.le
        _ < 1 := h1
    exact theoremC1_reduced hm2 hL hL1 hrStar_norm hrStar_sum hrStar_eig hrStar_strict hα_pos
      hα_sum

/-- **Theorem 3.1 (`thm:convergence`) for Algorithm 1's `/ n`-scaled `proximalLoop`**:
when $0 < \alpha < \frac{1}{4(n - 1)}$ (more generally, $0 < \alpha < \frac{n}{4(n - 1)}$),
`proximalLoop hm (graphLaplacian S) (fun _ ↦ α)` converges locally uniformly to
$\mathbf{y}^* = [\mathbf{Q}\mathbf{r}^*]_{2:n}$ on $\mathcal{S}^{n-2}$. -/
theorem theorem3_1_proximalLoop {m : ℕ} (hm : 0 < m)
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.IsSymm)
    (hS_bounds : ∀ i j, 0 ≤ S i j ∧ S i j ≤ 1)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ}
    (hrStar_eig : graphLaplacian S *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn
      (fun r ↦ r.ofLp ⬝ᵥ (graphLaplacian S *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (4 * (m : ℝ))) :
    ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ y₀ : EuclideanSpace ℝ (Fin m), ‖y₀‖ ^ 2 = 1 → ‖y₀ - reduceVec rStar‖ < δ →
        ∀ Γ ≥ Γ₀, ‖proximalLoop hm (graphLaplacian S) (fun _ ↦ α) y₀ Γ - reduceVec rStar‖ < ε := by
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_ge_two : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    linarith
  have hα_div_lt : α / ((m + 1 : ℕ) : ℝ) < 1 / (4 * (m : ℝ)) := by
    calc α / ((m + 1 : ℕ) : ℝ)
        ≤ α / 2 := div_le_div_of_nonneg_left hα_pos.le (by norm_num) hn_ge_two
      _ < α := half_lt_self hα_pos
      _ < 1 / (4 * (m : ℝ)) := hα_lt
  obtain ⟨δ, hδ, hconv⟩ := theorem3_1_reduced hm hS hS_bounds hrStar_norm hrStar_sum hrStar_eig
    hrStar_strict (div_pos hα_pos (by positivity)) hα_div_lt
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  obtain ⟨Γ₀, hΓ₀⟩ := hconv ε hε
  refine ⟨Γ₀, fun y₀ hy₀ hdist Γ hΓ ↦ ?_⟩
  rw [proximalLoop_const_eq_pgdIter, mul_div_assoc]
  exact hΓ₀ y₀ hy₀ hdist Γ hΓ

/-- **Theorem 3.1 (`thm:convergence`, Section 3.7, lines 475–481) for Algorithm 1
(`proximalGradientSteps`) with Gaussian RBF similarity $\mathbf{S}$**:
for any $n = m + 1 \ge 2$, embedding matrix $\mathbf{Z} \in \mathbb{R}^{n \times d}$, bandwidth
$\sigma \in \mathbb{R}$, strict local minimizer $\mathbf{r}^*$ of Problem (5) with Fiedler
eigenvalue $\rho$, and fixed step size $0 < \alpha < \frac{1}{4(n - 1)}$, Algorithm 1
(`proximalGradientSteps`) converges locally uniformly to $\mathbf{r}^*$ for all initial score
vectors $\mathbf{r}' \in \mathbb{R}^n$ in a neighborhood of $\mathbf{r}^*$. -/
theorem theorem3_1_proximalGradientSteps {m d : ℕ} (hm : 0 < m)
    (Z : Matrix (Fin (m + 1)) (Fin d) ℝ) (σ : ℝ)
    {rStar : EuclideanSpace ℝ (Fin (m + 1))} (hrStar_norm : ‖rStar‖ ^ 2 = 1)
    (hrStar_sum : ∑ i, rStar i = 0) {ρ : ℝ}
    (hrStar_eig : graphLaplacian (gaussianSimilarity Z σ) *ᵥ rStar.ofLp = ρ • rStar.ofLp)
    (hrStar_strict : Optimization.IsStrictLocalMinOn
      (fun r ↦ r.ofLp ⬝ᵥ (graphLaplacian (gaussianSimilarity Z σ) *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} rStar)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (4 * (m : ℝ))) :
    ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
      ∀ r' : EuclideanSpace ℝ (Fin (m + 1)), ‖r' - rStar‖ < δ →
        ∀ Γ ≥ Γ₀,
          ‖proximalGradientSteps hm r' (graphLaplacian (gaussianSimilarity Z σ)) Γ
            (fun _ ↦ α) - rStar‖ < ε := by
  have hS : (gaussianSimilarity Z σ).IsSymm := gaussianSimilarity_isSymm Z σ
  have hS_bounds : ∀ i j, 0 ≤ gaussianSimilarity Z σ i j ∧ gaussianSimilarity Z σ i j ≤ 1 :=
    fun i j ↦ ⟨gaussianSimilarity_pos Z σ i j |>.le, gaussianSimilarity_le_one Z σ i j⟩
  exact locallyUniform_proximalGradientSteps_of_proximalLoop hm
    (graphLaplacian (gaussianSimilarity Z σ)) hrStar_norm hrStar_sum
    (theorem3_1_proximalLoop hm hS hS_bounds hrStar_norm hrStar_sum hrStar_eig
      hrStar_strict hα_pos hα_lt)

end Theorem3_1

/-! ### 5. Joint Non-Vacuity on a Concrete 3-Node Gaussian RBF Graph -/

section ConcreteWitness

/-- Concrete 1D node embeddings $\mathbf{Z} = [-1, 0, 1]^\top \in \mathbb{R}^{3 \times 1}$
for a 3-node graph ($n = 3$, $m = 2$). -/
noncomputable def witnessEmbedding : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![-1, 0, 1] i

/-- Gaussian RBF similarity matrix $\mathbf{S}$ for $\mathbf{Z} = [-1, 0, 1]^\top$ and
$\sigma = 1$. -/
noncomputable def witnessSimilarity : Matrix (Fin 3) (Fin 3) ℝ :=
  gaussianSimilarity witnessEmbedding 1

/-- Combinatorial graph Laplacian $\mathbf{L} = \mathbf{D} - \mathbf{S}$ for the 3-node witness. -/
noncomputable def witnessLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  graphLaplacian witnessSimilarity

/-- Unit Fiedler eigenvector $\mathbf{r}^* = \frac{1}{\sqrt{2}}(1, 0, -1)^\top \in \mathbb{R}^3$
with Fiedler eigenvalue $\rho = e^{-1} + 2e^{-4}$. -/
noncomputable def witnessFiedlerVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]

/-- Orthogonal unit zero-sum eigenvector
$\mathbf{u} = \frac{1}{\sqrt{6}}(1, -2, 1)^\top \in \mathbb{R}^3$ with eigenvalue $3e^{-1}$. -/
noncomputable def witnessOrthVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(Real.sqrt 6)⁻¹, -2 * (Real.sqrt 6)⁻¹, (Real.sqrt 6)⁻¹]

private lemma witnessSimilarity_entries :
    witnessSimilarity 0 0 = 1 ∧ witnessSimilarity 1 1 = 1 ∧ witnessSimilarity 2 2 = 1 ∧
    witnessSimilarity 0 1 = Real.exp (-1) ∧ witnessSimilarity 1 0 = Real.exp (-1) ∧
    witnessSimilarity 1 2 = Real.exp (-1) ∧ witnessSimilarity 2 1 = Real.exp (-1) ∧
    witnessSimilarity 0 2 = Real.exp (-4) ∧ witnessSimilarity 2 0 = Real.exp (-4) := by
  have hnorm_sq : ∀ i j : Fin 3,
      ‖nodeEmbedding witnessEmbedding j - nodeEmbedding witnessEmbedding i‖ ^ 2 =
        (witnessEmbedding j 0 - witnessEmbedding i 0) ^ 2 := by
    intro i j
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  have hentry : ∀ i j : Fin 3,
      witnessSimilarity i j = Real.exp (- (witnessEmbedding j 0 - witnessEmbedding i 0) ^ 2) := by
    intro i j
    dsimp [witnessSimilarity]
    rw [gaussianSimilarity_apply, hnorm_sq i j]
    norm_num
  have h0 : witnessEmbedding 0 0 = -1 := rfl
  have h1 : witnessEmbedding 1 0 = 0 := rfl
  have h2 : witnessEmbedding 2 0 = 1 := rfl
  refine ⟨gaussianSimilarity_diag _ _ 0, gaussianSimilarity_diag _ _ 1,
    gaussianSimilarity_diag _ _ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hentry, h0, h1, h2]
    norm_num

theorem witnessFiedlerVec_sum : ∑ i : Fin 3, witnessFiedlerVec i = 0 := by
  rw [Fin.sum_univ_three]
  simp [witnessFiedlerVec]

theorem witnessFiedlerVec_norm_sq : ‖witnessFiedlerVec‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : witnessFiedlerVec 0 = (Real.sqrt 2)⁻¹ := rfl
  have h1 : witnessFiedlerVec 1 = 0 := rfl
  have h2 : witnessFiedlerVec 2 = -(Real.sqrt 2)⁻¹ := rfl
  rw [h0, h1, h2, neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem witnessFiedlerVec_eig :
    witnessLaplacian *ᵥ witnessFiedlerVec.ofLp =
      (Real.exp (-1) + 2 * Real.exp (-4)) • witnessFiedlerVec.ofLp := by
  obtain ⟨hs00, hs11, hs22, hs01, hs10, hs12, hs21, hs02, hs20⟩ := witnessSimilarity_entries
  have hv0 : witnessFiedlerVec.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
  have hv1 : witnessFiedlerVec.ofLp 1 = 0 := rfl
  have hv2 : witnessFiedlerVec.ofLp 2 = -(Real.sqrt 2)⁻¹ := rfl
  have hne01 : ((0 : Fin 3) = 1) = False := eq_false (by decide)
  have hne02 : ((0 : Fin 3) = 2) = False := eq_false (by decide)
  have hne10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
  have hne12 : ((1 : Fin 3) = 2) = False := eq_false (by decide)
  have hne20 : ((2 : Fin 3) = 0) = False := eq_false (by decide)
  have hne21 : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  have hr0 : (witnessLaplacian *ᵥ witnessFiedlerVec.ofLp) 0 =
      ((Real.exp (-1) + 2 * Real.exp (-4)) • witnessFiedlerVec.ofLp) 0 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs00, hs01, hs02,
      hne01, hne02, ite_true, ite_false]
    ring
  have hr1 : (witnessLaplacian *ᵥ witnessFiedlerVec.ofLp) 1 =
      ((Real.exp (-1) + 2 * Real.exp (-4)) • witnessFiedlerVec.ofLp) 1 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs10, hs11, hs12,
      hne10, hne12, ite_true, ite_false]
    ring
  have hr2 : (witnessLaplacian *ᵥ witnessFiedlerVec.ofLp) 2 =
      ((Real.exp (-1) + 2 * Real.exp (-4)) • witnessFiedlerVec.ofLp) 2 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs20, hs21, hs22,
      hne20, hne21, ite_true, ite_false]
    ring
  ext i
  fin_cases i
  · exact hr0
  · exact hr1
  · exact hr2

theorem witnessOrthVec_sum : ∑ i : Fin 3, witnessOrthVec i = 0 := by
  rw [Fin.sum_univ_three]
  have h0 : witnessOrthVec 0 = (Real.sqrt 6)⁻¹ := rfl
  have h1 : witnessOrthVec 1 = -2 * (Real.sqrt 6)⁻¹ := rfl
  have h2 : witnessOrthVec 2 = (Real.sqrt 6)⁻¹ := rfl
  rw [h0, h1, h2]
  ring

theorem witnessOrthVec_norm_sq : ‖witnessOrthVec‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : witnessOrthVec 0 = (Real.sqrt 6)⁻¹ := rfl
  have h1 : witnessOrthVec 1 = -2 * (Real.sqrt 6)⁻¹ := rfl
  have h2 : witnessOrthVec 2 = (Real.sqrt 6)⁻¹ := rfl
  rw [h0, h1, h2, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

theorem witnessOrthVec_eig :
    witnessLaplacian *ᵥ witnessOrthVec.ofLp =
      (3 * Real.exp (-1)) • witnessOrthVec.ofLp := by
  obtain ⟨hs00, hs11, hs22, hs01, hs10, hs12, hs21, hs02, hs20⟩ := witnessSimilarity_entries
  have hv0 : witnessOrthVec.ofLp 0 = (Real.sqrt 6)⁻¹ := rfl
  have hv1 : witnessOrthVec.ofLp 1 = -2 * (Real.sqrt 6)⁻¹ := rfl
  have hv2 : witnessOrthVec.ofLp 2 = (Real.sqrt 6)⁻¹ := rfl
  have hne01 : ((0 : Fin 3) = 1) = False := eq_false (by decide)
  have hne02 : ((0 : Fin 3) = 2) = False := eq_false (by decide)
  have hne10 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
  have hne12 : ((1 : Fin 3) = 2) = False := eq_false (by decide)
  have hne20 : ((2 : Fin 3) = 0) = False := eq_false (by decide)
  have hne21 : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  have hr0 : (witnessLaplacian *ᵥ witnessOrthVec.ofLp) 0 =
      ((3 * Real.exp (-1)) • witnessOrthVec.ofLp) 0 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs00, hs01, hs02,
      hne01, hne02, ite_true, ite_false]
    ring
  have hr1 : (witnessLaplacian *ᵥ witnessOrthVec.ofLp) 1 =
      ((3 * Real.exp (-1)) • witnessOrthVec.ofLp) 1 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs10, hs11, hs12,
      hne10, hne12, ite_true, ite_false]
    ring
  have hr2 : (witnessLaplacian *ᵥ witnessOrthVec.ofLp) 2 =
      ((3 * Real.exp (-1)) • witnessOrthVec.ofLp) 2 := by
    simp only [witnessLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, hs20, hs21, hs22,
      hne20, hne21, ite_true, ite_false]
    ring
  ext i
  fin_cases i
  · exact hr0
  · exact hr1
  · exact hr2

/-- The concrete witness Fiedler vector $\mathbf{r}^* = \frac{1}{\sqrt{2}}(1, 0, -1)^\top$ is a
strict local minimizer of Problem (5) for `witnessLaplacian`. -/
theorem witnessFiedlerVec_isStrictLocalMinOn :
    Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (witnessLaplacian *ᵥ r.ofLp))
      {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} witnessFiedlerVec := by
  have hS : witnessSimilarity.IsSymm := gaussianSimilarity_isSymm witnessEmbedding 1
  have hL : witnessLaplacian.IsSymm := graphLaplacian_isSymm hS
  have hL1 : witnessLaplacian *ᵥ (fun _ ↦ 1) = 0 := graphLaplacian_mulVec_one witnessSimilarity
  rw [strictLocalMinOn_problem5_iff_spectral_gap (by omega : 2 ≤ 2) hL hL1
    witnessFiedlerVec_norm_sq witnessFiedlerVec_sum witnessFiedlerVec_eig]
  let hL_red := isSymm_reducedMatrix hL
  let yStar := reduceVec witnessFiedlerVec
  let w := reduceVec witnessOrthVec
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 :=
    (norm_sq_reduceVec witnessFiedlerVec_sum).trans witnessFiedlerVec_norm_sq
  have hw_norm : ‖w‖ ^ 2 = 1 :=
    (norm_sq_reduceVec witnessOrthVec_sum).trans witnessOrthVec_norm_sq
  have horth_full : ⟪witnessFiedlerVec, witnessOrthVec⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    have hf0 : witnessFiedlerVec.ofLp 0 = (Real.sqrt 2)⁻¹ := rfl
    have hf1 : witnessFiedlerVec.ofLp 1 = 0 := rfl
    have hf2 : witnessFiedlerVec.ofLp 2 = -(Real.sqrt 2)⁻¹ := rfl
    have ho0 : witnessOrthVec.ofLp 0 = (Real.sqrt 6)⁻¹ := rfl
    have ho1 : witnessOrthVec.ofLp 1 = -2 * (Real.sqrt 6)⁻¹ := rfl
    have ho2 : witnessOrthVec.ofLp 2 = (Real.sqrt 6)⁻¹ := rfl
    rw [hf0, hf1, hf2, ho0, ho1, ho2]
    ring
  have hw_perp : w ∈ sphereTangentSubspace yStar := by
    rw [mem_sphereTangentSubspace_iff]
    have hdiff_sq : ‖yStar - w‖ ^ 2 = ‖witnessFiedlerVec - witnessOrthVec‖ ^ 2 := by
      dsimp [yStar, w]
      rw [← norm_sq_liftVec (reduceVec witnessFiedlerVec - reduceVec witnessOrthVec),
        liftVec_sub, liftVec_reduceVec witnessFiedlerVec_sum,
        liftVec_reduceVec witnessOrthVec_sum]
    rw [norm_sub_sq_real, norm_sub_sq_real, hyStar_norm, hw_norm,
      witnessFiedlerVec_norm_sq, witnessOrthVec_norm_sq, horth_full] at hdiff_sq
    linarith
  have hw_eig : reducedMatrix witnessLaplacian *ᵥ w.ofLp = (3 * Real.exp (-1)) • w.ofLp :=
    (eigenvector_reduceVec_iff hL hL1 witnessOrthVec_sum (3 * Real.exp (-1))).mpr
      witnessOrthVec_eig
  have hray := (tangent_rayleigh_sandwich hL_red hyStar_norm (by omega : 2 ≤ 2) hw_perp).2
  have hw_quad : ⟪w, matrixOp (reducedMatrix witnessLaplacian) w⟫_ℝ = 3 * Real.exp (-1) := by
    have hdot : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [inner_matrixOp_eq_dotProduct, hw_eig, dotProduct_smul, smul_eq_mul, hdot, hw_norm,
      mul_one]
  rw [hw_norm, mul_one, hw_quad] at hray
  have hexp_lt : Real.exp (-4) < Real.exp (-1) := by
    have h1 : (1 : ℝ) < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hpos : 0 < Real.exp (-4) := Real.exp_pos (-4)
    have heq : Real.exp (-1) = Real.exp (-4) * Real.exp 3 := by
      rw [← Real.exp_add]
      norm_num
    linarith [mul_lt_mul_of_pos_left h1 hpos]
  change Real.exp (-1) + 2 * Real.exp (-4) < tangentEigenvalues hL_red hyStar_norm ⟨0, by omega⟩
  linarith

/-- **Joint intended-domain non-vacuity of Theorem 3.1**: on the 3-node Gaussian RBF graph
`witnessEmbedding`, $\mathbf{r}^* = \frac{1}{\sqrt{2}}(1, 0, -1)^\top$ and step size
$\alpha = \frac{1}{10} \in (0, \frac{1}{8})$ jointly satisfy all hypotheses of Theorem 3.1
(`theorem3_1_proximalGradientSteps`), yielding locally uniform convergence of Algorithm 1. -/
theorem witness_theorem3_1_jointly_inhabited :
    ‖witnessFiedlerVec‖ ^ 2 = 1 ∧
      (∑ i : Fin 3, witnessFiedlerVec i = 0) ∧
      witnessLaplacian *ᵥ witnessFiedlerVec.ofLp =
        (Real.exp (-1) + 2 * Real.exp (-4)) • witnessFiedlerVec.ofLp ∧
      Optimization.IsStrictLocalMinOn (fun r ↦ r.ofLp ⬝ᵥ (witnessLaplacian *ᵥ r.ofLp))
        {r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} witnessFiedlerVec ∧
      (0 : ℝ) < 1 / 10 ∧
      (1 / 10 : ℝ) < 1 / (4 * ((2 : ℕ) : ℝ)) ∧
      ∃ δ > 0, ∀ ε > 0, ∃ Γ₀ : ℕ,
        ∀ r' : EuclideanSpace ℝ (Fin 3), ‖r' - witnessFiedlerVec‖ < δ →
          ∀ Γ ≥ Γ₀,
            ‖proximalGradientSteps (by omega : 0 < 2) r' witnessLaplacian Γ
              (fun _ ↦ 1 / 10) - witnessFiedlerVec‖ < ε := by
  refine ⟨witnessFiedlerVec_norm_sq, witnessFiedlerVec_sum, witnessFiedlerVec_eig,
    witnessFiedlerVec_isStrictLocalMinOn, by norm_num, by norm_num, ?_⟩
  exact theorem3_1_proximalGradientSteps (by omega : 0 < 2) witnessEmbedding 1
    witnessFiedlerVec_norm_sq witnessFiedlerVec_sum witnessFiedlerVec_eig
    witnessFiedlerVec_isStrictLocalMinOn (by norm_num) (by norm_num)

end ConcreteWitness

end Papers.arxiv_2202_00211
