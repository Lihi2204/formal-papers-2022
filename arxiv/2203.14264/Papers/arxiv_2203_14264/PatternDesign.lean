module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14264.FourierExpansion
public import Papers.arxiv_2203_14264.WmmseEquivalence

/-!
# Section III-B.3: Discrete QCQP Pattern Optimization and Algorithm 1 Monotonicity

This module formalizes the discrete Fourier-domain pattern optimization subproblems $\mathcal{P}_4$
and $\mathcal{P}_5$, the closed-form WMMSE Hessian matrix and stationary-point solution of Eq. (26)
alongside the printed-formula discrepancy analysis, and the pattern reconstruction and alternating
optimization sum-rate monotonicity of Algorithm 1 from Section III-B.3 of Zijian Zhang and
Linglong Dai, "Pattern-Division Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`),
under standard Lean axioms.

## Main declarations

- `effChannelMode`, `modeInner`, `discreteSubObjGHat`, `totalTruncatedPower`: Effective
  Fourier-domain channel vector $\mathbf{h}_{k,\mathbf{n}} :=
  \bm{\Omega}_{k,\mathbf{n}}^{\mathrm{H}}\bm{\psi}_k$, mode-summed inner product, discrete pattern
  subproblem objective $\hat{g}_k(\mathbf{w})$, total discrete transmit power, and equivalence to
  subproblem $\mathcal{P}_3$ on finite-mode patterns
  (`inner_channelGainVec_truncatedPattern_eq_modeInner`,
  `patternSubObjG_truncatedPattern_eq_discreteSubObjGHat`,
  `totalTransmitPower_truncatedPattern_eq_totalTruncatedPower`,
  `wmmseObjective_truncatedPattern_eq`).
- `FourierVecIdx`, `FourierVec`, `FourierMat`, `card_fourierVecIdx`, `packFourierVec`,
  `unpackFourierVec`, `qcqpUserObj`, `qcqpObjective`, `qcqpTotalPower`: Vectorized
  $3N_F$-dimensional complex Fourier coefficient space, vectorization bijection, and equivalence
  between subproblem $\mathcal{P}_4$ and the vectorized QCQP subproblem $\mathcal{P}_5$
  (`inner_packFourierVec`, `norm_packFourierVec_sq`, `qcqpUserObj_packFourierVec_eq`,
  `qcqpObjective_packFourierVec_eq`, `qcqpTotalPower_packFourierVec_eq`).
- `fourierMatVecMul`, `fourierOuterProd`, `wmmseQcqpMatrix`, `optWmmseFourierVec`,
  `paperQcqpMatrix`, `optPaperFourierVec`: $3N_F \times 3N_F$ matrix-vector algebra, true WMMSE
  Hessian matrix and stationary point, literal printed matrix and update, Hermitian positive
  definiteness and invertibility (`posDef_wmmseQcqpMatrix`, `posDef_paperQcqpMatrix`,
  `isUnit_wmmseQcqpMatrix`, `isUnit_paperQcqpMatrix`), and coincidence under equal weights or a
  single user (`paperQcqpMatrix_eq_wmmseQcqpMatrix_of_const_rho`,
  `optPaperFourierVec_eq_optWmmseFourierVec_of_const_rho`,
  `optPaperFourierVec_eq_optWmmseFourierVec_subsingleton`).
- `qcqpObjective_eq_sum_separable`, `qcqpLagrangian`, `qcqpLagrangian_eq_min_add_quad`,
  `qcqpLagrangian_optWmmseFourierVec_le`, `qcqpLagrangian_eq_optWmmseFourierVec_iff`,
  `qcqpObjective_optWmmseFourierVec_le_of_kkt`, `paperSeparableLagrangian`,
  `paperSeparableLagrangian_optPaperFourierVec_le`, `errata_eq26_distinct_rho_counterexample`:
  Separable rearrangement of the $\mathcal{P}_5$ objective, completing the square, global KKT
  optimality of `optWmmseFourierVec`, modified separable objective minimized by
  `optPaperFourierVec`, and a $K = 2$ distinct-weight counterexample.
- `reconstructOptPattern`, `memLp_two_reconstructOptPattern`,
  `totalTransmitPower_reconstructOptPattern_eq_qcqpTotalPower`,
  `isPowerFeasible_reconstructOptPattern_iff`, `sumRate_le_of_alternating_step`,
  `sumRate_le_reconstructOptPattern_of_kkt`, `wmmseObjective_le_of_printed_alternating_step`:
  Pattern reconstruction from optimal Fourier vectors, $L^2$ square-integrability and
  power-feasibility equivalence on finite-measure apertures, sum-rate monotonicity in the standard
  WMMSE update order ($\bm{\psi}$ before $\bm{\rho}$), and WMMSE surrogate monotonicity in the
  literal printed Algorithm 1 update order ($\bm{\rho}$ before $\bm{\psi}$).

## Source correspondence

- Section III-B, Algorithm 1: `sumRate_le_of_alternating_step`,
  `sumRate_le_reconstructOptPattern_of_kkt`, `wmmseObjective_le_of_printed_alternating_step`.
- Section III-B.3, Eqs. (23a)–(23b) and (24): `effChannelMode`,
  `modeInner`, `discreteSubObjGHat`, `totalTruncatedPower`,
  `patternSubObjG_truncatedPattern_eq_discreteSubObjGHat`,
  `totalTransmitPower_truncatedPattern_eq_totalTruncatedPower`.
- Section III-B.3, Eqs. (25a)–(25b):
  `FourierVecIdx`, `FourierVec`, `FourierMat`, `card_fourierVecIdx`, `packFourierVec`,
  `unpackFourierVec`, `qcqpUserObj`, `qcqpObjective`, `qcqpTotalPower`,
  `qcqpObjective_packFourierVec_eq`, `qcqpTotalPower_packFourierVec_eq`.
- Section III-B.3, Eq. (26): `wmmseQcqpMatrix`, `optWmmseFourierVec`,
  `paperQcqpMatrix`, `optPaperFourierVec`, `qcqpLagrangian_optWmmseFourierVec_le`,
  `qcqpObjective_optWmmseFourierVec_le_of_kkt`, `errata_eq26_distinct_rho_counterexample`.
- Section III-B.3, Eq. (28): `reconstructOptPattern`,
  `memLp_two_reconstructOptPattern`, `isPowerFeasible_reconstructOptPattern_iff`.

## Formalization Notes

- **Section III-B, Algorithm 1 (lines 308–309)**: Algorithm 1 in `CAP-MIMO-conference.tex` prints
  `Update ρ` (line 308) before `Update ψ` (line 309), and then updates $\mathbf{w}$ and
  $\bm{\theta}(\mathbf{s})$. In that literal printed order, the WMMSE surrogate objective
  $R_{\mathrm{sum}}'$ is monotonically nondecreasing across each iteration
  (`wmmseObjective_le_of_printed_alternating_step`), whereas single-step monotonicity of the
  original sum-rate $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le
  R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$ can fail when $\bm{\psi}^{\mathrm{curr}} \neq
  \bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$ (see
  `errata_alg1_printed_order_sumRate_decrease_counterexample` in `LagrangeMultiplier`). Updating
  $\bm{\psi}$ before $\bm{\rho}$ (the standard WMMSE order, swapping lines 308–309) ensures
  $R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}}, \bm{\psi}^{\mathrm{next}},
  \bm{\theta}^{\mathrm{curr}}) = R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})$ and restores
  single-step sum-rate monotonicity (`sumRate_le_of_alternating_step`,
  `sumRate_le_reconstructOptPattern_of_kkt`).
- **Section III-B.3, Eqs. (23a) and (25a)**:
  Inheriting the sign convention of Eq. (21a), Eqs. (23a) and (25a) write $\max_{\mathbf{w}}$ for
  $\sum_{k=1}^K \rho_k \hat{g}_k(\mathbf{w})$, whereas maximizing $R_{\mathrm{sum}}'$ in Eq. (17a)
  corresponds to **minimizing** $\sum_{k=1}^K \rho_k \hat{g}_k(\mathbf{w})$
  (`wmmseObjective_truncatedPattern_eq`); the closed-form stationary point in Eq. (26) has positive
  sign $+2\rho_k \mathbf{h}_k$ corresponding to the minimization problem.
- **Section III-B.3, Eq. (26)**: In the $\mathcal{P}_5$ objective
  $\sum_{k=1}^K \rho_k (\sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 -
  2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\})$, the quadratic term coupling to vector
  $\mathbf{w}_k$ comes from summing over all receivers $j \in \{1, \dots, K\}$ weighted by
  $\rho_j$, namely $\mathbf{w}_k^{\mathrm{H}}(\sum_{j=1}^K \rho_j \mathbf{h}_j
  \mathbf{h}_j^{\mathrm{H}})\mathbf{w}_k$ (`qcqpObjective_eq_sum_separable`). Setting the gradient
  of the Lagrangian with respect to $\mathbf{w}_k$ to zero yields
  $\mathbf{w}_k^{\mathrm{opt}} = \rho_k(\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
  \zeta \mathbf{I}_{3N_F})^{-1}\mathbf{h}_k$ (`optWmmseFourierVec`,
  `qcqpLagrangian_optWmmseFourierVec_le`), whereas Eq. (26) prints $\rho_k$ factored outside the
  sum as $\rho_k(\rho_k \sum_{j=1}^K \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
  \zeta \mathbf{I}_{3N_F})^{-1}\mathbf{h}_k$ (`optPaperFourierVec`). The two formulas coincide when
  all weights $\rho_j$ are equal or $K \le 1$
  (`optPaperFourierVec_eq_optWmmseFourierVec_of_const_rho`,
  `optPaperFourierVec_eq_optWmmseFourierVec_subsingleton`), but diverge when $K \ge 2$ and the
  weights $\rho_j$ are distinct (`errata_eq26_distinct_rho_counterexample`).
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Section III-B.3: Discrete Subproblem $\mathcal{P}_4$ and Equivalence to $\mathcal{P}_3$ -/

/-- Effective Fourier-domain channel vector
$\mathbf{h}_{k,\mathbf{n}} := \bm{\Omega}_{k,\mathbf{n}}^{\mathrm{H}}\bm{\psi}_k \in \mathbb{C}^3$
for receiver $k$ and spatial frequency index $\mathbf{n} \in \mathbb{Z}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def effChannelMode {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) (n : Fin 3 → ℤ) :
    EuclideanSpace ℂ (Fin 3) :=
  matVecMul (greenFourierCoeff μ S_T A_T L (G k) n).conjTranspose (ψ k)
theorem effChannelMode_def {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) (n : Fin 3 → ℤ) :
    effChannelMode μ S_T A_T L G ψ k n =
      matVecMul (greenFourierCoeff μ S_T A_T L (G k) n).conjTranspose (ψ k) := by rfl
/-- Adjoint identity $\langle \mathbf{h}_{k,\mathbf{n}}, \mathbf{w} \rangle_{\mathbb{C}} =
\langle \bm{\psi}_k, \bm{\Omega}_{k,\mathbf{n}}\mathbf{w} \rangle_{\mathbb{C}}$. -/
theorem inner_effChannelMode_eq {K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (S_T : Set (EuclideanSpace ℝ (Fin 3))) (A_T : ℝ) (L : Fin 3 → ℝ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (k : Fin K) (n : Fin 3 → ℤ)
    (w : EuclideanSpace ℂ (Fin 3)) :
    ⟪effChannelMode μ S_T A_T L G ψ k n, w⟫_ℂ =
      ⟪ψ k, matVecMul (greenFourierCoeff μ S_T A_T L (G k) n) w⟫_ℂ := by
  unfold effChannelMode; rw [← inner_matVecMul_right]

/-- Mode-summed inner product $\sum_{\mathbf{n}}^{\mathbf{N}} \mathbf{h}_{k,\mathbf{n}}^{\mathrm{H}}
\mathbf{w}_{j,\mathbf{n}}$ over the reserved 3D frequency box `modeBox3D N`. -/
@[nolint defsWithUnderscore]
noncomputable def modeInner (N : Fin 3 → ℕ)
    (h_k w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : ℂ :=
  ∑ n ∈ modeBox3D N, ⟪h_k n, w_j n⟫_ℂ
theorem modeInner_def (N : Fin 3 → ℕ) (h_k w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    modeInner N h_k w_j = ∑ n ∈ modeBox3D N, ⟪h_k n, w_j n⟫_ℂ := by rfl

/-- Discrete pattern subproblem objective functional
$\hat{g}_k(\mathbf{w}) = \sum_{j=1}^K |\sum_{\mathbf{n}}^{\mathbf{N}}
\mathbf{h}_{k,\mathbf{n}}^{\mathrm{H}}\mathbf{w}_{j,\mathbf{n}}|^2 -
2\,\mathrm{Re}\{\sum_{\mathbf{n}}^{\mathbf{N}}
\mathbf{h}_{k,\mathbf{n}}^{\mathrm{H}}\mathbf{w}_{k,\mathbf{n}}\}$ in subproblem $\mathcal{P}_4$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteSubObjGHat {K : ℕ} (N : Fin 3 → ℕ)
    (h w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖modeInner N (h k) (w j)‖ ^ 2) - 2 * (modeInner N (h k) (w k)).re
theorem discreteSubObjGHat_def {K : ℕ} (N : Fin 3 → ℕ)
    (h w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    discreteSubObjGHat N h w k =
      (∑ j : Fin K, ‖modeInner N (h k) (w j)‖ ^ 2) - 2 * (modeInner N (h k) (w k)).re := by rfl

/-- Total discrete transmit power $\sum_{k=1}^K \sum_{\mathbf{n}}^{\mathbf{N}}
\|\mathbf{w}_{k,\mathbf{n}}\|^2$ across all $K$ patterns in subproblem $\mathcal{P}_4$. -/
@[nolint defsWithUnderscore]
noncomputable def totalTruncatedPower {K : ℕ} (N : Fin 3 → ℕ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : ℝ :=
  ∑ k : Fin K, truncatedPower N (w k)
theorem totalTruncatedPower_def {K : ℕ} (N : Fin 3 → ℕ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    totalTruncatedPower N w = ∑ k : Fin K, truncatedPower N (w k) := by rfl
/-- Total discrete transmit power is always nonnegative. -/
theorem totalTruncatedPower_nonneg {K : ℕ} (N : Fin 3 → ℕ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : 0 ≤ totalTruncatedPower N w :=
  Finset.sum_nonneg fun k _ ↦ truncatedPower_nonneg N (w k)

/-- For a finite-mode pattern $\bm{\theta}_j = \sum_{\mathbf{n}}^{\mathbf{N}}
\Psi_{\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$, the continuous receiver inner product
$\langle \bm{\psi}_k, \int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s} \rangle_{\mathbb{C}}$ equals the discrete mode sum
$\sum_{\mathbf{n}}^{\mathbf{N}} \mathbf{h}_{k,\mathbf{n}}^{\mathrm{H}}\mathbf{w}_{j,\mathbf{n}}$. -/
theorem inner_channelGainVec_truncatedPattern_eq_modeInner {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (k j : Fin K)
    (hInt : ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G k s) S_T μ) :
    ⟪ψ k, channelGainVec μ S_T (G k) (truncatedPattern A_T L N (w j))⟫_ℂ =
      modeInner N (effChannelMode μ S_T A_T L G ψ k) (w j) := by
  rw [channelGainVec_truncatedPattern_eq μ S_T A_T L N (G k) (w j) hInt,
    truncatedChannelGain_def, inner_sum, modeInner_def]
  exact Finset.sum_congr rfl fun n _ ↦ (inner_effChannelMode_eq μ S_T A_T L G ψ k n (w j n)).symm

/-- Exact equality $g_k(\bm{\theta}) = \hat{g}_k(\mathbf{w})$ between the continuous subproblem
$\mathcal{P}_3$ objective and the discrete subproblem $\mathcal{P}_4$ objective on finite-mode
patterns. -/
theorem patternSubObjG_truncatedPattern_eq_discreteSubObjGHat {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (k : Fin K)
    (hInt : ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G k s) S_T μ) :
    patternSubObjG μ S_T G ψ (fun j ↦ truncatedPattern A_T L N (w j)) k =
      discreteSubObjGHat N (effChannelMode μ S_T A_T L G ψ) w k := by
  rw [patternSubObjG_def, discreteSubObjGHat_def]
  simp only [inner_channelGainVec_truncatedPattern_eq_modeInner μ S_T A_T L N G ψ w k _ hInt]

/-- Exact equality between the total continuous transmit power of finite-mode patterns and
`totalTruncatedPower` under mode orthonormality on $(\mathcal{S}_{\mathrm{T}}, \mu)$. -/
theorem totalTransmitPower_truncatedPattern_eq_totalTruncatedPower {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L (modeBox3D N : Set (Fin 3 → ℤ)))
    (hInt : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ) :
    totalTransmitPower μ S_T (fun k ↦ truncatedPattern A_T L N (w k)) =
      totalTruncatedPower N w := by
  rw [totalTransmitPower_def, totalTruncatedPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact patternPower_truncatedPattern_eq μ S_T A_T L N (w k) hOrtho hInt

/-- Expresses the WMMSE objective $R_{\mathrm{sum}}'$ on finite-mode patterns in terms of the
discrete subproblem $\mathcal{P}_4$ functionals $\hat{g}_k(\mathbf{w})$. -/
theorem wmmseObjective_truncatedPattern_eq {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (σ : ℝ) (ρ : Fin K → ℝ) (ψ : Fin K → EuclideanSpace ℂ (Fin 3))
    (hInt : ∀ k : Fin K, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G k s) S_T μ) :
    wmmseObjective μ S_T G (fun k ↦ truncatedPattern A_T L N (w k)) σ ρ ψ =
      ((∑ k : Fin K, Real.logb 2 (ρ k)) + (K : ℝ) / Real.log 2 -
        (1 / Real.log 2) * ∑ k : Fin K, ρ k * (1 + σ ^ 2 * ‖ψ k‖ ^ 2)) -
        (1 / Real.log 2) *
          ∑ k : Fin K, ρ k * discreteSubObjGHat N (effChannelMode μ S_T A_T L G ψ) w k := by
  rw [wmmseObjective_eq_const_sub_sum_patternSubObjG]; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [patternSubObjG_truncatedPattern_eq_discreteSubObjGHat μ S_T A_T L N G ψ w k (hInt k)]

/-! ### Section III-B.3: Vectorized QCQP Subproblem $\mathcal{P}_5$ -/

/-- Flattened index type `↥(modeBox3D N) × Fin 3` for the $3N_F$-dimensional vectorized space. -/
@[nolint defsWithUnderscore]
abbrev FourierVecIdx (N : Fin 3 → ℕ) : Type := ↥(modeBox3D N) × Fin 3
/-- Vectorized $3N_F$-dimensional complex Euclidean space $\mathbb{C}^{3N_F}$ of Fourier modes. -/
@[nolint defsWithUnderscore]
abbrev FourierVec (N : Fin 3 → ℕ) : Type := EuclideanSpace ℂ (FourierVecIdx N)
/-- $3N_F \times 3N_F$ complex matrix type $\mathbb{C}^{3N_F \times 3N_F}$ on `FourierVec N`. -/
@[nolint defsWithUnderscore]
abbrev FourierMat (N : Fin 3 → ℕ) : Type := Matrix (FourierVecIdx N) (FourierVecIdx N) ℂ
/-- The dimension of `FourierVec N` is $3N_F = 3 \cdot \mathrm{numFourierModes}(\mathbf{N})$. -/
theorem card_fourierVecIdx (N : Fin 3 → ℕ) :
    Fintype.card (FourierVecIdx N) = 3 * numFourierModes N := by
  simp [FourierVecIdx, Fintype.card_prod, card_modeBox3D, mul_comm]

/-- Vectorization map stacking a mode-indexed family $\{\mathbf{v}_{\mathbf{n}}\}_{\mathbf{n} \in
\mathrm{modeBox3D}(\mathbf{N})}$ into a single vector $\mathbf{v} \in \mathbb{C}^{3N_F}$. -/
@[nolint defsWithUnderscore]
def packFourierVec (N : Fin 3 → ℕ) (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) : FourierVec N :=
  WithLp.toLp 2 (fun p ↦ v p.1.1 p.2)
theorem packFourierVec_def (N : Fin 3 → ℕ) (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    packFourierVec N v = WithLp.toLp 2 (fun p ↦ v p.1.1 p.2) := by rfl
@[simp, grind =]
theorem packFourierVec_apply (N : Fin 3 → ℕ)
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (p : FourierVecIdx N) :
    packFourierVec N v p = v p.1.1 p.2 := by rfl

/-- Unvectorization map extracting the 3D mode coefficient vectors $\mathbf{v}_{\mathbf{n}} \in
\mathbb{C}^3$ (extended by zero outside `modeBox3D N`) from $\mathbf{V} \in \mathbb{C}^{3N_F}$. -/
@[nolint defsWithUnderscore]
def unpackFourierVec (N : Fin 3 → ℕ) (V : FourierVec N) (n : Fin 3 → ℤ) :
    EuclideanSpace ℂ (Fin 3) :=
  if hn : n ∈ modeBox3D N then WithLp.toLp 2 (fun i ↦ V (⟨n, hn⟩, i)) else 0
theorem unpackFourierVec_def (N : Fin 3 → ℕ) (V : FourierVec N) (n : Fin 3 → ℤ) :
    unpackFourierVec N V n =
      if hn : n ∈ modeBox3D N then WithLp.toLp 2 (fun i ↦ V (⟨n, hn⟩, i)) else 0 := by rfl
@[simp]
theorem unpackFourierVec_of_mem (N : Fin 3 → ℕ) (V : FourierVec N)
    {n : Fin 3 → ℤ} (hn : n ∈ modeBox3D N) :
    unpackFourierVec N V n = WithLp.toLp 2 (fun i ↦ V (⟨n, hn⟩, i)) := by
  simp [unpackFourierVec, hn]
@[simp]
theorem unpackFourierVec_of_notMem (N : Fin 3 → ℕ) (V : FourierVec N)
    {n : Fin 3 → ℤ} (hn : n ∉ modeBox3D N) :
    unpackFourierVec N V n = 0 := by simp [unpackFourierVec, hn]
/-- Vectorizing an unvectorized vector $\mathbf{V} \in \mathbb{C}^{3N_F}$ recovers $\mathbf{V}$. -/
@[simp]
theorem packFourierVec_unpackFourierVec (N : Fin 3 → ℕ) (V : FourierVec N) :
    packFourierVec N (unpackFourierVec N V) = V := by
  ext ⟨⟨n, hn⟩, i⟩; simp [packFourierVec, unpackFourierVec]
/-- Unvectorizing a vectorized mode family agrees with the original family on `modeBox3D N`. -/
theorem unpackFourierVec_packFourierVec_of_mem (N : Fin 3 → ℕ)
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) {n : Fin 3 → ℤ} (hn : n ∈ modeBox3D N) :
    unpackFourierVec N (packFourierVec N v) n = v n := by
  ext i; simp [unpackFourierVec, packFourierVec, hn]
/-- The finite-mode pattern synthesized from `unpackFourierVec N (packFourierVec N w_k)` equals the
finite-mode pattern synthesized directly from `w_k`. -/
@[simp]
theorem truncatedPattern_unpackFourierVec_packFourierVec (A_T : ℝ) (L : Fin 3 → ℝ)
    (N : Fin 3 → ℕ) (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    truncatedPattern A_T L N (unpackFourierVec N (packFourierVec N w_k)) =
      truncatedPattern A_T L N w_k := by
  funext s; rw [truncatedPattern_def, truncatedPattern_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [unpackFourierVec_packFourierVec_of_mem N w_k hn]

/-- The Euclidean inner product $\langle \mathbf{h}_k, \mathbf{w}_j \rangle_{\mathbb{C}} =
\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j$ on $\mathbb{C}^{3N_F}$ equals the mode-summed inner product
$\sum_{\mathbf{n}}^{\mathbf{N}} \mathbf{h}_{k,\mathbf{n}}^{\mathrm{H}}\mathbf{w}_{j,\mathbf{n}}$. -/
theorem inner_packFourierVec (N : Fin 3 → ℕ)
    (h_k w_j : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    ⟪packFourierVec N h_k, packFourierVec N w_j⟫_ℂ = modeInner N h_k w_j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, modeInner_def,
    ← Finset.sum_attach (modeBox3D N) (fun n ↦ ⟪h_k n, w_j n⟫_ℂ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [PiLp.inner_apply]; rfl
/-- The squared Euclidean norm $\|\mathbf{w}_k\|^2$ on $\mathbb{C}^{3N_F}$ equals the discrete
truncated transmit power $\sum_{\mathbf{n}}^{\mathbf{N}} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem norm_packFourierVec_sq (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    ‖packFourierVec N w_k‖ ^ 2 = truncatedPower N w_k := by
  have hre : ‖packFourierVec N w_k‖ ^ 2 = (⟪packFourierVec N w_k, packFourierVec N w_k⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hre, inner_packFourierVec, modeInner_def, Complex.re_sum, truncatedPower_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- Per-user quadratic objective term $\sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 -
2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\}$ for receiver $k$ in subproblem
$\mathcal{P}_5$. -/
@[nolint defsWithUnderscore]
noncomputable def qcqpUserObj {K : ℕ} (N : Fin 3 → ℕ)
    (H W : Fin K → FourierVec N) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖⟪H k, W j⟫_ℂ‖ ^ 2) - 2 * (⟪H k, W k⟫_ℂ).re
theorem qcqpUserObj_def {K : ℕ} (N : Fin 3 → ℕ) (H W : Fin K → FourierVec N) (k : Fin K) :
    qcqpUserObj N H W k = (∑ j : Fin K, ‖⟪H k, W j⟫_ℂ‖ ^ 2) - 2 * (⟪H k, W k⟫_ℂ).re := by rfl

/-- Weighted multi-user objective $\sum_{k=1}^K \rho_k (\sum_{j=1}^K
|\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 - 2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}
\mathbf{w}_k\})$ of subproblem $\mathcal{P}_5$. -/
@[nolint defsWithUnderscore]
noncomputable def qcqpObjective {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H W : Fin K → FourierVec N) : ℝ :=
  ∑ k : Fin K, ρ k * qcqpUserObj N H W k
theorem qcqpObjective_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H W : Fin K → FourierVec N) :
    qcqpObjective N ρ H W = ∑ k : Fin K, ρ k * qcqpUserObj N H W k := by rfl

/-- Total vectorized transmit power $\sum_{k=1}^K \|\mathbf{w}_k\|^2$ in subproblem
$\mathcal{P}_5$. -/
@[nolint defsWithUnderscore]
noncomputable def qcqpTotalPower {K : ℕ} (N : Fin 3 → ℕ) (W : Fin K → FourierVec N) : ℝ :=
  ∑ k : Fin K, ‖W k‖ ^ 2
theorem qcqpTotalPower_def {K : ℕ} (N : Fin 3 → ℕ) (W : Fin K → FourierVec N) :
    qcqpTotalPower N W = ∑ k : Fin K, ‖W k‖ ^ 2 := by rfl
/-- Total vectorized transmit power is always nonnegative. -/
theorem qcqpTotalPower_nonneg {K : ℕ} (N : Fin 3 → ℕ) (W : Fin K → FourierVec N) :
    0 ≤ qcqpTotalPower N W :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖W k‖

/-- Equivalence of per-user objectives between subproblems $\mathcal{P}_4$ and $\mathcal{P}_5$
under `packFourierVec`. -/
theorem qcqpUserObj_packFourierVec_eq {K : ℕ} (N : Fin 3 → ℕ)
    (h w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (k : Fin K) :
    qcqpUserObj N (fun j ↦ packFourierVec N (h j)) (fun j ↦ packFourierVec N (w j)) k =
      discreteSubObjGHat N h w k := by
  unfold qcqpUserObj discreteSubObjGHat; simp only [inner_packFourierVec]
/-- Equivalence of total objectives between subproblems $\mathcal{P}_4$ and $\mathcal{P}_5$
under `packFourierVec`. -/
theorem qcqpObjective_packFourierVec_eq {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (h w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    qcqpObjective N ρ (fun j ↦ packFourierVec N (h j)) (fun j ↦ packFourierVec N (w j)) =
      ∑ k : Fin K, ρ k * discreteSubObjGHat N h w k := by
  unfold qcqpObjective; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [qcqpUserObj_packFourierVec_eq]
/-- Equivalence of total transmit power constraints between subproblems $\mathcal{P}_4$ and
$\mathcal{P}_5$ under `packFourierVec`. -/
theorem qcqpTotalPower_packFourierVec_eq {K : ℕ} (N : Fin 3 → ℕ)
    (w : Fin K → (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    qcqpTotalPower N (fun k ↦ packFourierVec N (w k)) = totalTruncatedPower N w := by
  unfold qcqpTotalPower totalTruncatedPower
  exact Finset.sum_congr rfl fun k _ ↦ norm_packFourierVec_sq N (w k)

/-! ### $3N_F$-Dimensional Matrix-Vector and Outer-Product Algebra -/

/-- Action of a $3N_F \times 3N_F$ complex matrix on a vectorized Fourier coefficient vector
$\mathbf{M}\mathbf{v} \in \mathbb{C}^{3N_F}$. -/
@[nolint defsWithUnderscore]
def fourierMatVecMul (N : Fin 3 → ℕ) (M : FourierMat N) (v : FourierVec N) : FourierVec N :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)
theorem fourierMatVecMul_def (N : Fin 3 → ℕ) (M : FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl
@[simp, grind =]
theorem fourierMatVecMul_apply (N : Fin 3 → ℕ) (M : FourierMat N) (v : FourierVec N)
    (p : FourierVecIdx N) : fourierMatVecMul N M v p = (M *ᵥ v.ofLp) p := by rfl
@[simp]
theorem fourierMatVecMul_zero (N : Fin 3 → ℕ) (M : FourierMat N) :
    fourierMatVecMul N M 0 = 0 := by ext p; simp [fourierMatVecMul]
@[simp]
theorem fourierMatVecMul_zero_left (N : Fin 3 → ℕ) (v : FourierVec N) :
    fourierMatVecMul N 0 v = 0 := by ext p; simp [fourierMatVecMul]
@[simp]
theorem fourierMatVecMul_add (N : Fin 3 → ℕ) (M : FourierMat N) (u v : FourierVec N) :
    fourierMatVecMul N M (u + v) = fourierMatVecMul N M u + fourierMatVecMul N M v := by
  ext p; simp [fourierMatVecMul, mulVec_add]
theorem fourierMatVecMul_add_left (N : Fin 3 → ℕ) (A B : FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N (A + B) v = fourierMatVecMul N A v + fourierMatVecMul N B v := by
  ext p; simp [fourierMatVecMul, add_mulVec]
@[simp]
theorem fourierMatVecMul_sub (N : Fin 3 → ℕ) (M : FourierMat N) (u v : FourierVec N) :
    fourierMatVecMul N M (u - v) = fourierMatVecMul N M u - fourierMatVecMul N M v := by
  ext p; simp [fourierMatVecMul, mulVec_sub]
@[simp]
theorem fourierMatVecMul_neg (N : Fin 3 → ℕ) (M : FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N M (-v) = -fourierMatVecMul N M v := by
  ext p; simp [fourierMatVecMul, mulVec_neg]
@[simp]
theorem fourierMatVecMul_smul (N : Fin 3 → ℕ) (M : FourierMat N) (c : ℂ) (v : FourierVec N) :
    fourierMatVecMul N M (c • v) = c • fourierMatVecMul N M v := by
  ext p; simp [fourierMatVecMul, mulVec_smul]
theorem fourierMatVecMul_smul_left (N : Fin 3 → ℕ) (c : ℂ) (M : FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N (c • M) v = c • fourierMatVecMul N M v := by
  ext p; simp [fourierMatVecMul, smul_mulVec]
@[simp]
theorem fourierMatVecMul_one (N : Fin 3 → ℕ) (v : FourierVec N) :
    fourierMatVecMul N 1 v = v := by ext p; simp [fourierMatVecMul]
theorem fourierMatVecMul_mul (N : Fin 3 → ℕ) (A B : FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N (A * B) v = fourierMatVecMul N A (fourierMatVecMul N B v) := by
  ext p; simp [fourierMatVecMul, mulVec_mulVec]
private theorem fourierMatVecMul_sum {ι : Type*} (N : Fin 3 → ℕ)
    (s : Finset ι) (f : ι → FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N (∑ j ∈ s, f j) v = ∑ j ∈ s, fourierMatVecMul N (f j) v := by
  classical
  refine Finset.induction_on s (by simp) fun j t hj ht ↦ ?_
  rw [Finset.sum_insert hj, Finset.sum_insert hj, fourierMatVecMul_add_left, ht]
/-- Dot-product representation of $\langle \mathbf{u}, \mathbf{M}\mathbf{v} \rangle_{\mathbb{C}}$
on `FourierVec N`. -/
theorem inner_fourierMatVecMul_eq_dotProduct (N : Fin 3 → ℕ) (M : FourierMat N)
    (u v : FourierVec N) : ⟪u, fourierMatVecMul N M v⟫_ℂ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, fourierMatVecMul_apply, dotProduct, Pi.star_apply,
    RCLike.inner_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
/-- Adjoint relation $\langle \mathbf{M}\mathbf{u}, \mathbf{v} \rangle_{\mathbb{C}} =
\langle \mathbf{u}, \mathbf{M}^{\mathrm{H}}\mathbf{v} \rangle_{\mathbb{C}}$ on `FourierVec N`. -/
theorem inner_fourierMatVecMul_left (N : Fin 3 → ℕ) (M : FourierMat N) (u v : FourierVec N) :
    ⟪fourierMatVecMul N M u, v⟫_ℂ = ⟪u, fourierMatVecMul N M.conjTranspose v⟫_ℂ := by
  simp only [PiLp.inner_apply, fourierMatVecMul_apply, mulVec, dotProduct, conjTranspose_apply,
    RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; ring
/-- Adjoint relation $\langle \mathbf{u}, \mathbf{M}\mathbf{v} \rangle_{\mathbb{C}} =
\langle \mathbf{M}^{\mathrm{H}}\mathbf{u}, \mathbf{v} \rangle_{\mathbb{C}}$ on `FourierVec N`. -/
theorem inner_fourierMatVecMul_right (N : Fin 3 → ℕ) (M : FourierMat N) (u v : FourierVec N) :
    ⟪u, fourierMatVecMul N M v⟫_ℂ = ⟪fourierMatVecMul N M.conjTranspose u, v⟫_ℂ := by
  rw [inner_fourierMatVecMul_left, conjTranspose_conjTranspose]
private theorem re_inner_fourierHermitian_symm {N : Fin 3 → ℕ} {M : FourierMat N}
    (hM : M.IsHermitian) (u v : FourierVec N) :
    (⟪u, fourierMatVecMul N M v⟫_ℂ).re = (⟪v, fourierMatVecMul N M u⟫_ℂ).re := by
  rw [inner_fourierMatVecMul_right, hM.eq, ← inner_conj_symm, Complex.conj_re]

/-- Rank-one outer product $\mathbf{u}\mathbf{v}^{\mathrm{H}} \in \mathbb{C}^{3N_F \times 3N_F}$
on `FourierVec N`. -/
@[nolint defsWithUnderscore]
def fourierOuterProd (N : Fin 3 → ℕ) (u v : FourierVec N) : FourierMat N :=
  Matrix.vecMulVec u.ofLp (star v.ofLp)
theorem fourierOuterProd_def (N : Fin 3 → ℕ) (u v : FourierVec N) :
    fourierOuterProd N u v = Matrix.vecMulVec u.ofLp (star v.ofLp) := by rfl
@[simp, grind =]
theorem fourierOuterProd_apply (N : Fin 3 → ℕ) (u v : FourierVec N) (p q : FourierVecIdx N) :
    fourierOuterProd N u v p q = u p * star (v q) := by rfl
@[simp]
theorem fourierOuterProd_conjTranspose (N : Fin 3 → ℕ) (u v : FourierVec N) :
    (fourierOuterProd N u v).conjTranspose = fourierOuterProd N v u := by
  ext p q; simp [fourierOuterProd, vecMulVec_apply, mul_comm]
theorem isHermitian_fourierOuterProd_self (N : Fin 3 → ℕ) (u : FourierVec N) :
    (fourierOuterProd N u u).IsHermitian := fourierOuterProd_conjTranspose N u u
theorem posSemidef_fourierOuterProd_self (N : Fin 3 → ℕ) (u : FourierVec N) :
    (fourierOuterProd N u u).PosSemidef := Matrix.posSemidef_vecMulVec_self_star u.ofLp
@[simp]
theorem fourierMatVecMul_fourierOuterProd (N : Fin 3 → ℕ) (u v w : FourierVec N) :
    fourierMatVecMul N (fourierOuterProd N u v) w = ⟪v, w⟫_ℂ • u := by
  ext p
  simp only [fourierMatVecMul_apply, mulVec, dotProduct, fourierOuterProd_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
theorem inner_fourierMatVecMul_fourierOuterProd_self (N : Fin 3 → ℕ) (u v : FourierVec N) :
    ⟪v, fourierMatVecMul N (fourierOuterProd N u u) v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ : ℂ) ^ 2) := by
  have h1 : ⟪v, fourierMatVecMul N (fourierOuterProd N u u) v⟫_ℂ = ((‖⟪v, u⟫_ℂ‖ : ℂ) ^ 2) := by
    rw [fourierMatVecMul_fourierOuterProd, inner_smul_right, ← inner_conj_symm u v]
    exact RCLike.conj_mul ⟪v, u⟫_ℂ
  rw [h1, norm_inner_symm]

/-! ### Section III-B.3: Lagrange Multiplier Solution of $\mathcal{P}_5$ and Discrepancy Analysis -/

/-- True WMMSE Hessian matrix $\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
\zeta \mathbf{I}_{3N_F} \in \mathbb{C}^{3N_F \times 3N_F}$ of subproblem $\mathcal{P}_5$. -/
@[nolint defsWithUnderscore]
noncomputable def wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) : FourierMat N :=
  (∑ j : Fin K, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)) + (ζ : ℂ) • (1 : FourierMat N)
theorem wmmseQcqpMatrix_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) :
    wmmseQcqpMatrix N ρ H ζ =
      (∑ j : Fin K, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)) +
        (ζ : ℂ) • (1 : FourierMat N) := by rfl

/-- True WMMSE stationary-point Fourier coefficient vector $\mathbf{w}_k^{\mathrm{opt}} =
\rho_k (\sum_{j=1}^K \rho_j \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
\zeta \mathbf{I}_{3N_F})^{-1}\mathbf{h}_k \in \mathbb{C}^{3N_F}$. -/
@[nolint defsWithUnderscore]
noncomputable def optWmmseFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) : FourierVec N :=
  (ρ k : ℂ) • fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)⁻¹ (H k)
theorem optWmmseFourierVec_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) :
    optWmmseFourierVec N ρ H ζ k =
      (ρ k : ℂ) • fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)⁻¹ (H k) := by rfl

/-- Literal matrix $\rho_k \sum_{j=1}^K \mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} +
\zeta \mathbf{I}_{3N_F} \in \mathbb{C}^{3N_F \times 3N_F}$ with $\rho_k$ factored outside. -/
@[nolint defsWithUnderscore]
noncomputable def paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) : FourierMat N :=
  (ρ k : ℂ) • (∑ j : Fin K, fourierOuterProd N (H j) (H j)) + (ζ : ℂ) • (1 : FourierMat N)
theorem paperQcqpMatrix_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) :
    paperQcqpMatrix N ρ H ζ k =
      (ρ k : ℂ) • (∑ j : Fin K, fourierOuterProd N (H j) (H j)) +
        (ζ : ℂ) • (1 : FourierMat N) := by rfl

/-- Literal Fourier coefficient update vector $\rho_k (\rho_k \sum_{j=1}^K
\mathbf{h}_j\mathbf{h}_j^{\mathrm{H}} + \zeta \mathbf{I}_{3N_F})^{-1}\mathbf{h}_k \in
\mathbb{C}^{3N_F}$. -/
@[nolint defsWithUnderscore]
noncomputable def optPaperFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) : FourierVec N :=
  (ρ k : ℂ) • fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k)⁻¹ (H k)
theorem optPaperFourierVec_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) :
    optPaperFourierVec N ρ H ζ k =
      (ρ k : ℂ) • fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k)⁻¹ (H k) := by rfl

private theorem eq_real_smul_fourierMat (N : Fin 3 → ℕ) (c : ℝ) (M : FourierMat N) :
    (c : ℂ) • M = c • M := by ext p q; simp [Complex.real_smul]
private theorem posSemidef_weighted_sum_fourierOuterProd {K : ℕ} (N : Fin 3 → ℕ)
    (s : Finset (Fin K)) (ρ : Fin K → ℝ) (hρ : ∀ j, 0 ≤ ρ j) (H : Fin K → FourierVec N) :
    (∑ j ∈ s, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)).PosSemidef := by
  classical
  refine Finset.induction_on s (by simpa using Matrix.PosSemidef.zero) fun j t hj ht ↦ ?_
  rw [Finset.sum_insert hj, eq_real_smul_fourierMat N (ρ j)]
  exact ((posSemidef_fourierOuterProd_self N (H j)).smul (hρ j)).add ht
private theorem posSemidef_sum_fourierOuterProd {K : ℕ} (N : Fin 3 → ℕ)
    (s : Finset (Fin K)) (H : Fin K → FourierVec N) :
    (∑ j ∈ s, fourierOuterProd N (H j) (H j)).PosSemidef := by
  classical
  refine Finset.induction_on s (by simpa using Matrix.PosSemidef.zero) fun j t hj ht ↦ ?_
  rw [Finset.sum_insert hj]; exact (posSemidef_fourierOuterProd_self N (H j)).add ht

/-- When $\rho_j \ge 0$ for all $j$ and $\zeta \ge 0$, `wmmseQcqpMatrix` is positive
semidefinite. -/
theorem posSemidef_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 ≤ ζ) :
    (wmmseQcqpMatrix N ρ H ζ).PosSemidef := by
  unfold wmmseQcqpMatrix; rw [eq_real_smul_fourierMat N ζ 1]
  exact (posSemidef_weighted_sum_fourierOuterProd N Finset.univ ρ hρ H).add
    (Matrix.PosSemidef.one.smul hζ)
/-- When $\rho_k \ge 0$ and $\zeta \ge 0$, `paperQcqpMatrix` is positive semidefinite. -/
theorem posSemidef_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 ≤ ζ) : (paperQcqpMatrix N ρ H ζ k).PosSemidef := by
  unfold paperQcqpMatrix; rw [eq_real_smul_fourierMat N (ρ k), eq_real_smul_fourierMat N ζ 1]
  exact ((posSemidef_sum_fourierOuterProd N Finset.univ H).smul hρ).add
    (Matrix.PosSemidef.one.smul hζ)
/-- For $\rho_j \ge 0$ and $\zeta > 0$, `wmmseQcqpMatrix` is strictly positive definite. -/
theorem posDef_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) :
    (wmmseQcqpMatrix N ρ H ζ).PosDef := by
  unfold wmmseQcqpMatrix; rw [eq_real_smul_fourierMat N ζ 1]
  exact Matrix.PosDef.posSemidef_add
    (posSemidef_weighted_sum_fourierOuterProd N Finset.univ ρ hρ H) (Matrix.PosDef.one.smul hζ)
/-- For $\rho_k \ge 0$ and $\zeta > 0$, `paperQcqpMatrix` is strictly positive definite. -/
theorem posDef_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 < ζ) : (paperQcqpMatrix N ρ H ζ k).PosDef := by
  unfold paperQcqpMatrix; rw [eq_real_smul_fourierMat N (ρ k), eq_real_smul_fourierMat N ζ 1]
  exact Matrix.PosDef.posSemidef_add
    ((posSemidef_sum_fourierOuterProd N Finset.univ H).smul hρ) (Matrix.PosDef.one.smul hζ)
/-- For all real weights $\rho_j \in \mathbb{R}$ and $\zeta \in \mathbb{R}$, `wmmseQcqpMatrix`
is Hermitian. -/
theorem isHermitian_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) :
    (wmmseQcqpMatrix N ρ H ζ).IsHermitian := by
  unfold wmmseQcqpMatrix
  simp [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, fourierOuterProd_conjTranspose]
/-- For all real weights $\rho_k \in \mathbb{R}$ and $\zeta \in \mathbb{R}$, `paperQcqpMatrix` is
Hermitian. -/
theorem isHermitian_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K) :
    (paperQcqpMatrix N ρ H ζ k).IsHermitian := by
  unfold paperQcqpMatrix
  simp [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, fourierOuterProd_conjTranspose]
/-- For $\rho_j \ge 0$ and $\zeta > 0$, `wmmseQcqpMatrix` is invertible (`IsUnit`). -/
theorem isUnit_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) :
    IsUnit (wmmseQcqpMatrix N ρ H ζ) := (posDef_wmmseQcqpMatrix N ρ H hρ hζ).isUnit
/-- For $\rho_j \ge 0$ and $\zeta > 0$, the determinant of `wmmseQcqpMatrix` is a unit. -/
theorem isUnit_det_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) :
    IsUnit (wmmseQcqpMatrix N ρ H ζ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_wmmseQcqpMatrix N ρ H hρ hζ)
/-- For $\rho_k \ge 0$ and $\zeta > 0$, `paperQcqpMatrix` is invertible (`IsUnit`). -/
theorem isUnit_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 < ζ) : IsUnit (paperQcqpMatrix N ρ H ζ k) :=
  (posDef_paperQcqpMatrix N ρ H k hρ hζ).isUnit
/-- For $\rho_k \ge 0$ and $\zeta > 0$, the determinant of `paperQcqpMatrix` is a unit. -/
theorem isUnit_det_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 < ζ) : IsUnit (paperQcqpMatrix N ρ H ζ k).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_paperQcqpMatrix N ρ H k hρ hζ)
/-- For $\rho_j \ge 0$ and $\zeta > 0$, `(wmmseQcqpMatrix N ρ H ζ)⁻¹` is positive definite. -/
theorem posDef_inv_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) :
    (wmmseQcqpMatrix N ρ H ζ)⁻¹.PosDef := (posDef_wmmseQcqpMatrix N ρ H hρ hζ).inv
/-- For $\rho_k \ge 0$ and $\zeta > 0$, `(paperQcqpMatrix N ρ H ζ k)⁻¹` is positive definite. -/
theorem posDef_inv_paperQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 < ζ) : (paperQcqpMatrix N ρ H ζ k)⁻¹.PosDef :=
  (posDef_paperQcqpMatrix N ρ H k hρ hζ).inv
/-- For $\rho_j \ge 0$ and $\zeta > 0$, multiplying `optWmmseFourierVec` by `wmmseQcqpMatrix`
recovers $\rho_k \mathbf{h}_k$. -/
theorem fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (k : Fin K) :
    fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) (optWmmseFourierVec N ρ H ζ k) =
      (ρ k : ℂ) • H k := by
  unfold optWmmseFourierVec
  rw [fourierMatVecMul_smul, ← fourierMatVecMul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_det_wmmseQcqpMatrix N ρ H hρ hζ), fourierMatVecMul_one]
/-- For $\rho_k \ge 0$ and $\zeta > 0$, multiplying `optPaperFourierVec` by `paperQcqpMatrix`
recovers $\rho_k \mathbf{h}_k$. -/
theorem fourierMatVecMul_paperQcqpMatrix_optPaperFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ} (k : Fin K)
    (hρ : 0 ≤ ρ k) (hζ : 0 < ζ) :
    fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k) (optPaperFourierVec N ρ H ζ k) =
      (ρ k : ℂ) • H k := by
  unfold optPaperFourierVec
  rw [fourierMatVecMul_smul, ← fourierMatVecMul_mul,
    Matrix.mul_nonsing_inv _ (isUnit_det_paperQcqpMatrix N ρ H k hρ hζ), fourierMatVecMul_one]
/-- When all user weights are equal ($\rho_j = \rho_k$ for all $j$), `paperQcqpMatrix` coincides
with `wmmseQcqpMatrix`. -/
theorem paperQcqpMatrix_eq_wmmseQcqpMatrix_of_const_rho {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K)
    (hconst : ∀ j : Fin K, ρ j = ρ k) :
    paperQcqpMatrix N ρ H ζ k = wmmseQcqpMatrix N ρ H ζ := by
  unfold paperQcqpMatrix wmmseQcqpMatrix; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hconst j]
/-- When all user weights are equal ($\rho_j = \rho_k$ for all $j$), `optPaperFourierVec`
coincides with `optWmmseFourierVec`. -/
theorem optPaperFourierVec_eq_optWmmseFourierVec_of_const_rho {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (k : Fin K)
    (hconst : ∀ j : Fin K, ρ j = ρ k) :
    optPaperFourierVec N ρ H ζ k = optWmmseFourierVec N ρ H ζ k := by
  unfold optPaperFourierVec optWmmseFourierVec
  rw [paperQcqpMatrix_eq_wmmseQcqpMatrix_of_const_rho N ρ H ζ k hconst]
/-- For a single-user system (`[Subsingleton (Fin K)]`), `optPaperFourierVec` and
`optWmmseFourierVec` coincide identically. -/
theorem optPaperFourierVec_eq_optWmmseFourierVec_subsingleton {K : ℕ} [Subsingleton (Fin K)]
    (N : Fin 3 → ℕ) (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) :
    optPaperFourierVec N ρ H ζ = optWmmseFourierVec N ρ H ζ :=
  funext fun k ↦ optPaperFourierVec_eq_optWmmseFourierVec_of_const_rho N ρ H ζ k
    fun j ↦ congrArg ρ (Subsingleton.elim j k)
private theorem re_inner_weighted_sum_fourierOuterProd {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (w : FourierVec N) :
    (⟪w, fourierMatVecMul N
      (∑ j : Fin K, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)) w⟫_ℂ).re =
      ∑ j : Fin K, ρ j * ‖⟪H j, w⟫_ℂ‖ ^ 2 := by
  rw [fourierMatVecMul_sum, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMatVecMul_smul_left, inner_smul_right, inner_fourierMatVecMul_fourierOuterProd_self]
  have hcast : (ρ j : ℂ) * ((‖⟪H j, w⟫_ℂ‖ : ℂ) ^ 2) = ((ρ j * ‖⟪H j, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  exact (congrArg Complex.re hcast).trans (Complex.ofReal_re _)

/-- Separable rearrangement of the $\mathcal{P}_5$ objective across the transmit vectors
$\mathbf{w}_k$:
$\sum_{k=1}^K \rho_k (\sum_{j=1}^K |\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 -
2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\}) =
\sum_{k=1}^K (\mathbf{w}_k^{\mathrm{H}}(\sum_{j=1}^K \rho_j
\mathbf{h}_j\mathbf{h}_j^{\mathrm{H}})\mathbf{w}_k -
2\rho_k\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_k\})$. -/
theorem qcqpObjective_eq_sum_separable {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H W : Fin K → FourierVec N) :
    qcqpObjective N ρ H W =
      ∑ k : Fin K,
        ((⟪W k, fourierMatVecMul N
          (∑ j : Fin K, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)) (W k)⟫_ℂ).re -
          2 * ρ k * (⟪H k, W k⟫_ℂ).re) := by
  unfold qcqpObjective qcqpUserObj
  simp only [mul_sub, Finset.sum_sub_distrib, re_inner_weighted_sum_fourierOuterProd]
  congr 1
  · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Lagrangian function
$\mathcal{L}(\mathbf{w}, \zeta) = \sum_{k=1}^K \rho_k (\sum_{j=1}^K
|\mathbf{h}_k^{\mathrm{H}}\mathbf{w}_j|^2 - 2\,\mathrm{Re}\{\mathbf{h}_k^{\mathrm{H}}
\mathbf{w}_k\}) + \zeta (\sum_{k=1}^K \|\mathbf{w}_k\|^2 - P_{\mathrm{T}})$
of subproblem $\mathcal{P}_5$. -/
@[nolint defsWithUnderscore]
noncomputable def qcqpLagrangian {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) : ℝ :=
  qcqpObjective N ρ H W + ζ * (qcqpTotalPower N W - P_T)
theorem qcqpLagrangian_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) :
    qcqpLagrangian N ρ H P_T ζ W = qcqpObjective N ρ H W + ζ * (qcqpTotalPower N W - P_T) := by rfl
/-- Separable quadratic-form decomposition of `qcqpLagrangian` in terms of `wmmseQcqpMatrix`. -/
theorem qcqpLagrangian_eq_sum_quadratic {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) :
    qcqpLagrangian N ρ H P_T ζ W =
      (∑ k : Fin K,
        ((⟪W k, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) (W k)⟫_ℂ).re -
          2 * ρ k * (⟪H k, W k⟫_ℂ).re)) - ζ * P_T := by
  rw [qcqpLagrangian_def, qcqpObjective_eq_sum_separable, qcqpTotalPower_def, mul_sub,
    Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; unfold wmmseQcqpMatrix
  rw [fourierMatVecMul_add_left, inner_add_right, Complex.add_re, fourierMatVecMul_smul_left,
    fourierMatVecMul_one, inner_smul_right, Complex.re_ofReal_mul]
  have hnorm : (⟪W k, W k⟫_ℂ).re = ‖W k‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hnorm]; ring

private theorem fourierQuad_complete_square {N : Fin 3 → ℕ} {M : FourierMat N}
    (hM : M.IsHermitian) {w w₀ h : FourierVec N} {r : ℝ}
    (hMw₀ : fourierMatVecMul N M w₀ = (r : ℂ) • h) :
    (⟪w, fourierMatVecMul N M w⟫_ℂ).re - 2 * r * (⟪h, w⟫_ℂ).re =
      ((⟪w₀, fourierMatVecMul N M w₀⟫_ℂ).re - 2 * r * (⟪h, w₀⟫_ℂ).re) +
        (⟪w - w₀, fourierMatVecMul N M (w - w₀)⟫_ℂ).re := by
  have h1 : (⟪w, fourierMatVecMul N M w₀⟫_ℂ).re = r * (⟪h, w⟫_ℂ).re := by
    rw [hMw₀, inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm h w, Complex.conj_re]
  have h2 : (⟪w₀, fourierMatVecMul N M w⟫_ℂ).re = r * (⟪h, w⟫_ℂ).re := by
    rw [re_inner_fourierHermitian_symm hM, h1]
  have h3 : (⟪w₀, fourierMatVecMul N M w₀⟫_ℂ).re = r * (⟪h, w₀⟫_ℂ).re := by
    rw [hMw₀, inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm h w₀, Complex.conj_re]
  have hexp : (⟪w - w₀, fourierMatVecMul N M (w - w₀)⟫_ℂ).re =
      (⟪w, fourierMatVecMul N M w⟫_ℂ).re - (⟪w, fourierMatVecMul N M w₀⟫_ℂ).re -
        ((⟪w₀, fourierMatVecMul N M w⟫_ℂ).re - (⟪w₀, fourierMatVecMul N M w₀⟫_ℂ).re) := by
    rw [fourierMatVecMul_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re]
  linarith

/-- Completing the square for the $\mathcal{P}_5$ Lagrangian around `optWmmseFourierVec`. -/
theorem qcqpLagrangian_eq_min_add_quad {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (W : Fin K → FourierVec N) :
    qcqpLagrangian N ρ H P_T ζ W =
      qcqpLagrangian N ρ H P_T ζ (optWmmseFourierVec N ρ H ζ) +
        ∑ k : Fin K,
          (⟪W k - optWmmseFourierVec N ρ H ζ k,
            fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)
              (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re := by
  rw [qcqpLagrangian_eq_sum_quadratic N ρ H P_T ζ W,
    qcqpLagrangian_eq_sum_quadratic N ρ H P_T ζ (optWmmseFourierVec N ρ H ζ)]
  have hM : (wmmseQcqpMatrix N ρ H ζ).IsHermitian := isHermitian_wmmseQcqpMatrix N ρ H ζ
  have hsum :
      (∑ k : Fin K, ((⟪W k, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) (W k)⟫_ℂ).re -
        2 * ρ k * (⟪H k, W k⟫_ℂ).re)) =
      (∑ k : Fin K, ((⟪optWmmseFourierVec N ρ H ζ k,
        fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) (optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re -
        2 * ρ k * (⟪H k, optWmmseFourierVec N ρ H ζ k⟫_ℂ).re)) +
      ∑ k : Fin K, (⟪W k - optWmmseFourierVec N ρ H ζ k,
        fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)
          (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact fourierQuad_complete_square hM
      (fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ k)
  linarith

/-- Global Lagrangian optimality of `optWmmseFourierVec`: for $\rho_j \ge 0$ and $\zeta > 0$,
`optWmmseFourierVec` minimizes `qcqpLagrangian` over all $\mathbf{W} \in (\mathbb{C}^{3N_F})^K$. -/
theorem qcqpLagrangian_optWmmseFourierVec_le {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (W : Fin K → FourierVec N) :
    qcqpLagrangian N ρ H P_T ζ (optWmmseFourierVec N ρ H ζ) ≤ qcqpLagrangian N ρ H P_T ζ W := by
  rw [qcqpLagrangian_eq_min_add_quad N ρ H P_T hρ hζ W]
  have hpos : 0 ≤ ∑ k : Fin K, (⟪W k - optWmmseFourierVec N ρ H ζ k,
      fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [inner_fourierMatVecMul_eq_dotProduct]
      exact (posSemidef_wmmseQcqpMatrix N ρ H hρ hζ.le).re_dotProduct_nonneg _
  linarith

/-- Strict uniqueness of the Lagrangian minimizer `optWmmseFourierVec` for $\rho_j \ge 0$ and
$\zeta > 0$. -/
theorem qcqpLagrangian_eq_optWmmseFourierVec_iff {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (W : Fin K → FourierVec N) :
    qcqpLagrangian N ρ H P_T ζ W =
      qcqpLagrangian N ρ H P_T ζ (optWmmseFourierVec N ρ H ζ) ↔
      W = optWmmseFourierVec N ρ H ζ := by
  constructor
  · intro heq
    rw [qcqpLagrangian_eq_min_add_quad N ρ H P_T hρ hζ W] at heq
    have hsum_zero : (∑ k : Fin K, (⟪W k - optWmmseFourierVec N ρ H ζ k,
        fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)
          (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re) = 0 := by linarith
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ (⟪W k - optWmmseFourierVec N ρ H ζ k,
          fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)
            (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re := fun k _ ↦ by
      rw [inner_fourierMatVecMul_eq_dotProduct]
      exact (posSemidef_wmmseQcqpMatrix N ρ H hρ hζ.le).re_dotProduct_nonneg _
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    funext k; have hk := hterm_zero k (Finset.mem_univ k); by_contra hne
    have hsub : (W k - optWmmseFourierVec N ρ H ζ k).ofLp ≠ 0 :=
      fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < (⟪W k - optWmmseFourierVec N ρ H ζ k,
        fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)
          (W k - optWmmseFourierVec N ρ H ζ k)⟫_ℂ).re := by
      rw [inner_fourierMatVecMul_eq_dotProduct]
      exact (posDef_wmmseQcqpMatrix N ρ H hρ hζ).re_dotProduct_pos hsub
    linarith
  · rintro rfl; rfl

/-- **Constrained KKT global optimality for subproblem $\mathcal{P}_5$**: If $\rho_j \ge 0$,
$\zeta > 0$, `optWmmseFourierVec` satisfies the power constraint $P_{\mathrm{T}}$, and
complementary slackness $\zeta (\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}\|^2 - P_{\mathrm{T}}) =
0$ holds, then `optWmmseFourierVec` globally minimizes `qcqpObjective` over all power-feasible
$\mathbf{W}$. -/
theorem qcqpObjective_optWmmseFourierVec_le_of_kkt {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ)
    (hslack : ζ * (qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) - P_T) = 0)
    {W : Fin K → FourierVec N} (hW : qcqpTotalPower N W ≤ P_T) :
    qcqpObjective N ρ H (optWmmseFourierVec N ρ H ζ) ≤ qcqpObjective N ρ H W := by
  have hL_opt : qcqpLagrangian N ρ H P_T ζ (optWmmseFourierVec N ρ H ζ) =
      qcqpObjective N ρ H (optWmmseFourierVec N ρ H ζ) := by
    rw [qcqpLagrangian_def, hslack, add_zero]
  have hL_W : qcqpLagrangian N ρ H P_T ζ W ≤ qcqpObjective N ρ H W := by
    rw [qcqpLagrangian_def]
    have hnonpos : ζ * (qcqpTotalPower N W - P_T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hζ.le (sub_nonpos.mpr hW)
    linarith
  exact (hL_opt.symm.trans_le (qcqpLagrangian_optWmmseFourierVec_le N ρ H P_T hρ hζ W)).trans hL_W

/-- Unswapped separable Lagrangian minimized by the literal printed formula `optPaperFourierVec`. -/
@[nolint defsWithUnderscore]
noncomputable def paperSeparableLagrangian {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) : ℝ :=
  (∑ k : Fin K, (ρ k * (∑ j : Fin K, ‖⟪H j, W k⟫_ℂ‖ ^ 2) - 2 * ρ k * (⟪H k, W k⟫_ℂ).re)) +
    ζ * (qcqpTotalPower N W - P_T)
theorem paperSeparableLagrangian_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) :
    paperSeparableLagrangian N ρ H P_T ζ W =
      (∑ k : Fin K, (ρ k * (∑ j : Fin K, ‖⟪H j, W k⟫_ℂ‖ ^ 2) - 2 * ρ k * (⟪H k, W k⟫_ℂ).re)) +
        ζ * (qcqpTotalPower N W - P_T) := by rfl
private theorem paperSeparableLagrangian_eq_sum_quadratic {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) (W : Fin K → FourierVec N) :
    paperSeparableLagrangian N ρ H P_T ζ W =
      (∑ k : Fin K, ((⟪W k, fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k) (W k)⟫_ℂ).re -
        2 * ρ k * (⟪H k, W k⟫_ℂ).re)) - ζ * P_T := by
  rw [paperSeparableLagrangian_def, qcqpTotalPower_def, mul_sub, Finset.mul_sum,
    ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; unfold paperQcqpMatrix
  rw [fourierMatVecMul_add_left, inner_add_right, Complex.add_re, fourierMatVecMul_smul_left,
    inner_smul_right, Complex.re_ofReal_mul, fourierMatVecMul_sum, inner_sum, Complex.re_sum,
    fourierMatVecMul_smul_left, fourierMatVecMul_one, inner_smul_right, Complex.re_ofReal_mul]
  have hsum :
      (∑ j : Fin K, (⟪W k, fourierMatVecMul N (fourierOuterProd N (H j) (H j)) (W k)⟫_ℂ).re) =
        ∑ j : Fin K, ‖⟪H j, W k⟫_ℂ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_fourierMatVecMul_fourierOuterProd_self]; norm_cast
  have hnorm : (⟪W k, W k⟫_ℂ).re = ‖W k‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hsum, hnorm]; ring

/-- The literal update `optPaperFourierVec` minimizes the unswapped separable Lagrangian
`paperSeparableLagrangian` for $\rho_j \ge 0$ and $\zeta > 0$. -/
theorem paperSeparableLagrangian_optPaperFourierVec_le {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (W : Fin K → FourierVec N) :
    paperSeparableLagrangian N ρ H P_T ζ (optPaperFourierVec N ρ H ζ) ≤
      paperSeparableLagrangian N ρ H P_T ζ W := by
  rw [paperSeparableLagrangian_eq_sum_quadratic N ρ H P_T ζ W,
    paperSeparableLagrangian_eq_sum_quadratic N ρ H P_T ζ (optPaperFourierVec N ρ H ζ)]
  refine sub_le_sub_right (Finset.sum_le_sum fun k _ ↦ ?_) (ζ * P_T)
  have hMk : (paperQcqpMatrix N ρ H ζ k).IsHermitian :=
    isHermitian_paperQcqpMatrix N ρ H ζ k
  have hsq := fourierQuad_complete_square (w := W k) hMk
    (fourierMatVecMul_paperQcqpMatrix_optPaperFourierVec N ρ H k (hρ k) hζ)
  have hnonneg : 0 ≤ (⟪W k - optPaperFourierVec N ρ H ζ k,
      fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k)
        (W k - optPaperFourierVec N ρ H ζ k)⟫_ℂ).re := by
    rw [inner_fourierMatVecMul_eq_dotProduct]
    exact (posSemidef_paperQcqpMatrix N ρ H k (hρ k) hζ.le).re_dotProduct_nonneg _
  linarith
/-- **Concrete $K = 2$ distinct-weight counterexample for Eq. (26)**:
With $K = 2$ users, distinct positive weights $\bm{\rho} = (1, 2)$, Lagrange multiplier
$\zeta = 1$, power budget $P_{\mathrm{T}} = 1$, and unit channel vectors
$\mathbf{h}_0 = \mathbf{h}_1 = \mathbf{e}_0$, the literal formula `optPaperFourierVec` differs
from the true WMMSE stationary point `optWmmseFourierVec` and achieves a strictly larger (worse)
value of the $\mathcal{P}_5$ Lagrangian `qcqpLagrangian`. -/
theorem errata_eq26_distinct_rho_counterexample :
    let N : Fin 3 → ℕ := ![0, 0, 0]; let p₀ : FourierVecIdx N := (⟨0, zero_mem_modeBox3D N⟩, 0)
    let e₀ : FourierVec N := EuclideanSpace.single p₀ (1 : ℂ)
    let ρ : Fin 2 → ℝ := ![1, 2]; let H : Fin 2 → FourierVec N := fun _ ↦ e₀
    (∀ k : Fin 2, 0 < ρ k) ∧ (0 : ℝ) < 1 ∧
      optPaperFourierVec N ρ H 1 ≠ optWmmseFourierVec N ρ H 1 ∧
      qcqpLagrangian N ρ H 1 1 (optWmmseFourierVec N ρ H 1) <
        qcqpLagrangian N ρ H 1 1 (optPaperFourierVec N ρ H 1) := by
  dsimp only
  let N : Fin 3 → ℕ := ![0, 0, 0]; let p₀ : FourierVecIdx N := (⟨0, zero_mem_modeBox3D N⟩, 0)
  let e₀ : FourierVec N := EuclideanSpace.single p₀ (1 : ℂ)
  let ρ : Fin 2 → ℝ := ![1, 2]; let H : Fin 2 → FourierVec N := fun _ ↦ e₀
  have hρ_pos : ∀ k : Fin 2, 0 < ρ k := fun k ↦ by fin_cases k <;> norm_num [ρ]
  have hρ_nonneg : ∀ k : Fin 2, 0 ≤ ρ k := fun k ↦ (hρ_pos k).le
  have hζ : (0 : ℝ) < 1 := zero_lt_one
  have he₀_apply : e₀ p₀ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    have hnorm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  have hOuter_e₀ : fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ = e₀ := by
    rw [fourierMatVecMul_fourierOuterProd, he₀_inner, one_smul]
  have hWmmse_e₀ : fourierMatVecMul N (wmmseQcqpMatrix N ρ H 1) e₀ = (4 : ℂ) • e₀ := by
    unfold wmmseQcqpMatrix
    rw [fourierMatVecMul_add_left, fourierMatVecMul_sum, Fin.sum_univ_two,
      fourierMatVecMul_smul_left, fourierMatVecMul_smul_left,
      fourierMatVecMul_smul_left, fourierMatVecMul_one]
    change ((1 : ℝ) : ℂ) • fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      ((2 : ℝ) : ℂ) • fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      ((1 : ℝ) : ℂ) • e₀ = (4 : ℂ) • e₀
    rw [hOuter_e₀, ← add_smul, ← add_smul]; norm_num
  have hPaper_e₀ : fourierMatVecMul N (paperQcqpMatrix N ρ H 1 0) e₀ = (3 : ℂ) • e₀ := by
    unfold paperQcqpMatrix
    rw [fourierMatVecMul_add_left, fourierMatVecMul_smul_left, fourierMatVecMul_sum,
      Fin.sum_univ_two, fourierMatVecMul_smul_left, fourierMatVecMul_one]
    change ((1 : ℝ) : ℂ) • (fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀) + ((1 : ℝ) : ℂ) • e₀ = (3 : ℂ) • e₀
    rw [hOuter_e₀]; ext p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]; ring
  have hne : optPaperFourierVec N ρ H 1 ≠ optWmmseFourierVec N ρ H 1 := by
    intro heq
    have heq0 : optPaperFourierVec N ρ H 1 0 = optWmmseFourierVec N ρ H 1 0 := congrFun heq 0
    have h1 := fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ_nonneg hζ 0
    have h2 := fourierMatVecMul_paperQcqpMatrix_optPaperFourierVec N ρ H 0 (hρ_nonneg 0) hζ
    change fourierMatVecMul N (wmmseQcqpMatrix N ρ H 1) (optWmmseFourierVec N ρ H 1 0) =
      ((1 : ℝ) : ℂ) • e₀ at h1
    change fourierMatVecMul N (paperQcqpMatrix N ρ H 1 0) (optPaperFourierVec N ρ H 1 0) =
      ((1 : ℝ) : ℂ) • e₀ at h2
    rw [Complex.ofReal_one, one_smul] at h1 h2
    have hW_val : optWmmseFourierVec N ρ H 1 0 = (4⁻¹ : ℂ) • e₀ := by
      have hmul := congrArg (fourierMatVecMul N (wmmseQcqpMatrix N ρ H 1)⁻¹) hWmmse_e₀
      rw [← fourierMatVecMul_mul,
        Matrix.nonsing_inv_mul _ (isUnit_det_wmmseQcqpMatrix N ρ H hρ_nonneg hζ),
        fourierMatVecMul_one, fourierMatVecMul_smul] at hmul
      unfold optWmmseFourierVec
      change ((1 : ℝ) : ℂ) • fourierMatVecMul N (wmmseQcqpMatrix N ρ H 1)⁻¹ e₀ = _
      rw [Complex.ofReal_one, one_smul]
      have hsmul := congrArg (fun v : FourierVec N ↦ (4⁻¹ : ℂ) • v) hmul.symm
      simpa [smul_smul] using hsmul
    rw [heq0, hW_val, fourierMatVecMul_smul, hPaper_e₀, smul_smul] at h2
    have hp := congrArg (fun v : FourierVec N ↦ v p₀) h2
    simp only [PiLp.smul_apply, he₀_apply, smul_eq_mul, mul_one] at hp; norm_num at hp
  have hlt : qcqpLagrangian N ρ H 1 1 (optWmmseFourierVec N ρ H 1) <
      qcqpLagrangian N ρ H 1 1 (optPaperFourierVec N ρ H 1) :=
    lt_of_le_of_ne (qcqpLagrangian_optWmmseFourierVec_le N ρ H 1 hρ_nonneg hζ _) fun hL_eq ↦
      hne ((qcqpLagrangian_eq_optWmmseFourierVec_iff N ρ H 1 hρ_nonneg hζ _).mp hL_eq.symm)
  exact ⟨hρ_pos, hζ, hne, hlt⟩

/-! ### Pattern Reconstruction (Eq. (28)) and Algorithm 1 Sum-Rate Monotonicity -/

/-- Reconstructed continuous CAP-MIMO pattern profile
$\bm{\theta}_k^{\mathrm{opt}}(\mathbf{s}) = \sum_{\mathbf{n}}^{\mathbf{N}}
\Psi_{\mathbf{n}}(\mathbf{s})\mathbf{w}_{k,\mathbf{n}}^{\mathrm{opt}}$ synthesized from the
vectorized Fourier coefficient vectors $\mathbf{W}_{\mathrm{opt}}$. -/
@[nolint defsWithUnderscore]
noncomputable def reconstructOptPattern {K : ℕ} (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (W_opt : Fin K → FourierVec N) (k : Fin K)
    (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  truncatedPattern A_T L N (unpackFourierVec N (W_opt k)) s
theorem reconstructOptPattern_def {K : ℕ} (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (W_opt : Fin K → FourierVec N) (k : Fin K) (s : EuclideanSpace ℝ (Fin 3)) :
    reconstructOptPattern A_T L N W_opt k s =
      truncatedPattern A_T L N (unpackFourierVec N (W_opt k)) s := by rfl

private theorem continuous_fourierBasis3D (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    Continuous (fourierBasis3D A_T L n) := by
  have hfun : fourierBasis3D A_T L n = fun s ↦
      (1 / (Real.sqrt A_T : ℂ)) * Complex.exp
        (Complex.I * 2 * (Real.pi : ℂ) * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ)) :=
    funext fun s ↦ fourierBasis3D_def A_T L n s
  rw [hfun]
  refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))

private theorem continuous_truncatedPattern (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) :
    Continuous (truncatedPattern A_T L N w_k) := by
  have hfun : truncatedPattern A_T L N w_k =
      fun s ↦ ∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • w_k n :=
    funext fun s ↦ truncatedPattern_def A_T L N w_k s
  rw [hfun]
  exact continuous_finsetSum _ fun n _ ↦
    (continuous_fourierBasis3D A_T L n).smul continuous_const

private theorem norm_fourierBasis3D_any (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    ‖fourierBasis3D A_T L n s‖ = 1 / Real.sqrt A_T := by
  rw [fourierBasis3D_def]
  have hexp :
      Complex.I * 2 * (Real.pi : ℂ) * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ) =
        ((2 * Real.pi * ∑ i : Fin 3, (n i : ℝ) / L i * s i : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem norm_truncatedPattern_le (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (w_k : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) :
    ‖truncatedPattern A_T L N w_k s‖ ≤ (1 / Real.sqrt A_T) * ∑ n ∈ modeBox3D N, ‖w_k n‖ := by
  rw [truncatedPattern_def]
  calc
    ‖∑ n ∈ modeBox3D N, fourierBasis3D A_T L n s • w_k n‖
        ≤ ∑ n ∈ modeBox3D N, ‖fourierBasis3D A_T L n s • w_k n‖ := norm_sum_le _ _
    _ = (1 / Real.sqrt A_T) * ∑ n ∈ modeBox3D N, ‖w_k n‖ := by
        simp_rw [norm_smul, norm_fourierBasis3D_any, ← Finset.mul_sum]

/-- Every finite-mode reconstructed pattern `reconstructOptPattern A_T L N W k` is continuous and
globally bounded, hence square-integrable on any finite-measure aperture $(\mathcal{S}_{\mathrm{T}},
\mu)$. -/
theorem memLp_two_reconstructOptPattern {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (hμ : μ S_T ≠ ⊤) (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (W : Fin K → FourierVec N) (k : Fin K) :
    MemLp (reconstructOptPattern A_T L N W k) 2 (μ.restrict S_T) := by
  have hfun : reconstructOptPattern A_T L N W k =
      truncatedPattern A_T L N (unpackFourierVec N (W k)) :=
    funext fun s ↦ reconstructOptPattern_def A_T L N W k s
  rw [hfun]
  exact memLp_two_of_continuous_bound hμ
    (continuous_truncatedPattern A_T L N (unpackFourierVec N (W k)))
    ((1 / Real.sqrt A_T) * ∑ n ∈ modeBox3D N, ‖unpackFourierVec N (W k) n‖)
    (norm_truncatedPattern_le A_T L N (unpackFourierVec N (W k)))

/-- Under mode orthonormality on $(\mathcal{S}_{\mathrm{T}}, \mu)$, the total continuous transmit
power of `reconstructOptPattern` equals `qcqpTotalPower N W`. -/
theorem totalTransmitPower_reconstructOptPattern_eq_qcqpTotalPower {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ) (W : Fin K → FourierVec N)
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L (modeBox3D N : Set (Fin 3 → ℤ)))
    (hInt : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ) :
    totalTransmitPower μ S_T (reconstructOptPattern A_T L N W) = qcqpTotalPower N W := by
  change totalTransmitPower μ S_T
    (fun k ↦ truncatedPattern A_T L N (unpackFourierVec N (W k))) = _
  rw [totalTransmitPower_truncatedPattern_eq_totalTruncatedPower μ S_T A_T L N _ hOrtho hInt,
    ← qcqpTotalPower_packFourierVec_eq]; simp

/-- Under finite aperture measure $\mu(\mathcal{S}_{\mathrm{T}}) \neq \infty$ and mode
orthonormality on $(\mathcal{S}_{\mathrm{T}}, \mu)$, `reconstructOptPattern` satisfies
`IsPowerFeasible` if and only if $\sum_{k=1}^K \|\mathbf{W}_k\|^2 \le P_{\mathrm{T}}$. -/
theorem isPowerFeasible_reconstructOptPattern_iff {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ) (P_T : ℝ) (W : Fin K → FourierVec N)
    (hμ : μ S_T ≠ ⊤)
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L (modeBox3D N : Set (Fin 3 → ℤ)))
    (hInt : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ) :
    IsPowerFeasible μ S_T P_T (reconstructOptPattern A_T L N W) ↔ qcqpTotalPower N W ≤ P_T := by
  rw [isPowerFeasible_iff,
    totalTransmitPower_reconstructOptPattern_eq_qcqpTotalPower μ S_T A_T L N W hOrtho hInt]
  exact and_iff_right (memLp_two_reconstructOptPattern μ S_T hμ A_T L N W)

/-- The continuous subproblem $\mathcal{P}_3$ objective $g_k$ evaluated on
`reconstructOptPattern A_T L N W` equals `qcqpUserObj` evaluated on the packed effective channel
vectors and $\mathbf{W}$. -/
theorem patternSubObjG_reconstructOptPattern_eq_qcqpUserObj {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin K → EuclideanSpace ℂ (Fin 3)) (W : Fin K → FourierVec N) (k : Fin K)
    (hInt : ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G k s) S_T μ) :
    patternSubObjG μ S_T G ψ (reconstructOptPattern A_T L N W) k =
      qcqpUserObj N (fun j ↦ packFourierVec N (effChannelMode μ S_T A_T L G ψ j)) W k := by
  change patternSubObjG μ S_T G ψ
    (fun j ↦ truncatedPattern A_T L N (unpackFourierVec N (W j))) k = _
  rw [patternSubObjG_truncatedPattern_eq_discreteSubObjGHat μ S_T A_T L N G ψ _ k hInt,
    ← qcqpUserObj_packFourierVec_eq]; simp

/-- **Algorithm 1 Alternating Optimization Monotonicity (Standard WMMSE Order)**:
In any iteration of Algorithm 1 with $\sigma \neq 0$, updating the receiver combiners to the MMSE
combiners $\bm{\psi}^{\mathrm{next}} = \bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$
first, then updating the weights to
$\bm{\rho}^{\mathrm{next}} = \bm{\rho}^{\mathrm{opt}}(\bm{\theta}^{\mathrm{curr}},
\bm{\psi}^{\mathrm{next}})$ (swapping the printed order of `CAP-MIMO-conference.tex`, lines
308–309, which updates $\bm{\rho}$ before $\bm{\psi}$), and finally updating the patterns to any
$\bm{\theta}^{\mathrm{next}}$ that does not increase
$\sum_{k=1}^K \rho_k^{\mathrm{next}} g_k(\bm{\theta})$ guarantees
$R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le
R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}}, \bm{\psi}^{\mathrm{next}}, \bm{\theta}^{\mathrm{next}})
\le R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$. (For the literal printed order, see
`wmmseObjective_le_of_printed_alternating_step`.) -/
theorem sumRate_le_of_alternating_step {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ_curr θ_next : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0)
    (hstep :
      (∑ k : Fin K, optWeight μ S_T G θ_curr σ (mmseCombiner μ S_T G θ_curr σ) k *
        patternSubObjG μ S_T G (mmseCombiner μ S_T G θ_curr σ) θ_next k) ≤
      ∑ k : Fin K, optWeight μ S_T G θ_curr σ (mmseCombiner μ S_T G θ_curr σ) k *
        patternSubObjG μ S_T G (mmseCombiner μ S_T G θ_curr σ) θ_curr k) :
    sumRate μ S_T G θ_curr σ ≤
      wmmseObjective μ S_T G θ_next σ
        (optWeight μ S_T G θ_curr σ (mmseCombiner μ S_T G θ_curr σ))
        (mmseCombiner μ S_T G θ_curr σ) ∧
      sumRate μ S_T G θ_curr σ ≤ sumRate μ S_T G θ_next σ := by
  let ψ_next := mmseCombiner μ S_T G θ_curr σ; let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
  have h1 : sumRate μ S_T G θ_curr σ = wmmseObjective μ S_T G θ_curr σ ρ_next ψ_next :=
    (wmmseObjective_mmse_eq_sumRate μ S_T G θ_curr hσ).symm
  have h2 : wmmseObjective μ S_T G θ_curr σ ρ_next ψ_next ≤
      wmmseObjective μ S_T G θ_next σ ρ_next ψ_next :=
    (wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le
      μ S_T G θ_curr θ_next σ ρ_next ψ_next).mpr hstep
  have h3 : wmmseObjective μ S_T G θ_next σ ρ_next ψ_next ≤ sumRate μ S_T G θ_next σ :=
    wmmseObjective_le_sumRate μ S_T G θ_next hσ ρ_next
      (optWeight_pos μ S_T G θ_curr hσ ψ_next) ψ_next
  exact ⟨h1.trans_le h2, (h1.trans_le h2).trans h3⟩

/-- **Full Algorithm 1 KKT Step Monotonicity and Power Feasibility (Standard WMMSE Order)**:
When the current pattern profile $\bm{\theta}^{\mathrm{curr}} =
\mathrm{reconstructOptPattern}(\mathbf{W}^{\mathrm{curr}})$ satisfies
$\sum_{k=1}^K \|\mathbf{W}_k^{\mathrm{curr}}\|^2 \le P_{\mathrm{T}}$ and the Lagrange multiplier
$\zeta > 0$ satisfies the KKT power-feasibility and complementary slackness conditions for the
standard WMMSE update order ($\bm{\psi}^{\mathrm{next}}$ before $\bm{\rho}^{\mathrm{next}}$,
swapping Algorithm 1 lines 308–309) and effective channels $\mathbf{H}^{\mathrm{next}}$ on
a finite-measure aperture $(\mathcal{S}_{\mathrm{T}}, \mu)$, the reconstructed pattern profile
$\bm{\theta}^{\mathrm{next}}$ is power-feasible (`IsPowerFeasible`) and achieves
$R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le
R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$. -/
theorem sumRate_le_reconstructOptPattern_of_kkt {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) {P_T ζ : ℝ}
    (W_curr : Fin K → FourierVec N) (hW_curr : qcqpTotalPower N W_curr ≤ P_T)
    (hμ : μ S_T ≠ ⊤)
    (hOrtho : IsOrthonormalModeSet μ S_T A_T L (modeBox3D N : Set (Fin 3 → ℤ)))
    (hIntBasis : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D A_T L m s) * fourierBasis3D A_T L n s) S_T μ)
    (hIntGreen : ∀ k : Fin K, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • G k s) S_T μ)
    (hζ : 0 < ζ)
    (hfeas :
      let θ_curr := reconstructOptPattern A_T L N W_curr
      let ψ_next := mmseCombiner μ S_T G θ_curr σ; let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
      let H := fun k ↦ packFourierVec N (effChannelMode μ S_T A_T L G ψ_next k)
      qcqpTotalPower N (optWmmseFourierVec N ρ_next H ζ) ≤ P_T)
    (hslack :
      let θ_curr := reconstructOptPattern A_T L N W_curr
      let ψ_next := mmseCombiner μ S_T G θ_curr σ; let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
      let H := fun k ↦ packFourierVec N (effChannelMode μ S_T A_T L G ψ_next k)
      ζ * (qcqpTotalPower N (optWmmseFourierVec N ρ_next H ζ) - P_T) = 0) :
    let θ_curr := reconstructOptPattern A_T L N W_curr
    let ψ_next := mmseCombiner μ S_T G θ_curr σ; let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
    let H := fun k ↦ packFourierVec N (effChannelMode μ S_T A_T L G ψ_next k)
    let θ_next := reconstructOptPattern A_T L N (optWmmseFourierVec N ρ_next H ζ)
    IsPowerFeasible μ S_T P_T θ_next ∧ sumRate μ S_T G θ_curr σ ≤ sumRate μ S_T G θ_next σ := by
  dsimp only
  let θ_curr := reconstructOptPattern A_T L N W_curr
  let ψ_next := mmseCombiner μ S_T G θ_curr σ; let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
  let H := fun k ↦ packFourierVec N (effChannelMode μ S_T A_T L G ψ_next k)
  let W_next := optWmmseFourierVec N ρ_next H ζ; let θ_next := reconstructOptPattern A_T L N W_next
  have hρ_nonneg : ∀ j : Fin K, 0 ≤ ρ_next j :=
    fun j ↦ (optWeight_pos μ S_T G θ_curr hσ ψ_next j).le
  have hpow : IsPowerFeasible μ S_T P_T θ_next :=
    (isPowerFeasible_reconstructOptPattern_iff μ S_T A_T L N P_T W_next hμ hOrtho hIntBasis).mpr
      hfeas
  have hobj_eq (W : Fin K → FourierVec N) :
      (∑ k : Fin K, ρ_next k * patternSubObjG μ S_T G ψ_next (reconstructOptPattern A_T L N W) k) =
        qcqpObjective N ρ_next H W := by
    unfold qcqpObjective; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [patternSubObjG_reconstructOptPattern_eq_qcqpUserObj
      μ S_T A_T L N G ψ_next W k (hIntGreen k)]
  have hstep : (∑ k : Fin K, ρ_next k * patternSubObjG μ S_T G ψ_next θ_next k) ≤
      ∑ k : Fin K, ρ_next k * patternSubObjG μ S_T G ψ_next θ_curr k := by
    rw [hobj_eq W_next, hobj_eq W_curr]
    exact qcqpObjective_optWmmseFourierVec_le_of_kkt N ρ_next H hρ_nonneg hζ hslack hW_curr
  exact ⟨hpow, (sumRate_le_of_alternating_step μ S_T G θ_curr θ_next hσ hstep).2⟩

/-- **Literal Printed Algorithm 1 WMMSE Surrogate Monotonicity**:
In the literal update order printed in Algorithm 1 (`CAP-MIMO-conference.tex`, lines 308–311),
where $\bm{\rho}^{\mathrm{next}} = \bm{\rho}^{\mathrm{opt}}(\bm{\theta}^{\mathrm{curr}},
\bm{\psi}^{\mathrm{curr}})$ is updated before $\bm{\psi}^{\mathrm{next}} =
\bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$ and $\bm{\theta}^{\mathrm{next}}$ does
not increase $\sum_{k=1}^K \rho_k^{\mathrm{next}} g_k(\bm{\theta})$, the WMMSE surrogate
objective $R_{\mathrm{sum}}'$ is monotonically nondecreasing:
$R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{curr}}, \bm{\psi}^{\mathrm{curr}},
\bm{\theta}^{\mathrm{curr}}) \le R_{\mathrm{sum}}'(\bm{\rho}^{\mathrm{next}},
\bm{\psi}^{\mathrm{next}}, \bm{\theta}^{\mathrm{next}}) \le
R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$. Unlike the swapped order of
`sumRate_le_of_alternating_step`, single-step monotonicity of $R_{\mathrm{sum}}$ itself can fail
in this printed order when $\bm{\psi}^{\mathrm{curr}} \neq
\bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$. -/
theorem wmmseObjective_le_of_printed_alternating_step {K : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
    (θ_curr θ_next : Fin K → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {σ : ℝ} (hσ : σ ≠ 0)
    (ρ_curr : Fin K → ℝ) (hρ_curr : ∀ k, 0 < ρ_curr k)
    (ψ_curr : Fin K → EuclideanSpace ℂ (Fin 3))
    (hstep :
      (∑ k : Fin K, optWeight μ S_T G θ_curr σ ψ_curr k *
        patternSubObjG μ S_T G (mmseCombiner μ S_T G θ_curr σ) θ_next k) ≤
      ∑ k : Fin K, optWeight μ S_T G θ_curr σ ψ_curr k *
        patternSubObjG μ S_T G (mmseCombiner μ S_T G θ_curr σ) θ_curr k) :
    let ρ_next := optWeight μ S_T G θ_curr σ ψ_curr
    let ψ_next := mmseCombiner μ S_T G θ_curr σ
    wmmseObjective μ S_T G θ_curr σ ρ_curr ψ_curr ≤
      wmmseObjective μ S_T G θ_next σ ρ_next ψ_next ∧
      wmmseObjective μ S_T G θ_next σ ρ_next ψ_next ≤ sumRate μ S_T G θ_next σ := by
  dsimp only
  let ρ_next := optWeight μ S_T G θ_curr σ ψ_curr
  let ψ_next := mmseCombiner μ S_T G θ_curr σ
  have hρ_next : ∀ k, 0 < ρ_next k := optWeight_pos μ S_T G θ_curr hσ ψ_curr
  have h1 : wmmseObjective μ S_T G θ_curr σ ρ_curr ψ_curr ≤
      wmmseObjective μ S_T G θ_curr σ ρ_next ψ_curr :=
    wmmseObjective_le_optWeight μ S_T G θ_curr hσ ρ_curr hρ_curr ψ_curr
  have hopt_comb : optCombiner μ S_T G θ_curr σ ρ_next = ψ_next := by
    funext k
    exact optCombiner_eq_mmseCombiner μ S_T G θ_curr σ ρ_next (hρ_next k).ne'
  have h2 : wmmseObjective μ S_T G θ_curr σ ρ_next ψ_curr ≤
      wmmseObjective μ S_T G θ_curr σ ρ_next ψ_next := by
    rw [← hopt_comb]
    exact wmmseObjective_le_optCombiner μ S_T G θ_curr hσ ρ_next hρ_next ψ_curr
  have h3 : wmmseObjective μ S_T G θ_curr σ ρ_next ψ_next ≤
      wmmseObjective μ S_T G θ_next σ ρ_next ψ_next :=
    (wmmseObjective_le_wmmseObjective_iff_sum_patternSubObjG_le
      μ S_T G θ_curr θ_next σ ρ_next ψ_next).mpr hstep
  have h4 : wmmseObjective μ S_T G θ_next σ ρ_next ψ_next ≤ sumRate μ S_T G θ_next σ :=
    wmmseObjective_le_sumRate μ S_T G θ_next hσ ρ_next hρ_next ψ_next
  exact ⟨(h1.trans h2).trans h3, h4⟩

end Papers.arxiv_2203_14264
