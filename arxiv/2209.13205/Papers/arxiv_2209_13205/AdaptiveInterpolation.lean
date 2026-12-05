module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Adaptive approximation
   of nonlinear eigenproblems by minimal rational interpolation", arXiv:2209.13205,
   https://arxiv.org/abs/2209.13205, DOI: https://doi.org/10.1002/pamm.202200032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MinimalRationalInterp
public import Papers.arxiv_2209_13205.Keldysh

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Adaptive Minimal Rational Interpolation and Greedy Eigenproblem Sampling

This module formalizes Sections 2, 2.1, and 2.2 of Davide Pradovera, *Adaptive approximation of
nonlinear eigenproblems by minimal rational interpolation*
(`paper.tex`), specializing the barycentric minimal rational
interpolation (MRI) framework of `NumericalAnalysis` to non-homogeneous nonlinear eigenproblem
resolvents $u(z) = T(z)^{-1} v$ and block resolvents $U(z) = T(z)^{-1} V$.

## Main declarations

- **Section 2 — Resolvent and block-resolvent minimal rational interpolation**:
  `AdaptiveInterpolation.resolventInterp`,
  `AdaptiveInterpolation.resolventInterp_apply_node`,
  `AdaptiveInterpolation.tendsto_resolventInterp_cobounded`,
  `AdaptiveInterpolation.tendsto_resolventInterp_cobounded_of_sum_eq_one`,
  `AdaptiveInterpolation.gramianMriWeights_resolvent_optimal`,
  `AdaptiveInterpolation.gramianMriWeights_resolvent_rayleigh_optimal`,
  `AdaptiveInterpolation.unitNormMri_resolvent_optimal`,
  `AdaptiveInterpolation.exists_unitNormMri_resolvent_eigenvector`,
  `AdaptiveInterpolation.exists_laurent_resolventInterp`,
  `AdaptiveInterpolation.exists_laurent_resolventInterp_of_linearIndependent`,
  `AdaptiveInterpolation.tendsto_sub_smul_resolventInterp`,
  `AdaptiveInterpolation.matrixToFrobenius`,
  `AdaptiveInterpolation.frobeniusGramian_apply`,
  `AdaptiveInterpolation.blockResolventGramian_apply`,
  `AdaptiveInterpolation.blockResolvent_mri_optimal`,
  `AdaptiveInterpolation.froissart_doublet_resolvent_witness`.
- **Section 2.2 — Greedy residual indicator and linear-pencil identity**:
  `AdaptiveInterpolation.greedyIndicator`,
  `AdaptiveInterpolation.greedyIndicator_eq_enorm_den_inv`,
  `AdaptiveInterpolation.greedyIndicator_eq_top_of_pole`,
  `AdaptiveInterpolation.greedyIndicator_apply_node`,
  `AdaptiveInterpolation.linearPencil`,
  `AdaptiveInterpolation.linearPencil_residual_enorm_identity`,
  `AdaptiveInterpolation.linearPencil_residual_identity`,
  `AdaptiveInterpolation.linearPencil_residual_le_iff_greedyIndicator_le`.
- **Section 2.2 — Greedy adaptive sampling loop, Remark 1, and Figure 1**:
  `AdaptiveInterpolation.IsGreedyMaximizer`, `AdaptiveInterpolation.appendSample`,
  `AdaptiveInterpolation.appendSample_injective`,
  `AdaptiveInterpolation.fig1Nodes`, `AdaptiveInterpolation.fig1WeightsCase1`,
  `AdaptiveInterpolation.fig1WeightsCase2`,
  `AdaptiveInterpolation.fig1_case1_clearedDenom`, `AdaptiveInterpolation.fig1_case1_denom`,
  `AdaptiveInterpolation.fig1_case1_pole`,
  `AdaptiveInterpolation.fig1_case1_unique_maximizer`,
  `AdaptiveInterpolation.fig1_case2_clearedDenom`, `AdaptiveInterpolation.fig1_case2_denom`,
  `AdaptiveInterpolation.fig1_case2_greedyIndicator_ofReal`,
  `AdaptiveInterpolation.fig1_case2_unique_maximizer`,
  `AdaptiveInterpolation.remark_one_snapshot_dependent_selection`.
- **Joint intended-domain non-vacuity witness**:
  `AdaptiveInterpolation.joint_mri_keldysh_arrowhead_witness`.

## Source correspondence

- `\label{sec:2}`, Footnotes 1 & 2:
  `AdaptiveInterpolation.resolventInterp`,
  `AdaptiveInterpolation.gramianMriWeights_resolvent_optimal`,
  `AdaptiveInterpolation.gramianMriWeights_resolvent_rayleigh_optimal`,
  `AdaptiveInterpolation.unitNormMri_resolvent_optimal`,
  `AdaptiveInterpolation.exists_unitNormMri_resolvent_eigenvector`,
  `AdaptiveInterpolation.matrixToFrobenius`,
  `AdaptiveInterpolation.frobeniusGramian_apply`,
  `AdaptiveInterpolation.blockResolvent_mri_optimal`.
- `\label{eq:poles}`, `\label{eq:residues}`:
  `AdaptiveInterpolation.exists_laurent_resolventInterp`,
  `AdaptiveInterpolation.exists_laurent_resolventInterp_of_linearIndependent`,
  `AdaptiveInterpolation.tendsto_sub_smul_resolventInterp`,
  `AdaptiveInterpolation.froissart_doublet_resolvent_witness`.
- `\label{sec:21}`, `\label{eq:res}`:
  `AdaptiveInterpolation.greedyIndicator`, `AdaptiveInterpolation.linearPencil`,
  `AdaptiveInterpolation.linearPencil_residual_enorm_identity`,
  `AdaptiveInterpolation.linearPencil_residual_identity`,
  `AdaptiveInterpolation.linearPencil_residual_le_iff_greedyIndicator_le`,
  `AdaptiveInterpolation.IsGreedyMaximizer`, `AdaptiveInterpolation.appendSample`,
  `AdaptiveInterpolation.appendSample_injective`.
- Figure 1 and Remark 1:
  `AdaptiveInterpolation.fig1_case1_denom`, `AdaptiveInterpolation.fig1_case1_pole`,
  `AdaptiveInterpolation.fig1_case1_unique_maximizer`,
  `AdaptiveInterpolation.fig1_case2_denom`,
  `AdaptiveInterpolation.fig1_case2_greedyIndicator_ofReal`,
  `AdaptiveInterpolation.fig1_case2_unique_maximizer`,
  `AdaptiveInterpolation.remark_one_snapshot_dependent_selection`.

## Formalization Notes

Literal `\label{eq:poles}` claims that $\lim_{z \to \lambda} \|\widetilde{u}(z)\| = \infty$ if
and only if $\lambda$ is a finite eigenvalue of the $(S + 1) \times (S + 1)$ arrowhead pencil
`(RatFunc.barycentricPencilE z q, RatFunc.barycentricPencilB)`. The reverse implication fails
whenever a Froissart-doublet cancellation causes numerator and denominator roots to coincide at
$\lambda$, even when $u_j = T(z_j)^{-1} v$ are genuine resolvent snapshots and $\lambda$ is a
true eigenvalue of $T$, as proved in
`AdaptiveInterpolation.froissart_doublet_resolvent_witness`.
-/

public section

open Filter Topology Matrix PaperLib
open scoped BigOperators ComplexOrder ENNReal

namespace Papers.arxiv_2209_13205

namespace AdaptiveInterpolation

/-! ### Section 2 — Vector- and Matrix-Valued Minimal Rational Interpolation on Resolvents -/

section ResolventMRI

/-- The barycentric rational interpolant $\widetilde{u}(x)$ built from non-homogeneous resolvent
snapshots $u(z_j) = T(z_j)^{-1} v$ at sample nodes $z_0, \dots, z_{S-1}$ with weights
$q_0, \dots, q_{S-1}$. -/
noncomputable def resolventInterp {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z q : Fin S → ℂ) (x : ℂ) : EuclideanSpace ℂ (Fin n) :=
  NumericalAnalysis.barycentricRationalInterp z
    (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) q x

/-- Definitional expansion of `AdaptiveInterpolation.resolventInterp`. -/
theorem resolventInterp_def {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z q : Fin S → ℂ) (x : ℂ) :
    resolventInterp T v z q x =
      NumericalAnalysis.barycentricRationalInterp z
        (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) q x := by
  rw [resolventInterp.eq_def]

@[simp, grind =]
theorem resolventInterp_apply {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z q : Fin S → ℂ) (x : ℂ) :
    resolventInterp T v z q x =
      NumericalAnalysis.barycentricRationalInterp z
        (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) q x := by
  rw [resolventInterp_def]

/-- At pairwise distinct sample nodes $z_0, \dots, z_{S-1}$ with nonzero weights $q_k \neq 0$,
`resolventInterp` interpolates the resolvent $T(z_k)^{-1} v$ exactly. -/
theorem resolventInterp_apply_node {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ} (hz : Function.Injective z)
    {k : Fin S} (hqk : q k ≠ 0) :
    resolventInterp T v z q (z k) = NonlinearEigenproblem.resolventSol T v (z k) := by
  rw [resolventInterp_def]
  exact NumericalAnalysis.barycentricRationalInterp_apply_node hz _ hqk

/-- Asymptotic limit at infinity of the barycentric resolvent interpolant whenever
$\sum_{j} q_j \neq 0$. -/
theorem tendsto_resolventInterp_cobounded {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ) {q : Fin S → ℂ}
    (hsum : ∑ j : Fin S, q j ≠ 0) :
    Tendsto (resolventInterp T v z q) (Bornology.cobounded ℂ)
      (𝓝 ((∑ j : Fin S, q j)⁻¹ •
        ∑ j : Fin S, q j • NonlinearEigenproblem.resolventSol T v (z j))) := by
  have hfun : resolventInterp T v z q =
      NumericalAnalysis.barycentricRationalInterp z
        (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) q :=
    funext (resolventInterp_def T v z q)
  rw [hfun]
  exact NumericalAnalysis.tendsto_barycentricRationalInterp_cobounded z _ hsum

/-- When the barycentric weights satisfy the affine normalization $\sum_j q_j = 1$, the
barycentric resolvent interpolant converges at infinity to $\sum_j q_j T(z_j)^{-1} v$. -/
theorem tendsto_resolventInterp_cobounded_of_sum_eq_one {n S : ℕ}
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ)
    {q : Fin S → ℂ} (hsum : ∑ j : Fin S, q j = 1) :
    Tendsto (resolventInterp T v z q) (Bornology.cobounded ℂ)
      (𝓝 (∑ j : Fin S, q j • NonlinearEigenproblem.resolventSol T v (z j))) := by
  have hne : ∑ j : Fin S, q j ≠ 0 := by rw [hsum]; exact one_ne_zero
  simpa [hsum] using tendsto_resolventInterp_cobounded T v z hne

/-- Gramian minimal rational interpolation optimality specialized to resolvent snapshots
$u_j = T(z_j)^{-1} v$: when $S \ge 1$ and the snapshot Gramian is positive definite,
`NumericalAnalysis.gramianMriWeights` uniquely minimizes $\|\sum_j q'_j T(z_j)^{-1} v\|_2^2$
subject to $\sum_j q'_j = 1$. -/
theorem gramianMriWeights_resolvent_optimal {n S : ℕ} [NeZero S]
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ)
    (hG : (NumericalAnalysis.sampleGramian
      (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j))).PosDef)
    {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j = 1) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    ‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights u j • u j‖ ^ 2 ≤
        ‖∑ j : Fin S, q' j • u j‖ ^ 2 ∧
      (‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights u j • u j‖ ^ 2 =
        ‖∑ j : Fin S, q' j • u j‖ ^ 2 ↔ q' = NumericalAnalysis.gramianMriWeights u) :=
  NumericalAnalysis.gramianMriWeights_optimal hG hq'

/-- Rayleigh-quotient minimal rational interpolation optimality specialized
to resolvent snapshots $u_j = T(z_j)^{-1} v$: `NumericalAnalysis.gramianMriWeights u` minimizes
$\|\sum_j q'_j u_j\|_2^2 / \|\sum_i q'_i\|_2^2$ over all $\sum_i q'_i \neq 0$, uniquely up to a
nonzero scalar multiple. -/
theorem gramianMriWeights_resolvent_rayleigh_optimal {n S : ℕ} [NeZero S]
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ)
    (hG : (NumericalAnalysis.sampleGramian
      (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j))).PosDef)
    {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j ≠ 0) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    ‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights u j • u j‖ ^ 2 /
          ‖∑ i : Fin S, NumericalAnalysis.gramianMriWeights u i‖ ^ 2 ≤
        ‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2 ∧
      (‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights u j • u j‖ ^ 2 /
            ‖∑ i : Fin S, NumericalAnalysis.gramianMriWeights u i‖ ^ 2 =
          ‖∑ j : Fin S, q' j • u j‖ ^ 2 / ‖∑ i : Fin S, q' i‖ ^ 2 ↔
        ∃ c : ℂ, c ≠ 0 ∧ q' = c • NumericalAnalysis.gramianMriWeights u) :=
  NumericalAnalysis.gramianMriWeights_rayleigh_optimal hG hq'

/-- Unit-norm minimal rational interpolation optimality (Footnote 2) specialized to resolvent
snapshots $u_j = T(z_j)^{-1} v$ when $S \ge 1$ (forced by $\sum_j \|w_j\|_2^2 = 1$). -/
theorem unitNormMri_resolvent_optimal {n S : ℕ}
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ)
    {w : Fin S → ℂ} (hw_norm : ∑ j : Fin S, ‖w j‖ ^ 2 = 1) {μ : ℂ}
    (hw_eig : NumericalAnalysis.sampleGramian
      (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) *ᵥ w = μ • w)
    (hμ : ∀ i : Fin S, μ.re ≤ (NumericalAnalysis.isHermitian_sampleGramian
      (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j))).eigenvalues i)
    {q' : Fin S → ℂ} (hq'_norm : ∑ j : Fin S, ‖q' j‖ ^ 2 = 1) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    ‖∑ j : Fin S, w j • u j‖ ^ 2 ≤ ‖∑ j : Fin S, q' j • u j‖ ^ 2 :=
  NumericalAnalysis.unitNormMri_optimal _ hw_norm hw_eig hμ hq'_norm

/-- Existence of a minimal unit-norm MRI weight eigenvector (Footnote 2) specialized to resolvent
snapshots $u_j = T(z_j)^{-1} v$ when $S \ge 1$. -/
theorem exists_unitNormMri_resolvent_eigenvector {n S : ℕ} [NeZero S]
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (z : Fin S → ℂ) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    ∃ (w : Fin S → ℂ) (μ : ℝ),
      (∑ j : Fin S, ‖w j‖ ^ 2 = 1) ∧
        NumericalAnalysis.sampleGramian u *ᵥ w = (μ : ℂ) • w ∧
        (∀ i : Fin S, μ ≤ (NumericalAnalysis.isHermitian_sampleGramian u).eigenvalues i) ∧
        ∀ q' : Fin S → ℂ, ∑ j : Fin S, ‖q' j‖ ^ 2 = 1 →
          ‖∑ j : Fin S, w j • u j‖ ^ 2 ≤ ‖∑ j : Fin S, q' j • u j‖ ^ 2 :=
  NumericalAnalysis.exists_unitNormMri_eigenvector _

/-- **General order-`N` Laurent principal-part expansion** for
`resolventInterp`: at any root $\lambda$ of `barycentricDenPoly Finset.univ z q` of multiplicity
$N > 0$, `resolventInterp T v z q` admits an analytic remainder $\mathbf{s}$ and residue vectors
$\mathbf{r}_1, \dots, \mathbf{r}_N$ on a punctured neighborhood $Z \setminus \{\lambda\}$, with
$\mathbf{r}_N \neq 0 \iff N_{\mathrm{cl}}(\lambda) \neq 0$. -/
theorem exists_laurent_resolventInterp {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    (hq : NumericalAnalysis.barycentricDenPoly Finset.univ z q ≠ 0) {lam : ℂ}
    (hlam : (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval lam = 0) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    let N := (NumericalAnalysis.barycentricDenPoly Finset.univ z q).rootMultiplicity lam
    ∃ (hN : 0 < N) (r : Fin N → EuclideanSpace ℂ (Fin n))
      (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin n)),
      IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≠ 0 ↔
          NumericalAnalysis.barycentricClearedNum z u q lam ≠ 0) ∧
        ∀ x ∈ Z \ {lam}, (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x ≠ 0 ∧
          resolventInterp T v z q x =
            s x + ∑ k : Fin N, ((x - lam) ^ (k.1 + 1))⁻¹ • r k := by
  intro u N
  have hfun : resolventInterp T v z q = NumericalAnalysis.barycentricRationalInterp z u q :=
    funext (resolventInterp_def T v z q)
  rw [hfun]
  exact NumericalAnalysis.exists_laurent_barycentricRationalInterp u hq hlam

/-- Under linearly independent resolvent snapshots and off-node $\lambda \notin \{z_j\}$ with
$q \neq 0$, the highest-order residue $\mathbf{r}_N$ in `\label{eq:polesresidues}` is guaranteed
to be nonzero (excluding Froissart-doublet cancellation). -/
theorem exists_laurent_resolventInterp_of_linearIndependent {n S : ℕ}
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    (hz : Function.Injective z) (hq : q ≠ 0)
    (hu : LinearIndependent ℂ (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)))
    {lam : ℂ} (hlam_off : lam ∉ Set.range z)
    (hlam : (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval lam = 0) :
    let N := (NumericalAnalysis.barycentricDenPoly Finset.univ z q).rootMultiplicity lam
    ∃ (hN : 0 < N) (r : Fin N → EuclideanSpace ℂ (Fin n))
      (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin n)),
      IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        r ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≠ 0 ∧
        ∀ x ∈ Z \ {lam}, (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x ≠ 0 ∧
          resolventInterp T v z q x =
            s x + ∑ k : Fin N, ((x - lam) ^ (k.1 + 1))⁻¹ • r k := by
  have hq_ex : ∃ j, q j ≠ 0 := by
    by_contra h0; push Not at h0; exact hq (funext h0)
  obtain ⟨k, hqk⟩ := hq_ex
  have hpoly : NumericalAnalysis.barycentricDenPoly Finset.univ z q ≠ 0 :=
    NumericalAnalysis.barycentricDenPoly_ne_zero (Set.injOn_of_injective hz) (Finset.mem_univ k) hqk
  obtain ⟨hN, r, Z, s, hZ, hlamZ, hs, hr_iff, hexp⟩ :=
    exists_laurent_resolventInterp T v hpoly hlam
  exact ⟨hN, r, Z, s, hZ, hlamZ, hs,
    hr_iff.mpr
      (NumericalAnalysis.barycentricClearedNum_ne_zero_of_linearIndependent hu hq hlam_off),
    hexp⟩

/-- Simple-pole residue limit for `resolventInterp`: at a simple root
$\lambda \notin \{z_0, \dots, z_{S-1}\}$ of $d(z) = \sum_j q_j / (z - z_j)$,
$(x - \lambda) \widetilde{u}(x) \to n(\lambda) / d'(\lambda)$ as $x \to \lambda$. -/
theorem tendsto_sub_smul_resolventInterp {n S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ} {lam : ℂ}
    (hlam : lam ∉ Set.range z) (hzero : NumericalAnalysis.barycentricDen Finset.univ z q lam = 0)
    (hderiv : deriv (NumericalAnalysis.barycentricDen Finset.univ z q) lam ≠ 0) :
    let u := fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    Tendsto (fun x ↦ (x - lam) • resolventInterp T v z q x) (𝓝[≠] lam)
      (𝓝 ((deriv (NumericalAnalysis.barycentricDen Finset.univ z q) lam)⁻¹ •
        NumericalAnalysis.barycentricRationalNum z u q lam)) := by
  have hfun : resolventInterp T v z q =
      NumericalAnalysis.barycentricRationalInterp z
        (fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)) q :=
    funext (resolventInterp_def T v z q)
  rw [hfun]
  exact NumericalAnalysis.tendsto_sub_smul_barycentricRationalInterp hlam hzero hderiv

/-- Isometric embedding of an $n \times m$ complex matrix into the Frobenius inner product space
`EuclideanSpace ℂ (Fin n × Fin m)`. -/
def matrixToFrobenius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin m) :=
  WithLp.toLp 2 (fun p : Fin n × Fin m ↦ A p.1 p.2)

/-- Definitional expansion of `AdaptiveInterpolation.matrixToFrobenius`. -/
theorem matrixToFrobenius_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    matrixToFrobenius A = WithLp.toLp 2 (fun p : Fin n × Fin m ↦ A p.1 p.2) := by
  rw [matrixToFrobenius.eq_def]

@[simp, grind =]
theorem matrixToFrobenius_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (p : Fin n × Fin m) :
    (matrixToFrobenius A).ofLp p = A p.1 p.2 := by
  rw [matrixToFrobenius_def]

/-- For matrix snapshots $U : \mathrm{Fin}\, S \to M_{n \times m}(\mathbb{C})$ embedded via
`matrixToFrobenius` (Footnote 1, multi-right-hand-side tall-skinny case), the $(i, j)$ entry of
the sample Gramian equals the Frobenius trace inner product $\mathrm{tr}(U_i^{\mathrm{H}} U_j)$. -/
theorem frobeniusGramian_apply {n m S : ℕ}
    (U : Fin S → Matrix (Fin n) (Fin m) ℂ) (i j : Fin S) :
    NumericalAnalysis.sampleGramian (fun k ↦ matrixToFrobenius (U k)) i j =
      Matrix.trace ((U i)ᴴ * U j) := by
  rw [NumericalAnalysis.sampleGramian_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, matrixToFrobenius_apply, RCLike.inner_apply,
    RCLike.star_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- For block-resolvent snapshots $U_j = T(z_j)^{-1} V \in M_{n \times m}(\mathbb{C})$, the
$(i, j)$ entry of the Frobenius sample Gramian equals
$\mathrm{tr}((T(z_i)^{-1} V)^{\mathrm{H}} (T(z_j)^{-1} V))$. -/
theorem blockResolventGramian_apply {n m S : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin m) ℂ) (z : Fin S → ℂ) (i j : Fin S) :
    NumericalAnalysis.sampleGramian
        (fun k ↦ matrixToFrobenius (NonlinearEigenproblem.blockResolventSol T V (z k))) i j =
      Matrix.trace ((NonlinearEigenproblem.blockResolventSol T V (z i))ᴴ *
        NonlinearEigenproblem.blockResolventSol T V (z j)) :=
  frobeniusGramian_apply _ i j

/-- Gramian minimal rational interpolation optimality for block-resolvent matrix snapshots
$U_j = T(z_j)^{-1} V \in M_{n \times m}(\mathbb{C})$ (Footnote 1). -/
theorem blockResolvent_mri_optimal {n m S : ℕ} [NeZero S]
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin m) ℂ) (z : Fin S → ℂ)
    (hG : (NumericalAnalysis.sampleGramian
      (fun k ↦ matrixToFrobenius (NonlinearEigenproblem.blockResolventSol T V (z k)))).PosDef)
    {q' : Fin S → ℂ} (hq' : ∑ j : Fin S, q' j = 1) :
    let U := fun k ↦ matrixToFrobenius (NonlinearEigenproblem.blockResolventSol T V (z k))
    ‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights U j • U j‖ ^ 2 ≤
        ‖∑ j : Fin S, q' j • U j‖ ^ 2 ∧
      (‖∑ j : Fin S, NumericalAnalysis.gramianMriWeights U j • U j‖ ^ 2 =
        ‖∑ j : Fin S, q' j • U j‖ ^ 2 ↔ q' = NumericalAnalysis.gramianMriWeights U) :=
  NumericalAnalysis.gramianMriWeights_optimal hG hq'

/-- **Froissart-doublet resolvent disproof of literal `\label{eq:poles}`.**
Consider the $2 \times 2$ diagonal nonlinear matrix function
$T(z) = \mathrm{diag}(z - 1/2, z^2 - 11/2)$, right-hand side $v = (0, 1)^\top$, nodes
$z = (-1, 1)$, and weights $q = (3/4, 1/4)$:
1. Each snapshot $u_j = T(z_j)^{-1} v$ solves $T(z_j) u_j = v$;
2. $\lambda = 1/2$ is a genuine eigenvalue of $T$ and a finite generalized eigenvalue of the
   upstream arrowhead pencil `(RatFunc.barycentricPencilE z q, RatFunc.barycentricPencilB)`;
3. Yet for every $x \notin \{-1, 1, 1/2\}$, the interpolant equals the constant vector
   $(1/2 - 5)^{-1} v$, so $\|\widetilde{u}(x)\|$ does not tend to $\infty$ as $x \to 1/2$. -/
theorem froissart_doublet_resolvent_witness :
    let T : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun lam ↦
      Matrix.diagonal ![lam - 1 / 2, lam ^ 2 - 11 / 2]
    let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let z : Fin 2 → ℂ := ![-1, 1]
    let q : Fin 2 → ℂ := ![3 / 4, 1 / 4]
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    (∀ j : Fin 2, T (z j) *ᵥ (u j).ofLp = v.ofLp) ∧
      NonlinearEigenproblem.IsEigenvalue T (1 / 2) ∧
      (∃ w : Option (Fin 2) → ℂ, w ≠ 0 ∧
        RatFunc.barycentricPencilE z q *ᵥ w =
          (1 / 2 : ℂ) • (RatFunc.barycentricPencilB *ᵥ w)) ∧
      (∀ x ∉ ({-1, 1, 1 / 2} : Set ℂ),
        NumericalAnalysis.barycentricRationalInterp z u q x = (1 / 2 - 5 : ℂ)⁻¹ • v) ∧
      ¬ Tendsto (fun x ↦ ‖NumericalAnalysis.barycentricRationalInterp z u q x‖)
          (𝓝[≠] (1 / 2 : ℂ)) Filter.atTop := by
  intro T v z q u
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hu_eq : ∀ j : Fin 2, u j = (1 / 2 - 5 : ℂ)⁻¹ • v := by
    intro j
    dsimp only [u]
    symm
    rw [← NonlinearEigenproblem.mulVec_eq_iff_eq_resolventSol_of_det_ne_zero
      (by fin_cases j <;> simp [T, z, Matrix.det_diagonal] <;> norm_num)]
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [T, v, z, Matrix.mulVec, dotProduct, EuclideanSpace.single] <;>
      norm_num
  have hsol : ∀ j : Fin 2, T (z j) *ᵥ (u j).ofLp = v.ofLp := by
    intro j
    rw [hu_eq j]
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [T, v, z, Matrix.mulVec, dotProduct, EuclideanSpace.single] <;>
      norm_num
  have heig : NonlinearEigenproblem.IsEigenvalue T (1 / 2) := by
    rw [NonlinearEigenproblem.isEigenvalue_iff_det_eq_zero]
    simp [T, Matrix.det_diagonal]
  have hden : ∀ x : ℂ,
      (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x = x - 1 / 2 := fun x ↦ by
    rw [NumericalAnalysis.barycentricDenPoly_def, Fin.sum_univ_two, he0, he1,
      Finset.prod_singleton, Finset.prod_singleton]
    simp only [z, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  have hnum : ∀ x : ℂ,
      NumericalAnalysis.barycentricClearedNum z u q x =
        (x - 1 / 2) • ((1 / 2 - 5 : ℂ)⁻¹ • v) := fun x ↦ by
    simp only [z, q, hu_eq, NumericalAnalysis.barycentricClearedNum_def, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, he0, he1,
      Finset.prod_singleton]
    rw [← add_smul]
    congr 1; ring
  have hpencil : ∃ w : Option (Fin 2) → ℂ, w ≠ 0 ∧
      RatFunc.barycentricPencilE z q *ᵥ w =
        (1 / 2 : ℂ) • (RatFunc.barycentricPencilB *ᵥ w) := by
    rw [RatFunc.exists_barycentricPencil_eigenvector_iff, RatFunc.barycentricClearPoly_def,
      Fin.sum_univ_two, he0, he1, Finset.prod_singleton, Finset.prod_singleton]
    simp only [z, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    norm_num
  have hconst : ∀ x ∉ ({-1, 1, 1 / 2} : Set ℂ),
      NumericalAnalysis.barycentricRationalInterp z u q x = (1 / 2 - 5 : ℂ)⁻¹ • v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hne : x - 1 / 2 ≠ 0 := sub_ne_zero.mpr hx.2.2
    rw [NumericalAnalysis.barycentricRationalInterp_def, hden, hnum, inv_smul_smul₀ hne]
  have hnot_top : ¬ Tendsto (fun x ↦ ‖NumericalAnalysis.barycentricRationalInterp z u q x‖)
      (𝓝[≠] (1 / 2 : ℂ)) Filter.atTop := by
    intro htop
    have hopen : IsOpen ({-1, 1} : Set ℂ)ᶜ :=
      (Set.toFinite ({-1, 1} : Set ℂ)).isClosed.isOpen_compl
    have h12 : (1 / 2 : ℂ) ∈ ({-1, 1} : Set ℂ)ᶜ := by simp; norm_num
    have hev : (fun x ↦ ‖NumericalAnalysis.barycentricRationalInterp z u q x‖) =ᶠ[𝓝[≠] (1 / 2 : ℂ)]
        fun _ ↦ ‖(1 / 2 - 5 : ℂ)⁻¹ • v‖ := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h12), self_mem_nhdsWithin] with x hx1 hx2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx1
      rw [hconst x (by simpa [hx1.1, hx1.2] using hx2)]
    exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds.congr' hev.symm) htop
  exact ⟨hsol, heig, hpencil, hconst, hnot_top⟩

end ResolventMRI

/-! ### Section 2.2 — Greedy Error Indicator and Linear-Pencil Residual Identity -/

section GreedyIndicator

/-- The greedy rational residual indicator
$\rho(x) = \|\omega(x)\|_e / \|D_{\mathrm{cl}}(x)\|_e \in \mathbb{R}_{\ge 0}^\infty$:
equals $|d(x)|^{-1}$ away from nodes and poles, equals $\top$ at surrogate poles
$D_{\mathrm{cl}}(x) = 0$ ($x \notin \{z_j\}$), and vanishes at sample nodes $x = z_k$. -/
noncomputable def greedyIndicator {S : ℕ} (z q : Fin S → ℂ) (x : ℂ) : ℝ≥0∞ :=
  ‖(NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x‖ₑ /
    ‖(NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x‖ₑ

/-- Definitional expansion of `AdaptiveInterpolation.greedyIndicator`. -/
theorem greedyIndicator_def {S : ℕ} (z q : Fin S → ℂ) (x : ℂ) :
    greedyIndicator z q x =
      ‖(NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x‖ₑ /
        ‖(NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x‖ₑ := by
  rw [greedyIndicator.eq_def]

/-- Off the sample nodes and away from surrogate poles, `greedyIndicator z q x` equals
`ENNReal.ofReal ‖NumericalAnalysis.barycentricDen Finset.univ z q x‖⁻¹`. -/
theorem greedyIndicator_eq_enorm_den_inv {S : ℕ} {z q : Fin S → ℂ} {x : ℂ}
    (hx : x ∉ Set.range z) (hden : NumericalAnalysis.barycentricDen Finset.univ z q x ≠ 0) :
    greedyIndicator z q x =
      ENNReal.ofReal ‖NumericalAnalysis.barycentricDen Finset.univ z q x‖⁻¹ := by
  have hx' : x ∉ z '' (Finset.univ : Finset (Fin S)) := by simpa using hx
  have hP_ne : (NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x ≠ 0 :=
    NumericalAnalysis.barycentricNodeProd_eval_ne_zero hx'
  rw [greedyIndicator_def, NumericalAnalysis.barycentricDenPoly_eval_eq_mul q hx', eNorm_mul]
  nth_rw 1 [← mul_one ‖(NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x‖ₑ]
  rw [ENNReal.mul_div_mul_left _ _ (eNorm_eq_zero.not.mpr hP_ne) eNorm_ne_top,
    one_div, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hden)]

/-- At any surrogate pole $x \notin \{z_0, \dots, z_{S-1}\}$ with
`(NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x = 0`, `greedyIndicator` equals `⊤`.
-/
theorem greedyIndicator_eq_top_of_pole {S : ℕ} {z q : Fin S → ℂ} {x : ℂ}
    (hx : x ∉ Set.range z)
    (hden : (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x = 0) :
    greedyIndicator z q x = ⊤ := by
  have hx' : x ∉ z '' (Finset.univ : Finset (Fin S)) := by simpa using hx
  have hP_ne : ‖(NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x‖ₑ ≠ 0 :=
    eNorm_eq_zero.not.mpr (NumericalAnalysis.barycentricNodeProd_eval_ne_zero hx')
  rw [greedyIndicator_def, hden, eNorm_zero, ENNReal.div_zero hP_ne]

/-- At any sample node `z k`, `greedyIndicator` vanishes cleanly. -/
theorem greedyIndicator_apply_node {S : ℕ} (z q : Fin S → ℂ) (k : Fin S) :
    greedyIndicator z q (z k) = 0 := by
  have hzero : (NumericalAnalysis.barycentricNodeProd Finset.univ z).eval (z k) = 0 := by
    rw [NumericalAnalysis.barycentricNodeProd_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (z k))
  rw [greedyIndicator_def, hzero, eNorm_zero, ENNReal.zero_div]

/-- The affine matrix pencil $T(x) = T_0 + x T_1$ for $T_0, T_1 \in M_n(\mathbb{C})$. -/
def linearPencil {n : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  T₀ + x • T₁

/-- Definitional expansion of `AdaptiveInterpolation.linearPencil`. -/
theorem linearPencil_def {n : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) :
    linearPencil T₀ T₁ x = T₀ + x • T₁ := by
  rw [linearPencil.eq_def]

@[simp, grind =]
theorem linearPencil_apply {n : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ) (x : ℂ) (i j : Fin n) :
    linearPencil T₀ T₁ x i j = T₀ i j + x * T₁ i j := by
  rw [linearPencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma linearPencil_residual_vec {n S : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    {u : Fin S → EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin S, linearPencil T₀ T₁ (z j) *ᵥ (u j).ofLp = v.ofLp)
    {x : ℂ} (hx : x ∉ Set.range z) (hden : NumericalAnalysis.barycentricDen Finset.univ z q x ≠ 0) :
    WithLp.toLp 2 (linearPencil T₀ T₁ x *ᵥ
        (NumericalAnalysis.barycentricRationalInterp z u q x).ofLp) - v =
      (NumericalAnalysis.barycentricDen Finset.univ z q x)⁻¹ •
        WithLp.toLp 2 (T₁ *ᵥ (∑ j : Fin S, q j • u j).ofLp) := by
  let P : ℂ := (NumericalAnalysis.barycentricNodeProd Finset.univ z).eval x
  have hx' : x ∉ z '' (Finset.univ : Finset (Fin S)) := by simpa using hx
  have hP : P ≠ 0 := NumericalAnalysis.barycentricNodeProd_eval_ne_zero hx'
  have hP_prod : P = ∏ j' : Fin S, (x - z j') :=
    NumericalAnalysis.barycentricNodeProd_eval Finset.univ z x
  let c : ℂ := (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x
  have hc_eq : c = P * NumericalAnalysis.barycentricDen Finset.univ z q x :=
    NumericalAnalysis.barycentricDenPoly_eval_eq_mul q hx'
  have hc : c ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hP hden
  have hstep : ∀ j : Fin S,
      linearPencil T₀ T₁ x *ᵥ (u j).ofLp - v.ofLp = (x - z j) • (T₁ *ᵥ (u j).ofLp) := by
    intro j
    rw [← hu j, linearPencil_def, linearPencil_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, sub_smul]
    abel
  have hcleared :
      linearPencil T₀ T₁ x *ᵥ (NumericalAnalysis.barycentricClearedNum z u q x).ofLp -
          c • v.ofLp =
        P • (T₁ *ᵥ (∑ j : Fin S, q j • u j).ofLp) := by
    rw [NumericalAnalysis.barycentricClearedNum_def, show c =
      (NumericalAnalysis.barycentricDenPoly Finset.univ z q).eval x from rfl,
      NumericalAnalysis.barycentricDenPoly_def, Polynomial.eval_finsetSum, WithLp.ofLp_sum,
      Matrix.mulVec_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, WithLp.ofLp_sum,
      Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, ← smul_sub, hstep j, WithLp.ofLp_smul,
      Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1
    calc
      q j * (∏ j' ∈ Finset.univ.erase j, (x - z j')) * (x - z j)
        = q j * ((x - z j) * ∏ j' ∈ Finset.univ.erase j, (x - z j')) := by ring
      _ = q j * P := by
        congr 1
        rw [hP_prod]
        exact Finset.mul_prod_erase Finset.univ (fun j' ↦ x - z j') (Finset.mem_univ j)
      _ = P * q j := mul_comm _ _
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    NumericalAnalysis.barycentricRationalInterp_def, WithLp.ofLp_smul, Matrix.mulVec_smul]
  have hscaled := congrArg (fun w : Fin n → ℂ ↦ c⁻¹ • w) hcleared
  dsimp only at hscaled
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul] at hscaled
  rw [hscaled]
  congr 1
  rw [hc_eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hP, mul_one]

/-- **Extended-real linear-pencil residual identity.**
For a linear pencil $T(x) = T_0 + x T_1$, snapshots $u_j$ solving $T(z_j) u_j = v$, and any
off-node non-pole point $x \notin \{z_0, \dots, z_{S-1}\}$ with $d(x) \neq 0$,
$$\|T(x) \widetilde{u}(x) - v\|_e = \|T_1 \sum_{j=0}^{S-1} q_j u_j\|_e \cdot \rho(x).$$ -/
theorem linearPencil_residual_enorm_identity {n S : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    {u : Fin S → EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin S, linearPencil T₀ T₁ (z j) *ᵥ (u j).ofLp = v.ofLp)
    {x : ℂ} (hx : x ∉ Set.range z) (hden : NumericalAnalysis.barycentricDen Finset.univ z q x ≠ 0) :
    ‖WithLp.toLp 2 (linearPencil T₀ T₁ x *ᵥ
        (NumericalAnalysis.barycentricRationalInterp z u q x).ofLp) - v‖ₑ =
      ‖WithLp.toLp 2 (T₁ *ᵥ (∑ j : Fin S, q j • u j).ofLp)‖ₑ * greedyIndicator z q x := by
  rw [linearPencil_residual_vec T₀ T₁ v hu hx hden, eNorm_smul, ← ofReal_norm, norm_inv,
    greedyIndicator_eq_enorm_den_inv hx hden, mul_comm]

/-- **Real-valued linear-pencil residual identity.** -/
theorem linearPencil_residual_identity {n S : ℕ} (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    {u : Fin S → EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin S, linearPencil T₀ T₁ (z j) *ᵥ (u j).ofLp = v.ofLp)
    {x : ℂ} (hx : x ∉ Set.range z) (hden : NumericalAnalysis.barycentricDen Finset.univ z q x ≠ 0) :
    ‖WithLp.toLp 2 (linearPencil T₀ T₁ x *ᵥ
        (NumericalAnalysis.barycentricRationalInterp z u q x).ofLp) - v‖ =
      ‖WithLp.toLp 2 (T₁ *ᵥ (∑ j : Fin S, q j • u j).ofLp)‖ * (greedyIndicator z q x).toReal := by
  rw [linearPencil_residual_vec T₀ T₁ v hu hx hden, norm_smul, norm_inv,
    greedyIndicator_eq_enorm_den_inv hx hden,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)), mul_comm]

/-- **Equivalence of residual and greedy-indicator comparisons on linear pencils.**
Whenever the $z$-independent prefactor $T_1 \sum_{j=0}^{S-1} q_j u_j$ is nonzero, ordering the
non-homogeneous residual norm $\|T(x) \widetilde{u}(x) - v\|_2$ between two regular off-node
points $x_1, x_2$ is equivalent to ordering `greedyIndicator z q`. -/
theorem linearPencil_residual_le_iff_greedyIndicator_le {n S : ℕ}
    (T₀ T₁ : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) {z q : Fin S → ℂ}
    {u : Fin S → EuclideanSpace ℂ (Fin n)}
    (hu : ∀ j : Fin S, linearPencil T₀ T₁ (z j) *ᵥ (u j).ofLp = v.ofLp)
    (hC : WithLp.toLp 2 (T₁ *ᵥ (∑ j : Fin S, q j • u j).ofLp) ≠ 0)
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∉ Set.range z) (hx₂ : x₂ ∉ Set.range z)
    (hden₁ : NumericalAnalysis.barycentricDen Finset.univ z q x₁ ≠ 0)
    (hden₂ : NumericalAnalysis.barycentricDen Finset.univ z q x₂ ≠ 0) :
    ‖WithLp.toLp 2 (linearPencil T₀ T₁ x₁ *ᵥ
          (NumericalAnalysis.barycentricRationalInterp z u q x₁).ofLp) - v‖ ≤
        ‖WithLp.toLp 2 (linearPencil T₀ T₁ x₂ *ᵥ
          (NumericalAnalysis.barycentricRationalInterp z u q x₂).ofLp) - v‖ ↔
      greedyIndicator z q x₁ ≤ greedyIndicator z q x₂ := by
  have h1 := linearPencil_residual_enorm_identity T₀ T₁ v hu hx₁ hden₁
  have h2 := linearPencil_residual_enorm_identity T₀ T₁ v hu hx₂ hden₂
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm,
    h1, h2]
  exact ENNReal.mul_le_mul_iff_right (eNorm_eq_zero.not.mpr hC) eNorm_ne_top

end GreedyIndicator

/-! ### Section 2.2 — Greedy Adaptive Sampling Loop, Remark 1, and Figure 1 -/

section GreedySamplingAndExamples

/-- A point $z^\star \in Z$ is a greedy maximizer of $\rho(x) = |d(x)|^{-1}$ over $Z$ if
$\rho(x) \le \rho(z^\star)$ in $\mathbb{R}_{\ge 0}^\infty$ for every $x \in Z$. -/
def IsGreedyMaximizer {S : ℕ} (z q : Fin S → ℂ) (Z : Set ℂ) (zStar : ℂ) : Prop :=
  zStar ∈ Z ∧ ∀ x ∈ Z, greedyIndicator z q x ≤ greedyIndicator z q zStar

/-- Definitional expansion of `AdaptiveInterpolation.IsGreedyMaximizer`. -/
theorem isGreedyMaximizer_def {S : ℕ} (z q : Fin S → ℂ) (Z : Set ℂ) (zStar : ℂ) :
    IsGreedyMaximizer z q Z zStar =
      (zStar ∈ Z ∧ ∀ x ∈ Z, greedyIndicator z q x ≤ greedyIndicator z q zStar) := by
  rw [IsGreedyMaximizer.eq_def]

@[simp, grind =]
theorem isGreedyMaximizer_iff {S : ℕ} {z q : Fin S → ℂ} {Z : Set ℂ} {zStar : ℂ} :
    IsGreedyMaximizer z q Z zStar ↔
      zStar ∈ Z ∧ ∀ x ∈ Z, greedyIndicator z q x ≤ greedyIndicator z q zStar := by
  rw [isGreedyMaximizer_def]

/-- Appending a newly selected sample point $z^\star$ to the node vector $(z_0, \dots, z_{S-1})$. -/
def appendSample {S : ℕ} (z : Fin S → ℂ) (zStar : ℂ) : Fin (S + 1) → ℂ :=
  Fin.snoc z zStar

/-- Definitional expansion of `AdaptiveInterpolation.appendSample`. -/
theorem appendSample_def {S : ℕ} (z : Fin S → ℂ) (zStar : ℂ) :
    appendSample z zStar = Fin.snoc z zStar := by
  rw [appendSample.eq_def]

@[simp, grind =]
theorem appendSample_apply_castSucc {S : ℕ} (z : Fin S → ℂ) (zStar : ℂ) (i : Fin S) :
    appendSample z zStar i.castSucc = z i := by
  rw [appendSample_def]; exact @Fin.snoc_castSucc S (fun _ ↦ ℂ) zStar z i

@[simp, grind =]
theorem appendSample_apply_last {S : ℕ} (z : Fin S → ℂ) (zStar : ℂ) :
    appendSample z zStar (Fin.last S) = zStar := by
  rw [appendSample_def]; exact @Fin.snoc_last S (fun _ ↦ ℂ) zStar z

/-- Appending a fresh point $z^\star \notin \{z_0, \dots, z_{S-1}\}$ to pairwise distinct nodes
preserves pairwise distinctness. -/
theorem appendSample_injective {S : ℕ} {z : Fin S → ℂ} (hz : Function.Injective z)
    {zStar : ℂ} (hzStar : zStar ∉ Set.range z) :
    Function.Injective (appendSample z zStar) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      rw [appendSample_apply_last, appendSample_apply_castSucc] at hij
      exact absurd ⟨j', hij.symm⟩ hzStar
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      rw [appendSample_apply_castSucc, appendSample_apply_last] at hij
      exact absurd ⟨i', hij⟩ hzStar
    | cast j' =>
      rw [appendSample_apply_castSucc, appendSample_apply_castSucc] at hij
      exact congrArg Fin.castSucc (hz hij)

/-- The two-node sample grid $\{-1, 1\}$ used in Figure 1. -/
def fig1Nodes : Fin 2 → ℂ := ![-1, 1]

/-- Definitional expansion of `AdaptiveInterpolation.fig1Nodes`. -/
theorem fig1Nodes_def : fig1Nodes = ![-1, 1] := by
  rw [fig1Nodes.eq_def]

@[simp, grind =]
theorem fig1Nodes_zero : fig1Nodes 0 = -1 := by
  rw [fig1Nodes_def]; rfl

@[simp, grind =]
theorem fig1Nodes_one : fig1Nodes 1 = 1 := by
  rw [fig1Nodes_def]; rfl

/-- Barycentric weights $(3/4, 1/4)$ on `fig1Nodes` for Figure 1 (left panel). -/
noncomputable def fig1WeightsCase1 : Fin 2 → ℂ := ![3 / 4, 1 / 4]

/-- Definitional expansion of `AdaptiveInterpolation.fig1WeightsCase1`. -/
theorem fig1WeightsCase1_def : fig1WeightsCase1 = ![3 / 4, 1 / 4] := by
  rw [fig1WeightsCase1.eq_def]

@[simp, grind =]
theorem fig1WeightsCase1_zero : fig1WeightsCase1 0 = 3 / 4 := by
  rw [fig1WeightsCase1_def]; rfl

@[simp, grind =]
theorem fig1WeightsCase1_one : fig1WeightsCase1 1 = 1 / 4 := by
  rw [fig1WeightsCase1_def]; rfl

/-- Barycentric weights $(-1/2, 3/2)$ on `fig1Nodes` for Figure 1 (right panel). -/
noncomputable def fig1WeightsCase2 : Fin 2 → ℂ := ![-1 / 2, 3 / 2]

/-- Definitional expansion of `AdaptiveInterpolation.fig1WeightsCase2`. -/
theorem fig1WeightsCase2_def : fig1WeightsCase2 = ![-1 / 2, 3 / 2] := by
  rw [fig1WeightsCase2.eq_def]

@[simp, grind =]
theorem fig1WeightsCase2_zero : fig1WeightsCase2 0 = -1 / 2 := by
  rw [fig1WeightsCase2_def]; rfl

@[simp, grind =]
theorem fig1WeightsCase2_one : fig1WeightsCase2 1 = 3 / 2 := by
  rw [fig1WeightsCase2_def]; rfl

private lemma fig1_nodalProd_eval (x : ℂ) :
    (NumericalAnalysis.barycentricNodeProd Finset.univ fig1Nodes).eval x =
      (x + 1) * (x - 1) := by
  rw [NumericalAnalysis.barycentricNodeProd_eval, Fin.prod_univ_two,
    fig1Nodes_zero, fig1Nodes_one, sub_neg_eq_add]

/-- **Figure 1, left panel cleared denominator:**
$D_{\mathrm{cl},1}(x) = \frac{3}{4}(x - 1) + \frac{1}{4}(x + 1) = x - \frac{1}{2}$. -/
theorem fig1_case1_clearedDenom (x : ℂ) :
    (NumericalAnalysis.barycentricDenPoly Finset.univ fig1Nodes fig1WeightsCase1).eval x =
      x - 1 / 2 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [NumericalAnalysis.barycentricDenPoly_def, Fin.sum_univ_two, he0, he1,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [fig1Nodes_zero, fig1Nodes_one, fig1WeightsCase1_zero, fig1WeightsCase1_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- **Figure 1, left panel denominator identity:**
For all $x \neq -1, 1$,
$$d_1(x) = \frac{3/4}{x + 1} + \frac{1/4}{x - 1} = \frac{x - 1/2}{(x - 1)(x + 1)}.$$ -/
theorem fig1_case1_denom {x : ℂ} (hx1 : x ≠ -1) (hx2 : x ≠ 1) :
    NumericalAnalysis.barycentricDen Finset.univ fig1Nodes fig1WeightsCase1 x =
      (x - 1 / 2) / ((x - 1) * (x + 1)) := by
  have h1 : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx2
  simp only [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two,
    fig1Nodes_zero, fig1Nodes_one, fig1WeightsCase1_zero, fig1WeightsCase1_one, sub_neg_eq_add]
  field_simp [h1, h2]
  ring

/-- **Figure 1, left panel interior pole:**
$d_1(1/2) = 0$ with $1/2 \in [-1, 1]$ and $\rho_1(1/2) = \infty$. -/
theorem fig1_case1_pole :
    NumericalAnalysis.barycentricDen Finset.univ fig1Nodes fig1WeightsCase1 (1 / 2 : ℂ) = 0 ∧
      (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      greedyIndicator fig1Nodes fig1WeightsCase1 (1 / 2 : ℂ) = ⊤ := by
  have hnot : (1 / 2 : ℂ) ∉ Set.range fig1Nodes := by
    rintro ⟨j, hj⟩
    fin_cases j
    · simp at hj; norm_num at hj
    · simp at hj
  refine ⟨?_, by constructor <;> norm_num, ?_⟩
  · rw [fig1_case1_denom (by norm_num) (by norm_num)]
    norm_num
  · refine greedyIndicator_eq_top_of_pole hnot ?_
    rw [fig1_case1_clearedDenom]; norm_num

/-- **Figure 1, left panel unique maximizer over `[-1, 1]`:**
Over the entire closed interval $[-1, 1]$, `1 / 2` is the unique greedy maximizer of
`greedyIndicator fig1Nodes fig1WeightsCase1`, attaining value `⊤`. -/
theorem fig1_case1_unique_maximizer :
    IsGreedyMaximizer fig1Nodes fig1WeightsCase1
        (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) (1 / 2 : ℂ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (greedyIndicator fig1Nodes fig1WeightsCase1 (x : ℂ) =
          greedyIndicator fig1Nodes fig1WeightsCase1 (1 / 2 : ℂ) ↔ x = 1 / 2) := by
  have htop : greedyIndicator fig1Nodes fig1WeightsCase1 (1 / 2 : ℂ) = ⊤ := fig1_case1_pole.2.2
  have hmem : (1 / 2 : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 :=
    ⟨1 / 2, by constructor <;> norm_num, by norm_num⟩
  refine ⟨⟨hmem, fun x _ ↦ htop ▸ le_top⟩, fun x _ ↦ ?_⟩
  rw [htop]
  constructor
  · intro h
    by_contra hne
    have hden_ne :
        (NumericalAnalysis.barycentricDenPoly Finset.univ fig1Nodes fig1WeightsCase1).eval
          (x : ℂ) ≠ 0 := by
      rw [fig1_case1_clearedDenom]
      exact sub_ne_zero.mpr fun heq ↦ hne (Complex.ofReal_injective (by simpa using heq))
    rw [greedyIndicator_def, ENNReal.div_eq_top] at h
    rcases h with ⟨_, hb0⟩ | ⟨ha_top, _⟩
    · exact (eNorm_eq_zero.not.mpr hden_ne) hb0
    · exact eNorm_ne_top ha_top
  · intro h
    subst h
    simpa using htop

/-- **Figure 1, right panel cleared denominator:**
$D_{\mathrm{cl},2}(x) = -\frac{1}{2}(x - 1) + \frac{3}{2}(x + 1) = x + 2$. -/
theorem fig1_case2_clearedDenom (x : ℂ) :
    (NumericalAnalysis.barycentricDenPoly Finset.univ fig1Nodes fig1WeightsCase2).eval x =
      x + 2 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [NumericalAnalysis.barycentricDenPoly_def, Fin.sum_univ_two, he0, he1,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [fig1Nodes_zero, fig1Nodes_one, fig1WeightsCase2_zero, fig1WeightsCase2_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- **Figure 1, right panel denominator identity:**
For all $x \neq -1, 1$,
$$d_2(x) = \frac{-1/2}{x + 1} + \frac{3/2}{x - 1} = \frac{x + 2}{(x - 1)(x + 1)}.$$ -/
theorem fig1_case2_denom {x : ℂ} (hx1 : x ≠ -1) (hx2 : x ≠ 1) :
    NumericalAnalysis.barycentricDen Finset.univ fig1Nodes fig1WeightsCase2 x =
      (x + 2) / ((x - 1) * (x + 1)) := by
  have h1 : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx2
  simp only [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two,
    fig1Nodes_zero, fig1Nodes_one, fig1WeightsCase2_zero, fig1WeightsCase2_one, sub_neg_eq_add]
  field_simp [h1, h2]
  ring

/-- Exact formula $\rho_2(x) = \mathrm{ENNReal.ofReal}((1 - x^2) / (x + 2))$ for the greedy
indicator of Figure 1 (right panel) at every point $x \in [-1, 1]$ (including $\rho_2(\pm 1) = 0$).
-/
theorem fig1_case2_greedyIndicator_ofReal {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    greedyIndicator fig1Nodes fig1WeightsCase2 (x : ℂ) =
      ENNReal.ofReal ((1 - x ^ 2) / (x + 2)) := by
  rw [greedyIndicator_def, fig1_nodalProd_eval, fig1_case2_clearedDenom]
  have hcast_num : ((((x + 1) * (x - 1) : ℝ) : ℂ)) = ((x : ℂ) + 1) * ((x : ℂ) - 1) := by
    push_cast; ring
  have hcast_den : (((x + 2 : ℝ) : ℂ)) = (x : ℂ) + 2 := by push_cast; rfl
  rw [← hcast_num, ← hcast_den, ← ofReal_norm, ← ofReal_norm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hprod_nonpos : (x + 1) * (x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
  have hden_pos : 0 < x + 2 := by linarith [hx.1]
  rw [abs_of_nonpos hprod_nonpos, abs_of_pos hden_pos]
  have hnum_eq : -((x + 1) * (x - 1)) = 1 - x ^ 2 := by ring
  have hnum_nonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hprod_nonpos]
  rw [hnum_eq, div_eq_mul_inv (1 - x ^ 2) (x + 2), ENNReal.ofReal_mul hnum_nonneg,
    ENNReal.ofReal_inv_of_pos hden_pos, ← div_eq_mul_inv]

private lemma fig1_case2_formula_le {x : ℝ} (hx : -2 < x) :
    (1 - x ^ 2) / (x + 2) ≤ 4 - 2 * Real.sqrt 3 ∧
      ((1 - x ^ 2) / (x + 2) = 4 - 2 * Real.sqrt 3 ↔ x = -2 + Real.sqrt 3) := by
  have hpos : 0 < x + 2 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff :
      (4 - 2 * Real.sqrt 3) - (1 - x ^ 2) / (x + 2) =
        ((x + 2) - Real.sqrt 3) ^ 2 / (x + 2) := by
    have hne : x + 2 ≠ 0 := hpos.ne'
    field_simp [hne]
    linear_combination -hsq
  have hsub0 : (4 - 2 * Real.sqrt 3) - (1 - x ^ 2) / (x + 2) = 0 ↔ x = -2 + Real.sqrt 3 := by
    rw [hdiff, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ by rcases h with h1 | h2 <;> linarith, fun h ↦ Or.inl (by linarith)⟩
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ((x + 2) - Real.sqrt 3) ^ 2 / (x + 2) := by positivity
    linarith
  · exact ⟨fun h ↦ hsub0.mp (sub_eq_zero.mpr h.symm),
      fun h ↦ (sub_eq_zero.mp (hsub0.mpr h)).symm⟩

/-- **Figure 1, right panel unique global maximizer over `[-1, 1]`:**
Over the entire closed interval $[-1, 1]$, `greedyIndicator fig1Nodes fig1WeightsCase2` vanishes at
the sample nodes $\pm 1$ and achieves its unique global maximum
$\mathrm{ENNReal.ofReal}(4 - 2\sqrt{3})$ at $x^\star = -2 + \sqrt{3} \in [-1, 1]$. -/
theorem fig1_case2_unique_maximizer :
    let xStar : ℝ := -2 + Real.sqrt 3
    xStar ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsGreedyMaximizer fig1Nodes fig1WeightsCase2
        (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) (xStar : ℂ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (greedyIndicator fig1Nodes fig1WeightsCase2 (x : ℂ) =
          greedyIndicator fig1Nodes fig1WeightsCase2 (xStar : ℂ) ↔ x = xStar) := by
  intro xStar
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hxStar_mem : xStar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmax_pos : 0 < 4 - 2 * Real.sqrt 3 := by linarith
  have hxStar_val :
      greedyIndicator fig1Nodes fig1WeightsCase2 (xStar : ℂ) =
        ENNReal.ofReal (4 - 2 * Real.sqrt 3) := by
    rw [fig1_case2_greedyIndicator_ofReal hxStar_mem]
    rw [((fig1_case2_formula_le (by linarith [hxStar_mem.1])).2).mpr rfl]
  refine ⟨hxStar_mem, ⟨⟨xStar, hxStar_mem, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [fig1_case2_greedyIndicator_ofReal hx, hxStar_val]
    exact ENNReal.ofReal_le_ofReal (fig1_case2_formula_le (by linarith [hx.1])).1
  · intro x hx
    rw [fig1_case2_greedyIndicator_ofReal hx, hxStar_val]
    have hnonneg : 0 ≤ (1 - x ^ 2) / (x + 2) := by
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : 0 < x + 2 := by linarith [hx.1]
      exact div_nonneg h1 h2.le
    rw [ENNReal.ofReal_eq_ofReal_iff hnonneg hmax_pos.le]
    exact (fig1_case2_formula_le (by linarith [hx.1])).2

private lemma posDef_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (hH : M.IsHermitian)
    (hpos : ∀ x : Fin 2 → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (M *ᵥ x)).re) : M.PosDef := by
  refine ⟨hH, ?_⟩
  rintro (x : Fin 2 →₀ ℂ) hx
  rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _)
    (fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj)
    (fun i _ ↦ by simp)]
  have hsum2 : (∑ i : Fin 2, x.sum fun j xj ↦ star (x i) * M i j * x j) =
      ∑ i : Fin 2, ∑ j : Fin 2, star (x i) * M i j * x j :=
    Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_of_support_subset x (Finset.subset_univ _)
      (fun j xj ↦ star (x i) * M i j * xj)
      (fun j _ ↦ by rw [mul_zero])
  refine lt_of_lt_of_eq ?_ hsum2.symm
  have hdot : (∑ i : Fin 2, ∑ j : Fin 2, star (x i) * M i j * x j) =
      star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  have hconj : star (star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ))) =
      star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ)) := by
    calc
      star (star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ)))
        = star (M *ᵥ (x : Fin 2 → ℂ)) ⬝ᵥ (x : Fin 2 → ℂ) := by simp [dotProduct, mul_comm]
      _ = (star (x : Fin 2 → ℂ) ᵥ* Mᴴ) ⬝ᵥ (x : Fin 2 → ℂ) := by rw [Matrix.star_mulVec]
      _ = star (x : Fin 2 → ℂ) ⬝ᵥ (Mᴴ *ᵥ (x : Fin 2 → ℂ)) := by rw [Matrix.dotProduct_mulVec]
      _ = star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ)) := by rw [hH.eq]
  have him : (0 : ℂ).im = (star (x : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ (x : Fin 2 → ℂ))).im := by
    have him0 := congr_arg Complex.im hconj
    rw [Complex.zero_im]
    simp only [RCLike.star_def, Complex.conj_im] at him0
    linarith
  exact Complex.lt_def.mpr ⟨hpos x (fun h0 ↦ hx (Finsupp.ext fun i ↦ congrFun h0 i)), him⟩

/-- **Remark 1 (Snapshot-dependent greedy selection vs. node-only schemes).**
On the identical sample nodes $z = (-1, 1)$ and target interval
$Z = \{x \in \mathbb{C} : x \in [-1/2, 1/2]\}$, two different positive-definite snapshot families
$u_1 = (e_0, e_1)$ and $u_2 = ((2, 0)^\top, (1, 1)^\top)$ yield distinct Gramian MRI weights
$q_1 = (1/2, 1/2)$ and $q_2 = (0, 1)$: $z^\star = -1/2$ is a greedy maximizer for $u_2$, whereas
$z^\star = -1/2$ is strictly suboptimal for $u_1$ (since $\rho_1(-1/2) = 3/2 < 15/4 = \rho_1(-1/4)$
and $d_1(0) = 0$ so $\rho_1(0) = \infty$). -/
theorem remark_one_snapshot_dependent_selection :
    let z : Fin 2 → ℂ := ![-1, 1]
    let u₁ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let u₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 1]]
    let Z : Set ℂ := Complex.ofReal '' Set.Icc (-1 / 2 : ℝ) (1 / 2)
    (NumericalAnalysis.sampleGramian u₁).PosDef ∧
      (NumericalAnalysis.sampleGramian u₂).PosDef ∧
      NumericalAnalysis.gramianMriWeights u₁ ≠ NumericalAnalysis.gramianMriWeights u₂ ∧
      IsGreedyMaximizer z (NumericalAnalysis.gramianMriWeights u₂) Z (-1 / 2 : ℂ) ∧
      ¬ IsGreedyMaximizer z (NumericalAnalysis.gramianMriWeights u₁) Z (-1 / 2 : ℂ) := by
  intro z u₁ u₂ Z
  have hG₁ : NumericalAnalysis.sampleGramian u₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u₁, NumericalAnalysis.sampleGramian_apply, EuclideanSpace.inner_single_right]
  have hw₁ : NumericalAnalysis.gramianMriWeights u₁ = ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹] := by
    ext j; fin_cases j <;>
      simp [NumericalAnalysis.gramianMriWeights_def, hG₁, dotProduct]
  have hG₂ : NumericalAnalysis.sampleGramian u₂ = !![(4 : ℂ), 2; 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [u₂, NumericalAnalysis.sampleGramian_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, starRingEnd_apply] <;>
      norm_num
  have hG₂_pos : (NumericalAnalysis.sampleGramian u₂).PosDef := by
    refine posDef_fin_two _ (NumericalAnalysis.isHermitian_sampleGramian u₂) fun x hx ↦ ?_
    have hre : (star x ⬝ᵥ (NumericalAnalysis.sampleGramian u₂ *ᵥ x)).re =
        2 * ‖x 0 + x 1‖ ^ 2 + 2 * ‖x 0‖ ^ 2 := by
      simp only [hG₂, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    rw [hre]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      have hpos : 0 < ‖x 0 + x 1‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa [hx0] using hx1))
      linarith [sq_nonneg ‖x 0‖]
    · have hpos : 0 < ‖x 0‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
      linarith [sq_nonneg ‖x 0 + x 1‖]
  have hG₂_inv : (NumericalAnalysis.sampleGramian u₂)⁻¹ =
      !![(1 / 2 : ℂ), -(1 / 2 : ℂ); -(1 / 2 : ℂ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hG₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hw₂ : NumericalAnalysis.gramianMriWeights u₂ = ![0, 1] := by
    ext j; fin_cases j <;>
      simp [NumericalAnalysis.gramianMriWeights_def, hG₂_inv, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]; norm_num
  have hw_ne : NumericalAnalysis.gramianMriWeights u₁ ≠ NumericalAnalysis.gramianMriWeights u₂ := by
    intro h
    have h0 := congrFun h 0
    rw [hw₁, hw₂] at h0
    simp at h0
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hmax₂ : IsGreedyMaximizer z (NumericalAnalysis.gramianMriWeights u₂) Z (-1 / 2 : ℂ) := by
    refine ⟨⟨-1 / 2, by constructor <;> norm_num, by norm_num⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hden_eq : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        greedyIndicator z (NumericalAnalysis.gramianMriWeights u₂) (y : ℂ) =
          ENNReal.ofReal (1 - y) := by
      intro y hy
      have hnot : (y : ℂ) ∉ Set.range z := by
        rintro ⟨j, hj⟩
        fin_cases j
        · have hy' : y = -1 := Complex.ofReal_injective (by simpa [z] using hj.symm)
          linarith [hy.1]
        · have hy' : y = 1 := Complex.ofReal_injective (by simpa [z] using hj.symm)
          linarith [hy.2]
      have hden_ne :
          NumericalAnalysis.barycentricDen Finset.univ z
            (NumericalAnalysis.gramianMriWeights u₂) (y : ℂ) ≠ 0 := by
        rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two, hw₂]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_div, zero_add]
        refine div_ne_zero one_ne_zero (sub_ne_zero.mpr fun hy1 ↦ ?_)
        have hy' : y = 1 := Complex.ofReal_injective (by simpa using hy1)
        linarith [hy.2]
      rw [greedyIndicator_eq_enorm_den_inv hnot hden_ne, NumericalAnalysis.barycentricDen_def,
        Fin.sum_univ_two, hw₂]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_div, zero_add]
      have hcast : ((y - 1 : ℝ) : ℂ) = (y : ℂ) - 1 := by push_cast; ring
      rw [norm_div, norm_one, ← hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hy.2]), one_div, inv_inv, neg_sub]
    rw [hden_eq x hx, show (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) by norm_num,
      hden_eq (-1 / 2) (by constructor <;> norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
  have hnot_max₁ :
      ¬ IsGreedyMaximizer z (NumericalAnalysis.gramianMriWeights u₁) Z (-1 / 2 : ℂ) := by
    rintro ⟨_, hle⟩
    have hmem : (-1 / 4 : ℂ) ∈ Z := ⟨-1 / 4, by constructor <;> norm_num, by norm_num⟩
    have hcmp := hle (-1 / 4 : ℂ) hmem
    have hnot1 : (-1 / 4 : ℂ) ∉ Set.range z := by
      rintro ⟨j, hj⟩; fin_cases j <;> simp [z] at hj <;> norm_num at hj
    have hnot2 : (-1 / 2 : ℂ) ∉ Set.range z := by
      rintro ⟨j, hj⟩; fin_cases j <;> simp [z] at hj <;> norm_num at hj
    have hd1 : NumericalAnalysis.barycentricDen Finset.univ z
        (NumericalAnalysis.gramianMriWeights u₁) (-1 / 4 : ℂ) = (((4 / 15 : ℝ) : ℂ)) := by
      rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two, hw₁]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; ring
    have hd2 : NumericalAnalysis.barycentricDen Finset.univ z
        (NumericalAnalysis.gramianMriWeights u₁) (-1 / 2 : ℂ) = (((2 / 3 : ℝ) : ℂ)) := by
      rw [NumericalAnalysis.barycentricDen_def, Fin.sum_univ_two, hw₁]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; ring
    rw [greedyIndicator_eq_enorm_den_inv hnot1 (by rw [hd1]; norm_num),
      greedyIndicator_eq_enorm_den_inv hnot2 (by rw [hd2]; norm_num), hd1, hd2,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hcmp
    norm_num at hcmp
  exact ⟨by rw [hG₁]; exact Matrix.PosDef.one, hG₂_pos, hw_ne, hmax₂, hnot_max₁⟩

end GreedySamplingAndExamples

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness.**
For the $2 \times 2$ nonlinear matrix function
$T(\lambda) = \mathrm{diag}(\lambda - 1, e^\lambda - 1)$,
right-hand side $v = (1, 1)^\top$, and non-singular sample nodes $z = (-1, 2)$ with resolvent
snapshots $u_j = T(z_j)^{-1} v$:
1. $T(z_0)$ and $T(z_1)$ are both invertible and the sample Gramian
   $G_{ij} = \langle u_i, u_j \rangle$ is positive definite (so
   `NumericalAnalysis.gramianMriWeights` has unit sum and unique global optimality);
2. $\lambda = 1$ is an algebraically simple eigenvalue of $T$ ($\mathrm{ord}_1(\det T) = 1$, so
   `NonlinearEigenproblem.keldysh_resolvent_simple_det` applies at $\lambda = 1$);
3. Every matrix entry of $T$ is complex-analytic at $\lambda = 1$. -/
theorem joint_mri_keldysh_arrowhead_witness :
    let T : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun lam ↦
      Matrix.diagonal ![lam - 1, Complex.exp lam - 1]
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let z : Fin 2 → ℂ := ![-1, 2]
    let u : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun j ↦ NonlinearEigenproblem.resolventSol T v (z j)
    (∀ j : Fin 2, IsUnit (T (z j))) ∧
      (NumericalAnalysis.sampleGramian u).PosDef ∧
      NonlinearEigenproblem.IsEigenvalue T 1 ∧
      analyticOrderAt (fun w ↦ (T w).det) 1 = 1 ∧
      ∀ i j : Fin 2, AnalyticAt ℂ (fun w ↦ T w i j) 1 := by
  intro T v z u
  have hana : ∀ i j : Fin 2, AnalyticAt ℂ (fun w ↦ T w i j) 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [T, Matrix.diagonal_apply_eq]
      exact analyticAt_id.sub analyticAt_const
    · simp only [T, ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, not_false_eq_true,
        Matrix.diagonal_apply_ne]
      exact analyticAt_const
    · simp only [T, ne_eq, Fin.mk_one, Fin.zero_eta, one_ne_zero, not_false_eq_true,
        Matrix.diagonal_apply_ne]
      exact analyticAt_const
    · simp only [T, Matrix.diagonal_apply_eq]
      exact (Complex.differentiable_exp.analyticAt 1).sub analyticAt_const
  have heig : NonlinearEigenproblem.IsEigenvalue T 1 := by
    rw [NonlinearEigenproblem.isEigenvalue_iff_det_eq_zero]
    simp [T, Matrix.det_diagonal]
  have hexp_ne1 : Complex.exp 1 ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm,
      Complex.exp_ofReal_re, Complex.ofReal_one, Complex.one_re] at hre
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hexp_ne_neg1 : Complex.exp (-1) ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    rw [show (-1 : ℂ) = (((-1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.exp_ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hexp_ne2 : Complex.exp 2 ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.exp_ofReal_re, Complex.one_re] at hre
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
  have hord : analyticOrderAt (fun w ↦ (T w).det) 1 = 1 := by
    have hdet_fn : (fun w ↦ (T w).det) = (fun w : ℂ ↦ w - 1) * (fun w : ℂ ↦ Complex.exp w - 1) := by
      ext w
      simp [T, Matrix.det_diagonal]
    have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) 1 := analyticAt_id.sub analyticAt_const
    have hexp_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w - 1) 1 :=
      (Complex.differentiable_exp.analyticAt 1).sub analyticAt_const
    have hord_lin : analyticOrderAt (fun w : ℂ ↦ w - 1) 1 = 1 := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, hlin_an.analyticOrderAt_eq_natCast]
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Filter.Eventually.of_forall fun w ↦ by simp⟩
    have hord_exp : analyticOrderAt (fun w : ℂ ↦ Complex.exp w - 1) 1 = 0 :=
      hexp_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hexp_ne1)
    rw [hdet_fn, analyticOrderAt_mul hlin_an hexp_an, hord_lin, hord_exp, add_zero]
  have hunit : ∀ j : Fin 2, IsUnit (T (z j)) := by
    intro j
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    fin_cases j
    · simp only [T, z, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_ne_zero_iff]
      exact ⟨by norm_num, sub_ne_zero.mpr hexp_ne_neg1⟩
    · simp only [T, z, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_ne_zero_iff]
      exact ⟨by norm_num, sub_ne_zero.mpr hexp_ne2⟩
  let c₀ : ℂ := (Complex.exp (-1) - 1)⁻¹
  let c₁ : ℂ := (Complex.exp 2 - 1)⁻¹
  have hu0 : u 0 = WithLp.toLp 2 ![-1 / 2, c₀] := by
    dsimp only [u]
    symm
    rw [← NonlinearEigenproblem.mulVec_eq_iff_eq_resolventSol (hunit 0)]
    ext i; fin_cases i <;>
      simp [T, v, z, c₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mul_inv_cancel₀ (sub_ne_zero.mpr hexp_ne_neg1)]; norm_num
  have hu1 : u 1 = WithLp.toLp 2 ![1, c₁] := by
    dsimp only [u]
    symm
    rw [← NonlinearEigenproblem.mulVec_eq_iff_eq_resolventSol (hunit 1)]
    ext i; fin_cases i <;>
      simp [T, v, z, c₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mul_inv_cancel₀ (sub_ne_zero.mpr hexp_ne2)]; norm_num
  have hc_comb : c₀ + (1 / 2 : ℂ) * c₁ ≠ 0 := by
    have hreal : (((Real.exp (-1) - 1)⁻¹ + (1 / 2 : ℝ) * (Real.exp 2 - 1)⁻¹ : ℝ) : ℂ) =
        c₀ + (1 / 2 : ℂ) * c₁ := by
      simp only [c₀, c₁]
      push_cast
      rfl
    rw [← hreal]
    exact Complex.ofReal_ne_zero.mpr <| by
      have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      have h_neg : (Real.exp (-1) - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have h_pos : 0 < (Real.exp 2 - 1)⁻¹ := inv_pos.mpr (by linarith)
      have h_inv : 1 < (Real.exp 2 - 1)⁻¹ ↔ Real.exp 2 - 1 < 1 :=
        one_lt_inv₀ (by linarith)
      have h_exp2_gt : (2 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      have h_c1_lt : (Real.exp 2 - 1)⁻¹ < 1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : Real.exp 2 - 1 = 1 := by
            symm
            simpa using congrArg Inv.inv heq
          linarith
        · linarith [h_inv.mp hgt]
      have h_c0_lt : (Real.exp (-1) - 1)⁻¹ < -1 := by
        have h_diff_gt : -1 < Real.exp (-1) - 1 := by linarith [Real.exp_pos (-1)]
        have h_pos_denom : 0 < 1 - Real.exp (-1) := by linarith
        have h_lt1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
        have h1 : 1 < (1 - Real.exp (-1))⁻¹ := (one_lt_inv₀ h_pos_denom).mpr h_lt1
        have h2 : (Real.exp (-1) - 1)⁻¹ = -(1 - Real.exp (-1))⁻¹ := by
          rw [← inv_neg]; ring_nf
        linarith
      linarith
  have hpos : (NumericalAnalysis.sampleGramian u).PosDef := by
    refine posDef_fin_two _ (NumericalAnalysis.isHermitian_sampleGramian u) fun x hx ↦ ?_
    rw [NumericalAnalysis.star_dotProduct_sampleGramian_mulVec, inner_self_eq_norm_sq_to_K]
    change 0 < ((Complex.ofReal ‖∑ j : Fin 2, x j • u j‖) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hsum0 ↦ hx (funext fun i ↦ ?_))
    have h0 := congrFun (congrArg WithLp.ofLp hsum0) 0
    have h1 := congrFun (congrArg WithLp.ofLp hsum0) 1
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, hu0, hu1,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
    have hx1 : x 1 = (1 / 2 : ℂ) * x 0 := by linear_combination h0
    have hx0_prod : (c₀ + (1 / 2 : ℂ) * c₁) * x 0 = 0 := by
      linear_combination h1 - c₁ * hx1
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hx0_prod).resolve_left hc_comb
    fin_cases i
    · exact hx0
    · simp [hx1, hx0]
  exact ⟨hunit, hpos, heig, hord, hana⟩

end JointWitness

end AdaptiveInterpolation

end Papers.arxiv_2209_13205
