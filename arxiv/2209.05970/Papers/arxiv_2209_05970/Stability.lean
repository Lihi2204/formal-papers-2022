module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2209_05970.Broadcast
public import Papers.arxiv_2209_05970.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Stability of Broadcasted Equilibria in Multi-Level Kuramoto Networks

This module formalizes the Jacobian, spectral decomposition, and linear stability theory of
broadcasted equilibria for multi-level networks of Kuramoto phase oscillators from
Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, and
Lyle E. Muller, *Broadcasting solutions on networked systems of phase oscillators*
(`arXiv:2209.05970v2`), Section III. All declarations reside in
`namespace Papers.«arxiv-2209.05970»`.

1. **Genuine Fréchet derivative and Kuramoto Jacobian**:
   defines `kuramotoLambda` and defines `kuramotoJacobian` directly as the matrix
   `LinearMap.toMatrix' (fderiv ℝ (homKuramotoVecField 0 A) θ)` of the Fréchet derivative of the
   Kuramoto vector field, proving `HasFDerivAt` and `fderiv` identities for all heterogeneous and
   homogeneous natural-frequency profiles together with zero row sums, symmetry preservation,
   diagonal independence, and reindexing covariance.
2. **Euclidean `L²` neighborhood broadcasting geometry**:
   defines the canonical linear embedding `broadcastEuclideanLinear` from `EuclideanSpace ℝ M`
   into `EuclideanSpace ℝ (M × N)`, proving exact $\sqrt{|N|}$ norm and metric scaling,
   ball-image containment, and the dimension gap $M < MN$ for $|N| \ge 2$.
3. **Mean-field multilayer matrices, block row sums, and Jacobian quotient structure**:
   defines `meanFieldMultilayerMatrix`, `reducedMeanFieldMatrix`, and `blockRowSum`, proving that
   `kuramotoJacobian` at any broadcasted phase profile equals `joinedLaplacianMatrix` with
   equitable quotient and block row-sum average equal to the reduced Kuramoto Jacobian (both on
   `M × Fin N` and flattened on `Fin (M * N)`).
4. **Multilayer Jacobian spectrum and linear stability**:
   derives the complex-spectrum union formula for broadcasted equilibria under undirected connected
   intra-layer graphs, defines `IsLinearlyStableKuramotoEquilibrium`, and proves the sharp directed
   linear-stability equivalence, the unconditional multilayer-to-reduced stability implication, and
   the full equivalence under symmetric inter-layer couplings. Concrete stability and counterexample
   witnesses live in `Papers.«arxiv-2209.05970».StabilityWitness`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- **Kuramoto Fréchet derivative and Jacobian**:
  - `kuramotoLambda`, `kuramotoJacobian`, `hasFDerivAt_kuramotoVecField`,
    `hasFDerivAt_homKuramotoVecField`, `fderiv_kuramotoVecField`, `fderiv_homKuramotoVecField`.
  - `kuramotoJacobian_apply`, `kuramotoJacobian_mulVec_one`,
    `isRowRegularWith_kuramotoJacobian`, `isSymm_kuramotoJacobian`,
    `kuramotoJacobian_eq_of_offDiag_eq`, `kuramotoJacobian_reindex`.
- **Euclidean `L²` neighborhood broadcasting**:
  - `broadcastEuclideanLinear`, `norm_broadcastEuclideanLinear`, `dist_broadcastEuclideanLinear`,
    `image_ball_broadcastEuclideanLinear_subset`, `finrank_range_broadcastEuclideanLinear`,
    `finrank_range_broadcastEuclideanLinear_lt`.
- **Mean-field multilayer matrices and Jacobian block structure**:
  - `meanFieldMultilayerMatrix`, `reducedMeanFieldMatrix`, `blockRowSum`,
    `blockRowSum_eq_of_isEquitablePartition`.
  - `IsKuramotoEquilibrium.broadcastProd_meanFieldMultilayerMatrix`,
    `isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff`,
    `joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix`,
    `kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
    `isEquitablePartition_kuramotoJacobian_meanField_broadcastProd`,
    `blockRowSum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
    `kuramotoJacobian_reindex_meanFieldMultilayerMatrix_broadcastFinMul`.
- **Spectrum and linear stability of broadcasted equilibria**:
  - `complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
    `complexSpectrum_kuramotoJacobian_reindex_meanField_broadcastFinMul`.
  - `IsLinearlyStableKuramotoEquilibrium`,
    `isLinearlyStableKuramotoEquilibrium_iff_eigenvalues_of_isSymm`,
    `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff`,
    `IsLinearlyStableKuramotoEquilibrium.of_broadcastProd_meanField`,
    `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm`,
    `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_symm`,
    `isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff`,
    `IsLinearlyStableKuramotoEquilibrium.of_broadcastFinMul_meanField`,
    `isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_isSymm`,
    `isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_symm`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`),
Section `\label{sec:stability_analysis}` (all local names in `Papers.«arxiv-2209.05970»`):
- Mean-field assumptions and Euclidean neighborhood broadcasting (lines 356–367):
  `meanFieldMultilayerMatrix`, `reducedMeanFieldMatrix`, `broadcastEuclideanLinear`,
  `norm_broadcastEuclideanLinear`, `dist_broadcastEuclideanLinear`,
  `image_ball_broadcastEuclideanLinear_subset`, `finrank_range_broadcastEuclideanLinear`,
  `finrank_range_broadcastEuclideanLinear_lt`.
- `\label{eq:jacobian_reduced system}`, `\label{eq:lambda}` (lines 387–405):
  `kuramotoLambda`, `kuramotoJacobian`, `hasFDerivAt_kuramotoVecField`,
  `hasFDerivAt_homKuramotoVecField`, `fderiv_kuramotoVecField`, `fderiv_homKuramotoVecField`,
  `kuramotoJacobian_apply`, `kuramotoJacobian_mulVec_one`,
  `isRowRegularWith_kuramotoJacobian`.
- `\label{eq:jacobian_multilayer_system}`, `\label{eq:Jbar}`, and `\label{prop:jacobian}`:
  `blockRowSum`, `blockRowSum_eq_of_isEquitablePartition`,
  `IsKuramotoEquilibrium.broadcastProd_meanFieldMultilayerMatrix`,
  `isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff`,
  `joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix`,
  `kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
  `isEquitablePartition_kuramotoJacobian_meanField_broadcastProd`,
  `blockRowSum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
  `kuramotoJacobian_reindex_meanFieldMultilayerMatrix_broadcastFinMul`.
- `\label{prop:spectrum}`:
  `complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd`,
  `complexSpectrum_kuramotoJacobian_reindex_meanField_broadcastFinMul`.
- Unlabelled linear-stability proposition concluding Section `\label{sec:stability_analysis}`
  (lines 510–523):
  `IsLinearlyStableKuramotoEquilibrium`,
  `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff`,
  `IsLinearlyStableKuramotoEquilibrium.of_broadcastProd_meanField`,
  `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm`,
  `isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff`,
  `isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_isSymm`.

## Formalization notes

In `arXiv:2209.05970v2`, Section III (`\label{sec:stability_analysis}`), the standing assumptions
on lines 356–359 require each intra-area block $A_{ll}$ to be the adjacency matrix of an
undirected, connected, positively weighted graph, while allowing uniform inter-area blocks
$A_{lk} = \varepsilon_{lk} \mathbf{1}_N$ ($l \ne k$) without requiring inter-area symmetry
$\varepsilon_{lk} = \varepsilon_{kl}$ (and `\label{prop:jacobian}` and `\label{prop:spectrum}` hold
without inter-area symmetry). In the unlabelled proposition on lines 510–523, the proof of the
forward implication (line 515) treats the reduced Jacobian $J_{\bar{A}}(\bar{\theta}^\ast)$ as
symmetric negative-semidefinite in order to deduce $\lambda_i \ge 0$ via Sylvester's criterion.

- **Unconditional reverse direction**: if the broadcasted equilibrium is linearly stable for the
  multilayer system, then $\bar{\theta}^\ast$ is linearly stable for the reduced system with no
  symmetry assumption on $\varepsilon$
  (`IsLinearlyStableKuramotoEquilibrium.of_broadcastProd_meanField`).
- **Repaired equivalences**: the equivalence holds as stated whenever inter-layer couplings are
  symmetric ($\varepsilon_{lk} = \varepsilon_{kl}$ for $l \ne k$; see
  `isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm`),
  and for arbitrary directed inter-layer couplings it holds if and only if in addition
  $0 < z.\mathrm{re} + \lambda_l$ for every layer $l$ and nonzero eigenvalue $z$ of $L_{A_{ll}}$
  (`isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff`).
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Matrix
open Matrix

/-! ### 1. Genuine Fréchet Derivative and Kuramoto Jacobian -/

section KuramotoJacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal neg-entry $\lambda_i = \sum_{j \ne i} A_{ij} \cos(\theta_j - \theta_i)$ of the
Kuramoto Jacobian matrix at phase configuration $\theta$. -/
noncomputable def kuramotoLambda (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, A i j * Real.cos (θ j - θ i)

theorem kuramotoLambda_def (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoLambda A θ = fun i ↦ ∑ j ∈ Finset.univ.erase i, A i j * Real.cos (θ j - θ i) := by
  rfl

@[simp, grind =]
theorem kuramotoLambda_apply (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) :
    kuramotoLambda A θ i = ∑ j ∈ Finset.univ.erase i, A i j * Real.cos (θ j - θ i) := by
  rfl

/-- Diagonal entries of $A$ do not affect `kuramotoLambda`. -/
theorem kuramotoLambda_eq_of_offDiag_eq {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    kuramotoLambda A₁ θ = kuramotoLambda A₂ θ := by
  ext i
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h i j (Finset.ne_of_mem_erase hj).symm]

/-- Reindexing oscillators along $e : V \simeq W$ transports `kuramotoLambda`. -/
theorem kuramotoLambda_reindex {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (A : Matrix V V ℝ) (θ : V → ℝ) (w : W) :
    kuramotoLambda (Matrix.reindex e e A) (θ ∘ e.symm) w = kuramotoLambda A θ (e.symm w) := by
  simp only [kuramotoLambda_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  have htot :
      (∑ j : W, A (e.symm w) (e.symm j) * Real.cos (θ (e.symm j) - θ (e.symm w))) =
        ∑ j : V, A (e.symm w) j * Real.cos (θ j - θ (e.symm w)) :=
    Equiv.sum_comp e.symm fun j ↦ A (e.symm w) j * Real.cos (θ j - θ (e.symm w))
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j : W ↦ A (e.symm w) (e.symm j) * Real.cos (θ (e.symm j) - θ (e.symm w)))
    (Finset.mem_univ w)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j : V ↦ A (e.symm w) j * Real.cos (θ j - θ (e.symm w)))
    (Finset.mem_univ (e.symm w))
  linarith

/-- The **Kuramoto Jacobian matrix** at phase configuration $\theta : V \to \mathbb{R}$ on an
oscillator network $A : \mathrm{Matrix}\,V\,V\,\mathbb{R}$, defined as the matrix in the standard
coordinate basis of the genuine Fréchet derivative of `homKuramotoVecField 0 A` at $\theta$. -/
noncomputable def kuramotoJacobian (A : Matrix V V ℝ) (θ : V → ℝ) : Matrix V V ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (homKuramotoVecField 0 A) θ)

theorem kuramotoJacobian_def (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoJacobian A θ = LinearMap.toMatrix' (fderiv ℝ (homKuramotoVecField 0 A) θ) := by
  rfl

/-- Explicit Fréchet derivative of the heterogeneous Kuramoto vector field `kuramotoVecField ω A` at
an arbitrary phase configuration $\theta : V \to \mathbb{R}$. -/
theorem hasFDerivAt_kuramotoVecField (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    HasFDerivAt (kuramotoVecField ω A)
      (Matrix.toLin'
        (Matrix.of fun i j ↦
          if i = j then -kuramotoLambda A θ i
          else A i j * Real.cos (θ j - θ i))).toContinuousLinearMap θ := by
  let M : Matrix V V ℝ :=
    Matrix.of fun i j ↦ if i = j then -kuramotoLambda A θ i else A i j * Real.cos (θ j - θ i)
  let proj : V → (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let L : V → (V → ℝ) →L[ℝ] ℝ := fun i ↦
    ∑ j : V, (A i j * Real.cos (θ j - θ i)) • (proj j - proj i)
  have hcoord : ∀ i : V, HasFDerivAt (fun φ : V → ℝ ↦ kuramotoVecField ω A φ i) (L i) θ := by
    intro i
    have hterm : ∀ j ∈ (Finset.univ : Finset V),
        HasFDerivAt (fun φ : V → ℝ ↦ A i j * Real.sin (φ j - φ i))
          ((A i j * Real.cos (θ j - θ i)) • (proj j - proj i)) θ := by
      intro j _
      have hdiff : HasFDerivAt (fun φ : V → ℝ ↦ φ j - φ i) (proj j - proj i) θ :=
        (proj j).hasFDerivAt.sub (proj i).hasFDerivAt
      have hsin := (Real.hasDerivAt_sin (θ j - θ i)).comp_hasFDerivAt θ hdiff
      simpa [smul_smul, mul_assoc] using hsin.const_mul (A i j)
    have hadd := (hasFDerivAt_const (ω i) θ).add (HasFDerivAt.sum hterm)
    rw [zero_add] at hadd
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦ by
      simp [kuramotoVecField_apply])
  have halg : ∀ (v : V → ℝ) (i : V),
      (∑ j : V, A i j * Real.cos (θ j - θ i) * (v j - v i)) = ∑ j : V, M i j * v j := by
    intro v i
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j ↦ A i j * Real.cos (θ j - θ i) * (v j - v i)) (Finset.mem_univ i)
    have h1z : A i i * Real.cos (θ i - θ i) * (v i - v i) = 0 := by ring
    have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ M i j * v j) (Finset.mem_univ i)
    have hsplit :
        (∑ j ∈ Finset.univ.erase i, A i j * Real.cos (θ j - θ i) * (v j - v i)) =
          (∑ j ∈ Finset.univ.erase i, M i j * v j) + M i i * v i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hoff :
          (∑ j ∈ Finset.univ.erase i, A i j * Real.cos (θ j - θ i) * v j) =
            ∑ j ∈ Finset.univ.erase i, M i j * v j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [M, (Finset.ne_of_mem_erase hj).symm]
      have hMii : M i i = -kuramotoLambda A θ i := by simp [M]
      rw [hoff, hMii, kuramotoLambda_apply]
      ring
    linarith
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v i
  have hrhs : ((Matrix.toLin' M).toContinuousLinearMap v) i = ∑ j : V, M i j * v j := rfl
  rw [hrhs, ← halg v i]
  simp [ContinuousLinearMap.pi_apply, L, proj, sum_apply, smul_apply, sub_apply]

/-- Explicit Fréchet derivative of the homogeneous Kuramoto vector field `homKuramotoVecField ω A`
at an arbitrary phase configuration $\theta : V \to \mathbb{R}$ and common natural frequency
$\omega \in \mathbb{R}$. -/
theorem hasFDerivAt_homKuramotoVecField (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    HasFDerivAt (homKuramotoVecField ω A)
      (Matrix.toLin'
        (Matrix.of fun i j ↦
          if i = j then -kuramotoLambda A θ i
          else A i j * Real.cos (θ j - θ i))).toContinuousLinearMap θ := by
  have hfun : homKuramotoVecField ω A = kuramotoVecField (fun _ ↦ ω) A :=
    funext fun φ ↦ homKuramotoVecField_def ω A φ
  rw [hfun]
  exact hasFDerivAt_kuramotoVecField (fun _ ↦ ω) A θ

private lemma kuramotoJacobian_eq_of (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoJacobian A θ =
      Matrix.of fun i j ↦
        if i = j then -kuramotoLambda A θ i else A i j * Real.cos (θ j - θ i) := by
  let M : Matrix V V ℝ :=
    Matrix.of fun i j ↦ if i = j then -kuramotoLambda A θ i else A i j * Real.cos (θ j - θ i)
  have hcoe : (((Matrix.toLin' M).toContinuousLinearMap : (V → ℝ) →L[ℝ] (V → ℝ)) :
      (V → ℝ) →ₗ[ℝ] (V → ℝ)) = Matrix.toLin' M := rfl
  rw [kuramotoJacobian_def, (hasFDerivAt_homKuramotoVecField 0 A θ).fderiv, hcoe,
    LinearMap.toMatrix'_toLin']

@[simp, grind =]
theorem kuramotoJacobian_apply (A : Matrix V V ℝ) (θ : V → ℝ) (i j : V) :
    kuramotoJacobian A θ i j =
      if i = j then -kuramotoLambda A θ i else A i j * Real.cos (θ j - θ i) := by
  rw [kuramotoJacobian_eq_of, Matrix.of_apply]

/-- Diagonal entry $(J_A(\theta))_{ii} = -\lambda_i$ of `kuramotoJacobian`. -/
theorem kuramotoJacobian_apply_same (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) :
    kuramotoJacobian A θ i i = -kuramotoLambda A θ i := by simp

/-- Off-diagonal entry $(J_A(\theta))_{ij} = A_{ij} \cos(\theta_j - \theta_i)$ ($i \ne j$) of
`kuramotoJacobian`. -/
theorem kuramotoJacobian_apply_ne (A : Matrix V V ℝ) (θ : V → ℝ) {i j : V} (h : i ≠ j) :
    kuramotoJacobian A θ i j = A i j * Real.cos (θ j - θ i) := by simp [h]

/-- Fréchet derivative of `kuramotoVecField ω A` at $\theta$ equals the continuous linear map
induced by `kuramotoJacobian A θ`, independent of $\omega$. -/
theorem fderiv_kuramotoVecField (ω : V → ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    fderiv ℝ (kuramotoVecField ω A) θ =
      (Matrix.toLin' (kuramotoJacobian A θ)).toContinuousLinearMap := by
  rw [(hasFDerivAt_kuramotoVecField ω A θ).fderiv, ← kuramotoJacobian_eq_of]

/-- Fréchet derivative of `homKuramotoVecField ω A` at $\theta$ equals the continuous linear map
induced by `kuramotoJacobian A θ` for every common frequency $\omega \in \mathbb{R}$. -/
theorem fderiv_homKuramotoVecField (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    fderiv ℝ (homKuramotoVecField ω A) θ =
      (Matrix.toLin' (kuramotoJacobian A θ)).toContinuousLinearMap := by
  have hfun : homKuramotoVecField ω A = kuramotoVecField (fun _ ↦ ω) A :=
    funext fun φ ↦ homKuramotoVecField_def ω A φ
  rw [hfun]
  exact fderiv_kuramotoVecField (fun _ ↦ ω) A θ

/-- Every Kuramoto Jacobian matrix annihilates the all-ones vector (reflecting uniform phase-shift
invariance). -/
theorem kuramotoJacobian_mulVec_one (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoJacobian A θ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ kuramotoJacobian A θ i j) (Finset.mem_univ i),
    kuramotoJacobian_apply_same]
  have hoff :
      (∑ j ∈ Finset.univ.erase i, kuramotoJacobian A θ i j) = kuramotoLambda A θ i :=
    Finset.sum_congr rfl fun j hj ↦ kuramotoJacobian_apply_ne A θ (Finset.ne_of_mem_erase hj).symm
  rw [hoff, neg_add_cancel]

/-- Every Kuramoto Jacobian matrix is row-regular (semimagic on rows) with row sum $0$. -/
theorem isRowRegularWith_kuramotoJacobian (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsRowRegularWith (kuramotoJacobian A θ) 0 := by
  rw [isRowRegularWith_iff]
  intro i
  simpa [Matrix.mulVec, dotProduct] using congrFun (kuramotoJacobian_mulVec_one A θ) i

/-- If the coupling matrix $A$ is symmetric, then `kuramotoJacobian A θ` is symmetric at every
phase configuration $\theta$. -/
theorem isSymm_kuramotoJacobian {A : Matrix V V ℝ} (hA : A.IsSymm) (θ : V → ℝ) :
    (kuramotoJacobian A θ).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.transpose_apply, kuramotoJacobian_apply_ne A θ (Ne.symm hij),
      kuramotoJacobian_apply_ne A θ hij, hA.apply i j, ← Real.cos_neg (θ i - θ j), neg_sub]

/-- Diagonal entries of $A$ do not affect `kuramotoJacobian`. -/
theorem kuramotoJacobian_eq_of_offDiag_eq {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    kuramotoJacobian A₁ θ = kuramotoJacobian A₂ θ := by
  have hvec : homKuramotoVecField 0 A₁ = homKuramotoVecField 0 A₂ :=
    funext fun φ ↦ homKuramotoVecField_eq_of_offDiag_eq 0 h φ
  rw [kuramotoJacobian_def, kuramotoJacobian_def, hvec]

/-- Reindexing oscillators along $e : V \simeq W$ conjugates `kuramotoJacobian`. -/
theorem kuramotoJacobian_reindex {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (A : Matrix V V ℝ) (θ : V → ℝ) :
    kuramotoJacobian (Matrix.reindex e e A) (θ ∘ e.symm) =
      Matrix.reindex e e (kuramotoJacobian A θ) := by
  ext w₁ w₂
  by_cases hw : w₁ = w₂
  · subst hw
    have hrhs : Matrix.reindex e e (kuramotoJacobian A θ) w₁ w₁ =
        kuramotoJacobian A θ (e.symm w₁) (e.symm w₁) := rfl
    rw [hrhs, kuramotoJacobian_apply_same, kuramotoJacobian_apply_same, kuramotoLambda_reindex]
  · have hne : e.symm w₁ ≠ e.symm w₂ := fun h ↦ hw (e.symm.injective h)
    simp [hw, hne]

end KuramotoJacobian

/-! ### 2. Euclidean `L²` Neighborhood Broadcasting Geometry -/

section EuclideanBroadcasting

/-- Canonical linear broadcasting map from the reduced Euclidean phase space
`EuclideanSpace ℝ M` into the multilayer Euclidean phase space `EuclideanSpace ℝ (M × N)`. -/
noncomputable def broadcastEuclideanLinear (M N : Type*) :
    EuclideanSpace ℝ M →ₗ[ℝ] EuclideanSpace ℝ (M × N) where
  toFun x := WithLp.toLp 2 (broadcastProd x.ofLp)
  map_add' _ _ := by ext ⟨_, _⟩; simp [broadcastProd_apply]
  map_smul' _ _ := by ext ⟨_, _⟩; simp [broadcastProd_apply]

theorem broadcastEuclideanLinear_def (M N : Type*) (x : EuclideanSpace ℝ M) :
    broadcastEuclideanLinear M N x = WithLp.toLp 2 (broadcastProd x.ofLp) := by
  rfl

@[simp, grind =]
theorem broadcastEuclideanLinear_apply_ofLp (M N : Type*) (x : EuclideanSpace ℝ M) (u : M × N) :
    (broadcastEuclideanLinear M N x).ofLp u = x.ofLp u.1 := by
  rw [broadcastEuclideanLinear_def]
  exact broadcastProd_apply x.ofLp u

/-- When each layer $N$ is nonempty, `broadcastEuclideanLinear M N` is injective. -/
theorem injective_broadcastEuclideanLinear (M N : Type*) [Nonempty N] :
    Function.Injective (broadcastEuclideanLinear M N) := by
  intro x y hxy
  obtain ⟨j₀⟩ := ‹Nonempty N›
  ext l
  have h := congrFun (congrArg WithLp.ofLp hxy) (l, j₀)
  simpa only [broadcastEuclideanLinear_apply_ofLp] using h

/-- Exact Euclidean $L^2$ norm scaling of broadcasting:
$\|\mathrm{broadcast}(x)\|_2 = \sqrt{|N|}\,\|x\|_2$. -/
theorem norm_broadcastEuclideanLinear {M N : Type*} [Fintype M] [Fintype N]
    (x : EuclideanSpace ℝ M) :
    ‖broadcastEuclideanLinear M N x‖ = Real.sqrt (Fintype.card N) * ‖x‖ := by
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card N) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg (Fintype.card N)), EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [broadcastEuclideanLinear_apply_ofLp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]

/-- Exact Euclidean $L^2$ distance scaling of broadcasting:
$\mathrm{dist}(\mathrm{broadcast}(x), \mathrm{broadcast}(y)) = \sqrt{|N|}\,\mathrm{dist}(x, y)$. -/
theorem dist_broadcastEuclideanLinear {M N : Type*} [Fintype M] [Fintype N]
    (x y : EuclideanSpace ℝ M) :
    dist (broadcastEuclideanLinear M N x) (broadcastEuclideanLinear M N y) =
      Real.sqrt (Fintype.card N) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_broadcastEuclideanLinear]

/-- When $N$ is nonempty, broadcasting the Euclidean $\varepsilon$-ball around $\bar{\theta}$ lands
inside the Euclidean $(\sqrt{|N|}\,\varepsilon)$-ball around the broadcasted state. -/
theorem image_ball_broadcastEuclideanLinear_subset {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty N] (θbar : EuclideanSpace ℝ M) (ε : ℝ) :
    broadcastEuclideanLinear M N '' Metric.ball θbar ε ⊆
      Metric.ball (broadcastEuclideanLinear M N θbar) (Real.sqrt (Fintype.card N) * ε) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_ball] at hx ⊢
  rw [dist_broadcastEuclideanLinear]
  have hN : (0 : ℝ) < Real.sqrt (Fintype.card N) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact mul_lt_mul_of_pos_left hx hN

/-- When $N$ is nonempty, the broadcasted image of `Metric.ball θbar ε` is precisely the
intersection of the $M$-dimensional broadcast subspace with the ambient Euclidean ball of radius
$\sqrt{|N|}\,\varepsilon$. -/
theorem image_ball_broadcastEuclideanLinear_eq {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (θbar : EuclideanSpace ℝ M) (ε : ℝ) :
    broadcastEuclideanLinear M N '' Metric.ball θbar ε =
      (LinearMap.range (broadcastEuclideanLinear M N) : Set (EuclideanSpace ℝ (M × N))) ∩
        Metric.ball (broadcastEuclideanLinear M N θbar) (Real.sqrt (Fintype.card N) * ε) := by
  have hN : (0 : ℝ) < Real.sqrt (Fintype.card N) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_inter ?_ (image_ball_broadcastEuclideanLinear_subset θbar ε)
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [Metric.mem_ball, dist_broadcastEuclideanLinear] at hx
    exact ⟨x, Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hx hN.le), rfl⟩

/-- When $N$ is nonempty, the range of `broadcastEuclideanLinear M N` has dimension $|M|$. -/
theorem finrank_range_broadcastEuclideanLinear (M N : Type*) [Fintype M] [Nonempty N] :
    Module.finrank ℝ (LinearMap.range (broadcastEuclideanLinear M N)) = Fintype.card M := by
  rw [← (LinearEquiv.ofInjective (broadcastEuclideanLinear M N)
    (injective_broadcastEuclideanLinear M N)).finrank_eq, finrank_euclideanSpace]

/-- Dimensionality obstruction to naive neighborhood stability broadcasting: when $M$ is finite and
nonempty and each layer has at least $2$ oscillators ($2 \le |N|$), the $M$-dimensional broadcast
subspace has strictly smaller dimension than the $MN$-dimensional ambient multilayer phase space. -/
theorem finrank_range_broadcastEuclideanLinear_lt {M N : Type*} [Finite M] [Nonempty M]
    [Fintype N] (hN : 2 ≤ Fintype.card N) :
    Module.finrank ℝ (LinearMap.range (broadcastEuclideanLinear M N)) <
      Module.finrank ℝ (EuclideanSpace ℝ (M × N)) := by
  cases nonempty_fintype M
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  rw [finrank_range_broadcastEuclideanLinear, finrank_euclideanSpace, Fintype.card_prod]
  exact lt_mul_of_one_lt_right Fintype.card_pos (by omega)

end EuclideanBroadcasting

/-! ### 3. Mean-Field Multilayer Matrices, Block Row Sums, and Jacobian Quotient Structure -/

section MeanFieldMultilayer

/-- Uniform **mean-field multilayer adjacency matrix** on $M \times \mathrm{Fin}\,N$, with
intra-layer blocks `A_intra l` on the diagonal ($l = k$) and constant all-to-all inter-layer blocks
with entry `ε l k` off the diagonal ($l \ne k$). -/
def meanFieldMultilayerMatrix {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) :
    Matrix (M × Fin N) (M × Fin N) ℝ :=
  multilayerMatrix fun l k ↦ if l = k then A_intra l else Matrix.of fun _ _ ↦ ε l k

theorem meanFieldMultilayerMatrix_def {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) :
    meanFieldMultilayerMatrix A_intra ε =
      multilayerMatrix fun l k ↦ if l = k then A_intra l else Matrix.of fun _ _ ↦ ε l k := by
  rfl

@[simp, grind =]
theorem meanFieldMultilayerMatrix_apply {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (u v : M × Fin N) :
    meanFieldMultilayerMatrix A_intra ε u v =
      if u.1 = v.1 then A_intra u.1 u.2 v.2 else ε u.1 v.1 := by
  rw [meanFieldMultilayerMatrix_def, multilayerMatrix_apply]
  split_ifs <;> rfl

/-- Intra-layer entry ($l = k$) of `meanFieldMultilayerMatrix`. -/
theorem meanFieldMultilayerMatrix_apply_same {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (l : M) (i j : Fin N) :
    meanFieldMultilayerMatrix A_intra ε (l, i) (l, j) = A_intra l i j := by simp

/-- Inter-layer entry ($u.1 \ne v.1$) of `meanFieldMultilayerMatrix`. -/
theorem meanFieldMultilayerMatrix_apply_ne {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) {u v : M × Fin N}
    (h : u.1 ≠ v.1) :
    meanFieldMultilayerMatrix A_intra ε u v = ε u.1 v.1 := by simp [h]

/-- When $1 \le N$, `meanFieldMultilayerMatrix A_intra ε` is symmetric if and only if every
intra-layer matrix `A_intra l` is symmetric and $\varepsilon_{lk} = \varepsilon_{kl}$ for all
$l \ne k$ (equivalently, `ε.IsSymm`). -/
theorem isSymm_meanFieldMultilayerMatrix_iff {M : Type*} [DecidableEq M] {N : ℕ} (hN : 1 ≤ N)
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) :
    (meanFieldMultilayerMatrix A_intra ε).IsSymm ↔
      (∀ l : M, (A_intra l).IsSymm) ∧ ε.IsSymm := by
  refine ⟨fun h ↦ ⟨fun l ↦ ext fun i j ↦ ?_, ext fun l k ↦ ?_⟩, fun ⟨hA, hε⟩ ↦ ext fun u v ↦ ?_⟩
  · simpa using congrFun (congrFun h (l, i)) (l, j)
  · by_cases hlk : l = k
    · subst hlk; rfl
    · let i₀ : Fin N := ⟨0, hN⟩
      simpa [hlk, Ne.symm hlk] using congrFun (congrFun h (l, i₀)) (k, i₀)
  · by_cases huv : u.1 = v.1
    · rw [transpose_apply, meanFieldMultilayerMatrix_apply, meanFieldMultilayerMatrix_apply]
      simp only [huv, ↓reduceIte]
      exact (hA v.1).apply u.2 v.2
    · simp [transpose_apply, huv, Ne.symm huv, hε.apply u.1 v.1]

/-- **Reduced mean-field adjacency matrix** $\bar{A}$ on $M$ with zero diagonal and off-diagonal
entries $r_{A_{lk}} = N \varepsilon_{lk}$. -/
def reducedMeanFieldMatrix (N : ℕ) {M : Type*} [DecidableEq M] (ε : Matrix M M ℝ) : Matrix M M ℝ :=
  Matrix.of fun l k ↦ if l = k then 0 else (N : ℝ) * ε l k

theorem reducedMeanFieldMatrix_def (N : ℕ) {M : Type*} [DecidableEq M] (ε : Matrix M M ℝ) :
    reducedMeanFieldMatrix N ε = Matrix.of fun l k ↦ if l = k then 0 else (N : ℝ) * ε l k := by
  rfl

@[simp, grind =]
theorem reducedMeanFieldMatrix_apply (N : ℕ) {M : Type*} [DecidableEq M] (ε : Matrix M M ℝ)
    (l k : M) :
    reducedMeanFieldMatrix N ε l k = if l = k then 0 else (N : ℝ) * ε l k := by
  rfl

/-- Diagonal entry $(\bar{A})_{ll} = 0$ of `reducedMeanFieldMatrix`. -/
theorem reducedMeanFieldMatrix_apply_same (N : ℕ) {M : Type*} [DecidableEq M] (ε : Matrix M M ℝ)
    (l : M) :
    reducedMeanFieldMatrix N ε l l = 0 := by simp

/-- Off-diagonal entry $(\bar{A})_{lk} = N \varepsilon_{lk}$ ($l \ne k$) of
`reducedMeanFieldMatrix`. -/
theorem reducedMeanFieldMatrix_apply_ne (N : ℕ) {M : Type*} [DecidableEq M] (ε : Matrix M M ℝ)
    {l k : M} (h : l ≠ k) :
    reducedMeanFieldMatrix N ε l k = (N : ℝ) * ε l k := by simp [h]

/-- When $1 \le N$, `reducedMeanFieldMatrix N ε` is symmetric if and only if `ε` is symmetric. -/
theorem isSymm_reducedMeanFieldMatrix_iff {M : Type*} [DecidableEq M] {N : ℕ} (hN : 1 ≤ N)
    (ε : Matrix M M ℝ) :
    (reducedMeanFieldMatrix N ε).IsSymm ↔ ε.IsSymm := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun h ↦ ext fun l k ↦ ?_, fun h ↦ ext fun l k ↦ ?_⟩
  · by_cases hlk : l = k
    · subst hlk; rfl
    · have hkl := congrFun (congrFun h l) k
      simp only [transpose_apply, reducedMeanFieldMatrix_apply, hlk, Ne.symm hlk,
        ↓reduceIte] at hkl
      exact mul_left_cancel₀ hN_ne hkl
  · by_cases hlk : l = k
    · subst hlk; simp
    · simp [transpose_apply, hlk, Ne.symm hlk, h.apply l k]

/-- Every off-diagonal block ($l \ne k$) of `meanFieldMultilayerMatrix A_intra ε` is row-regular
with row sum `reducedMeanFieldMatrix N ε l k`. -/
theorem isRowRegularWith_meanFieldMultilayerMatrix_offDiag {M : Type*} [DecidableEq M] {N : ℕ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) {l k : M} (hlk : l ≠ k) :
    IsRowRegularWith
      (Matrix.of fun i j : Fin N ↦ meanFieldMultilayerMatrix A_intra ε (l, i) (k, j))
      (reducedMeanFieldMatrix N ε l k) := by
  rw [isRowRegularWith_iff]; intro i; simp [hlk]

/-- **Block row-sum reduction** $\overline{X} \in \mathbb{R}^{M \times M}$ of a uniform block
matrix $X$ on $M \times \mathrm{Fin}\,N$, sending block $(l, k)$ to its average row sum
$N^{-1} \sum_{i, j} X_{(l, i), (k, j)}$. -/
noncomputable def blockRowSum {M : Type*} {N : ℕ}
    (X : Matrix (M × Fin N) (M × Fin N) ℝ) : Matrix M M ℝ :=
  Matrix.of fun l k ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, X (l, i) (k, j)

theorem blockRowSum_def {M : Type*} {N : ℕ} (X : Matrix (M × Fin N) (M × Fin N) ℝ) :
    blockRowSum X =
      Matrix.of fun l k ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, X (l, i) (k, j) := by
  rfl

@[simp, grind =]
theorem blockRowSum_apply {M : Type*} {N : ℕ} (X : Matrix (M × Fin N) (M × Fin N) ℝ) (l k : M) :
    blockRowSum X l k = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, X (l, i) (k, j) := by
  rfl

/-- When $1 \le N$ and `Prod.fst` is an equitable partition of $X$ with quotient $Q$ (i.e. every
block $X_{lk}$ is row-regular with row sum $Q_{lk}$), `blockRowSum X` equals $Q$. -/
theorem blockRowSum_eq_of_isEquitablePartition {M : Type*} [Fintype M] [DecidableEq M] {N : ℕ}
    {Q : Matrix M M ℝ} {X : Matrix (M × Fin N) (M × Fin N) ℝ}
    (h : IsEquitablePartition Prod.fst Q X) (hN : 1 ≤ N) :
    blockRowSum X = Q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext l k
  have hrow : ∀ i : Fin N, ∑ j : Fin N, X (l, i) (k, j) = Q l k := by
    intro i
    have hi := (isEquitablePartition_iff _ _ _).mp h (l, i) k
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single k] at hi
    · simpa using hi
    · intro m _ hmk; simp [hmk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [blockRowSum_apply, Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

end MeanFieldMultilayer

section MeanFieldJacobian

variable {M : Type*} [Fintype M] [DecidableEq M] {N : ℕ}

/-- Broadcasting an equilibrium of `reducedMeanFieldMatrix N ε` produces an equilibrium of
`meanFieldMultilayerMatrix A_intra ε` for arbitrary intra-layer matrices `A_intra`. -/
theorem IsKuramotoEquilibrium.broadcastProd_meanFieldMultilayerMatrix {ω : ℝ}
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) {ε : Matrix M M ℝ} {θbar : M → ℝ}
    (heq : IsKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar) :
    IsKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε)
      (Papers.arxiv_2209_05970.broadcastProd θbar) := by
  have hmat :
      (multilayerMatrix fun l k ↦
        Matrix.of fun i j ↦ meanFieldMultilayerMatrix A_intra ε (l, i) (k, j)) =
        meanFieldMultilayerMatrix A_intra ε := by
    ext ⟨l, i⟩ ⟨k, j⟩
    rw [multilayerMatrix_apply, Matrix.of_apply]
  rw [← hmat]
  exact IsKuramotoEquilibrium.broadcastProd heq
    (B := fun l k ↦ Matrix.of fun i j ↦ meanFieldMultilayerMatrix A_intra ε (l, i) (k, j))
    fun _ _ hlk ↦ isRowRegularWith_meanFieldMultilayerMatrix_offDiag A_intra ε hlk

/-- When $1 \le N$, `broadcastProd θbar` is an equilibrium of
`meanFieldMultilayerMatrix A_intra ε` if and only if $\bar{\theta}$ is an equilibrium of
`reducedMeanFieldMatrix N ε`. -/
theorem isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff (hN : 1 ≤ N) (ω : ℝ)
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    IsKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) ↔
      IsKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmat :
      (multilayerMatrix fun l k ↦
        Matrix.of fun i j ↦ meanFieldMultilayerMatrix A_intra ε (l, i) (k, j)) =
        meanFieldMultilayerMatrix A_intra ε := by
    ext ⟨l, i⟩ ⟨k, j⟩
    rw [multilayerMatrix_apply, Matrix.of_apply]
  rw [← hmat]
  exact isKuramotoEquilibrium_broadcastProd_iff ω
    (B := fun l k ↦ Matrix.of fun i j ↦ meanFieldMultilayerMatrix A_intra ε (l, i) (k, j))
    (fun _ _ hlk ↦ isRowRegularWith_meanFieldMultilayerMatrix_offDiag A_intra ε hlk) θbar

/-- The joined-Laplacian quotient matrix associated with inter-layer couplings
$\varepsilon_{lk} \cos(\bar{\theta}_k - \bar{\theta}_l)$ coincides with the reduced Kuramoto
Jacobian `kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar`. -/
theorem joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix
    (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    joinedLaplacianQuotient N
        (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
        (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l)) =
      kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar := by
  ext l k
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk, mul_assoc]

/-- Diagonal neg-entry decomposition at a broadcasted phase profile:
$\lambda_{(l, i)}(\mathrm{broadcast}(\bar{\theta})) = \lambda_l(\bar{\theta}) +
(L_{A_{ll}})_{ii}$. -/
theorem kuramotoLambda_meanFieldMultilayerMatrix_broadcastProd
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ)
    (l : M) (i : Fin N) :
    kuramotoLambda (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) (l, i) =
      kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l +
        (A_intra l).outLaplacian i i := by
  let f : M × Fin N → ℝ := fun v ↦
    meanFieldMultilayerMatrix A_intra ε (l, i) v *
      Real.cos (broadcastProd (N := Fin N) θbar v - broadcastProd (N := Fin N) θbar (l, i))
  have htot : kuramotoLambda (meanFieldMultilayerMatrix A_intra ε)
      (broadcastProd θbar) (l, i) = ∑ v : M × Fin N, f v - f (l, i) := by
    rw [kuramotoLambda_apply]
    have hadd := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (l, i))
    linarith
  rw [htot, Fintype.sum_prod_type,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ j : Fin N, f (k, j)) (Finset.mem_univ l)]
  have hsame : (∑ j : Fin N, f (l, j)) - f (l, i) = (A_intra l).outLaplacian i i := by
    simp only [f, meanFieldMultilayerMatrix_apply_same, broadcastProd_apply, sub_self,
      Real.cos_zero, mul_one, Matrix.outLaplacian_diag, Matrix.outWeight_def]
  have hdiff : (∑ k ∈ Finset.univ.erase l, ∑ j : Fin N, f (k, j)) =
      kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l := by
    rw [kuramotoLambda_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlk : l ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp [f, hlk, mul_assoc]
  linarith

/-- **Multilayer Kuramoto Jacobian decomposition at a broadcasted phase profile**: for arbitrary
intra-layer matrices `A_intra` and arbitrary inter-layer coupling matrix `ε` (requiring no symmetry
or connectivity hypotheses), `kuramotoJacobian` of `meanFieldMultilayerMatrix A_intra ε` at
`broadcastProd θbar` equals `joinedLaplacianMatrix` with diagonal shifts
`kuramotoLambda (reducedMeanFieldMatrix N ε) θbar` and inter-layer blocks
$\varepsilon_{lk} \cos(\bar{\theta}_k - \bar{\theta}_l)$. -/
theorem kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) =
      joinedLaplacianMatrix
        (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
        A_intra
        (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l)) := by
  ext ⟨l, i⟩ ⟨k, j⟩
  by_cases hlk : l = k
  · subst hlk
    by_cases hij : i = j
    · subst hij
      rw [kuramotoJacobian_apply_same, kuramotoLambda_meanFieldMultilayerMatrix_broadcastProd]
      simp only [joinedLaplacianMatrix_apply_same, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring
    · have hne : ((l, i) : M × Fin N) ≠ (l, j) := fun h ↦ hij (Prod.mk.inj h).2
      rw [kuramotoJacobian_apply_ne _ _ hne, joinedLaplacianMatrix_apply_same]
      simp [hij]
  · have hne : ((l, i) : M × Fin N) ≠ (k, j) := fun h ↦ hlk (Prod.mk.inj h).1
    rw [kuramotoJacobian_apply_ne _ _ hne, joinedLaplacianMatrix_apply_ne _ _ _ hlk]
    simp [hlk]

/-- Layer projection `Prod.fst` is an equitable partition of the multilayer Kuramoto Jacobian at
`broadcastProd θbar` with quotient equal to the reduced Kuramoto Jacobian. -/
theorem isEquitablePartition_kuramotoJacobian_meanField_broadcastProd
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    IsEquitablePartition Prod.fst
      (kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar)
      (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)) := by
  rw [kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd,
    ← joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]
  exact isEquitablePartition_joinedLaplacianMatrix _ _ _

/-- **Block row-sum reduction of the multilayer Kuramoto Jacobian**: when $1 \le N$, the block
row-sum matrix $\overline{J_A(\theta^\ast)}$ of the multilayer Jacobian at `broadcastProd θbar`
equals the reduced Jacobian $J_{\bar{A}}(\bar{\theta}^\ast)$. -/
theorem blockRowSum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd (hN : 1 ≤ N)
    (A_intra : M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    blockRowSum
        (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)) =
      kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar :=
  blockRowSum_eq_of_isEquitablePartition
    (isEquitablePartition_kuramotoJacobian_meanField_broadcastProd A_intra ε θbar) hN

end MeanFieldJacobian

section FlattenedMeanFieldJacobian

private lemma broadcastFinMul_eq_comp {M N : ℕ} (θbar : Fin M → ℝ) :
    broadcastFinMul (N := N) θbar = broadcastProd θbar ∘ finProdFinEquiv.symm := by
  ext k
  rw [broadcastFinMul_apply, Function.comp_apply, broadcastProd_apply]

/-- Flattened `Fin (M * N)` equilibrium broadcasting for `meanFieldMultilayerMatrix`. -/
theorem IsKuramotoEquilibrium.broadcastFinMul_meanFieldMultilayerMatrix {M N : ℕ} {ω : ℝ}
    (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ) {ε : Matrix (Fin M) (Fin M) ℝ}
    {θbar : Fin M → ℝ}
    (heq : IsKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar) :
    IsKuramotoEquilibrium ω
      ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
      (Papers.arxiv_2209_05970.broadcastFinMul θbar) := by
  rw [broadcastFinMul_eq_comp]
  exact (isKuramotoEquilibrium_reindex_iff finProdFinEquiv ω
    (meanFieldMultilayerMatrix A_intra ε)
    (Papers.arxiv_2209_05970.broadcastProd θbar)).mpr
    (IsKuramotoEquilibrium.broadcastProd_meanFieldMultilayerMatrix A_intra heq)

/-- When $1 \le N$, `broadcastFinMul θbar` is an equilibrium of the flattened `Fin (M * N)`
mean-field multilayer network if and only if $\bar{\theta}$ is an equilibrium of
`reducedMeanFieldMatrix N ε`. -/
theorem isKuramotoEquilibrium_broadcastFinMul_meanFieldMultilayerMatrix_iff {M N : ℕ} (hN : 1 ≤ N)
    (ω : ℝ) (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix (Fin M) (Fin M) ℝ)
    (θbar : Fin M → ℝ) :
    IsKuramotoEquilibrium ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) ↔
      IsKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  rw [broadcastFinMul_eq_comp]
  exact (isKuramotoEquilibrium_reindex_iff finProdFinEquiv ω
    (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)).trans
    (isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff hN ω A_intra ε θbar)

/-- Flattened `Fin (M * N)` Jacobian block identity via `finProdFinEquiv`. -/
theorem kuramotoJacobian_reindex_meanFieldMultilayerMatrix_broadcastFinMul {M N : ℕ}
    (A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ) (ε : Matrix (Fin M) (Fin M) ℝ)
    (θbar : Fin M → ℝ) :
    kuramotoJacobian
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) =
      (joinedLaplacianMatrix
        (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
        A_intra
        (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l))).reindex
        finProdFinEquiv finProdFinEquiv := by
  rw [broadcastFinMul_eq_comp, kuramotoJacobian_reindex,
    kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd]

end FlattenedMeanFieldJacobian

/-! ### 4. Multilayer Jacobian Complex Spectrum Decomposition -/

section MeanFieldSpectrum

/-- **Complex spectrum of the multilayer Kuramoto Jacobian at a broadcasted state**: when $1 \le N$
and every intra-layer matrix `A_intra l` represents an undirected connected weighted graph, the
complex spectrum of the multilayer Jacobian at `broadcastProd θbar` is the union of the negated and
$\lambda_l$-shifted nonzero Laplacian spectra across all layers together with the complex spectrum
of the reduced Jacobian, with no symmetry assumption on `ε`. -/
theorem complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd
    {M : Type*} [Fintype M] [DecidableEq M] {N : ℕ} (hN : 1 ≤ N)
    {A_intra : M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : M, IsUndirectedConnectedWeighted (A_intra l))
    (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    complexSpectrum
        (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)) =
      (⋃ l : M,
        (fun z : ℂ ↦ -z - (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l : ℂ)) ''
          (complexSpectrum (A_intra l).outLaplacian \ {0})) ∪
        complexSpectrum (kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar) := by
  rw [kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd,
    complexSpectrum_joinedLaplacianMatrix hN _ hA,
    joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]

/-- Flattened `Fin (M * N)` complex-spectrum decomposition of the multilayer Kuramoto Jacobian at
`broadcastFinMul θbar`. -/
theorem complexSpectrum_kuramotoJacobian_reindex_meanField_broadcastFinMul
    {M N : ℕ} (hN : 1 ≤ N) {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    (ε : Matrix (Fin M) (Fin M) ℝ) (θbar : Fin M → ℝ) :
    complexSpectrum
        (kuramotoJacobian
          ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
          (broadcastFinMul θbar)) =
      (⋃ l : Fin M,
        (fun z : ℂ ↦ -z - (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l : ℂ)) ''
          (complexSpectrum (A_intra l).outLaplacian \ {0})) ∪
        complexSpectrum (kuramotoJacobian (reducedMeanFieldMatrix N ε) θbar) := by
  rw [kuramotoJacobian_reindex_meanFieldMultilayerMatrix_broadcastFinMul,
    complexSpectrum_reindex,
    ← kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd,
    complexSpectrum_kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd hN hA]

end MeanFieldSpectrum

/-! ### 5. Linear Stability of Kuramoto Equilibria -/

section LinearStability

/-- A phase configuration $\theta : V \to \mathbb{R}$ is a **linearly stable Kuramoto equilibrium**
of `homKuramotoVecField ω A` if $\theta$ is an equilibrium (`IsKuramotoEquilibrium ω A θ`) and its
Kuramoto Jacobian `kuramotoJacobian A θ` is transversely linearly stable (`0` has algebraic
multiplicity `1` in its characteristic polynomial and every nonzero complex eigenvalue has strictly
negative real part). -/
def IsLinearlyStableKuramotoEquilibrium {V : Type*} [Fintype V] [DecidableEq V]
    (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) : Prop :=
  IsKuramotoEquilibrium ω A θ ∧ IsTransverselyStable (kuramotoJacobian A θ)

theorem isLinearlyStableKuramotoEquilibrium_def {V : Type*} [Fintype V] [DecidableEq V]
    (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω A θ ↔
      IsKuramotoEquilibrium ω A θ ∧ IsTransverselyStable (kuramotoJacobian A θ) := by
  rfl

@[simp, grind =]
theorem isLinearlyStableKuramotoEquilibrium_iff {V : Type*} [Fintype V] [DecidableEq V]
    {ω : ℝ} {A : Matrix V V ℝ} {θ : V → ℝ} :
    IsLinearlyStableKuramotoEquilibrium ω A θ ↔
      IsKuramotoEquilibrium ω A θ ∧ IsTransverselyStable (kuramotoJacobian A θ) := by
  rfl

/-- Extract `IsKuramotoEquilibrium` from `IsLinearlyStableKuramotoEquilibrium`. -/
theorem IsLinearlyStableKuramotoEquilibrium.isKuramotoEquilibrium
    {V : Type*} [Fintype V] [DecidableEq V] {ω : ℝ} {A : Matrix V V ℝ} {θ : V → ℝ}
    (h : IsLinearlyStableKuramotoEquilibrium ω A θ) :
    IsKuramotoEquilibrium ω A θ := h.1

/-- Extract `IsTransverselyStable` of `kuramotoJacobian A θ` from
`IsLinearlyStableKuramotoEquilibrium`. -/
theorem IsLinearlyStableKuramotoEquilibrium.isTransverselyStable
    {V : Type*} [Fintype V] [DecidableEq V] {ω : ℝ} {A : Matrix V V ℝ} {θ : V → ℝ}
    (h : IsLinearlyStableKuramotoEquilibrium ω A θ) :
    IsTransverselyStable (kuramotoJacobian A θ) := h.2

/-- Diagonal modifications of $A$ preserve `IsLinearlyStableKuramotoEquilibrium`. -/
theorem isLinearlyStableKuramotoEquilibrium_iff_of_offDiag_eq
    {V : Type*} [Fintype V] [DecidableEq V] (ω : ℝ) {A₁ A₂ : Matrix V V ℝ}
    (h : ∀ i j : V, i ≠ j → A₁ i j = A₂ i j) (θ : V → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω A₁ θ ↔ IsLinearlyStableKuramotoEquilibrium ω A₂ θ := by
  rw [isLinearlyStableKuramotoEquilibrium_iff, isLinearlyStableKuramotoEquilibrium_iff,
    isKuramotoEquilibrium_iff_of_offDiag_eq ω h, kuramotoJacobian_eq_of_offDiag_eq h]

/-- Reindexing oscillators along $e : V \simeq W$ preserves
`IsLinearlyStableKuramotoEquilibrium`. -/
theorem isLinearlyStableKuramotoEquilibrium_reindex_iff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (ω : ℝ) (A : Matrix V V ℝ) (θ : V → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω (Matrix.reindex e e A) (θ ∘ e.symm) ↔
      IsLinearlyStableKuramotoEquilibrium ω A θ := by
  rw [isLinearlyStableKuramotoEquilibrium_iff, isLinearlyStableKuramotoEquilibrium_iff,
    isKuramotoEquilibrium_reindex_iff, kuramotoJacobian_reindex,
    isTransverselyStable_reindex]

/-- Real symmetric eigenvalue characterization of `IsLinearlyStableKuramotoEquilibrium` when the
coupling matrix $A$ is symmetric. -/
theorem isLinearlyStableKuramotoEquilibrium_iff_eigenvalues_of_isSymm
    {V : Type*} [Fintype V] [DecidableEq V] {ω : ℝ} {A : Matrix V V ℝ} (hA : A.IsSymm)
    (θ : V → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω A θ ↔
      IsKuramotoEquilibrium ω A θ ∧
        (∃! k : V, (isHermitian_of_isSymm (isSymm_kuramotoJacobian hA θ)).eigenvalues k = 0) ∧
        ∀ k : V, (isHermitian_of_isSymm (isSymm_kuramotoJacobian hA θ)).eigenvalues k ≠ 0 →
          (isHermitian_of_isSymm (isSymm_kuramotoJacobian hA θ)).eigenvalues k < 0 := by
  rw [isLinearlyStableKuramotoEquilibrium_iff,
    isTransverselyStable_iff_eigenvalues_of_isSymm (isSymm_kuramotoJacobian hA θ)]

section MultilayerStability

variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] {N : ℕ}

/-- **Sharp general directed linear-stability equivalence** for broadcasted mean-field multilayer
Kuramoto equilibria (with arbitrary asymmetric inter-layer couplings `ε`): when `M` is nonempty,
`1 ≤ N`, and every intra-layer matrix `A_intra l` represents an undirected connected weighted graph,
`broadcastProd θbar` is a linearly stable equilibrium of the multilayer system if and only if
`θbar` is a linearly stable equilibrium of `reducedMeanFieldMatrix N ε` and
`0 < z.re + kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l` for every layer `l` and every
nonzero `z ∈ complexSpectrum (A_intra l).outLaplacian`. -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff
    (hN : 1 ≤ N) {A_intra : M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : M, IsUndirectedConnectedWeighted (A_intra l))
    (ω : ℝ) (ε : Matrix M M ℝ) (θbar : M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar ∧
        ∀ l : M, ∀ z ∈ complexSpectrum (A_intra l).outLaplacian, z ≠ 0 →
          0 < z.re + kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l := by
  have hrow : joinedLaplacianQuotient N
      (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
      (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l)) *ᵥ (fun _ : M ↦ (1 : ℝ)) = 0 := by
    rw [joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]
    exact kuramotoJacobian_mulVec_one _ _
  rw [isLinearlyStableKuramotoEquilibrium_iff, isLinearlyStableKuramotoEquilibrium_iff,
    isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff hN,
    kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd,
    isTransverselyStable_joinedLaplacianMatrix_iff hN hA hrow,
    joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix, and_assoc]

/-- **Unconditional reverse stability implication**: if `broadcastProd θbar` is a linearly stable
Kuramoto equilibrium of `meanFieldMultilayerMatrix A_intra ε` on a nonempty layer set `M` with
`1 ≤ N` and undirected connected weighted intra-layer graphs, then `θbar` is a linearly stable
Kuramoto equilibrium of `reducedMeanFieldMatrix N ε` (requiring no symmetry on `ε`). -/
theorem IsLinearlyStableKuramotoEquilibrium.of_broadcastProd_meanField
    (hN : 1 ≤ N) {A_intra : M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : M, IsUndirectedConnectedWeighted (A_intra l))
    {ω : ℝ} {ε : Matrix M M ℝ} {θbar : M → ℝ}
    (h : IsLinearlyStableKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε)
      (broadcastProd θbar)) :
    IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar :=
  ((isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff
    hN hA ω ε θbar).mp h).1

/-- **Linear-stability equivalence under symmetric inter-layer couplings (`ε.IsSymm`)**: when `M` is
nonempty, `1 ≤ N`, every intra-layer matrix `A_intra l` represents an undirected connected weighted
graph, and `ε` is symmetric, `broadcastProd θbar` is a linearly stable equilibrium of the multilayer
Kuramoto system if and only if `θbar` is a linearly stable equilibrium of the reduced Kuramoto
system. -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
    (hN : 1 ≤ N) {A_intra : M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : M, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix M M ℝ} (hε : ε.IsSymm) (ω : ℝ) (θbar : M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  have hQsymm :
      (joinedLaplacianQuotient N
        (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
        (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l))).IsSymm := by
    rw [joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]
    exact isSymm_kuramotoJacobian ((isSymm_reducedMeanFieldMatrix_iff hN ε).mpr hε) θbar
  have hrow : joinedLaplacianQuotient N
      (kuramotoLambda (reducedMeanFieldMatrix N ε) θbar)
      (Matrix.of fun l k ↦ ε l k * Real.cos (θbar k - θbar l)) *ᵥ (fun _ : M ↦ (1 : ℝ)) = 0 := by
    rw [joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]
    exact kuramotoJacobian_mulVec_one _ _
  rw [isLinearlyStableKuramotoEquilibrium_iff, isLinearlyStableKuramotoEquilibrium_iff,
    isKuramotoEquilibrium_broadcastProd_meanFieldMultilayerMatrix_iff hN,
    kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd,
    isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm hN hA hrow hQsymm,
    joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix]

/-- Off-diagonal formulation of the symmetric inter-layer linear-stability equivalence under
`∀ l k : M, l ≠ k → ε l k = ε k l`. -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_symm
    (hN : 1 ≤ N) {A_intra : M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : M, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix M M ℝ} (hε : ∀ l k : M, l ≠ k → ε l k = ε k l) (ω : ℝ) (θbar : M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω (meanFieldMultilayerMatrix A_intra ε)
        (broadcastProd θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  have hε_symm : ε.IsSymm := Matrix.ext fun l k ↦ by
    by_cases hlk : l = k
    · subst hlk; rfl
    · exact hε k l (Ne.symm hlk)
  exact isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
    hN hA hε_symm ω θbar

end MultilayerStability

section FlattenedMultilayerStability

/-- Flattened `Fin (M * N)` sharp directed linear-stability equivalence for `broadcastFinMul`. -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff
    {M N : ℕ} [NeZero M] (hN : 1 ≤ N) {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    (ω : ℝ) (ε : Matrix (Fin M) (Fin M) ℝ) (θbar : Fin M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar ∧
        ∀ l : Fin M, ∀ z ∈ complexSpectrum (A_intra l).outLaplacian, z ≠ 0 →
          0 < z.re + kuramotoLambda (reducedMeanFieldMatrix N ε) θbar l := by
  rw [broadcastFinMul_eq_comp]
  exact (isLinearlyStableKuramotoEquilibrium_reindex_iff finProdFinEquiv ω
    (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)).trans
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff
      hN hA ω ε θbar)

/-- Flattened `Fin (M * N)` unconditional reverse linear-stability implication for
`broadcastFinMul`. -/
theorem IsLinearlyStableKuramotoEquilibrium.of_broadcastFinMul_meanField
    {M N : ℕ} [NeZero M] (hN : 1 ≤ N) {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    {ω : ℝ} {ε : Matrix (Fin M) (Fin M) ℝ} {θbar : Fin M → ℝ}
    (h : IsLinearlyStableKuramotoEquilibrium ω
      ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
      (broadcastFinMul θbar)) :
    IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar :=
  ((isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff
    hN hA ω ε θbar).mp h).1

/-- Flattened `Fin (M * N)` symmetric inter-layer linear-stability equivalence (`ε.IsSymm`). -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_isSymm
    {M N : ℕ} [NeZero M] (hN : 1 ≤ N) {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix (Fin M) (Fin M) ℝ} (hε : ε.IsSymm) (ω : ℝ) (θbar : Fin M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  rw [broadcastFinMul_eq_comp]
  exact (isLinearlyStableKuramotoEquilibrium_reindex_iff finProdFinEquiv ω
    (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)).trans
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
      hN hA hε ω θbar)

/-- Flattened `Fin (M * N)` symmetric inter-layer linear-stability equivalence under
`∀ l k : Fin M, l ≠ k → ε l k = ε k l`. -/
theorem isLinearlyStableKuramotoEquilibrium_broadcastFinMul_meanField_iff_symm
    {M N : ℕ} [NeZero M] (hN : 1 ≤ N) {A_intra : Fin M → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : Fin M, IsUndirectedConnectedWeighted (A_intra l))
    {ε : Matrix (Fin M) (Fin M) ℝ} (hε : ∀ l k : Fin M, l ≠ k → ε l k = ε k l)
    (ω : ℝ) (θbar : Fin M → ℝ) :
    IsLinearlyStableKuramotoEquilibrium ω
        ((meanFieldMultilayerMatrix A_intra ε).reindex finProdFinEquiv finProdFinEquiv)
        (broadcastFinMul θbar) ↔
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix N ε) θbar := by
  rw [broadcastFinMul_eq_comp]
  exact (isLinearlyStableKuramotoEquilibrium_reindex_iff finProdFinEquiv ω
    (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)).trans
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_symm
      hN hA hε ω θbar)

end FlattenedMultilayerStability

end LinearStability

end Papers.arxiv_2209_05970
