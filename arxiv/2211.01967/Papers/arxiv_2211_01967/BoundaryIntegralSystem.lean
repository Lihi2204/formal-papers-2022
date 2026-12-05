module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01967.HeadGaussGreen

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Continuous Symmetric Boundary Integral System and Constant-Potential Nullspace

This module formalizes Sections 2.2 and 4.2 of Giunzioni, Ortiz G., Merlini, Adrian, and Andriulli
(`arXiv:2211.01967v1`) following the consistent row-target / column-source convention
$(i, j) : \Gamma_j \to \Gamma_i$ matching Eqs. 261–267, 366–369, and 647–651:

1. **Continuous symmetric boundary integral system (Section 2.2, Eq. 260)**:
   `continuousSymmetricFluxRHS`, `continuousSymmetricPotentialRHS`, `continuousSymmetricRow1`,
   `continuousSymmetricRow2`, `IsContinuousSymmetricSystem`, `GreenRepresentationTraces`,
   `isContinuousSymmetricSystem_of_greenTraces`, and `harmonicAuxPotential_green_representation`.
2. **Constant-potential eigenrelations and kernel (Section 4.2, Eqs. 647–651)**:
   `ContinuousConstantEigenrelations`, `isContinuousSymmetricSystem_const_one_zero`, explicit
   spherical proofs (`continuousConstantEigenrelations_concentricSphericalHead`,
   `isContinuousSymmetricSystem_const_one_zero_canonicalThreeSphereHead`,
   `greenRepresentationTraces_concentricSphericalHead_const_one`), and the nontrivial
   cortical-source joint bridge witness
   `exists_nontrivial_greenRepresentationTraces_canonicalThreeSphereHead`.

The §3.1 continuous $2N$-block operator $\mathcal{Z} = \mathrm{diag}(\dots) +
\mathcal{K}_{\mathcal{Z}}$ splitting and compactness proofs live in
`Papers.arxiv_2211_01967.ContinuousBlockOperator`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Continuous Symmetric Boundary Integral System (Eq. 260) -/

section ContinuousSymmetricSystem

variable {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
  (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Right-hand side flux jump of the Eq. (260) boundary integral equation at `i : Fin N`:
$\partial_{\bm{n}_i} v_{\Omega_{i+1}}(\bm{r}) - \partial_{\bm{n}_i} v_{\Omega_i}(\bm{r})$,
with $v_{\Omega_N} = 0$ when $\sigma_N = 0$. -/
def continuousSymmetricFluxRHS (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (if h : i.1 + 1 < N then
    fderiv ℝ (compartmentPotential G divJ ⟨i.1 + 1, h⟩) r (n i r)
  else 0) - fderiv ℝ (compartmentPotential G divJ i) r (n i r)

theorem continuousSymmetricFluxRHS_def (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) :
    continuousSymmetricFluxRHS G n divJ i r =
      (if h : i.1 + 1 < N then
        fderiv ℝ (compartmentPotential G divJ ⟨i.1 + 1, h⟩) r (n i r)
      else 0) - fderiv ℝ (compartmentPotential G divJ i) r (n i r) := by rfl

/-- Right-hand side potential jump of the Eq. (260) boundary integral equation at `i : Fin N`:
$\sigma_{i+1}^{-1} v_{\Omega_{i+1}}(\bm{r}) - \sigma_i^{-1} v_{\Omega_i}(\bm{r})$,
with the first term vanishing when $\sigma_N = 0$ ($i = N - 1$). -/
def continuousSymmetricPotentialRHS (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (if h : i.1 + 1 < N then
    (σ i.succ)⁻¹ * compartmentPotential G divJ ⟨i.1 + 1, h⟩ r
  else 0) - (σ i.castSucc)⁻¹ * compartmentPotential G divJ i r

theorem continuousSymmetricPotentialRHS_def (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) :
    continuousSymmetricPotentialRHS G σ divJ i r =
      (if h : i.1 + 1 < N then
        (σ i.succ)⁻¹ * compartmentPotential G divJ ⟨i.1 + 1, h⟩ r
      else 0) - (σ i.castSucc)⁻¹ * compartmentPotential G divJ i r := by rfl

/-- Tridiagonal symmetric-system action on `(Vtrace, ptrace)` in the first row of Eq. (260) at
interface `i : Fin N`. At $i = N - 1$, $\sigma_N = 0$ eliminates the exterior compartment terms. -/
def continuousSymmetricRow1 (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (σ i.castSucc + σ i.succ) * hypersingularBIO G n i i (Vtrace i) r
    - (if h : 0 < i.1 then
        σ i.castSucc * hypersingularBIO G n i ⟨i.1 - 1, by omega⟩ (Vtrace ⟨i.1 - 1, by omega⟩) r
      else 0)
    - (if h : i.1 + 1 < N then
        σ i.succ * hypersingularBIO G n i ⟨i.1 + 1, h⟩ (Vtrace ⟨i.1 + 1, h⟩) r
      else 0)
    - 2 * adjointDoubleLayerBIO G n i i (ptrace i) r
    + (if h : 0 < i.1 then
        adjointDoubleLayerBIO G n i ⟨i.1 - 1, by omega⟩ (ptrace ⟨i.1 - 1, by omega⟩) r
      else 0)
    + (if h : i.1 + 1 < N then
        adjointDoubleLayerBIO G n i ⟨i.1 + 1, h⟩ (ptrace ⟨i.1 + 1, h⟩) r
      else 0)

theorem continuousSymmetricRow1_def (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    continuousSymmetricRow1 G σ n Vtrace ptrace i r =
      (σ i.castSucc + σ i.succ) * hypersingularBIO G n i i (Vtrace i) r
        - (if h : 0 < i.1 then
            σ i.castSucc * hypersingularBIO G n i ⟨i.1 - 1, by omega⟩ (Vtrace ⟨i.1 - 1, by omega⟩) r
          else 0)
        - (if h : i.1 + 1 < N then
            σ i.succ * hypersingularBIO G n i ⟨i.1 + 1, h⟩ (Vtrace ⟨i.1 + 1, h⟩) r
          else 0)
        - 2 * adjointDoubleLayerBIO G n i i (ptrace i) r
        + (if h : 0 < i.1 then
            adjointDoubleLayerBIO G n i ⟨i.1 - 1, by omega⟩ (ptrace ⟨i.1 - 1, by omega⟩) r
          else 0)
        + (if h : i.1 + 1 < N then
            adjointDoubleLayerBIO G n i ⟨i.1 + 1, h⟩ (ptrace ⟨i.1 + 1, h⟩) r
          else 0) := by rfl

/-- Tridiagonal symmetric-system action on `(Vtrace, ptrace)` in the second row of Eq. (260) at an
interior interface `i : Fin N` (`i.1 + 1 < N`). -/
def continuousSymmetricRow2 (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -2 * doubleLayerBIO G n i (Vtrace i) r
    + (if h : 0 < i.1 then
        doubleLayerBIO G n ⟨i.1 - 1, by omega⟩ (Vtrace ⟨i.1 - 1, by omega⟩) r
      else 0)
    + (if h : i.1 + 1 < N then
        doubleLayerBIO G n ⟨i.1 + 1, h⟩ (Vtrace ⟨i.1 + 1, h⟩) r
      else 0)
    + ((σ i.castSucc)⁻¹ + (σ i.succ)⁻¹) * singleLayerBIO G i (ptrace i) r
    - (if h : 0 < i.1 then
        (σ i.castSucc)⁻¹ * singleLayerBIO G ⟨i.1 - 1, by omega⟩ (ptrace ⟨i.1 - 1, by omega⟩) r
      else 0)
    - (if h : i.1 + 1 < N then
        (σ i.succ)⁻¹ * singleLayerBIO G ⟨i.1 + 1, h⟩ (ptrace ⟨i.1 + 1, h⟩) r
      else 0)

theorem continuousSymmetricRow2_def (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    continuousSymmetricRow2 G σ n Vtrace ptrace i r =
      -2 * doubleLayerBIO G n i (Vtrace i) r
        + (if h : 0 < i.1 then
            doubleLayerBIO G n ⟨i.1 - 1, by omega⟩ (Vtrace ⟨i.1 - 1, by omega⟩) r
          else 0)
        + (if h : i.1 + 1 < N then
            doubleLayerBIO G n ⟨i.1 + 1, h⟩ (Vtrace ⟨i.1 + 1, h⟩) r
          else 0)
        + ((σ i.castSucc)⁻¹ + (σ i.succ)⁻¹) * singleLayerBIO G i (ptrace i) r
        - (if h : 0 < i.1 then
            (σ i.castSucc)⁻¹ * singleLayerBIO G ⟨i.1 - 1, by omega⟩ (ptrace ⟨i.1 - 1, by omega⟩) r
          else 0)
        - (if h : i.1 + 1 < N then
            (σ i.succ)⁻¹ * singleLayerBIO G ⟨i.1 + 1, h⟩ (ptrace ⟨i.1 + 1, h⟩) r
          else 0) := by rfl

/-- The continuous exterior-eliminated symmetric boundary integral system Eq. (260) on
`G.interface i`. Since `continuousSymmetricRow1` follows the symmetric matrix-block sign
convention of Eqs. (341–350) and (481–490) (`+(σ_i + σ_{i+1}) N_{ii} - 2 D*_{ii}`), Row 1 of
Eq. (260) (`jcomp-template.tex:261–263`) equates `-continuousSymmetricRow1` to
`continuousSymmetricFluxRHS`. -/
def IsContinuousSymmetricSystem (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ i : Fin N, ∀ r ∈ G.interface i,
    -continuousSymmetricRow1 G σ n Vtrace ptrace i r =
      continuousSymmetricFluxRHS G n divJ i r) ∧
  (∀ i : Fin N, i.1 + 1 < N → ∀ r ∈ G.interface i,
    continuousSymmetricRow2 G σ n Vtrace ptrace i r =
      continuousSymmetricPotentialRHS G σ divJ i r)

theorem isContinuousSymmetricSystem_def (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsContinuousSymmetricSystem G σ n Vtrace ptrace divJ ↔
      (∀ i : Fin N, ∀ r ∈ G.interface i,
        -continuousSymmetricRow1 G σ n Vtrace ptrace i r =
          continuousSymmetricFluxRHS G n divJ i r) ∧
      (∀ i : Fin N, i.1 + 1 < N → ∀ r ∈ G.interface i,
        continuousSymmetricRow2 G σ n Vtrace ptrace i r =
          continuousSymmetricPotentialRHS G σ divJ i r) := Iff.rfl

/-- Green's third-identity representation trace identities for the interior and exterior boundary
limits of the harmonic auxiliary functions $u_{\Omega_k}$ across $\partial\Omega_k$
(Nédélec Thm. 3.1.1 / Kybic et al. 2005 §II). -/
structure GreenRepresentationTraces (Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- Interior Dirichlet representation of $u_{\Omega_k}$ on $\Gamma_k$:
  $\frac{1}{2} V_k - \sigma_k^{-1} (v_{\Omega_k})_{\Gamma_k}
  = \sigma_k^{-1} (\mathcal{S} p)_{\Gamma_k} - (\mathcal{D} V)_{\Gamma_k}$. -/
  interior_dirichlet : ∀ k : Fin N, ∀ r ∈ G.interface k,
    (1 / 2 : ℝ) * Vtrace k r - (σ k.castSucc)⁻¹ * compartmentPotential G divJ k r =
      (σ k.castSucc)⁻¹ * (singleLayerBIO G k (ptrace k) r -
        (if h : 0 < k.1 then
          singleLayerBIO G ⟨k.1 - 1, by omega⟩ (ptrace ⟨k.1 - 1, by omega⟩) r
        else 0))
      - (doubleLayerBIO G n k (Vtrace k) r -
          (if h : 0 < k.1 then
            doubleLayerBIO G n ⟨k.1 - 1, by omega⟩ (Vtrace ⟨k.1 - 1, by omega⟩) r
          else 0))
  /-- Exterior (from $\Omega_{k+1}$) Dirichlet representation of $u_{\Omega_{k+1}}$ on $\Gamma_k$
  ($k + 1 < N$):
  $\frac{1}{2} V_k - \sigma_{k+1}^{-1} (v_{\Omega_{k+1}})_{\Gamma_k}
  = \sigma_{k+1}^{-1} (\mathcal{S} p)_{\Gamma_k} - (\mathcal{D} V)_{\Gamma_k}$. -/
  outer_from_next_dirichlet : ∀ k : Fin N, ∀ hk : k.1 + 1 < N, ∀ r ∈ G.interface k,
    (1 / 2 : ℝ) * Vtrace k r -
        (σ k.succ)⁻¹ * compartmentPotential G divJ ⟨k.1 + 1, hk⟩ r =
      (σ k.succ)⁻¹ * (singleLayerBIO G ⟨k.1 + 1, hk⟩
            (ptrace ⟨k.1 + 1, hk⟩) r -
          singleLayerBIO G k (ptrace k) r)
      - (doubleLayerBIO G n ⟨k.1 + 1, hk⟩ (Vtrace ⟨k.1 + 1, hk⟩) r -
          doubleLayerBIO G n k (Vtrace k) r)
  /-- Interior Neumann representation of $\sigma_k u_{\Omega_k}$ on $\Gamma_k$:
  $\frac{1}{2} p_k - \partial_{\bm{n}_k} v_{\Omega_k}
  = \mathcal{D}^*_{\partial\Omega_k}(p_k) - \sigma_k \mathcal{N}_{\partial\Omega_k}(V_k)$. -/
  interior_neumann : ∀ k : Fin N, ∀ r ∈ G.interface k,
    (1 / 2 : ℝ) * ptrace k r - fderiv ℝ (compartmentPotential G divJ k) r (n k r) =
      adjointDoubleLayerBIO G n k k (ptrace k) r -
        (if h : 0 < k.1 then
          adjointDoubleLayerBIO G n k ⟨k.1 - 1, by omega⟩ (ptrace ⟨k.1 - 1, by omega⟩) r
        else 0)
      - σ k.castSucc * (hypersingularBIO G n k k (Vtrace k) r -
          (if h : 0 < k.1 then
            hypersingularBIO G n k ⟨k.1 - 1, by omega⟩ (Vtrace ⟨k.1 - 1, by omega⟩) r
          else 0))
  /-- Exterior (from $\Omega_{k+1}$) Neumann representation of $\sigma_{k+1} u_{\Omega_{k+1}}$ on
  $\Gamma_k$ ($k + 1 < N$):
  $\frac{1}{2} p_k - \partial_{\bm{n}_k} v_{\Omega_{k+1}}
  = \mathcal{D}^*_{\partial\Omega_{k+1}}(p_k)
    - \sigma_{k+1} \mathcal{N}_{\partial\Omega_{k+1}}(V_k)$. -/
  outer_from_next_neumann : ∀ k : Fin N, ∀ hk : k.1 + 1 < N, ∀ r ∈ G.interface k,
    (1 / 2 : ℝ) * ptrace k r -
        fderiv ℝ (compartmentPotential G divJ ⟨k.1 + 1, hk⟩) r (n k r) =
      adjointDoubleLayerBIO G n k ⟨k.1 + 1, hk⟩
            (ptrace ⟨k.1 + 1, hk⟩) r -
          adjointDoubleLayerBIO G n k k (ptrace k) r
      - σ k.succ * (hypersingularBIO G n k ⟨k.1 + 1, hk⟩
            (Vtrace ⟨k.1 + 1, hk⟩) r -
          hypersingularBIO G n k k (Vtrace k) r)
  /-- Insulating outer scalp boundary condition ($\sigma_N = 0$ implies $p_{N-1} = 0$). -/
  outer_scalp_neumann : ∀ k : Fin N, ¬ (k.1 + 1 < N) →
    (∀ r ∈ G.interface k, ptrace k r = 0) ∧ σ k.succ = 0

/-- **Derivation of Eq. (260)** (`IsContinuousSymmetricSystem`): combining interior and exterior
Green's third-identity representation traces of $u_{\Omega_k}$ across compartments
$\Omega_0, \dots, \Omega_{N-1}$ with $\sigma_N = 0$ produces both block rows of the symmetric
boundary integral system. -/
theorem isContinuousSymmetricSystem_of_greenTraces
    {Vtrace ptrace : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {divJ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hTr : GreenRepresentationTraces G σ n Vtrace ptrace divJ) :
    IsContinuousSymmetricSystem G σ n Vtrace ptrace divJ := by
  refine ⟨fun i r hr ↦ ?_, fun i hi r hr ↦ ?_⟩
  · rw [continuousSymmetricRow1_def, continuousSymmetricFluxRHS_def]
    have hIn := hTr.interior_neumann i r hr
    by_cases h0 : 0 < i.1 <;> by_cases hi : i.1 + 1 < N
    · have hOut := hTr.outer_from_next_neumann i hi r hr
      simp only [dite_eq_left h0, dite_eq_left hi] at hIn ⊢
      linarith [hIn, hOut]
    · obtain ⟨hp0, hσN⟩ := hTr.outer_scalp_neumann i hi
      have hp0_r : ptrace i r = 0 := hp0 r hr
      have hD0 : adjointDoubleLayerBIO G n i i (ptrace i) r = 0 := by
        rw [adjointDoubleLayerBIO_eq_integral,
          setIntegral_congr_fun (G.isClosed_interface i).measurableSet
            fun r' hr' ↦ by rw [hp0 r' hr', mul_zero],
          integral_zero]
      simp only [dite_eq_left h0, dite_eq_right hi] at hIn ⊢
      rw [hp0_r, hD0] at hIn
      rw [hσN, hD0]
      linarith [hIn]
    · have hOut := hTr.outer_from_next_neumann i hi r hr
      simp only [dite_eq_right h0, dite_eq_left hi] at hIn ⊢
      linarith [hIn, hOut]
    · obtain ⟨hp0, hσN⟩ := hTr.outer_scalp_neumann i hi
      have hp0_r : ptrace i r = 0 := hp0 r hr
      have hD0 : adjointDoubleLayerBIO G n i i (ptrace i) r = 0 := by
        rw [adjointDoubleLayerBIO_eq_integral,
          setIntegral_congr_fun (G.isClosed_interface i).measurableSet
            fun r' hr' ↦ by rw [hp0 r' hr', mul_zero],
          integral_zero]
      simp only [dite_eq_right h0, dite_eq_right hi] at hIn ⊢
      rw [hp0_r, hD0] at hIn
      rw [hσN, hD0]
      linarith [hIn]
  · rw [continuousSymmetricRow2_def, continuousSymmetricPotentialRHS_def]
    have hIn := hTr.interior_dirichlet i r hr
    have hOut := hTr.outer_from_next_dirichlet i hi r hr
    by_cases h0 : 0 < i.1
    · simp only [dite_eq_left h0, dite_eq_left hi] at hIn ⊢
      linarith [hIn, hOut]
    · simp only [dite_eq_right h0, dite_eq_left hi] at hIn ⊢
      linarith [hIn, hOut]

/-- Volumetric Green's third-identity representation of $u_{\Omega_k}$ inside $\Omega_k$ on any
`IsGaussGreenHeadGeometry`, directly combining `green_third_identity_interior` and
`integrable_frontier_compartment_split`. -/
theorem harmonicAuxPotential_green_representation
    (hGG : IsGaussGreenHeadGeometry G n) {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {k : Fin N}
    (hVext : ∃ W : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 W ∧
      Set.EqOn W (fun y ↦ V y - (σ k.castSucc)⁻¹ * compartmentPotential G divJ k y)
        (closure (G.compartment k)) ∧
      (∀ y ∈ G.compartment k, Laplacian.laplacian W y = 0))
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ G.compartment k) :
    let W := hVext.choose
    harmonicAuxPotential G σ divJ V k x =
      (∫ y in G.interface k, (laplaceGreen3D x y * fderiv ℝ W y (n k y) -
          normalDerivLaplaceGreen3D x y (n k y) * W y) ∂μHE[2]) -
        if _ : 0 < k.1 then
          ∫ y in G.interface ⟨k.1 - 1, by omega⟩,
            (laplaceGreen3D x y * fderiv ℝ W y (n ⟨k.1 - 1, by omega⟩ y) -
              normalDerivLaplaceGreen3D x y (n ⟨k.1 - 1, by omega⟩ y) * W y) ∂μHE[2]
        else 0 := by
  classical
  have hspec := hVext.choose_spec
  have hW_cd := hspec.1
  have hW_eq := hspec.2.1
  have hW_harm := hspec.2.2
  have hGGk := (isGaussGreenHeadGeometry_def G n).mp hGG k
  have hu_eq : harmonicAuxPotential G σ divJ V k x = hVext.choose x := by
    rw [harmonicAuxPotential_of_mem G σ divJ V hx, hW_eq (subset_closure hx), div_eq_inv_mul]
  rw [hu_eq, green_third_identity_interior (G.isOpen_compartment k) hGGk.2 hW_cd
    hW_harm hx]
  obtain ⟨_, hbd_int, _⟩ :=
    green_third_identity_poisson_interior (G.isOpen_compartment k) hGGk.2 hW_cd hx
  rw [integrable_frontier_compartment_split hGG k hbd_int]
  congr 1
  · refine setIntegral_congr_fun (G.isClosed_interface k).measurableSet fun y hy ↦ ?_
    rw [headCompartmentGaussGreenBundle_outwardNormal, headCompartmentNormal_of_mem G n hy]
  · by_cases hk : 0 < k.1
    · simp only [dite_eq_left hk]
      rw [← integral_neg]
      have hne : k ≠ ⟨k.1 - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hdisj := G.pairwise_disjoint_interface hne
      refine setIntegral_congr_fun (G.isClosed_interface _).measurableSet fun y hy ↦ ?_
      have hnot : y ∉ G.interface k := Set.disjoint_right.mp hdisj hy
      rw [headCompartmentGaussGreenBundle_outwardNormal,
        headCompartmentNormal_of_notMem_of_mem_prev G n hk hnot hy,
        ContinuousLinearMap.map_neg, normalDerivLaplaceGreen3D_def, inner_neg_right,
        normalDerivLaplaceGreen3D_def]
      ring
    · simp only [dite_eq_right hk, neg_zero]

end ContinuousSymmetricSystem

/-! ### Section 2: Constant-Potential Kernel of the Symmetric System (Eqs. 647–651) -/

section ConstantEigenrelations

/-- Continuous constant-function eigenrelations of the symmetric BIOs (Eqs. 647–651,
`jcomp-template.tex:646–653`):
* $\mathcal{N}_{ij} \mathbf{1} = 0$ for all $i, j$;
* $\mathcal{D}_{i, i+1} \mathbf{1} = 0$, $\mathcal{D}_{ii} \mathbf{1} = -\frac{1}{2}\mathbf{1}$,
  $\mathcal{D}_{i, i-1} \mathbf{1} = -\mathbf{1}$. -/
structure ContinuousConstantEigenrelations {N : ℕ} (G : NestedHeadGeometry N)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $\mathcal{N}_{ij}\mathbf{1} = 0$ on $\Gamma_i$ for all $i, j$. -/
  hypersingular_const_one : ∀ i j : Fin N, ∀ r ∈ G.interface i,
    hypersingularBIO G n i j (fun _ ↦ 1) r = 0
  /-- $\mathcal{D}_{ii}\mathbf{1} = -\frac{1}{2}$ on $\Gamma_i$ for every $i$. -/
  doubleLayer_self_const_one : ∀ i : Fin N, ∀ r ∈ G.interface i,
    doubleLayerBIO G n i (fun _ ↦ 1) r = -(1 / 2 : ℝ)
  /-- $\mathcal{D}_{i-1, i}\mathbf{1} = -1$ on $\Gamma_{i-1}$ (`r` strictly inside $\Omega_i$). -/
  doubleLayer_inner_const_one : ∀ i j : Fin N, j.1 < i.1 → ∀ r ∈ G.interface j,
    doubleLayerBIO G n i (fun _ ↦ 1) r = -1
  /-- $\mathcal{D}_{i+1, i}\mathbf{1} = 0$ on $\Gamma_{i+1}$ (`r` outside $\overline{B}_i$). -/
  doubleLayer_outer_const_one : ∀ i j : Fin N, i.1 < j.1 → ∀ r ∈ G.interface j,
    doubleLayerBIO G n i (fun _ ↦ 1) r = 0

/-- **Constant-potential nullspace of the continuous symmetric formulation (Section 4.2, Eqs.
647–651)**: `Vtrace := 1` and `ptrace := 0` annihilate both rows of the continuous symmetric
operator for zero source (`divJ = 0`). -/
theorem isContinuousSymmetricSystem_const_one_zero {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hRel : ContinuousConstantEigenrelations G n) :
    IsContinuousSymmetricSystem G σ n (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
  have hRHS1 : ∀ i : Fin N, ∀ r, continuousSymmetricFluxRHS G n (fun _ ↦ 0) i r = 0 := by
    intro i r
    have hpot0 : ∀ k : Fin N, compartmentPotential G (fun _ ↦ (0 : ℝ)) k = 0 := fun k ↦ by
      funext y; simp [compartmentPotential_def, compartmentSource_def]
    rw [continuousSymmetricFluxRHS_def, hpot0 i]
    simp only [fderiv_zero]
    split_ifs with hi
    · rw [hpot0 ⟨i.1 + 1, hi⟩]; simp
    · simp
  have hRHS2 : ∀ i : Fin N, ∀ r, continuousSymmetricPotentialRHS G σ (fun _ ↦ 0) i r = 0 := by
    intro i r
    have hpot0 : ∀ k : Fin N, compartmentPotential G (fun _ ↦ (0 : ℝ)) k = 0 := fun k ↦ by
      funext y; simp [compartmentPotential_def, compartmentSource_def]
    rw [continuousSymmetricPotentialRHS_def, hpot0 i]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    split_ifs with hi
    · rw [hpot0 ⟨i.1 + 1, hi⟩]; simp
    · rfl
  have hAdj0 : ∀ a b : Fin N, ∀ r,
      adjointDoubleLayerBIO G n a b (fun _ ↦ 0) r = 0 := fun a b r ↦
    adjointDoubleLayerBIO_zero G n a b r
  have hSing0 : ∀ a : Fin N, ∀ r,
      singleLayerBIO G a (fun _ ↦ 0) r = 0 := fun a r ↦
    singleLayerBIO_zero G a r
  refine ⟨fun i r hr ↦ ?_, fun i hi r hr ↦ ?_⟩
  · rw [hRHS1 i r, continuousSymmetricRow1_def,
      hRel.hypersingular_const_one i i r hr, hAdj0 i i r]
    simp only [mul_zero, sub_zero]
    by_cases h0 : 0 < i.1 <;> by_cases h1 : i.1 + 1 < N
    · simp only [dite_eq_left h0, dite_eq_left h1]
      rw [hRel.hypersingular_const_one i ⟨i.1 - 1, by omega⟩ r hr,
        hRel.hypersingular_const_one i ⟨i.1 + 1, h1⟩ r hr, hAdj0 i _ r, hAdj0 i _ r]
      ring
    · simp only [dite_eq_left h0, dite_eq_right h1]
      rw [hRel.hypersingular_const_one i ⟨i.1 - 1, by omega⟩ r hr, hAdj0 i _ r]
      ring
    · simp only [dite_eq_right h0, dite_eq_left h1]
      rw [hRel.hypersingular_const_one i ⟨i.1 + 1, h1⟩ r hr, hAdj0 i _ r]
      ring
    · simp only [dite_eq_right h0, dite_eq_right h1]
      ring
  · rw [hRHS2 i r, continuousSymmetricRow2_def,
      hRel.doubleLayer_self_const_one i r hr, hSing0 i r]
    simp only [mul_zero]
    by_cases h0 : 0 < i.1
    · simp only [dite_eq_left h0, dite_eq_left hi]
      rw [hRel.doubleLayer_outer_const_one ⟨i.1 - 1, by omega⟩ i (by dsimp; omega) r hr,
        hRel.doubleLayer_inner_const_one ⟨i.1 + 1, hi⟩ i (by dsimp; omega) r hr,
        hSing0 _ r, hSing0 _ r]
      ring
    · simp only [dite_eq_right h0, dite_eq_left hi]
      rw [hRel.doubleLayer_inner_const_one ⟨i.1 + 1, hi⟩ i (by dsimp; omega) r hr,
        hSing0 _ r]
      ring

/-! #### Explicit Spherical-Shell Verification of Constant Eigenrelations (Eqs. 647–651) -/

/-- Double-layer integral of `1` over sphere $S^2(0, R_i)$ at an interior point `x ∈ ball 0 (R i)`
equals `-1`, via Green's third identity (`green_third_identity_interior`). -/
theorem doubleLayerBIO_sphere_const_one_eq_ball
    {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball 0 (R i)) :
    doubleLayerBIO (concentricSphericalHead hN R hR0 hRmono) (fun j r ↦ (R j)⁻¹ • r) i
      (fun _ ↦ 1) x = -1 := by
  let n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun j r ↦ (R j)⁻¹ • r
  have hDb := isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) (hR0 i)
  have h3 := green_third_identity_interior isOpen_ball hDb (contDiff_const (c := (1 : ℝ)))
    (fun y _ ↦ by rw [InnerProductSpace.laplacian_const]; rfl) hx
  have hf1 : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) = Function.const _ 1 := rfl
  rw [hf1] at h3
  have hf0 : ∀ y, fderiv ℝ (Function.const (EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) y = 0 := fun y ↦ by
    rw [fderiv_const]; rfl
  simp_rw [hf0] at h3
  simp only [zero_apply, mul_zero, zero_sub, mul_one] at h3
  rw [doubleLayerBIO_eq_integral, interface_concentricSphericalHead]
  rw [ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
    frontier_ball 0 (hR0 i).ne'] at h3
  have heq : (∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i),
      normalDerivLaplaceGreen3D x y (n i y) * 1 ∂μHE[2]) =
      -∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i),
        -normalDerivLaplaceGreen3D x y ((ballGaussGreenBundle3 0 (R i)).outwardNormal y) ∂μHE[2]
          := by
    rw [← integral_neg]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hy
    simp [n, ballGaussGreenBundle3_outwardNormal, hy]
  rw [heq]
  linarith

/-- Double-layer integral of `1` over sphere $S^2(0, R_i)$ at an exterior point
`x ∈ (closedBall 0 (R i))ᶜ` equals `0`, via Green's third identity
(`green_third_identity_compl_closure`). -/
theorem doubleLayerBIO_sphere_const_one_eq_compl_closedBall
    {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ (closedBall 0 (R i))ᶜ) :
    doubleLayerBIO (concentricSphericalHead hN R hR0 hRmono) (fun j r ↦ (R j)⁻¹ • r) i
      (fun _ ↦ 1) x = 0 := by
  have hDb := isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) (hR0 i)
  have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin 3)) (R i)) = closedBall 0 (R i) :=
    closure_ball 0 (hR0 i).ne'
  have hx' : x ∈ (closure (ball (0 : EuclideanSpace ℝ (Fin 3)) (R i)))ᶜ := by rwa [hcl]
  obtain ⟨_, _, h3⟩ := green_third_identity_compl_closure isOpen_ball hDb
    (contDiff_const (c := (1 : ℝ))) hx'
  have hlap : ∀ y, Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) y = 0 := fun y ↦ by
    rw [InnerProductSpace.laplacian_const]; rfl
  simp_rw [hlap] at h3
  simp only [zero_mul, integral_zero] at h3
  have hf0 : ∀ y, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) y = 0 := fun y ↦ by
    rw [show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) = Function.const _ 1 from rfl,
      fderiv_const]; rfl
  simp_rw [hf0] at h3
  simp only [zero_apply, mul_zero, zero_sub, mul_one] at h3
  rw [doubleLayerBIO_eq_integral, interface_concentricSphericalHead]
  rw [ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl,
    frontier_ball 0 (hR0 i).ne'] at h3
  have heq : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i),
      normalDerivLaplaceGreen3D x y ((R i)⁻¹ • y) * 1 ∂μHE[2] =
      -∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i),
        -normalDerivLaplaceGreen3D x y ((ballGaussGreenBundle3 0 (R i)).outwardNormal y) ∂μHE[2]
          := by
    rw [← integral_neg]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hy
    simp [ballGaussGreenBundle3_outwardNormal, hy]
  rw [heq, ← h3, neg_zero]

/-- On-sphere single-layer integral $\int_{S^2(0, R)} G(\bm{x}, \bm{y})\,\mathrm{d}S(\bm{y}) = R$
for $\bm{x} \in S^2(0, R)$ (`R > 0`), proved from `MvPolynomial.integral_toSphere_inv_norm_sub`
and `TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one`. -/
private lemma integral_laplaceGreen3D_sphere_eq_radius {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 3)) R, laplaceGreen3D x y ∂μHE[2] = R := by
  let x₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨R⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      mem_sphere_zero_iff_norm.mp hx, inv_mul_cancel₀ hR.ne']⟩
  have h1 := MvPolynomial.integral_toSphere_inv_norm_sub x₁
  have hmap : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(x₁ : EuclideanSpace ℝ (Fin 3)) - (u : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ u in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(x₁ : EuclideanSpace ℝ (Fin 3)) - u‖⁻¹ ∂μHE[2] := by
    have hmeas_eq := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E :=
      EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace_fin] at hmeas_eq
    rw [hmeas_eq]
    have hmeas_fun : Measurable (fun u : EuclideanSpace ℝ (Fin 3) ↦
        ‖(x₁ : EuclideanSpace ℝ (Fin 3)) - u‖⁻¹) :=
      (continuous_const.sub continuous_id).norm.measurable.inv
    exact (MeasureTheory.integral_map
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable.aemeasurable
      hmeas_fun.aestronglyMeasurable).symm
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2
    (0 : EuclideanSpace ℝ (Fin 3)) hR]
  have hsc : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      laplaceGreen3D x (0 + R • u) =
        (4 * Real.pi * R)⁻¹ * ‖(x₁ : EuclideanSpace ℝ (Fin 3)) - u‖⁻¹ := by
    intro u _
    have hx_eq : x = R • (x₁ : EuclideanSpace ℝ (Fin 3)) := by
      simp [x₁, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [zero_add, hx_eq, laplaceGreen3D_smul_of_pos hR, laplaceGreen3D_def]
    field_simp [Real.pi_ne_zero, hR.ne']
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hsc, integral_const_mul, ← hmap, h1,
    smul_eq_mul]
  field_simp [Real.pi_ne_zero, hR.ne']

/-- On-sphere double-layer integral of `1` over $S^2(0, R_i)$ equals `-(1 / 2)` everywhere on
$\Gamma_i$, proved directly from `normalDerivLaplaceGreen3D_sphere` and
`integral_laplaceGreen3D_sphere_eq_radius`. -/
theorem doubleLayerBIO_sphere_const_one_eq_self
    {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ sphere 0 (R i)) :
    doubleLayerBIO (concentricSphericalHead hN R hR0 hRmono) (fun j r ↦ (R j)⁻¹ • r) i
      (fun _ ↦ 1) x = -(1 / 2 : ℝ) := by
  rw [doubleLayerBIO_eq_integral, interface_concentricSphericalHead]
  have hfn : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i),
      normalDerivLaplaceGreen3D x y ((R i)⁻¹ • y) * 1 =
        -(1 / (2 * R i)) * laplaceGreen3D x y := fun y hy ↦ by
    rw [mul_one]
    exact normalDerivLaplaceGreen3D_sphere (hR0 i) hx hy
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hfn, integral_const_mul,
    integral_laplaceGreen3D_sphere_eq_radius (hR0 i) hx]
  field_simp [(hR0 i).ne']

/-- Concrete certification that every concentric spherical head model `concentricSphericalHead`
satisfies all continuous constant-function eigenrelations of Eqs. (647)–(651). -/
theorem continuousConstantEigenrelations_concentricSphericalHead
    {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) :
    ContinuousConstantEigenrelations (concentricSphericalHead hN R hR0 hRmono)
      (fun j r ↦ (R j)⁻¹ • r) := by
  let G := concentricSphericalHead hN R hR0 hRmono
  let n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun j r ↦ (R j)⁻¹ • r
  have hGG := isGaussGreenHeadGeometry_concentricSphericalHead hN R hR0 hRmono
  refine ⟨fun i j r hr ↦ ?_, fun i r hr ↦ ?_, fun i j hji r hr ↦ ?_, fun i j hij r hr ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hfd_zero : (fun y ↦ fderiv ℝ (doubleLayerBIO G n i (fun _ ↦ 1)) y (n i r)) =ᶠ[
          𝓝[G.compartment i] r] fun _ ↦ (0 : ℝ) := by
        have hsub : G.compartment i ⊆ ball 0 (R i) := fun y hy ↦ by
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
            have h0 := concentricSphericalHead_compartment_zero hN R hR0 hRmono
            rw [← hi_eq] at h0; rw [h0] at hy; exact hy
          · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
            have h' := concentricSphericalHead_compartment_of_pos hN R hR0 hRmono hpos
            rw [h'] at hy; exact hy.1
        refine Eventually.mono self_mem_nhdsWithin fun y hy ↦ ?_
        have hev_y : doubleLayerBIO G n i (fun _ ↦ 1) =ᶠ[𝓝 y] fun _ ↦ (-1 : ℝ) :=
          Eventually.mono (isOpen_ball.mem_nhds (hsub hy)) fun z hz ↦
            doubleLayerBIO_sphere_const_one_eq_ball hN R hR0 hRmono i z hz
        dsimp only
        rw [hev_y.fderiv_eq, show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (-1 : ℝ)) =
          Function.const _ (-1) from rfl, fderiv_const]; rfl
      have := G.nhdsWithin_compartment_neBot_of_mem_interface hr
      rw [hypersingularBIO_def]
      exact (tendsto_const_nhds.congr' hfd_zero.symm).limUnder_eq
    · have hmeas_n : AEStronglyMeasurable (n j) (μHE[2].restrict (G.interface j)) := by
        have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ (R j)⁻¹ • y) :=
          continuous_const_smul (R j)⁻¹
        exact hc.continuousOn.aestronglyMeasurable (G.isClosed_interface j).measurableSet
      have hmeas_one : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))
          (μHE[2].restrict (G.interface j)) := aestronglyMeasurable_const
      have hfin := isFiniteMeasure_interface_restrict hGG j
      have hs_ne : μHE[2] (G.interface j) ≠ ⊤ := by
        have hlt := hfin.measure_univ_lt_top
        rw [Measure.restrict_apply_univ] at hlt
        exact hlt.ne
      have hbd : IntegrableOn (fun r' ↦ ‖n j r'‖ * ‖(1 : ℝ)‖) (G.interface j) μHE[2] := by
        have h1 : ∀ r' ∈ G.interface j, ‖n j r'‖ * ‖(1 : ℝ)‖ = 1 := fun r' hr' ↦ by
          rw [norm_normal_eq_one_of_mem_interface hGG hr', norm_one, mul_one]
        exact (MeasureTheory.integrableOn_const hs_ne).congr_fun
          (fun r' hr' ↦ (h1 r' hr').symm) (G.isClosed_interface j).measurableSet
      rw [hypersingularBIO_eq_fderiv_of_ne G n hij hmeas_n hmeas_one hbd hr]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hr_in : r ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R j) := by
          rw [interface_concentricSphericalHead, mem_sphere_zero_iff_norm] at hr
          rw [mem_ball_zero_iff, hr]; exact hRmono hlt
        have hev_r : doubleLayerBIO G n j (fun _ ↦ 1) =ᶠ[𝓝 r] fun _ ↦ (-1 : ℝ) :=
          Eventually.mono (isOpen_ball.mem_nhds hr_in) fun z hz ↦
            doubleLayerBIO_sphere_const_one_eq_ball hN R hR0 hRmono j z hz
        rw [hev_r.fderiv_eq, show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (-1 : ℝ)) =
          Function.const _ (-1) from rfl, fderiv_const]; rfl
      · have hr_out : r ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R j))ᶜ := by
          rw [interface_concentricSphericalHead, mem_sphere_zero_iff_norm] at hr
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hr]; exact hRmono hgt
        have hev_r : doubleLayerBIO G n j (fun _ ↦ 1) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
          Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hr_out) fun z hz ↦
            doubleLayerBIO_sphere_const_one_eq_compl_closedBall hN R hR0 hRmono j z hz
        rw [hev_r.fderiv_eq, show (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) =
          Function.const _ 0 from rfl, fderiv_const]; rfl
  · rw [interface_concentricSphericalHead] at hr
    exact doubleLayerBIO_sphere_const_one_eq_self hN R hR0 hRmono i r hr
  · have hr_in : r ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R i) := by
      rw [interface_concentricSphericalHead, mem_sphere_zero_iff_norm] at hr
      rw [mem_ball_zero_iff, hr]; exact hRmono hji
    exact doubleLayerBIO_sphere_const_one_eq_ball hN R hR0 hRmono i r hr_in
  · have hr_out : r ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R i))ᶜ := by
      rw [interface_concentricSphericalHead, mem_sphere_zero_iff_norm] at hr
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hr]; exact hRmono hij
    exact doubleLayerBIO_sphere_const_one_eq_compl_closedBall hN R hR0 hRmono i r hr_out

/-- Constant-potential kernel instantiation for `canonicalThreeSphereHead` (brain/skull/scalp
three-sphere model with radii `8.7, 9.2, 10 cm` and `canonicalThreeSphereConductivities`). -/
theorem isContinuousSymmetricSystem_const_one_zero_canonicalThreeSphereHead :
    IsContinuousSymmetricSystem canonicalThreeSphereHead canonicalThreeSphereConductivities
      (fun i r ↦ (canonicalThreeSphereRadii i)⁻¹ • r) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun _ ↦ 0) := by
  rw [canonicalThreeSphereHead_def]
  exact isContinuousSymmetricSystem_const_one_zero _ _ _
    (continuousConstantEigenrelations_concentricSphericalHead (by decide)
      canonicalThreeSphereRadii canonicalThreeSphereRadii_pos strictMono_canonicalThreeSphereRadii)

/-- Unconditional producer theorem instantiating `GreenRepresentationTraces` for constant
potential `V = 1`, zero flux `p = 0`, and zero source `divJ = 0` on every concentric spherical
head model `concentricSphericalHead hN R hR0 hRmono` with insulating exterior (`σ_N = 0`). -/
theorem greenRepresentationTraces_concentricSphericalHead_const_one
    {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R)
    {σ : Fin (N + 1) → ℝ} (hσ : σ (Fin.last N) = 0) :
    GreenRepresentationTraces (concentricSphericalHead hN R hR0 hRmono) σ
      (fun j r ↦ (R j)⁻¹ • r) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
  have hRel := continuousConstantEigenrelations_concentricSphericalHead hN R hR0 hRmono
  have hpot0 : ∀ k : Fin N,
      compartmentPotential (concentricSphericalHead hN R hR0 hRmono) (fun _ ↦ (0 : ℝ)) k =
        0 := fun k ↦ by
    funext y; simp [compartmentPotential_def, compartmentSource_def]
  have hS0 : ∀ a : Fin N, ∀ r,
      singleLayerBIO (concentricSphericalHead hN R hR0 hRmono) a (fun _ ↦ 0) r = 0 := fun a r ↦
    singleLayerBIO_zero _ a r
  have hA0 : ∀ a b : Fin N, ∀ r,
      adjointDoubleLayerBIO (concentricSphericalHead hN R hR0 hRmono)
        (fun j r ↦ (R j)⁻¹ • r) a b (fun _ ↦ 0) r = 0 := fun a b r ↦
    adjointDoubleLayerBIO_zero _ _ a b r
  refine
    { interior_dirichlet := fun k r hr ↦ ?_
      outer_from_next_dirichlet := fun k hk r hr ↦ ?_
      interior_neumann := fun k r hr ↦ ?_
      outer_from_next_neumann := fun k hk r hr ↦ ?_
      outer_scalp_neumann := fun k hk ↦ ⟨fun _ _ ↦ rfl, by
        have hlast : k.succ = Fin.last N := Fin.ext (by simp; omega)
        rw [hlast, hσ]⟩ }
  · rw [hpot0 k]
    simp only [Pi.zero_apply, mul_zero, sub_zero, hS0 k r, hRel.doubleLayer_self_const_one k r hr]
    by_cases hk0 : 0 < k.1
    · rw [dite_eq_left hk0, dite_eq_left hk0, hS0 _ r,
        hRel.doubleLayer_outer_const_one ⟨k.1 - 1, by omega⟩ k (by dsimp; omega) r hr]
      ring
    · simp [dite_eq_right hk0]
  · rw [hpot0 ⟨k.1 + 1, hk⟩]; simp only [Pi.zero_apply, mul_zero, sub_zero, hS0 _ r,
      hRel.doubleLayer_self_const_one k r hr,
      hRel.doubleLayer_inner_const_one ⟨k.1 + 1, hk⟩ k (by dsimp; omega) r hr]
    ring
  · rw [hpot0 k, fderiv_zero]
    simp only [Pi.zero_apply, hA0 k k r, hRel.hypersingular_const_one k k r hr]
    by_cases hk0 : 0 < k.1
    · simp only [dite_eq_left hk0, hA0 k _ r, hRel.hypersingular_const_one k _ r hr]
      norm_num
    · simp [dite_eq_right hk0]
  · rw [hpot0 ⟨k.1 + 1, hk⟩, fderiv_zero]
    simp [hA0 k _ r, hRel.hypersingular_const_one k _ r hr]

/-- Joint non-vacuity witness bridging `IsEEGTransmissionSolution`, `GreenRepresentationTraces`,
and `IsContinuousSymmetricSystem` on `canonicalThreeSphereHead` for a smooth nontrivial cortical
source `divJ = (1/3) Δb` supported in $\Omega_1$ (`∃ r ∈ Ω₁, divJ r ≠ 0`) and potential
`V = 1 + b` (`Vtrace = 1`, `ptrace = 0`). -/
theorem exists_nontrivial_greenRepresentationTraces_canonicalThreeSphereHead :
    ∃ (n : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∃ r ∈ canonicalThreeSphereHead.compartment 0, divJ r ≠ 0) ∧
      (∀ i, ∀ r ∈ canonicalThreeSphereHead.interface i, V r = 1) ∧
      IsEEGTransmissionSolution canonicalThreeSphereHead canonicalThreeSphereConductivities
        n divJ V ∧
      GreenRepresentationTraces canonicalThreeSphereHead canonicalThreeSphereConductivities
        n (fun _ _ ↦ 1) (fun _ _ ↦ 0) divJ ∧
      IsContinuousSymmetricSystem canonicalThreeSphereHead canonicalThreeSphereConductivities
        n (fun _ _ ↦ 1) (fun _ _ ↦ 0) divJ := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    { rIn := 1 / 40, rOut := 1 / 20, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let bf : EuclideanSpace ℝ (Fin 3) → ℝ := b
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ 1 + bf r
  let divJ : EuclideanSpace ℝ (Fin 3) → ℝ := (1 / 3 : ℝ) • Δ bf
  let n : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i r ↦ (canonicalThreeSphereRadii i)⁻¹ • r
  have hVb : ContDiff ℝ ∞ bf := b.contDiff
  have hcomp0 : canonicalThreeSphereHead.compartment 0 = ball 0 (87 / 1000) := by
    rw [canonicalThreeSphereHead_def]
    change (concentricSphericalHead _ _ _ _).compartment ⟨0, by decide⟩ = _
    rw [concentricSphericalHead_compartment_zero, canonicalThreeSphereRadii_def]
    rfl
  have hsupp_sub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) ⊆
      canonicalThreeSphereHead.compartment 0 := fun x hx ↦ by
    rw [hcomp0, mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
  have htsupp_divJ : tsupport divJ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) :=
    closure_minimal (fun x hx ↦ b.tsupport_eq ▸ TauCeti.tsupport_laplacian_subset bf
      (subset_tsupport _ fun h0 ↦ hx (by simp [divJ, h0]))) isClosed_closedBall
  have hΔ_zero_of_gt : ∀ {r : EuclideanSpace ℝ (Fin 3)}, 1 / 20 < ‖r‖ → Δ bf r = 0 := fun hr ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hr.not_ge
      (mem_closedBall_zero_iff.mp (b.tsupport_eq ▸ TauCeti.tsupport_laplacian_subset bf hmem))
  have hb_zero_of_gt : ∀ {r : EuclideanSpace ℝ (Fin 3)}, 1 / 20 < ‖r‖ → bf r = 0 := fun hr ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hr.not_ge (mem_closedBall_zero_iff.mp (b.tsupport_eq ▸ hmem))
  have hdivJ_nt : ∃ r ∈ canonicalThreeSphereHead.compartment 0, divJ r ≠ 0 := by
    by_contra! hall
    have hΔzero : ∀ r : EuclideanSpace ℝ (Fin 3), Δ bf r = 0 := fun r ↦ by
      by_cases hr : r ∈ canonicalThreeSphereHead.compartment 0
      · have hd := hall r hr; simp only [divJ, Pi.smul_apply, smul_eq_mul] at hd; linarith
      · exact hΔ_zero_of_gt
          (lt_of_not_ge fun hle ↦ hr (hsupp_sub (mem_closedBall_zero_iff.mpr hle)))
    have hharm : HarmonicOnNhd bf univ := fun x _ ↦
      ⟨(hVb.of_le (by simp)).contDiffAt, Eventually.of_forall hΔzero⟩
    have hcocomp : Tendsto bf (cocompact _) (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.mono b.hasCompactSupport.isCompact.compl_mem_cocompact
        fun _ hx ↦ (image_eq_zero_of_notMem_tsupport hx).symm)
    have hb0 : bf 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    have h01 : (0 : ℝ) = 1 := by simpa [hharm.eq_zero_of_tendsto_cocompact hcocomp] using hb0.symm
    norm_num at h01
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.add hVb
  have hV_interface : ∀ i, ∀ r ∈ canonicalThreeSphereHead.interface i, V r = 1 := by
    intro i r hr; rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
    have hgt : 1 / 20 < ‖r‖ := by rw [hr]; fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
    simp [V, hb_zero_of_gt hgt]
  have hn_unit : ∀ i, ∀ r ∈ canonicalThreeSphereHead.interface i, ‖n i r‖ = 1 := by
    intro i r hr; rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
    have hRi := canonicalThreeSphereRadii_pos i
    simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos hRi, hr, inv_mul_cancel₀ hRi.ne']
  have hBVP : IsEEGTransmissionSolution canonicalThreeSphereHead
      canonicalThreeSphereConductivities n divJ V := by
    refine
      { unit_normal := hn_unit
        outward_normal := fun i r hr ↦ ?_
        contDiffAt_compartment := fun _ _ _ ↦ (hV_cd.of_le (by simp)).contDiffAt
        poisson_compartment := fun i r hr ↦ ?_
        potential_jump_zero := fun i r _ ↦
          HasInterfaceJumpAt.zero_of_continuousAt _ i hV_cd.continuous.continuousAt
        flux_jump_zero := fun i r hr ↦ ?_ }
    · rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
      have hRi := canonicalThreeSphereRadii_pos i
      have hR_gt : (1 / 1000 : ℝ) < canonicalThreeSphereRadii i := by
        fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with t ht
      have h1 : 0 < 1 - t * (canonicalThreeSphereRadii i)⁻¹ := by
        rw [← div_eq_mul_inv, sub_pos, div_lt_one hRi]; exact ht.2.trans hR_gt
      have h2 : 0 < 1 + t * (canonicalThreeSphereRadii i)⁻¹ := by
        have ht0 : 0 < t := ht.1
        have hinv : 0 < (canonicalThreeSphereRadii i)⁻¹ := inv_pos.mpr hRi
        linarith [mul_pos ht0 hinv]
      have hsub : ‖r - t • n i r‖ = canonicalThreeSphereRadii i - t := by
        dsimp only [n]
        rw [show r - t • ((canonicalThreeSphereRadii i)⁻¹ • r) =
            (1 - t * (canonicalThreeSphereRadii i)⁻¹) • r by simp [sub_smul, smul_smul],
          norm_smul, Real.norm_of_nonneg h1.le, hr, sub_mul, one_mul, mul_assoc,
          inv_mul_cancel₀ hRi.ne', mul_one]
      have hadd : ‖r + t • n i r‖ = canonicalThreeSphereRadii i + t := by
        dsimp only [n]
        rw [show r + t • ((canonicalThreeSphereRadii i)⁻¹ • r) =
            (1 + t * (canonicalThreeSphereRadii i)⁻¹) • r by simp [add_smul, smul_smul],
          norm_smul, Real.norm_of_nonneg h2.le, hr, add_mul, one_mul, mul_assoc,
          inv_mul_cancel₀ hRi.ne', mul_one]
      rw [canonicalThreeSphereHead_def, mem_concentricSphericalHead_compartment_iff,
        mem_concentricSphericalHead_extendedCompartment_succ_iff, hsub, hadd]
      fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have hΔV : Δ V r = Δ bf r := by
        rw [show V = (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) + bf from rfl,
          (contDiffAt_const (c := (1 : ℝ))).laplacian_add (hVb.of_le (by simp)).contDiffAt,
          InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add]
      rw [smul_eq_mul, hΔV]
      fin_cases i
      · change canonicalThreeSphereConductivities (0 : Fin 3).castSucc * Δ bf r = divJ r
        rw [show canonicalThreeSphereConductivities (0 : Fin 3).castSucc = 1 / 3 by
          norm_num [canonicalThreeSphereConductivities_def]]; rfl
      all_goals
        rw [canonicalThreeSphereHead_def, mem_concentricSphericalHead_compartment_iff] at hr
        norm_num [canonicalThreeSphereRadii_def] at hr
        simp [divJ, hΔ_zero_of_gt (by linarith [hr.1] : 1 / 20 < ‖r‖)]
    · rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
      have hRgt : 1 / 20 < ‖r‖ := by
        rw [hr]; fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      let U : Set (EuclideanSpace ℝ (Fin 3)) := {y | (1 / 20 : ℝ) < ‖y‖}
      have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
      have hfderiv_zero : (fun y ↦ piecewiseConductivity canonicalThreeSphereHead
          canonicalThreeSphereConductivities y * fderiv ℝ V y (n i r)) =ᶠ[𝓝 r] 0 := by
        filter_upwards [hU.mem_nhds hRgt] with y hy
        have hev_y : V =ᶠ[𝓝 y] Function.const _ (1 : ℝ) :=
          Eventually.mono (hU.mem_nhds hy) fun z hz ↦ by simp [V, hb_zero_of_gt hz]
        rw [Filter.EventuallyEq.fderiv_eq hev_y, fderiv_const]; simp
      rw [hasInterfaceJumpAt_def]
      exact ⟨0, 0, tendsto_const_nhds.congr' (hfderiv_zero.filter_mono nhdsWithin_le_nhds).symm,
        tendsto_const_nhds.congr' (hfderiv_zero.filter_mono nhdsWithin_le_nhds).symm,
        (sub_self _).symm⟩
  have hcomp_src0 : compartmentSource canonicalThreeSphereHead divJ 0 = divJ := by
    ext r; by_cases hr : r ∈ canonicalThreeSphereHead.compartment 0
    · simp [hr]
    · rw [compartmentSource_of_notMem _ _ hr]
      exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hsupp_sub (htsupp_divJ hm))).symm
  have hcomp_pot0 : compartmentPotential canonicalThreeSphereHead divJ 0 = (1 / 3 : ℝ) • bf := by
    rw [compartmentPotential_eq_newtonianPotential3D, hcomp_src0]
    have hVb2 : ContDiff ℝ 2 bf := hVb.of_le (by simp)
    have hdivJ_cd : ContDiff ℝ 2 divJ :=
      ((hVb.laplacian (by simp : (2 : ℕ∞) + 2 ≤ (∞ : ℕ∞ω))).const_smul (1 / 3 : ℝ))
    have hdivJ_supp : HasCompactSupport divJ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 20))
        (subset_closure.trans htsupp_divJ)
    have hw_eq : newtonianPotential3D divJ - (1 / 3 : ℝ) • bf = 0 := by
      refine HarmonicOnNhd.eq_zero_of_tendsto_cocompact (fun x _ ↦ ?_) ?_
      · have hnp := contDiff_newtonianPotential3D hdivJ_cd hdivJ_supp
        have hsb : ContDiff ℝ 2 ((1 / 3 : ℝ) • bf) := hVb2.const_smul (1 / 3 : ℝ)
        refine ⟨(hnp.sub hsb).contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
        change Δ (newtonianPotential3D divJ - (1 / 3 : ℝ) • bf) y = 0
        rw [hnp.contDiffAt.laplacian_sub hsb.contDiffAt,
          laplacian_newtonianPotential3D hdivJ_cd hdivJ_supp,
          laplacian_smul (1 / 3 : ℝ) hVb2.contDiffAt]
        change (1 / 3 : ℝ) * Δ bf y - (1 / 3 : ℝ) * Δ bf y = 0; ring
      · have h1 := tendsto_newtonianPotential3D_cocompact hdivJ_supp
        have h2 : Tendsto (fun x ↦ (1 / 3 : ℝ) • bf x) (cocompact _) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).smul
            (tendsto_const_nhds.congr' (Eventually.mono
              b.hasCompactSupport.isCompact.compl_mem_cocompact
              fun _ hx ↦ (image_eq_zero_of_notMem_tsupport hx).symm))
        change Tendsto (fun x ↦ newtonianPotential3D divJ x - (1 / 3 : ℝ) • bf x) (cocompact _)
          (𝓝 0)
        simpa only [sub_zero] using h1.sub h2
    exact sub_eq_zero.mp hw_eq
  have hcomp_src_pos : ∀ k : Fin 3, k ≠ 0 →
      compartmentSource canonicalThreeSphereHead divJ k = 0 := by
    intro k hk; ext r; by_cases hr : r ∈ canonicalThreeSphereHead.compartment k
    · have hdisj := canonicalThreeSphereHead.pairwise_disjoint_compartment hk.symm
      have hr0 : r ∉ canonicalThreeSphereHead.compartment 0 := Set.disjoint_right.mp hdisj hr
      rw [compartmentSource_of_mem _ _ hr]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hr0 (hsupp_sub (htsupp_divJ hm))
    · simp [hr]
  have hpot_vanish : ∀ (k : Fin 3) (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)),
      r ∈ canonicalThreeSphereHead.interface i →
      compartmentPotential canonicalThreeSphereHead divJ k r = 0 ∧
        fderiv ℝ (compartmentPotential canonicalThreeSphereHead divJ k) r (n i r) = 0 := by
    intro k i r hr
    by_cases hk : k = 0
    · subst hk
      rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
      have hRgt : 1 / 20 < ‖r‖ := by
        rw [hr]; fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      let U : Set (EuclideanSpace ℝ (Fin 3)) := {y | (1 / 20 : ℝ) < ‖y‖}
      have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
      have hev : compartmentPotential canonicalThreeSphereHead divJ 0 =ᶠ[𝓝 r] 0 :=
        Eventually.mono (hU.mem_nhds hRgt) fun y hy ↦ by
          rw [hcomp_pot0, Pi.smul_apply, smul_eq_mul, hb_zero_of_gt hy, mul_zero]; rfl
      exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq, fderiv_zero]; rfl⟩
    · have hp0 : compartmentPotential canonicalThreeSphereHead divJ k = 0 := by
        rw [compartmentPotential_eq_newtonianPotential3D, hcomp_src_pos k hk]
        ext y; simp [newtonianPotential3D_def]
      simp [hp0]
  have hTr0 := greenRepresentationTraces_concentricSphericalHead_const_one (by decide)
    canonicalThreeSphereRadii canonicalThreeSphereRadii_pos strictMono_canonicalThreeSphereRadii
    (σ := canonicalThreeSphereConductivities) (by norm_num [canonicalThreeSphereConductivities_def])
  rw [← canonicalThreeSphereHead_def] at hTr0
  have hTr : GreenRepresentationTraces canonicalThreeSphereHead canonicalThreeSphereConductivities
      n (fun _ _ ↦ 1) (fun _ _ ↦ 0) divJ :=
    { interior_dirichlet := fun k r hr ↦ by
        have h1 := hTr0.interior_dirichlet k r hr
        have h0k := (hpot_vanish k k r hr).1
        have hzero : compartmentPotential canonicalThreeSphereHead (fun _ ↦ (0 : ℝ)) k r = 0 := by
          simp [compartmentPotential_def]
        simpa only [hzero, h0k, mul_zero, sub_zero] using h1
      outer_from_next_dirichlet := fun k hk r hr ↦ by
        have h1 := hTr0.outer_from_next_dirichlet k hk r hr
        have h0k := (hpot_vanish ⟨k.1 + 1, hk⟩ k r hr).1
        have hzero : compartmentPotential canonicalThreeSphereHead (fun _ ↦ (0 : ℝ))
            ⟨k.1 + 1, hk⟩ r = 0 := by simp [compartmentPotential_def]
        simpa only [hzero, h0k, mul_zero, sub_zero] using h1
      interior_neumann := fun k r hr ↦ by
        have h1 := hTr0.interior_neumann k r hr
        have h0k := (hpot_vanish k k r hr).2
        have hp0 : compartmentPotential canonicalThreeSphereHead (fun _ ↦ (0 : ℝ)) k = 0 := by
          ext y; simp [compartmentPotential_def]
        simpa [hp0, h0k] using h1
      outer_from_next_neumann := fun k hk r hr ↦ by
        have h1 := hTr0.outer_from_next_neumann k hk r hr
        have h0k := (hpot_vanish ⟨k.1 + 1, hk⟩ k r hr).2
        have hp0 : compartmentPotential canonicalThreeSphereHead (fun _ ↦ (0 : ℝ))
            ⟨k.1 + 1, hk⟩ = 0 := by ext y; simp [compartmentPotential_def]
        simpa [hp0, h0k] using h1
      outer_scalp_neumann := hTr0.outer_scalp_neumann }
  exact ⟨n, divJ, V, hdivJ_nt, hV_interface, hBVP, hTr,
    isContinuousSymmetricSystem_of_greenTraces _ _ _ hTr⟩

end ConstantEigenrelations

end Papers.arxiv_2211_01967

end
