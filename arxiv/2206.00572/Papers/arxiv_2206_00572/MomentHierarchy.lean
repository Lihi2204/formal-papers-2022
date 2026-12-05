module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.GaussianMomentClosure
public import PaperLib.Analysis.KineticTransport.GaussianMoments
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
public import Papers.arxiv_2206_00572.Transport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Directional Moment Hierarchy and Hyperbolic DVD-EQMOM Closure

This module formalizes Section 4.2 (`subsec:dvd_eqmom`, Eqs. `eq:def_mom`–`eq:dvdm_eqmom`, and
Theorem 4.2) from Qian Huang, Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of
BGK-type with minimum entropy: I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* **Directional velocity moments and hierarchy (`eq:def_mom`, `eq:dvdm_mom_macdef`,
  `eq:dvdm_mom`)**: `dvdmDirMoment`, `dvdmMomMacroVec`, `dvdmMomMacroVec_eq_dvdmMacroVec`,
  equilibrium moment formula `dvdmExpEquil_dirMoment`, and the moment transport identity
  `dvdmBgk_moment_evolution`.
* **Gaussian-EQMOM closure and block-diagonal flux (`eq:eqmom_assump`–`eq:dvdm_eqmom`)**:
  `dvdmEqmomDirAnsatz`, moment matching `dvdmDirMoment_dvdmEqmomDirAnsatz`, local-inverse closure
  relation `dvdmEqmom_closure_derivative`, closed quasilinear moment PDE `dvdmEqmom_closed_pde`,
  directional flux matrices `dvdmEqmomFluxDir`, and linear combination `dvdmEqmomCombinedFlux`
  (`dvdmEqmomCombinedFlux_eq_blockDiagonal'`).
* **Hyperbolicity (Theorem 4.2)**: `isDiagonalizable_dvdmEqmomFluxDir`,
  `isDiagonalizable_dvdmEqmomCombinedFlux`, and strict spectral monotonicity on every nonzero
  directional block (`dvdmEqmomCombinedFlux_block_strictMono_eigenvalues`).
* **Two-dimensional non-degenerate witnesses**: `dvdmEqmom_hyperbolic_witness_2d` (`n = 1`) and
  `dvdmEqmom_hyperbolic_witness_fin_two` (`n = 2` distinct nodes exercising `Function.Injective v`).
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

/-! ## Directional Velocity Moments and Hierarchy (`eq:def_mom`–`eq:dvdm_mom`) -/

/-- The `k`-th directional velocity moment `M_{m,k} = ∫_ℝ ξ^k f_m(ξ) dξ` (Eq. `eq:def_mom`). -/
noncomputable def dvdmDirMoment {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) (k : ℕ) : ℝ :=
  ∫ ξ : ℝ, ξ ^ k * f m ξ

/-- Functional definition of `dvdmDirMoment`. -/
theorem dvdmDirMoment_def {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) :
    dvdmDirMoment f m = fun k : ℕ ↦ ∫ ξ : ℝ, ξ ^ k * f m ξ := by rfl

/-- Evaluation of `dvdmDirMoment`. -/
@[simp, grind =]
theorem dvdmDirMoment_apply {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) (k : ℕ) :
    dvdmDirMoment f m k = ∫ ξ : ℝ, ξ ^ k * f m ξ := by rfl

/-- Zeroth directional velocity moment `M_{m,0} = ∫ f_m(ξ) dξ`. -/
theorem dvdmDirMoment_zero {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) :
    dvdmDirMoment f m 0 = ∫ ξ : ℝ, f m ξ := by simp

/-- First directional velocity moment `M_{m,1} = ∫ ξ f_m(ξ) dξ`. -/
theorem dvdmDirMoment_one {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) :
    dvdmDirMoment f m 1 = ∫ ξ : ℝ, ξ * f m ξ := by simp

/-- Second directional velocity moment `M_{m,2} = ∫ ξ² f_m(ξ) dξ`. -/
theorem dvdmDirMoment_two {N : ℕ} (f : Fin N → ℝ → ℝ) (m : Fin N) :
    dvdmDirMoment f m 2 = ∫ ξ : ℝ, ξ ^ 2 * f m ξ := by rfl

/-- Macroscopic conservative vector `(ρ, ρ U, ρ E)` expressed in terms of directional moments
`(M_{m,0}, M_{m,1}, M_{m,2})` (Eq. `eq:dvdm_mom_macdef`). -/
noncomputable def dvdmMomMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f : Fin N → ℝ → ℝ) : EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack (∑ m : Fin N, dvdmDirMoment f m 0)
    (∑ m : Fin N, dvdmDirMoment f m 1 • l m)
    (∑ m : Fin N, dvdmDirMoment f m 2 / 2)

/-- Definitional expansion of `dvdmMomMacroVec`. -/
theorem dvdmMomMacroVec_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f : Fin N → ℝ → ℝ) :
    dvdmMomMacroVec l f =
      dvdmPack (∑ m : Fin N, dvdmDirMoment f m 0)
        (∑ m : Fin N, dvdmDirMoment f m 1 • l m)
        (∑ m : Fin N, dvdmDirMoment f m 2 / 2) := by rfl

/-- Equivalence between `dvdmMomMacroVec` (`eq:dvdm_mom_macdef`) and `dvdmMacroVec`
(`eq:macpara_dvdm`). -/
theorem dvdmMomMacroVec_eq_dvdmMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {f : Fin N → ℝ → ℝ} (hf : ∀ m : Fin N, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) :
    dvdmMomMacroVec l f = dvdmMacroVec l f := by
  rw [dvdmMomMacroVec_def]
  refine dvdm_ext ?_ ?_ ?_
  · rw [dvdmHead_dvdmPack, dvdmHead_dvdmMacroVec l hf, dvdmBracket_apply]
    exact Finset.sum_congr rfl fun m _ ↦ dvdmDirMoment_zero f m
  · rw [dvdmMid_dvdmPack, dvdmMid_dvdmMacroVec l hf]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [dvdmDirMoment_one f m]
  · rw [dvdmLast_dvdmPack, dvdmLast_dvdmMacroVec l hf]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq : (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f m ξ) = fun ξ ↦ (ξ ^ 2 * f m ξ) / 2 :=
      funext fun _ ↦ by ring
    rw [dvdmDirMoment_two f m, heq, integral_div]

/-- Exact `k`-th directional moment of the DVDM exponential equilibrium `dvdmExpEquil l α`:
`M_{m,k}(E) = ρ_m Δ_k(u_m, σ²)`. -/
theorem dvdmExpEquil_dirMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) (k : ℕ) :
    dvdmDirMoment (dvdmExpEquil l α) m k =
      dvdmDirDensity l α m *
        KineticTransport.gaussianMoment k (dvdmDirVel l α m) (dvdmSigmaSq α) := by
  rw [dvdmDirMoment_apply]
  have heq : (fun ξ : ℝ ↦ ξ ^ k * dvdmExpEquil l α m ξ) =
      fun ξ : ℝ ↦
        dvdmDirDensity l α m *
          (ξ ^ k * gaussianPDFReal (dvdmDirVel l α m) (Real.toNNReal (dvdmSigmaSq α)) ξ) := by
    ext ξ
    rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ]
    ring
  rw [heq, integral_const_mul,
    KineticTransport.integral_pow_mul_gaussianPDFReal (dvdmDirVel l α m) (dvdmSigmaSq_pos hα) k]

/-- **Moment evolution hierarchy (Eq. `eq:dvdm_mom`)**:
any `IsDvdmBgkSolution` satisfies
`∂_t M_{m,k} + l_m · ∇_x M_{m,k+1} = (1 / τ) * (ρ_m Δ_k(u_m, σ²) - M_{m,k})`
under standard dominated-derivative regularity and moment-integrability hypotheses. -/
theorem dvdmBgk_moment_evolution {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin Dx)) (m : Fin N) (k : ℕ)
    (hf_int : Integrable (fun ξ : ℝ ↦ ξ ^ k * f m t x ξ))
    (hf_flux_int : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * f m t x ξ))
    {st : Set ℝ} (hst : st ∈ 𝓝 t)
    (ht_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun ξ : ℝ ↦ ξ ^ k * f m s x ξ) volume)
    (ht_deriv_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ξ ^ k * deriv (fun s ↦ f m s x ξ) t) volume)
    (ht_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ st, ‖ξ ^ k * deriv (fun r ↦ f m r x ξ) s‖ ≤ bound ξ)
    (ht_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ st, DifferentiableAt ℝ (fun r ↦ f m r x ξ) s)
    {sx : Set (EuclideanSpace ℝ (Fin Dx))} (hsx : sx ∈ 𝓝 x)
    (hx_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ξ : ℝ ↦ ξ ^ (k + 1) * f m t y ξ) volume)
    (hx_deriv_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ξ ^ (k + 1) • fderiv ℝ (fun y ↦ f m t y ξ) x) volume)
    (hx_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        ‖ξ ^ (k + 1) • fderiv ℝ (fun z ↦ f m t z ξ) y‖ ≤ bound ξ)
    (hx_diff : ∀ᵐ ξ ∂volume, ∀ y ∈ sx, DifferentiableAt ℝ (fun z ↦ f m t z ξ) y) :
    deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s x ξ') m k) t +
        fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (k + 1)) x
          (dvdmSpatialProj hDx (l m)) =
      (1 / τ) *
        (dvdmDirDensity l (α t x) m *
            KineticTransport.gaussianMoment k (dvdmDirVel l (α t x) m) (dvdmSigmaSq (α t x)) -
          dvdmDirMoment (fun m' ξ' ↦ f m' t x ξ') m k) := by
  obtain ⟨bt, hbt_int, hbt_le⟩ := ht_bound
  have ht_comm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hst ht_meas hf_int
    ht_deriv_meas hbt_le hbt_int
    (ht_diff.mono fun ξ hξ s hs ↦ (hξ s hs).hasDerivAt.const_mul (ξ ^ k))
  have ht_int : Integrable (fun ξ : ℝ ↦ ξ ^ k * deriv (fun s ↦ f m s x ξ) t) := ht_comm.1
  have ht_deriv : HasDerivAt (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s x ξ') m k)
      (∫ ξ : ℝ, ξ ^ k * deriv (fun s ↦ f m s x ξ) t) t := ht_comm.2
  obtain ⟨bx, hbx_int, hbx_le⟩ := hx_bound
  let G' : EuclideanSpace ℝ (Fin Dx) → ℝ → EuclideanSpace ℝ (Fin Dx) →L[ℝ] ℝ :=
    fun y ξ ↦ ξ ^ (k + 1) • fderiv ℝ (fun z ↦ f m t z ξ) y
  have hx_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) hsx hx_meas hf_flux_int
    hx_deriv_meas hbx_le hbx_int
    (hx_diff.mono fun ξ hξ y hy ↦ (hξ y hy).hasFDerivAt.const_mul (ξ ^ (k + 1)))
  have hG'_int : Integrable (G' x) := by
    refine hbx_int.mono' hx_deriv_meas ?_
    filter_upwards [hbx_le] with ξ hξ
    exact hξ x (mem_of_mem_nhds hsx)
  let v : EuclideanSpace ℝ (Fin Dx) := dvdmSpatialProj hDx (l m)
  let e_v : (EuclideanSpace ℝ (Fin Dx) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ v
  have hx_int :
      Integrable (fun ξ : ℝ ↦ ξ ^ k * fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • v)) := by
    refine (e_v.integrable_comp hG'_int).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change (ξ ^ (k + 1) • fderiv ℝ (fun y ↦ f m t y ξ) x) v = _
    dsimp only
    rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul, pow_succ]
    ring
  have hx_eval :
      fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (k + 1)) x v =
        ∫ ξ : ℝ, ξ ^ k * fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • v) := by
    change e_v (fderiv ℝ (fun y ↦ ∫ ξ : ℝ, ξ ^ (k + 1) * f m t y ξ) x) = _
    rw [hx_fderiv.fderiv, ← e_v.integral_comp_comm hG'_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change (ξ ^ (k + 1) • fderiv ℝ (fun y ↦ f m t y ξ) x) v = _
    dsimp only
    rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul, pow_succ]
    ring
  have hE_int : Integrable (fun ξ : ℝ ↦ ξ ^ k * dvdmExpEquil l (α t x) m ξ) :=
    integrable_pow_mul_dvdmExpEquil l (hsol.mem_domain ht x) m k
  have h_pde_pow :
      (fun ξ : ℝ ↦
          ξ ^ k * deriv (fun s ↦ f m s x ξ) t +
            ξ ^ k * fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • dvdmSpatialProj hDx (l m))) =
        fun ξ : ℝ ↦
          (1 / τ) * (ξ ^ k * dvdmExpEquil l (α t x) m ξ - ξ ^ k * f m t x ξ) := by
    ext ξ
    rw [← mul_add, hsol.pde ht x ξ m]
    ring
  rw [ht_deriv.deriv, hx_eval, ← integral_add ht_int hx_int, h_pde_pow,
    integral_const_mul, integral_sub hE_int hf_int,
    ← dvdmDirMoment_apply (dvdmExpEquil l (α t x)) m k,
    dvdmExpEquil_dirMoment l (hsol.mem_domain ht x) m k,
    ← dvdmDirMoment_apply (fun m' ξ' ↦ f m' t x ξ') m k]

/-! ## DVD-EQMOM Closure and Block-Diagonal Flux Matrices (`eq:eqmom_assump`–`eq:dvdm_eqmom`) -/

/-- Directional multi-Gaussian EQMOM ansatz (`eq:eqmom_assump`):
`f_m(ξ) = ∑_{α=1}^{n_m} w_{m,α} g_{v_{m,α}, ϑ_m}(ξ)`. -/
noncomputable def dvdmEqmomDirAnsatz {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) (ϑ : Fin N → ℝ) (m : Fin N) (ξ : ℝ) : ℝ :=
  KineticTransport.gaussianEqmomDensity (w m) (v m) (ϑ m) ξ

/-- Unapplied functional definition of `dvdmEqmomDirAnsatz`. -/
theorem dvdmEqmomDirAnsatz_def {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) (ϑ : Fin N → ℝ) (m : Fin N) :
    dvdmEqmomDirAnsatz w v ϑ m =
      fun ξ ↦ KineticTransport.gaussianEqmomDensity (w m) (v m) (ϑ m) ξ := by rfl

/-- Pointwise evaluation of `dvdmEqmomDirAnsatz`. -/
theorem dvdmEqmomDirAnsatz_apply {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) (ϑ : Fin N → ℝ) (m : Fin N) (ξ : ℝ) :
    dvdmEqmomDirAnsatz w v ϑ m ξ =
      KineticTransport.gaussianEqmomDensity (w m) (v m) (ϑ m) ξ := by rfl

/-- Integrability of `ξ ↦ ξ ^ k * dvdmEqmomDirAnsatz w v ϑ m ξ`. -/
theorem integrable_pow_mul_dvdmEqmomDirAnsatz {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) (ϑ : Fin N → ℝ) (m : Fin N) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ k * dvdmEqmomDirAnsatz w v ϑ m ξ) := by
  have heq : (fun ξ : ℝ ↦ ξ ^ k * dvdmEqmomDirAnsatz w v ϑ m ξ) =
      fun ξ : ℝ ↦ ξ ^ k * KineticTransport.gaussianEqmomDensity (w m) (v m) (ϑ m) ξ := by
    ext ξ; rw [dvdmEqmomDirAnsatz_apply]
  rw [heq]
  exact KineticTransport.integrable_pow_mul_gaussianEqmomDensity (w m) (v m) (ϑ m) k

/-- Exact `k`-th directional moment of the Gaussian-EQMOM ansatz (`eq:eqmom_inv` and
`eq:eqmom_reconstruct`): `M_{m,k} = ∑ α, w_{m,α} Δ_k(v_{m,α}, ϑ_m)`. -/
theorem dvdmDirMoment_dvdmEqmomDirAnsatz {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) {ϑ : Fin N → ℝ} {m : Fin N} (hϑ : 0 < ϑ m) (k : ℕ) :
    dvdmDirMoment (dvdmEqmomDirAnsatz w v ϑ) m k =
      ∑ α : Fin (n m), w m α * KineticTransport.gaussianMoment k (v m α) (ϑ m) := by
  rw [dvdmDirMoment_apply]
  have heq : (fun ξ : ℝ ↦ ξ ^ k * dvdmEqmomDirAnsatz w v ϑ m ξ) =
      fun ξ : ℝ ↦ ξ ^ k * KineticTransport.gaussianEqmomDensity (w m) (v m) (ϑ m) ξ := by
    ext ξ; rw [dvdmEqmomDirAnsatz_apply]
  rw [heq, KineticTransport.integral_pow_mul_gaussianEqmomDensity (w m) (v m) hϑ k]

/-- The first `2 * n m + 1` directional moments of `dvdmEqmomDirAnsatz` equal
`KineticTransport.gaussianEqmomMap (n m) (w m, v m, ϑ m)` (`eq:eqmom_inv`). -/
theorem dvdmEqmom_momentVector_eq_map {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) {ϑ : Fin N → ℝ} {m : Fin N} (hϑ : 0 < ϑ m) :
    (fun k : Fin (2 * n m + 1) ↦ dvdmDirMoment (dvdmEqmomDirAnsatz w v ϑ) m k.1) =
      KineticTransport.gaussianEqmomMap (n m) (w m, v m, ϑ m) := by
  ext k
  rw [dvdmDirMoment_dvdmEqmomDirAnsatz w v hϑ k.1, KineticTransport.gaussianEqmomMap_apply]

/-- The reconstructed next moment `M̄_{m, 2 n_m + 1}` of `dvdmEqmomDirAnsatz` equals
`KineticTransport.gaussianEqmomNextMoment (n m) (w m) (v m) (ϑ m)` (`eq:eqmom_reconstruct`). -/
theorem dvdmEqmom_nextMoment_eq {N : ℕ} {n : Fin N → ℕ}
    (w v : ∀ m : Fin N, Fin (n m) → ℝ) {ϑ : Fin N → ℝ} {m : Fin N} (hϑ : 0 < ϑ m) :
    dvdmDirMoment (dvdmEqmomDirAnsatz w v ϑ) m (2 * n m + 1) =
      KineticTransport.gaussianEqmomNextMoment (n m) (w m) (v m) (ϑ m) := by
  rw [dvdmDirMoment_dvdmEqmomDirAnsatz w v hϑ (2 * n m + 1),
    KineticTransport.gaussianEqmomNextMoment_def]

/-- Inverse-function closure derivative for direction `m` (`eq:A_M`): under
`IsGaussianEqmomParam (w m) (v m) (ϑ m)`, `gaussianEqmomClosureCoeff (w m) (v m) (ϑ m)` gives the
partial derivatives `∂M̄_{m, 2 n_m + 1} / ∂M_{m, k}` of the reconstructed moment with respect to
`(M_{m,0}, …, M_{m,2 n_m})`. -/
theorem dvdmEqmom_closure_derivative {N : ℕ} {n : Fin N → ℕ}
    {w v : ∀ m : Fin N, Fin (n m) → ℝ} {ϑ : Fin N → ℝ} {m : Fin N}
    (hm : KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m)) :
    ∃ e : OpenPartialHomeomorph
        ((Fin (n m) → ℝ) × (Fin (n m) → ℝ) × ℝ) (Fin (2 * n m + 1) → ℝ),
      (e : (Fin (n m) → ℝ) × (Fin (n m) → ℝ) × ℝ → Fin (2 * n m + 1) → ℝ) =
          KineticTransport.gaussianEqmomMap (n m) ∧
        (w m, v m, ϑ m) ∈ e.source ∧
        KineticTransport.gaussianEqmomMap (n m) (w m, v m, ϑ m) ∈ e.target ∧
        e.symm (KineticTransport.gaussianEqmomMap (n m) (w m, v m, ϑ m)) = (w m, v m, ϑ m) ∧
        HasStrictFDerivAt
          (fun mom ↦ KineticTransport.gaussianEqmomNextMoment (n m)
            (e.symm mom).1 (e.symm mom).2.1 (e.symm mom).2.2)
          (∑ j : Fin (2 * n m + 1),
            KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m) j •
              ContinuousLinearMap.proj (R := ℝ) j)
          (KineticTransport.gaussianEqmomMap (n m) (w m, v m, ϑ m)) := by
  obtain ⟨e, he_coe, hsrc, htgt, hinv, _, hderiv⟩ :=
    KineticTransport.exists_localInverse_gaussianEqmomClosure hm
  exact ⟨e, he_coe, hsrc, htgt, hinv, hderiv⟩

/-- Global block-diagonal spatial flux matrix `A^{(i)}` in coordinate direction `i : Fin Dx`
(`L701`): `diag((l_0)_i A_0, …, (l_{N-1})_i A_{N-1})`. -/
noncomputable def dvdmEqmomFluxDir {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (i : Fin Dx) :
    Matrix (Σ m : Fin N, Fin (2 * n m + 1)) (Σ m : Fin N, Fin (2 * n m + 1)) ℝ :=
  Matrix.blockDiagonal'
    (fun m : Fin N ↦ l m (Fin.castLE hDx i) • KineticTransport.gaussianEqmomFluxMatrix (a m))

/-- Definitional expansion of `dvdmEqmomFluxDir`. -/
theorem dvdmEqmomFluxDir_def {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (i : Fin Dx) :
    dvdmEqmomFluxDir l hDx a i =
      Matrix.blockDiagonal'
        (fun m : Fin N ↦
          l m (Fin.castLE hDx i) • KineticTransport.gaussianEqmomFluxMatrix (a m)) := by rfl

/-- Action of `dvdmEqmomFluxDir l hDx a i` on non-final moment rows `k.castSucc` inside block
`m`: shifts upward by one moment order scaled by `(l_m)_i`. -/
theorem dvdmEqmomFluxDir_mulVec_castSucc {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (i : Fin Dx)
    (z : (Σ m : Fin N, Fin (2 * n m + 1)) → ℝ) (m : Fin N) (k : Fin (2 * n m)) :
    (dvdmEqmomFluxDir l hDx a i *ᵥ z) ⟨m, k.castSucc⟩ =
      l m (Fin.castLE hDx i) * z ⟨m, k.succ⟩ := by
  rw [dvdmEqmomFluxDir_def, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Finset.sum_eq_single m]
  · simp_rw [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul,
      KineticTransport.gaussianEqmomFluxMatrix_castSucc_apply]
    rw [Finset.sum_eq_single k.succ]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exact absurd (Finset.mem_univ k.succ) hk
  · intro m' _ hm'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hm'.symm, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Action of `dvdmEqmomFluxDir l hDx a i` on the final moment row `Fin.last (2 * n m)` inside
block `m`: computes the closed flux dot product `a_m ⬝ᵥ z_m` scaled by `(l_m)_i`. -/
theorem dvdmEqmomFluxDir_mulVec_last {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (i : Fin Dx)
    (z : (Σ m : Fin N, Fin (2 * n m + 1)) → ℝ) (m : Fin N) :
    (dvdmEqmomFluxDir l hDx a i *ᵥ z) ⟨m, Fin.last (2 * n m)⟩ =
      l m (Fin.castLE hDx i) * (a m ⬝ᵥ fun j ↦ z ⟨m, j⟩) := by
  rw [dvdmEqmomFluxDir_def, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Finset.sum_eq_single m]
  · simp_rw [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul,
      KineticTransport.gaussianEqmomFluxMatrix_last_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro m' _ hm'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hm'.symm, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Linear combination `∑_{i=0}^{Dx-1} y_i A^{(i)}` of the DVD-EQMOM spatial flux matrices along
`y : Fin Dx → ℝ` (`L711`). -/
noncomputable def dvdmEqmomCombinedFlux {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (y : Fin Dx → ℝ) :
    Matrix (Σ m : Fin N, Fin (2 * n m + 1)) (Σ m : Fin N, Fin (2 * n m + 1)) ℝ :=
  ∑ i : Fin Dx, y i • dvdmEqmomFluxDir l hDx a i

/-- Definitional expansion of `dvdmEqmomCombinedFlux`. -/
theorem dvdmEqmomCombinedFlux_def {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (y : Fin Dx → ℝ) :
    dvdmEqmomCombinedFlux l hDx a y =
      ∑ i : Fin Dx, y i • dvdmEqmomFluxDir l hDx a i := by rfl

/-- Block-diagonal form of the combined flux matrix `∑ i, y_i A^{(i)}`:
each `m`-th block equals `(∑ i, y_i (l_m)_i) • A_m`. -/
theorem dvdmEqmomCombinedFlux_eq_blockDiagonal' {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (y : Fin Dx → ℝ) :
    dvdmEqmomCombinedFlux l hDx a y =
      Matrix.blockDiagonal'
        (fun m : Fin N ↦
          (∑ i : Fin Dx, y i * l m (Fin.castLE hDx i)) •
            KineticTransport.gaussianEqmomFluxMatrix (a m)) := by
  rw [dvdmEqmomCombinedFlux_def]
  have hsmul : ∀ i : Fin Dx,
      y i • dvdmEqmomFluxDir l hDx a i =
        Matrix.blockDiagonal'AddMonoidHom
          (fun m : Fin N ↦ Fin (2 * n m + 1)) (fun m : Fin N ↦ Fin (2 * n m + 1)) ℝ
          (fun m : Fin N ↦
            (y i * l m (Fin.castLE hDx i)) • KineticTransport.gaussianEqmomFluxMatrix (a m)) := by
    intro i
    rw [dvdmEqmomFluxDir_def, ← Matrix.blockDiagonal'_smul]
    simp only [Matrix.blockDiagonal'AddMonoidHom_apply]
    congr 1
    funext m
    rw [Pi.smul_apply, smul_smul]
  simp_rw [hsmul, ← map_sum, Matrix.blockDiagonal'AddMonoidHom_apply]
  congr 1
  funext m
  rw [Finset.sum_apply, Finset.sum_smul]

/-- Extracting the `m`-th diagonal block of `dvdmEqmomCombinedFlux` yields
`(∑ i, y_i (l_m)_i) • A_m`. -/
theorem blockDiag'_dvdmEqmomCombinedFlux {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    (a : ∀ m : Fin N, Fin (2 * n m + 1) → ℝ) (y : Fin Dx → ℝ) (m : Fin N) :
    Matrix.blockDiag' (dvdmEqmomCombinedFlux l hDx a y) m =
      (∑ i : Fin Dx, y i * l m (Fin.castLE hDx i)) •
        KineticTransport.gaussianEqmomFluxMatrix (a m) := by
  rw [dvdmEqmomCombinedFlux_eq_blockDiagonal', Matrix.blockDiag'_blockDiagonal']

/-! ## Hyperbolicity of the DVD-EQMOM System (Theorem 4.2, L705–712) -/

/-- Each coordinate flux matrix `A^{(i)}` is diagonalizable over `ℝ` whenever every direction
satisfies `IsGaussianEqmomParam`. -/
theorem isDiagonalizable_dvdmEqmomFluxDir {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    {w v : ∀ m : Fin N, Fin (n m) → ℝ} {ϑ : Fin N → ℝ}
    (h : ∀ m : Fin N, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m))
    (i : Fin Dx) :
    (dvdmEqmomFluxDir l hDx
      (fun m ↦ KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m))
      i).IsDiagonalizable := by
  rw [dvdmEqmomFluxDir_def]
  exact Matrix.IsDiagonalizable.blockDiagonal' fun m ↦
    (KineticTransport.isDiagonalizable_gaussianEqmomFluxMatrix (h m)).smul _

/-- **Theorem 4.2 (Hyperbolicity of Eq. `eq:dvdm_eqmom`, L705–712)**:
for every spatial direction vector `y : Fin Dx → ℝ`, the linear combination `∑ i, y_i A^{(i)}` is
real diagonalizable (`Matrix.IsDiagonalizable`). -/
theorem isDiagonalizable_dvdmEqmomCombinedFlux {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    {w v : ∀ m : Fin N, Fin (n m) → ℝ} {ϑ : Fin N → ℝ}
    (h : ∀ m : Fin N, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m))
    (y : Fin Dx → ℝ) :
    (dvdmEqmomCombinedFlux l hDx
      (fun m ↦ KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m))
      y).IsDiagonalizable := by
  rw [dvdmEqmomCombinedFlux_eq_blockDiagonal']
  exact Matrix.IsDiagonalizable.blockDiagonal' fun m ↦
    (KineticTransport.isDiagonalizable_gaussianEqmomFluxMatrix (h m)).smul _

private lemma spectrum_eq_range_of_conj_diagonal {ν : Type*} [Fintype ν] [DecidableEq ν]
    {M : Matrix ν ν ℝ} {u : GL ν ℝ} {d : ν → ℝ}
    (hu : ((u⁻¹ : GL ν ℝ) : Matrix ν ν ℝ) * M * (u : Matrix ν ν ℝ) = Matrix.diagonal d) :
    spectrum ℝ M = Set.range d := by
  let U : Matrix ν ν ℝ := u
  let U' : Matrix ν ν ℝ := (u⁻¹ : GL ν ℝ)
  have h1 : U * U' = 1 := by simp [U, U']
  have h2 : U' * U = 1 := by simp [U, U']
  let φ : Matrix ν ν ℝ ≃ₐ[ℝ] Matrix ν ν ℝ :=
    { toFun := fun X ↦ U' * X * U
      invFun := fun X ↦ U * X * U'
      left_inv := fun X ↦ by simp only [mul_assoc, h1, mul_one]; rw [← mul_assoc, h1, one_mul]
      right_inv := fun X ↦ by simp only [mul_assoc, h2, mul_one]; rw [← mul_assoc, h2, one_mul]
      map_mul' := fun X Y ↦ by simp only [mul_assoc]; rw [← mul_assoc U U', h1, one_mul]
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, h2] }
  have hφ := AlgEquiv.spectrum_eq φ M
  change spectrum ℝ (U' * M * U) = spectrum ℝ M at hφ
  rw [show U' * M * U = Matrix.diagonal d from hu, spectrum_diagonal] at hφ
  exact hφ.symm

private noncomputable def revPermMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

private lemma revPermMat_mul_self (k : ℕ) : revPermMat k * revPermMat k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [revPermMat, Fin.rev_involutive.eq_iff, Matrix.one_apply]
  · intro r _ hri
    have hne : i ≠ r.rev := fun h ↦ hri (by rw [h, Fin.rev_involutive])
    simp [revPermMat, hne]
  · intro hi
    exact absurd (Finset.mem_univ i.rev) hi

private lemma revPermMat_mul_diagonal_mul (k : ℕ) (d : Fin k → ℝ) :
    revPermMat k * Matrix.diagonal d * revPermMat k = Matrix.diagonal (fun i ↦ d i.rev) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · rw [Matrix.mul_diagonal]
    simp only [revPermMat, Matrix.of_apply, ↓reduceIte, mul_one]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro r _ hrj
    simp [revPermMat, hrj]
  · intro hj
    exact absurd (Finset.mem_univ j.rev) hj

/-- **Strict hyperbolicity on every nonzero directional block**:
when `c = ∑ i, y_i (l_m)_i ≠ 0` and `IsGaussianEqmomParam (w m) (v m) (ϑ m)`, the `m`-th block
`c • A_m` admits `2 * n m + 1` strictly increasing real eigenvalues `e' : Fin (2 * n m + 1) → ℝ`,
an explicit diagonalizing unit `u : GL (Fin (2 * n m + 1)) ℝ`, and `spectrum ℝ (c • A_m) =
Set.range e'`. -/
theorem dvdmEqmomCombinedFlux_block_strictMono_eigenvalues {D Dx N : ℕ} {n : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (hDx : Dx ≤ D)
    {w v : ∀ m : Fin N, Fin (n m) → ℝ} {ϑ : Fin N → ℝ}
    {m : Fin N} (hm : KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m))
    {y : Fin Dx → ℝ} (hy : (∑ i : Fin Dx, y i * l m (Fin.castLE hDx i)) ≠ 0) :
    let c : ℝ := ∑ i : Fin Dx, y i * l m (Fin.castLE hDx i)
    let A_m : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ :=
      KineticTransport.gaussianEqmomFluxMatrix
        (KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m))
    ∃ (e' : Fin (2 * n m + 1) → ℝ) (u : GL (Fin (2 * n m + 1)) ℝ),
      StrictMono e' ∧
        ((u⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
            Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
          (c • A_m) * (u : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
            Matrix.diagonal e' ∧
        spectrum ℝ (c • A_m) = Set.range e' := by
  intro c A_m
  obtain ⟨e, u₀, he, _, _, hu₀, _⟩ :=
    KineticTransport.exists_strictMono_eigenvalues_gaussianEqmomFluxMatrix hm
  rcases lt_or_gt_of_ne hy with hc_neg | hc_pos
  · let e' : Fin (2 * n m + 1) → ℝ := fun k ↦ c * e k.rev
    let P : GL (Fin (2 * n m + 1)) ℝ :=
      ⟨revPermMat (2 * n m + 1), revPermMat (2 * n m + 1),
        revPermMat_mul_self (2 * n m + 1), revPermMat_mul_self (2 * n m + 1)⟩
    let u : GL (Fin (2 * n m + 1)) ℝ := u₀ * P
    have he' : StrictMono e' := fun i j hij ↦ by
      have hrev : j.rev < i.rev := by simpa [Fin.rev_lt_iff] using hij
      exact mul_lt_mul_of_neg_left (he hrev) hc_neg
    have hPinv : ((P⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
        Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) = revPermMat (2 * n m + 1) := rfl
    have hPcoe : (P : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
        revPermMat (2 * n m + 1) := rfl
    have hu_conj :
        ((u⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
            Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
          (c • A_m) * (u : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
            Matrix.diagonal e' := by
      have huinv : ((u⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
          Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
            ((P⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
              Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
              ((u₀⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
                Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) := by
        simp [u, mul_inv_rev]
      have hucoe : (u : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
          (u₀ : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
            (P : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) := by
        simp [u]
      rw [huinv, hucoe, hPinv, hPcoe]
      calc revPermMat (2 * n m + 1) *
              ((u₀⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
                Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
              (c • A_m) *
              ((u₀ : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
                revPermMat (2 * n m + 1))
          = revPermMat (2 * n m + 1) *
              (c • (((u₀⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
                  Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
                A_m * (u₀ : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ))) *
              revPermMat (2 * n m + 1) := by
            simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
        _ = revPermMat (2 * n m + 1) * Matrix.diagonal (fun k ↦ c * e k) *
              revPermMat (2 * n m + 1) := by
            rw [hu₀, ← Matrix.diagonal_smul]; rfl
        _ = Matrix.diagonal e' := revPermMat_mul_diagonal_mul (2 * n m + 1) (fun k ↦ c * e k)
    exact ⟨e', u, he', hu_conj, spectrum_eq_range_of_conj_diagonal hu_conj⟩
  · let e' : Fin (2 * n m + 1) → ℝ := fun k ↦ c * e k
    have he' : StrictMono e' := fun i j hij ↦ mul_lt_mul_of_pos_left (he hij) hc_pos
    have hu_conj :
        ((u₀⁻¹ : GL (Fin (2 * n m + 1)) ℝ) :
            Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) *
          (c • A_m) * (u₀ : Matrix (Fin (2 * n m + 1)) (Fin (2 * n m + 1)) ℝ) =
            Matrix.diagonal e' := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hu₀, ← Matrix.diagonal_smul]
      rfl
    exact ⟨e', u₀, he', hu_conj, spectrum_eq_range_of_conj_diagonal hu_conj⟩

/-- **Closed quasilinear DVD-EQMOM moment PDE (`eq:dvdm_eqmom`, L690–691)**:
around an admissible parameter vector `(w0, v0, ϑ0)`, any `IsDvdmBgkSolution` `f` whose
directional moments on a neighborhood of `x` realize a continuous local Gaussian-EQMOM parameter
family `(w y, v y, ϑ y)` with `(w x, v x, ϑ x) = (w0, v0, ϑ0)` has spatial gradient
`∇_x M_{m, 2 n_m + 1} = ∑_{j=0}^{2 n_m} (a_m)_j ∇_x M_{m, j}` by the IFT closure chain rule
(`dvdmEqmom_closure_derivative`), closing the final moment equation
`∂_t M_{m, 2 n_m} + ∑_{j=0}^{2 n_m} (a_m)_j (l_m · ∇_x M_{m, j}) =
τ⁻¹ (ρ_m Δ_{2 n_m}(u_m, σ²) - M_{m, 2 n_m})`. -/
theorem dvdmEqmom_closed_pde {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin Dx)) {n : Fin N → ℕ}
    (m : Fin N) {w0 v0 : Fin (n m) → ℝ} {ϑ0 : ℝ}
    (hm : KineticTransport.IsGaussianEqmomParam w0 v0 ϑ0)
    (hf_int : Integrable (fun ξ : ℝ ↦ ξ ^ (2 * n m) * f m t x ξ))
    (hf_flux_int : Integrable (fun ξ : ℝ ↦ ξ ^ (2 * n m + 1) * f m t x ξ))
    {st : Set ℝ} (hst : st ∈ 𝓝 t)
    (ht_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun ξ : ℝ ↦ ξ ^ (2 * n m) * f m s x ξ) volume)
    (ht_deriv_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ξ ^ (2 * n m) * deriv (fun s ↦ f m s x ξ) t) volume)
    (ht_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ st, ‖ξ ^ (2 * n m) * deriv (fun r ↦ f m r x ξ) s‖ ≤ bound ξ)
    (ht_diff : ∀ᵐ ξ ∂volume, ∀ s ∈ st, DifferentiableAt ℝ (fun r ↦ f m r x ξ) s)
    {sx : Set (EuclideanSpace ℝ (Fin Dx))} (hsx : sx ∈ 𝓝 x)
    (hx_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun ξ : ℝ ↦ ξ ^ (2 * n m + 1) * f m t y ξ) volume)
    (hx_deriv_meas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ξ ^ (2 * n m + 1) • fderiv ℝ (fun y ↦ f m t y ξ) x) volume)
    (hx_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        ‖ξ ^ (2 * n m + 1) • fderiv ℝ (fun z ↦ f m t z ξ) y‖ ≤ bound ξ)
    (hx_diff : ∀ᵐ ξ ∂volume, ∀ y ∈ sx, DifferentiableAt ℝ (fun z ↦ f m t z ξ) y)
    (M_diff : ∀ j : Fin (2 * n m + 1),
      DifferentiableAt ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1) x)
    {wy vy : EuclideanSpace ℝ (Fin Dx) → Fin (n m) → ℝ}
    {ϑy : EuclideanSpace ℝ (Fin Dx) → ℝ}
    (hparam_cont : ContinuousAt (fun y ↦ (wy y, vy y, ϑy y)) x)
    (hparam_at_x : (wy x, vy x, ϑy x) = (w0, v0, ϑ0))
    (hM_vec_eq : ∀ᶠ y in 𝓝 x,
      (fun j : Fin (2 * n m + 1) ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1) =
        KineticTransport.gaussianEqmomMap (n m) (wy y, vy y, ϑy y))
    (hM_next_eq : ∀ᶠ y in 𝓝 x,
      dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (2 * n m + 1) =
        KineticTransport.gaussianEqmomNextMoment (n m) (wy y) (vy y) (ϑy y)) :
    let a_m := KineticTransport.gaussianEqmomClosureCoeff w0 v0 ϑ0
    deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s x ξ') m (2 * n m)) t +
        ∑ j : Fin (2 * n m + 1), a_m j *
          fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1) x
            (dvdmSpatialProj hDx (l m)) =
      (1 / τ) *
        (dvdmDirDensity l (α t x) m *
            KineticTransport.gaussianMoment (2 * n m)
              (dvdmDirVel l (α t x) m) (dvdmSigmaSq (α t x)) -
          dvdmDirMoment (fun m' ξ' ↦ f m' t x ξ') m (2 * n m)) := by
  intro a_m
  have hev := dvdmBgk_moment_evolution hsol ht x m (2 * n m) hf_int hf_flux_int
    hst ht_meas ht_deriv_meas ht_bound ht_diff hsx hx_meas hx_deriv_meas hx_bound hx_diff
  obtain ⟨e, he_coe, hsrc, _, _, hreconst_fderiv⟩ :=
    dvdmEqmom_closure_derivative (w := fun _ ↦ w0) (v := fun _ ↦ v0) (ϑ := fun _ ↦ ϑ0) (m := m)
      hm
  let M_vec : EuclideanSpace ℝ (Fin Dx) → Fin (2 * n m + 1) → ℝ :=
    fun y j ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1
  have hM_at_x : M_vec x = KineticTransport.gaussianEqmomMap (n m) (w0, v0, ϑ0) := by
    have hpt := hM_vec_eq.self_of_nhds
    rwa [hparam_at_x] at hpt
  have hsrc_loc : ∀ᶠ y in 𝓝 x, (wy y, vy y, ϑy y) ∈ e.source :=
    hparam_cont.eventually_mem (e.open_source.mem_nhds (by simpa [hparam_at_x] using hsrc))
  have hloc_eq : ∀ᶠ y in 𝓝 x,
      dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (2 * n m + 1) =
        KineticTransport.gaussianEqmomNextMoment (n m)
          (e.symm (M_vec y)).1 (e.symm (M_vec y)).2.1 (e.symm (M_vec y)).2.2 := by
    filter_upwards [hsrc_loc, hM_vec_eq, hM_next_eq] with y hy hmy hny
    have hmy_e : M_vec y = e (wy y, vy y, ϑy y) := by rw [he_coe]; exact hmy
    rw [hny, hmy_e, e.left_inv hy]
  have hM_vec_diff : HasFDerivAt M_vec (fderiv ℝ M_vec x) x :=
    (differentiableAt_pi.mpr M_diff).hasFDerivAt
  have hreconst_at :
      HasFDerivAt
        (fun mom ↦ KineticTransport.gaussianEqmomNextMoment (n m)
          (e.symm mom).1 (e.symm mom).2.1 (e.symm mom).2.2)
        (∑ j : Fin (2 * n m + 1),
          a_m j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n m + 1) ↦ ℝ) j)
        (M_vec x) := by
    rw [hM_at_x]
    exact hreconst_fderiv.hasFDerivAt
  have hcomp := hreconst_at.comp x hM_vec_diff
  have hnext_fderiv :
      HasFDerivAt (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (2 * n m + 1))
        ((∑ j : Fin (2 * n m + 1),
            a_m j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n m + 1) ↦ ℝ) j).comp
          (fderiv ℝ M_vec x)) x :=
    hcomp.congr_of_eventuallyEq hloc_eq
  have hflux_chain :
      fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m (2 * n m + 1)) x
          (dvdmSpatialProj hDx (l m)) =
        ∑ j : Fin (2 * n m + 1), a_m j *
          fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1) x
            (dvdmSpatialProj hDx (l m)) := by
    rw [hnext_fderiv.fderiv, ContinuousLinearMap.comp_apply, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
    congr 1
    have hproj : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n m + 1) ↦ ℝ) j).comp
        (fderiv ℝ M_vec x) =
        fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' t y ξ') m j.1) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n m + 1) ↦ ℝ) j).hasFDerivAt.comp
        x hM_vec_diff).fderiv.symm
    exact congrFun (congrArg DFunLike.coe hproj) (dvdmSpatialProj hDx (l m))
  rwa [← hflux_chain]

/-! ## Non-Degenerate `D = 2` Witnesses -/

/-- Concrete `D = 2`, `Dx = 2`, `N = 2` witness (`coordDir 2`) with single-Gaussian (`n = 1`)
closures: the combined `6 × 6` flux matrix is real diagonalizable for all `y : Fin 2 → ℝ`, and for
every `y ≠ 0` at least one `3 × 3` directional block has 3 strictly increasing real
eigenvalues. -/
theorem dvdmEqmom_hyperbolic_witness_2d :
    let l := coordDir 2
    let n : Fin 2 → ℕ := fun _ ↦ 1
    let w : ∀ m : Fin 2, Fin (n m) → ℝ := fun _ ↦ ![1]
    let v : ∀ m : Fin 2, Fin (n m) → ℝ := fun _ ↦ ![0]
    let ϑ : Fin 2 → ℝ := fun _ ↦ 1
    let a : ∀ m : Fin 2, Fin (2 * n m + 1) → ℝ :=
      fun m ↦ KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m)
    IsDvdmDirectionSet l ∧
      (∀ m : Fin 2, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m)) ∧
      (∀ y : Fin 2 → ℝ, (dvdmEqmomCombinedFlux l (le_refl 2) a y).IsDiagonalizable) ∧
      (∀ y : Fin 2 → ℝ, y ≠ 0 →
        ∃ (m : Fin 2) (e' : Fin 3 → ℝ) (u : GL (Fin 3) ℝ),
          StrictMono e' ∧
            ((u⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
              Matrix.blockDiag' (dvdmEqmomCombinedFlux l (le_refl 2) a y) m *
              (u : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal e' ∧
            spectrum ℝ (Matrix.blockDiag' (dvdmEqmomCombinedFlux l (le_refl 2) a y) m) =
              Set.range e') := by
  intro l n w v ϑ a
  have hparam : ∀ m : Fin 2, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m) := fun _ ↦
    KineticTransport.isGaussianEqmomParam_fin_one.1
  refine ⟨isDvdmDirectionSet_coordDir 2, hparam,
    isDiagonalizable_dvdmEqmomCombinedFlux l (le_refl 2) hparam, ?_⟩
  intro y hy
  obtain ⟨m, hm_ne⟩ := Function.ne_iff.mp hy
  have hsum_eq : (∑ i : Fin 2, y i * l m (Fin.castLE (le_refl 2) i)) = y m := by
    simp only [l, coordDir_apply, Fin.castLE_refl, Fin.sum_univ_two, Fin.isValue]
    fin_cases m <;> simp [EuclideanSpace.single]
  have hy_sum : (∑ i : Fin 2, y i * l m (Fin.castLE (le_refl 2) i)) ≠ 0 := by
    rwa [hsum_eq]
  obtain ⟨e', u, he', hu, hspec⟩ :=
    dvdmEqmomCombinedFlux_block_strictMono_eigenvalues l (le_refl 2) (hparam m) hy_sum
  refine ⟨m, e', u, he', ?_, ?_⟩
  · rwa [blockDiag'_dvdmEqmomCombinedFlux]
  · rwa [blockDiag'_dvdmEqmomCombinedFlux]

/-- Non-degenerate multi-node (`n = 2`, distinct nodes `v = ![-1, 1]`) 2D EQMOM hyperbolicity
witness matching the paper's `N'_m = 2` discretization: the combined `10 × 10` flux matrix is real
diagonalizable for all `y : Fin 2 → ℝ`, and for every `y ≠ 0` at least one `5 × 5` directional block
has 5 strictly increasing real eigenvalues with nontrivial node injectivity. -/
theorem dvdmEqmom_hyperbolic_witness_fin_two :
    let l := coordDir 2
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let w : ∀ m : Fin 2, Fin (n m) → ℝ := fun _ ↦ ![1, 2]
    let v : ∀ m : Fin 2, Fin (n m) → ℝ := fun _ ↦ ![-1, 1]
    let ϑ : Fin 2 → ℝ := fun _ ↦ 1
    let a : ∀ m : Fin 2, Fin (2 * n m + 1) → ℝ :=
      fun m ↦ KineticTransport.gaussianEqmomClosureCoeff (w m) (v m) (ϑ m)
    IsDvdmDirectionSet l ∧
      (∀ m : Fin 2, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m)) ∧
      (∀ y : Fin 2 → ℝ, (dvdmEqmomCombinedFlux l (le_refl 2) a y).IsDiagonalizable) ∧
      (∀ y : Fin 2 → ℝ, y ≠ 0 →
        ∃ (m : Fin 2) (e' : Fin 5 → ℝ) (u : GL (Fin 5) ℝ),
          StrictMono e' ∧
            ((u⁻¹ : GL (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
              Matrix.blockDiag' (dvdmEqmomCombinedFlux l (le_refl 2) a y) m *
              (u : Matrix (Fin 5) (Fin 5) ℝ) = Matrix.diagonal e' ∧
            spectrum ℝ (Matrix.blockDiag' (dvdmEqmomCombinedFlux l (le_refl 2) a y) m) =
              Set.range e') := by
  intro l n w v ϑ a
  have hparam : ∀ m : Fin 2, KineticTransport.IsGaussianEqmomParam (w m) (v m) (ϑ m) := fun _ ↦
    KineticTransport.isGaussianEqmomParam_fin_two.1
  refine ⟨isDvdmDirectionSet_coordDir 2, hparam,
    isDiagonalizable_dvdmEqmomCombinedFlux l (le_refl 2) hparam, ?_⟩
  intro y hy
  obtain ⟨m, hm_ne⟩ := Function.ne_iff.mp hy
  have hsum_eq : (∑ i : Fin 2, y i * l m (Fin.castLE (le_refl 2) i)) = y m := by
    simp only [l, coordDir_apply, Fin.castLE_refl, Fin.sum_univ_two, Fin.isValue]
    fin_cases m <;> simp [EuclideanSpace.single]
  have hy_sum : (∑ i : Fin 2, y i * l m (Fin.castLE (le_refl 2) i)) ≠ 0 := by
    rwa [hsum_eq]
  obtain ⟨e', u, he', hu, hspec⟩ :=
    dvdmEqmomCombinedFlux_block_strictMono_eigenvalues l (le_refl 2) (hparam m) hy_sum
  refine ⟨m, e', u, he', ?_, ?_⟩
  · rwa [blockDiag'_dvdmEqmomCombinedFlux]
  · rwa [blockDiag'_dvdmEqmomCombinedFlux]

end Papers.arxiv_2206_00572
