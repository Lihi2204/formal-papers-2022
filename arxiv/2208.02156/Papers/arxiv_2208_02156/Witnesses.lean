module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2208_02156.AppendixBayesianInference
public import Papers.arxiv_2208_02156.ObservableMeasurement
public import Papers.arxiv_2208_02156.OntologicalEvasion
public import Papers.arxiv_2208_02156.PositionAmplification

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Concrete Model Instantiations (`arXiv:2208.02156`)

This module instantiates the main mathematical structures and theorems of `arXiv:2208.02156v1` on
concrete, non-degenerate objects from the paper's physical and probabilistic models:

1. **Two-particle ($N = 2$) anisotropic harmonic oscillator ground state in `ConfigSpace 2`**:
   `twoParticleHarmonicGroundStateWitness` constructs a genuine normalized $L^2((\mathbb{R}^3)^2,
   \mathbb{C})$ Madelung state $\psi_t(x) = \pi^{-3/2} e^{-\|x\|^2 / 2} e^{-i (9/4) t}$ for
   $N = 2$ particles in $3$ spatial dimensions with distinct masses $m_0 = 1$, $m_1 = 2$,
   Planck constant $\hbar = 1$, and non-constant harmonic potential
   $V(x) = \frac{1}{2}\|x_0\|^2 + \frac{1}{4}\|x_1\|^2$, proving unit $L^2(\mathbb{R}^6)$
   normalization, exact quantum potential cancellation $V(x) + Q[\rho](x) = 9/4$, the
   continuity equation, and the local $N = 2$ Schrödinger equation.
2. **Noisy Bayesian amplifier channel (`bayesianAmplifierWitness`)**:
   instantiates `bayesPosteriorPMF` on a binary lattice with asymmetric prior $(1/3, 2/3)$ and
   symmetric channel noise $\varepsilon = 1/4$, verifying exact posterior probabilities $3/5$ and
   $2/5$.
3. **Three-dimensional ($d = 3$) three-level von Neumann pointer witness
   (`vonNeumannThreeLevel3dWitness`)**:
   instantiates `gaussianReadyState 3`, `vonNeumannPointerDensity`,
   `indirectMeasurementJointDensity`, and `bayesEigenvaluePosterior` on $\mathbb{R}^3$ with unit
   pointer direction $\hat{u} = e_0 \in S^2$, three distinct eigenvalues $\{-1, 0, 1\}$, and
   superposition amplitudes $(1/\sqrt{2}, 1/2, 1/2)$, verifying unit $L^2(\mathbb{R}^3)$
   normalization, Born marginalization, posterior normalization, and the strong-measurement limit
   $\lim_{\sigma_\pi \to 0^+} p(\alpha_2 \mid \mathcal{M}, \mathcal{P}, \hat{u}) = 1$.
4. **Constructive $\psi$-epistemic $L^2(\mathbb{R}, \mathbb{C})$ channel witness
   (`entropicDynamicsEvasionWitness`)**:
   combines `psiEpistemic_orthogonal_overlap_witness` and `integral_inner_psiEpistemicPair` with
   the `Wave`-factored `entropicDynamicsChannel`.
5. **Unbounded self-adjoint inferable operator witness (`unboundedInferableOpWitness`)**:
   instantiates `inferableOp` on $\ell^2(\mathbb{N}, \mathbb{C})$ with unbounded eigenvalues
   $\alpha_n = n + 1$, proving dense domain, self-adjointness (`M.adjoint = M`), unbounded
   point spectrum, and an explicit $\ell^2$ state $\psi_n = (n + 1)^{-1}$ outside `M.domain`
   (`M.domain ≠ ⊤`).

## Source correspondence

Cross-cutting concrete physical and probabilistic instantiations for Sections 2–5 and the Appendix
of `main.tex` (`arXiv:2208.02156v1`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace Real ENNReal

namespace Papers.arxiv_2208_02156

section TwoParticleConfigurationWitness

/-- Distinct positive particle masses $m_0 = 1$, $m_1 = 2$ for a $2$-particle system in
$\mathbb{R}^3$. -/
@[expose]
def twoParticleMass : Fin 2 → ℝ := ![1, 2]

/-- Anisotropic harmonic oscillator potential
$V(x) = \frac{1}{2}\|x_0\|^2 + \frac{1}{4}\|x_1\|^2$ on `ConfigSpace 2`. -/
@[expose]
noncomputable def twoParticleHarmonicPotential (x : ConfigSpace 2) : ℝ :=
  (1 / 2 : ℝ) * ‖x 0‖ ^ 2 + (1 / 4 : ℝ) * ‖x 1‖ ^ 2

/-- Normalized $6$-dimensional Gaussian ground-state density
$\rho(x) = \pi^{-3} \exp(-\|x\|^2)$ on `ConfigSpace 2`. -/
@[expose]
noncomputable def twoParticleGaussianDensity (x : ConfigSpace 2) : ℝ :=
  Real.pi ^ (-3 : ℝ) * Real.exp (-‖x‖ ^ 2)

/-- Stationary eigenstate phase $\varphi(t, x) = -(9/4) t$ on `ConfigSpace 2`. -/
@[expose]
noncomputable def twoParticleStationaryPhase (t : ℝ) (_x : ConfigSpace 2) : ℝ :=
  -(9 / 4 : ℝ) * t

lemma twoParticleGaussianDensity_pos (x : ConfigSpace 2) :
    0 < twoParticleGaussianDensity x := by
  rw [twoParticleGaussianDensity]
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

private lemma finrank_configSpace2 :
    Module.finrank ℝ (ConfigSpace 2) = 6 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → EuclideanSpace ℝ (Fin 3))).finrank_eq]
  simp [Module.finrank_pi_fintype]

private lemma integral_configSpace2_exp_neg_norm_sq :
    ∫ x : ConfigSpace 2, Real.exp (-‖x‖ ^ 2) = Real.pi ^ 3 := by
  let e := (stdOrthonormalBasis ℝ (ConfigSpace 2)).repr.symm
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  simp_rw [e.norm_map]
  have h6 : ∫ y : PointerSpace (Module.finrank ℝ (ConfigSpace 2)),
      Real.exp (-(1 : ℝ) * ‖y‖ ^ 2) =
      (Real.sqrt (Real.pi / 1)) ^ (Module.finrank ℝ (ConfigSpace 2)) :=
    integral_exp_neg_mul_norm_sq (Module.finrank ℝ (ConfigSpace 2)) 1
  simp only [neg_mul, one_mul, div_one, finrank_configSpace2] at h6
  change ∫ y : PointerSpace (Module.finrank ℝ (ConfigSpace 2)), Real.exp (-‖y‖ ^ 2) = Real.pi ^ 3
  rw [h6]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc (Real.sqrt Real.pi) ^ 6
      = ((Real.sqrt Real.pi) ^ 2) ^ 3 := by ring
    _ = Real.pi ^ 3 := by rw [hsq]

lemma integrable_twoParticleGaussianDensity :
    Integrable twoParticleGaussianDensity volume := by
  let e := (stdOrthonormalBasis ℝ (ConfigSpace 2)).repr.symm
  have h6 : Integrable (fun y : PointerSpace (Module.finrank ℝ (ConfigSpace 2)) ↦
      Real.exp (-(1 : ℝ) * ‖y‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (Module.finrank ℝ (ConfigSpace 2)) zero_lt_one
  simp only [neg_mul, one_mul] at h6
  have hexp : Integrable (fun x : ConfigSpace 2 ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    refine (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding
      (g := fun x : ConfigSpace 2 ↦ Real.exp (-‖x‖ ^ 2))).mp ?_
    simpa [Function.comp_def, e.norm_map] using h6
  exact hexp.const_mul (Real.pi ^ (-3 : ℝ))

private lemma integral_twoParticleGaussianDensity_eq_one :
    ∫ x : ConfigSpace 2, twoParticleGaussianDensity x = 1 := by
  simp_rw [twoParticleGaussianDensity, integral_const_mul, integral_configSpace2_exp_neg_norm_sq]
  have hpi : Real.pi ^ (-3 : ℝ) = (Real.pi ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
      Real.rpow_natCast]
  rw [hpi, inv_mul_cancel₀ (pow_ne_zero 3 Real.pi_pos.ne')]

private lemma coordProj_hasFDerivAt (m : Fin 2) (b : Fin 3) (x : ConfigSpace 2) :
    HasFDerivAt (fun y : ConfigSpace 2 ↦ y m b)
      ({ toFun := fun v : ConfigSpace 2 ↦ v m b
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         cont := by fun_prop } : ConfigSpace 2 →L[ℝ] ℝ) x :=
  ContinuousLinearMap.hasFDerivAt
    { toFun := fun v : ConfigSpace 2 ↦ v m b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }

private lemma partialDeriv_twoParticleStationaryPhase (t : ℝ) (n : Fin 2) (a : Fin 3)
    (y : ConfigSpace 2) :
    partialDeriv (twoParticleStationaryPhase t) n a y = 0 := by
  rw [partialDeriv_def]
  change fderiv ℝ (fun _ : ConfigSpace 2 ↦ -(9 / 4 : ℝ) * t) y (coordVec 2 n a) = 0
  rw [fderiv_const_apply, zero_apply]

private lemma sqrt_twoParticleGaussianDensity_eq (y : ConfigSpace 2) :
    Real.sqrt (twoParticleGaussianDensity y) =
      Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
  rw [twoParticleGaussianDensity, Real.sqrt_mul (Real.rpow_nonneg Real.pi_pos.le _),
    Real.sqrt_eq_rpow (Real.pi ^ (-3 : ℝ)), ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_half]
  congr 2 <;> ring

private lemma hasFDerivAt_norm_sq_config2 (x : ConfigSpace 2) :
    HasFDerivAt (fun y : ConfigSpace 2 ↦ ‖y‖ ^ 2)
      (fderivInnerCLM ℝ (x, x) ∘SL
        (ContinuousLinearMap.id ℝ (ConfigSpace 2)).prod (ContinuousLinearMap.id ℝ (ConfigSpace 2)))
      x := by
  have h : (fun y : ConfigSpace 2 ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq y).symm
  rw [h]
  exact (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)

private lemma partialDeriv_sqrt_twoParticleGaussianDensity (n : Fin 2) (a : Fin 3)
    (y : ConfigSpace 2) :
    partialDeriv (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) n a y =
      -(y n a) * Real.sqrt (twoParticleGaussianDensity y) := by
  have heq : (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) =
      fun z ↦ Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; exact sqrt_twoParticleGaussianDensity_eq z
  rw [heq]
  have hfd := (((hasFDerivAt_norm_sq_config2 y).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.pi ^ (-(3 : ℝ) / 2))
  rw [partialDeriv_def, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    inner_coordVec_right, inner_coordVec_left]
  rw [sqrt_twoParticleGaussianDensity_eq y]
  ring

private lemma differentiableAt_sqrt_twoParticleGaussianDensity (y : ConfigSpace 2) :
    DifferentiableAt ℝ (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) y := by
  have heq : (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) =
      fun z ↦ Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; exact sqrt_twoParticleGaussianDensity_eq z
  rw [heq]
  exact ((((hasFDerivAt_norm_sq_config2 y).const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (Real.pi ^ (-(3 : ℝ) / 2))).differentiableAt

private lemma particleLaplacian_sqrt_twoParticleGaussianDensity (n : Fin 2) (x : ConfigSpace 2) :
    particleLaplacian (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) n x =
      (‖x n‖ ^ 2 - 3) * Real.sqrt (twoParticleGaussianDensity x) := by
  rw [particleLaplacian_def]
  have hterm : ∀ a : Fin 3,
      partialDeriv (fun y ↦
          partialDeriv (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) n a y)
        n a x =
        ((x n a) ^ 2 - 1) * Real.sqrt (twoParticleGaussianDensity x) := by
    intro a
    have heq : (fun y ↦
        partialDeriv (fun z : ConfigSpace 2 ↦ Real.sqrt (twoParticleGaussianDensity z)) n a y) =
        fun y ↦ -(y n a) * Real.sqrt (twoParticleGaussianDensity y) := by
      ext y; exact partialDeriv_sqrt_twoParticleGaussianDensity n a y
    rw [heq]
    have hneg_fd : HasFDerivAt (fun y : ConfigSpace 2 ↦ -(y n a))
        (-{ toFun := fun v : ConfigSpace 2 ↦ v n a
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := by fun_prop }) x :=
      (coordProj_hasFDerivAt n a x).neg
    rw [partialDeriv_mul hneg_fd.differentiableAt
      (differentiableAt_sqrt_twoParticleGaussianDensity x) n a]
    have hp1 : partialDeriv (fun y : ConfigSpace 2 ↦ -(y n a)) n a x = -1 := by
      rw [partialDeriv_def, hneg_fd.fderiv]
      change -(coordVec 2 n a n a) = -1
      rw [coordVec_apply]
      simp
    rw [hp1, partialDeriv_sqrt_twoParticleGaussianDensity n a x]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  norm_num

private lemma quantumPotential_twoParticleGaussianDensity (x : ConfigSpace 2) :
    quantumPotential 1 twoParticleMass twoParticleGaussianDensity x =
      9 / 4 - twoParticleHarmonicPotential x := by
  rw [quantumPotential_def, Fin.sum_univ_two]
  have hsqrt_ne : Real.sqrt (twoParticleGaussianDensity x) ≠ 0 :=
    (Real.sqrt_pos.mpr (twoParticleGaussianDensity_pos x)).ne'
  rw [particleLaplacian_sqrt_twoParticleGaussianDensity 0 x,
    particleLaplacian_sqrt_twoParticleGaussianDensity 1 x,
    mul_div_cancel_right₀ _ hsqrt_ne, mul_div_cancel_right₀ _ hsqrt_ne]
  simp only [twoParticleMass, twoParticleHarmonicPotential, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma probCurrent_twoParticleStationaryPhase (t : ℝ) :
    probCurrent twoParticleMass twoParticleGaussianDensity (twoParticleStationaryPhase t) = 0 := by
  ext y n a
  rw [probCurrent_apply, partialDeriv_twoParticleStationaryPhase t n a y, mul_zero, mul_zero]
  rfl

/-- **Two-particle ($N = 2$) 3D interacting harmonic oscillator witness**:
On the $6$-dimensional configuration space `ConfigSpace 2` ($(\mathbb{R}^3)^2$) with distinct
masses $m_0 = 1$, $m_1 = 2$, $\hbar = 1$, anisotropic harmonic potential
$V(x) = \frac{1}{2}\|x_0\|^2 + \frac{1}{4}\|x_1\|^2$, Gaussian probability density
$\rho(x) = \pi^{-3} e^{-\|x\|^2}$, and stationary phase $\varphi(t, x) = -(9/4) t$:
1. The lifted Madelung wave function `madelungL2` at $t = 0$ is a genuine normalized state in
   `ConfigL2Space 2` (`QuantumInformation.IsNormalizedState ψ`),
2. The continuity equation (`IsContinuitySolution`) holds identically for all $(t, x)$, and
3. The local $N = 2$ Schrödinger equation (`IsLocalSchrodingerSolution`) holds identically for
   all $(t, x)$. -/
theorem twoParticleHarmonicGroundStateWitness :
    let ψ₀ := madelungL2 1 twoParticleGaussianDensity (twoParticleStationaryPhase 0)
      (fun x ↦ (twoParticleGaussianDensity_pos x).le) integrable_twoParticleGaussianDensity
      measurable_const
    QuantumInformation.IsNormalizedState ψ₀ ∧
      (∀ t x, IsContinuitySolution twoParticleMass (fun _ ↦ twoParticleGaussianDensity)
        twoParticleStationaryPhase t x) ∧
      (∀ t x, IsLocalSchrodingerSolution 1 twoParticleMass twoParticleHarmonicPotential
        (fun s y ↦ madelungWavefn 1 twoParticleGaussianDensity (twoParticleStationaryPhase s) y)
        t x) := by
  intro ψ₀
  refine ⟨isNormalizedState_madelungL2 1 twoParticleGaussianDensity (twoParticleStationaryPhase 0)
    (fun x ↦ (twoParticleGaussianDensity_pos x).le) integrable_twoParticleGaussianDensity
    measurable_const integral_twoParticleGaussianDensity_eq_one, ?_, ?_⟩
  · intro t x
    rw [isContinuitySolution_iff, deriv_const t _, probCurrent_twoParticleStationaryPhase t,
      configDiv_def]
    simp [partialDeriv_def]
  · intro t x
    have hρ_pos : 0 < twoParticleGaussianDensity x := twoParticleGaussianDensity_pos x
    have hρ_diff : ∀ y, DifferentiableAt ℝ twoParticleGaussianDensity y := fun y ↦
      ((hasFDerivAt_norm_sq_config2 y).neg.exp.const_mul
        (Real.pi ^ (-3 : ℝ))).differentiableAt
    have hφ_diff : ∀ y, DifferentiableAt ℝ (twoParticleStationaryPhase t) y := fun y ↦
      differentiableAt_const _
    have hρ2 : ∀ n a, DifferentiableAt ℝ
        (fun y ↦ partialDeriv twoParticleGaussianDensity n a y) x := fun n a ↦ by
      have heq : (fun y ↦ partialDeriv twoParticleGaussianDensity n a y) =
          fun y ↦ (-2 : ℝ) * (y n a * twoParticleGaussianDensity y) := by
        ext y
        have hfd : HasFDerivAt
            (fun z : ConfigSpace 2 ↦ Real.pi ^ (-3 : ℝ) * Real.exp (-‖z‖ ^ 2)) _ y :=
          ((hasFDerivAt_norm_sq_config2 y).neg.exp).const_mul (Real.pi ^ (-3 : ℝ))
        change partialDeriv (fun z : ConfigSpace 2 ↦
          Real.pi ^ (-3 : ℝ) * Real.exp (-‖z‖ ^ 2)) n a y = _
        rw [partialDeriv_def, hfd.fderiv]
        simp only [smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, inner_coordVec_right,
          inner_coordVec_left]
        rw [twoParticleGaussianDensity]
        ring
      rw [heq]
      exact ((coordProj_hasFDerivAt n a x).differentiableAt.mul (hρ_diff x)).const_mul (-2 : ℝ)
    have hφ2 : ∀ n a, DifferentiableAt ℝ
        (fun y ↦ partialDeriv (twoParticleStationaryPhase t) n a y) x := fun n a ↦ by
      simp_rw [partialDeriv_twoParticleStationaryPhase t n a]
      exact differentiableAt_const 0
    have hJ_diff : DifferentiableAt ℝ
        (probCurrent twoParticleMass twoParticleGaussianDensity
          (twoParticleStationaryPhase t)) x := by
      rw [probCurrent_twoParticleStationaryPhase t]
      exact differentiableAt_const 0
    rw [madelung_localSchrodinger_iff zero_lt_one
      (fun n ↦ by fin_cases n <;> norm_num [twoParticleMass])
      twoParticleHarmonicPotential (fun _ ↦ twoParticleGaussianDensity)
      twoParticleStationaryPhase hρ_pos (hρ_diff x).continuousAt
      (differentiableAt_const _) ((differentiableAt_id.const_mul (-(9 / 4 : ℝ))))
      hρ_diff hφ_diff hρ2 hφ2 hJ_diff]
    refine ⟨?_, ?_⟩
    · rw [isContinuitySolution_iff, deriv_const t _, probCurrent_twoParticleStationaryPhase t,
        configDiv_def]
      simp [partialDeriv_def]
    · have hderiv_t : deriv (fun s ↦ twoParticleStationaryPhase s x) t = -(9 / 4 : ℝ) := by
        have hfn : (fun s : ℝ ↦ twoParticleStationaryPhase s x) =
            fun s : ℝ ↦ -(9 / 4 : ℝ) * id s := rfl
        rw [hfn, (hasDerivAt_id t |>.const_mul (-(9 / 4 : ℝ))).deriv, mul_one]
      have hgrad0 : ∀ n, particleGrad (twoParticleStationaryPhase t) n x = 0 := fun n ↦ by
        ext a
        rw [particleGrad_apply, partialDeriv_twoParticleStationaryPhase t n a x]
        rfl
      rw [hderiv_t, quantumPotential_twoParticleGaussianDensity x]
      simp_rw [hgrad0, norm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero, zero_add]
      ring

end TwoParticleConfigurationWitness

section BayesianAmplifierWitness

/-- Asymmetric binary prior `P(false) = 1/3`, `P(true) = 2/3` (`Section 3`). -/
noncomputable def binaryAsymmetricPrior : PMF Bool :=
  ⟨fun b ↦ ENNReal.ofReal (if b then 2 / 3 else 1 / 3),
    CompleteLattice.summable.hasSum_iff.2 (by
      rw [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)⟩

private lemma binaryAsymmetricPrior_false :
    binaryAsymmetricPrior false = ENNReal.ofReal (1 / 3) :=
  rfl

private lemma binaryAsymmetricPrior_true :
    binaryAsymmetricPrior true = ENNReal.ofReal (2 / 3) :=
  rfl

/-- Noisy binary symmetric amplifier kernel with flip error probability `1/4` (`Section 3`). -/
noncomputable def noisyBinaryAmplifier (x : Bool) : PMF Bool :=
  ⟨fun a ↦ ENNReal.ofReal (if a = x then 3 / 4 else 1 / 4),
    CompleteLattice.summable.hasSum_iff.2 (by
      cases x <;>
        rw [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;>
        norm_num)⟩

private lemma noisyBinaryAmplifier_apply (x a : Bool) :
    noisyBinaryAmplifier x a = ENNReal.ofReal (if a = x then 3 / 4 else 1 / 4) :=
  rfl

lemma binaryAsymmetricPrior_false_ne_zero :
    (binaryAsymmetricPrior.bind noisyBinaryAmplifier) false ≠ 0 := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, binaryAsymmetricPrior_true,
    binaryAsymmetricPrior_false, noisyBinaryAmplifier_apply, noisyBinaryAmplifier_apply]
  norm_num

/-- **Bayesian position-amplification witness (`Eq. (8)`)**:
with asymmetric prior $P(\mathrm{false}) = 1/3$, $P(\mathrm{true}) = 2/3$ and symmetric amplifier
noise $\varepsilon = 1/4$, observing pointer outcome `false` updates the position posterior via
`bayesPosteriorPMF` to $(3/5, 2/5)$. -/
theorem bayesianAmplifierWitness :
    bayesPosteriorPMF binaryAsymmetricPrior noisyBinaryAmplifier false
        binaryAsymmetricPrior_false_ne_zero false = (3 / 5 : ℝ≥0∞) ∧
      bayesPosteriorPMF binaryAsymmetricPrior noisyBinaryAmplifier false
        binaryAsymmetricPrior_false_ne_zero true = (2 / 5 : ℝ≥0∞) := by
  have hden : (binaryAsymmetricPrior.bind noisyBinaryAmplifier) false =
      ENNReal.ofReal (5 / 12) := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, binaryAsymmetricPrior_true,
      binaryAsymmetricPrior_false, noisyBinaryAmplifier_apply, noisyBinaryAmplifier_apply,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [bayesPosteriorPMF_apply, hden, binaryAsymmetricPrior_false, noisyBinaryAmplifier_apply,
      ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have hnum : ENNReal.ofReal ((1 / 3 : ℝ) * ((if false = false then (3 / 4 : ℝ) else 1 / 4) /
        (5 / 12 : ℝ))) = ENNReal.ofReal (3 / 5) := by
      norm_num
    rw [hnum, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rw [bayesPosteriorPMF_apply, hden, binaryAsymmetricPrior_true, noisyBinaryAmplifier_apply,
      ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    have hnum : ENNReal.ofReal ((2 / 3 : ℝ) * ((if false = true then (3 / 4 : ℝ) else 1 / 4) /
        (5 / 12 : ℝ))) = ENNReal.ofReal (2 / 5) := by
      norm_num
    rw [hnum, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end BayesianAmplifierWitness

section VonNeumannThreeLevel3dWitness

/-- Unit pointer vector $\hat{u} = (1, 0, 0) \in S^2 \subset \mathbb{R}^3$. -/
noncomputable def pointerUnitVec3d : PointerSpace 3 :=
  EuclideanSpace.single 0 (1 : ℝ)

lemma norm_pointerUnitVec3d : ‖pointerUnitVec3d‖ = 1 := by
  simp [pointerUnitVec3d]

/-- Non-uniform $3$-level superposition amplitudes $(1/\sqrt{2}, 1/2, 1/2)$ with
$\sum_k |c_k|^2 = 1$. -/
noncomputable def threeLevelAmplitudes : Fin 3 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Distinct $3$-level eigenvalues $\alpha = (-1, 0, 1)$ separated by spectral gap $\Delta = 1$. -/
def threeLevelEigenvalues : Fin 3 → ℝ := ![-1, 0, 1]

lemma sum_norm_sq_threeLevelAmplitudes :
    ∑ k : Fin 3, ‖threeLevelAmplitudes k‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  simp only [threeLevelAmplitudes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **$3$-dimensional ($d = 3$) three-level von Neumann pointer & Bayesian inference witness**:
On `PointerSpace 3` ($\mathbb{R}^3$) with unit pointer vector $\hat{u} = (1, 0, 0)$, three-level
system amplitudes $c = (1/\sqrt{2}, 1/2, 1/2)$, and eigenvalues $\alpha = (-1, 0, 1)$:
1. The $d = 3$ Gaussian ready state at $\sigma_\pi = 1/2$ is a normalized $L^2(\mathbb{R}^3)$ state,
2. The final pointer mixture density integrates to $1$
   (`integral_vonNeumannPointerDensity_eq_tsum`),
3. Marginalizing the indirect joint density over $X_f \in \mathbb{R}^3$ recovers $|c_k|^2$ for all
   $k \in \mathrm{Fin}\,3$,
4. At pointer reading $X_f = \hat{u}$, the Bayesian eigenvalue posterior sums to $1$ across
   $k \in \mathrm{Fin}\,3$ and converges to $1$ for $k = 2$ ($\alpha_2 = 1$) as
   $\sigma_\pi \to 0^+$. -/
theorem vonNeumannThreeLevel3dWitness :
    let hσ : (0 : ℝ) < 1 / 2 := one_half_pos
    let ready := gaussianReadyState 3 (1 / 2) hσ
    QuantumInformation.IsNormalizedState ready ∧
      (∫ X_f : PointerSpace 3,
        vonNeumannPointerDensity threeLevelAmplitudes threeLevelEigenvalues
          pointerUnitVec3d (1 / 2) X_f = 1) ∧
      (∀ k : Fin 3,
        ∫ X_f : PointerSpace 3,
          indirectMeasurementJointDensity
            (madelungL2 1 twoParticleGaussianDensity (twoParticleStationaryPhase 0)
              (fun x ↦ (twoParticleGaussianDensity_pos x).le)
              integrable_twoParticleGaussianDensity measurable_const)
            ready (threeLevelAmplitudes k) (threeLevelEigenvalues k)
            pointerUnitVec3d (1 / 2) X_f = ‖threeLevelAmplitudes k‖ ^ 2) ∧
      (∑ k : Fin 3,
        bayesEigenvaluePosterior threeLevelAmplitudes threeLevelEigenvalues
          pointerUnitVec3d (1 / 2) pointerUnitVec3d k = 1) ∧
      Tendsto
        (fun σ ↦ bayesEigenvaluePosterior threeLevelAmplitudes threeLevelEigenvalues
          pointerUnitVec3d σ pointerUnitVec3d 2)
        (𝓝[>] 0) (𝓝 1) := by
  intro hσ ready
  have hψ₀ : QuantumInformation.IsNormalizedState
      (madelungL2 1 twoParticleGaussianDensity (twoParticleStationaryPhase 0)
        (fun x ↦ (twoParticleGaussianDensity_pos x).le)
        integrable_twoParticleGaussianDensity measurable_const) :=
    isNormalizedState_madelungL2 1 twoParticleGaussianDensity (twoParticleStationaryPhase 0)
      (fun x ↦ (twoParticleGaussianDensity_pos x).le) integrable_twoParticleGaussianDensity
      measurable_const integral_twoParticleGaussianDensity_eq_one
  have hready : QuantumInformation.IsNormalizedState ready :=
    isNormalizedState_gaussianReadyState 3 hσ
  have hsum : HasSum (fun k : Fin 3 ↦ ‖threeLevelAmplitudes k‖ ^ 2)
      (∑ k : Fin 3, ‖threeLevelAmplitudes k‖ ^ 2) :=
    hasSum_fintype (L := SummationFilter.unconditional (Fin 3)) _
  have hc_sum : Summable (fun k : Fin 3 ↦ ‖threeLevelAmplitudes k‖ ^ 2) :=
    ⟨_, hsum⟩
  refine ⟨hready, ?_, ?_, ?_, ?_⟩
  · rw [integral_vonNeumannPointerDensity_eq_tsum threeLevelAmplitudes hc_sum
      threeLevelEigenvalues pointerUnitVec3d hσ,
      tsum_fintype (L := SummationFilter.unconditional (Fin 3)),
      sum_norm_sq_threeLevelAmplitudes]
  · intro k
    exact integral_indirectMeasurementJointDensity hψ₀ hready
      (threeLevelAmplitudes k) (threeLevelEigenvalues k) pointerUnitVec3d hσ
  · rw [← tsum_fintype (L := SummationFilter.unconditional (Fin 3))]
    refine tsum_bayesEigenvaluePosterior_eq_one threeLevelAmplitudes threeLevelEigenvalues
      pointerUnitVec3d (1 / 2) pointerUnitVec3d ?_
    rw [vonNeumannPointerDensity_def, tsum_fintype (L := SummationFilter.unconditional (Fin 3))]
    have hpos2 : 0 < ‖threeLevelAmplitudes 2‖ ^ 2 *
        ((2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(‖pointerUnitVec3d - threeLevelEigenvalues 2 • pointerUnitVec3d‖ ^ 2 /
            (2 * (1 / 2 : ℝ) ^ 2)))) := by
      have hc2 : threeLevelAmplitudes 2 ≠ 0 := by
        simp [threeLevelAmplitudes]
      have hc2_pos : 0 < ‖threeLevelAmplitudes 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc2)
      exact mul_pos hc2_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))
    have hle : ‖threeLevelAmplitudes 2‖ ^ 2 *
        ((2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(‖pointerUnitVec3d - threeLevelEigenvalues 2 • pointerUnitVec3d‖ ^ 2 /
            (2 * (1 / 2 : ℝ) ^ 2)))) ≤
        ∑ k : Fin 3, ‖threeLevelAmplitudes k‖ ^ 2 *
          ((2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(‖pointerUnitVec3d - threeLevelEigenvalues k • pointerUnitVec3d‖ ^ 2 /
              (2 * (1 / 2 : ℝ) ^ 2)))) :=
      Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖threeLevelAmplitudes k‖ ^ 2 *
        ((2 * Real.pi * (1 / 2 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(‖pointerUnitVec3d - threeLevelEigenvalues k • pointerUnitVec3d‖ ^ 2 /
            (2 * (1 / 2 : ℝ) ^ 2))))) (fun _ _ ↦ by positivity) (Finset.mem_univ (2 : Fin 3))
    linarith
  · refine tendsto_bayesEigenvaluePosterior_nhdsGT_zero threeLevelAmplitudes hc_sum
      threeLevelEigenvalues 2 (by simp [threeLevelAmplitudes]) pointerUnitVec3d
      norm_pointerUnitVec3d zero_lt_one ?_ pointerUnitVec3d ?_
    · intro j hj
      fin_cases j <;> simp [threeLevelEigenvalues] at hj ⊢ ; norm_num
    · have hsub : pointerUnitVec3d - threeLevelEigenvalues 2 • pointerUnitVec3d = 0 := by
        simp [threeLevelEigenvalues]
      rw [hsub, norm_zero]
      norm_num

end VonNeumannThreeLevel3dWitness

section EntropicDynamicsEvasionWitness

/-- **Constructive $\psi$-epistemic $L^2(\mathbb{R}, \mathbb{C})$ channel witness (`Section 5`)**:
combines $L^2(\mathbb{R})$ orthogonality ($\langle \psi_0, \psi_1 \rangle = 0$) with
`psiEpistemic_orthogonal_overlap_witness` on binary measurement settings `Meas := Bool` and
`Wave := Bool` (`epistemicWave := id`), establishing non-vacuous Bell causality, projective
contrast at setting `false`, a distinct unbiased marginal at setting `true`, overlapping ontic
priors, and failure of `IsOntologicalResponse`. -/
theorem entropicDynamicsEvasionWitness :
    (∫ x : ℝ, starRingEnd ℂ (psiEpistemicPair false x) * psiEpistemicPair true x = 0) ∧
      let bornKernel : Kernel (Bool × Bool) Bool :=
        Kernel.piecewise (s := {q : Bool × Bool | q.1 = false})
          MeasurableSet.of_discrete
          (Kernel.deterministic Prod.snd measurable_snd)
          (Kernel.const (Bool × Bool)
            (bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩))
      let ch := entropicDynamicsChannel (volume : Measure ℝ) (id : Bool → Bool) measurable_id
        psiEpistemicPair measurable_uncurry_psiEpistemicPair lintegral_norm_sq_psiEpistemicPair
        bornKernel
      ch.IsBellCausal ∧
        ch.outcomeMarginal (false, false) {false} = 1 ∧
        ch.outcomeMarginal (true, false) {false} = 0 ∧
        ch.outcomeMarginal (false, false) ≠ ch.outcomeMarginal (false, true) ∧
        ¬ (ch.onticGivenPM (false, false) ⟂ₘ ch.onticGivenPM (true, false)) ∧
        ¬ ch.IsOntologicalResponse :=
  ⟨integral_inner_psiEpistemicPair, psiEpistemic_orthogonal_overlap_witness⟩

end EntropicDynamicsEvasionWitness

section UnboundedInferableOpWitness

/-- Underlying $\ell^2(\mathbb{N}, \mathbb{C})$ Hilbert space for the unbounded inferable
operator witness. -/
abbrev UnboundedWitnessHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard orthonormal basis on `UnboundedWitnessHilbert`. -/
@[expose]
noncomputable def unboundedWitnessBasis : HilbertBasis ℕ ℂ UnboundedWitnessHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)

/-- Unbounded real eigenvalue sequence $\alpha_n = n + 1$ coerced to $\mathbb{C}$. -/
@[expose]
def unboundedWitnessEigenvalues : ℕ → ℂ :=
  fun n ↦ ((n + 1 : ℝ) : ℂ)

/-- Explicit square-integrable state $\psi_n = (n + 1)^{-1}$ in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def harmonicInvState : UnboundedWitnessHilbert :=
  ⟨fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ)⁻¹), by
    change Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ)⁻¹)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast]
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simp [Real.summable_nat_pow_inv]
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hs
    refine hshift.congr fun n ↦ ?_
    rw [inv_pow]⟩

/-- **Unbounded self-adjoint inferable operator witness (`Eq. (17)`)**:
on $H = \ell^2(\mathbb{N}, \mathbb{C})$ with standard Hilbert basis `unboundedWitnessBasis`,
identity measurement unitary `LinearIsometryEquiv.refl ℂ _`, and unbounded real eigenvalues
$\alpha_n = n + 1$, the `LinearPMap`
`M := inferableOp (LinearIsometryEquiv.refl ℂ _) unboundedWitnessBasis unboundedWitnessEigenvalues`:
1. is densely defined on $\ell^2(\mathbb{N}, \mathbb{C})$,
2. is genuinely self-adjoint (`M.adjoint = M`),
3. satisfies $\hat{M}|s_n\rangle = (n + 1)|s_n\rangle$ for all $n \in \mathbb{N}$,
4. contains $|s_0\rangle$ in `M.domain`, and
5. excludes `harmonicInvState` ($\psi_n = (n + 1)^{-1} \in \ell^2$) from `M.domain`, proving
   `M.domain ≠ ⊤`. -/
theorem unboundedInferableOpWitness :
    Dense ((inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
        unboundedWitnessBasis unboundedWitnessEigenvalues).domain :
      Set UnboundedWitnessHilbert) ∧
      (inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
        unboundedWitnessBasis unboundedWitnessEigenvalues).adjoint =
        inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
          unboundedWitnessBasis unboundedWitnessEigenvalues ∧
      (∀ n : ℕ,
        (inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
            unboundedWitnessBasis unboundedWitnessEigenvalues)
          ⟨preMeasBasis (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
              unboundedWitnessBasis n,
            mem_inferableOp_domain_basis
              (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
              unboundedWitnessBasis unboundedWitnessEigenvalues n⟩ =
          unboundedWitnessEigenvalues n •
            preMeasBasis (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
              unboundedWitnessBasis n) ∧
      harmonicInvState ∉
        (inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
          unboundedWitnessBasis unboundedWitnessEigenvalues).domain ∧
      (inferableOp (LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert)
        unboundedWitnessBasis unboundedWitnessEigenvalues).domain ≠ ⊤ := by
  let U_M : UnboundedWitnessHilbert ≃ₗᵢ[ℂ] UnboundedWitnessHilbert :=
    LinearIsometryEquiv.refl ℂ UnboundedWitnessHilbert
  let M := inferableOp U_M unboundedWitnessBasis unboundedWitnessEigenvalues
  have hnot : harmonicInvState ∉ M.domain := by
    intro hmem
    rw [mem_inferableOp_domain_iff] at hmem
    have hconst : (fun k : ℕ ↦
        unboundedWitnessEigenvalues k *
          ⟪preMeasBasis U_M unboundedWitnessBasis k, harmonicInvState⟫_ℂ) =
        fun _ : ℕ ↦ (1 : ℂ) := by
      ext k
      have hpre : preMeasBasis U_M unboundedWitnessBasis k = unboundedWitnessBasis k := by
        rw [preMeasBasis_apply]
        rfl
      rw [hpre, ← unboundedWitnessBasis.repr_apply_apply harmonicInvState k]
      have hval : (unboundedWitnessBasis.repr harmonicInvState) k = (((k + 1 : ℕ) : ℂ)⁻¹) := rfl
      rw [hval]
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have ha : unboundedWitnessEigenvalues k = ((k + 1 : ℕ) : ℂ) := by
        simp [unboundedWitnessEigenvalues]
      rw [ha, mul_inv_cancel₀ hne]
    rw [hconst, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_one, one_pow] at hmem
    have htend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hmem.tendsto_atTop_zero
    have hcontra : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at hcontra
  refine ⟨dense_inferableOp_domain U_M unboundedWitnessBasis _,
    adjoint_inferableOp_eq_self U_M unboundedWitnessBasis (fun n ↦ (n + 1 : ℝ)),
    fun n ↦ inferableOp_apply_basis U_M unboundedWitnessBasis _ n, hnot, ?_⟩
  intro htop
  exact hnot (by rw [htop]; trivial)

end UnboundedInferableOpWitness

end Papers.arxiv_2208_02156
