module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borong Zhang, Leonardo Zepeda-Núñez, Qin
   Li, "Solving the Wide-band Inverse Scattering Problem via Equivariant Neural Networks",
   arXiv:2212.06068 (v3), https://arxiv.org/abs/2212.06068, DOI:
   https://doi.org/10.1016/j.cam.2024.116050. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2212_06068.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous Helmholtz Scattering, Born Back-Scattering, Equivariances, and Tikhonov Inversion

Continuous 2D Helmholtz and scattered-wave PDEs, 2D Sommerfeld radiation condition, linearized
Born forward operator $F^\omega$ and Fubini adjoint $(F^\omega)^*$, polar oscillatory-kernel
factorization, continuous rotational and translational equivariances, operator Tikhonov
equivariance, and multi-frequency Tikhonov filtered back-projection from Sections 2, 2.1, 2.3,
2.4, and 3 of Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li (`arXiv:2212.06068v3`,
`revision_clean.tex`).

## Main declarations

* Section 2 PDE, domain & circle data: `refractiveIndex`, `SolvesHelmholtz`, `incidentPlaneWave`,
  `solvesHelmholtz_incidentPlaneWave`, `SolvesScatteredHelmholtz`,
  `solvesScatteredHelmholtz_sub_incident_iff`, `SatisfiesSommerfeld2D`, `unitCircleVec`,
  `polarVec`, `physicalDomainSquare`, `closedBall_half_subset_physicalDomainSquare`,
  `physicalDomainSquare_subset_closedBall_sqrt_two`, `physicalDomainSquare_not_subset_closedBall`,
  `bornNormConst`, `circleFarField`, `normalizedFarField`, `nonlinearMismatchObj`.
* Sections 2.1, 2.3 & 2.4 Born operators & equivariances: `bornForwardOp`,
  `bornForwardOp_real_conj_swap`, `bornBackScatterOp`, `bornForwardOp_adjoint_duality`,
  `oscillatoryKernel`, `bornBackScatterOp_polar_eq`, `rotateData`, `bornBackScatterOp_rotateData`,
  `normalConvKernel`, `normalConvKernel_eq_norm_sq`, `bornNormalOp_eq_convolution`,
  `bornNormalOp_translate`.
* Sections 2.1, 2.2, 2.4 & 3 Least-squares & Tikhonov inversion:
  `isMinOn_leastSquares_iff_normalEq`, `isMinOn_singleFreqTikhonov_iff_backProjection`,
  `tikhonovNormalEquiv_symm_commute_isometry`, `multiFreqTikhonovObj`, `multiFreqNormalOp`,
  `isMinOn_multiFreqTikhonovObj_iff_normalEq`, `existsUnique_isMinOn_multiFreqTikhonovObj`,
  `isMinOn_multiFreqTikhonovObj_sum_tikhonovOp_of_unique`, `multiFreq_sum_tikhonovOp_not_isMinOn`.

## Source correspondence (`revision_clean.tex`)

* `\label{eqn:helmholtz}`, `\label{eqn:theta}` (lines 196–248, 261,
  290–326): `refractiveIndex`–`nonlinearMismatchObj`.
* `\label{eqn:F}`, `\label{eqn:def_equi}`
  (lines 258–260, 301–304, 342–418, 648–651): `bornForwardOp`–`bornNormalOp_translate`.
* `\label{eqn:eta_linear_cont}`, and Section 3 loss (lines 263–277, 332–338, 417–418,
  565–571): `isMinOn_leastSquares_iff_normalEq`–`multiFreq_sum_tikhonovOp_not_isMinOn`.

## Formalization Notes

* Line 322 writes $\Omega \subset B_{1/2}(0)$ for $\Omega = [-0.5, 0.5]^2 \subset \mathbb{R}^2$;
  in the Euclidean norm, $(1/2, 1/2) \in \Omega$ has norm $\sqrt{2}/2 > 1/2$
  (`physicalDomainSquare_not_subset_closedBall`), while $B_{1/2}(0) \subseteq \Omega \subseteq
  \overline{B}_{\sqrt{2}/2}(0)$ (`closedBall_half_subset_physicalDomainSquare`,
  `physicalDomainSquare_subset_closedBall_sqrt_two`).
* Line 570 writes $\eta^* = \sum_{\omega \in \bar{\Omega}} ((F^\omega)^* F^\omega + \epsilon I)^{-1}
  (F^\omega)^* \Lambda^\omega$ for the minimizer of line 566. This holds when $|\bar{\Omega}| = 1$
  (`isMinOn_multiFreqTikhonovObj_sum_tikhonovOp_of_unique`), whereas for $|\bar{\Omega}| \ge 2$ the
  normal equation is $(\sum_{\omega \in \bar{\Omega}} (F^\omega)^* F^\omega + \epsilon I)\eta^*
  = \sum_{\omega \in \bar{\Omega}} (F^\omega)^* \Lambda^\omega$
  (`isMinOn_multiFreqTikhonovObj_iff_normalEq`; counterexample
  `multiFreq_sum_tikhonovOp_not_isMinOn`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Laplacian Convolution

namespace Papers.arxiv_2212_06068

/-! ### 1. Helmholtz Equation, Incident Plane Wave & Scattered Wave PDE -/

section HelmholtzPDE

/-- Refractive index $n(\bm{x}) = 1 + \eta(\bm{x})$ (Section 2, line 201). -/
def refractiveIndex (η : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + η x
theorem refractiveIndex_def (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    refractiveIndex η = fun x ↦ 1 + η x := by rfl
@[simp, grind =] theorem refractiveIndex_apply (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : refractiveIndex η x = 1 + η x := by rfl
/-- Homogeneous background medium $\eta = 0$ has unit refractive index $n(\bm{x}) = 1$. -/
theorem refractiveIndex_zero (x : EuclideanSpace ℝ (Fin 2)) :
    refractiveIndex 0 x = 1 := by simp [refractiveIndex]

/-- Pointwise Helmholtz equation $\Delta u(\bm{x}) + \omega^2 n(\bm{x}) u(\bm{x}) = 0$
(`\label{eqn:helmholtz}`, line 199). -/
def SolvesHelmholtz (ω : ℝ) (n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Δ u x + ((ω ^ 2 * n x : ℝ) : ℂ) * u x = 0
theorem solvesHelmholtz_def (ω : ℝ) (n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    SolvesHelmholtz ω n u x = (Δ u x + ((ω ^ 2 * n x : ℝ) : ℂ) * u x = 0) := by rfl
@[simp, grind =] theorem solvesHelmholtz_iff (ω : ℝ) (n : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    SolvesHelmholtz ω n u x ↔ Δ u x + ((ω ^ 2 * n x : ℝ) : ℂ) * u x = 0 := by rfl

/-- Probing incident plane wave $u^{\mathrm{in}}(\bm{x}) =
e^{\mathrm{i} \omega \bm{s} \cdot \bm{x}}$ (line 205). -/
noncomputable def incidentPlaneWave (ω : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((ω * ⟪s, x⟫_ℝ : ℝ) : ℂ))
theorem incidentPlaneWave_def (ω : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave ω s = fun x ↦ Complex.exp (Complex.I * ((ω * ⟪s, x⟫_ℝ : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem incidentPlaneWave_apply (ω : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave ω s x = Complex.exp (Complex.I * ((ω * ⟪s, x⟫_ℝ : ℝ) : ℂ)) := by rfl

private noncomputable def planeWavePhaseCLM (ω : ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (Complex.I * (ω : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ s))
private lemma incidentPlaneWave_eq_exp_clm (ω : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave ω s = fun x ↦ Complex.exp (planeWavePhaseCLM ω s x) := by
  funext x; simp only [incidentPlaneWave, planeWavePhaseCLM, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  push_cast; ring_nf
private lemma contDiff_incidentPlaneWave_any (ω : ℝ) (s : EuclideanSpace ℝ (Fin 2))
    (n : WithTop ℕ∞) : ContDiff ℝ n (incidentPlaneWave ω s) := by
  rw [incidentPlaneWave_eq_exp_clm]; exact (planeWavePhaseCLM ω s).contDiff.cexp

/-- Unit modulus $|u^{\mathrm{in}}(\bm{x})| = 1$ of `incidentPlaneWave ω s` at every $\bm{x}$. -/
theorem norm_incidentPlaneWave (ω : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    ‖incidentPlaneWave ω s x‖ = 1 := by
  rw [incidentPlaneWave_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Smoothness ($C^\infty$) of `incidentPlaneWave ω s` on $\mathbb{R}^2$. -/
theorem contDiff_incidentPlaneWave (ω : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (incidentPlaneWave ω s) := contDiff_incidentPlaneWave_any ω s (⊤ : ℕ∞)

/-- Laplacian $\Delta u^{\mathrm{in}}(\bm{x}) = -\omega^2 \|\bm{s}\|^2 u^{\mathrm{in}}(\bm{x})$. -/
theorem laplacian_incidentPlaneWave (ω : ℝ) (s x : EuclideanSpace ℝ (Fin 2)) :
    Δ (incidentPlaneWave ω s) x =
      -(((ω ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) * incidentPlaneWave ω s x) := by
  set L := planeWavePhaseCLM ω s; set u := incidentPlaneWave ω s
  have hu_eq : u = fun y ↦ Complex.exp (L y) := incidentPlaneWave_eq_exp_clm ω s
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (((contDiff_incidentPlaneWave_any ω s 2).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero) x
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf]
  have hfd1 : ∀ y, fderiv ℝ u y = Complex.exp (L y) • L := fun y ↦ by
    rw [hu_eq]; exact L.hasFDerivAt.cexp.fderiv
  have hfd2 : ∀ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) =
      (L (b i)) ^ 2 * u x := fun i ↦ by
    have hfun : (fun y ↦ fderiv ℝ u y (b i)) = L (b i) • fun y ↦ Complex.exp (L y) := by
      funext y; simp [hfd1 y, smul_eq_mul, mul_comm]
    rw [hfun, (L.hasFDerivAt.cexp.const_smul (L (b i))).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hu_eq]; ring
  simp_rw [hfd2, ← Finset.sum_mul]
  have hterm : ∀ i : Fin 2, (L (b i)) ^ 2 = -((ω ^ 2 * ⟪s, b i⟫_ℝ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    simp only [L, planeWavePhaseCLM, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    calc (Complex.I * (ω : ℂ) * (⟪s, b i⟫_ℝ : ℂ)) ^ 2
        = Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (⟪s, b i⟫_ℝ : ℂ) ^ 2) := by ring
      _ = -((ω ^ 2 * ⟪s, b i⟫_ℝ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum,
    b.sum_sq_inner_left s, neg_mul]

/-- For unit $\|\bm{s}\| = 1$, `incidentPlaneWave ω s` is $C^\infty$ and solves the homogeneous
Helmholtz equation with $n \equiv 1$ (`\label{eqn:helmholtz}`, line 211). -/
theorem solvesHelmholtz_incidentPlaneWave (ω : ℝ) {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ (⊤ : ℕ∞) (incidentPlaneWave ω s) ∧
      SolvesHelmholtz ω (fun _ ↦ 1) (incidentPlaneWave ω s) x :=
  ⟨contDiff_incidentPlaneWave ω s, by
    rw [solvesHelmholtz_iff, laplacian_incidentPlaneWave, hs]; push_cast; ring⟩

/-- Scattered-wave PDE $\Delta u^{\mathrm{sc}}(\bm{x}) + \omega^2 (1 + \eta(\bm{x}))
u^{\mathrm{sc}}(\bm{x}) = -\omega^2 \eta(\bm{x}) u^{\mathrm{in}}(\bm{x})$
(`\label{eqn:scattereqn}`, line 214). -/
def SolvesScatteredHelmholtz (ω : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (u_sc : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Δ u_sc x + ((ω ^ 2 * (1 + η x) : ℝ) : ℂ) * u_sc x =
    -(((ω ^ 2 * η x : ℝ) : ℂ) * incidentPlaneWave ω s x)
theorem solvesScatteredHelmholtz_def (ω : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (u_sc : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : SolvesScatteredHelmholtz ω η s u_sc x =
      (Δ u_sc x + ((ω ^ 2 * (1 + η x) : ℝ) : ℂ) * u_sc x =
        -(((ω ^ 2 * η x : ℝ) : ℂ) * incidentPlaneWave ω s x)) := by rfl
@[simp, grind =] theorem solvesScatteredHelmholtz_iff (ω : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (u_sc : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : SolvesScatteredHelmholtz ω η s u_sc x ↔
      Δ u_sc x + ((ω ^ 2 * (1 + η x) : ℝ) : ℂ) * u_sc x =
        -(((ω ^ 2 * η x : ℝ) : ℂ) * incidentPlaneWave ω s x) := by rfl

/-- Equivalence between `SolvesHelmholtz ω (refractiveIndex η) u x` and `SolvesScatteredHelmholtz`
for $u^{\mathrm{sc}} = u - u^{\mathrm{in}}$ when $\|\bm{s}\| = 1$. -/
theorem solvesScatteredHelmholtz_sub_incident_iff (ω : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    {s : EuclideanSpace ℝ (Fin 2)} (hs : ‖s‖ = 1) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    SolvesScatteredHelmholtz ω η s (fun y ↦ u y - incidentPlaneWave ω s y) x ↔
      SolvesHelmholtz ω (refractiveIndex η) u x := by
  have hlap := hu.laplacian_sub (contDiff_incidentPlaneWave_any ω s 2).contDiffAt
  have hin := (solvesHelmholtz_iff ω (fun _ ↦ 1) (incidentPlaneWave ω s) x).mp
    (solvesHelmholtz_incidentPlaneWave ω hs x).2
  change SolvesScatteredHelmholtz ω η s (u - incidentPlaneWave ω s) x ↔ _
  rw [solvesScatteredHelmholtz_iff, solvesHelmholtz_iff, refractiveIndex_apply, hlap, Pi.sub_apply]
  push_cast at hin ⊢
  exact ⟨fun h ↦ by linear_combination h + hin, fun h ↦ by linear_combination h - hin⟩

/-- Two-dimensional Sommerfeld radiation condition (`\label{eqn:scattereqn}`, lines 215–216). -/
def SatisfiesSommerfeld2D (ω : ℝ) (u_sc : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ r ≥ R₀, ∀ dir : EuclideanSpace ℝ (Fin 2), ‖dir‖ = 1 →
    ‖deriv (fun ρ : ℝ ↦ u_sc (ρ • dir)) r - Complex.I * (ω : ℂ) * u_sc (r • dir)‖ ≤
      C * r ^ (-(3 / 2 : ℝ))
theorem satisfiesSommerfeld2D_def (ω : ℝ) (u_sc : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesSommerfeld2D ω u_sc = (∃ C ≥ (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ r ≥ R₀,
      ∀ dir : EuclideanSpace ℝ (Fin 2), ‖dir‖ = 1 →
        ‖deriv (fun ρ : ℝ ↦ u_sc (ρ • dir)) r - Complex.I * (ω : ℂ) * u_sc (r • dir)‖ ≤
          C * r ^ (-(3 / 2 : ℝ))) := by rfl
@[simp] theorem satisfiesSommerfeld2D_zero (ω : ℝ) : SatisfiesSommerfeld2D ω 0 :=
  ⟨0, le_rfl, 1, one_pos, fun _ _ _ _ ↦ by simp⟩

/-- Unit circle vector $\bm{r}(\theta) = (\cos\theta, \sin\theta) \in \mathbb{S}^1$ (line 292). -/
noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
theorem unitCircleVec_def (θ : ℝ) :
    unitCircleVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
theorem periodic_unitCircleVec : Function.Periodic unitCircleVec (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [unitCircleVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
@[simp] theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  have hsq : ‖unitCircleVec θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [unitCircleVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCircleVec θ)]

/-- Polar point $\bm{y}(\theta, \rho) = (\rho\cos\theta, \rho\sin\theta)$ (line 362). -/
noncomputable def polarVec (θ ρ : ℝ) : EuclideanSpace ℝ (Fin 2) := ρ • unitCircleVec θ
theorem polarVec_def (θ ρ : ℝ) : polarVec θ ρ = ρ • unitCircleVec θ := by rfl
@[simp, grind =] theorem polarVec_apply (θ ρ : ℝ) (i : Fin 2) :
    polarVec θ ρ i = ρ * unitCircleVec θ i := by rfl

/-- Green's function normalization constant $C_{\mathrm{nor}}$ (line 261). -/
noncomputable def bornNormConst (ω R : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt (8 * Real.pi * ω) : ℂ) *
    (ω : ℂ) ^ 2 * (Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ)) / (Real.sqrt R : ℂ))
theorem bornNormConst_def (ω R : ℝ) : bornNormConst ω R =
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt (8 * Real.pi * ω) : ℂ) *
      (ω : ℂ) ^ 2 * (Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ)) / (Real.sqrt R : ℂ)) := by rfl

/-- Modulus and non-vanishing of `bornNormConst ω R` for $\omega > 0$ and $R > 0$. -/
theorem norm_bornNormConst {ω R : ℝ} (hω : 0 < ω) (hR : 0 < R) :
    ‖bornNormConst ω R‖ = ω ^ 2 / (Real.sqrt (8 * Real.pi * ω) * Real.sqrt R) := by
  have he1 : ‖Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have he2 : ‖Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h8 : 0 < Real.sqrt (8 * Real.pi * ω) := Real.sqrt_pos.mpr (by positivity)
  have hRs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  rw [bornNormConst_def]; simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, he1, he2,
    Real.norm_of_nonneg hω.le, Real.norm_of_nonneg h8.le, Real.norm_of_nonneg hRs.le]; ring

theorem bornNormConst_ne_zero {ω R : ℝ} (hω : 0 < ω) (hR : 0 < R) :
    bornNormConst ω R ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_bornNormConst hω hR]
  have : 0 < 8 * Real.pi * ω := by positivity
  positivity

/-- Circle measurement $\Lambda^\omega(\bm{s}, \bm{r}) = u^{\mathrm{sc}}(R\bm{r}; \bm{s})$
(`\label{eq:far_field_pattern}`, line 229). -/
def circleFarField (R : ℝ) (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (s r : EuclideanSpace ℝ (Fin 2)) : ℂ := u_sc s (R • r)
theorem circleFarField_def (R : ℝ)
    (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    circleFarField R u_sc = fun s r ↦ u_sc s (R • r) := by rfl
@[simp, grind =] theorem circleFarField_apply (R : ℝ)
    (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (s r : EuclideanSpace ℝ (Fin 2)) : circleFarField R u_sc s r = u_sc s (R • r) := by rfl

/-- Normalized far-field pattern $\Lambda_{\mathrm{nor}}^\omega(r, s) =
u^{\mathrm{sc}}(R\bm{r}; \bm{s}) / C_{\mathrm{nor}}$ (`\label{eqn:normalized}`, line 296). -/
noncomputable def normalizedFarField (ω R : ℝ)
    (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) (r s : ℝ) : ℂ :=
  circleFarField R u_sc (unitCircleVec s) (unitCircleVec r) / bornNormConst ω R
theorem normalizedFarField_def (ω R : ℝ)
    (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    normalizedFarField ω R u_sc = fun r s ↦
      circleFarField R u_sc (unitCircleVec s) (unitCircleVec r) / bornNormConst ω R := by rfl
@[simp, grind =] theorem normalizedFarField_apply (ω R : ℝ)
    (u_sc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) (r s : ℝ) :
    normalizedFarField ω R u_sc r s =
      u_sc (unitCircleVec s) (R • unitCircleVec r) / bornNormConst ω R := by rfl

/-- Physical square domain $\Omega = [-0.5, 0.5]^2 \subset \mathbb{R}^2$ (Section 2.2, line 322). -/
def physicalDomainSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}

theorem mem_physicalDomainSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ physicalDomainSquare ↔
      (-1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2) ∧ (-1 / 2 ≤ x 1 ∧ x 1 ≤ 1 / 2) := by rfl

/-- Inscribed Euclidean disk inclusion $\overline{B}_{1/2}(0) \subseteq [-0.5, 0.5]^2$. -/
theorem closedBall_half_subset_physicalDomainSquare :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ physicalDomainSquare := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hnorm : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hnorm
  rw [mem_physicalDomainSquare_iff]
  exact ⟨⟨by nlinarith [sq_nonneg (x.ofLp 1)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩,
    ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 0)]⟩⟩

/-- Circumscribed Euclidean disk inclusion $[-0.5, 0.5]^2 \subseteq \overline{B}_{\sqrt{2}/2}(0)$
(repairing line 322's $\Omega \subset B_{1/2}(0)$). -/
theorem physicalDomainSquare_subset_closedBall_sqrt_two :
    physicalDomainSquare ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2 / 2) := by
  intro x hx; rw [mem_physicalDomainSquare_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : x.ofLp 0 ^ 2 ≤ 1 / 4 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x.ofLp 1 ^ 2 ≤ 1 / 4 := by nlinarith [hx.2.1, hx.2.2]
    linarith
  nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]

/-- Compiled-source discrepancy witness for line 322: the corner $(1/2, 1/2) \in [-0.5, 0.5]^2$
lies outside $\overline{B}_{1/2}(0)$ (and hence outside $B_{1/2}(0)$). -/
theorem physicalDomainSquare_not_subset_closedBall :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    c ∈ physicalDomainSquare ∧ c ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∧
      ¬ (physicalDomainSquare ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
  intro c
  have hc_mem : c ∈ physicalDomainSquare := by
    rw [mem_physicalDomainSquare_iff]; simp [c]; norm_num
  have hc_norm : ‖c‖ ^ 2 = 1 / 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [c]; norm_num
  have hc_not : c ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]; intro hle
    nlinarith [norm_nonneg c]
  exact ⟨hc_mem, hc_not, fun hsub ↦ hc_not (Metric.ball_subset_closedBall (hsub hc_mem))⟩

/-- Multi-frequency nonlinear PDE-constrained data-mismatch objective
$\sum_{\omega \in \bar{\Omega}} \|\mathcal{F}^\omega[\nu] - \Lambda^\omega\|^2$
(`\label{eq:inv_problem}`, line 246). -/
def nonlinearMismatchObj {α ι K : Type*} [Fintype ι] [SeminormedAddCommGroup K]
    (ℱ : ι → α → K) (Λ : ι → K) (ν : α) : ℝ :=
  ∑ ω : ι, ‖ℱ ω ν - Λ ω‖ ^ 2

theorem nonlinearMismatchObj_def {α ι K : Type*} [Fintype ι] [SeminormedAddCommGroup K]
    (ℱ : ι → α → K) (Λ : ι → K) (ν : α) :
    nonlinearMismatchObj ℱ Λ ν = ∑ ω : ι, ‖ℱ ω ν - Λ ω‖ ^ 2 := by rfl

end HelmholtzPDE

/-! ### 2. Born Operator, Fubini Adjoint, Polar Factorization & Continuous Equivariances -/

section BornOperators

/-- Normalized linearized Born forward operator $(F^\omega \eta)(r, s) =
\int_\Omega e^{-\mathrm{i}\omega (\bm{r} - \bm{s}) \cdot \bm{y}} \eta(\bm{y})\, d\bm{y}$
(`\label{eqn:F}`, lines 259, 303). -/
noncomputable def bornForwardOp (ω : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (η : EuclideanSpace ℝ (Fin 2) → ℂ) (r s : ℝ) : ℂ :=
  ∫ y in Ω, Complex.exp (-(Complex.I *
    ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ))) * η y
theorem bornForwardOp_def (ω : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (η : EuclideanSpace ℝ (Fin 2) → ℂ) : bornForwardOp ω Ω η = fun r s ↦ ∫ y in Ω,
      Complex.exp (-(Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ))) *
        η y := by rfl
@[simp, grind =] theorem bornForwardOp_apply (ω : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (η : EuclideanSpace ℝ (Fin 2) → ℂ) (r s : ℝ) : bornForwardOp ω Ω η r s = ∫ y in Ω,
      Complex.exp (-(Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ))) *
        η y := by rfl

/-- Zero-extension identity reducing integration over $\Omega$ to $\mathbb{R}^2$ (line 417). -/
theorem bornForwardOp_eq_univ_indicator (ω : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (η : EuclideanSpace ℝ (Fin 2) → ℂ) (r s : ℝ) :
    bornForwardOp ω Ω η r s = bornForwardOp ω Set.univ (Ω.indicator η) r s := by
  simp only [bornForwardOp_apply, Measure.restrict_univ, ← integral_indicator hΩ]
  congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [hy]

/-- Hermitian reciprocity of the linearized Born forward operator for real-valued media
$\eta : \mathbb{R}^2 \to \mathbb{R}$: $(F^\omega \eta)(s, r) = \overline{(F^\omega \eta)(r, s)}$. -/
theorem bornForwardOp_real_conj_swap (ω : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (r s : ℝ) :
    bornForwardOp ω Ω (fun y ↦ (η y : ℂ)) s r =
      star (bornForwardOp ω Ω (fun y ↦ (η y : ℂ)) r s) := by
  rw [bornForwardOp_apply, bornForwardOp_apply, Complex.star_def, ← integral_conj]
  congr 1; ext y; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp [inner_sub_left]; ring

/-- Continuous back-scattering operator $((F^\omega)^* \Lambda)(\bm{y}) =
\int_0^{2\pi} \int_0^{2\pi} e^{\mathrm{i}\omega (\bm{r} - \bm{s}) \cdot \bm{y}}
\Lambda(r, s)\, ds\, dr$ (`\label{eqn:F_ast}`, line 358). -/
noncomputable def bornBackScatterOp (ω : ℝ) (Λ : ℝ → ℝ → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ)) * Λ r s
theorem bornBackScatterOp_def (ω : ℝ) (Λ : ℝ → ℝ → ℂ) : bornBackScatterOp ω Λ = fun y ↦
    ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ)) *
        Λ r s := by rfl
@[simp, grind =] theorem bornBackScatterOp_apply (ω : ℝ) (Λ : ℝ → ℝ → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) : bornBackScatterOp ω Λ y =
      ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ)) *
          Λ r s := by rfl

private lemma continuous_unitCircleVec : Continuous unitCircleVec := by
  have heq : unitCircleVec = fun θ ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![Real.cos θ, Real.sin θ] := rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma norm_exp_neg_I_mul_real (t : ℝ) :
    ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
private lemma star_exp_I_mul_real (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

/-- Fubini adjointness identity $\langle \eta, (F^\omega)^* \Lambda \rangle_\Omega =
\langle F^\omega \eta, \Lambda \rangle_{[0, 2\pi]^2}$ (`lines 349–354`). -/
theorem bornForwardOp_adjoint_duality (ω : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℂ} {Λ : ℝ → ℝ → ℂ} (hη : IntegrableOn η Ω volume)
    (hΛ : IntegrableOn (Function.uncurry Λ)
      (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) volume) :
    ∫ y in Ω, η y * star (bornBackScatterOp ω Λ y) =
      ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
        bornForwardOp ω Ω η r s * star (Λ r s) := by
  set I := Set.Ioc (0 : ℝ) (2 * Real.pi); have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set μΩ := volume.restrict Ω; set μI := volume.restrict I
  have hΛ_prod : Integrable (Function.uncurry Λ) (μI.prod μI) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΛ
  have hΛ_star : Integrable (fun p : ℝ × ℝ ↦ star (Λ p.1 p.2)) (μI.prod μI) :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp hΛ_prod
  let φ : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) → ℂ := fun z ↦
    Complex.exp (-(Complex.I * ((ω * ⟪unitCircleVec z.2.1 - unitCircleVec z.2.2, z.1⟫_ℝ : ℝ) : ℂ)))
  have hφ_cont : Continuous φ := Complex.continuous_exp.comp (Continuous.neg (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Continuous.inner
      ((continuous_unitCircleVec.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_unitCircleVec.comp (continuous_snd.comp continuous_snd))) continuous_fst)))))
  have hG_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      φ z * (η z.1 * star (Λ z.2.1 z.2.2))) (μΩ.prod (μI.prod μI)) :=
    (Integrable.mul_prod hη hΛ_star).bdd_mul hφ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_exp_neg_I_mul_real _).le)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℂ := fun y p ↦ φ (y, p) * (η y * star (Λ p.1 p.2))
  have hlhs_pt : ∀ y, η y * star (bornBackScatterOp ω Λ y) = ∫ p, G y p ∂(μI.prod μI) := fun y ↦ by
    have hφy : Continuous (fun p : ℝ × ℝ ↦ φ (y, p)) :=
      hφ_cont.comp (continuous_const.prodMk continuous_id)
    have hy_int := hΛ_star.bdd_mul hφy.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_exp_neg_I_mul_real _).le)
    simp only [bornBackScatterOp_apply, intervalIntegral.integral_of_le h2pi]
    change η y * star (∫ r, ∫ s, _ ∂μI ∂μI) = _; rw [Complex.star_def, ← integral_conj]
    simp_rw [← integral_conj, map_mul, ← Complex.star_def, star_exp_I_mul_real]
    rw [← integral_const_mul, integral_prod _
      (by simpa [G, mul_left_comm (η y)] using hy_int.const_mul (η y))]
    congr 1; ext r; rw [← integral_const_mul]; congr 1; ext s; simp [G, φ, mul_left_comm]
  simp_rw [hlhs_pt]; change ∫ y, (∫ p, G y p ∂(μI.prod μI)) ∂μΩ = _
  have hp_int : Integrable (fun p : ℝ × ℝ ↦ ∫ y, G y p ∂μΩ) (μI.prod μI) := by
    simpa [G] using hG_int.swap.integral_prod_left
  rw [integral_integral_swap hG_int, integral_prod _ hp_int]
  have hrhs_pt : ∀ p : ℝ × ℝ, (∫ y, G y p ∂μΩ) = bornForwardOp ω Ω η p.1 p.2 * star (Λ p.1 p.2) :=
    fun p ↦ by simp only [G, φ, bornForwardOp_apply]; simp_rw [← mul_assoc, integral_mul_const]; rfl
  simp_rw [hrhs_pt, intervalIntegral.integral_of_le h2pi]; rfl

/-- Continuous oscillatory kernel $K^\omega(\rho, t) = e^{-\mathrm{i}\omega\rho\cos t}$
(`\label{eqn:kernal}`, line 378). -/
noncomputable def oscillatoryKernel (ω ρ t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ)))
theorem oscillatoryKernel_def (ω ρ : ℝ) : oscillatoryKernel ω ρ =
    fun t ↦ Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ))) := by rfl
@[simp, grind =] theorem oscillatoryKernel_apply (ω ρ t : ℝ) :
    oscillatoryKernel ω ρ t =
      Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ))) := by rfl
theorem periodic_oscillatoryKernel (ω ρ : ℝ) :
    Function.Periodic (oscillatoryKernel ω ρ) (2 * Real.pi) := fun t ↦ by
  simp [oscillatoryKernel, Real.cos_add_two_pi]
theorem star_oscillatoryKernel (ω ρ t : ℝ) :
    star (oscillatoryKernel ω ρ t) =
      Complex.exp (Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ)) := by
  rw [oscillatoryKernel_apply, ← star_exp_I_mul_real, star_star]

/-- Euler decomposition $K^\omega(\rho, t) = \cos(\rho\omega\cos t) -
\mathrm{i}\sin(\rho\omega\cos t)$ (`\label{eqn:KCS}`, lines 649–650). -/
theorem oscillatoryKernel_eq_cos_sub_I_sin (ω ρ t : ℝ) : oscillatoryKernel ω ρ t =
    (Real.cos (ρ * ω * Real.cos t) : ℂ) -
      Complex.I * (Real.sin (ρ * ω * Real.cos t) : ℂ) := by
  rw [oscillatoryKernel_apply]
  have harg : -(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ)) =
      ((-(ρ * ω * Real.cos t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Agreement between discrete `helmholtzKernel` (`Defs.lean`) and `oscillatoryKernel`. -/
theorem helmholtzKernel_apply_eq_oscillatoryKernel {n_sc n_rho : ℕ} (ω : ℝ)
    (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) (m : Fin n_sc) (n : Fin n_rho) :
    helmholtzKernel ω ρ t m n = oscillatoryKernel ω (ρ n) (t m) := by
  rw [helmholtzKernel_apply, oscillatoryKernel_apply]; ring_nf

/-- Polar phase identity $(\bm{r} - \bm{s}) \cdot (\rho\cos\theta, \rho\sin\theta) =
\rho (\cos(r - \theta) - \cos(s - \theta))$ (line 365). -/
theorem inner_unitCircleVec_sub_polarVec (r s θ ρ : ℝ) :
    ⟪unitCircleVec r - unitCircleVec s, polarVec θ ρ⟫_ℝ =
      ρ * (Real.cos (r - θ) - Real.cos (s - θ)) := by
  have hsingle : ∀ α : ℝ, ⟪unitCircleVec α, unitCircleVec θ⟫_ℝ = Real.cos (α - θ) := fun α ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]; simp [unitCircleVec]; ring
  rw [polarVec_def, inner_smul_right, inner_sub_left, hsingle r, hsingle s]

private lemma intervalIntegral_periodic_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f (x - θ)) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub,
    show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, hf.intervalIntegral_add_eq (-θ) 0, zero_add]

/-- Polar two-integral factorization of $(F^\omega)^* \Lambda$ for $2\pi$-biperiodic $\Lambda$
(`\label{FIO}`, lines 370–373). -/
theorem bornBackScatterOp_polar_eq (ω : ℝ) {Λ : ℝ → ℝ → ℂ}
    (hper₁ : ∀ r s, Λ (r + 2 * Real.pi) s = Λ r s)
    (hper₂ : ∀ r s, Λ r (s + 2 * Real.pi) = Λ r s) (θ ρ : ℝ) :
    bornBackScatterOp ω Λ (polarVec θ ρ) =
      ∫ r in (0 : ℝ)..(2 * Real.pi), star (oscillatoryKernel ω ρ r) *
        (∫ s in (0 : ℝ)..(2 * Real.pi), oscillatoryKernel ω ρ s * Λ (r + θ) (s + θ)) := by
  rw [bornBackScatterOp_apply]
  have hexp : ∀ r s : ℝ, Complex.exp (Complex.I *
      ((ω * ⟪unitCircleVec r - unitCircleVec s, polarVec θ ρ⟫_ℝ : ℝ) : ℂ)) =
        star (oscillatoryKernel ω ρ (r - θ)) * oscillatoryKernel ω ρ (s - θ) := fun r s ↦ by
    rw [inner_unitCircleVec_sub_polarVec, star_oscillatoryKernel, oscillatoryKernel_apply,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hinner : ∀ r : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I *
        ((ω * ⟪unitCircleVec r - unitCircleVec s, polarVec θ ρ⟫_ℝ : ℝ) : ℂ)) * Λ r s) =
      star (oscillatoryKernel ω ρ (r - θ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi), oscillatoryKernel ω ρ s * Λ r (s + θ) := fun r ↦ by
    simp_rw [hexp r, mul_assoc, intervalIntegral.integral_const_mul]; congr 1
    let gs : ℝ → ℂ := fun u ↦ oscillatoryKernel ω ρ u * Λ r (u + θ)
    have hgs_per : Function.Periodic gs (2 * Real.pi) := fun u ↦ by
      simp only [gs, periodic_oscillatoryKernel ω ρ u,
        show u + 2 * Real.pi + θ = (u + θ) + 2 * Real.pi by ring, hper₂]
    simp_rw [show ∀ s, oscillatoryKernel ω ρ (s - θ) * Λ r s = gs (s - θ) from fun s ↦ by simp [gs]]
    exact intervalIntegral_periodic_shift hgs_per θ
  simp_rw [hinner]
  let gr : ℝ → ℂ := fun u ↦ star (oscillatoryKernel ω ρ u) *
    ∫ s in (0 : ℝ)..(2 * Real.pi), oscillatoryKernel ω ρ s * Λ (u + θ) (s + θ)
  have hgr_per : Function.Periodic gr (2 * Real.pi) := fun u ↦ by
    simp only [gr, periodic_oscillatoryKernel ω ρ u,
      show u + 2 * Real.pi + θ = (u + θ) + 2 * Real.pi by ring, hper₁]
  simp_rw [show ∀ r, (star (oscillatoryKernel ω ρ (r - θ)) *
    ∫ s in (0 : ℝ)..(2 * Real.pi), oscillatoryKernel ω ρ s * Λ r (s + θ)) = gr (r - θ) from
    fun r ↦ by simp [gr]]
  exact intervalIntegral_periodic_shift hgr_per θ

/-- Angular rotation operator $\mathcal{R}_\varphi[\Lambda](r, s) = \Lambda(r - \varphi,
s - \varphi)$ (line 386). -/
def rotateData (φ : ℝ) (Λ : ℝ → ℝ → ℂ) (r s : ℝ) : ℂ := Λ (r - φ) (s - φ)
theorem rotateData_def (φ : ℝ) (Λ : ℝ → ℝ → ℂ) :
    rotateData φ Λ = fun r s ↦ Λ (r - φ) (s - φ) := by rfl
@[simp, grind =] theorem rotateData_apply (φ : ℝ) (Λ : ℝ → ℝ → ℂ) (r s : ℝ) :
    rotateData φ Λ r s = Λ (r - φ) (s - φ) := by rfl

/-- Continuous rotational equivariance of $(F^\omega)^*$ in polar coordinates
(`\label{eqn:def_equi}`, lines 390–400). -/
theorem bornBackScatterOp_rotateData (ω φ : ℝ) {Λ : ℝ → ℝ → ℂ}
    (hper₁ : ∀ r s, Λ (r + 2 * Real.pi) s = Λ r s)
    (hper₂ : ∀ r s, Λ r (s + 2 * Real.pi) = Λ r s) (θ ρ : ℝ) :
    bornBackScatterOp ω (rotateData φ Λ) (polarVec θ ρ) =
      bornBackScatterOp ω Λ (polarVec (θ - φ) ρ) := by
  have hr₁ : ∀ r s, rotateData φ Λ (r + 2 * Real.pi) s = rotateData φ Λ r s := fun r s ↦ by
    simp only [rotateData_apply, show r + 2 * Real.pi - φ = (r - φ) + 2 * Real.pi by ring, hper₁]
  have hr₂ : ∀ r s, rotateData φ Λ r (s + 2 * Real.pi) = rotateData φ Λ r s := fun r s ↦ by
    simp only [rotateData_apply, show s + 2 * Real.pi - φ = (s - φ) + 2 * Real.pi by ring, hper₂]
  rw [bornBackScatterOp_polar_eq ω hr₁ hr₂ θ ρ, bornBackScatterOp_polar_eq ω hper₁ hper₂ (θ - φ) ρ]
  congr 1; ext r; congr 2; ext s; congr 1; simp only [rotateData_apply]; ring_nf

/-- Normal-operator convolution kernel $p(\bm{z}) =
\int_0^{2\pi} \int_0^{2\pi} e^{\mathrm{i}\omega (\bm{r} - \bm{s}) \cdot \bm{z}}\, ds\, dr$
(line 415). -/
noncomputable def normalConvKernel (ω : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, z⟫_ℝ : ℝ) : ℂ))
theorem normalConvKernel_def (ω : ℝ) : normalConvKernel ω = fun z ↦
    ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, z⟫_ℝ : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem normalConvKernel_apply (ω : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    normalConvKernel ω z = ∫ r in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, z⟫_ℝ : ℝ) : ℂ)) := by rfl

/-- Nonnegative real-valued factorization $p(\bm{z}) =
\left|\int_0^{2\pi} e^{\mathrm{i}\omega \bm{r} \cdot \bm{z}}\, dr\right|^2$. -/
theorem normalConvKernel_eq_norm_sq (ω : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    normalConvKernel ω z = ((‖∫ r in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r, z⟫_ℝ : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r, z⟫_ℝ : ℝ) : ℂ))
  have hsplit : ∀ r s : ℝ,
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, z⟫_ℝ : ℝ) : ℂ)) =
        f r * star (f s) := fun r s ↦ by
    simp only [f, star_exp_I_mul_real, ← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
  rw [normalConvKernel_apply]; simp_rw [hsplit, intervalIntegral.integral_const_mul,
    Complex.star_def, intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_mul_const,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl

/-- Fubini convolution identity $((F^\omega)^* F^\omega \eta)(\bm{y}) =
\int_{\mathbb{R}^2} p(\bm{y} - \bm{x}) \eta(\bm{x})\, d\bm{x} = (p \ast \eta)(\bm{y})$
(`lines 407–411`). -/
theorem bornNormalOp_eq_convolution (ω : ℝ) {η : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη : Integrable η volume) (y : EuclideanSpace ℝ (Fin 2)) :
    bornBackScatterOp ω (bornForwardOp ω Set.univ η) y =
        (∫ x, normalConvKernel ω (y - x) * η x) ∧
      bornBackScatterOp ω (bornForwardOp ω Set.univ η) y =
        (normalConvKernel ω ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] η) y := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving.map_eq⟩
  suffices hmain : bornBackScatterOp ω (bornForwardOp ω Set.univ η) y =
      ∫ x, normalConvKernel ω (y - x) * η x from ⟨hmain, hmain.trans convolution_mul_swap.symm⟩
  set I := Set.Ioc (0 : ℝ) (2 * Real.pi); have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set μI := volume.restrict I
  have hI_lt : volume (I ×ˢ I) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hconst : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℂ)) (μI.prod μI) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact integrableOn_const hI_lt.ne
  let ψ : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦
    Complex.exp (Complex.I * ((ω * ⟪unitCircleVec q.1.1 - unitCircleVec q.1.2, y - q.2⟫_ℝ : ℝ) : ℂ))
  have hψ_cont : Continuous ψ := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Continuous.inner
      ((continuous_unitCircleVec.comp (continuous_fst.comp continuous_fst)).sub
        (continuous_unitCircleVec.comp (continuous_snd.comp continuous_fst)))
      (continuous_const.sub continuous_snd)))))
  have hH_int : Integrable (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ ψ q * η q.2)
      ((μI.prod μI).prod volume) := by
    have hbase := Integrable.mul_prod hconst hη; simp only [one_mul] at hbase
    exact hbase.bdd_mul hψ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_exp_I_mul_real _).le)
  let H : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun p x ↦ ψ (p, x) * η x
  have hpt : ∀ r s : ℝ,
      Complex.exp (Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, y⟫_ℝ : ℝ) : ℂ)) *
        bornForwardOp ω Set.univ η r s = ∫ x, H (r, s) x := fun r s ↦ by
    simp only [bornForwardOp_apply, Measure.restrict_univ, ← integral_const_mul]
    congr 1; ext x; simp only [H, ψ, ← mul_assoc, ← Complex.exp_add, inner_sub_right]
    congr 2; push_cast; ring
  simp only [bornBackScatterOp_apply, hpt, intervalIntegral.integral_of_le h2pi]
  change ∫ r, ∫ s, (∫ x, H (r, s) x) ∂μI ∂μI = _
  rw [← integral_prod (fun p : ℝ × ℝ ↦ ∫ x, H p x) hH_int.integral_prod_left,
    integral_integral_swap hH_int]; congr 1; ext x
  have hψx : Continuous (fun p : ℝ × ℝ ↦ ψ (p, x)) :=
    hψ_cont.comp (continuous_id.prodMk continuous_const)
  have hx_int : Integrable (fun p : ℝ × ℝ ↦ ψ (p, x)) (μI.prod μI) := by
    simpa only [mul_one] using hconst.bdd_mul hψx.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_exp_I_mul_real _).le)
  simp only [H, integral_mul_const, normalConvKernel_apply, intervalIntegral.integral_of_le h2pi]
  rw [integral_prod _ hx_int]

/-- Spatial translation $(\tau_{\bm{h}}\eta)(\bm{x}) = \eta(\bm{x} - \bm{h})$ on $\mathbb{R}^2$. -/
def translateField (h : EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := η (x - h)
theorem translateField_def (h : EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 2) → ℂ) :
    translateField h η = fun x ↦ η (x - h) := by rfl
@[simp, grind =] theorem translateField_apply (h : EuclideanSpace ℝ (Fin 2))
    (η : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    translateField h η x = η (x - h) := by rfl

/-- Exact translational equivariance of $(F^\omega)^* F^\omega$ on $\mathbb{R}^2$ (`line 417`). -/
theorem bornNormalOp_translate (ω : ℝ) (h : EuclideanSpace ℝ (Fin 2))
    (η : EuclideanSpace ℝ (Fin 2) → ℂ) :
    bornBackScatterOp ω (bornForwardOp ω Set.univ (translateField h η)) =
      translateField h (bornBackScatterOp ω (bornForwardOp ω Set.univ η)) := by
  funext y
  have hshift : ∀ r s : ℝ, bornForwardOp ω Set.univ (translateField h η) r s =
      Complex.exp (-(Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, h⟫_ℝ : ℝ) : ℂ))) *
        bornForwardOp ω Set.univ η r s := fun r s ↦ by
    simp only [bornForwardOp_apply, Measure.restrict_univ, translateField_apply]
    let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun u ↦
      Complex.exp (-(Complex.I * ((ω * ⟪unitCircleVec r - unitCircleVec s, u + h⟫_ℝ : ℝ) : ℂ))) *
        η u
    have hsub : (∫ x, Complex.exp (-(Complex.I *
        ((ω * ⟪unitCircleVec r - unitCircleVec s, x⟫_ℝ : ℝ) : ℂ))) * η (x - h)) =
        ∫ x, g (x - h) := by congr 1; ext x; simp [g, sub_add_cancel]
    rw [hsub, integral_sub_right_eq_self g h, ← integral_const_mul]
    congr 1; ext u; simp only [g, ← mul_assoc, ← Complex.exp_add, inner_add_right]
    congr 2; push_cast; ring
  simp only [bornBackScatterOp_apply, translateField_apply, hshift]
  congr 1; ext r; congr 1; ext s
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]; congr 2; push_cast; ring

end BornOperators

/-! ### 3. Operator Tikhonov Equivariance & Multi-Frequency Filtered Back-Projection -/

section TikhonovFilteredBackProjection

variable {𝕜 ι H K : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Unregularized least-squares variational normal equation (`\label{eqn:eta_linear_cont}`,
lines 263–270): $\eta$ minimizes $\|\Lambda - F\eta\|^2$ iff $F^* F \eta = F^* \Lambda$. -/
theorem isMinOn_leastSquares_iff_normalEq [CompleteSpace H] [CompleteSpace K]
    (F : H →L[𝕜] K) (Λ : K) (η : H) :
    IsMinOn (fun ν : H ↦ ‖Λ - F ν‖ ^ 2) Set.univ η ↔ F.adjoint (F η) = F.adjoint Λ := by
  rw [isMinOn_iff]
  constructor
  · intro hmin
    let w : H := F.adjoint (F η - Λ)
    suffices hw : w = 0 by
      rwa [show w = F.adjoint (F η) - F.adjoint Λ by simp [w, map_sub], sub_eq_zero] at hw
    by_contra hw_ne
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let t : ℝ := ‖w‖ ^ 2 / (‖F w‖ ^ 2 + 1)
    have ht_pos : 0 < t := div_pos hw_pos (by positivity)
    have hle : ‖F η - Λ‖ ^ 2 ≤ ‖(F η - Λ) - (t : 𝕜) • F w‖ ^ 2 := by
      have hraw := hmin (η - (t : 𝕜) • w) (Set.mem_univ _)
      rwa [norm_sub_rev Λ (F η), norm_sub_rev Λ, map_sub, map_smul, sub_right_comm] at hraw
    have hexp : ‖(F η - Λ) - (t : 𝕜) • F w‖ ^ 2 =
        ‖F η - Λ‖ ^ 2 - 2 * t * ‖w‖ ^ 2 + t ^ 2 * ‖F w‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos, mul_pow,
        inner_smul_right, ← F.adjoint_inner_left, show F.adjoint (F η - Λ) = w from rfl,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      ring
    have hprod : t * ‖F w‖ ^ 2 < ‖w‖ ^ 2 := by
      rw [show t * ‖F w‖ ^ 2 = ‖w‖ ^ 2 * ‖F w‖ ^ 2 / (‖F w‖ ^ 2 + 1) by simp [t]; ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_lt_mul_of_pos_left hprod ht_pos]
  · intro hnorm ν _
    rw [norm_sub_rev Λ (F η), norm_sub_rev Λ (F ν),
      show F ν - Λ = F (ν - η) + (F η - Λ) by simp [map_sub]]
    have horth : RCLike.re ⟪F (ν - η), F η - Λ⟫_𝕜 = 0 := by
      rw [← F.adjoint_inner_right, map_sub, hnorm, sub_self, inner_zero_right, map_zero]
    rw [norm_add_sq (𝕜 := 𝕜), horth]; nlinarith [sq_nonneg ‖F (ν - η)‖]

/-- Single-frequency Tikhonov filtered back-projection (`\label{back-projection}`, line 275;
`\label{eqn:def_alpha}`, lines 333–337): for
$\varepsilon > 0$, $\eta^*$ minimizes $\|\Lambda - F\eta\|^2 + \varepsilon\|\eta\|^2$ iff
$\eta^* = (F^* F + \varepsilon I)^{-1}(F^* \Lambda)$. -/
theorem isMinOn_singleFreqTikhonov_iff_backProjection [CompleteSpace H] [CompleteSpace K]
    (F : H →L[𝕜] K) (Λ : K) {ε : ℝ} (hε : 0 < ε) (η : H) :
    IsMinOn (fun ν : H ↦ ‖Λ - F ν‖ ^ 2 + ε * ‖ν‖ ^ 2) Set.univ η ↔
      η = (F.tikhonovNormalEquiv hε).symm (F.adjoint Λ) := by
  have hobj : (fun ν : H ↦ ‖Λ - F ν‖ ^ 2 + ε * ‖ν‖ ^ 2) = F.tikhonovQuadObjective ε Λ := by
    funext ν; rw [F.tikhonovQuadObjective_def, norm_sub_rev]
  rw [hobj, ← F.tikhonovOp_apply hε Λ]
  exact ⟨F.eq_tikhonovOp_of_isMinOn hε Λ, fun h ↦ h ▸ F.isMinOn_tikhonovQuadObjective hε Λ⟩

/-- Any linear isometry equivalence $U$ commuting with $F^* F$ commutes with both
$F^* F + \varepsilon I$ and $(F^* F + \varepsilon I)^{-1}$ (`line 417`). -/
theorem tikhonovNormalEquiv_symm_commute_isometry [CompleteSpace H] [CompleteSpace K]
    (F : H →L[𝕜] K) {ε : ℝ} (hε : 0 < ε) (U : H ≃ₗᵢ[𝕜] H)
    (hcomm : ∀ x : H, F.adjoint (F (U x)) = U (F.adjoint (F x))) :
    (∀ x : H, F.tikhonovNormalOp ε (U x) = U (F.tikhonovNormalOp ε x)) ∧
      (∀ y : H, (F.tikhonovNormalEquiv hε).symm (U y) =
        U ((F.tikhonovNormalEquiv hε).symm y)) := by
  have hN : ∀ x : H, F.tikhonovNormalOp ε (U x) = U (F.tikhonovNormalOp ε x) := fun x ↦ by
    rw [F.tikhonovNormalOp_apply, F.tikhonovNormalOp_apply, map_add, map_smul, hcomm]
  refine ⟨hN, fun y ↦ ?_⟩
  have hy : U y = F.tikhonovNormalOp ε (U ((F.tikhonovNormalEquiv hε).symm y)) := by
    rw [hN, F.tikhonovNormalOp_tikhonovNormalEquiv_symm hε]
  rw [hy, F.tikhonovNormalEquiv_symm_tikhonovNormalOp hε]

/-- Multi-frequency Tikhonov objective $\sum_{\omega \in \bar{\Omega}} \|\Lambda^\omega -
F^\omega \eta\|^2 + \varepsilon \|\eta\|^2$ (Section 3, line 566). -/
noncomputable def multiFreqTikhonovObj (F : ι → H →L[𝕜] K) (Λ : ι → K) (ε : ℝ) (η : H) : ℝ :=
  (∑ ω : ι, ‖Λ ω - F ω η‖ ^ 2) + ε * ‖η‖ ^ 2
theorem multiFreqTikhonovObj_def (F : ι → H →L[𝕜] K) (Λ : ι → K) (ε : ℝ) (η : H) :
    multiFreqTikhonovObj F Λ ε η = (∑ ω : ι, ‖Λ ω - F ω η‖ ^ 2) + ε * ‖η‖ ^ 2 := by rfl

/-- Joint multi-frequency Tikhonov normal operator
$(\sum_{\omega \in \bar{\Omega}} (F^\omega)^* F^\omega) + \varepsilon I$. -/
noncomputable def multiFreqNormalOp [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (ε : ℝ) : H →L[𝕜] H :=
  (∑ ω : ι, (F ω).adjoint.comp (F ω)) + (ε : 𝕜) • ContinuousLinearMap.id 𝕜 H
theorem multiFreqNormalOp_def [CompleteSpace H] [CompleteSpace K] (F : ι → H →L[𝕜] K) (ε : ℝ) :
    multiFreqNormalOp F ε =
      (∑ ω : ι, (F ω).adjoint.comp (F ω)) + (ε : 𝕜) • ContinuousLinearMap.id 𝕜 H := by rfl
@[simp, grind =] theorem multiFreqNormalOp_apply [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (ε : ℝ) (η : H) :
    multiFreqNormalOp F ε η = (∑ ω : ι, (F ω).adjoint (F ω η)) + (ε : 𝕜) • η := by
  simp [multiFreqNormalOp]

private noncomputable def multiFreqStackedOp
    (F : ι → H →L[𝕜] K) : H →L[𝕜] PiLp 2 (fun _ : ι ↦ K) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι ↦ K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi F)
private lemma multiFreqStackedOp_adjoint_apply [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (y : PiLp 2 (fun _ : ι ↦ K)) :
    (multiFreqStackedOp F).adjoint y = ∑ ω : ι, (F ω).adjoint (y ω) := by
  refine ext_inner_right 𝕜 fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [multiFreqStackedOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
    (F ω).adjoint_inner_left]
private lemma multiFreqStackedOp_tikhonovQuadObjective (F : ι → H →L[𝕜] K) (Λ : ι → K) (ε : ℝ) :
    (multiFreqStackedOp F).tikhonovQuadObjective ε (WithLp.toLp 2 Λ) =
      multiFreqTikhonovObj F Λ ε := by
  funext η; rw [ContinuousLinearMap.tikhonovQuadObjective_def, multiFreqTikhonovObj_def,
    PiLp.norm_sq_eq_of_L2]; congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  change ‖F ω η - Λ ω‖ ^ 2 = ‖Λ ω - F ω η‖ ^ 2; rw [norm_sub_rev]
private lemma multiFreqStackedOp_tikhonovNormalOp [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (ε : ℝ) :
    (multiFreqStackedOp F).tikhonovNormalOp ε = multiFreqNormalOp F ε := by
  ext η; rw [ContinuousLinearMap.tikhonovNormalOp_apply, multiFreqStackedOp_adjoint_apply,
    multiFreqNormalOp_apply]; rfl

/-- Repaired variational optimality for `multiFreqTikhonovObj` (`line 566`): for $\varepsilon > 0$,
$\eta^*$ globally minimizes `multiFreqTikhonovObj F Λ ε` iff
$((\sum_\omega (F^\omega)^* F^\omega) + \varepsilon I)\eta^* =
\sum_\omega (F^\omega)^* \Lambda^\omega$. -/
theorem isMinOn_multiFreqTikhonovObj_iff_normalEq [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (Λ : ι → K) {ε : ℝ} (hε : 0 < ε) (η : H) :
    IsMinOn (multiFreqTikhonovObj F Λ ε) Set.univ η ↔
      multiFreqNormalOp F ε η = ∑ ω : ι, (F ω).adjoint (Λ ω) := by
  let T := multiFreqStackedOp F; let y : PiLp 2 (fun _ : ι ↦ K) := WithLp.toLp 2 Λ
  rw [← multiFreqStackedOp_tikhonovQuadObjective, ← multiFreqStackedOp_tikhonovNormalOp,
    ← multiFreqStackedOp_adjoint_apply F y, ← T.eq_tikhonovOp_iff_normal_eq hε y η]
  exact ⟨T.eq_tikhonovOp_of_isMinOn hε y, fun h ↦ h ▸ T.isMinOn_tikhonovQuadObjective hε y⟩

/-- Existence and uniqueness of the global minimizer of `multiFreqTikhonovObj F Λ ε` for
$\varepsilon > 0$. -/
theorem existsUnique_isMinOn_multiFreqTikhonovObj [CompleteSpace H] [CompleteSpace K]
    (F : ι → H →L[𝕜] K) (Λ : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃! η : H, IsMinOn (multiFreqTikhonovObj F Λ ε) Set.univ η := by
  rw [← multiFreqStackedOp_tikhonovQuadObjective]
  exact (multiFreqStackedOp F).existsUnique_isMinOn_tikhonovQuadObjective hε (WithLp.toLp 2 Λ)

/-- Monochromatic agreement (`|\bar{\Omega}| = 1`): when `[Unique ι]`, line 570's sum
$\sum_\omega ((F^\omega)^* F^\omega + \varepsilon I)^{-1} (F^\omega)^* \Lambda^\omega$ globally
minimizes `multiFreqTikhonovObj F Λ ε`. -/
theorem isMinOn_multiFreqTikhonovObj_sum_tikhonovOp_of_unique [Unique ι] [CompleteSpace H]
    [CompleteSpace K] (F : ι → H →L[𝕜] K) (Λ : ι → K) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (multiFreqTikhonovObj F Λ ε) Set.univ (∑ ω : ι, (F ω).tikhonovOp hε (Λ ω)) := by
  rw [isMinOn_multiFreqTikhonovObj_iff_normalEq F Λ hε]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hnorm := (F default).tikhonovNormalOp_tikhonovOp hε (Λ default)
  rw [ContinuousLinearMap.tikhonovNormalOp_apply] at hnorm
  simpa [multiFreqNormalOp_apply] using hnorm

/-- Compiled-source discrepancy witness for $|\bar{\Omega}| = 2$ (`line 570`) on
`EuclideanSpace ℝ (Fin 2)` with $\varepsilon = 1 > 0$, $F_0 = F_1 = \mathrm{id}$, and
$\Lambda_0 = \Lambda_1 = e_0$: the sum of per-frequency Tikhonov solutions equals $e_0$ and fails
to minimize `multiFreqTikhonovObj F Λ 1`, whose unique global minimizer is $(2/3)\,e_0$. -/
theorem multiFreq_sum_tikhonovOp_not_isMinOn :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Λ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    (∑ ω : Fin 2, (F ω).tikhonovOp one_pos (Λ ω)) = e₀ ∧
      IsMinOn (multiFreqTikhonovObj F Λ 1) Set.univ ((2 / 3 : ℝ) • e₀) ∧
      ¬ IsMinOn (multiFreqTikhonovObj F Λ 1) Set.univ
        (∑ ω : Fin 2, (F ω).tikhonovOp one_pos (Λ ω)) := by
  intro F e₀ Λ
  have hid : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).tikhonovOp one_pos e₀ =
      (2⁻¹ : ℝ) • e₀ := by
    refine (((ContinuousLinearMap.id ℝ _).eq_tikhonovOp_iff_normal_eq one_pos e₀ _).mpr ?_).symm
    rw [ContinuousLinearMap.tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_id]
    ext i; simp; ring
  have hsum : (∑ ω : Fin 2, (F ω).tikhonovOp one_pos (Λ ω)) = e₀ := by
    rw [Fin.sum_univ_two]; simp only [F, Λ, hid]; ext i; simp; ring
  have hmin : IsMinOn (multiFreqTikhonovObj F Λ 1) Set.univ ((2 / 3 : ℝ) • e₀) := by
    rw [isMinOn_multiFreqTikhonovObj_iff_normalEq F Λ one_pos, multiFreqNormalOp_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [F, Λ, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id]
    ext i; simp; ring
  refine ⟨hsum, hmin, ?_⟩
  rw [hsum, isMinOn_multiFreqTikhonovObj_iff_normalEq F Λ one_pos]; intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have he0 : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
  simp only [multiFreqNormalOp_apply, Fin.sum_univ_two, F, Λ, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, PiLp.add_apply, PiLp.smul_apply] at h0
  rw [he0] at h0; norm_num at h0

end TikhonovFilteredBackProjection

end Papers.arxiv_2212_06068
