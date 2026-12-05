module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.VariationalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Dual Variational Principle for Linear Dislocation Mechanics: Kinematics, PDE, and Pre-Action

This module formalizes the first half of Section 4 of
`arXiv:2211.00079`, establishing the small-distortion ansatz, linear Cauchy stress and elastic
stiffness symmetries, the linearized dislocation dynamics PDE system, the
dual variables $p = (p_v, p_U, p_\alpha)$, the auxiliary pre-action $\widehat{S}$, and its
spacetime integration-by-parts equivalence with the linearized primal PDE residuals. The Legendre
transform $M^*(p)$, dual action $S_M[D]$, first variation $\delta S_M$, and Euler--Lagrange
recovery are developed in `Papers.arxiv_2211_00079.LinearDislocationVariation`.

## Main declarations

* `linLeviCivita`, `linLeviCivita_swap_right`, `linLeviCivita_swap_left`,
  `linLeviCivita_swap_outer`, `linLeviCivita_cyclic`: 3D Levi-Civita permutation symbol $e_{ijk}$
  and its antisymmetry and cyclic permutation identities.
* `smallElasticDistortion`, `linearCauchyStress`, `symTensorPart`, `skewTensorPart`,
  `HasMinorElasticSymmetry`, `HasMajorElasticSymmetry`, `linearCauchyStress_eq_sym`,
  `linearCauchyStress_eq_zero_of_skew`, `not_injective_linearCauchyStress`: small-distortion
  ansatz $U_{ij} = \delta_{ij} - W_{ij}$, linear Cauchy stress $T_{ij} = C_{ijkl} U_{kl}$,
  dependence on the symmetric elastic strain under minor symmetry, and non-invertibility of the
  stiffness mapping on all second-order tensors.
* `linMomentumResidual`, `linDistortionResidual`, `linIncompatibilityResidual`,
  `IsLinearDislocationSolution`: the linearized dislocation PDE system for
  velocity $v$, elastic distortion $U$, and dislocation density $\alpha$ with prescribed mass
  density $\rho$ and dislocation velocity $V$.
* `linDualMomentumVar`, `linDualDistortionVar`, `linDualIncompatibilityVar`, `linDualDot`,
  `linearDislocPreAction`, `integral_linDualDot_ibp_core`,
  `linearDislocPreAction_eq_integral_residuals`: dual variable mapping $p$, auxiliary pre-action
  $\widehat{S}[A, U, B, \alpha, \lambda, v]$, and its integration-by-parts equivalence with the
  inner product of the dual fields $(\lambda, A, B)$ against the linearized primal PDE residuals
  under major elastic symmetry $C_{ijkl} = C_{klij}$.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v1`), Section 4
  (`\label{sec:dual_lin_disloc}`, lines 225–254):
  - Small-distortion ansatz and stress dependence on symmetric strain (lines 228–234):
    `smallElasticDistortion`, `linearCauchyStress`, `symTensorPart`, `skewTensorPart`,
    `HasMinorElasticSymmetry`, `HasMajorElasticSymmetry`, `linearCauchyStress_eq_sym`,
    `linearCauchyStress_eq_zero_of_skew`, `not_injective_linearCauchyStress`.
  - Linearized dislocation dynamics `\label{eq:lin_FDM}` (lines 235–241):
    `linMomentumResidual`, `linDistortionResidual`, `linIncompatibilityResidual`,
    `IsLinearDislocationSolution`.
  - Pre-action $\widehat{S}$, dual variables $p$, and integration-by-parts equivalence
    (lines 242–254): `linDualMomentumVar`, `linDualDistortionVar`,
    `linDualIncompatibilityVar`, `linDualDot`, `linearDislocPreAction`,
    `integral_linDualDot_ibp_core`, `linearDislocPreAction_eq_integral_residuals`.

## Formalization Notes

* Sign convention note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v1`, Section 4, lines 246 & 252 vs. lines 239 & 272): integrating
  $\int B_{is} (e_{srj} \partial_r U_{ij} - \alpha_{is})$ by parts with $e_{srj} = -e_{sjr}$ yields
  $+ U_{ij} e_{sjr} \partial_r B_{is} - B_{ir} \alpha_{ir}$ (whereas lines 246 and 252 write
  $- e_{sjr} \partial_r B_{is}$, which would vary to $- \delta B_{is} (e_{srj} \partial_r U_{ij} +
  \alpha_{is})$ rather than $+ \delta B_{is} (e_{srj} \partial_r U_{ij} - \alpha_{is})$ in
  line 272). `linDualDistortionVar` uses the sign-consistent $+ e_{sjr} \partial_r B_{is}$ term so
  that both the pre-action integration-by-parts identity and the first-variation Euler--Lagrange
  recovery match `\label{eq:lin_FDM}` and line 272 identically.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

private lemma integrableOn_sum_fin3 {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, IntegrableOn (f i) s μ) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, f i p) s μ := by
  simp_rw [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrableOn_sum_fin3_fin3 {α : Type*} [MeasurableSpace α] {s : Set α}
    {μ : Measure α} {f : Fin 3 → Fin 3 → α → ℝ}
    (hf : ∀ i j : Fin 3, IntegrableOn (f i j) s μ) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, f i j p) s μ :=
  integrableOn_sum_fin3 fun i ↦ integrableOn_sum_fin3 fun j ↦ hf i j

private lemma integral_sum_fin3 {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, IntegrableOn (f i) s μ) :
    ∫ p in s, ∑ i : Fin 3, f i p ∂μ = ∑ i : Fin 3, ∫ p in s, f i p ∂μ := by
  simp_rw [Fin.sum_univ_three]
  exact (integral_add ((hf 0).add (hf 1)) (hf 2)).trans
    (congrArg₂ (· + ·) (integral_add (hf 0) (hf 1)) rfl)

private lemma integral_sum_fin3_fin3 {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f : Fin 3 → Fin 3 → α → ℝ} (hf : ∀ i j : Fin 3, IntegrableOn (f i j) s μ) :
    ∫ p in s, ∑ i : Fin 3, ∑ j : Fin 3, f i j p ∂μ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ p in s, f i j p ∂μ := by
  rw [integral_sum_fin3 fun i ↦ integrableOn_sum_fin3 fun j ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_fin3 fun j ↦ hf i j

/-! ### 3D Levi-Civita Permutation Symbol -/

section LeviCivita

/-- Three-dimensional Levi-Civita permutation symbol $e_{ijk}$ for $i, j, k \in \{0, 1, 2\}$. -/
def linLeviCivita (i j k : Fin 3) : ℝ :=
  match i.val, j.val, k.val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

theorem linLeviCivita_def (i j k : Fin 3) :
    linLeviCivita i j k = match i.val, j.val, k.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := by rfl

@[simp, grind =] theorem linLeviCivita_apply (i j k : Fin 3) :
    linLeviCivita i j k = match i.val, j.val, k.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := by rfl

/-- Antisymmetry of `linLeviCivita` under swapping the last two indices: $e_{ikj} = -e_{ijk}$. -/
theorem linLeviCivita_swap_right (i j k : Fin 3) :
    linLeviCivita i k j = -linLeviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [linLeviCivita]

/-- Antisymmetry of `linLeviCivita` under swapping the first two indices: $e_{jik} = -e_{ijk}$. -/
theorem linLeviCivita_swap_left (i j k : Fin 3) :
    linLeviCivita j i k = -linLeviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [linLeviCivita]

/-- Antisymmetry of `linLeviCivita` under swapping the outer indices: $e_{kji} = -e_{ijk}$. -/
theorem linLeviCivita_swap_outer (i j k : Fin 3) :
    linLeviCivita k j i = -linLeviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [linLeviCivita]

/-- Cyclic invariance of `linLeviCivita`: $e_{jki} = e_{ijk}$. -/
theorem linLeviCivita_cyclic (i j k : Fin 3) :
    linLeviCivita j k i = linLeviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [linLeviCivita]

/-- Standard orientation value $e_{012} = 1$. -/
theorem linLeviCivita_012 : linLeviCivita 0 1 2 = 1 := by rfl

end LeviCivita

/-! ### Small Elastic Distortion, Linear Cauchy Stress, and Stiffness Symmetries -/

section ElasticAnsatz

/-- Small-distortion ansatz $U_{ij} = \delta_{ij} - W_{ij}$ around the stress-free reference
state (Section 4, line 230). -/
def smallElasticDistortion (W : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - W i j

theorem smallElasticDistortion_def (W : Fin 3 → Fin 3 → ℝ) :
    smallElasticDistortion W = fun i j ↦ (if i = j then 1 else 0) - W i j := by rfl

@[simp, grind =] theorem smallElasticDistortion_apply (W : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    smallElasticDistortion W i j = (if i = j then 1 else 0) - W i j := by rfl

/-- Linear Cauchy stress tensor $T_{ij} = C_{ijkl} U_{kl}$ (Section 4, line 231). -/
def linearCauchyStress (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (U : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U k l

theorem linearCauchyStress_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (U : Fin 3 → Fin 3 → ℝ) :
    linearCauchyStress C U = fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U k l := by rfl

@[simp, grind =] theorem linearCauchyStress_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (U : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    linearCauchyStress C U i j = ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U k l := by rfl

/-- Symmetric part (linearized elastic strain) $\frac{1}{2}(U_{kl} + U_{lk})$ of a second-order
tensor $U$. -/
def symTensorPart (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  (U k l + U l k) / 2

theorem symTensorPart_def (U : Fin 3 → Fin 3 → ℝ) :
    symTensorPart U = fun k l ↦ (U k l + U l k) / 2 := by rfl

@[simp, grind =] theorem symTensorPart_apply (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    symTensorPart U k l = (U k l + U l k) / 2 := by rfl

/-- Skew-symmetric part (infinitesimal rotation) $\frac{1}{2}(U_{kl} - U_{lk})$ of a second-order
tensor $U$. -/
def skewTensorPart (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  (U k l - U l k) / 2

theorem skewTensorPart_def (U : Fin 3 → Fin 3 → ℝ) :
    skewTensorPart U = fun k l ↦ (U k l - U l k) / 2 := by rfl

@[simp, grind =] theorem skewTensorPart_apply (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    skewTensorPart U k l = (U k l - U l k) / 2 := by rfl

/-- Cartesian decomposition $U = \mathrm{sym}(U) + \mathrm{skew}(U)$. -/
theorem symTensorPart_add_skewTensorPart (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    symTensorPart U k l + skewTensorPart U k l = U k l := by
  simp only [symTensorPart_apply, skewTensorPart_apply]; ring

/-- Symmetry of `symTensorPart U`. -/
theorem symTensorPart_transpose (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    symTensorPart U l k = symTensorPart U k l := by
  simp only [symTensorPart_apply]; ring

/-- Skew-symmetry of `skewTensorPart U`. -/
theorem skewTensorPart_transpose (U : Fin 3 → Fin 3 → ℝ) (k l : Fin 3) :
    skewTensorPart U l k = -skewTensorPart U k l := by
  simp only [skewTensorPart_apply]; ring

/-- The symmetric part of a skew-symmetric tensor vanishes identically. -/
theorem symTensorPart_eq_zero_of_skew {U : Fin 3 → Fin 3 → ℝ}
    (hU : ∀ k l, U k l = -U l k) : symTensorPart U = 0 := by
  ext k l; simp [symTensorPart_apply, hU k l]

/-- Minor symmetries $C_{ijkl} = C_{ijlk}$ and $C_{ijkl} = C_{jikl}$ of the fourth-order elastic
stiffness tensor (Section 4, line 234). -/
def HasMinorElasticSymmetry (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j k l, C i j k l = C i j l k) ∧ (∀ i j k l, C i j k l = C j i k l)

theorem hasMinorElasticSymmetry_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    HasMinorElasticSymmetry C =
      ((∀ i j k l, C i j k l = C i j l k) ∧ (∀ i j k l, C i j k l = C j i k l)) := by rfl

@[simp, grind =] theorem hasMinorElasticSymmetry_iff (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    HasMinorElasticSymmetry C ↔
      (∀ i j k l, C i j k l = C i j l k) ∧ (∀ i j k l, C i j k l = C j i k l) := by rfl

/-- Major symmetry $C_{ijkl} = C_{klij}$ of the fourth-order elastic stiffness tensor
(hyperelasticity). -/
def HasMajorElasticSymmetry (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j k l, C i j k l = C k l i j

theorem hasMajorElasticSymmetry_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    HasMajorElasticSymmetry C = (∀ i j k l, C i j k l = C k l i j) := by rfl

@[simp, grind =] theorem hasMajorElasticSymmetry_iff (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    HasMajorElasticSymmetry C ↔ ∀ i j k l, C i j k l = C k l i j := by rfl

/-- Under minor symmetry $C_{ijkl} = C_{jikl}$, the linear Cauchy stress tensor is symmetric:
$T_{ji} = T_{ij}$. -/
theorem linearCauchyStress_symm_indices {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hC : HasMinorElasticSymmetry C) (U : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    linearCauchyStress C U j i = linearCauchyStress C U i j := by
  simp only [linearCauchyStress_apply]; congr 1; ext k; congr 1; ext l; rw [hC.2 i j k l]

/-- Under minor symmetry $C_{ijkl} = C_{ijlk}$, the linear Cauchy stress depends only on the
symmetric part (elastic strain) of $U$: $C_{ijkl} U_{kl} = C_{ijkl} \mathrm{sym}(U)_{kl}$
(Section 4, line 234). -/
theorem linearCauchyStress_eq_sym {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hC : HasMinorElasticSymmetry C) (U : Fin 3 → Fin 3 → ℝ) :
    linearCauchyStress C U = linearCauchyStress C (symTensorPart U) := by
  ext i j
  simp only [linearCauchyStress_apply, symTensorPart_apply]
  have hswap : (∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U k l) =
      ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hC.1 i j l k]
  linarith [show (2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * ((U k l + U l k) / 2) =
      (∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U k l) +
      ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * U l k by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]; congr 1; ext k; congr 1; ext l; ring]

/-- Under minor symmetry, the linear Cauchy stress vanishes on every skew-symmetric distortion
tensor $U_{kl} = -U_{lk}$. -/
theorem linearCauchyStress_eq_zero_of_skew {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hC : HasMinorElasticSymmetry C) {U : Fin 3 → Fin 3 → ℝ} (hU : ∀ k l, U k l = -U l k) :
    linearCauchyStress C U = 0 := by
  rw [linearCauchyStress_eq_sym hC U, symTensorPart_eq_zero_of_skew hU]
  ext i j; simp [linearCauchyStress_apply]

/-- Because `linearCauchyStress C` annihilates nonzero skew-symmetric tensors under minor symmetry,
$U \mapsto C_{ijkl} U_{kl}$ is not injective on the space of all second-order tensors
(Section 4, line 234). -/
theorem not_injective_linearCauchyStress {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hC : HasMinorElasticSymmetry C) :
    ¬ Function.Injective (linearCauchyStress C) := by
  intro hinj
  let U : Fin 3 → Fin 3 → ℝ := fun k l ↦
    if k = 0 ∧ l = 1 then 1 else if k = 1 ∧ l = 0 then -1 else 0
  have hU_skew : ∀ k l, U k l = -U l k := fun k l ↦ by
    fin_cases k <;> fin_cases l <;> norm_num [U]
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    have h01 : U 0 1 = 0 := congr_fun (congr_fun h0 0) 1
    norm_num [U] at h01
  have h0 : linearCauchyStress C 0 = 0 := by ext i j; simp [linearCauchyStress_apply]
  exact hU_ne (hinj ((linearCauchyStress_eq_zero_of_skew hC hU_skew).trans h0.symm))

end ElasticAnsatz

/-! ### Linearized Dislocation Dynamics PDE System -/

section LinearDislocationPDE

/-- Linearized balance of linear momentum residual
$\partial_t (\rho v_i) - \partial_j (C_{ijkl} U_{kl})$ (`\label{eq:lin_FDM}` line 1, line 237). -/
def linMomentumResidual (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) : ℝ :=
  timePartial (fun q ↦ ρ q * v q i) p -
    ∑ j : Fin 3, spacePartial j (fun q ↦ linearCauchyStress C (U q) i j) p

theorem linMomentumResidual_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linMomentumResidual C ρ v U = fun p i ↦ timePartial (fun q ↦ ρ q * v q i) p -
      ∑ j : Fin 3, spacePartial j (fun q ↦ linearCauchyStress C (U q) i j) p := by rfl

@[simp, grind =] theorem linMomentumResidual_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) :
    linMomentumResidual C ρ v U p i = timePartial (fun q ↦ ρ q * v q i) p -
      ∑ j : Fin 3, spacePartial j (fun q ↦ linearCauchyStress C (U q) i j) p := by rfl

/-- Linearized elastic distortion evolution residual
$\partial_j v_i - \partial_t U_{ij} - e_{jrs} \alpha_{ir} V_s$
(`\label{eq:lin_FDM}` line 2, line 238). -/
def linDistortionResidual (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  spacePartial j (fun q ↦ v q i) p - timePartial (fun q ↦ U q i j) p -
    ∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s

theorem linDistortionResidual_def (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linDistortionResidual V v U α = fun p i j ↦ spacePartial j (fun q ↦ v q i) p -
      timePartial (fun q ↦ U q i j) p -
      ∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s := by rfl

@[simp, grind =] theorem linDistortionResidual_apply
    (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    linDistortionResidual V v U α p i j =
      spacePartial j (fun q ↦ v q i) p - timePartial (fun q ↦ U q i j) p -
        ∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s := by rfl

/-- Linearized elastic incompatibility residual $e_{jrs} \partial_r U_{is} - \alpha_{ij}$
(`\label{eq:lin_FDM}` line 3, line 239). -/
def linIncompatibilityResidual (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  (∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * spacePartial r (fun q ↦ U q i s) p) - α p i j

theorem linIncompatibilityResidual_def
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linIncompatibilityResidual U α = fun p i j ↦
      (∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * spacePartial r (fun q ↦ U q i s) p) -
        α p i j := by rfl

@[simp, grind =] theorem linIncompatibilityResidual_apply
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    linIncompatibilityResidual U α p i j =
      (∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * spacePartial r (fun q ↦ U q i s) p) -
        α p i j := by rfl

/-- Classical solution predicate for the linearized dislocation dynamics system `\label{eq:lin_FDM}`
on $\Omega \times (0, T)$ with prescribed density $\rho$ and dislocation velocity $V$. -/
def IsLinearDislocationSolution (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, linMomentumResidual C ρ v U (x, t) i = 0) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, linDistortionResidual V v U α (x, t) i j = 0) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, linIncompatibilityResidual U α (x, t) i j = 0)

theorem isLinearDislocationSolution_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    IsLinearDislocationSolution C ρ V Ω T v U α =
      ((∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, linMomentumResidual C ρ v U (x, t) i = 0) ∧
       (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, linDistortionResidual V v U α (x, t) i j = 0) ∧
       (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
         linIncompatibilityResidual U α (x, t) i j = 0)) := by rfl

@[simp, grind =] theorem isLinearDislocationSolution_iff
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    IsLinearDislocationSolution C ρ V Ω T v U α ↔
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, linMomentumResidual C ρ v U (x, t) i = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, linDistortionResidual V v U α (x, t) i j = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
        linIncompatibilityResidual U α (x, t) i j = 0) := Iff.rfl

end LinearDislocationPDE

/-! ### Dual Variables, Pre-Action `Ŝ`, and Integration by Parts -/

section LinearPreAction

/-- Velocity-conjugate component $p_{v,i} = -\partial_j A_{ij} - \rho \partial_t \lambda_i$ of the
dual variable $p$ (Section 4, line 252). -/
def linDualMomentumVar (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) : ℝ :=
  -(∑ j : Fin 3, spacePartial j (fun q ↦ A q i j) p) - ρ p * timePartial (fun q ↦ lam q i) p

theorem linDualMomentumVar_def (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linDualMomentumVar ρ lam A = fun p i ↦
      -(∑ j : Fin 3, spacePartial j (fun q ↦ A q i j) p) -
        ρ p * timePartial (fun q ↦ lam q i) p := by rfl

@[simp, grind =] theorem linDualMomentumVar_apply (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i : Fin 3) :
    linDualMomentumVar ρ lam A p i = -(∑ j : Fin 3, spacePartial j (fun q ↦ A q i j) p) -
      ρ p * timePartial (fun q ↦ lam q i) p := by rfl

/-- Distortion-conjugate component
$p_{U,ij} = \partial_t A_{ij} + e_{sjr} \partial_r B_{is} + C_{ijkl} \partial_l \lambda_k$
of the dual variable $p$ (Section 4, line 252). -/
def linDualDistortionVar (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  timePartial (fun q ↦ A q i j) p +
    (∑ s : Fin 3, ∑ r : Fin 3, linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) +
    ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * spacePartial l (fun q ↦ lam q k) p

theorem linDualDistortionVar_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linDualDistortionVar C lam A B = fun p i j ↦
      timePartial (fun q ↦ A q i j) p +
        (∑ s : Fin 3, ∑ r : Fin 3, linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) +
        ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * spacePartial l (fun q ↦ lam q k) p := by rfl

@[simp, grind =] theorem linDualDistortionVar_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    linDualDistortionVar C lam A B p i j =
      timePartial (fun q ↦ A q i j) p +
        (∑ s : Fin 3, ∑ r : Fin 3, linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) +
        ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * spacePartial l (fun q ↦ lam q k) p := by rfl

/-- Dislocation-density-conjugate component
$p_{\alpha,ir} = -A_{ij} e_{jrs} V_s - B_{ir}$ of the dual variable $p$ (Section 4, line 252). -/
def linDualIncompatibilityVar (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i r : Fin 3) : ℝ :=
  -(∑ j : Fin 3, ∑ s : Fin 3, A p i j * linLeviCivita j r s * V p s) - B p i r

theorem linDualIncompatibilityVar_def (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linDualIncompatibilityVar V A B = fun p i r ↦
      -(∑ j : Fin 3, ∑ s : Fin 3, A p i j * linLeviCivita j r s * V p s) - B p i r := by rfl

@[simp, grind =] theorem linDualIncompatibilityVar_apply
    (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i r : Fin 3) :
    linDualIncompatibilityVar V A B p i r =
      -(∑ j : Fin 3, ∑ s : Fin 3, A p i j * linLeviCivita j r s * V p s) - B p i r := by rfl

/-- Euclidean pairing $Q \cdot p = v_i p_{v,i} + U_{ij} p_{U,ij} + \alpha_{ir} p_{\alpha,ir}$
between primal state $Q = (v, U, \alpha)$ and dual variable $p = (p_v, p_U, p_\alpha)$. -/
def linDualDot (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, v i * pv i) + (∑ i : Fin 3, ∑ j : Fin 3, U i j * pU i j) +
    ∑ i : Fin 3, ∑ r : Fin 3, α i r * pα i r

theorem linDualDot_def : linDualDot = fun pv pU pα v U α ↦
    (∑ i : Fin 3, v i * pv i) + (∑ i : Fin 3, ∑ j : Fin 3, U i j * pU i j) +
      ∑ i : Fin 3, ∑ r : Fin 3, α i r * pα i r := by rfl

@[simp, grind =] theorem linDualDot_apply (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) : linDualDot pv pU pα v U α =
    (∑ i : Fin 3, v i * pv i) + (∑ i : Fin 3, ∑ j : Fin 3, U i j * pU i j) +
      ∑ i : Fin 3, ∑ r : Fin 3, α i r * pα i r := by rfl

/-- Symmetry of `linDualDot` between dual and primal arguments. -/
theorem linDualDot_comm (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linDualDot pv pU pα v U α = linDualDot v U α pv pU pα := by
  simp only [linDualDot_apply, mul_comm]

/-- Left additivity of `linDualDot`. -/
theorem linDualDot_add_left (pv₁ pv₂ : Fin 3 → ℝ) (pU₁ pU₂ pα₁ pα₂ : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linDualDot (fun i ↦ pv₁ i + pv₂ i) (fun i j ↦ pU₁ i j + pU₂ i j)
      (fun i r ↦ pα₁ i r + pα₂ i r) v U α =
      linDualDot pv₁ pU₁ pα₁ v U α + linDualDot pv₂ pU₂ pα₂ v U α := by
  simp only [linDualDot_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Right additivity of `linDualDot`. -/
theorem linDualDot_add_right (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v₁ v₂ : Fin 3 → ℝ) (U₁ U₂ α₁ α₂ : Fin 3 → Fin 3 → ℝ) :
    linDualDot pv pU pα (fun i ↦ v₁ i + v₂ i) (fun i j ↦ U₁ i j + U₂ i j)
      (fun i r ↦ α₁ i r + α₂ i r) =
      linDualDot pv pU pα v₁ U₁ α₁ + linDualDot pv pU pα v₂ U₂ α₂ := by
  simp only [linDualDot_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Left scalar homogeneity of `linDualDot`. -/
theorem linDualDot_smul_left (c : ℝ) (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linDualDot (fun i ↦ c * pv i) (fun i j ↦ c * pU i j) (fun i r ↦ c * pα i r) v U α =
      c * linDualDot pv pU pα v U α := by
  simp only [linDualDot_apply, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Right scalar homogeneity of `linDualDot`. -/
theorem linDualDot_smul_right (c : ℝ) (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linDualDot pv pU pα (fun i ↦ c * v i) (fun i j ↦ c * U i j) (fun i r ↦ c * α i r) =
      c * linDualDot pv pU pα v U α := by
  rw [linDualDot_comm, linDualDot_smul_left, linDualDot_comm]

/-- Auxiliary pre-action functional $\widehat{S}[A, U, B, \alpha, \lambda, v]$ for linearized
dislocation dynamics (Section 4, lines 244–248). -/
def linearDislocPreAction (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T,
    (linDualDot (linDualMomentumVar ρ lam A p) (linDualDistortionVar C lam A B p)
      (linDualIncompatibilityVar V A B p) (v p) (U p) (α p) - M (v p) (U p) (α p))

theorem linearDislocPreAction_def :
    linearDislocPreAction = fun C ρ V M Ω T lam A B v U α ↦ ∫ p in Ω ×ˢ Ioo 0 T,
      (linDualDot (linDualMomentumVar ρ lam A p) (linDualDistortionVar C lam A B p)
        (linDualIncompatibilityVar V A B p) (v p) (U p) (α p) - M (v p) (U p) (α p)) := by rfl

@[simp, grind =] theorem linearDislocPreAction_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (U α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linearDislocPreAction C ρ V M Ω T lam A B v U α = ∫ p in Ω ×ˢ Ioo 0 T,
      (linDualDot (linDualMomentumVar ρ lam A p) (linDualDistortionVar C lam A B p)
        (linDualIncompatibilityVar V A B p) (v p) (U p) (α p) - M (v p) (U p) (α p)) := by rfl

end LinearPreAction

section LinearIBPCore

/-- Index-rearrangement and componentwise integration-by-parts kernel identifying
$\int_W Q \cdot p(D)$ with $\int_W D \cdot \mathcal{R}_{\mathrm{lin}}(Q)$ whenever the five
componentwise spacetime integration-by-parts identities hold on $W$. -/
theorem integral_linDualDot_ibp_core
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hW_meas : MeasurableSet W)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {V v lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {U α A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    (hdiffU : ∀ p ∈ W, ∀ i j, DifferentiableAt ℝ (fun x ↦ U (x, p.2) i j) p.1)
    (hi_v1 : ∀ i j, IntegrableOn (fun p ↦ v p i * (-spacePartial j (fun q ↦ A q i j) p)) W volume)
    (hi_v2 : ∀ i, IntegrableOn
      (fun p ↦ v p i * (-(ρ p * timePartial (fun q ↦ lam q i) p))) W volume)
    (hi_U1 : ∀ i j, IntegrableOn (fun p ↦ U p i j * timePartial (fun q ↦ A q i j) p) W volume)
    (hi_U2 : ∀ i j s r, IntegrableOn
      (fun p ↦ U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p)) W volume)
    (hi_U3 : ∀ i j k l, IntegrableOn
      (fun p ↦ U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p)) W volume)
    (hi_α1 : ∀ i j r s, IntegrableOn
      (fun p ↦ A p i j * (-(linLeviCivita j r s * α p i r * V p s))) W volume)
    (hi_α2 : ∀ i r, IntegrableOn (fun p ↦ B p i r * (-α p i r)) W volume)
    (hr1_a : ∀ k, IntegrableOn
      (fun p ↦ lam p k * timePartial (fun q ↦ ρ q * v q k) p) W volume)
    (hr1_b : ∀ k l i j, IntegrableOn
      (fun p ↦ lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) W volume)
    (hr2_a : ∀ i j, IntegrableOn (fun p ↦ A p i j * spacePartial j (fun q ↦ v q i) p) W volume)
    (hr2_b : ∀ i j, IntegrableOn (fun p ↦ A p i j * (-timePartial (fun q ↦ U q i j) p)) W volume)
    (hr3_a : ∀ i s r j, IntegrableOn
      (fun p ↦ B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p)) W volume)
    (ibp_t1 : ∀ i, ∫ p in W, v p i * (-(ρ p * timePartial (fun q ↦ lam q i) p)) =
      ∫ p in W, lam p i * timePartial (fun q ↦ ρ q * v q i) p)
    (ibp_s1 : ∀ i j, ∫ p in W, v p i * (-spacePartial j (fun q ↦ A q i j) p) =
      ∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p)
    (ibp_t2 : ∀ i j, ∫ p in W, U p i j * timePartial (fun q ↦ A q i j) p =
      ∫ p in W, A p i j * (-timePartial (fun q ↦ U q i j) p))
    (ibp_s2 : ∀ i j s r,
      ∫ p in W, U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) =
      ∫ p in W, B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p))
    (ibp_s3 : ∀ i j k l,
      ∫ p in W, U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p) =
      ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) :
    ∫ p in W, linDualDot (linDualMomentumVar ρ lam A p) (linDualDistortionVar C lam A B p)
        (linDualIncompatibilityVar V A B p) (v p) (U p) (α p) =
      ∫ p in W, ((∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
        (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j) +
        (∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s)) := by
  have hpt_v : ∀ i p, v p i * linDualMomentumVar ρ lam A p i =
      (∑ j : Fin 3, v p i * (-spacePartial j (fun q ↦ A q i j) p)) +
      v p i * (-(ρ p * timePartial (fun q ↦ lam q i) p)) := fun i p ↦ by
    simp only [linDualMomentumVar_apply, mul_sub, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    ring
  have hpt_U : ∀ i j p, U p i j * linDualDistortionVar C lam A B p i j =
      U p i j * timePartial (fun q ↦ A q i j) p +
      (∑ s : Fin 3, ∑ r : Fin 3,
        U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p)) +
      (∑ k : Fin 3, ∑ l : Fin 3, U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p)) :=
    fun i j p ↦ by simp only [linDualDistortionVar_apply, mul_add, Finset.mul_sum]
  have hpt_α : ∀ i r p, α p i r * linDualIncompatibilityVar V A B p i r =
      (∑ j : Fin 3, ∑ s : Fin 3, A p i j * (-(linLeviCivita j r s * α p i r * V p s))) +
      B p i r * (-α p i r) := fun i r p ↦ by
    simp only [linDualIncompatibilityVar_apply, mul_sub, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring) (by ring)
  have hi_v : ∀ i, IntegrableOn (fun p ↦ v p i * linDualMomentumVar ρ lam A p i) W volume :=
    fun i ↦ by simp_rw [hpt_v i]; exact (integrableOn_sum_fin3 fun j ↦ hi_v1 i j).add (hi_v2 i)
  have hi_U : ∀ i j, IntegrableOn
      (fun p ↦ U p i j * linDualDistortionVar C lam A B p i j) W volume := fun i j ↦ by
    simp_rw [hpt_U i j]
    exact ((hi_U1 i j).add (integrableOn_sum_fin3_fin3 fun s r ↦ hi_U2 i j s r)).add
      (integrableOn_sum_fin3_fin3 fun k l ↦ hi_U3 i j k l)
  have hi_α : ∀ i r, IntegrableOn
      (fun p ↦ α p i r * linDualIncompatibilityVar V A B p i r) W volume := fun i r ↦ by
    simp_rw [hpt_α i r]; exact (integrableOn_sum_fin3_fin3 fun j s ↦ hi_α1 i j r s).add (hi_α2 i r)
  have h_split_v : ∫ p in W, ∑ i : Fin 3, v p i * linDualMomentumVar ρ lam A p i =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p) +
      (∑ i : Fin 3, ∫ p in W, lam p i * timePartial (fun q ↦ ρ q * v q i) p) := by
    rw [integral_sum_fin3 hi_v]
    have hterm : ∀ i : Fin 3, ∫ p in W, v p i * linDualMomentumVar ρ lam A p i =
        (∑ j : Fin 3, ∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p) +
        ∫ p in W, lam p i * timePartial (fun q ↦ ρ q * v q i) p := fun i ↦ by
      simp_rw [hpt_v i]
      rw [integral_add (integrableOn_sum_fin3 fun j ↦ hi_v1 i j) (hi_v2 i),
        integral_sum_fin3 fun j ↦ hi_v1 i j, ibp_t1 i]
      simp_rw [ibp_s1 i]
    simp_rw [hterm, Finset.sum_add_distrib]
  have h_split_U :
      ∫ p in W, ∑ i : Fin 3, ∑ j : Fin 3, U p i j * linDualDistortionVar C lam A B p i j =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ p in W, A p i j * (-timePartial (fun q ↦ U q i j) p)) +
      (∑ i : Fin 3, ∑ s : Fin 3, ∑ r : Fin 3, ∑ j : Fin 3,
        ∫ p in W, B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p)) +
      (∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) := by
    rw [integral_sum_fin3_fin3 hi_U]
    have hterm : ∀ i j, ∫ p in W, U p i j * linDualDistortionVar C lam A B p i j =
        (∫ p in W, A p i j * (-timePartial (fun q ↦ U q i j) p)) +
        (∑ s : Fin 3, ∑ r : Fin 3,
          ∫ p in W, B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p)) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) := fun i j ↦ by
      simp_rw [hpt_U i j]
      have h123 : ∫ p in W,
          (U p i j * timePartial (fun q ↦ A q i j) p +
            (∑ s : Fin 3, ∑ r : Fin 3,
              U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p)) +
            (∑ k : Fin 3, ∑ l : Fin 3,
              U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p))) =
          (∫ p in W, U p i j * timePartial (fun q ↦ A q i j) p +
            ∑ s : Fin 3, ∑ r : Fin 3,
              U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p)) +
          ∫ p in W, ∑ k : Fin 3, ∑ l : Fin 3,
            U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p) :=
        integral_add ((hi_U1 i j).add (integrableOn_sum_fin3_fin3 fun s r ↦ hi_U2 i j s r))
          (integrableOn_sum_fin3_fin3 fun k l ↦ hi_U3 i j k l)
      have h12 := integral_add (hi_U1 i j) (integrableOn_sum_fin3_fin3 fun s r ↦ hi_U2 i j s r)
      rw [h123, h12, integral_sum_fin3_fin3 fun s r ↦ hi_U2 i j s r,
        integral_sum_fin3_fin3 fun k l ↦ hi_U3 i j k l, ibp_t2 i j]
      simp_rw [ibp_s2 i j, ibp_s3 i j]
    simp_rw [hterm, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun i _ ↦ ?_)) ?_
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    · have hswap1 : ∀ i : Fin 3,
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) =
          ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
            ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p) := fun i ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
  have h_split_α :
      ∫ p in W, ∑ i : Fin 3, ∑ r : Fin 3, α p i r * linDualIncompatibilityVar V A B p i r =
      (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ p in W, A p i j * (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s))) +
      (∑ i : Fin 3, ∑ s : Fin 3, ∫ p in W, B p i s * (-α p i s)) := by
    rw [integral_sum_fin3_fin3 hi_α]
    have hterm : ∀ i r, ∫ p in W, α p i r * linDualIncompatibilityVar V A B p i r =
        (∑ j : Fin 3, ∑ s : Fin 3,
          ∫ p in W, A p i j * (-(linLeviCivita j r s * α p i r * V p s))) +
        ∫ p in W, B p i r * (-α p i r) := fun i r ↦ by
      simp_rw [hpt_α i r]
      rw [integral_add (integrableOn_sum_fin3_fin3 fun j s ↦ hi_α1 i j r s) (hi_α2 i r),
        integral_sum_fin3_fin3 fun j s ↦ hi_α1 i j r s]
    simp_rw [hterm, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_sum_fin3_fin3 fun r s ↦ hi_α1 i j r s]
    congr 1; ext p; simp only [← Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hcongr_r1 : ∀ k, EqOn (fun p ↦ lam p k * linMomentumResidual C ρ v U p k)
      (fun p ↦ lam p k * timePartial (fun q ↦ ρ q * v q k) p +
        ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p)) W := fun k p hp ↦ by
    simp only [linMomentumResidual_apply, linearCauchyStress_apply]
    have hsp : ∀ l : Fin 3,
        spacePartial l (fun q ↦ ∑ i : Fin 3, ∑ j : Fin 3, C k l i j * U q i j) p =
        ∑ i : Fin 3, ∑ j : Fin 3, spacePartial l (fun q ↦ C k l i j * U q i j) p := fun l ↦ by
      rw [spacePartial_sum Finset.univ (i := l) fun i _ ↦
        DifferentiableAt.fun_sum fun j _ ↦ (hdiffU p hp i j).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦
        spacePartial_sum Finset.univ (i := l) fun j _ ↦ (hdiffU p hp i j).const_mul _
    simp only [hsp, sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpt_r2 : ∀ i j p, A p i j * linDistortionResidual V v U α p i j =
      A p i j * spacePartial j (fun q ↦ v q i) p + A p i j * (-timePartial (fun q ↦ U q i j) p) +
      ∑ r : Fin 3, ∑ s : Fin 3, A p i j * (-(linLeviCivita j r s * α p i r * V p s)) :=
    fun i j p ↦ by simp only [linDistortionResidual_apply, sub_eq_add_neg, mul_add, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpt_r3 : ∀ i s p, B p i s * linIncompatibilityResidual U α p i s =
      (∑ r : Fin 3, ∑ j : Fin 3,
        B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p)) +
      B p i s * (-α p i s) := fun i s p ↦ by
    simp only [linIncompatibilityResidual_apply, sub_eq_add_neg, mul_add, mul_neg, Finset.mul_sum]
  have hr1 : ∀ k, IntegrableOn (fun p ↦ lam p k * linMomentumResidual C ρ v U p k) W volume :=
    fun k ↦ ((hr1_a k).add (integrableOn_sum_fin3 fun l ↦
      integrableOn_sum_fin3_fin3 fun i j ↦ hr1_b k l i j)).congr_fun (hcongr_r1 k).symm hW_meas
  have hr2 : ∀ i j, IntegrableOn
      (fun p ↦ A p i j * linDistortionResidual V v U α p i j) W volume := fun i j ↦ by
    simp_rw [hpt_r2 i j]
    exact ((hr2_a i j).add (hr2_b i j)).add (integrableOn_sum_fin3_fin3 fun r s ↦ hi_α1 i j r s)
  have hr3 : ∀ i s, IntegrableOn
      (fun p ↦ B p i s * linIncompatibilityResidual U α p i s) W volume := fun i s ↦ by
    simp_rw [hpt_r3 i s]; exact (integrableOn_sum_fin3_fin3 fun r j ↦ hr3_a i s r j).add (hi_α2 i s)
  have h_eq1 : ∀ k : Fin 3, ∫ p in W, lam p k * linMomentumResidual C ρ v U p k =
      (∫ p in W, lam p k * timePartial (fun q ↦ ρ q * v q k) p) +
      ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p) := fun k ↦ by
    rw [setIntegral_congr_fun hW_meas (hcongr_r1 k), integral_add (hr1_a k)
      (integrableOn_sum_fin3 fun l ↦ integrableOn_sum_fin3_fin3 fun i j ↦ hr1_b k l i j),
      integral_sum_fin3 fun l ↦ integrableOn_sum_fin3_fin3 fun i j ↦ hr1_b k l i j]
    simp_rw [integral_sum_fin3_fin3 fun i j ↦ hr1_b k _ i j]
  have h_eq2 : ∀ i j : Fin 3, ∫ p in W, A p i j * linDistortionResidual V v U α p i j =
      (∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p) +
      (∫ p in W, A p i j * (-timePartial (fun q ↦ U q i j) p)) +
      ∫ p in W, A p i j *
        (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s)) := fun i j ↦ by
    have hc : IntegrableOn (fun p ↦ A p i j *
        (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s))) W volume := by
      have hrew : (fun p ↦ A p i j *
          (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s))) =
          fun p ↦ ∑ r : Fin 3, ∑ s : Fin 3, A p i j * (-(linLeviCivita j r s * α p i r * V p s)) :=
        funext fun p ↦ by simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [hrew]; exact integrableOn_sum_fin3_fin3 fun r s ↦ hi_α1 i j r s
    have hpt : ∀ p, A p i j * linDistortionResidual V v U α p i j =
        A p i j * spacePartial j (fun q ↦ v q i) p + A p i j * (-timePartial (fun q ↦ U q i j) p) +
        A p i j * (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s)) :=
      fun p ↦ by simp only [linDistortionResidual_apply]; ring
    simp_rw [hpt]
    have h123 : ∫ p in W,
        (A p i j * spacePartial j (fun q ↦ v q i) p + A p i j * (-timePartial (fun q ↦ U q i j) p) +
          A p i j * (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s))) =
        (∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p +
          A p i j * (-timePartial (fun q ↦ U q i j) p)) +
        ∫ p in W, A p i j * (-(∑ r : Fin 3, ∑ s : Fin 3, linLeviCivita j r s * α p i r * V p s)) :=
      integral_add ((hr2_a i j).add (hr2_b i j)) hc
    have h12 := integral_add (hr2_a i j) (hr2_b i j)
    rw [h123, h12]
  have h_eq3 : ∀ i s : Fin 3, ∫ p in W, B p i s * linIncompatibilityResidual U α p i s =
      (∑ r : Fin 3, ∑ j : Fin 3,
        ∫ p in W, B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p)) +
      ∫ p in W, B p i s * (-α p i s) := fun i s ↦ by
    simp_rw [hpt_r3 i s]
    rw [integral_add (integrableOn_sum_fin3_fin3 fun r j ↦ hr3_a i s r j) (hi_α2 i s),
      integral_sum_fin3_fin3 fun r j ↦ hr3_a i s r j]
  have hlhs_add : ∫ p in W, linDualDot (linDualMomentumVar ρ lam A p)
      (linDualDistortionVar C lam A B p) (linDualIncompatibilityVar V A B p) (v p) (U p) (α p) =
      (∫ p in W, ∑ i : Fin 3, v p i * linDualMomentumVar ρ lam A p i) +
      (∫ p in W, ∑ i : Fin 3, ∑ j : Fin 3, U p i j * linDualDistortionVar C lam A B p i j) +
      (∫ p in W, ∑ i : Fin 3, ∑ r : Fin 3, α p i r * linDualIncompatibilityVar V A B p i r) := by
    simp_rw [linDualDot_apply]
    have h123 : ∫ p in W,
        ((∑ i : Fin 3, v p i * linDualMomentumVar ρ lam A p i) +
         (∑ i : Fin 3, ∑ j : Fin 3, U p i j * linDualDistortionVar C lam A B p i j) +
         (∑ i : Fin 3, ∑ r : Fin 3, α p i r * linDualIncompatibilityVar V A B p i r)) =
        (∫ p in W, (∑ i : Fin 3, v p i * linDualMomentumVar ρ lam A p i) +
          (∑ i : Fin 3, ∑ j : Fin 3, U p i j * linDualDistortionVar C lam A B p i j)) +
        ∫ p in W, ∑ i : Fin 3, ∑ r : Fin 3, α p i r * linDualIncompatibilityVar V A B p i r :=
      integral_add ((integrableOn_sum_fin3 hi_v).add (integrableOn_sum_fin3_fin3 hi_U))
        (integrableOn_sum_fin3_fin3 hi_α)
    have h12 := integral_add (integrableOn_sum_fin3 hi_v) (integrableOn_sum_fin3_fin3 hi_U)
    rw [h123, h12]
  have hrhs_add : ∫ p in W,
      ((∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
       (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j) +
       (∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s)) =
      (∑ i : Fin 3, ∫ p in W, lam p i * linMomentumResidual C ρ v U p i) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ p in W, A p i j * linDistortionResidual V v U α p i j) +
      (∑ i : Fin 3, ∑ s : Fin 3, ∫ p in W, B p i s * linIncompatibilityResidual U α p i s) := by
    have h123 : ∫ p in W,
        ((∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
         (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j) +
         (∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s)) =
        (∫ p in W, (∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
          (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j)) +
        ∫ p in W, ∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s :=
      integral_add ((integrableOn_sum_fin3 hr1).add (integrableOn_sum_fin3_fin3 hr2))
        (integrableOn_sum_fin3_fin3 hr3)
    have h12 := integral_add (integrableOn_sum_fin3 hr1) (integrableOn_sum_fin3_fin3 hr2)
    rw [h123, h12, integral_sum_fin3 hr1, integral_sum_fin3_fin3 hr2, integral_sum_fin3_fin3 hr3]
  rw [hlhs_add, hrhs_add, h_split_v, h_split_U, h_split_α]
  simp_rw [h_eq1, h_eq2, h_eq3, Finset.sum_add_distrib]; ring

/-- **Spacetime integration-by-parts equivalence for the pre-action `Ŝ`** (Section 4, lines
242–249): under major elastic symmetry $C_{ijkl} = C_{klij}$ and vanishing of the dual fields
$(\lambda, A, B)$ on the lateral boundary $\partial \Omega \times (0, T)$ and temporal endpoints
$t \in \{0, T\}$, $\widehat{S}$ equals the spacetime integral of the dual fields paired with the
linearized dislocation PDE residuals minus $M(v, U, \alpha)$. -/
theorem linearDislocPreAction_eq_integral_residuals
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hC : HasMajorElasticSymmetry C)
    {Ω U_open : Set (EuclideanSpace ℝ (Fin 3))} {D : MeasureTheory.GaussGreenBundle 3}
    {J : Set ℝ} {T : ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hT : 0 < T) (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {V v lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {U α A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (hρ : ContDiffOn ℝ 1 ρ (U_open ×ˢ J))
    (hV : ∀ s, ContDiffOn ℝ 1 (fun q ↦ V q s) (U_open ×ˢ J))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v q i) (U_open ×ˢ J))
    (hU : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ U q i j) (U_open ×ˢ J))
    (hα : ∀ i r, ContDiffOn ℝ 1 (fun q ↦ α q i r) (U_open ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U_open ×ˢ J))
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U_open ×ˢ J))
    (hB : ∀ i s, ContDiffOn ℝ 1 (fun q ↦ B q i s) (U_open ×ˢ J))
    (hM : ContinuousOn (fun p ↦ M (v p) (U p) (α p)) (closure Ω ×ˢ Icc 0 T))
    (hlam0 : ∀ i, ∀ x ∈ closure Ω, lam (x, 0) i = 0)
    (hlamT : ∀ i, ∀ x ∈ closure Ω, lam (x, T) i = 0)
    (hlamb : ∀ i, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, lam (y, t) i = 0)
    (hA0 : ∀ i j, ∀ x ∈ closure Ω, A (x, 0) i j = 0)
    (hAT : ∀ i j, ∀ x ∈ closure Ω, A (x, T) i j = 0)
    (hAb : ∀ i j, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, A (y, t) i j = 0)
    (hBb : ∀ i s, ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, B (y, t) i s = 0) :
    linearDislocPreAction C ρ V M Ω T lam A B v U α =
      ∫ p in Ω ×ˢ Ioo 0 T, ((∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
        (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j) +
        (∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s) -
        M (v p) (U p) (α p)) := by
  let W := Ω ×ˢ Ioo 0 T
  let K := closure Ω ×ˢ Icc 0 T
  have hW_meas : MeasurableSet W := hΩ.measurableSet.prod measurableSet_Ioo
  have hWK : W ⊆ K := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hp : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}, ContinuousOn f K → IntegrableOn f W volume :=
    fun hf ↦ integrableOn_prod_of_continuousOn hΩ_bdd hf
  have hc : ∀ c : ℝ, ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ ↦ c) K :=
    fun _ ↦ continuousOn_const
  have hcs3 : ∀ {g : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      (∀ i, ContinuousOn (g i) K) → ContinuousOn (fun p ↦ ∑ i : Fin 3, g i p) K :=
    fun hg ↦ by simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
  have hcd_ρv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ ρ q * v q i) (U_open ×ˢ J) := fun i ↦ hρ.mul (hv i)
  have hρc : ContinuousOn ρ K := hρ.continuousOn.mono hsub
  have hVc : ∀ s, ContinuousOn (fun q ↦ V q s) K := fun s ↦ (hV s).continuousOn.mono hsub
  have hvc : ∀ i, ContinuousOn (fun q ↦ v q i) K := fun i ↦ (hv i).continuousOn.mono hsub
  have hUc : ∀ i j, ContinuousOn (fun q ↦ U q i j) K := fun i j ↦ (hU i j).continuousOn.mono hsub
  have hαc : ∀ i r, ContinuousOn (fun q ↦ α q i r) K := fun i r ↦ (hα i r).continuousOn.mono hsub
  have hlc : ∀ i, ContinuousOn (fun q ↦ lam q i) K := fun i ↦ (hlam i).continuousOn.mono hsub
  have hAc : ∀ i j, ContinuousOn (fun q ↦ A q i j) K := fun i j ↦ (hA i j).continuousOn.mono hsub
  have hBc : ∀ i s, ContinuousOn (fun q ↦ B q i s) K := fun i s ↦ (hB i s).continuousOn.mono hsub
  have hspA : ∀ i j, ContinuousOn (spacePartial j fun q ↦ A q i j) K :=
    fun i j ↦ (continuousOn_spacePartial j hU_open hJ (hA i j)).mono hsub
  have htpA : ∀ i j, ContinuousOn (timePartial fun q ↦ A q i j) K :=
    fun i j ↦ (continuousOn_timePartial hU_open hJ (hA i j)).mono hsub
  have hspB : ∀ i s r, ContinuousOn (spacePartial r fun q ↦ B q i s) K :=
    fun i s r ↦ (continuousOn_spacePartial r hU_open hJ (hB i s)).mono hsub
  have hspl : ∀ k l, ContinuousOn (spacePartial l fun q ↦ lam q k) K :=
    fun k l ↦ (continuousOn_spacePartial l hU_open hJ (hlam k)).mono hsub
  have htpl : ∀ i, ContinuousOn (timePartial fun q ↦ lam q i) K :=
    fun i ↦ (continuousOn_timePartial hU_open hJ (hlam i)).mono hsub
  have hspv : ∀ i j, ContinuousOn (spacePartial j fun q ↦ v q i) K :=
    fun i j ↦ (continuousOn_spacePartial j hU_open hJ (hv i)).mono hsub
  have hspU : ∀ i j r, ContinuousOn (spacePartial r fun q ↦ U q i j) K :=
    fun i j r ↦ (continuousOn_spacePartial r hU_open hJ (hU i j)).mono hsub
  have htpU : ∀ i j, ContinuousOn (timePartial fun q ↦ U q i j) K :=
    fun i j ↦ (continuousOn_timePartial hU_open hJ (hU i j)).mono hsub
  have hcore := integral_linDualDot_ibp_core hW_meas
    (fun p hp' i j ↦ differentiableAt_spaceSlice
      (((hU i j).contDiffAt ((hU_open.prod hJ).mem_nhds (hsub (hWK hp')))).differentiableAt
        one_ne_zero))
    (fun i j ↦ hp ((hvc i).mul (hspA i j).neg))
    (fun i ↦ hp ((hvc i).mul (hρc.mul (htpl i)).neg))
    (fun i j ↦ hp ((hUc i j).mul (htpA i j)))
    (fun i j s r ↦ hp ((hUc i j).mul ((hc _).mul (hspB i s r))))
    (fun i j k l ↦ hp ((hUc i j).mul ((hc (C i j k l)).mul (hspl k l))))
    (fun i j r s ↦ hp ((hAc i j).mul (((hc _).mul (hαc i r)).mul (hVc s)).neg))
    (fun i r ↦ hp ((hBc i r).mul (hαc i r).neg))
    (fun k ↦ hp ((hlc k).mul ((continuousOn_timePartial hU_open hJ (hcd_ρv k)).mono hsub)))
    (fun k l i j ↦ hp ((hlc k).mul
      ((continuousOn_spacePartial l hU_open hJ (contDiffOn_const.mul (hU i j))).mono hsub).neg))
    (fun i j ↦ hp ((hAc i j).mul (hspv i j)))
    (fun i j ↦ hp ((hAc i j).mul (htpU i j).neg))
    (fun i s r j ↦ hp ((hBc i s).mul ((hc _).mul (hspU i j r))))
    (fun i ↦ by
      have hibp := integral_prod_mul_timePartial_of_eq_zero_endpoints hΩ_bdd hT hU_open hJ hsub
        (hcd_ρv i) (hlam i) (hlam0 i) (hlamT i)
      have hl : ∫ p in W, (ρ p * v p i) * timePartial (fun q ↦ lam q i) p =
          -∫ p in W, v p i * (-(ρ p * timePartial (fun q ↦ lam q i) p)) := by
        rw [← integral_neg]; congr 1; ext p; ring
      have hr : -∫ p in W, timePartial (fun q ↦ ρ q * v q i) p * lam p i =
          -∫ p in W, lam p i * timePartial (fun q ↦ ρ q * v q i) p := by
        congr 1; congr 1; ext p; ring
      rw [hl, hr] at hibp; linarith)
    (fun i j ↦ by
      have hibp := integral_prod_mul_spacePartial_of_eq_zero_frontier hΩ_bdd hD hT hU_open hJ hsub j
        (hv i) (hA i j) (hAb i j)
      have hl : ∫ p in W, v p i * spacePartial j (fun q ↦ A q i j) p =
          -∫ p in W, v p i * (-spacePartial j (fun q ↦ A q i j) p) := by
        rw [← integral_neg]; congr 1; ext p; ring
      have hr : -∫ p in W, spacePartial j (fun q ↦ v q i) p * A p i j =
          -∫ p in W, A p i j * spacePartial j (fun q ↦ v q i) p := by
        congr 1; congr 1; ext p; ring
      rw [hl, hr] at hibp; linarith)
    (fun i j ↦ by
      have hibp := integral_prod_mul_timePartial_of_eq_zero_endpoints hΩ_bdd hT hU_open hJ hsub
        (hU i j) (hA i j) (hA0 i j) (hAT i j)
      have hr : -∫ p in W, timePartial (fun q ↦ U q i j) p * A p i j =
          ∫ p in W, A p i j * (-timePartial (fun q ↦ U q i j) p) := by
        rw [← integral_neg]; congr 1; ext p; ring
      rw [hibp, hr])
    (fun i j s r ↦ by
      have hibp := integral_prod_mul_spacePartial_of_eq_zero_frontier hΩ_bdd hD hT hU_open hJ hsub r
        (hU i j) (hB i s) (hBb i s)
      have hl : ∫ p in W, U p i j * (linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) =
          linLeviCivita s j r * ∫ p in W, U p i j * spacePartial r (fun q ↦ B q i s) p := by
        rw [← integral_const_mul]; congr 1; ext p; ring
      have hr : ∫ p in W, B p i s * (linLeviCivita s r j * spacePartial r (fun q ↦ U q i j) p) =
          (-linLeviCivita s j r) * ∫ p in W, spacePartial r (fun q ↦ U q i j) p * B p i s := by
        rw [← integral_const_mul]; congr 1; ext p; rw [linLeviCivita_swap_right s j r]; ring
      rw [hl, hibp, hr]; ring)
    (fun i j k l ↦ by
      have hibp := integral_prod_mul_spacePartial_of_eq_zero_frontier hΩ_bdd hD hT hU_open hJ hsub l
        (u := fun q ↦ C i j k l * U q i j) (contDiffOn_const.mul (hU i j)) (hlam k) (hlamb k)
      have hl : ∫ p in W, U p i j * (C i j k l * spacePartial l (fun q ↦ lam q k) p) =
          ∫ p in W, (fun q ↦ C i j k l * U q i j) p * spacePartial l (fun q ↦ lam q k) p := by
        congr 1; ext p; ring
      have hr : -∫ p in W, spacePartial l (fun q ↦ C i j k l * U q i j) p * lam p k =
          ∫ p in W, lam p k * (-spacePartial l (fun q ↦ C k l i j * U q i j) p) := by
        rw [← integral_neg]; congr 1; ext p
        have hsp : spacePartial l (fun q ↦ C i j k l * U q i j) p =
            spacePartial l (fun q ↦ C k l i j * U q i j) p := by
          congr 1; ext q; rw [hC i j k l]
        rw [hsp]; ring
      exact hl.trans (hibp.trans hr))
  have hint_dot : IntegrableOn (fun p ↦ linDualDot (linDualMomentumVar ρ lam A p)
      (linDualDistortionVar C lam A B p) (linDualIncompatibilityVar V A B p)
      (v p) (U p) (α p)) W volume :=
    ((integrableOn_sum_fin3 fun i ↦ hp ((hvc i).mul ((hcs3 fun j ↦ hspA i j).neg.sub
      (hρc.mul (htpl i))))).add
      (integrableOn_sum_fin3_fin3 fun i j ↦ hp ((hUc i j).mul (((htpA i j).add
        (hcs3 fun s ↦ hcs3 fun r ↦ (hc _).mul (hspB i s r))).add
        (hcs3 fun k ↦ hcs3 fun l ↦ (hc _).mul (hspl k l)))))).add
      (integrableOn_sum_fin3_fin3 fun i r ↦ hp ((hαc i r).mul ((hcs3 fun j ↦ hcs3 fun s ↦
        ((hAc i j).mul (hc _)).mul (hVc s)).neg.sub (hBc i r))))
  have hint_res : IntegrableOn (fun p ↦
      (∑ i : Fin 3, lam p i * linMomentumResidual C ρ v U p i) +
      (∑ i : Fin 3, ∑ j : Fin 3, A p i j * linDistortionResidual V v U α p i j) +
      (∑ i : Fin 3, ∑ s : Fin 3, B p i s * linIncompatibilityResidual U α p i s)) W volume :=
    ((integrableOn_sum_fin3 fun i ↦ hp ((hlc i).mul
      (((continuousOn_timePartial hU_open hJ (hcd_ρv i)).mono hsub).sub
        (hcs3 fun j ↦ (continuousOn_spacePartial j hU_open hJ (ContDiffOn.sum fun k _ ↦
          ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hU k l))).mono hsub)))).add
      (integrableOn_sum_fin3_fin3 fun i j ↦ hp ((hAc i j).mul (((hspv i j).sub (htpU i j)).sub
        (hcs3 fun r ↦ hcs3 fun s ↦ ((hc _).mul (hαc i r)).mul (hVc s)))))).add
      (integrableOn_sum_fin3_fin3 fun i s ↦ hp ((hBc i s).mul
        ((hcs3 fun r ↦ hcs3 fun j ↦ (hc _).mul (hspU i j r)).sub (hαc i s))))
  rw [linearDislocPreAction_apply, integral_sub hint_dot (hp hM), integral_sub hint_res (hp hM),
    hcore]

end LinearIBPCore

end Papers.arxiv_2211_00079

end
