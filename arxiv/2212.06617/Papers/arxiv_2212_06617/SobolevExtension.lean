module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2212_06617.Objectivization
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Generalized $H^k$ Sobolev Norm Optimization

This module formalizes Appendix G of Kaszás, Pedergnana, and Haller (`arXiv:2212.06617v1`) on
canonical `Mathlib`, `TauCeti`, and `Papers.arxiv_2212_06617` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `frobeniusNormSq`: Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i,j} A_{ij}^2$.
- `sobolevNormSq`: Mass-normalized generalized $H^k$ Sobolev norm squared (`eq:alphanorm`).
- `iteratedFDeriv_rigidBodyVel_eq_zero`, `iteratedFDeriv_sub_rigidBodyVel`,
  `sobolevNormSq_sub_rigidBodyVel_higher_indep`: Independence of higher-order derivative terms
  ($i \ge 2$) from the rigid-body velocity field $\mathbf{v}_{RB}$.
- `frobeniusNormSq_velGrad_sub_crossProductMatrix`: Expansion of $\|\nabla \mathbf{v} -
  \boldsymbol{\Omega}\|_F^2 = \|\nabla \mathbf{v}\|_F^2 - 2\mathbf{w}\cdot\boldsymbol{\omega} +
  2|\boldsymbol{\omega}|^2$.
- `inertiaTensorAlpha`, `optimalAngularVelAlpha`, `inertiaTensorAlpha_zero`,
  `optimalAngularVelAlpha_zero`: Regularized inertia tensor
  $\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta} + 2M\alpha\mathbf{I}$ and optimal angular
  velocity $\boldsymbol{\omega}_\alpha$ (`eq:omegaalpha`), recovering $\boldsymbol{\Theta}$ and
  $\boldsymbol{\omega}^*$ at $\alpha = 0$.
- `sobolevNormSq_sub_rigidBodyVel_eq`, `sobolevNormSq_sub_rigidBodyVel_min`,
  `sobolevNormSq_sub_rigidBodyVel_eq_min_iff`: Exact quadratic decomposition, global optimality,
  and strict uniqueness of $(\bar{\mathbf{x}}, \bar{\mathbf{v}}, \boldsymbol{\omega}_\alpha)$ for
  the generalized $H^k$ Sobolev objective.

## Source correspondence

- Appendix G (`eq:alphanorm`–`eq:omegaalpha`, lines 1315–1348) in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- In Appendix G (`eq:omegaalpha`), the paper writes $\boldsymbol{\Theta}_\alpha =
  \boldsymbol{\Theta}_0 + 2\alpha\mathbf{I}$ where $\boldsymbol{\Theta}_0$ carries total mass
  $M = \mu(\mathbb{R}^3)$ while the gradient term is mass-averaged ($M^{-1}\int |\nabla
  \mathbf{f}|^2\,d\mu$). Multiplication by $M$ yields the dimensional correction
  $\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta}_0 + 2M\alpha\mathbf{I}$ formalized in
  `inertiaTensorAlpha`.
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix

private noncomputable def matCLMSob (A : Mat3) : Vec3 →L[ℝ] Vec3 :=
  A.mulVecLin.toContinuousLinearMap

private lemma matCLMSob_apply (A : Mat3) (x : Vec3) : matCLMSob A x = A *ᵥ x := rfl

private lemma rigidBodyVel_eq_const_add_matCLMSob (xA uA ω : Vec3) :
    rigidBodyVel xA uA ω =
      fun y ↦ (uA - TauCeti.crossProductMatrix ℝ ω *ᵥ xA) +
        matCLMSob (TauCeti.crossProductMatrix ℝ ω) y := by
  ext y i
  rw [rigidBodyVel_eq_crossProductMatrix, matCLMSob_apply, Matrix.mulVec_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private lemma isFiniteMeasure_of_real_univ_pos_sob {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) : IsFiniteMeasure μ := ⟨by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  simp [Measure.real, htop] at hM⟩

private lemma integrable_coord_sob {μ : Measure Vec3} {f : Vec3 → Vec3} (hf : Integrable f μ)
    (i : Fin 3) : Integrable (fun x ↦ f x i) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).integrable_comp hf

private lemma dotProduct_massAvg_sob {μ : Measure Vec3} (c : Vec3) {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    massAvg μ (fun x ↦ c ⬝ᵥ f x) = c ⬝ᵥ massAvg μ f := by
  have hi : ∀ i, Integrable (fun x ↦ f x i) μ := integrable_coord_sob hf
  have hcoord : ∀ i : Fin 3, (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).integral_comp_comm hf).symm
  have hi0 : Integrable (fun x ↦ c 0 * f x 0) μ := (hi 0).const_mul (c 0)
  have hi1 : Integrable (fun x ↦ c 1 * f x 1) μ := (hi 1).const_mul (c 1)
  have hi2 : Integrable (fun x ↦ c 2 * f x 2) μ := (hi 2).const_mul (c 2)
  have hfun : (fun x ↦ c ⬝ᵥ f x) =
      fun x ↦ (c 0 * f x 0 + c 1 * f x 1) + c 2 * f x 2 := by
    ext x
    simp only [dotProduct, Fin.sum_univ_three]
  rw [hfun, massAvg_def,
    integral_add (f := fun x ↦ c 0 * f x 0 + c 1 * f x 1) (g := fun x ↦ c 2 * f x 2)
      (hi0.add hi1) hi2,
    integral_add (f := fun x ↦ c 0 * f x 0) (g := fun x ↦ c 1 * f x 1) hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [massAvg_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hcoord]
  ring

/-! ### 1. Generalized $H^k$ Sobolev Norm and Higher-Derivative Invariance -/

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i,j} A_{ij}^2$ of a $3 \times 3$ matrix. -/
@[expose] def frobeniusNormSq (A : Mat3) : ℝ :=
  ∑ i, ∑ j, A i j * A i j

/-- Unfolding lemma for `frobeniusNormSq`. -/
lemma frobeniusNormSq_def (A : Mat3) :
    frobeniusNormSq A = ∑ i, ∑ j, A i j * A i j := rfl

@[simp]
lemma frobeniusNormSq_apply (A : Mat3) :
    frobeniusNormSq A = ∑ i, ∑ j, A i j * A i j := rfl

/-- Mass-normalized generalized $H^k$ Sobolev norm squared (`eq:alphanorm`)
$\|\mathbf{f}\|_{H^k}^2 = \frac{1}{M}\int |\mathbf{f}|^2\,d\mu +
\frac{\alpha}{M}\int |\nabla \mathbf{f}|_F^2\,d\mu +
\frac{1}{M}\sum_{i=2}^k \beta_i \int \|D^i \mathbf{f}\|^2\,d\mu$. -/
@[expose] noncomputable def sobolevNormSq (μ : Measure Vec3) (α : ℝ) (β : ℕ → ℝ) (k : ℕ)
    (f : Vec3 → Vec3) : ℝ :=
  massL2Sq μ f + α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad f x)) +
    ∑ i ∈ Finset.Icc 2 k, β i * massAvg μ (fun x ↦ ‖iteratedFDeriv ℝ i f x‖ ^ 2)

/-- Unfolding lemma for `sobolevNormSq`. -/
lemma sobolevNormSq_def (μ : Measure Vec3) (α : ℝ) (β : ℕ → ℝ) (k : ℕ) (f : Vec3 → Vec3) :
    sobolevNormSq μ α β k f =
      massL2Sq μ f + α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad f x)) +
        ∑ i ∈ Finset.Icc 2 k, β i * massAvg μ (fun x ↦ ‖iteratedFDeriv ℝ i f x‖ ^ 2) := rfl

@[simp]
lemma sobolevNormSq_apply (μ : Measure Vec3) (α : ℝ) (β : ℕ → ℝ) (k : ℕ) (f : Vec3 → Vec3) :
    sobolevNormSq μ α β k f =
      massL2Sq μ f + α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad f x)) +
        ∑ i ∈ Finset.Icc 2 k, β i * massAvg μ (fun x ↦ ‖iteratedFDeriv ℝ i f x‖ ^ 2) := rfl

/-- Second and higher Fréchet derivatives of an affine rigid-body velocity field vanish
identically. -/
theorem iteratedFDeriv_rigidBodyVel_eq_zero (xA uA ω : Vec3) {i : ℕ} (hi : 2 ≤ i) (x : Vec3) :
    iteratedFDeriv ℝ i (rigidBodyVel xA uA ω) x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [rigidBodyVel_eq_const_add_matCLMSob]
  have h1 : ContDiff ℝ (j + 2) (fun _ : Vec3 ↦ uA - TauCeti.crossProductMatrix ℝ ω *ᵥ xA) :=
    contDiff_const
  have h2 : ContDiff ℝ (j + 2) (matCLMSob (TauCeti.crossProductMatrix ℝ ω)) :=
    (matCLMSob (TauCeti.crossProductMatrix ℝ ω)).contDiff
  change iteratedFDeriv ℝ (j + 2)
    ((fun _ : Vec3 ↦ uA - TauCeti.crossProductMatrix ℝ ω *ᵥ xA) +
      (matCLMSob (TauCeti.crossProductMatrix ℝ ω) : Vec3 → Vec3)) x = 0
  rw [iteratedFDeriv_add_apply h1.contDiffAt h2.contDiffAt,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero (j + 1)),
    ContinuousLinearMap.iteratedFDeriv_add_two]
  simp

/-- Subtracting any rigid-body velocity field leaves second and higher Fréchet derivatives of
$\mathbf{v}$ unchanged. -/
theorem iteratedFDeriv_sub_rigidBodyVel {v : Vec3 → Vec3} {i : ℕ} (hi : 2 ≤ i) {x : Vec3}
    (hv : ContDiffAt ℝ i v x) (xA uA ω : Vec3) :
    iteratedFDeriv ℝ i (fun y ↦ v y - rigidBodyVel xA uA ω y) x = iteratedFDeriv ℝ i v x := by
  change iteratedFDeriv ℝ i (v - rigidBodyVel xA uA ω) x = iteratedFDeriv ℝ i v x
  rw [iteratedFDeriv_sub_apply hv (contDiff_rigidBodyVel xA uA ω).contDiffAt,
    iteratedFDeriv_rigidBodyVel_eq_zero xA uA ω hi x, sub_zero]

/-- Higher-order derivatives ($i \ge 2$) in `sobolevNormSq` contribute a constant independent of
the rigid-body parameters $(\mathbf{x}_A, \mathbf{u}_A, \boldsymbol{\omega})$. -/
theorem sobolevNormSq_sub_rigidBodyVel_higher_indep (μ : Measure Vec3) (α : ℝ) (β : ℕ → ℝ)
    (k : ℕ) {v : Vec3 → Vec3} (hv : ContDiff ℝ k v) (xA uA ω : Vec3) :
    sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x) -
        sobolevNormSq μ α 0 1 (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      ∑ i ∈ Finset.Icc 2 k, β i * massAvg μ (fun x ↦ ‖iteratedFDeriv ℝ i v x‖ ^ 2) := by
  have hIcc1 : Finset.Icc 2 1 = ∅ := by decide
  simp only [sobolevNormSq_apply, hIcc1, Finset.sum_empty, add_zero, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hvi : ContDiff ℝ i v := hv.of_le (Nat.cast_le.mpr hi.2)
  have hderiv : (fun x ↦ ‖iteratedFDeriv ℝ i (fun y ↦ v y - rigidBodyVel xA uA ω y) x‖ ^ 2) =
      fun x ↦ ‖iteratedFDeriv ℝ i v x‖ ^ 2 := by
    ext x
    rw [iteratedFDeriv_sub_rigidBodyVel hi.1 hvi.contDiffAt]
  rw [hderiv]

/-- Frobenius norm identity expanding $\|\nabla \mathbf{v} - \boldsymbol{\Omega}\|_F^2$ in
terms of the vorticity $\mathbf{w} = \nabla \times \mathbf{v}$ and $\boldsymbol{\omega}$:
$\|\nabla \mathbf{v} - \boldsymbol{\Omega}\|_F^2 = \|\nabla \mathbf{v}\|_F^2 -
2\,\mathbf{w}\cdot\boldsymbol{\omega} + 2|\boldsymbol{\omega}|^2$. -/
theorem frobeniusNormSq_velGrad_sub_crossProductMatrix (v : Vec3 → Vec3) (x ω : Vec3) :
    frobeniusNormSq (velGrad v x - TauCeti.crossProductMatrix ℝ ω) =
      frobeniusNormSq (velGrad v x) - 2 * (vecCurl v x ⬝ᵥ ω) + 2 * (ω ⬝ᵥ ω) := by
  simp only [frobeniusNormSq_apply, Matrix.sub_apply, TauCeti.crossProductMatrix_apply,
    vecCurl_def, dotProduct, Fin.sum_univ_three]
  norm_num
  ring

/-! ### 2. Regularized Inertia Tensor and Optimal Angular Velocity -/

/-- Regularized moment of inertia tensor
$\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta} + 2 M \alpha \mathbf{I}$ for the $H^1$
variational problem (`eq:omegaalpha`). -/
@[expose] noncomputable def inertiaTensorAlpha (μ : Measure Vec3) (α : ℝ) : Mat3 :=
  inertiaTensor μ + (2 * μ.real Set.univ * α) • (1 : Mat3)

/-- Unfolding lemma for `inertiaTensorAlpha`. -/
lemma inertiaTensorAlpha_def (μ : Measure Vec3) (α : ℝ) :
    inertiaTensorAlpha μ α = inertiaTensor μ + (2 * μ.real Set.univ * α) • (1 : Mat3) := rfl

@[simp]
lemma inertiaTensorAlpha_apply (μ : Measure Vec3) (α : ℝ) (i j : Fin 3) :
    inertiaTensorAlpha μ α i j =
      inertiaTensor μ i j + (2 * μ.real Set.univ * α) * (1 : Mat3) i j := rfl

/-- Optimal rigid-body angular velocity for the generalized $H^k$ Sobolev objective
(`eq:omegaalpha`): $\boldsymbol{\omega}_\alpha = M \boldsymbol{\Theta}_\alpha^{-1}
\overline{(\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{v} - \bar{\mathbf{v}}) +
\alpha \nabla \times \mathbf{v}}$. -/
@[expose] noncomputable def optimalAngularVelAlpha (μ : Measure Vec3) (α : ℝ)
    (v : Vec3 → Vec3) : Vec3 :=
  (μ.real Set.univ) •
    ((inertiaTensorAlpha μ α)⁻¹ *ᵥ
      massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) + α • vecCurl v x))

/-- Unfolding lemma for `optimalAngularVelAlpha`. -/
lemma optimalAngularVelAlpha_def (μ : Measure Vec3) (α : ℝ) (v : Vec3 → Vec3) :
    optimalAngularVelAlpha μ α v =
      (μ.real Set.univ) •
        ((inertiaTensorAlpha μ α)⁻¹ *ᵥ
          massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) + α • vecCurl v x)) := rfl

/-- At $\alpha = 0$, the regularized inertia tensor reduces to $\boldsymbol{\Theta}$. -/
@[simp]
theorem inertiaTensorAlpha_zero (μ : Measure Vec3) :
    inertiaTensorAlpha μ 0 = inertiaTensor μ := by
  simp [inertiaTensorAlpha_def]

/-- At $\alpha = 0$, the $H^1$-optimal angular velocity reduces to $\boldsymbol{\omega}^*$. -/
@[simp]
theorem optimalAngularVelAlpha_zero (μ : Measure Vec3) (v : Vec3 → Vec3) :
    optimalAngularVelAlpha μ 0 v = optimalAngularVel μ v := by
  simp [optimalAngularVelAlpha_def, optimalAngularVel_def, angularMomentum_def,
    Matrix.mulVec_smul]

/-- `inertiaTensorAlpha μ α` is symmetric. -/
theorem inertiaTensorAlpha_isSymm (μ : Measure Vec3) (α : ℝ) :
    (inertiaTensorAlpha μ α).IsSymm := by
  ext i j
  have hsym := congr_fun (congr_fun (inertiaTensor_isSymm μ) j) i
  simp only [Matrix.transpose_apply] at hsym
  simp only [Matrix.transpose_apply, inertiaTensorAlpha_apply, Matrix.one_apply, eq_comm, hsym]

/-- `inertiaTensorAlpha μ α` is positive definite whenever `0 < μ.real Set.univ`, `0 ≤ α`, and
`inertiaTensor μ` is positive definite. -/
theorem inertiaTensorAlpha_posDef {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) {α : ℝ}
    (hα : 0 ≤ α) (hTheta : (inertiaTensor μ).PosDef) :
    (inertiaTensorAlpha μ α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (inertiaTensorAlpha_isSymm μ α) fun ω hω ↦ ?_
  rw [star_trivial, inertiaTensorAlpha_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul]
  have h1 : 0 < ω ⬝ᵥ (inertiaTensor μ *ᵥ ω) := by
    simpa [star_trivial] using hTheta.dotProduct_mulVec_pos hω
  have h2 : 0 ≤ (2 * μ.real Set.univ * α) * (ω ⬝ᵥ ω) := by
    have hdot : 0 ≤ ω ⬝ᵥ ω := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith
    exact mul_nonneg (mul_nonneg (by positivity) hα) hdot
  linarith

private lemma inertiaTensorAlpha_mulVec_optimalAngularVelAlpha {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) {α : ℝ} (hα : 0 ≤ α) (hTheta : (inertiaTensor μ).PosDef)
    (v : Vec3 → Vec3) :
    inertiaTensorAlpha μ α *ᵥ optimalAngularVelAlpha μ α v =
      (μ.real Set.univ) •
        massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) + α • vecCurl v x) := by
  have hInv : IsUnit (inertiaTensorAlpha μ α) := (inertiaTensorAlpha_posDef hM hα hTheta).isUnit
  rw [optimalAngularVelAlpha_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-! ### 3. Global Optimality and Strict Uniqueness for the $H^k$ Objective -/

private lemma sobolevNormSq_H1_sub_rigidBodyVel_quad {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {α : ℝ} (hα : 0 ≤ α) (hTheta : (inertiaTensor μ).PosDef)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3}
    (hvInt : Integrable v μ) (hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ)
    (hCurlInt : Integrable (vecCurl v) μ)
    (hvDiff : Differentiable ℝ v) (xA uA ω : Vec3) :
    sobolevNormSq μ α 0 1 (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      massL2Sq μ (fun x ↦ v x - meanVel μ v) +
        α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) -
        (μ.real Set.univ)⁻¹ *
          (optimalAngularVelAlpha μ α v ⬝ᵥ
            (inertiaTensorAlpha μ α *ᵥ optimalAngularVelAlpha μ α v)) +
        ((uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) ⬝ᵥ
          (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v)) +
        (μ.real Set.univ)⁻¹ *
          ((ω - optimalAngularVelAlpha μ α v) ⬝ᵥ
            (inertiaTensorAlpha μ α *ᵥ (ω - optimalAngularVelAlpha μ α v))) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_real_univ_pos_sob hM
  let xBar := centerOfMass μ
  let vBar := meanVel μ v
  let Δu := uA + ω ⨯₃ (xBar - xA) - vBar
  let ωStar := optimalAngularVelAlpha μ α v
  let Θα := inertiaTensorAlpha μ α
  have hv_i : ∀ i, Integrable (fun x ↦ v x i) μ := integrable_coord_sob hvInt
  have hcurl_i : ∀ i, Integrable (fun x ↦ vecCurl v x i) μ := integrable_coord_sob hCurlInt
  have hcross_i : ∀ i, Integrable (fun x ↦ ((x - xBar) ⨯₃ (v x - vBar)) i) μ :=
    integrable_coord_sob hCrossInt
  have hflucInt : Integrable (fun x ↦ v x - vBar) μ := hvInt.sub (integrable_const _)
  have hrelInt : Integrable (fun x ↦ x - xBar) μ := hx.sub (integrable_const _)
  have hfluc_i : ∀ i, Integrable (fun x ↦ (v x - vBar) i) μ := integrable_coord_sob hflucInt
  have hrel_i : ∀ i, Integrable (fun x ↦ (x - xBar) i) μ := integrable_coord_sob hrelInt
  have hRot_i : ∀ i, Integrable (fun x ↦ (ω ⨯₃ (x - xBar)) i) μ := by
    intro i
    fin_cases i <;> simp only [cross_apply]
    · exact ((hrel_i 2).const_mul _).sub ((hrel_i 1).const_mul _)
    · exact ((hrel_i 0).const_mul _).sub ((hrel_i 2).const_mul _)
    · exact ((hrel_i 1).const_mul _).sub ((hrel_i 0).const_mul _)
  have hRotSq : Integrable (fun x ↦ (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar))) μ := by
    have h1 : (fun x ↦ (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar))) =
        fun x ↦ ω ⬝ᵥ (inertiaIntegrand x xBar *ᵥ ω) := by
      ext x
      exact (dotProduct_inertiaIntegrand_mulVec x xBar ω).symm
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact (((hThetaInt 0 0).mul_const _).add ((hThetaInt 0 1).mul_const _) |>.add
        ((hThetaInt 0 2).mul_const _)).const_mul _
    · exact (((hThetaInt 1 0).mul_const _).add ((hThetaInt 1 1).mul_const _) |>.add
        ((hThetaInt 1 2).mul_const _)).const_mul _
    · exact (((hThetaInt 2 0).mul_const _).add ((hThetaInt 2 1).mul_const _) |>.add
        ((hThetaInt 2 2).mul_const _)).const_mul _
  have hFlucSq : Integrable (fun x ↦ (v x - vBar) ⬝ᵥ (v x - vBar)) μ := by
    have h1 : (fun x ↦ (v x - vBar) ⬝ᵥ (v x - vBar)) =
        fun x ↦ v x ⬝ᵥ v x - 2 * (vBar ⬝ᵥ v x) + (vBar ⬝ᵥ vBar) := by
      ext x
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
      ring
    rw [h1]
    have hlin : Integrable (fun x ↦ vBar ⬝ᵥ v x) μ := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((hv_i 0).const_mul _).add ((hv_i 1).const_mul _) |>.add ((hv_i 2).const_mul _)
    exact (hvSq.sub (hlin.const_mul 2)).add (integrable_const _)
  have hCrossFlucRot : Integrable (fun x ↦ ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) μ := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((hcross_i 0).const_mul _).add ((hcross_i 1).const_mul _)).add
      ((hcross_i 2).const_mul _)
  have hDuFluc : Integrable (fun x ↦ Δu ⬝ᵥ (v x - vBar)) μ := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((hfluc_i 0).const_mul _).add ((hfluc_i 1).const_mul _) |>.add ((hfluc_i 2).const_mul _)
  have hDuRot : Integrable (fun x ↦ Δu ⬝ᵥ (ω ⨯₃ (x - xBar))) μ := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((hRot_i 0).const_mul _).add ((hRot_i 1).const_mul _) |>.add ((hRot_i 2).const_mul _)
  have hL2_expand : massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      massL2Sq μ (fun x ↦ v x - vBar) + (Δu ⬝ᵥ Δu) -
        2 * (ω ⬝ᵥ massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar))) +
        (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (inertiaTensor μ *ᵥ ω)) := by
    have hpt : (fun x ↦ (v x - rigidBodyVel xA uA ω x) ⬝ᵥ (v x - rigidBodyVel xA uA ω x)) =
        fun x ↦ (((v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu)) -
          2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) +
          (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar))) -
          2 * (Δu ⬝ᵥ (v x - vBar)) + 2 * (Δu ⬝ᵥ (ω ⨯₃ (x - xBar))) := by
      ext x
      have hrb : v x - rigidBodyVel xA uA ω x = (v x - vBar) - Δu - ω ⨯₃ (x - xBar) := by
        ext i
        have hsub : x - xA = (xBar - xA) + (x - xBar) := by abel
        simp only [rigidBodyVel_def, Δu, hsub, map_add (crossProduct ω), Pi.sub_apply, Pi.add_apply]
        ring
      rw [hrb]
      simp [dotProduct, Fin.sum_univ_three, cross_apply]
      ring
    have havg_du1 : massAvg μ (fun x ↦ Δu ⬝ᵥ (v x - vBar)) = 0 := by
      rw [dotProduct_massAvg_sob Δu hflucInt, massAvg_sub_meanVel hM hvInt, dotProduct_zero]
    have havg_du2 : massAvg μ (fun x ↦ Δu ⬝ᵥ (ω ⨯₃ (x - xBar))) = 0 := by
      have h1 : (fun x ↦ Δu ⬝ᵥ (ω ⨯₃ (x - xBar))) =
          fun x ↦ (Δu ⨯₃ ω) ⬝ᵥ (x - xBar) := by
        ext x
        simp [dotProduct, Fin.sum_univ_three, cross_apply]
        ring
      rw [h1, dotProduct_massAvg_sob (Δu ⨯₃ ω) hrelInt, massAvg_sub_centerOfMass hM hx,
        dotProduct_zero]
    have havg_cross : massAvg μ (fun x ↦ ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) =
        ω ⬝ᵥ massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar)) :=
      dotProduct_massAvg_sob ω hCrossInt
    have hInt1 : Integrable (fun x ↦ (v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu)) μ :=
      hFlucSq.add (integrable_const _)
    have hInt2 : Integrable (fun x ↦ 2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar)))) μ :=
      hCrossFlucRot.const_mul 2
    have hsmul_du1 : (fun x ↦ 2 * (Δu ⬝ᵥ (v x - vBar))) =
        fun x ↦ (2 : ℝ) • (Δu ⬝ᵥ (v x - vBar)) := rfl
    have hsmul_du2 : (fun x ↦ 2 * (Δu ⬝ᵥ (ω ⨯₃ (x - xBar)))) =
        fun x ↦ (2 : ℝ) • (Δu ⬝ᵥ (ω ⨯₃ (x - xBar))) := rfl
    have hsmul_cr : (fun x ↦ 2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar)))) =
        fun x ↦ (2 : ℝ) • (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) := rfl
    rw [massL2Sq_def, hpt,
      massAvg_add (f := fun x ↦ (((v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu)) -
        2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) +
        (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar))) - 2 * (Δu ⬝ᵥ (v x - vBar)))
        (g := fun x ↦ 2 * (Δu ⬝ᵥ (ω ⨯₃ (x - xBar))))
        ((hInt1.sub hInt2).add hRotSq |>.sub (hDuFluc.const_mul 2)) (hDuRot.const_mul 2),
      massAvg_sub (f := fun x ↦ ((v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu)) -
        2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))) +
        (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar)))
        (g := fun x ↦ 2 * (Δu ⬝ᵥ (v x - vBar)))
        ((hInt1.sub hInt2).add hRotSq) (hDuFluc.const_mul 2),
      massAvg_add (f := fun x ↦ ((v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu)) -
        2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))))
        (g := fun x ↦ (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar)))
        (hInt1.sub hInt2) hRotSq,
      massAvg_sub (f := fun x ↦ (v x - vBar) ⬝ᵥ (v x - vBar) + (Δu ⬝ᵥ Δu))
        (g := fun x ↦ 2 * (ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar)))) hInt1 hInt2,
      massAvg_add (f := fun x ↦ (v x - vBar) ⬝ᵥ (v x - vBar)) (g := fun _ ↦ Δu ⬝ᵥ Δu)
        hFlucSq (integrable_const _),
      massAvg_const hM,
      hsmul_du1, massAvg_smul (2 : ℝ) (fun x ↦ Δu ⬝ᵥ (v x - vBar)),
      hsmul_du2, massAvg_smul (2 : ℝ) (fun x ↦ Δu ⬝ᵥ (ω ⨯₃ (x - xBar))),
      hsmul_cr, massAvg_smul (2 : ℝ) (fun x ↦ ω ⬝ᵥ ((x - xBar) ⨯₃ (v x - vBar))),
      havg_du1, havg_du2, havg_cross]
    have hrot_int : ∫ x, (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar)) ∂μ =
        ω ⬝ᵥ (inertiaTensor μ *ᵥ ω) :=
      (dotProduct_inertiaTensor_mulVec hM hThetaInt ω).symm
    simp only [massAvg_def, massL2Sq_def, smul_eq_mul, hrot_int]
    ring
  have hGrad_expand : α * massAvg μ (fun x ↦
      frobeniusNormSq (velGrad (fun y ↦ v y - rigidBodyVel xA uA ω y) x)) =
      α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) -
        2 * (ω ⬝ᵥ massAvg μ (fun x ↦ α • vecCurl v x)) +
        (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ ((2 * μ.real Set.univ * α) • (1 : Mat3) *ᵥ ω)) := by
    have hpt : (fun x ↦ frobeniusNormSq (velGrad (fun y ↦ v y - rigidBodyVel xA uA ω y) x)) =
        fun x ↦ (frobeniusNormSq (velGrad v x) - 2 * (ω ⬝ᵥ vecCurl v x)) + 2 * (ω ⬝ᵥ ω) := by
      ext x
      rw [velGrad_sub (hvDiff x) (differentiable_rigidBodyVel xA uA ω x), velGrad_rigidBodyVel,
        frobeniusNormSq_velGrad_sub_crossProductMatrix, dotProduct_comm (vecCurl v x) ω]
    have hCurlDot : Integrable (fun x ↦ ω ⬝ᵥ vecCurl v x) μ := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((hcurl_i 0).const_mul _).add ((hcurl_i 1).const_mul _) |>.add ((hcurl_i 2).const_mul _)
    have havg_curl : massAvg μ (fun x ↦ ω ⬝ᵥ vecCurl v x) = ω ⬝ᵥ massAvg μ (vecCurl v) :=
      dotProduct_massAvg_sob ω hCurlInt
    have hsmul2 : (fun x ↦ 2 * (ω ⬝ᵥ vecCurl v x)) = fun x ↦ (2 : ℝ) • (ω ⬝ᵥ vecCurl v x) := rfl
    rw [hpt, massAvg_add (f := fun x ↦ frobeniusNormSq (velGrad v x) - 2 * (ω ⬝ᵥ vecCurl v x))
        (g := fun _ ↦ 2 * (ω ⬝ᵥ ω)) (hGradSq.sub (hCurlDot.const_mul 2)) (integrable_const _),
      massAvg_sub (f := fun x ↦ frobeniusNormSq (velGrad v x))
        (g := fun x ↦ 2 * (ω ⬝ᵥ vecCurl v x)) hGradSq (hCurlDot.const_mul 2),
      hsmul2, massAvg_smul (2 : ℝ) (fun x ↦ ω ⬝ᵥ vecCurl v x),
      massAvg_const hM, havg_curl, massAvg_smul α (vecCurl v), dotProduct_smul,
      dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hM_ne : μ.real Set.univ ≠ 0 := hM.ne'
    have hcancel : (μ.real Set.univ)⁻¹ * (2 * μ.real Set.univ * α * (ω ⬝ᵥ ω)) =
        2 * α * (ω ⬝ᵥ ω) := by
      rw [show 2 * μ.real Set.univ * α * (ω ⬝ᵥ ω) = μ.real Set.univ * (2 * α * (ω ⬝ᵥ ω)) by ring,
        inv_mul_cancel_left₀ hM_ne]
    rw [hcancel]
    ring
  have hIcc1 : Finset.Icc 2 1 = ∅ := by decide
  rw [sobolevNormSq_apply, hIcc1, Finset.sum_empty, add_zero, hL2_expand, hGrad_expand]
  have hlin_comb : ω ⬝ᵥ massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar)) +
      ω ⬝ᵥ massAvg μ (fun x ↦ α • vecCurl v x) =
      (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (Θα *ᵥ ωStar)) := by
    have hadd : massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar)) +
        massAvg μ (fun x ↦ α • vecCurl v x) =
        massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar) + α • vecCurl v x) :=
      (massAvg_add hCrossInt (hCurlInt.smul α)).symm
    rw [← dotProduct_add, hadd]
    have hbal := inertiaTensorAlpha_mulVec_optimalAngularVelAlpha hM hα hTheta v
    change Θα *ᵥ ωStar =
      (μ.real Set.univ) • massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar) + α • vecCurl v x) at hbal
    rw [hbal, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hM.ne']
  have hquad_comb : ω ⬝ᵥ (inertiaTensor μ *ᵥ ω) +
      ω ⬝ᵥ ((2 * μ.real Set.univ * α) • (1 : Mat3) *ᵥ ω) = ω ⬝ᵥ (Θα *ᵥ ω) := by
    dsimp only [Θα, inertiaTensorAlpha_def]
    rw [← dotProduct_add, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hsq_complete : ω ⬝ᵥ (Θα *ᵥ ω) - 2 * (ω ⬝ᵥ (Θα *ᵥ ωStar)) =
      (ω - ωStar) ⬝ᵥ (Θα *ᵥ (ω - ωStar)) - ωStar ⬝ᵥ (Θα *ᵥ ωStar) := by
    have hsymm : ωStar ⬝ᵥ (Θα *ᵥ ω) = ω ⬝ᵥ (Θα *ᵥ ωStar) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Θα ωStar,
        (inertiaTensorAlpha_isSymm μ α).eq, dotProduct_comm]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymm]
    ring
  calc
    massL2Sq μ (fun x ↦ v x - vBar) + (Δu ⬝ᵥ Δu) -
        2 * (ω ⬝ᵥ massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar))) +
        (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (inertiaTensor μ *ᵥ ω)) +
        (α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) -
          2 * (ω ⬝ᵥ massAvg μ (fun x ↦ α • vecCurl v x)) +
          (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ ((2 * μ.real Set.univ * α) • (1 : Mat3) *ᵥ ω)))
      = massL2Sq μ (fun x ↦ v x - vBar) +
          α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) + (Δu ⬝ᵥ Δu) +
          (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (inertiaTensor μ *ᵥ ω) +
            ω ⬝ᵥ ((2 * μ.real Set.univ * α) • (1 : Mat3) *ᵥ ω)) -
          2 * (ω ⬝ᵥ massAvg μ (fun x ↦ (x - xBar) ⨯₃ (v x - vBar)) +
            ω ⬝ᵥ massAvg μ (fun x ↦ α • vecCurl v x)) := by ring
    _ = massL2Sq μ (fun x ↦ v x - vBar) +
          α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) + (Δu ⬝ᵥ Δu) +
          (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (Θα *ᵥ ω) - 2 * (ω ⬝ᵥ (Θα *ᵥ ωStar))) := by
        rw [hquad_comb, hlin_comb]
        ring
    _ = massL2Sq μ (fun x ↦ v x - vBar) +
          α * massAvg μ (fun x ↦ frobeniusNormSq (velGrad v x)) -
          (μ.real Set.univ)⁻¹ * (ωStar ⬝ᵥ (Θα *ᵥ ωStar)) + (Δu ⬝ᵥ Δu) +
          (μ.real Set.univ)⁻¹ * ((ω - ωStar) ⬝ᵥ (Θα *ᵥ (ω - ωStar))) := by
        rw [hsq_complete]
        ring

/-- Exact quadratic decomposition of the generalized $H^k$ Sobolev objective (`eq:alphanorm`)
about the optimal rigid-body parameters $(\bar{\mathbf{x}}, \bar{\mathbf{v}},
\boldsymbol{\omega}_\alpha)$. -/
theorem sobolevNormSq_sub_rigidBodyVel_eq {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℕ → ℝ) (k : ℕ) (hTheta : (inertiaTensor μ).PosDef)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3}
    (hvInt : Integrable v μ) (hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ)
    (hCurlInt : Integrable (vecCurl v) μ)
    (hvSmooth : ContDiff ℝ (max 1 k) v) (xA uA ω : Vec3) :
    sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      sobolevNormSq μ α β k (fun x ↦ v x -
        rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) x) +
        ((uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) ⬝ᵥ
          (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v)) +
        (μ.real Set.univ)⁻¹ *
          ((ω - optimalAngularVelAlpha μ α v) ⬝ᵥ
            (inertiaTensorAlpha μ α *ᵥ (ω - optimalAngularVelAlpha μ α v))) := by
  have hvDiff : Differentiable ℝ v := hvSmooth.differentiable (by simp)
  have hvk : ContDiff ℝ k v := hvSmooth.of_le (Nat.cast_le.mpr (le_max_right 1 k))
  have h1 := sobolevNormSq_sub_rigidBodyVel_higher_indep μ α β k hvk xA uA ω
  have h2 := sobolevNormSq_sub_rigidBodyVel_higher_indep μ α β k hvk
    (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v)
  have h3 := sobolevNormSq_H1_sub_rigidBodyVel_quad hM hα hTheta hx hvInt hvSq hThetaInt hCrossInt
    hGradSq hCurlInt hvDiff xA uA ω
  have h4 := sobolevNormSq_H1_sub_rigidBodyVel_quad hM hα hTheta hx hvInt hvSq hThetaInt hCrossInt
    hGradSq hCurlInt hvDiff (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v)
  have hz1 : ((meanVel μ v + optimalAngularVelAlpha μ α v ⨯₃ (centerOfMass μ - centerOfMass μ) -
      meanVel μ v) ⬝ᵥ (meanVel μ v +
        optimalAngularVelAlpha μ α v ⨯₃ (centerOfMass μ - centerOfMass μ) - meanVel μ v)) = 0 := by
    simp
  have hz2 : (μ.real Set.univ)⁻¹ *
      ((optimalAngularVelAlpha μ α v - optimalAngularVelAlpha μ α v) ⬝ᵥ
        (inertiaTensorAlpha μ α *ᵥ
          (optimalAngularVelAlpha μ α v - optimalAngularVelAlpha μ α v))) = 0 := by
    simp
  linarith

/-- Global optimality of $(\bar{\mathbf{x}}, \bar{\mathbf{v}}, \boldsymbol{\omega}_\alpha)$
for the generalized $H^k$ Sobolev norm objective (`eq:alphanorm`–`eq:omegaalpha`). -/
theorem sobolevNormSq_sub_rigidBodyVel_min {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℕ → ℝ) (k : ℕ) (hTheta : (inertiaTensor μ).PosDef)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3}
    (hvInt : Integrable v μ) (hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ)
    (hCurlInt : Integrable (vecCurl v) μ)
    (hvSmooth : ContDiff ℝ (max 1 k) v) (xA uA ω : Vec3) :
    sobolevNormSq μ α β k (fun x ↦ v x -
      rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) x) ≤
      sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x) := by
  rw [sobolevNormSq_sub_rigidBodyVel_eq hM hα β k hTheta hx hvInt hvSq hThetaInt hCrossInt
    hGradSq hCurlInt hvSmooth xA uA ω]
  have h1 : 0 ≤ (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) ⬝ᵥ
      (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith
  have h2 : 0 ≤ (μ.real Set.univ)⁻¹ *
      ((ω - optimalAngularVelAlpha μ α v) ⬝ᵥ
        (inertiaTensorAlpha μ α *ᵥ (ω - optimalAngularVelAlpha μ α v))) := by
    refine mul_nonneg (inv_nonneg.mpr hM.le) ?_
    by_cases hω : ω - optimalAngularVelAlpha μ α v = 0
    · simp [hω]
    · exact le_of_lt (by simpa [star_trivial] using
        (inertiaTensorAlpha_posDef hM hα hTheta).dotProduct_mulVec_pos hω)
  linarith

/-- Strict uniqueness of the $H^k$-optimal rigid-body velocity field: equality holds if and only
if $\boldsymbol{\omega} = \boldsymbol{\omega}_\alpha$ and $\mathbf{v}_{RB}(\cdot; \mathbf{x}_A,
\mathbf{u}_A, \boldsymbol{\omega}) = \mathbf{v}_{RB}(\cdot; \bar{\mathbf{x}}, \bar{\mathbf{v}},
\boldsymbol{\omega}_\alpha)$. -/
theorem sobolevNormSq_sub_rigidBodyVel_eq_min_iff {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℕ → ℝ) (k : ℕ) (hTheta : (inertiaTensor μ).PosDef)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3}
    (hvInt : Integrable v μ) (hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ)
    (hCurlInt : Integrable (vecCurl v) μ)
    (hvSmooth : ContDiff ℝ (max 1 k) v) (xA uA ω : Vec3) :
    sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      sobolevNormSq μ α β k (fun x ↦ v x -
        rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) x) ↔
      ω = optimalAngularVelAlpha μ α v ∧
        rigidBodyVel xA uA ω =
          rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) := by
  constructor
  · intro heq
    rw [sobolevNormSq_sub_rigidBodyVel_eq hM hα β k hTheta hx hvInt hvSq hThetaInt hCrossInt
      hGradSq hCurlInt hvSmooth xA uA ω] at heq
    have h1 : 0 ≤ (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) ⬝ᵥ
        (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith
    have h2 : 0 ≤ (μ.real Set.univ)⁻¹ *
        ((ω - optimalAngularVelAlpha μ α v) ⬝ᵥ
          (inertiaTensorAlpha μ α *ᵥ (ω - optimalAngularVelAlpha μ α v))) := by
      refine mul_nonneg (inv_nonneg.mpr hM.le) ?_
      by_cases hω : ω - optimalAngularVelAlpha μ α v = 0
      · simp [hω]
      · exact le_of_lt (by simpa [star_trivial] using
          (inertiaTensorAlpha_posDef hM hα hTheta).dotProduct_mulVec_pos hω)
    have hω_eq : ω = optimalAngularVelAlpha μ α v := by
      by_contra hne
      have hpos : 0 < (μ.real Set.univ)⁻¹ *
          ((ω - optimalAngularVelAlpha μ α v) ⬝ᵥ
            (inertiaTensorAlpha μ α *ᵥ (ω - optimalAngularVelAlpha μ α v))) :=
        mul_pos (inv_pos.mpr hM) (by simpa [star_trivial] using
          (inertiaTensorAlpha_posDef hM hα hTheta).dotProduct_mulVec_pos (sub_ne_zero.mpr hne))
      linarith
    have hdu_zero : (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) ⬝ᵥ
        (uA + ω ⨯₃ (centerOfMass μ - xA) - meanVel μ v) = 0 := by linarith
    have hu_eq : meanVel μ v = uA + ω ⨯₃ (centerOfMass μ - xA) := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hdu_zero
      have h0 : (uA + ω ⨯₃ (centerOfMass μ - xA)) 0 - meanVel μ v 0 = 0 := by nlinarith
      have h1 : (uA + ω ⨯₃ (centerOfMass μ - xA)) 1 - meanVel μ v 1 = 0 := by nlinarith
      have h2 : (uA + ω ⨯₃ (centerOfMass μ - xA)) 2 - meanVel μ v 2 = 0 := by nlinarith
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h0).symm
      · exact (sub_eq_zero.mp h1).symm
      · exact (sub_eq_zero.mp h2).symm
    refine ⟨hω_eq, ?_⟩
    rw [hω_eq] at hu_eq ⊢
    exact (rigidBodyVel_eq_iff xA uA (centerOfMass μ) (meanVel μ v) _).mpr hu_eq
  · rintro ⟨_, hrb⟩
    rw [hrb]

end Papers.arxiv_2212_06617
