module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08942.AttitudeKinematics
public import Papers.arxiv_2201_08942.RayleighRitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Combined Generalized-Coordinate Lagrangian and Forced Euler–Lagrange Equations

Formalization of the Section 4 opening forced Euler–Lagrange equation of Mohamed A. Shabara and
Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy Converters*
(`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`): the combined Rayleigh–Ritz discretized buoy
Lagrangian $\mathcal{L}(q, \dot{q}) = \mathcal{L}_D + \mathcal{L}_s$, its Fréchet derivatives
with respect to generalized velocity $\dot{q}$ and generalized coordinates $q$, and the exact
equivalence between the forced Euler–Lagrange equation and the matrix generalized-coordinate
equation of motion.

## Main declarations

- `transpose_genMassMatrix`: symmetry of $\bar{M}(\theta)$ for symmetric $\mathcal{J}_s, M_{ee}$.
- `totalBuoyModalLagrangian`, `totalBuoyModalLagrangian_eq_genMassMatrix`: combined discrete +
  modal Lagrangian in generalized coordinates $q = [r_{sa}^T, \theta^T, \eta^T]^T$.
- `hasFDerivAt_totalBuoyModalLagrangian_vel`: velocity Fréchet derivative
  $\partial \mathcal{L} / \partial \dot{q} = \bar{M}(\theta)\dot{q}$.
- `isotropicBuoyPotentialAndGyroGrad`, `hasFDerivAt_totalBuoyModalLagrangian_pos_isotropic`:
  coordinate Fréchet derivative $\partial \mathcal{L} / \partial q$ for an isotropic spherical
  inertia tensor $\mathcal{J}_s = j_s I_3$.
- `forced_eulerLagrange_iff_isotropicGenBuoyEOM`: equivalence of the forced Euler–Lagrange
  equation with $\bar{M}(\theta)\ddot{q} + \bar{a}|_{D = 0} = Q$ under isotropic spherical
  inertia $\mathcal{J}_s(s) = j_s(s) I_3$ (`bare_jrnl_new_sample4.tex:254`).
- `genBuoyPotentialAndGyroGrad`, `hasFDerivAt_totalBuoyModalLagrangian_pos`,
  `forced_eulerLagrange_iff_genBuoyEOM`, `nonIsotropic_gyroscopic_ne_zero`: general
  Euler–Lagrange equivalence for arbitrary symmetric $\mathcal{J}_s(s)$ retaining the
  Euler–Poincaré gyroscopic term $\bar{B}(\theta)^T [0, \omega_{sa} \times (\mathcal{J}_s
  \omega_{sa}), 0]^T$, together with a non-isotropic counterexample showing why isotropic
  inertia is required when the gyroscopic cross term is omitted.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eq. (17) / line 254 and Eq. (86) / line 569: `totalBuoyModalLagrangian`,
  `totalBuoyModalLagrangian_eq_genMassMatrix`, `hasFDerivAt_totalBuoyModalLagrangian_vel`,
  `isotropicBuoyPotentialAndGyroGrad`, `hasFDerivAt_totalBuoyModalLagrangian_pos_isotropic`,
  `forced_eulerLagrange_iff_isotropicGenBuoyEOM`, `genBuoyPotentialAndGyroGrad`,
  `hasFDerivAt_totalBuoyModalLagrangian_pos`, `forced_eulerLagrange_iff_genBuoyEOM`,
  `nonIsotropic_gyroscopic_ne_zero`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix
open scoped Matrix

section ForcedEulerLagrange

private lemma sum_elim_add_fl {α β : Type*} (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ + Sum.elim u₂ v₂ = Sum.elim (u₁ + u₂) (v₁ + v₂) := by
  ext (_ | _) <;> rfl

private lemma dotProductCLM_injective_coord {N : ℕ} :
    Function.Injective (dotProductCLM (n := GeneralizedCoordIdx N)) := fun _ _ huv ↦ by
  classical
  ext idx
  simpa using congrArg (fun L : (GeneralizedCoordIdx N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single idx 1)) huv

private lemma hasFDerivAt_half_quadForm_gen {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : Mᵀ = M) (x : n → ℝ) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) (dotProductCLM (M *ᵥ x)) x := by
  let P (i : n) : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  rw [show (fun y : n → ℝ ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) =
      fun y ↦ ∑ i, ∑ j, ((1 / 2 : ℝ) * M i j) * (P i y * P j y) from funext fun y ↦ by
    simp only [P, ContinuousLinearMap.proj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((P i).hasFDerivAt (x := x)).mul ((P j).hasFDerivAt (x := x))).const_mul
      ((1 / 2 : ℝ) * M i j)).congr_fderiv ?_
  ext w
  simp only [P, FunLike.coe_sum, FunLike.coe_smul, add_apply, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProductCLM_apply, dotProduct,
    Matrix.mulVec]
  have hswap : (∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x i * w j)) =
      ∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x j * w i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M j i = M i j by simpa using congrFun₂ hM i j]
  simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `genMassMatrix` when `J_s` and `M_ee` are symmetric. -/
theorem transpose_genMassMatrix {N : ℕ} (m : ℝ) {J_s : Matrix (Fin 3) (Fin 3) ℝ}
    {M_ee : Matrix (Fin N) (Fin N) ℝ} (hJ : J_sᵀ = J_s) (hM : M_eeᵀ = M_ee) (θ : Fin 3 → ℝ) :
    (genMassMatrix m J_s M_ee θ)ᵀ = genMassMatrix m J_s M_ee θ := by
  rw [genMassMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_systemMassMatrix, hJ, hM, Matrix.mul_assoc]

/-- Total Rayleigh–Ritz discretized buoy Lagrangian $\mathcal{L}(q, \dot{q}) = \mathcal{L}_D +
\mathcal{L}_s$ expressed in generalized coordinates $q = [r_{sa}^T, \theta^T, \eta^T]^T$. -/
noncomputable def totalBuoyModalLagrangian {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) : ℝ :=
  discreteLagrangian m J_s g (fun i ↦ q (Sum.inl (Sum.inl i)))
      (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
      (euler321RateToBodyOmega (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ
        fun i ↦ q_dot (Sum.inl (Sum.inr i))) +
    modalLagrangian M_ee K_ee (fun k ↦ q (Sum.inr k)) (fun k ↦ q_dot (Sum.inr k))

theorem totalBuoyModalLagrangian_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) :
    totalBuoyModalLagrangian m J_s g M_ee K_ee q q_dot =
      discreteLagrangian m J_s g (fun i ↦ q (Sum.inl (Sum.inl i)))
          (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
          (euler321RateToBodyOmega (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ
            fun i ↦ q_dot (Sum.inl (Sum.inr i))) +
        modalLagrangian M_ee K_ee (fun k ↦ q (Sum.inr k)) (fun k ↦ q_dot (Sum.inr k))  := by rfl

/-- Quadratic-form representation of `totalBuoyModalLagrangian` via `genMassMatrix`:
$\mathcal{L}(q, \dot{q}) = \frac{1}{2}\dot{q}^T \bar{M}(\theta)\dot{q} - m g r_{sa,3} -
\frac{1}{2}\eta^T K_{ee}\eta$. -/
theorem totalBuoyModalLagrangian_eq_genMassMatrix {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) :
    totalBuoyModalLagrangian m J_s g M_ee K_ee q q_dot =
      (1 / 2 : ℝ) * dotProduct q_dot
          (genMassMatrix m J_s M_ee (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ q_dot) -
        m * g * q (Sum.inl (Sum.inl 2)) -
        (1 / 2 : ℝ) * dotProduct (fun k ↦ q (Sum.inr k)) (K_ee *ᵥ fun k ↦ q (Sum.inr k)) := by
  have hqdot : q_dot = Sum.elim (Sum.elim (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
      (fun i ↦ q_dot (Sum.inl (Sum.inr i)))) (fun k ↦ q_dot (Sum.inr k)) := by
    ext ((i | i) | k) <;> rfl
  have hquad : dotProduct q_dot
      (genMassMatrix m J_s M_ee (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ q_dot) =
      dotProduct (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
        ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inl i))) +
      dotProduct (euler321RateToBodyOmega (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ
          fun i ↦ q_dot (Sum.inl (Sum.inr i)))
        (J_s *ᵥ (euler321RateToBodyOmega (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ
          fun i ↦ q_dot (Sum.inl (Sum.inr i)))) +
      dotProduct (fun k ↦ q_dot (Sum.inr k)) (M_ee *ᵥ fun k ↦ q_dot (Sum.inr k)) := by
    rw [genMassMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [hqdot]
    rw [genVelBlockMap_mulVec, systemMassMatrix_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hquad, totalBuoyModalLagrangian_def, discreteLagrangian_apply, transKineticEnergy_apply,
    rotKineticEnergy_apply, gravPotentialEnergy_apply, modalLagrangian_apply]
  ring

/-- Partial Fréchet derivative of `totalBuoyModalLagrangian` with respect to $\dot{q}$:
$\frac{\partial \mathcal{L}}{\partial \dot{q}} = \bar{M}(\theta)\dot{q}$ for symmetric
$J_s, M_{ee}$. -/
theorem hasFDerivAt_totalBuoyModalLagrangian_vel {N : ℕ} (m : ℝ)
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J_sᵀ = J_s) (hM : M_eeᵀ = M_ee) (g : ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (q q_dot : GeneralizedCoordIdx N → ℝ) :
    HasFDerivAt (fun v ↦ totalBuoyModalLagrangian m J_s g M_ee K_ee q v)
      (dotProductCLM (genMassMatrix m J_s M_ee (fun i ↦ q (Sum.inl (Sum.inr i))) *ᵥ q_dot))
      q_dot := by
  simp_rw [totalBuoyModalLagrangian_eq_genMassMatrix]
  exact ((hasFDerivAt_half_quadForm_gen
    (transpose_genMassMatrix m hJ hM (fun i ↦ q (Sum.inl (Sum.inr i))))
    q_dot).sub_const _).sub_const _

private lemma euler321_omega_norm_sq (θ θ_dot : Fin 3 → ℝ) :
    dotProduct (euler321RateToBodyOmega θ *ᵥ θ_dot) (euler321RateToBodyOmega θ *ᵥ θ_dot) =
      θ_dot 0 ^ 2 - 2 * Real.sin (θ 1) * θ_dot 0 * θ_dot 2 + θ_dot 1 ^ 2 + θ_dot 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, euler321RateToBodyOmega_apply,
    Fin.isValue]
  linear_combination
    (θ_dot 0 ^ 2 * Real.cos (θ 1) ^ 2 + θ_dot 1 ^ 2) * Real.sin_sq_add_cos_sq (θ 2) +
    θ_dot 0 ^ 2 * Real.sin_sq_add_cos_sq (θ 1)

/-- Generalized coordinate gradient $\frac{\partial \mathcal{L}}{\partial q}$ of
`totalBuoyModalLagrangian` for an isotropic spherical inertia tensor $\mathcal{J}_s = j_s I_3$. -/
noncomputable def isotropicBuoyPotentialAndGyroGrad {N : ℕ} (m j_s g : ℝ)
    (K_ee : Matrix (Fin N) (Fin N) ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) :
    GeneralizedCoordIdx N → ℝ :=
  Sum.elim
    (Sum.elim (-(m * g) • ![0, 0, 1])
      ![0, -j_s * Real.cos (q (Sum.inl (Sum.inr 1))) *
        q_dot (Sum.inl (Sum.inr 0)) * q_dot (Sum.inl (Sum.inr 2)), 0])
    (-(K_ee *ᵥ fun k ↦ q (Sum.inr k)))

theorem isotropicBuoyPotentialAndGyroGrad_def {N : ℕ} (m j_s g : ℝ)
    (K_ee : Matrix (Fin N) (Fin N) ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) :
    isotropicBuoyPotentialAndGyroGrad m j_s g K_ee q q_dot =
      Sum.elim
        (Sum.elim (-(m * g) • ![0, 0, 1])
          ![0, -j_s * Real.cos (q (Sum.inl (Sum.inr 1))) *
            q_dot (Sum.inl (Sum.inr 0)) * q_dot (Sum.inl (Sum.inr 2)), 0])
        (-(K_ee *ᵥ fun k ↦ q (Sum.inr k)))  := by rfl

/-- Partial Fréchet derivative of `totalBuoyModalLagrangian` with respect to $q$ for an isotropic
spherical inertia tensor $\mathcal{J}_s = j_s I_3$ and symmetric stiffness matrix $K_{ee}$. -/
theorem hasFDerivAt_totalBuoyModalLagrangian_pos_isotropic {N : ℕ} (m j_s g : ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) {K_ee : Matrix (Fin N) (Fin N) ℝ} (hK : K_eeᵀ = K_ee)
    (q q_dot : GeneralizedCoordIdx N → ℝ) :
    HasFDerivAt (fun x ↦ totalBuoyModalLagrangian m (j_s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) g
        M_ee K_ee x q_dot)
      (dotProductCLM (isotropicBuoyPotentialAndGyroGrad m j_s g K_ee q q_dot)) q := by
  let P_z : (GeneralizedCoordIdx N → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl (2 : Fin 3)))
  let P_θ1 : (GeneralizedCoordIdx N → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr (1 : Fin 3)))
  let P_η : (GeneralizedCoordIdx N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr k)
  let c₀ : ℝ := transKineticEnergy m (fun i ↦ q_dot (Sum.inl (Sum.inl i))) +
    (1 / 2 : ℝ) * j_s * (q_dot (Sum.inl (Sum.inr 0)) ^ 2 + q_dot (Sum.inl (Sum.inr 1)) ^ 2 +
      q_dot (Sum.inl (Sum.inr 2)) ^ 2) +
    (1 / 2 : ℝ) * dotProduct (fun k ↦ q_dot (Sum.inr k)) (M_ee *ᵥ fun k ↦ q_dot (Sum.inr k))
  have hexpand : (fun x : GeneralizedCoordIdx N → ℝ ↦
      totalBuoyModalLagrangian m (j_s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) g M_ee K_ee x q_dot) =
      fun x ↦ c₀ + (-j_s * q_dot (Sum.inl (Sum.inr 0)) * q_dot (Sum.inl (Sum.inr 2))) *
          Real.sin (P_θ1 x) -
        (m * g) * P_z x - (1 / 2 : ℝ) * dotProduct (P_η x) (K_ee *ᵥ P_η x) := by
    ext x
    rw [totalBuoyModalLagrangian_def, discreteLagrangian_apply, rotKineticEnergy_apply,
      gravPotentialEnergy_apply, modalLagrangian_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, euler321_omega_norm_sq]
    dsimp [c₀, P_z, P_θ1, P_η]
    ring
  rw [hexpand]
  have hsin : HasFDerivAt (fun x ↦ Real.sin (P_θ1 x))
      (Real.cos (P_θ1 q) • P_θ1) q :=
    (Real.hasDerivAt_sin (P_θ1 q)).comp_hasFDerivAt q (P_θ1.hasFDerivAt (x := q))
  have hmodal : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * dotProduct (P_η x) (K_ee *ᵥ P_η x))
      ((dotProductCLM (K_ee *ᵥ P_η q)).comp P_η) q :=
    (hasFDerivAt_half_quadForm_gen hK (P_η q)).comp q (P_η.hasFDerivAt (x := q))
  have hcomb := (((hsin.const_mul (-j_s * q_dot (Sum.inl (Sum.inr 0)) *
      q_dot (Sum.inl (Sum.inr 2)))).const_add c₀).sub
    ((P_z.hasFDerivAt (x := q)).const_mul (m * g))).sub hmodal
  refine hcomb.congr_fderiv ?_
  ext w
  have hPη : P_η q = fun k ↦ q (Sum.inr k) := rfl
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hPη, P_z, P_θ1, P_η,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul, dotProductCLM_apply,
    isotropicBuoyPotentialAndGyroGrad, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.smul_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul,
    Finset.sum_neg_distrib]
  ring

private lemma euler321_isotropic_gram_mulVec (j : ℝ) (θ u : Fin 3 → ℝ) :
    ((euler321RateToBodyOmega θ)ᵀ * (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        euler321RateToBodyOmega θ) *ᵥ u =
      ![j * (u 0 - Real.sin (θ 1) * u 2),
        j * u 1,
        j * (-Real.sin (θ 1) * u 0 + u 2)] := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec]
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_zero]
    linear_combination j * u 0 * Real.cos (θ 1) ^ 2 * Real.sin_sq_add_cos_sq (θ 2) +
      j * u 0 * Real.sin_sq_add_cos_sq (θ 1)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination j * u 1 * Real.sin_sq_add_cos_sq (θ 2)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma euler321_isotropic_gyro_vec (j j_dot : ℝ) (θ θ_dot : Fin 3 → ℝ) :
    (euler321RateToBodyOmega θ)ᵀ *ᵥ
        ((j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            (euler321RateToBodyOmegaDeriv θ θ_dot *ᵥ θ_dot) +
          (j_dot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            (euler321RateToBodyOmega θ *ᵥ θ_dot)) =
      ![j_dot * (θ_dot 0 - Real.sin (θ 1) * θ_dot 2) -
          j * Real.cos (θ 1) * θ_dot 1 * θ_dot 2,
        j_dot * θ_dot 1 + j * Real.cos (θ 1) * θ_dot 0 * θ_dot 2,
        j_dot * (-Real.sin (θ 1) * θ_dot 0 + θ_dot 2) -
          j * Real.cos (θ 1) * θ_dot 1 * θ_dot 0] := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  have hgram := euler321_isotropic_gram_mulVec 1 θ θ_dot
  rw [one_smul, Matrix.mul_one] at hgram
  rw [hgram]
  ext i
  fin_cases i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply,
      euler321RateToBodyOmegaDeriv_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linear_combination
      -j * θ_dot 0 * θ_dot 1 * Real.sin (θ 1) * Real.cos (θ 1) * Real.sin_sq_add_cos_sq (θ 2) -
      j * θ_dot 1 * θ_dot 2 * Real.cos (θ 1) * Real.sin_sq_add_cos_sq (θ 2)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply,
      euler321RateToBodyOmegaDeriv_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    linear_combination j * Real.cos (θ 1) * θ_dot 0 * θ_dot 2 * Real.sin_sq_add_cos_sq (θ 2)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, euler321RateToBodyOmega_apply,
      euler321RateToBodyOmegaDeriv_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- **Forced Generalized Euler–Lagrange Equivalence**: along any differentiable trajectory $q(s)$
with velocity $\dot{q}(s)$, acceleration $\ddot{q}$ at $t$, symmetric $M_{ee}, K_{ee}$, and
isotropic spherical inertia tensor $\mathcal{J}_s(s) = j_s(s) I_3$, the forced Lagrange equation
$\frac{d}{dt}\bigl(\frac{\partial \mathcal{L}}{\partial \dot{q}}\bigr) -
\frac{\partial \mathcal{L}}{\partial q} = Q$ at $t$ is identically equivalent to the undamped
generalized-coordinate buoy equation $\bar{M}(\theta(t))\ddot{q} + \bar{a}|_{D = 0} = Q$. -/
theorem forced_eulerLagrange_iff_isotropicGenBuoyEOM {N : ℕ} {m g t j_s_dot : ℝ}
    {j_s : ℝ → ℝ} {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    {q q_dot p_q : ℝ → GeneralizedCoordIdx N → ℝ}
    {q_ddot f_q dp_q Q : GeneralizedCoordIdx N → ℝ}
    (hM : M_eeᵀ = M_ee) (hK : K_eeᵀ = K_ee)
    (hp_q : ∀ s, HasFDerivAt (fun v ↦ totalBuoyModalLagrangian m
        (j_s s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) g M_ee K_ee (q s) v)
      (dotProductCLM (p_q s)) (q_dot s))
    (hf_q : HasFDerivAt (fun x ↦ totalBuoyModalLagrangian m
        (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) g M_ee K_ee x (q_dot t))
      (dotProductCLM f_q) (q t))
    (hq : ∀ idx, HasDerivAt (fun s ↦ q s idx) (q_dot t idx) t)
    (hq_dot : ∀ idx, HasDerivAt (fun s ↦ q_dot s idx) (q_ddot idx) t)
    (hj_s : HasDerivAt j_s j_s_dot t)
    (hdp_q : ∀ idx, HasDerivAt (fun s ↦ p_q s idx) (dp_q idx) t) :
    let θ_t := fun i ↦ q t (Sum.inl (Sum.inr i))
    let η_t := fun k ↦ q t (Sum.inr k)
    dp_q - f_q = Q ↔
      genMassMatrix m (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M_ee θ_t *ᵥ q_ddot +
        genBiasVec m g (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (j_s_dot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) = Q := by
  intro θ_t η_t
  have hJ_symm : ∀ s, (j_s s • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ =
      j_s s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun s ↦ by simp
  have hp_eq : ∀ s, p_q s =
      genMassMatrix m (j_s s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M_ee
        (fun i ↦ q s (Sum.inl (Sum.inr i))) *ᵥ q_dot s :=
    fun s ↦ dotProductCLM_injective_coord
      ((hp_q s).unique (hasFDerivAt_totalBuoyModalLagrangian_vel m (hJ_symm s) hM g K_ee
        (q s) (q_dot s)))
  have hf_eq : f_q = isotropicBuoyPotentialAndGyroGrad m (j_s t) g K_ee (q t) (q_dot t) :=
    dotProductCLM_injective_coord
      (hf_q.unique (hasFDerivAt_totalBuoyModalLagrangian_pos_isotropic m (j_s t) g M_ee hK
        (q t) (q_dot t)))
  have hblock_mul : ∀ (j : ℝ) (θ : Fin 3 → ℝ) (v : GeneralizedCoordIdx N → ℝ),
      genMassMatrix m (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M_ee θ *ᵥ v =
        Sum.elim
          (Sum.elim (m • fun i ↦ v (Sum.inl (Sum.inl i)))
            ![j * (v (Sum.inl (Sum.inr 0)) - Real.sin (θ 1) * v (Sum.inl (Sum.inr 2))),
              j * v (Sum.inl (Sum.inr 1)),
              j * (-Real.sin (θ 1) * v (Sum.inl (Sum.inr 0)) + v (Sum.inl (Sum.inr 2)))])
          (M_ee *ᵥ fun k ↦ v (Sum.inr k)) := fun j θ v ↦ by
    have hv : v = Sum.elim (Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i)))
        (fun i ↦ v (Sum.inl (Sum.inr i)))) (fun k ↦ v (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    rw [genMassMatrix_eq_fromBlocks]
    conv_lhs => rw [hv]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, euler321_isotropic_gram_mulVec]
  have hp_block : ∀ s, p_q s = Sum.elim
      (Sum.elim (m • fun i ↦ q_dot s (Sum.inl (Sum.inl i)))
        ![j_s s * (q_dot s (Sum.inl (Sum.inr 0)) -
            Real.sin (q s (Sum.inl (Sum.inr 1))) * q_dot s (Sum.inl (Sum.inr 2))),
          j_s s * q_dot s (Sum.inl (Sum.inr 1)),
          j_s s * (-Real.sin (q s (Sum.inl (Sum.inr 1))) * q_dot s (Sum.inl (Sum.inr 0)) +
            q_dot s (Sum.inl (Sum.inr 2)))])
      (M_ee *ᵥ fun k ↦ q_dot s (Sum.inr k)) :=
    fun s ↦ (hp_eq s).trans (hblock_mul (j_s s) (fun i ↦ q s (Sum.inl (Sum.inr i))) (q_dot s))
  have hbias : genBiasVec m g (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (j_s_dot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) =
      Sum.elim
        (Sum.elim ((m * g) • ![0, 0, 1])
          ![j_s_dot * (q_dot t (Sum.inl (Sum.inr 0)) -
              Real.sin (θ_t 1) * q_dot t (Sum.inl (Sum.inr 2))) -
              j_s t * Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 1)) *
                q_dot t (Sum.inl (Sum.inr 2)),
            j_s_dot * q_dot t (Sum.inl (Sum.inr 1)) +
              j_s t * Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 0)) *
                q_dot t (Sum.inl (Sum.inr 2)),
            j_s_dot * (-Real.sin (θ_t 1) * q_dot t (Sum.inl (Sum.inr 0)) +
              q_dot t (Sum.inl (Sum.inr 2))) -
              j_s t * Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 1)) *
                q_dot t (Sum.inl (Sum.inr 0))])
        (K_ee *ᵥ η_t) := by
    have hqd : q_dot t = Sum.elim (Sum.elim (fun i ↦ q_dot t (Sum.inl (Sum.inl i)))
        (fun i ↦ q_dot t (Sum.inl (Sum.inr i)))) (fun k ↦ q_dot t (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    rw [genBiasVec_def, systemDampingMatrix_def, Matrix.fromBlocks_zero, Matrix.fromBlocks_zero,
      Matrix.zero_mulVec, add_zero]
    conv_lhs =>
      arg 2; arg 1; arg 2; rw [hqd]
    rw [genVelBlockMapDeriv_mulVec, systemMassMatrix_mulVec, smul_zero,
      Matrix.mulVec_zero, systemRestoringVec_def, sum_elim_add_fl, sum_elim_add_fl, zero_add,
      zero_add, transpose_genVelBlockMap_mulVec]
    have hqd_rot : (fun i ↦ (((fun i ↦ q_dot t (Sum.inl (Sum.inl i))) ⊕ᵥ
        fun i ↦ q_dot t (Sum.inl (Sum.inr i))) ⊕ᵥ fun k ↦ q_dot t (Sum.inr k))
          (Sum.inl (Sum.inr i))) = fun i ↦ q_dot t (Sum.inl (Sum.inr i))  := by rfl
    rw [hqd_rot, euler321_isotropic_gyro_vec]
  have hsin1 : HasDerivAt (fun s ↦ Real.sin (q s (Sum.inl (Sum.inr 1))))
      (Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 1))) t :=
    (hq (Sum.inl (Sum.inr 1))).sin
  have hdp_eq : dp_q - f_q =
      genMassMatrix m (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) M_ee θ_t *ᵥ q_ddot +
        genBiasVec m g (j_s t • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (j_s_dot • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) := by
    rw [hf_eq, isotropicBuoyPotentialAndGyroGrad_def, hblock_mul, hbias]
    ext idx
    rcases idx with ((i | i) | k)
    · have htr : HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inl i)))
          (m * q_ddot (Sum.inl (Sum.inl i))) t := by
        simp_rw [hp_block, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
        exact (hq_dot (Sum.inl (Sum.inl i))).const_mul m
      rw [Pi.sub_apply, (hdp_q (Sum.inl (Sum.inl i))).unique htr]
      simp only [Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, neg_mul]
      ring
    · fin_cases i
      · rw [Fin.zero_eta, Pi.sub_apply]
        have hd0 : HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inr 0)))
            (j_s_dot * (q_dot t (Sum.inl (Sum.inr 0)) -
                Real.sin (θ_t 1) * q_dot t (Sum.inl (Sum.inr 2))) +
              j_s t * (q_ddot (Sum.inl (Sum.inr 0)) -
                (Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 1)) * q_dot t (Sum.inl (Sum.inr 2)) +
                  Real.sin (θ_t 1) * q_ddot (Sum.inl (Sum.inr 2))))) t := by
          simp_rw [hp_block, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
          exact hj_s.mul ((hq_dot (Sum.inl (Sum.inr 0))).sub
            (hsin1.mul (hq_dot (Sum.inl (Sum.inr 2)))))
        rw [(hdp_q (Sum.inl (Sum.inr 0))).unique hd0]
        simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, θ_t]
        ring
      · rw [Fin.mk_one, Pi.sub_apply]
        have hd1 : HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inr 1)))
            (j_s_dot * q_dot t (Sum.inl (Sum.inr 1)) +
              j_s t * q_ddot (Sum.inl (Sum.inr 1))) t := by
          simp_rw [hp_block, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact hj_s.mul (hq_dot (Sum.inl (Sum.inr 1)))
        rw [(hdp_q (Sum.inl (Sum.inr 1))).unique hd1]
        simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
          Matrix.cons_val_zero, θ_t]
        ring
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply]
        have hd2 : HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inr 2)))
            (j_s_dot * (-Real.sin (θ_t 1) * q_dot t (Sum.inl (Sum.inr 0)) +
                q_dot t (Sum.inl (Sum.inr 2))) +
              j_s t * ((-Real.cos (θ_t 1) * q_dot t (Sum.inl (Sum.inr 1)) *
                  q_dot t (Sum.inl (Sum.inr 0)) +
                -Real.sin (θ_t 1) * q_ddot (Sum.inl (Sum.inr 0))) +
                q_ddot (Sum.inl (Sum.inr 2)))) t := by
          simp_rw [hp_block, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          exact hj_s.mul (((hsin1.neg.congr_deriv (by ring)).mul
            (hq_dot (Sum.inl (Sum.inr 0)))).add (hq_dot (Sum.inl (Sum.inr 2))))
        rw [(hdp_q (Sum.inl (Sum.inr 2))).unique hd2]
        simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, θ_t]
        ring
    · have hmod : HasDerivAt (fun s ↦ p_q s (Sum.inr k))
          ((M_ee *ᵥ fun l ↦ q_ddot (Sum.inr l)) k) t := by
        simp_rw [hp_block, Sum.elim_inr, Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
          (show HasDerivAt (fun s ↦ M_ee k l * q_dot s (Sum.inr l)) _ t from
            (hq_dot (Sum.inr l)).const_mul (M_ee k l))
      rw [Pi.sub_apply, (hdp_q (Sum.inr k)).unique hmod]
      simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, η_t]
      ring
  rw [hdp_eq]

private noncomputable def euler321RateToBodyOmega_fderivCLM (θ θ_dot : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun w := euler321RateToBodyOmegaDeriv θ w *ᵥ θ_dot
  map_add' u v := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  map_smul' c w := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  cont := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun a ↦ (euler321RateToBodyOmegaDeriv θ a *ᵥ θ_dot) 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        euler321RateToBodyOmegaDeriv_apply, Fin.isValue]
      fun_prop
    · change Continuous fun a ↦ (euler321RateToBodyOmegaDeriv θ a *ᵥ θ_dot) 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        euler321RateToBodyOmegaDeriv_apply, Fin.isValue]
      fun_prop
    · change Continuous fun a ↦ (euler321RateToBodyOmegaDeriv θ a *ᵥ θ_dot) 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        euler321RateToBodyOmegaDeriv_apply, Fin.isValue]
      fun_prop

private lemma hasFDerivAt_euler321RateToBodyOmega_mulVec (θ θ_dot : Fin 3 → ℝ) :
    HasFDerivAt (fun x ↦ euler321RateToBodyOmega x *ᵥ θ_dot)
      (euler321RateToBodyOmega_fderivCLM θ θ_dot) θ := by
  let P1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let P2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hsin1 : HasFDerivAt (fun x ↦ Real.sin (P1 x)) (Real.cos (P1 θ) • P1) θ :=
    (Real.hasDerivAt_sin (P1 θ)).comp_hasFDerivAt θ (P1.hasFDerivAt (x := θ))
  have hcos1 : HasFDerivAt (fun x ↦ Real.cos (P1 x)) (-Real.sin (P1 θ) • P1) θ :=
    (Real.hasDerivAt_cos (P1 θ)).comp_hasFDerivAt θ (P1.hasFDerivAt (x := θ))
  have hsin2 : HasFDerivAt (fun x ↦ Real.sin (P2 x)) (Real.cos (P2 θ) • P2) θ :=
    (Real.hasDerivAt_sin (P2 θ)).comp_hasFDerivAt θ (P2.hasFDerivAt (x := θ))
  have hcos2 : HasFDerivAt (fun x ↦ Real.cos (P2 x)) (-Real.sin (P2 θ) • P2) θ :=
    (Real.hasDerivAt_cos (P2 θ)).comp_hasFDerivAt θ (P2.hasFDerivAt (x := θ))
  let F0 : (Fin 3 → ℝ) →L[ℝ] ℝ := (-(θ_dot 0 * Real.cos (θ 1))) • P1
  let F1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (θ_dot 0 • (Real.cos (θ 1) • (Real.cos (θ 2) • P2) + Real.sin (θ 2) • (-Real.sin (θ 1) • P1))) +
      θ_dot 1 • (-Real.sin (θ 2) • P2)
  let F2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (θ_dot 0 • (Real.cos (θ 1) • (-Real.sin (θ 2) • P2) +
        Real.cos (θ 2) • (-Real.sin (θ 1) • P1))) -
      θ_dot 1 • (Real.cos (θ 2) • P2)
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 0) F0 θ := by
    have heq : (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 0) =
        fun x ↦ (-Real.sin (P1 x)) * θ_dot 0 + θ_dot 2 := by
      ext x; simp [P1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]
    refine (((hsin1.neg).mul_const (θ_dot 0)).add_const (θ_dot 2)).congr_fderiv ?_
    ext w
    simp [F0, P1]
    ring
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 1) F1 θ := by
    have heq : (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 1) =
        fun x ↦ (Real.cos (P1 x) * Real.sin (P2 x)) * θ_dot 0 + Real.cos (P2 x) * θ_dot 1 := by
      ext x; simp [P1, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]
    refine (((hcos1.mul hsin2).mul_const (θ_dot 0)).add
      (hcos2.mul_const (θ_dot 1))).congr_fderiv ?_
    ext w
    simp [F1, P1, P2]
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 2) F2 θ := by
    have heq : (fun x : Fin 3 → ℝ ↦ (euler321RateToBodyOmega x *ᵥ θ_dot) 2) =
        fun x ↦ (Real.cos (P1 x) * Real.cos (P2 x)) * θ_dot 0 - Real.sin (P2 x) * θ_dot 1 := by
      ext x; simp [P1, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [heq]
    refine (((hcos1.mul hcos2).mul_const (θ_dot 0)).sub
      (hsin2.mul_const (θ_dot 1))).congr_fderiv ?_
    ext w
    simp [F2, P1, P2]
  have hpi : HasFDerivAt (fun x : Fin 3 → ℝ ↦ euler321RateToBodyOmega x *ᵥ θ_dot)
      (ContinuousLinearMap.pi ![F0, F1, F2]) θ :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
  refine hpi.congr_fderiv ?_
  ext w i
  fin_cases i
  · simp [euler321RateToBodyOmega_fderivCLM, F0, P1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [euler321RateToBodyOmega_fderivCLM, F1, P1, P2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  · simp [euler321RateToBodyOmega_fderivCLM, F2, P1, P2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring

/-- Generalized coordinate gradient $\frac{\partial \mathcal{L}}{\partial q}$ of
`totalBuoyModalLagrangian` for an arbitrary symmetric inertia tensor $\mathcal{J}_s$. -/
noncomputable def genBuoyPotentialAndGyroGrad {N : ℕ} (m : ℝ)
    (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (q q_dot : GeneralizedCoordIdx N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  let θ := fun i ↦ q (Sum.inl (Sum.inr i))
  let θ_dot := fun i ↦ q_dot (Sum.inl (Sum.inr i))
  let p := J_s *ᵥ (euler321RateToBodyOmega θ *ᵥ θ_dot)
  Sum.elim
    (Sum.elim (-(m * g) • ![0, 0, 1])
      (fun j : Fin 3 ↦ dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single j 1) *ᵥ θ_dot)))
    (-(K_ee *ᵥ fun k ↦ q (Sum.inr k)))

theorem genBuoyPotentialAndGyroGrad_def {N : ℕ} (m : ℝ)
    (J_s : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (q q_dot : GeneralizedCoordIdx N → ℝ) :
    genBuoyPotentialAndGyroGrad m J_s g K_ee q q_dot =
      let θ := fun i ↦ q (Sum.inl (Sum.inr i))
      let θ_dot := fun i ↦ q_dot (Sum.inl (Sum.inr i))
      let p := J_s *ᵥ (euler321RateToBodyOmega θ *ᵥ θ_dot)
      Sum.elim
        (Sum.elim (-(m * g) • ![0, 0, 1])
          (fun j : Fin 3 ↦ dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single j 1) *ᵥ θ_dot)))
        (-(K_ee *ᵥ fun k ↦ q (Sum.inr k)))  := by rfl

/-- Partial Fréchet derivative of `totalBuoyModalLagrangian` with respect to $q$ for any symmetric
inertia tensor $\mathcal{J}_s$ and symmetric stiffness matrix $K_{ee}$. -/
theorem hasFDerivAt_totalBuoyModalLagrangian_pos {N : ℕ} (m : ℝ)
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} (M_ee : Matrix (Fin N) (Fin N) ℝ)
    {K_ee : Matrix (Fin N) (Fin N) ℝ} (hJ : J_sᵀ = J_s) (hK : K_eeᵀ = K_ee)
    (g : ℝ) (q q_dot : GeneralizedCoordIdx N → ℝ) :
    HasFDerivAt (fun x ↦ totalBuoyModalLagrangian m J_s g M_ee K_ee x q_dot)
      (dotProductCLM (genBuoyPotentialAndGyroGrad m J_s g K_ee q q_dot)) q := by
  let P_z : (GeneralizedCoordIdx N → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl (2 : Fin 3)))
  let P_θ : (GeneralizedCoordIdx N → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr i))
  let P_η : (GeneralizedCoordIdx N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr k)
  let c₀ : ℝ := transKineticEnergy m (fun i ↦ q_dot (Sum.inl (Sum.inl i))) +
    (1 / 2 : ℝ) * dotProduct (fun k ↦ q_dot (Sum.inr k)) (M_ee *ᵥ fun k ↦ q_dot (Sum.inr k))
  let θ := P_θ q
  let θ_dot : Fin 3 → ℝ := fun i ↦ q_dot (Sum.inl (Sum.inr i))
  have hexpand : (fun x : GeneralizedCoordIdx N → ℝ ↦
      totalBuoyModalLagrangian m J_s g M_ee K_ee x q_dot) =
      fun x ↦ c₀ + (1 / 2 : ℝ) * dotProduct (euler321RateToBodyOmega (P_θ x) *ᵥ θ_dot)
          (J_s *ᵥ (euler321RateToBodyOmega (P_θ x) *ᵥ θ_dot)) -
        (m * g) * P_z x - (1 / 2 : ℝ) * dotProduct (P_η x) (K_ee *ᵥ P_η x) := by
    ext x
    rw [totalBuoyModalLagrangian_def, discreteLagrangian_apply, rotKineticEnergy_apply,
      gravPotentialEnergy_apply, modalLagrangian_apply]
    dsimp [c₀, P_z, P_θ, P_η, θ_dot]
    ring
  rw [hexpand]
  have hω : HasFDerivAt ((fun y ↦ euler321RateToBodyOmega y *ᵥ θ_dot) ∘ P_θ)
      ((euler321RateToBodyOmega_fderivCLM θ θ_dot).comp P_θ) q :=
    (hasFDerivAt_euler321RateToBodyOmega_mulVec θ θ_dot).comp q (P_θ.hasFDerivAt (x := q))
  have hrot : HasFDerivAt
      ((fun y ↦ (1 / 2 : ℝ) * dotProduct y (J_s *ᵥ y)) ∘
        ((fun y ↦ euler321RateToBodyOmega y *ᵥ θ_dot) ∘ P_θ))
      ((dotProductCLM (J_s *ᵥ (euler321RateToBodyOmega θ *ᵥ θ_dot))).comp
        ((euler321RateToBodyOmega_fderivCLM θ θ_dot).comp P_θ)) q :=
    (hasFDerivAt_half_quadForm_gen hJ (euler321RateToBodyOmega θ *ᵥ θ_dot)).comp q hω
  have hmodal : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * dotProduct (P_η x) (K_ee *ᵥ P_η x))
      ((dotProductCLM (K_ee *ᵥ P_η q)).comp P_η) q :=
    (hasFDerivAt_half_quadForm_gen hK (P_η q)).comp q (P_η.hasFDerivAt (x := q))
  have hcomb := ((hrot.const_add c₀).sub
    ((P_z.hasFDerivAt (x := q)).const_mul (m * g))).sub hmodal
  refine hcomb.congr_fderiv ?_
  ext w
  have hw_θ : P_θ w = ∑ j : Fin 3, w (Sum.inl (Sum.inr j)) • Pi.single j (1 : ℝ) := by
    ext j
    simp [P_θ, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hlin : (euler321RateToBodyOmega_fderivCLM θ θ_dot) (P_θ w) =
      ∑ j : Fin 3, w (Sum.inl (Sum.inr j)) •
        euler321RateToBodyOmega_fderivCLM θ θ_dot (Pi.single j 1) := by
    rw [hw_θ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  have hPη : P_η q = fun k ↦ q (Sum.inr k) := rfl
  have hPθ : P_θ q = fun i ↦ q (Sum.inl (Sum.inr i)) := rfl
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hlin]
  simp only [smul_eq_mul, dotProductCLM_apply, euler321RateToBodyOmega_fderivCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hPη, hPθ, P_z, P_η,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, genBuoyPotentialAndGyroGrad,
    dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, neg_mul, Finset.sum_neg_distrib, θ, θ_dot]
  ring

private lemma euler321_maurer_cartan_gyro (θ θ_dot p : Fin 3 → ℝ) :
    (euler321RateToBodyOmegaDeriv θ θ_dot)ᵀ *ᵥ p -
      (fun j : Fin 3 ↦ dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single j 1) *ᵥ θ_dot)) =
      (euler321RateToBodyOmega θ)ᵀ *ᵥ ((euler321RateToBodyOmega θ *ᵥ θ_dot) ⨯₃ p) := by
  ext j
  fin_cases j
  · change ((euler321RateToBodyOmegaDeriv θ θ_dot)ᵀ *ᵥ p) 0 -
        dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single 0 1) *ᵥ θ_dot) =
        ((euler321RateToBodyOmega θ)ᵀ *ᵥ ((euler321RateToBodyOmega θ *ᵥ θ_dot) ⨯₃ p)) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      euler321RateToBodyOmegaDeriv_apply, euler321RateToBodyOmega_apply, cross_apply, Fin.isValue,
      Pi.single_apply, one_mul, zero_mul]
    norm_num
    ring_nf
    rw [Real.sin_sq (θ 2)]
    ring
  · change ((euler321RateToBodyOmegaDeriv θ θ_dot)ᵀ *ᵥ p) 1 -
        dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single 1 1) *ᵥ θ_dot) =
        ((euler321RateToBodyOmega θ)ᵀ *ᵥ ((euler321RateToBodyOmega θ *ᵥ θ_dot) ⨯₃ p)) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      euler321RateToBodyOmegaDeriv_apply, euler321RateToBodyOmega_apply, cross_apply, Fin.isValue,
      Pi.single_apply, one_mul, zero_mul]
    norm_num
    ring_nf
    rw [Real.sin_sq (θ 2)]
    ring
  · change ((euler321RateToBodyOmegaDeriv θ θ_dot)ᵀ *ᵥ p) 2 -
        dotProduct p (euler321RateToBodyOmegaDeriv θ (Pi.single 2 1) *ᵥ θ_dot) =
        ((euler321RateToBodyOmega θ)ᵀ *ᵥ ((euler321RateToBodyOmega θ *ᵥ θ_dot) ⨯₃ p)) 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      euler321RateToBodyOmegaDeriv_apply, euler321RateToBodyOmega_apply, cross_apply, Fin.isValue,
      Pi.single_apply, one_mul, zero_mul]
    norm_num
    ring_nf

/-- **General Forced Euler–Lagrange Equivalence (Euler–Poincaré form)**: along any differentiable
trajectory $q(s)$ with velocity $\dot{q}(s)$, acceleration $\ddot{q}$ at $t$, symmetric
$M_{ee}, K_{ee}$, and general time-varying symmetric inertia tensor $\mathcal{J}_s(s)$, the forced
Lagrange equation $\frac{d}{dt}\bigl(\frac{\partial \mathcal{L}}{\partial \dot{q}}\bigr) -
\frac{\partial \mathcal{L}}{\partial q} = Q$ at $t$ is identically equivalent to
$\bar{M}(\theta(t))\ddot{q} + \bar{a}|_{D = 0} + \bar{B}(\theta(t))^T
[0, \omega_{sa} \times (\mathcal{J}_s(t)\omega_{sa}), 0]^T = Q$. -/
theorem forced_eulerLagrange_iff_genBuoyEOM {N : ℕ} {m g t : ℝ}
    {J_s : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {J_s_dot : Matrix (Fin 3) (Fin 3) ℝ}
    {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    {q q_dot p_q : ℝ → GeneralizedCoordIdx N → ℝ}
    {q_ddot f_q dp_q Q : GeneralizedCoordIdx N → ℝ}
    (hJ_symm : ∀ s, (J_s s)ᵀ = J_s s) (hM : M_eeᵀ = M_ee) (hK : K_eeᵀ = K_ee)
    (hp_q : ∀ s, HasFDerivAt (fun v ↦ totalBuoyModalLagrangian m (J_s s) g M_ee K_ee (q s) v)
      (dotProductCLM (p_q s)) (q_dot s))
    (hf_q : HasFDerivAt (fun x ↦ totalBuoyModalLagrangian m (J_s t) g M_ee K_ee x (q_dot t))
      (dotProductCLM f_q) (q t))
    (hq : ∀ idx, HasDerivAt (fun s ↦ q s idx) (q_dot t idx) t)
    (hq_dot : ∀ idx, HasDerivAt (fun s ↦ q_dot s idx) (q_ddot idx) t)
    (hJ : ∀ i j, HasDerivAt (fun s ↦ J_s s i j) (J_s_dot i j) t)
    (hdp_q : ∀ idx, HasDerivAt (fun s ↦ p_q s idx) (dp_q idx) t) :
    let θ_t := fun i ↦ q t (Sum.inl (Sum.inr i))
    let η_t := fun k ↦ q t (Sum.inr k)
    let ω_sa := euler321RateToBodyOmega θ_t *ᵥ fun i ↦ q_dot t (Sum.inl (Sum.inr i))
    dp_q - f_q = Q ↔
      genMassMatrix m (J_s t) M_ee θ_t *ᵥ q_ddot +
        genBiasVec m g (J_s t) J_s_dot 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) +
        (genVelBlockMap N θ_t)ᵀ *ᵥ
          Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (ω_sa ⨯₃ (J_s t *ᵥ ω_sa))) (0 : Fin N → ℝ) = Q := by
  intro θ_t η_t ω_sa
  let θ_s (s : ℝ) : Fin 3 → ℝ := fun i ↦ q s (Sum.inl (Sum.inr i))
  let θ_dot_s (s : ℝ) : Fin 3 → ℝ := fun i ↦ q_dot s (Sum.inl (Sum.inr i))
  let ω_s (s : ℝ) : Fin 3 → ℝ := euler321RateToBodyOmega (θ_s s) *ᵥ θ_dot_s s
  let p_rot (s : ℝ) : Fin 3 → ℝ := J_s s *ᵥ ω_s s
  have hp_eq : ∀ s, p_q s = genMassMatrix m (J_s s) M_ee (θ_s s) *ᵥ q_dot s :=
    fun s ↦ dotProductCLM_injective_coord
      ((hp_q s).unique (hasFDerivAt_totalBuoyModalLagrangian_vel m (hJ_symm s) hM g K_ee
        (q s) (q_dot s)))
  have hf_eq : f_q = genBuoyPotentialAndGyroGrad m (J_s t) g K_ee (q t) (q_dot t) :=
    dotProductCLM_injective_coord
      (hf_q.unique (hasFDerivAt_totalBuoyModalLagrangian_pos m M_ee (hJ_symm t) hK g
        (q t) (q_dot t)))
  have hp_block : ∀ s, p_q s = Sum.elim
      (Sum.elim (m • fun i ↦ q_dot s (Sum.inl (Sum.inl i)))
        ((euler321RateToBodyOmega (θ_s s))ᵀ *ᵥ p_rot s))
      (M_ee *ᵥ fun k ↦ q_dot s (Sum.inr k)) := fun s ↦ by
    have hq_split : q_dot s = Sum.elim (Sum.elim (fun i ↦ q_dot s (Sum.inl (Sum.inl i)))
        (θ_dot_s s)) (fun k ↦ q_dot s (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    rw [hp_eq s, genMassMatrix_eq_fromBlocks]
    conv_lhs => rw [hq_split]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mul_assoc,
      Matrix.mulVec_mulVec, p_rot, ω_s]
  have hω_deriv : ∀ a, HasDerivAt (fun s ↦ ω_s s a)
      ((euler321RateToBodyOmega θ_t *ᵥ (fun i ↦ q_ddot (Sum.inl (Sum.inr i))) +
        euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) a) t :=
    hasDerivAt_bodyOmega_euler321 (fun k ↦ hq (Sum.inl (Sum.inr k)))
      (fun k ↦ hq_dot (Sum.inl (Sum.inr k)))
  have hp_rot_deriv : ∀ a, HasDerivAt (fun s ↦ p_rot s a)
      ((J_s t *ᵥ (euler321RateToBodyOmega θ_t *ᵥ (fun i ↦ q_ddot (Sum.inl (Sum.inr i))) +
        euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) + J_s_dot *ᵥ ω_sa) a) t := by
    intro a
    simp only [p_rot, Matrix.mulVec, dotProduct, Pi.add_apply]
    have hterm : ∀ j, HasDerivAt (fun s ↦ J_s s a j * ω_s s j)
        (J_s_dot a j * ω_sa j + J_s t a j *
          ((euler321RateToBodyOmega θ_t *ᵥ (fun i ↦ q_ddot (Sum.inl (Sum.inr i))) +
            euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) j)) t :=
      fun j ↦ (hJ a j).mul (hω_deriv j)
    refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
    simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, ω_sa, θ_t]
    ring
  have hB_deriv : ∀ a i, HasDerivAt (fun s ↦ (euler321RateToBodyOmega (θ_s s))ᵀ i a)
      ((euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t))ᵀ i a) t :=
    fun a i ↦ hasDerivAt_euler321RateToBodyOmega (fun k ↦ hq (Sum.inl (Sum.inr k))) a i
  have hdp_rot_deriv : ∀ i, HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inr i)))
      (((euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t))ᵀ *ᵥ p_rot t +
        (euler321RateToBodyOmega θ_t)ᵀ *ᵥ (J_s t *ᵥ
          (euler321RateToBodyOmega θ_t *ᵥ (fun j ↦ q_ddot (Sum.inl (Sum.inr j))) +
            euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) +
          J_s_dot *ᵥ ω_sa)) i) t := by
    intro i
    simp_rw [hp_block, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct]
    have hterm : ∀ a, HasDerivAt (fun s ↦ (euler321RateToBodyOmega (θ_s s))ᵀ i a * p_rot s a)
        ((euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t))ᵀ i a * p_rot t a +
          (euler321RateToBodyOmega θ_t)ᵀ i a *
            ((J_s t *ᵥ (euler321RateToBodyOmega θ_t *ᵥ (fun j ↦ q_ddot (Sum.inl (Sum.inr j))) +
              euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) +
              J_s_dot *ᵥ ω_sa) a)) t :=
      fun a ↦ (hB_deriv a i).mul (hp_rot_deriv a)
    refine (HasDerivAt.fun_sum fun a _ ↦ hterm a).congr_deriv ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, θ_t]
  have hdp_eq : dp_q - f_q =
      genMassMatrix m (J_s t) M_ee θ_t *ᵥ q_ddot +
        genBiasVec m g (J_s t) J_s_dot 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) +
        (genVelBlockMap N θ_t)ᵀ *ᵥ
          Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (ω_sa ⨯₃ (J_s t *ᵥ ω_sa))) (0 : Fin N → ℝ) := by
    have hqd : q_dot t = Sum.elim (Sum.elim (fun i ↦ q_dot t (Sum.inl (Sum.inl i))) (θ_dot_s t))
        (fun k ↦ q_dot t (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    have hqdd : q_ddot = Sum.elim (Sum.elim (fun i ↦ q_ddot (Sum.inl (Sum.inl i)))
        (fun i ↦ q_ddot (Sum.inl (Sum.inr i)))) (fun k ↦ q_ddot (Sum.inr k)) := by
      ext ((_ | _) | _) <;> rfl
    have hmass_mul : genMassMatrix m (J_s t) M_ee θ_t *ᵥ q_ddot =
        Sum.elim
          (Sum.elim (m • fun i ↦ q_ddot (Sum.inl (Sum.inl i)))
            ((euler321RateToBodyOmega θ_t)ᵀ *ᵥ
              (J_s t *ᵥ (euler321RateToBodyOmega θ_t *ᵥ fun i ↦ q_ddot (Sum.inl (Sum.inr i))))))
          (M_ee *ᵥ fun k ↦ q_ddot (Sum.inr k)) := by
      rw [genMassMatrix_eq_fromBlocks]
      conv_lhs => rw [hqdd]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hbias : genBiasVec m g (J_s t) J_s_dot 0 0 M_ee 0 K_ee θ_t η_t (q_dot t) =
        Sum.elim
          (Sum.elim ((m * g) • ![0, 0, 1])
            ((euler321RateToBodyOmega θ_t)ᵀ *ᵥ
              (J_s t *ᵥ (euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) +
                J_s_dot *ᵥ ω_sa)))
          (K_ee *ᵥ η_t) := by
      rw [genBiasVec_def, systemDampingMatrix_def, Matrix.fromBlocks_zero, Matrix.fromBlocks_zero,
        Matrix.zero_mulVec, add_zero]
      conv_lhs => arg 2; arg 1; arg 2; rw [hqd]
      rw [genVelBlockMapDeriv_mulVec, systemMassMatrix_mulVec, smul_zero, Matrix.mulVec_zero,
        systemRestoringVec_def, sum_elim_add_fl, sum_elim_add_fl, zero_add, zero_add,
        transpose_genVelBlockMap_mulVec]
      rfl
    have hmc := congrFun (euler321_maurer_cartan_gyro θ_t (θ_dot_s t) (p_rot t))
    rw [hf_eq, genBuoyPotentialAndGyroGrad_def, hmass_mul, hbias, transpose_genVelBlockMap_mulVec]
    ext idx
    rcases idx with ((i | i) | k)
    · have htr : HasDerivAt (fun s ↦ p_q s (Sum.inl (Sum.inl i)))
          (m * q_ddot (Sum.inl (Sum.inl i))) t := by
        simp_rw [hp_block, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
        exact (hq_dot (Sum.inl (Sum.inl i))).const_mul m
      rw [Pi.sub_apply, (hdp_q (Sum.inl (Sum.inl i))).unique htr]
      simp only [Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply]
      ring
    · rw [Pi.sub_apply, (hdp_q (Sum.inl (Sum.inr i))).unique (hdp_rot_deriv i)]
      have hmci := hmc i
      simp only [Pi.sub_apply] at hmci
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr]
      have hsplit : (euler321RateToBodyOmega θ_t)ᵀ *ᵥ
          (J_s t *ᵥ (euler321RateToBodyOmega θ_t *ᵥ (fun j ↦ q_ddot (Sum.inl (Sum.inr j))) +
              euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) +
            J_s_dot *ᵥ ω_sa) =
          (euler321RateToBodyOmega θ_t)ᵀ *ᵥ
            (J_s t *ᵥ (euler321RateToBodyOmega θ_t *ᵥ fun j ↦ q_ddot (Sum.inl (Sum.inr j)))) +
          (euler321RateToBodyOmega θ_t)ᵀ *ᵥ
            (J_s t *ᵥ (euler321RateToBodyOmegaDeriv θ_t (θ_dot_s t) *ᵥ θ_dot_s t) +
              J_s_dot *ᵥ ω_sa) := by
        simp only [Matrix.mulVec_add, add_assoc]
      rw [hsplit, Pi.add_apply]
      have hp_rot_eq : p_rot t = J_s t *ᵥ ω_sa := rfl
      rw [hp_rot_eq] at hmci
      linarith [hmci]
    · have hmod : HasDerivAt (fun s ↦ p_q s (Sum.inr k))
          ((M_ee *ᵥ fun l ↦ q_ddot (Sum.inr l)) k) t := by
        simp_rw [hp_block, Sum.elim_inr, Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
          (show HasDerivAt (fun s ↦ M_ee k l * q_dot s (Sum.inr l)) _ t from
            (hq_dot (Sum.inr l)).const_mul (M_ee k l))
      rw [Pi.sub_apply, (hdp_q (Sum.inr k)).unique hmod]
      simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, η_t]
      ring
  rw [hdp_eq]

/-- **Non-isotropic gyroscopic counterexample**: for an anisotropic inertia tensor
$\mathcal{J}_s = \mathrm{diag}(1, 2, 3)$ at $\theta = 0$ and $\omega_{sa} = [1, 1, 0]^T$, the
Euler–Poincaré gyroscopic generalized force
$\bar{B}(\theta)^T [0, \omega_{sa} \times (\mathcal{J}_s \omega_{sa}), 0]^T$ is nonzero,
confirming why the paper's omission of the gyroscopic cross term requires the isotropic spherical
inertia assumption $\mathcal{J}_s = j_s I_3$ (`bare_jrnl_new_sample4.tex:254`). -/
theorem nonIsotropic_gyroscopic_ne_zero (N : ℕ) :
    let J_s : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let θ : Fin 3 → ℝ := 0
    let ω_sa : Fin 3 → ℝ := ![1, 1, 0]
    let gyro := (genVelBlockMap N θ)ᵀ *ᵥ
      Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (ω_sa ⨯₃ (J_s *ᵥ ω_sa))) (0 : Fin N → ℝ)
    gyro (Sum.inl (Sum.inr 0)) = 1 ∧ gyro ≠ 0 := by
  dsimp only
  rw [transpose_genVelBlockMap_mulVec]
  have hval : ((euler321RateToBodyOmega (0 : Fin 3 → ℝ))ᵀ *ᵥ
      ((![1, 1, 0] : Fin 3 → ℝ) ⨯₃ (Matrix.diagonal ![1, 2, 3] *ᵥ ![1, 1, 0]))) 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
      euler321RateToBodyOmega_apply]
    norm_num
  refine ⟨hval, fun h0 ↦ ?_⟩
  have h := congrFun h0 (Sum.inl (Sum.inr 0))
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at h
  linarith [hval]

end ForcedEulerLagrange

attribute [nolint defsWithUnderscore]
  totalBuoyModalLagrangian isotropicBuoyPotentialAndGyroGrad genBuoyPotentialAndGyroGrad

end Papers.arxiv_2201_08942
