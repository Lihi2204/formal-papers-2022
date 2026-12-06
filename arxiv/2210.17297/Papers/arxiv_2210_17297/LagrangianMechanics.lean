module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "Dynamic modeling of the motions of variable-shape wave energy converters", arXiv:2210.17297,
   https://arxiv.org/abs/2210.17297, DOI: https://doi.org/10.1016/j.rser.2022.113070. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2210_17297.Hydrodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lagrangian Mechanics, Coupled Two-Way FSI Equations, and VSB Cummins Formulation

Formalizes Sections 3, 4 (coupled equations of motion), 5, and 7.1 of Mohamed A. Shabara and
Ossama Abdelkhalik, *Dynamic modeling of the motions of variable-shape wave energy converters*,
`arXiv:2210.17297v1`, under standard Lean axioms.

## Main declarations & source correspondence (`Main_File.tex`, `arXiv:2210.17297v1`)

* **Section 3 (lines 425–483)**: `compositeLagrangian`, `compositeLagrangian_rayleighRitz`,
  `discreteLagrangian`, partial/momentum derivatives (`hasDerivAt_discreteLagrangian_*`,
  `hasDerivAt_deriv_discreteLagrangian_*`), `SatisfiesDiscreteEulerLagrange`,
  `SatisfiesUnconstrainedUndampedEOM`, `satisfiesDiscreteEulerLagrange_iff_undamped`,
  `proportionalDampingMatrix`, `unconstrainedMassBlock`, `unconstrainedDampingBlock`,
  `unconstrainedStateFin`, `SatisfiesUnconstrainedDampedSplit`, `SatisfiesUnconstrainedDampedBlock`,
  `satisfiesUnconstrainedDampedBlock_iff`.
* **Section 4 (lines 488, 500, 750–758, 875–882)**: `heaveModalMass`, `heaveModalDamping`,
  `heaveModalStiffness`, `heaveModalMass_posDef`, `effectiveMass`, `effectiveDamping`,
  `effectiveStiffness`, `SatisfiesForcedHeaveLagrange`, `SatisfiesTwoWayFSIRegular`,
  `satisfiesForcedHeaveLagrange_iff_twoWayRegular`, `satisfiesTwoWayFSIRegular_pto_iff_damping`,
  `SatisfiesTwoWayFSIIrregular`, `satisfiesForcedHeaveLagrange_iff_twoWayIrregular`,
  `satisfiesTwoWayFSIIrregular_iff_regular`.
* **Sections 5 & 7.1 (lines 884–898, 926–933)**: `vsbExcitationConv`, `vsbRadiationConv`,
  `vsbRadiationConv_eq_setIntegral_Iic`, `irregularRadiationForce_eq_neg_vsbRadiationConv_sum`,
  `SatisfiesVSBCummins`, `SatisfiesVSBCumminsPrinted`, `satisfiesVSBCummins_iff_twoWayIrregular`,
  `satisfiesVSBCummins_iff_twoWayRegular`, `satisfiesVSBCumminsPrinted_not_iff_twoWayRegular`,
  `satisfiesVSBCummins_zero_modes_iff_scalarCummins`.

## Formalization Notes

* **Sign of $\boldsymbol{Q}^{pto}$ in `\label{EoMF_VSB}` (`arXiv:2210.17297v1`, line 887)**:
  Section 4.1 (`\label{eq:73_3}`, line 518) defines $\boldsymbol{Q}^{pto} = -[c\dot{z}, 0]^T$ with
  the dissipative minus sign included, and `\label{eq:49_5}`, `\label{eq:EOM_2w}` write
  $+\boldsymbol{Q}^{pto}(t)$ on the RHS. Line 887
  prints $-\boldsymbol{Q}^{pto}$ while stating (line 888) reduction to `\eqref{eq:105_3}` and
  `\eqref{eq:105_4}`. For $c \neq 0$ and $\dot{z}(t_0) \neq 0$, `SatisfiesVSBCumminsPrinted`
  contradicts `SatisfiesTwoWayFSIRegular` (`satisfiesVSBCumminsPrinted_not_iff_twoWayRegular`),
  whereas `SatisfiesVSBCummins` ($+\boldsymbol{Q}^{pto}$) reduces identically to both. -/

public section
noncomputable section

open MeasureTheory
open scoped Real Topology Matrix

namespace Papers.arxiv_2210_17297

/-! ### Section 3: Discrete Lagrangian, Euler–Lagrange Equations, and Proportional Damping -/

/-- Composite Lagrangian combining discrete, boundary, and distributed polar-angle terms. -/
def compositeLagrangian (L_D L_B : ℝ) (L_hat : ℝ → ℝ) : ℝ := L_D + L_B + ∫ φ in (0 : ℝ)..π, L_hat φ
lemma compositeLagrangian_def (L_D L_B : ℝ) (L_hat : ℝ → ℝ) :
    compositeLagrangian L_D L_B L_hat = L_D + L_B + ∫ φ in (0 : ℝ)..π, L_hat φ := by rfl
@[simp, grind =] theorem compositeLagrangian_rayleighRitz (L_D : ℝ) :
    compositeLagrangian L_D 0 0 = L_D := by simp [compositeLagrangian_def]

private lemma hasDerivAt_half_quadForm_coord {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (v : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((v + s • Pi.single k 1) ⬝ᵥ
      (A *ᵥ (v + s • Pi.single k 1)))) ((A *ᵥ v) k) 0 := by
  have he : (Pi.single k (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (A *ᵥ v) = (A *ᵥ v) k := by simp
  have hv : v ⬝ᵥ (A *ᵥ (Pi.single k (1 : ℝ) : Fin d → ℝ)) = (A *ᵥ v) k := by
    rw [hA.dotProduct_mulVec_comm, he]
  have hp := (((hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * (v ⬝ᵥ (A *ᵥ v)))).add
    ((hasDerivAt_id (0 : ℝ)).mul_const ((A *ᵥ v) k))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      ((1 / 2 : ℝ) * ((Pi.single k (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (A *ᵥ Pi.single k 1)))))
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
    (by norm_num)
  simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, he, hv, smul_eq_mul, id_eq]; ring

section DiscreteLagrangianTranslational
variable {N : ℕ} (m g : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
  (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ) (dr_sa : Fin 3 → ℝ) (dη : Fin N → ℝ)

/-- Discrete Lagrangian $\mathcal{L}_D$ for center-of-mass translation `r_sa` and modes `η`. -/
def discreteLagrangian : ℝ :=
  (1 / 2) * (dr_sa ⬝ᵥ ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ dr_sa)) +
    (1 / 2) * (dη ⬝ᵥ (M_ee *ᵥ dη)) - (1 / 2) * (η ⬝ᵥ (K_ee *ᵥ η)) -
    m * g * (inertialVertical ⬝ᵥ r_sa)
lemma discreteLagrangian_def : discreteLagrangian m g M_ee K_ee r_sa η dr_sa dη =
    (1 / 2) * (dr_sa ⬝ᵥ ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ dr_sa)) +
      (1 / 2) * (dη ⬝ᵥ (M_ee *ᵥ dη)) - (1 / 2) * (η ⬝ᵥ (K_ee *ᵥ η)) -
      m * g * (inertialVertical ⬝ᵥ r_sa) := by rfl

/-- Partial derivative of `discreteLagrangian` with respect to the `i`-th center-of-mass coordinate
`r_sa i` equals `-(m * g) * inertialVertical i`. -/
theorem hasDerivAt_discreteLagrangian_r_sa (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ discreteLagrangian m g M_ee K_ee (r_sa + s • Pi.single i 1) η dr_sa dη)
      (-(m * g) * inertialVertical i) 0 := by
  let C := discreteLagrangian m g M_ee K_ee r_sa η dr_sa dη
  have hs : inertialVertical ⬝ᵥ (Pi.single i (1 : ℝ) : Fin 3 → ℝ) = inertialVertical i := by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
  refine (((hasDerivAt_const (0 : ℝ) C).add ((hasDerivAt_id (0 : ℝ)).mul_const
    (-(m * g) * inertialVertical i))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, id_eq, C, discreteLagrangian_def, dotProduct_add, dotProduct_smul, hs,
    smul_eq_mul]; ring

/-- Partial derivative of `discreteLagrangian` with respect to the `i`-th translational velocity
coordinate `dr_sa i` equals `m * dr_sa i`. -/
theorem hasDerivAt_discreteLagrangian_dr_sa (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ discreteLagrangian m g M_ee K_ee r_sa η (dr_sa + s • Pi.single i 1) dη)
      (m * dr_sa i) 0 := by
  let C := discreteLagrangian m g M_ee K_ee r_sa η 0 dη
  refine (((hasDerivAt_half_quadForm_coord (Matrix.isSymm_one.smul m) dr_sa i).add
    (hasDerivAt_const (0 : ℝ) C)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp [Matrix.smul_mulVec])
  simp only [Pi.add_apply, C, discreteLagrangian_def, Matrix.mulVec_zero, dotProduct_zero]; ring
end DiscreteLagrangianTranslational

section DiscreteLagrangianModal
variable {N : ℕ} (m g : ℝ)

/-- Time derivative of the generalized translational momentum $\partial \mathcal{L}_D / \partial
\dot{r}_{sa,i}$ along a trajectory equals `((m • 1) *ᵥ ddr_sa t) i`. -/
theorem hasDerivAt_deriv_discreteLagrangian_dr_sa (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa ddr_sa : ℝ → Fin 3 → ℝ) (dη : ℝ → Fin N → ℝ)
    {t : ℝ} {i : Fin 3} (hdr : HasDerivAt (dr_sa · i) (ddr_sa t i) t) :
    HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
      (r_sa s) (η s) (dr_sa s + u • Pi.single i 1) (dη s)) 0)
      (((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ddr_sa t) i) t :=
  ((hdr.const_mul m).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (hasDerivAt_discreteLagrangian_dr_sa m g M_ee K_ee
      (r_sa s) (η s) (dr_sa s) (dη s) i).deriv)).congr_deriv (by simp [Matrix.smul_mulVec])

/-- For symmetric `K_ee`, the partial derivative of `discreteLagrangian` with respect to modal
coordinate `η k` equals `-(K_ee *ᵥ η) k`. -/
theorem hasDerivAt_discreteLagrangian_eta (M_ee : Matrix (Fin N) (Fin N) ℝ)
    {K_ee : Matrix (Fin N) (Fin N) ℝ} (hK : K_ee.IsSymm)
    (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ) (dr_sa : Fin 3 → ℝ) (dη : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun s : ℝ ↦ discreteLagrangian m g M_ee K_ee r_sa (η + s • Pi.single k 1) dr_sa dη)
      (-(K_ee *ᵥ η) k) 0 := by
  let C := discreteLagrangian m g M_ee K_ee r_sa 0 dr_sa dη
  refine (((hasDerivAt_const (0 : ℝ) C).sub
    (hasDerivAt_half_quadForm_coord hK η k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.sub_apply, C, discreteLagrangian_def, Matrix.mulVec_zero, dotProduct_zero]; ring

/-- For symmetric `M_ee`, the partial derivative of `discreteLagrangian` with respect to modal
velocity `dη k` equals `(M_ee *ᵥ dη) k`. -/
theorem hasDerivAt_discreteLagrangian_deta {M_ee : Matrix (Fin N) (Fin N) ℝ} (hM : M_ee.IsSymm)
    (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ) (dr_sa : Fin 3 → ℝ) (dη : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun s : ℝ ↦ discreteLagrangian m g M_ee K_ee r_sa η dr_sa (dη + s • Pi.single k 1))
      ((M_ee *ᵥ dη) k) 0 := by
  let C := discreteLagrangian m g M_ee K_ee r_sa η dr_sa 0
  refine (((hasDerivAt_half_quadForm_coord hM dη k).add
    (hasDerivAt_const (0 : ℝ) C)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, C, discreteLagrangian_def, Matrix.mulVec_zero, dotProduct_zero]; ring

/-- For symmetric `M_ee`, the time derivative of the generalized modal momentum
$\partial \mathcal{L}_D / \partial \dot{\eta}_k$ along a trajectory equals `(M_ee *ᵥ ddη t) k`. -/
theorem hasDerivAt_deriv_discreteLagrangian_deta {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_ee.IsSymm) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa : ℝ → Fin 3 → ℝ) (dη ddη : ℝ → Fin N → ℝ)
    {t : ℝ} (hdη : ∀ j, HasDerivAt (dη · j) (ddη t j) t) (k : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
      (r_sa s) (η s) (dr_sa s) (dη s + u • Pi.single k 1)) 0) ((M_ee *ᵥ ddη t) k) t := by
  refine ((HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hdη j).const_mul
    (M_ee k j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
    (by simp [Matrix.mulVec, dotProduct])
  rw [(hasDerivAt_discreteLagrangian_deta m g hM K_ee (r_sa s) (η s) (dr_sa s) (dη s) k).deriv]
  simp [Matrix.mulVec, dotProduct]
end DiscreteLagrangianModal

section UndampedEulerLagrange
variable {N : ℕ} (m g : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
  (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa : ℝ → Fin 3 → ℝ) (dη : ℝ → Fin N → ℝ)
  (ddr_sa : ℝ → Fin 3 → ℝ) (ddη : ℝ → Fin N → ℝ)

/-- Variational Euler–Lagrange equations via partial derivatives of `discreteLagrangian`. -/
def SatisfiesDiscreteEulerLagrange : Prop :=
  (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t i, HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa s) (η s) (dr_sa s + u • Pi.single i 1) (dη s)) 0)
      (deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa t + u • Pi.single i 1) (η t) (dr_sa t) (dη t)) 0) t) ∧
    ∀ t k, HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa s) (η s) (dr_sa s) (dη s + u • Pi.single k 1)) 0)
      (deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa t) (η t + u • Pi.single k 1) (dr_sa t) (dη t)) 0) t
@[simp, grind =] theorem satisfiesDiscreteEulerLagrange_iff :
    SatisfiesDiscreteEulerLagrange m g M_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
    (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t i, HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa s) (η s) (dr_sa s + u • Pi.single i 1) (dη s)) 0)
      (deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa t + u • Pi.single i 1) (η t) (dr_sa t) (dη t)) 0) t) ∧
    ∀ t k, HasDerivAt (fun s ↦ deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa s) (η s) (dr_sa s) (dη s + u • Pi.single k 1)) 0)
      (deriv (fun u : ℝ ↦ discreteLagrangian m g M_ee K_ee
        (r_sa t) (η t + u • Pi.single k 1) (dr_sa t) (dη t)) 0) t := by rfl

/-- Unconstrained undamped equations of motion for center-of-mass translation and shell modes. -/
def SatisfiesUnconstrainedUndampedEOM : Prop :=
  (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t, (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ddr_sa t + (m * g) • inertialVertical = 0) ∧
    ∀ t, M_ee *ᵥ ddη t + K_ee *ᵥ η t = 0
@[simp, grind =] theorem satisfiesUnconstrainedUndampedEOM_iff :
    SatisfiesUnconstrainedUndampedEOM m g M_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
    (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t, (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ddr_sa t + (m * g) • inertialVertical = 0) ∧
    ∀ t, M_ee *ᵥ ddη t + K_ee *ᵥ η t = 0 := by rfl
end UndampedEulerLagrange

/-- For symmetric modal mass and stiffness matrices `M_ee` and `K_ee`, the variational
Euler–Lagrange system `SatisfiesDiscreteEulerLagrange` is equivalent to
`SatisfiesUnconstrainedUndampedEOM`. -/
theorem satisfiesDiscreteEulerLagrange_iff_undamped {N : ℕ} (m g : ℝ)
    {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ} (hM : M_ee.IsSymm) (hK : K_ee.IsSymm)
    (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa : ℝ → Fin 3 → ℝ) (dη : ℝ → Fin N → ℝ)
    (ddr_sa : ℝ → Fin 3 → ℝ) (ddη : ℝ → Fin N → ℝ) :
    SatisfiesDiscreteEulerLagrange m g M_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
      SatisfiesUnconstrainedUndampedEOM m g M_ee K_ee r_sa η dr_sa dη ddr_sa ddη := by
  rw [satisfiesDiscreteEulerLagrange_iff, satisfiesUnconstrainedUndampedEOM_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hddr ↦
    and_congr_right fun _ ↦ and_congr_right fun hddη ↦ and_congr
      (forall_congr' fun t ↦ ?_) (forall_congr' fun t ↦ ?_)
  · rw [funext_iff]; refine forall_congr' fun i ↦ ?_
    have htime := hasDerivAt_deriv_discreteLagrangian_dr_sa m g M_ee K_ee
      r_sa η dr_sa ddr_sa dη (hddr t i)
    rw [(hasDerivAt_discreteLagrangian_r_sa m g M_ee K_ee (r_sa t) (η t) (dr_sa t) (dη t) i).deriv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact ⟨fun h ↦ by linarith [htime.unique h], fun h ↦ htime.congr_deriv (by linarith)⟩
  · rw [funext_iff]; refine forall_congr' fun k ↦ ?_
    have htime := hasDerivAt_deriv_discreteLagrangian_deta m g hM K_ee
      r_sa η dr_sa dη ddη (hddη t) k
    rw [(hasDerivAt_discreteLagrangian_eta m g M_ee hK (r_sa t) (η t) (dr_sa t) (dη t) k).deriv]
    simp only [Pi.add_apply, Pi.zero_apply]
    exact ⟨fun h ↦ by linarith [htime.unique h], fun h ↦ htime.congr_deriv (by linarith)⟩

section UnconstrainedDamping
variable {N : ℕ}

/-- Rayleigh proportional modal damping matrix $\alpha_d M_{ee} + \beta_d K_{ee}$. -/
def proportionalDampingMatrix (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := α_d • M_ee + β_d • K_ee
lemma proportionalDampingMatrix_def (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) :
    proportionalDampingMatrix α_d β_d M_ee K_ee = α_d • M_ee + β_d • K_ee := by rfl
/-- Symmetry of `proportionalDampingMatrix` for symmetric `M_ee` and `K_ee`. -/
theorem proportionalDampingMatrix_isSymm (α_d β_d : ℝ) {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_ee.IsSymm) (hK : K_ee.IsSymm) : (proportionalDampingMatrix α_d β_d M_ee K_ee).IsSymm :=
  (hM.smul α_d).add (hK.smul β_d)
/-- Positive semidefiniteness of `proportionalDampingMatrix` for nonnegative multipliers `α_d, β_d`
and positive semidefinite `M_ee, K_ee`. -/
theorem proportionalDampingMatrix_posSemidef {α_d β_d : ℝ} (hα : 0 ≤ α_d) (hβ : 0 ≤ β_d)
    {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ} (hM : M_ee.PosSemidef) (hK : K_ee.PosSemidef) :
    (proportionalDampingMatrix α_d β_d M_ee K_ee).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (proportionalDampingMatrix_isSymm α_d β_d hM.1 hK.1) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (proportionalDampingMatrix α_d β_d M_ee K_ee *ᵥ x)
  rw [proportionalDampingMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg hα (hM.dotProduct_mulVec_nonneg x))
    (mul_nonneg hβ (hK.dotProduct_mulVec_nonneg x))

/-- Block-diagonal $(3 + N)$-DoF mass matrix on `Fin 3 ⊕ Fin N`. -/
def unconstrainedMassBlock (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin 3 ⊕ Fin N) (Fin 3 ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 M_ee
lemma unconstrainedMassBlock_def (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    unconstrainedMassBlock m M_ee =
      Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 M_ee := by rfl
/-- Block-diagonal $(3 + N)$-DoF damping matrix on `Fin 3 ⊕ Fin N`. -/
def unconstrainedDampingBlock (D_x : Matrix (Fin 3) (Fin 3) ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin 3 ⊕ Fin N) (Fin 3 ⊕ Fin N) ℝ := Matrix.fromBlocks D_x 0 0 D_ee
lemma unconstrainedDampingBlock_def (D_x : Matrix (Fin 3) (Fin 3) ℝ)
    (D_ee : Matrix (Fin N) (Fin N) ℝ) :
    unconstrainedDampingBlock D_x D_ee = Matrix.fromBlocks D_x 0 0 D_ee := by rfl
/-- Combined $(3 + N)$-component state vector in `Fin (3 + N) → ℝ` via `finSumFinEquiv`. -/
def unconstrainedStateFin (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ) : Fin (3 + N) → ℝ :=
  Sum.elim r_sa η ∘ finSumFinEquiv.symm
lemma unconstrainedStateFin_def (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ) :
    unconstrainedStateFin r_sa η = Sum.elim r_sa η ∘ finSumFinEquiv.symm := by rfl
@[simp, grind =] theorem unconstrainedStateFin_castAdd (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ)
    (i : Fin 3) : unconstrainedStateFin r_sa η (Fin.castAdd N i) = r_sa i := by
  simp [unconstrainedStateFin_def]
@[simp, grind =] theorem unconstrainedStateFin_natAdd (r_sa : Fin 3 → ℝ) (η : Fin N → ℝ)
    (k : Fin N) : unconstrainedStateFin r_sa η (Fin.natAdd 3 k) = η k := by
  simp [unconstrainedStateFin_def]
end UnconstrainedDamping

section DampedBlockSection
variable {N : ℕ} (m g : ℝ) (D_x : Matrix (Fin 3) (Fin 3) ℝ)
  (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
  (r_sa : ℝ → Fin 3 → ℝ) (η : ℝ → Fin N → ℝ) (dr_sa : ℝ → Fin 3 → ℝ) (dη : ℝ → Fin N → ℝ)
  (ddr_sa : ℝ → Fin 3 → ℝ) (ddη : ℝ → Fin N → ℝ)

/-- Split translational and modal unconstrained damped equations of motion. -/
def SatisfiesUnconstrainedDampedSplit : Prop :=
  (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t, (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ddr_sa t + D_x *ᵥ dr_sa t +
      (m * g) • inertialVertical = 0) ∧ ∀ t, M_ee *ᵥ ddη t + D_ee *ᵥ dη t + K_ee *ᵥ η t = 0
@[simp, grind =] theorem satisfiesUnconstrainedDampedSplit_iff :
    SatisfiesUnconstrainedDampedSplit m g D_x M_ee D_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
    (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    (∀ t, (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ddr_sa t + D_x *ᵥ dr_sa t +
      (m * g) • inertialVertical = 0) ∧
    ∀ t, M_ee *ᵥ ddη t + D_ee *ᵥ dη t + K_ee *ᵥ η t = 0 := by rfl

/-- Combined $(3 + N)$-DoF block-diagonal damped equation of motion on `Fin 3 ⊕ Fin N`. -/
def SatisfiesUnconstrainedDampedBlock : Prop :=
  (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    ∀ t, unconstrainedMassBlock m M_ee *ᵥ Sum.elim (ddr_sa t) (ddη t) +
      unconstrainedDampingBlock D_x D_ee *ᵥ Sum.elim (dr_sa t) (dη t) +
      Sum.elim ((m * g) • inertialVertical) (K_ee *ᵥ η t) = 0
@[simp, grind =] theorem satisfiesUnconstrainedDampedBlock_iff_def :
    SatisfiesUnconstrainedDampedBlock m g D_x M_ee D_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
    (∀ t i, HasDerivAt (r_sa · i) (dr_sa t i) t) ∧ (∀ t i, HasDerivAt (dr_sa · i) (ddr_sa t i) t) ∧
    (∀ t k, HasDerivAt (η · k) (dη t k) t) ∧ (∀ t k, HasDerivAt (dη · k) (ddη t k) t) ∧
    ∀ t, unconstrainedMassBlock m M_ee *ᵥ Sum.elim (ddr_sa t) (ddη t) +
      unconstrainedDampingBlock D_x D_ee *ᵥ Sum.elim (dr_sa t) (dη t) +
      Sum.elim ((m * g) • inertialVertical) (K_ee *ᵥ η t) = 0 := by rfl

/-- Equivalence between the $(3 + N)$-DoF block-diagonal damped equation
`SatisfiesUnconstrainedDampedBlock` and the split translational/modal equations
`SatisfiesUnconstrainedDampedSplit`. -/
theorem satisfiesUnconstrainedDampedBlock_iff :
    SatisfiesUnconstrainedDampedBlock m g D_x M_ee D_ee K_ee r_sa η dr_sa dη ddr_sa ddη ↔
      SatisfiesUnconstrainedDampedSplit m g D_x M_ee D_ee K_ee r_sa η dr_sa dη ddr_sa ddη := by
  rw [satisfiesUnconstrainedDampedBlock_iff_def, satisfiesUnconstrainedDampedSplit_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← forall_and]; refine forall_congr' fun t ↦ ?_
  rw [unconstrainedMassBlock_def, unconstrainedDampingBlock_def, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  refine ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
    funext fun k ↦ by simpa using congrFun h (Sum.inr k)⟩, fun ⟨h1, h2⟩ ↦ funext fun idx ↦ ?_⟩
  cases idx with | inl i => simpa using congrFun h1 i | inr k => simpa using congrFun h2 k
end DampedBlockSection

/-! ### Section 4: Heave-Constrained Structural Matrices and Coupled Two-Way FSI Equations -/

section HeaveModalMatrices
variable {N : ℕ}

/-- Heave-modal $(N + 1) \times (N + 1)$ structural mass matrix. -/
def heaveModalMass (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j ↦
  Fin.cases (Fin.cases m (fun _ ↦ 0) j) (fun k ↦ Fin.cases 0 (fun l ↦ M_ee k l) j) i
lemma heaveModalMass_def (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalMass m M_ee = Matrix.of fun i j ↦
      Fin.cases (Fin.cases m (fun _ ↦ 0) j) (fun k ↦ Fin.cases 0 (fun l ↦ M_ee k l) j) i := by rfl
@[simp, grind =] theorem heaveModalMass_zero_zero (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalMass m M_ee 0 0 = m := by rfl
@[simp, grind =] theorem heaveModalMass_zero_succ (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ)
    (l : Fin N) : heaveModalMass m M_ee 0 l.succ = 0 := by rfl
@[simp, grind =] theorem heaveModalMass_succ_zero (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin N) : heaveModalMass m M_ee k.succ 0 = 0 := by rfl
@[simp, grind =] theorem heaveModalMass_succ_succ (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ)
    (k l : Fin N) : heaveModalMass m M_ee k.succ l.succ = M_ee k l := by rfl
@[simp, grind =] theorem heaveModalMass_mulVec_heaveModalVec (m : ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (z : ℝ) (η : Fin N → ℝ) :
    heaveModalMass m M_ee *ᵥ heaveModalVec z η = heaveModalVec (m * z) (M_ee *ᵥ η) := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma heaveModalMass_quadForm (m : ℝ) (M_ee : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin (N + 1) → ℝ) :
    x ⬝ᵥ (heaveModalMass m M_ee *ᵥ x) = m * (x 0) ^ 2 + Fin.tail x ⬝ᵥ (M_ee *ᵥ Fin.tail x) := by
  have hx : x = heaveModalVec (x 0) (Fin.tail x) := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  conv_lhs => rw [hx, heaveModalMass_mulVec_heaveModalVec]
  simp only [dotProduct, Fin.sum_univ_succ, heaveModalVec_zero, heaveModalVec_succ, Fin.tail]; ring

/-- Symmetry of `heaveModalMass m M_ee` for symmetric `M_ee`. -/
theorem heaveModalMass_isSymm (m : ℝ) {M_ee : Matrix (Fin N) (Fin N) ℝ} (hM : M_ee.IsSymm) :
    (heaveModalMass m M_ee).IsSymm := by
  rw [heaveModalMass_def]; exact Matrix.IsSymm.ext fun i j ↦
    Fin.cases (Fin.cases rfl (fun _ ↦ rfl) j) (fun k ↦ Fin.cases rfl (fun l ↦ hM.apply k l) j) i
/-- Positive semidefiniteness of `heaveModalMass m M_ee` for `0 ≤ m` and positive semidefinite
`M_ee`. -/
theorem heaveModalMass_posSemidef {m : ℝ} (hm : 0 ≤ m) {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_ee.PosSemidef) : (heaveModalMass m M_ee).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (heaveModalMass_isSymm m hM.1) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (heaveModalMass m M_ee *ᵥ x); rw [heaveModalMass_quadForm]
  exact add_nonneg (mul_nonneg hm (sq_nonneg _)) (hM.dotProduct_mulVec_nonneg (Fin.tail x))
/-- Strict positive definiteness of `heaveModalMass m M_ee` for `0 < m` and positive definite
`M_ee`. -/
theorem heaveModalMass_posDef {m : ℝ} (hm : 0 < m) {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_ee.PosDef) : (heaveModalMass m M_ee).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (heaveModalMass_isSymm m hM.1) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (heaveModalMass m M_ee *ᵥ x); rw [heaveModalMass_quadForm]; by_cases hx0 : x 0 = 0
  · have htail : Fin.tail x ≠ 0 := fun ht ↦ hx (funext fun i ↦ Fin.cases hx0 (congrFun ht) i)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le (sq_nonneg _)) (hM.dotProduct_mulVec_pos htail)
  · exact add_pos_of_pos_of_nonneg (mul_pos hm (sq_pos_of_ne_zero hx0))
      (hM.posSemidef.dotProduct_mulVec_nonneg (Fin.tail x))

/-- Heave-modal $(N + 1) \times (N + 1)$ structural damping matrix. -/
def heaveModalDamping (d_z : ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := heaveModalMass d_z D_ee
lemma heaveModalDamping_def (d_z : ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalDamping d_z D_ee = heaveModalMass d_z D_ee := by rfl
@[simp, grind =] theorem heaveModalDamping_zero_zero (d_z : ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalDamping d_z D_ee 0 0 = d_z := by rfl
@[simp, grind =] theorem heaveModalDamping_succ_succ (d_z : ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ)
    (k l : Fin N) : heaveModalDamping d_z D_ee k.succ l.succ = D_ee k l := by rfl
/-- Symmetry of `heaveModalDamping d_z D_ee` for symmetric `D_ee`. -/
theorem heaveModalDamping_isSymm (d_z : ℝ) {D_ee : Matrix (Fin N) (Fin N) ℝ} (hD : D_ee.IsSymm) :
    (heaveModalDamping d_z D_ee).IsSymm := heaveModalMass_isSymm d_z hD
/-- Positive semidefiniteness of `heaveModalDamping d_z D_ee` for `0 ≤ d_z` and positive
semidefinite `D_ee`. -/
theorem heaveModalDamping_posSemidef {d_z : ℝ} (hd : 0 ≤ d_z) {D_ee : Matrix (Fin N) (Fin N) ℝ}
    (hD : D_ee.PosSemidef) : (heaveModalDamping d_z D_ee).PosSemidef :=
  heaveModalMass_posSemidef hd hD

/-- Heave-modal $(N + 1) \times (N + 1)$ structural stiffness matrix around equilibrium. -/
def heaveModalStiffness (K_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := heaveModalMass 0 K_ee
lemma heaveModalStiffness_def (K_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalStiffness K_ee = heaveModalMass 0 K_ee := by rfl
@[simp, grind =] theorem heaveModalStiffness_zero_zero (K_ee : Matrix (Fin N) (Fin N) ℝ) :
    heaveModalStiffness K_ee 0 0 = 0 := by rfl
@[simp, grind =] theorem heaveModalStiffness_succ_succ (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (k l : Fin N) : heaveModalStiffness K_ee k.succ l.succ = K_ee k l := by rfl
/-- Symmetry of `heaveModalStiffness K_ee` for symmetric `K_ee`. -/
theorem heaveModalStiffness_isSymm {K_ee : Matrix (Fin N) (Fin N) ℝ} (hK : K_ee.IsSymm) :
    (heaveModalStiffness K_ee).IsSymm := heaveModalMass_isSymm 0 hK
/-- Positive semidefiniteness of `heaveModalStiffness K_ee` for positive semidefinite `K_ee`. -/
theorem heaveModalStiffness_posSemidef {K_ee : Matrix (Fin N) (Fin N) ℝ} (hK : K_ee.PosSemidef) :
    (heaveModalStiffness K_ee).PosSemidef := heaveModalMass_posSemidef le_rfl hK
end HeaveModalMatrices

section CoupledFSI
variable {d : ℕ} (M D K : Matrix (Fin d) (Fin d) ℝ)

/-- Time-varying effective mass matrix $\boldsymbol{M} + \boldsymbol{M}_\infty(t)$. -/
def effectiveMass (M_inf : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M + M_inf t
lemma effectiveMass_def (M_inf : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    effectiveMass M M_inf t = M + M_inf t := by rfl
/-- Time-varying effective damping matrix $\boldsymbol{D} + \boldsymbol{D}_r(t)$. -/
def effectiveDamping (D_r : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  D + D_r t
lemma effectiveDamping_def (D_r : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    effectiveDamping D D_r t = D + D_r t := by rfl
/-- Time-varying effective stiffness matrix $\boldsymbol{K} + \boldsymbol{K}_h(t)$. -/
def effectiveStiffness (K_h : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  K + K_h t
lemma effectiveStiffness_def (K_h : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    effectiveStiffness K K_h t = K + K_h t := by rfl

/-- Forced heave-constrained Lagrange equation around static equilibrium. -/
def SatisfiesForcedHeaveLagrange
    (Q_c Q_pto Q_ext Q_rad Q_inf Q_hst x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
    ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t =
      Q_c t + Q_pto t + Q_ext t + Q_rad t + Q_inf t + Q_hst t
@[simp, grind =] theorem satisfiesForcedHeaveLagrange_iff
    (Q_c Q_pto Q_ext Q_rad Q_inf Q_hst x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesForcedHeaveLagrange M D K Q_c Q_pto Q_ext Q_rad Q_inf Q_hst x dx ddx ↔
      (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
        ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t =
          Q_c t + Q_pto t + Q_ext t + Q_rad t + Q_inf t + Q_hst t := by rfl
/-- Coupled two-way FSI equation of motion in regular waves. -/
def SatisfiesTwoWayFSIRegular (M_inf D_r K_h : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Q_c Q_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
    ∀ t, effectiveMass M M_inf t *ᵥ ddx t + effectiveDamping D D_r t *ᵥ dx t +
      effectiveStiffness K K_h t *ᵥ x t = Q_c t + Q_ext t + Q_pto t
@[simp, grind =] theorem satisfiesTwoWayFSIRegular_iff
    (M_inf D_r K_h : ℝ → Matrix (Fin d) (Fin d) ℝ) (Q_c Q_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesTwoWayFSIRegular M D K M_inf D_r K_h Q_c Q_ext Q_pto x dx ddx ↔
      (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
        ∀ t, effectiveMass M M_inf t *ᵥ ddx t + effectiveDamping D D_r t *ᵥ dx t +
          effectiveStiffness K K_h t *ᵥ x t = Q_c t + Q_ext t + Q_pto t := by rfl
/-- Coupled two-way FSI equation of motion in irregular waves. -/
def SatisfiesTwoWayFSIIrregular (M_inf K_h : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Q_c Q_ext Q_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
    ∀ t, effectiveMass M M_inf t *ᵥ ddx t + D *ᵥ dx t + effectiveStiffness K K_h t *ᵥ x t =
      Q_c t + Q_ext t + Q_rad t + Q_pto t
@[simp, grind =] theorem satisfiesTwoWayFSIIrregular_iff
    (M_inf K_h : ℝ → Matrix (Fin d) (Fin d) ℝ) (Q_c Q_ext Q_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesTwoWayFSIIrregular M D K M_inf K_h Q_c Q_ext Q_rad Q_pto x dx ddx ↔
      (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
        ∀ t, effectiveMass M M_inf t *ᵥ ddx t + D *ᵥ dx t + effectiveStiffness K K_h t *ᵥ x t =
          Q_c t + Q_ext t + Q_rad t + Q_pto t := by rfl

/-- When the generalized radiation force takes the memoryless regular-wave form
`Q_rad t = -(D_r t *ᵥ dx t)`, `SatisfiesTwoWayFSIIrregular` is equivalent to
`SatisfiesTwoWayFSIRegular`. -/
theorem satisfiesTwoWayFSIIrregular_iff_regular (M_inf D_r K_h : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Q_c Q_ext Q_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) (hrad : ∀ t, Q_rad t = -(D_r t *ᵥ dx t)) :
    SatisfiesTwoWayFSIIrregular M D K M_inf K_h Q_c Q_ext Q_rad Q_pto x dx ddx ↔
      SatisfiesTwoWayFSIRegular M D K M_inf D_r K_h Q_c Q_ext Q_pto x dx ddx := by
  rw [satisfiesTwoWayFSIIrregular_iff, satisfiesTwoWayFSIRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [hrad t, effectiveDamping_def, Matrix.add_mulVec, funext_iff, funext_iff]
  exact forall_congr' fun j ↦ by
    simp only [Pi.add_apply, Pi.neg_apply]; constructor <;> intro h <;> linarith
end CoupledFSI

section PanelVirtualWork
variable {m_p N : ℕ}

/-- Virtual-work generalized force of outward-normal scalar panel loads `F` on mesh `panels`. -/
def panelNormalGeneralizedForce (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (F : Fin m_p → ℝ) : Fin (N + 1) → ℝ := generalizedForce (fun i ↦ F i •
    (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
  (fun i ↦ Fin.cons inertialVertical fun k ↦ frameTransformSE (panels i).polarAngle
    (panels i).azimuthAngle *ᵥ (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k))
lemma panelNormalGeneralizedForce_def (B : ModalBasis N) (panels : Fin m_p → SurfacePanel)
    (F : Fin m_p → ℝ) : panelNormalGeneralizedForce B panels F = generalizedForce (fun i ↦ F i •
        (frameTransformSE (panels i).polarAngle (panels i).azimuthAngle *ᵥ (panels i).normalE))
      (fun i ↦ Fin.cons inertialVertical fun k ↦ frameTransformSE (panels i).polarAngle
        (panels i).azimuthAngle *ᵥ (fun r ↦ modalShapeMatrix B (panels i).polarAngle r k)) := by rfl

/-- Equivalence between `SatisfiesForcedHeaveLagrange` under panel radiation-damping, added-inertia,
and hydrostatic-restoring loads and `SatisfiesTwoWayFSIRegular` with `addedMassMatrix`,
`radiationDampingMatrix`, and `hydrostaticStiffnessMatrix`. -/
theorem satisfiesForcedHeaveLagrange_iff_twoWayRegular (ρ_w g : ℝ) (B : ModalBasis N)
    (panels : ℝ → Fin m_p → SurfacePanel) (p_rdc p_amc : ℝ → Fin m_p → ℝ)
    (M D K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Q_c Q_pto Q_ext x dx ddx : ℝ → Fin (N + 1) → ℝ) :
    SatisfiesForcedHeaveLagrange M D K Q_c Q_pto Q_ext
        (fun t ↦ panelNormalGeneralizedForce B (panels t) fun i ↦
          -(p_rdc t i * (panels t i).area * (panelKinematicRow B (panels t i) ⬝ᵥ dx t)))
        (fun t ↦ panelNormalGeneralizedForce B (panels t) fun i ↦
          -(p_amc t i * (panels t i).area * (panelKinematicRow B (panels t i) ⬝ᵥ ddx t)))
        (fun t ↦ panelNormalGeneralizedForce B (panels t) fun i ↦
          ρ_w * g * (panels t i).area * (panelKinematicRow B (panels t i) ⬝ᵥ x t)) x dx ddx ↔
      SatisfiesTwoWayFSIRegular M D K (fun t ↦ addedMassMatrix B (panels t) (p_amc t))
        (fun t ↦ radiationDampingMatrix B (panels t) (p_rdc t))
        (fun t ↦ hydrostaticStiffnessMatrix ρ_w g B (panels t)) Q_c Q_ext Q_pto x dx ddx := by
  rw [satisfiesForcedHeaveLagrange_iff, satisfiesTwoWayFSIRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [panelNormalGeneralizedForce_def, panelNormalGeneralizedForce_def,
    panelNormalGeneralizedForce_def, radiationForce_eq_neg_mulVec, addedInertiaForce_eq_neg_mulVec,
    hydrostaticForce_eq_neg_mulVec]
  simp only [effectiveMass_def, effectiveDamping_def, effectiveStiffness_def, Matrix.add_mulVec,
    funext_iff, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `SatisfiesForcedHeaveLagrange` under panel added-inertia and
hydrostatic-restoring loads and `SatisfiesTwoWayFSIIrregular` with `addedMassMatrix` and
`hydrostaticStiffnessMatrix`. -/
theorem satisfiesForcedHeaveLagrange_iff_twoWayIrregular (ρ_w g : ℝ) (B : ModalBasis N)
    (panels : ℝ → Fin m_p → SurfacePanel) (p_amc : ℝ → Fin m_p → ℝ)
    (M D K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Q_c Q_pto Q_ext Q_rad x dx ddx : ℝ → Fin (N + 1) → ℝ) :
    SatisfiesForcedHeaveLagrange M D K Q_c Q_pto Q_ext Q_rad
        (fun t ↦ panelNormalGeneralizedForce B (panels t) fun i ↦
          -(p_amc t i * (panels t i).area * (panelKinematicRow B (panels t i) ⬝ᵥ ddx t)))
        (fun t ↦ panelNormalGeneralizedForce B (panels t) fun i ↦
          ρ_w * g * (panels t i).area * (panelKinematicRow B (panels t i) ⬝ᵥ x t)) x dx ddx ↔
      SatisfiesTwoWayFSIIrregular M D K (fun t ↦ addedMassMatrix B (panels t) (p_amc t))
        (fun t ↦ hydrostaticStiffnessMatrix ρ_w g B (panels t)) Q_c Q_ext Q_rad Q_pto x dx ddx := by
  rw [satisfiesForcedHeaveLagrange_iff, satisfiesTwoWayFSIIrregular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [panelNormalGeneralizedForce_def, panelNormalGeneralizedForce_def,
    addedInertiaForce_eq_neg_mulVec, hydrostaticForce_eq_neg_mulVec]
  simp only [effectiveMass_def, effectiveStiffness_def, Matrix.add_mulVec, funext_iff,
    Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end PanelVirtualWork

/-- Equivalence between applying passive heave PTO damping `ptoGeneralizedForce N c (dx t 0)` as an
external force and absorbing `c` into the heave entry `d_z + c` of `heaveModalDamping`. -/
theorem satisfiesTwoWayFSIRegular_pto_iff_damping {N : ℕ} (d_z c : ℝ)
    (M K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (D_ee : Matrix (Fin N) (Fin N) ℝ)
    (M_inf D_r K_h : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Q_c Q_ext x dx ddx : ℝ → Fin (N + 1) → ℝ) :
    SatisfiesTwoWayFSIRegular M (heaveModalDamping d_z D_ee) K M_inf D_r K_h Q_c Q_ext
        (fun t ↦ ptoGeneralizedForce N c (dx t 0)) x dx ddx ↔
      SatisfiesTwoWayFSIRegular M (heaveModalDamping (d_z + c) D_ee) K M_inf D_r K_h Q_c Q_ext
        0 x dx ddx := by
  rw [satisfiesTwoWayFSIRegular_iff, satisfiesTwoWayFSIRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  have hdamp : heaveModalDamping (d_z + c) D_ee *ᵥ dx t =
      heaveModalDamping d_z D_ee *ᵥ dx t - ptoGeneralizedForce N c (dx t 0) := by
    have hdx : dx t = heaveModalVec (dx t 0) (Fin.tail (dx t)) :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    conv_lhs => rw [hdx, heaveModalDamping_def, heaveModalMass_mulVec_heaveModalVec]
    conv_rhs => rw [hdx, heaveModalDamping_def, heaveModalMass_mulVec_heaveModalVec]
    ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [heaveModalVec_zero, Pi.sub_apply, ptoGeneralizedForce_zero]; ring
    · simp [heaveModalVec_succ, ptoGeneralizedForce_succ]
  simp only [effectiveDamping_def, Matrix.add_mulVec, hdamp, Pi.zero_apply, add_zero, funext_iff,
    Pi.add_apply, Pi.sub_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Section 5 & Section 7.1: General VSB Cummins Equation and Rigid-Body Validation -/

section VSBCummins
variable {d : ℕ}

/-- Multi-DoF wave excitation convolution integral. -/
def vsbExcitationConv (H_ext : ℝ → Fin d → ℝ) (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ := fun j ↦ ∫ τ : ℝ, H_ext τ j * η_wave (t - τ) (x t)
@[simp, grind =] theorem vsbExcitationConv_apply (H_ext : ℝ → Fin d → ℝ)
    (η_wave : ℝ → (Fin d → ℝ) → ℝ) (x : ℝ → Fin d → ℝ) (t : ℝ) (j : Fin d) :
    vsbExcitationConv H_ext η_wave x t j = ∫ τ : ℝ, H_ext τ j * η_wave (t - τ) (x t) := by rfl
@[simp, grind =] theorem vsbExcitationConv_zero_left (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (x : ℝ → Fin d → ℝ) (t : ℝ) : vsbExcitationConv 0 η_wave x t = 0 := by ext j; simp
/-- Multi-DoF causal radiation memory convolution integral. -/
def vsbRadiationConv (K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ) (dx : ℝ → Fin d → ℝ) (t : ℝ) :
    Fin d → ℝ := fun j ↦ ∫ τ in (0 : ℝ)..t, (K_ret (t - τ) *ᵥ dx τ) j
@[simp, grind =] theorem vsbRadiationConv_apply (K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (dx : ℝ → Fin d → ℝ) (t : ℝ) (j : Fin d) :
    vsbRadiationConv K_ret dx t j = ∫ τ in (0 : ℝ)..t, (K_ret (t - τ) *ᵥ dx τ) j := by rfl
@[simp, grind =] theorem vsbRadiationConv_zero_left (dx : ℝ → Fin d → ℝ) (t : ℝ) :
    vsbRadiationConv 0 dx t = 0 := by ext j; simp

/-- For a causal retardation kernel (`∀ τ < 0, K_ret τ = 0`) and `0 ≤ t`, `vsbRadiationConv` agrees
with the half-line integral over `Set.Iic t`. -/
theorem vsbRadiationConv_eq_setIntegral_Iic {K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {dx : ℝ → Fin d → ℝ} (hcausal : ∀ τ < 0, K_ret τ = 0) {t : ℝ} (ht : 0 ≤ t) (j : Fin d)
    (hint : IntegrableOn (fun τ ↦ (K_ret τ *ᵥ dx (t - τ)) j) (Set.Icc 0 t)) :
    vsbRadiationConv K_ret dx t j = ∫ τ in Set.Iic t, (K_ret τ *ᵥ dx (t - τ)) j := by
  let g : ℝ → ℝ := fun τ ↦ (K_ret τ *ᵥ dx (t - τ)) j
  have hzero : ∀ τ ∈ Set.Iio (0 : ℝ), g τ = 0 := fun τ hτ ↦ by simp [g, hcausal τ hτ]
  have h0_int : IntegrableOn g (Set.Iic 0) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact integrableOn_zero.congr_fun (fun τ hτ ↦ (hzero τ hτ).symm) measurableSet_Iio
  have h0_val : ∫ τ in Set.Iic 0, g τ = 0 := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact setIntegral_eq_zero_of_forall_eq_zero
      hzero
  have ht_int : IntegrableOn g (Set.Iic t) :=
    Set.Iic_union_Ioc_eq_Iic ht ▸ h0_int.union (hint.mono_set Set.Ioc_subset_Icc_self)
  have hdiff := intervalIntegral.integral_Iic_sub_Iic h0_int ht_int
  have hsym := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) g t
  rw [h0_val, sub_zero] at hdiff; rw [vsbRadiationConv_apply]
  simpa only [g, sub_self, sub_zero, sub_sub_cancel, hdiff] using hsym

/-- Summing panel-level radiation convolutions in `irregularRadiationForce` equals
`-vsbRadiationConv (fun s ↦ ∑ i, K_panels i s) dx t`. -/
theorem irregularRadiationForce_eq_neg_vsbRadiationConv_sum {m_p : ℕ}
    (K_panels : Fin m_p → ℝ → Matrix (Fin d) (Fin d) ℝ) (dx : ℝ → Fin d → ℝ) (t : ℝ)
    (hint : ∀ i j, IntervalIntegrable (fun τ ↦ (K_panels i (t - τ) *ᵥ dx τ) j) volume 0 t) :
    irregularRadiationForce K_panels dx t = -vsbRadiationConv (fun s ↦ ∑ i, K_panels i s) dx t := by
  ext j; rw [irregularRadiationForce_def, Pi.neg_apply, Pi.neg_apply, Finset.sum_apply,
    vsbRadiationConv_apply]; congr 1; rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint i j]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Matrix.sum_mulVec, Finset.sum_apply]

variable (M D K : Matrix (Fin d) (Fin d) ℝ)

/-- Repaired general VSB Cummins equation with `+\boldsymbol{Q}^{pto}(t)` on the right-hand side. -/
def SatisfiesVSBCummins (M_inf K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ) (H_ext : ℝ → Fin d → ℝ)
    (η_wave : ℝ → (Fin d → ℝ) → ℝ) (Q_c Q_hst Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
    ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t = vsbExcitationConv H_ext η_wave x t +
      Q_c t + Q_hst t - M_inf t *ᵥ ddx t - vsbRadiationConv K_ret dx t + Q_pto t
@[simp, grind =] theorem satisfiesVSBCummins_iff (M_inf K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (H_ext : ℝ → Fin d → ℝ) (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (Q_c Q_hst Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesVSBCummins M D K M_inf K_ret H_ext η_wave Q_c Q_hst Q_pto x dx ddx ↔
      (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
        ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t = vsbExcitationConv H_ext η_wave x t +
          Q_c t + Q_hst t - M_inf t *ᵥ ddx t - vsbRadiationConv K_ret dx t + Q_pto t := by rfl
/-- Literal printed VSB Cummins equation with `-\boldsymbol{Q}^{pto}(t)` on the right-hand side. -/
def SatisfiesVSBCumminsPrinted (M_inf K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ) (H_ext : ℝ → Fin d → ℝ)
    (η_wave : ℝ → (Fin d → ℝ) → ℝ) (Q_c Q_hst Q_pto x dx ddx : ℝ → Fin d → ℝ) : Prop :=
  (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
    ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t = vsbExcitationConv H_ext η_wave x t +
      Q_c t + Q_hst t - M_inf t *ᵥ ddx t - vsbRadiationConv K_ret dx t - Q_pto t
@[simp, grind =] theorem satisfiesVSBCumminsPrinted_iff (M_inf K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (H_ext : ℝ → Fin d → ℝ) (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (Q_c Q_hst Q_pto x dx ddx : ℝ → Fin d → ℝ) :
    SatisfiesVSBCumminsPrinted M D K M_inf K_ret H_ext η_wave Q_c Q_hst Q_pto x dx ddx ↔
      (∀ t j, HasDerivAt (x · j) (dx t j) t) ∧ (∀ t j, HasDerivAt (dx · j) (ddx t j) t) ∧
        ∀ t, M *ᵥ ddx t + D *ᵥ dx t + K *ᵥ x t = vsbExcitationConv H_ext η_wave x t +
          Q_c t + Q_hst t - M_inf t *ᵥ ddx t - vsbRadiationConv K_ret dx t - Q_pto t := by rfl

/-- Reduction of `SatisfiesVSBCummins` to `SatisfiesTwoWayFSIIrregular` when `Q_hst`, `Q_ext`, and
`Q_rad` match their hydrostatic-stiffness and convolution expressions. -/
theorem satisfiesVSBCummins_iff_twoWayIrregular (M_inf K_h K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (H_ext : ℝ → Fin d → ℝ) (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (Q_c Q_hst Q_ext Q_rad Q_pto x dx ddx : ℝ → Fin d → ℝ) (hhst : ∀ t, Q_hst t = -(K_h t *ᵥ x t))
    (hext : ∀ t, Q_ext t = vsbExcitationConv H_ext η_wave x t)
    (hrad : ∀ t, Q_rad t = -vsbRadiationConv K_ret dx t) :
    SatisfiesVSBCummins M D K M_inf K_ret H_ext η_wave Q_c Q_hst Q_pto x dx ddx ↔
      SatisfiesTwoWayFSIIrregular M D K M_inf K_h Q_c Q_ext Q_rad Q_pto x dx ddx := by
  rw [satisfiesVSBCummins_iff, satisfiesTwoWayFSIIrregular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [hhst t, ← hext t, effectiveMass_def, effectiveStiffness_def, Matrix.add_mulVec,
    Matrix.add_mulVec, funext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
  have hrad_j := congrFun (hrad t) j; simp only [Pi.neg_apply] at hrad_j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Reduction of `SatisfiesVSBCummins` to `SatisfiesTwoWayFSIRegular` when `Q_hst`, `Q_ext`, and
`vsbRadiationConv` match their regular-wave representations. -/
theorem satisfiesVSBCummins_iff_twoWayRegular (M_inf D_r K_h K_ret : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (H_ext : ℝ → Fin d → ℝ) (η_wave : ℝ → (Fin d → ℝ) → ℝ)
    (Q_c Q_hst Q_ext Q_pto x dx ddx : ℝ → Fin d → ℝ) (hhst : ∀ t, Q_hst t = -(K_h t *ᵥ x t))
    (hext : ∀ t, Q_ext t = vsbExcitationConv H_ext η_wave x t)
    (hrad : ∀ t, vsbRadiationConv K_ret dx t = D_r t *ᵥ dx t) :
    SatisfiesVSBCummins M D K M_inf K_ret H_ext η_wave Q_c Q_hst Q_pto x dx ddx ↔
      SatisfiesTwoWayFSIRegular M D K M_inf D_r K_h Q_c Q_ext Q_pto x dx ddx := by
  rw [satisfiesVSBCummins_iff_twoWayIrregular M D K M_inf K_h K_ret H_ext η_wave Q_c Q_hst Q_ext
    (fun t ↦ -(D_r t *ᵥ dx t)) Q_pto x dx ddx hhst hext (fun t ↦ by rw [hrad t])]
  exact satisfiesTwoWayFSIIrregular_iff_regular M D K M_inf D_r K_h Q_c Q_ext
    (fun t ↦ -(D_r t *ᵥ dx t)) Q_pto x dx ddx (fun _ ↦ rfl)
end VSBCummins

/-- For any multi-DoF VSB system (`N : ℕ`) and nonzero passive PTO damping `c_pto ≠ 0`, any
trajectory with nonzero heave velocity at some time `t` satisfying `SatisfiesVSBCummins` violates
`SatisfiesVSBCumminsPrinted`. -/
theorem SatisfiesVSBCummins.not_satisfiesVSBCumminsPrinted {N : ℕ}
    {M D K : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {M_inf K_ret : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {H_ext : ℝ → Fin (N + 1) → ℝ} {η_wave : ℝ → (Fin (N + 1) → ℝ) → ℝ}
    {Q_c Q_hst x dx ddx : ℝ → Fin (N + 1) → ℝ} {c_pto : ℝ}
    (hvsb : SatisfiesVSBCummins M D K M_inf K_ret H_ext η_wave Q_c Q_hst
      (fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)) x dx ddx)
    (hc : c_pto ≠ 0) (hvel : ∃ t, dx t 0 ≠ 0) :
    ¬ SatisfiesVSBCumminsPrinted M D K M_inf K_ret H_ext η_wave Q_c Q_hst
      (fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)) x dx ddx := by
  intro hprint
  rcases hvel with ⟨t₀, hdx₀⟩
  have h1 := congrFun (hvsb.2.2 t₀) 0
  have h2 := congrFun (hprint.2.2 t₀) 0
  simp only [Pi.add_apply, Pi.sub_apply, ptoGeneralizedForce_zero] at h1 h2
  have hprod : c_pto * dx t₀ 0 = 0 := by linarith
  exact mul_ne_zero hc hdx₀ hprod

/-- Multi-DoF flexible-shell discrepancy witness (`N : ℕ`): for any Rayleigh–Ritz basis
`B : ModalBasis N`, panel mesh `panels : Fin m_p → SurfacePanel`, structural matrices `M_ee`,
`D_ee`, `K_ee`, and nonzero PTO damping `c_pto ≠ 0`, there exist a causal wave kernel `H_ext`
(`∀ τ ≤ 0, H_ext τ = 0`), wave field `η_wave`, and smooth trajectory `(x, dx, ddx)` with all `N + 1`
coordinates active (`∀ k, dx 0 k ≠ 0`) satisfying `SatisfiesTwoWayFSIRegular` and
`SatisfiesVSBCummins` while violating `SatisfiesVSBCumminsPrinted`. -/
theorem satisfiesVSBCumminsPrinted_not_iff_twoWayRegular {m_p N : ℕ} (B : ModalBasis N)
    (panels : Fin m_p → SurfacePanel) (m d_z ρ_w g : ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ) {c_pto : ℝ} (hc : c_pto ≠ 0) :
    let M := heaveModalMass m M_ee
    let D := heaveModalDamping d_z D_ee
    let K := heaveModalStiffness K_ee
    let K_h : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun _ ↦
      hydrostaticStiffnessMatrix ρ_w g B panels
    ∃ (Q_ext x dx ddx H_ext : ℝ → Fin (N + 1) → ℝ)
      (η_wave : ℝ → (Fin (N + 1) → ℝ) → ℝ),
      (∀ τ ≤ 0, H_ext τ = 0) ∧
      (∀ k : Fin (N + 1), dx 0 k ≠ 0) ∧
      SatisfiesTwoWayFSIRegular M D K 0 0 K_h 0 Q_ext
        (fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)) x dx ddx ∧
      SatisfiesVSBCummins M D K 0 0 H_ext η_wave 0 (fun t ↦ -(K_h t *ᵥ x t))
        (fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)) x dx ddx ∧
      ¬ SatisfiesVSBCumminsPrinted M D K 0 0 H_ext η_wave 0 (fun t ↦ -(K_h t *ᵥ x t))
        (fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)) x dx ddx := by
  intro M D K K_h
  let v₁ : Fin (N + 1) → ℝ := fun _ ↦ 1
  let x : ℝ → Fin (N + 1) → ℝ := fun t ↦ Real.exp (-t) • v₁
  let dx : ℝ → Fin (N + 1) → ℝ := fun t ↦ (-Real.exp (-t)) • v₁
  let ddx : ℝ → Fin (N + 1) → ℝ := fun t ↦ Real.exp (-t) • v₁
  let Q_pto : ℝ → Fin (N + 1) → ℝ := fun t ↦ ptoGeneralizedForce N c_pto (dx t 0)
  let K_h₀ := hydrostaticStiffnessMatrix ρ_w g B panels
  let v_bal : Fin (N + 1) → ℝ := M *ᵥ v₁ - D *ᵥ v₁ + (K + K_h₀) *ᵥ v₁ - Fin.cons c_pto 0
  let Q_ext : ℝ → Fin (N + 1) → ℝ := fun t ↦ Real.exp (-t) • v_bal
  let H_ext : ℝ → Fin (N + 1) → ℝ := fun τ j ↦
    Set.indicator (Set.Ioc 0 1) (fun s ↦ v_bal j * Real.exp (-s)) τ
  let η_wave : ℝ → (Fin (N + 1) → ℝ) → ℝ := fun s _ ↦ Real.exp (-s)
  have hdz (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hddz (t : ℝ) : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
    ((hdz t).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hext (t : ℝ) : Q_ext t = vsbExcitationConv H_ext η_wave x t := by
    ext j
    rw [vsbExcitationConv_apply]
    have hind : (fun τ : ℝ ↦ H_ext τ j * η_wave (t - τ) (x t)) =
        Set.indicator (Set.Ioc 0 1) (fun _ ↦ Real.exp (-t) * v_bal j) := by
      ext τ
      by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) 1
      · simp only [H_ext, η_wave, Set.indicator_of_mem hτ]
        rw [mul_assoc, ← Real.exp_add]
        have hexp : -τ + -(t - τ) = -t := by ring
        rw [hexp, mul_comm]
      · simp [H_ext, Set.indicator_of_notMem hτ]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
    simp [Q_ext]
  have hreg : SatisfiesTwoWayFSIRegular M D K 0 0 K_h 0 Q_ext Q_pto x dx ddx := by
    rw [satisfiesTwoWayFSIRegular_iff]
    refine ⟨fun t j ↦ ?_, fun t j ↦ ?_, fun t ↦ ?_⟩
    · simpa [x, dx, v₁] using hdz t
    · simpa [dx, ddx, v₁] using hddz t
    · dsimp only [x, dx, ddx]
      rw [effectiveMass_def, effectiveDamping_def, effectiveStiffness_def]
      simp only [Pi.zero_apply, add_zero, K_h]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [Q_ext, v_bal, Q_pto, dx, v₁, K_h₀, ptoGeneralizedForce_zero, Fin.cons_zero,
          Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Q_ext, v_bal, Q_pto, K_h₀, ptoGeneralizedForce_succ, Fin.cons_succ,
          Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hvsb : SatisfiesVSBCummins M D K 0 0 H_ext η_wave 0
      (fun t ↦ -(K_h t *ᵥ x t)) Q_pto x dx ddx :=
    (satisfiesVSBCummins_iff_twoWayRegular M D K 0 0 K_h 0 H_ext η_wave 0
      (fun t ↦ -(K_h t *ᵥ x t)) Q_ext Q_pto x dx ddx
      (fun _ ↦ rfl) hext (fun t ↦ by simp)).mpr hreg
  refine ⟨Q_ext, x, dx, ddx, H_ext, η_wave, fun τ hτ ↦ ?_, fun k ↦ by simp [dx, v₁],
    hreg, hvsb, hvsb.not_satisfiesVSBCumminsPrinted hc ⟨0, by simp [dx, v₁]⟩⟩
  ext j
  have hnot : τ ∉ Set.Ioc (0 : ℝ) 1 := fun hmem ↦ not_lt_of_ge hτ hmem.1
  simp [H_ext, Set.indicator_of_notMem hnot]

/-- Rigid-body validation (`N = 0`): for heave-only motion `x t = ![z t]` with zero elastic modes,
`SatisfiesVSBCummins` is equivalent to the scalar 1-DoF `SatisfiesScalarCummins`. -/
theorem satisfiesVSBCummins_zero_modes_iff_scalarCummins (m μ : ℝ)
    (h_f : ℝ → ℝ) (η_wave : ℝ → ℝ → ℝ) (f_s h_r u_ctrl z dz ddz : ℝ → ℝ) :
    SatisfiesVSBCummins (heaveModalMass m (0 : Matrix (Fin 0) (Fin 0) ℝ)) 0 0
        (fun _ ↦ Matrix.of ![![μ]]) (fun τ ↦ Matrix.of ![![h_r τ]])
        (fun τ ↦ ![h_f τ]) (fun s v ↦ η_wave s (v 0)) 0 (fun t ↦ ![f_s t]) (fun t ↦ ![-u_ctrl t])
        (fun t ↦ ![z t]) (fun t ↦ ![dz t]) (fun t ↦ ![ddz t]) ↔
      SatisfiesScalarCummins m μ h_f η_wave f_s h_r u_ctrl z dz ddz := by
  rw [satisfiesVSBCummins_iff, satisfiesScalarCummins_iff]
  have hd1 : (∀ t (j : Fin 1), HasDerivAt (fun s ↦ (![z s] : Fin 1 → ℝ) j) (![dz t] j) t) ↔
      ∀ t, HasDerivAt z (dz t) t := by simp
  have hd2 : (∀ t (j : Fin 1), HasDerivAt (fun s ↦ (![dz s] : Fin 1 → ℝ) j) (![ddz t] j) t) ↔
      ∀ t, HasDerivAt dz (ddz t) t := by simp
  rw [hd1, hd2]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [funext_iff, Fin.forall_fin_one]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.zero_mulVec,
    vsbExcitationConv_apply, scalarExcitationConv_def, vsbRadiationConv_apply,
    scalarRadiationConv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, add_zero, heaveModalMass_zero_zero, Matrix.of_apply, Matrix.cons_val_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2210_17297
