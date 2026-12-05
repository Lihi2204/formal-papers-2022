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

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Core Definitions for the Objective Deformation Velocity Decomposition

This module defines the kinematic, measure-theoretic, and tensorial objects needed to formulate
the $L^2$-optimal rigid-body decomposition of a spatial velocity field $\mathbf{v}$ on a domain
with positive finite mass measure $\mu$.

## Main declarations

- `Vec3`, `Mat3`: Three-dimensional Euclidean vectors `Fin 3 → ℝ` and $3 \times 3$ real matrices.
- `rigidBodyVel`: Instantaneous rigid-body velocity field
  $\mathbf{v}_{RB}(\mathbf{x}) = \mathbf{u}_A + \boldsymbol{\omega} \times (\mathbf{x} -
  \mathbf{x}_A)$.
- `massAvg`, `centerOfMass`, `meanVel`, `massL2Sq`: Mass-weighted spatial average, center of
  mass $\bar{\mathbf{x}}$, mean velocity $\bar{\mathbf{v}}$, and mass-normalized $L^2$ norm
  squared.
- `inertiaIntegrand`, `inertiaTensor`: Moment of inertia tensor $\boldsymbol{\Theta}$ about
  $\bar{\mathbf{x}}$.
- `angularMomentum`, `optimalAngularVel`, `optimalRigidBodyVel`, `deformationVel`: Fluid angular
  momentum $\mathbf{L}$, optimal rigid-body angular velocity
  $\boldsymbol{\omega} = \boldsymbol{\Theta}^{-1} \mathbf{L}$, closest rigid-body velocity field
  $\mathbf{v}_{RB}$, and objective deformation velocity $\mathbf{v}_d = \mathbf{v} -
  \mathbf{v}_{RB}$.

## Source correspondence

- Equations (1)–(11) (`eq:sobolevnorm`–`eq:definition of deformation velocity`) and Section 3.1
  (`eq:explicit vrb`) in `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- None in this foundational definition module.
-/

@[expose] public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix

/-- Three-dimensional real vector space $\mathbb{R}^3$ represented as `Fin 3 → ℝ`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Three-by-three real matrix space $\mathbb{R}^{3 \times 3}$. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Instantaneous rigid-body velocity field with reference point `xA`, reference velocity `uA`,
and angular velocity vector `ω`: $\mathbf{v}_{RB}(\mathbf{x}) = \mathbf{u}_A + \boldsymbol{\omega}
\times (\mathbf{x} - \mathbf{x}_A)$. -/
def rigidBodyVel (xA uA ω : Vec3) (x : Vec3) : Vec3 :=
  uA + ω ⨯₃ (x - xA)

/-- Unfolding lemma for `rigidBodyVel`. -/
lemma rigidBodyVel_def (xA uA ω x : Vec3) :
    rigidBodyVel xA uA ω x = uA + ω ⨯₃ (x - xA) := rfl

@[simp]
lemma rigidBodyVel_self (xA uA ω : Vec3) :
    rigidBodyVel xA uA ω xA = uA := by
  simp [rigidBodyVel]

/-- Matrix representation of `rigidBodyVel` via the skew-symmetric cross-product matrix
$\boldsymbol{\Omega} = \mathrm{crossProductMatrix}(\boldsymbol{\omega})$. -/
theorem rigidBodyVel_eq_crossProductMatrix (xA uA ω x : Vec3) :
    rigidBodyVel xA uA ω x = uA + TauCeti.crossProductMatrix ℝ ω *ᵥ (x - xA) := by
  rw [rigidBodyVel_def, TauCeti.crossProductMatrix_mulVec]

/-- Two rigid-body parameter triples `(xA, uA, ω)` and `(xB, uB, ω)` with the same angular
velocity generate the same velocity field if and only if
$\mathbf{u}_B = \mathbf{u}_A + \boldsymbol{\omega} \times (\mathbf{x}_B - \mathbf{x}_A)$. -/
theorem rigidBodyVel_eq_iff (xA uA xB uB ω : Vec3) :
    rigidBodyVel xA uA ω = rigidBodyVel xB uB ω ↔ uB = uA + ω ⨯₃ (xB - xA) := by
  constructor
  · intro h
    have hB := congr_fun h xB
    simp only [rigidBodyVel_self, rigidBodyVel_def] at hB
    exact hB.symm
  · rintro rfl
    ext x i
    have hsub : x - xA = (xB - xA) + (x - xB) := by abel
    simp only [rigidBodyVel_def]
    rw [hsub, map_add, add_assoc]

/-- Mass measure supported on a spatial domain `U` with density function `ρ`. -/
noncomputable def massMeasure (U : Set Vec3) (ρ : Vec3 → ℝ) : Measure Vec3 :=
  (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Unfolding lemma for `massMeasure`. -/
lemma massMeasure_def (U : Set Vec3) (ρ : Vec3 → ℝ) :
    massMeasure U ρ = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl

/-- Mass-weighted spatial average $\bar{f} = \frac{1}{M}\int f\,d\mu$ where $M = \mu(\mathbb{R}^3)$.
Returns `0` when `μ.real Set.univ = 0` via Mathlib inverse totalization. -/
noncomputable def massAvg (μ : Measure Vec3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Vec3 → E) : E :=
  (μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ

/-- Unfolding lemma for `massAvg`. -/
lemma massAvg_def (μ : Measure Vec3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Vec3 → E) :
    massAvg μ f = (μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ := rfl

/-- Center of mass $\bar{\mathbf{x}} = \frac{1}{M}\int \mathbf{x}\,d\mu$. -/
noncomputable def centerOfMass (μ : Measure Vec3) : Vec3 :=
  massAvg μ id

/-- Unfolding lemma for `centerOfMass`. -/
lemma centerOfMass_def (μ : Measure Vec3) :
    centerOfMass μ = massAvg μ id := rfl

/-- Mass-weighted mean velocity
$\bar{\mathbf{v}} = \frac{1}{M}\int \mathbf{v}(\mathbf{x})\,d\mu$. -/
noncomputable def meanVel (μ : Measure Vec3) (v : Vec3 → Vec3) : Vec3 :=
  massAvg μ v

/-- Unfolding lemma for `meanVel`. -/
lemma meanVel_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    meanVel μ v = massAvg μ v := rfl

/-- Mass-normalized $L^2$ norm squared
$\|\mathbf{f}\|_{L^2}^2 = \frac{1}{M}\int |\mathbf{f}|^2\,d\mu$. -/
noncomputable def massL2Sq (μ : Measure Vec3) (f : Vec3 → Vec3) : ℝ :=
  massAvg μ (fun x ↦ f x ⬝ᵥ f x)

/-- Unfolding lemma for `massL2Sq`. -/
lemma massL2Sq_def (μ : Measure Vec3) (f : Vec3 → Vec3) :
    massL2Sq μ f = massAvg μ (fun x ↦ f x ⬝ᵥ f x) := rfl

/-- Mass average of a constant field equals that constant whenever `0 < μ.real Set.univ`. -/
theorem massAvg_const {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    massAvg μ (fun _ ↦ c) = c := by
  rw [massAvg_def, integral_const, inv_smul_smul₀ hM.ne']

/-- Mass average is linear in the integrand. -/
theorem massAvg_add {μ : Measure Vec3} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : Vec3 → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    massAvg μ (fun x ↦ f x + g x) = massAvg μ f + massAvg μ g := by
  rw [massAvg_def, integral_add hf hg, smul_add, massAvg_def, massAvg_def]

/-- Mass average commutes with subtraction. -/
theorem massAvg_sub {μ : Measure Vec3} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : Vec3 → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    massAvg μ (fun x ↦ f x - g x) = massAvg μ f - massAvg μ g := by
  rw [massAvg_def, integral_sub hf hg, smul_sub, massAvg_def, massAvg_def]

/-- Mass average commutes with scalar multiplication. -/
theorem massAvg_smul {μ : Measure Vec3} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (f : Vec3 → E) :
    massAvg μ (fun x ↦ c • f x) = c • massAvg μ f := by
  rw [massAvg_def, integral_smul, smul_comm, massAvg_def]

/-- Relative position $\mathbf{x} - \bar{\mathbf{x}}$ has zero mass average. -/
theorem massAvg_sub_centerOfMass {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) :
    massAvg μ (fun x ↦ x - centerOfMass μ) = 0 := by
  have hfin : IsFiniteMeasure μ := ⟨by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [Measure.real, htop] at hM⟩
  rw [massAvg_sub hx (integrable_const _), massAvg_const hM, centerOfMass_def]
  exact sub_self _

/-- Velocity fluctuation $\mathbf{v}(\mathbf{x}) - \bar{\mathbf{v}}$ has zero mass average. -/
theorem massAvg_sub_meanVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) :
    massAvg μ (fun x ↦ v x - meanVel μ v) = 0 := by
  have hfin : IsFiniteMeasure μ := ⟨by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [Measure.real, htop] at hM⟩
  rw [massAvg_sub hv (integrable_const _), massAvg_const hM, meanVel_def, sub_self]

/-- Pointwise moment-of-inertia integrand
$|\mathbf{x} - \bar{\mathbf{x}}|^2 \mathbf{I} - (\mathbf{x} - \bar{\mathbf{x}}) \otimes
(\mathbf{x} - \bar{\mathbf{x}})$. -/
def inertiaIntegrand (x xBar : Vec3) : Mat3 :=
  ((x - xBar) ⬝ᵥ (x - xBar)) • (1 : Mat3) - Matrix.vecMulVec (x - xBar) (x - xBar)

/-- Unfolding lemma for `inertiaIntegrand`. -/
lemma inertiaIntegrand_def (x xBar : Vec3) :
    inertiaIntegrand x xBar =
      ((x - xBar) ⬝ᵥ (x - xBar)) • (1 : Mat3) - Matrix.vecMulVec (x - xBar) (x - xBar) := rfl

/-- Action of `inertiaIntegrand x xBar` on `ω` equals
$(\mathbf{x} - \bar{\mathbf{x}}) \times (\boldsymbol{\omega} \times
(\mathbf{x} - \bar{\mathbf{x}}))$. -/
theorem inertiaIntegrand_mulVec (x xBar ω : Vec3) :
    inertiaIntegrand x xBar *ᵥ ω = (x - xBar) ⨯₃ (ω ⨯₃ (x - xBar)) := by
  ext i
  fin_cases i <;>
    simp [inertiaIntegrand_def, Matrix.mulVec, Matrix.vecMulVec, dotProduct,
      Fin.sum_univ_three, cross_apply] <;>
    ring

/-- Quadratic form of `inertiaIntegrand x xBar` equals
$|\boldsymbol{\omega} \times (\mathbf{x} - \bar{\mathbf{x}})|^2$. -/
theorem dotProduct_inertiaIntegrand_mulVec (x xBar ω : Vec3) :
    ω ⬝ᵥ (inertiaIntegrand x xBar *ᵥ ω) = (ω ⨯₃ (x - xBar)) ⬝ᵥ (ω ⨯₃ (x - xBar)) := by
  simp [inertiaIntegrand_mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- `inertiaIntegrand x xBar` is symmetric. -/
theorem inertiaIntegrand_isSymm (x xBar : Vec3) :
    (inertiaIntegrand x xBar).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, mul_comm]

/-- Moment of inertia tensor $\boldsymbol{\Theta} = M\,\overline{|\mathbf{x}-\bar{\mathbf{x}}|^2
\mathbf{I} - (\mathbf{x}-\bar{\mathbf{x}})\otimes(\mathbf{x}-\bar{\mathbf{x}})}$ with respect
to the center of mass $\bar{\mathbf{x}}$, defined entrywise by mass-weighted integration. -/
noncomputable def inertiaTensor (μ : Measure Vec3) : Mat3 :=
  Matrix.of fun i j ↦
    (μ.real Set.univ) * massAvg μ (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j)

/-- Unfolding lemma for `inertiaTensor`. -/
lemma inertiaTensor_def (μ : Measure Vec3) :
    inertiaTensor μ =
      Matrix.of fun i j ↦
        (μ.real Set.univ) * massAvg μ (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) := rfl

@[simp]
lemma inertiaTensor_apply (μ : Measure Vec3) (i j : Fin 3) :
    inertiaTensor μ i j =
      (μ.real Set.univ) * massAvg μ (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) := rfl

/-- When `0 < μ.real Set.univ`, each entry of `inertiaTensor μ` equals the unnormalized Bochner
integral $\int (\mathrm{inertiaIntegrand}(\mathbf{x}, \bar{\mathbf{x}}))_{ij}\,d\mu$. -/
theorem inertiaTensor_apply_eq_integral {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (i j : Fin 3) :
    inertiaTensor μ i j = ∫ x, inertiaIntegrand x (centerOfMass μ) i j ∂μ := by
  rw [inertiaTensor_apply, massAvg_def, smul_eq_mul, mul_inv_cancel_left₀ hM.ne']

/-- `inertiaTensor μ` is symmetric. -/
theorem inertiaTensor_isSymm (μ : Measure Vec3) :
    (inertiaTensor μ).IsSymm := by
  ext i j
  have h1 : ∀ x : Vec3, inertiaIntegrand x (centerOfMass μ) j i =
      inertiaIntegrand x (centerOfMass μ) i j := fun x ↦ by
    simpa using congr_fun (congr_fun (inertiaIntegrand_isSymm x (centerOfMass μ)) i) j
  simp [inertiaTensor_apply, h1]

/-- Quadratic form of the moment of inertia tensor:
$\boldsymbol{\omega} \cdot \boldsymbol{\Theta} \boldsymbol{\omega} =
\int |\boldsymbol{\omega} \times (\mathbf{x} - \bar{\mathbf{x}})|^2\,d\mu$. -/
theorem dotProduct_inertiaTensor_mulVec {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ) (ω : Vec3) :
    ω ⬝ᵥ (inertiaTensor μ *ᵥ ω) =
      ∫ x, (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)) ∂μ := by
  have hmul : ∀ i, (inertiaTensor μ *ᵥ ω) i =
      ∫ x, (inertiaIntegrand x (centerOfMass μ) *ᵥ ω) i ∂μ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, inertiaTensor_apply_eq_integral hM,
      ← integral_mul_const]
    have h01 := integral_add ((hInt i 0).mul_const (ω 0)) ((hInt i 1).mul_const (ω 1))
    have h012 := integral_add (((hInt i 0).mul_const (ω 0)).add ((hInt i 1).mul_const (ω 1)))
      ((hInt i 2).mul_const (ω 2))
    exact (congrArg (· + ∫ x, inertiaIntegrand x (centerOfMass μ) i 2 * ω 2 ∂μ) h01).symm.trans
      h012.symm
  have hi : ∀ i, Integrable (fun x ↦ (inertiaIntegrand x (centerOfMass μ) *ᵥ ω) i) μ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((hInt i 0).mul_const _).add ((hInt i 1).mul_const _) |>.add ((hInt i 2).mul_const _)
  simp only [dotProduct, Fin.sum_univ_three, hmul, ← integral_const_mul]
  have g01 := integral_add ((hi 0).const_mul (ω 0)) ((hi 1).const_mul (ω 1))
  have g012 := integral_add (((hi 0).const_mul (ω 0)).add ((hi 1).const_mul (ω 1)))
    ((hi 2).const_mul (ω 2))
  refine (congrArg (· + ∫ x, ω 2 * (inertiaIntegrand x (centerOfMass μ) *ᵥ ω) 2 ∂μ) g01).symm.trans
    (g012.symm.trans ?_)
  congr 1 with x
  have hpt := dotProduct_inertiaIntegrand_mulVec x (centerOfMass μ) ω
  simpa [dotProduct, Fin.sum_univ_three] using hpt

/-- `inertiaTensor μ` is positive semidefinite for every integrable mass distribution. -/
theorem inertiaTensor_posSemidef {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ) :
    (inertiaTensor μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (inertiaTensor_isSymm μ) fun ω ↦ ?_
  rw [star_trivial, dotProduct_inertiaTensor_mulVec hM hInt]
  refine integral_nonneg fun x ↦ ?_
  simp only [Pi.zero_apply, dotProduct, Fin.sum_univ_three]
  nlinarith

/-- `inertiaTensor μ` is positive definite whenever the mass distribution is non-collinear: for
every nonzero angular velocity `ω`, the set of points with $\boldsymbol{\omega} \times
(\mathbf{x} - \bar{\mathbf{x}}) \neq \mathbf{0}$ has nonzero $\mu$-measure. -/
theorem inertiaTensor_posDef {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hNonCollinear : ∀ ω : Vec3, ω ≠ 0 → μ {x | ω ⨯₃ (x - centerOfMass μ) ≠ 0} ≠ 0) :
    (inertiaTensor μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (inertiaTensor_isSymm μ) fun ω hω ↦ ?_
  rw [star_trivial, dotProduct_inertiaTensor_mulVec hM hInt]
  have hIntSq : Integrable
      (fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) μ := by
    have h1 : (fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) =
        fun x ↦ ω ⬝ᵥ (inertiaIntegrand x (centerOfMass μ) *ᵥ ω) := by
      ext x
      exact (dotProduct_inertiaIntegrand_mulVec x (centerOfMass μ) ω).symm
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact (((hInt 0 0).mul_const _).add ((hInt 0 1).mul_const _) |>.add
        ((hInt 0 2).mul_const _)).const_mul _
    · exact (((hInt 1 0).mul_const _).add ((hInt 1 1).mul_const _) |>.add
        ((hInt 1 2).mul_const _)).const_mul _
    · exact (((hInt 2 0).mul_const _).add ((hInt 2 1).mul_const _) |>.add
        ((hInt 2 2).mul_const _)).const_mul _
  have hNonneg : 0 ≤ fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)) := by
    intro x
    simp only [Pi.zero_apply, dotProduct, Fin.sum_univ_three]
    nlinarith
  rw [integral_pos_iff_support_of_nonneg hNonneg hIntSq]
  have hsupp : Function.support
      (fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) =
      {x | ω ⨯₃ (x - centerOfMass μ) ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_three]
    constructor
    · intro h hzero
      apply h
      simp [hzero]
    · intro h hsum
      apply h
      have h0 : (ω ⨯₃ (x - centerOfMass μ)) 0 = 0 := by nlinarith
      have h1 : (ω ⨯₃ (x - centerOfMass μ)) 1 = 0 := by nlinarith
      have h2 : (ω ⨯₃ (x - centerOfMass μ)) 2 = 0 := by nlinarith
      ext i
      fin_cases i <;> assumption
  rw [hsupp]
  exact pos_iff_ne_zero.mpr (hNonCollinear ω hω)

/-- Angular momentum
$\mathbf{L} = M\,\overline{(\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{v} - \bar{\mathbf{v}})}$
of the velocity field $\mathbf{v}$ about the center of mass $\bar{\mathbf{x}}$. -/
noncomputable def angularMomentum (μ : Measure Vec3) (v : Vec3 → Vec3) : Vec3 :=
  (μ.real Set.univ) • massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))

/-- Unfolding lemma for `angularMomentum`. -/
lemma angularMomentum_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    angularMomentum μ v =
      (μ.real Set.univ) • massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) := rfl

/-- When `0 < μ.real Set.univ`, `angularMomentum μ v` equals the unnormalized integral
$\int (\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{v}(\mathbf{x}) - \bar{\mathbf{v}})\,d\mu$. -/
theorem angularMomentum_eq_integral {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (v : Vec3 → Vec3) :
    angularMomentum μ v = ∫ x, (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) ∂μ := by
  rw [angularMomentum_def, massAvg_def, smul_inv_smul₀ hM.ne']

/-- Optimal rigid-body angular velocity vector $\boldsymbol{\omega} = \boldsymbol{\Theta}^{-1}
\mathbf{L} = M \boldsymbol{\Theta}^{-1} \overline{(\mathbf{x}-\bar{\mathbf{x}})\times
(\mathbf{v}-\bar{\mathbf{v}})}$. -/
noncomputable def optimalAngularVel (μ : Measure Vec3) (v : Vec3 → Vec3) : Vec3 :=
  (inertiaTensor μ)⁻¹ *ᵥ angularMomentum μ v

/-- Unfolding lemma for `optimalAngularVel`. -/
lemma optimalAngularVel_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    optimalAngularVel μ v = (inertiaTensor μ)⁻¹ *ᵥ angularMomentum μ v := rfl

/-- When `inertiaTensor μ` is invertible, `optimalAngularVel μ v` satisfies the Euler angular
momentum balance $\boldsymbol{\Theta} \boldsymbol{\omega} = \mathbf{L}$. -/
theorem inertiaTensor_mulVec_optimalAngularVel {μ : Measure Vec3}
    (hInv : IsUnit (inertiaTensor μ)) (v : Vec3 → Vec3) :
    inertiaTensor μ *ᵥ optimalAngularVel μ v = angularMomentum μ v := by
  rw [optimalAngularVel_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Uniqueness of solution to $\boldsymbol{\Theta}\boldsymbol{\omega} = \mathbf{L}$ when
`inertiaTensor μ` is invertible. -/
theorem eq_optimalAngularVel_of_inertiaTensor_mulVec_eq {μ : Measure Vec3}
    (hInv : IsUnit (inertiaTensor μ)) {v : Vec3 → Vec3} {ω : Vec3}
    (hω : inertiaTensor μ *ᵥ ω = angularMomentum μ v) :
    ω = optimalAngularVel μ v := by
  rw [optimalAngularVel_def, ← hω, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Closest rigid-body velocity field $\mathbf{v}_{RB}(\mathbf{x}) = \bar{\mathbf{v}} +
\boldsymbol{\omega} \times (\mathbf{x} - \bar{\mathbf{x}})$. -/
noncomputable def optimalRigidBodyVel (μ : Measure Vec3) (v : Vec3 → Vec3) : Vec3 → Vec3 :=
  rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVel μ v)

/-- Unfolding lemma for `optimalRigidBodyVel`. -/
lemma optimalRigidBodyVel_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    optimalRigidBodyVel μ v =
      rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVel μ v) := rfl

@[simp]
lemma optimalRigidBodyVel_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    optimalRigidBodyVel μ v x =
      meanVel μ v + optimalAngularVel μ v ⨯₃ (x - centerOfMass μ) := rfl

/-- Objective deformation velocity component
$\mathbf{v}_d(\mathbf{x}) = \mathbf{v}(\mathbf{x}) - \mathbf{v}_{RB}(\mathbf{x})$. -/
noncomputable def deformationVel (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  v x - optimalRigidBodyVel μ v x

/-- Unfolding lemma for `deformationVel`. -/
lemma deformationVel_def (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationVel μ v x = v x - optimalRigidBodyVel μ v x := rfl

@[simp]
lemma deformationVel_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationVel μ v x =
      v x - meanVel μ v - optimalAngularVel μ v ⨯₃ (x - centerOfMass μ) := by
  simp [deformationVel, sub_sub]

/-- Additive decomposition $\mathbf{v} = \mathbf{v}_{RB} + \mathbf{v}_d$. -/
theorem optimalRigidBodyVel_add_deformationVel (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    optimalRigidBodyVel μ v x + deformationVel μ v x = v x := by
  simp [deformationVel]

end Papers.arxiv_2212_06617
