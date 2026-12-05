module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Mixture Theory for Porous Media Flow

Formalization of Section 2 (*Continuum theory*, Eqs. 1–11, lines 144–243) of Nicholas J. Derr and
Chris H. Rycroft, *"A projection method for porous media flow"*, `arXiv:2206.14379v1`, proven
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Spatial differential operators**: `spatialGrad`, `spatialDiv`, and `tensorDiv` on
  `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`, with linearity, divergence product
  rule (`spatialDiv_smul`), and isotropic pressure divergence (`tensorDiv_neg_smul_one`).
- **Microscale-to-macroscale phase averaging (Eqs. 1–2)**: `phaseAverage`,
  `phaseVolumeFraction`, `apparentDensity`, `apparentMomentum`, `apparentStress`,
  `intrinsicDensity`, `intrinsicStress`, `fluidVolumeFraction`,
  `phaseVolumeFraction_add_eq_one`, and `intrinsicDensity_eq_of_const_microDensity`.
- **Mass conservation and biphasic incompressibility (Section 2.1, Eqs. 3–6)**:
  `IsPhaseMassBalance`, `IsPhaseVolumeFractionBalance`,
  `phaseMassBalance_iff_volumeFractionBalance`, `IsCoupledVolumeFractionIncompressibility`,
  `phaseVolumeFractionBalance_iff_coupled_general`, `phaseVolumeFractionBalance_iff_coupled`,
  and `incompressibility_of_zero_sources`.
- **Momentum balance, Carman–Kozeny drag, effective stress, and Darcy law (Eqs. 7–11)**:
  `carmanKozenyDrag`, `carmanKozenyDrag_nonneg`, `carmanKozenyDrag_pos`, `interphaseForce`,
  `interphaseForce_add_symm`, `effectiveStress`, `effectiveStress_eq_zero_iff`,
  `IsMomentumBalance`, `IsCreepingPoroelasticSystem`, `total_mechanical_equilibrium`,
  `volumetricFlux`, `fluidMomentum_iff_darcyFlux`, and `exists_creepingPoroelasticSystem_two`.

## Source correspondence

- `main_arxiv.tex`, Section 2 (*Continuum theory*, lines 144–243):
  - Line 149, Eq. 1: phase-averaging operator `⟨ψ⟩_α` (`phaseAverage`).
  - Lines 154–162, Eq. 2: macroscopic volume fraction `φ_α`, apparent density `ρ_α`, apparent
    momentum `ρ_α v_α`, apparent stress `τ_α`, intrinsic density `ρ̂_α = ρ_α / φ_α`, and
    intrinsic stress `τ̂_α = τ_α / φ_α`.
  - Line 169: biphasic partition `φ_f + φ_s = 1` with `φ = φ_s` and `φ_f = 1 - φ`
    (`fluidVolumeFraction`, `phaseVolumeFraction_add_eq_one`).
  - Lines 175–182, Eqs. 3–4 (`\eqref{eq:mass_conv_phase}`): phase mass balance and constant
    intrinsic density reduction (`phaseMassBalance_iff_volumeFractionBalance`).
  - Lines 187–191, Eqs. 5a–5b (`\eqref{eq:mass_incompr}`): coupled volume-fraction and
    mean-velocity divergence system (`phaseVolumeFractionBalance_iff_coupled`).
  - Line 197, Eq. 6: zero-source mean-velocity incompressibility
    (`incompressibility_of_zero_sources`).
  - Lines 203–216, Eqs. 7–8 (`\eqref{eq:mom_balance}`): phase momentum balance, interphase
    interaction force `f_{α←β}` with Newton's third law, Carman–Kozeny drag `Γ(φ)`, and
    effective stress decomposition `σ_α = τ_α + p I`.
  - Lines 222–241, Eqs. 9a–9d, 10, 11 (`\eqref{eq:gel}`): creeping poroelastic PDE system,
    total mechanical equilibrium, and Carman–Kozeny Darcy flux law.

## Formalization notes

- In Section 2.1 (Eq. 5a, line 187 of `arXiv:2206.14379v1`), the solid volume-fraction equation is
  written `∂_t φ + ∇ · (φ v_s) = s_{s←f} / ρ̂^s`, omitting the external solid source term
  `s_s / ρ̂^s` present in Eq. 4 (line 181) and retained in Eq. 5b (line 190). Both the general
  equivalence (`phaseVolumeFractionBalance_iff_coupled_general`) and the exact printed Eq. 5a–5b
  equivalence under `s_s = 0` (`phaseVolumeFractionBalance_iff_coupled`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2206_14379

open MeasureTheory
open scoped Matrix.Norms.Frobenius

/-! ### 1. Spatial Differential Operators on Euclidean Space -/

section SpatialOperators

/-- Spatial gradient `∇f(x) ∈ EuclideanSpace ℝ (Fin d)` of `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def spatialGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun i ↦ fderiv ℝ f x (EuclideanSpace.single i 1))

theorem spatialGrad_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f x = (EuclideanSpace.equiv (Fin d) ℝ).symm
      (fun i ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) := rfl

@[simp, grind =]
theorem spatialGrad_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spatialGrad f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem spatialGrad_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (f + g) x = spatialGrad f x + spatialGrad g x := by
  ext i; simp [spatialGrad_apply, fderiv_add hf hg]

theorem spatialGrad_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (f - g) x = spatialGrad f x - spatialGrad g x := by
  ext i; simp [spatialGrad_apply, fderiv_sub hf hg]

theorem spatialGrad_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : spatialGrad (-f) x = -spatialGrad f x := by
  ext i; simp [spatialGrad_apply, fderiv_neg]

theorem spatialGrad_const_smul {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    spatialGrad (fun y ↦ c * f y) x = c • spatialGrad f x := by
  ext i
  have h1 : (fun y ↦ c * f y) = c • f := rfl
  simp [spatialGrad_apply, h1, fderiv_const_smul hf]

theorem spatialGrad_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [spatialGrad_apply]

/-- Spatial divergence `∇ · u(x) = ∑ i, ∂_i u_i(x)` of a vector field
`u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialDiv {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single i 1)

theorem spatialDiv_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ i : Fin d, fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single i 1) := rfl

private lemma differentiableAt_coord {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

theorem spatialDiv_add {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  simp only [spatialDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (fun y ↦ (u y + v y) i) = (fun y ↦ u y i) + (fun y ↦ v y i) := rfl
  rw [hsum, fderiv_add (differentiableAt_coord hu i) (differentiableAt_coord hv i), add_apply]

theorem spatialDiv_sub {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y - v y) x = spatialDiv u x - spatialDiv v x := by
  simp only [spatialDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (fun y ↦ (u y - v y) i) = (fun y ↦ u y i) - (fun y ↦ v y i) := rfl
  rw [hsub, fderiv_sub (differentiableAt_coord hu i) (differentiableAt_coord hv i), sub_apply]

theorem spatialDiv_const_smul {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ c • u y) x = c * spatialDiv u x := by
  simp only [spatialDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsm : (fun y ↦ (c • u y) i) = c • (fun y ↦ u y i) := rfl
  rw [hsm, fderiv_const_smul (differentiableAt_coord hu i), smul_apply, smul_eq_mul]

theorem spatialDiv_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : spatialDiv (fun _ ↦ c) x = 0 := by
  simp [spatialDiv_def]

/-- Product rule for spatial divergence: `∇ · (φ u)(x) = φ(x) (∇ · u(x)) + ∑ i, ∂_i φ(x) u_i(x)`. -/
theorem spatialDiv_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ φ y • u y) x =
      φ x * spatialDiv u x + ∑ i : Fin d, spatialGrad φ x i * u x i := by
  simp only [spatialDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (fun y ↦ (φ y • u y) i) = φ * (fun y ↦ u y i) := rfl
  rw [hmul, fderiv_mul hφ (differentiableAt_coord hu i), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, spatialGrad_apply]
  ring

/-- Row-wise spatial divergence `(∇ · T)_i(x) = ∑ j, ∂_j T_{ij}(x)` of a second-order tensor
field `T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def tensorDiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1))

theorem tensorDiv_def {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDiv T x = (EuclideanSpace.equiv (Fin d) ℝ).symm
      (fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1)) := rfl

@[simp, grind =]
theorem tensorDiv_apply {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tensorDiv T x i = ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := rfl

private lemma differentiableAt_matrix_entry {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hT : DifferentiableAt ℝ T x) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ T y i j) x :=
  differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j

theorem tensorDiv_add {d : ℕ}
    {S T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hS : DifferentiableAt ℝ S x) (hT : DifferentiableAt ℝ T x) :
    tensorDiv (fun y ↦ S y + T y) x = tensorDiv S x + tensorDiv T x := by
  ext i
  simp only [tensorDiv_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (fun y ↦ (S y + T y) i j) = (fun y ↦ S y i j) + (fun y ↦ T y i j) := rfl
  rw [hsum, fderiv_add (differentiableAt_matrix_entry hS i j)
    (differentiableAt_matrix_entry hT i j), add_apply]

/-- Divergence of an isotropic pressure stress tensor `-p I` equals `-∇p` (Section 2,
lines 215–236): `∇ · (-p I) = -∇p`. -/
theorem tensorDiv_neg_smul_one {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDiv (fun y ↦ -(p y • (1 : Matrix (Fin d) (Fin d) ℝ))) x = -spatialGrad p x := by
  ext i
  simp only [tensorDiv_apply, PiLp.neg_apply, spatialGrad_apply]
  have hdiag : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (-(p y • (1 : Matrix (Fin d) (Fin d) ℝ))) i j) x
        (EuclideanSpace.single j 1) =
      if i = j then -fderiv ℝ p x (EuclideanSpace.single i 1) else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      have hfn : (fun y ↦ (-(p y • (1 : Matrix (Fin d) (Fin d) ℝ))) i i) = -p := by ext y; simp
      rw [hfn, fderiv_neg, neg_apply]; simp
    · have hfn : (fun y ↦ (-(p y • (1 : Matrix (Fin d) (Fin d) ℝ))) i j) = 0 := by
        ext y; simp [hij]
      rw [hfn]; simp [hij]
  simp_rw [hdiag]; simp

end SpatialOperators

/-! ### 2. Microscale-to-Macroscale Phase Averaging (Eqs. 1–2, lines 149–169) -/

section PhaseAveraging

/-- Microscale-to-macroscale phase-averaging operator (Eq. 1, line 149):
`⟨ψ⟩_α(x) = ∫ x_μ, (K(x_μ - x) * I_α(x_μ)) • ψ_μ(x_μ)`. -/
noncomputable def phaseAverage {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψμ : EuclideanSpace ℝ (Fin d) → V) (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : V :=
  ∫ xμ, (K (xμ - x) * Iα xμ) • ψμ xμ

theorem phaseAverage_def {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψμ : EuclideanSpace ℝ (Fin d) → V) (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phaseAverage ψμ K Iα x = ∫ xμ, (K (xμ - x) * Iα xμ) • ψμ xμ := rfl

theorem phaseAverage_add {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → V}
    {K Iα : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : Integrable (fun xμ ↦ (K (xμ - x) * Iα xμ) • ψ₁ xμ))
    (h₂ : Integrable (fun xμ ↦ (K (xμ - x) * Iα xμ) • ψ₂ xμ)) :
    phaseAverage (fun xμ ↦ ψ₁ xμ + ψ₂ xμ) K Iα x =
      phaseAverage ψ₁ K Iα x + phaseAverage ψ₂ K Iα x := by
  simp only [phaseAverage_def, smul_add]; exact integral_add h₁ h₂

/-- Phase volume fraction `φ_α = ⟨1⟩_α` (Eq. 2, line 154). -/
noncomputable def phaseVolumeFraction {d : ℕ}
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phaseAverage (fun _ ↦ (1 : ℝ)) K Iα x

theorem phaseVolumeFraction_def {d : ℕ}
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phaseVolumeFraction K Iα x = ∫ xμ, K (xμ - x) * Iα xμ := by
  simp [phaseVolumeFraction, phaseAverage_def]

theorem phaseVolumeFraction_nonneg {d : ℕ}
    {K Iα : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ y, 0 ≤ K y) (hI : ∀ xμ, 0 ≤ Iα xμ) :
    0 ≤ phaseVolumeFraction K Iα x := by
  rw [phaseVolumeFraction_def]
  exact integral_nonneg fun xμ ↦ mul_nonneg (hK (xμ - x)) (hI xμ)

/-- Apparent density `ρ_α = ⟨ρ_μ⟩_α` (Eq. 2, line 155). -/
noncomputable def apparentDensity {d : ℕ}
    (ρμ K Iα : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phaseAverage ρμ K Iα x

theorem apparentDensity_def {d : ℕ}
    (ρμ K Iα : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    apparentDensity ρμ K Iα x = ∫ xμ, (K (xμ - x) * Iα xμ) * ρμ xμ := by
  simp [apparentDensity, phaseAverage_def]

/-- Apparent momentum density `ρ_α v_α = ⟨ρ_μ v_μ⟩_α` (Eq. 2, line 156). -/
noncomputable def apparentMomentum {d : ℕ}
    (ρμ : EuclideanSpace ℝ (Fin d) → ℝ)
    (vμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phaseAverage (fun xμ ↦ ρμ xμ • vμ xμ) K Iα x

theorem apparentMomentum_def {d : ℕ}
    (ρμ : EuclideanSpace ℝ (Fin d) → ℝ)
    (vμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    apparentMomentum ρμ vμ K Iα x = ∫ xμ, (K (xμ - x) * Iα xμ) • (ρμ xμ • vμ xμ) := rfl

/-- Apparent Cauchy stress tensor `τ_α = ⟨τ_μ⟩_α` (Eq. 2, line 157). -/
noncomputable def apparentStress {d : ℕ}
    (τμ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  phaseAverage τμ K Iα x

theorem apparentStress_def {d : ℕ}
    (τμ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (K Iα : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    apparentStress τμ K Iα x = ∫ xμ, (K (xμ - x) * Iα xμ) • τμ xμ := rfl

/-- Intrinsic phase density `ρ̂_α = ρ_α / φ_α` (line 159). -/
noncomputable def intrinsicDensity (ρα φα : ℝ) : ℝ := ρα / φα

theorem intrinsicDensity_def (ρα φα : ℝ) : intrinsicDensity ρα φα = ρα / φα := rfl

theorem intrinsicDensity_mul_volumeFraction {ρα φα : ℝ} (hφ : φα ≠ 0) :
    intrinsicDensity ρα φα * φα = ρα := div_mul_cancel₀ ρα hφ

/-- When the microscale density equals a constant `ρ₀` on phase `α` and `φ_α(x) ≠ 0`, the
intrinsic density equals `ρ₀`. -/
theorem intrinsicDensity_eq_of_const_microDensity {d : ℕ}
    {ρμ K Iα : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ρ₀ : ℝ}
    (hconst : ∀ xμ, Iα xμ * ρμ xμ = Iα xμ * ρ₀)
    (hφ : phaseVolumeFraction K Iα x ≠ 0) :
    intrinsicDensity (apparentDensity ρμ K Iα x) (phaseVolumeFraction K Iα x) = ρ₀ := by
  have happ : apparentDensity ρμ K Iα x = ρ₀ * phaseVolumeFraction K Iα x := by
    rw [apparentDensity_def, phaseVolumeFraction_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xμ ↦ ?_)
    calc
      K (xμ - x) * Iα xμ * ρμ xμ = K (xμ - x) * (Iα xμ * ρμ xμ) := by ring
      _ = K (xμ - x) * (Iα xμ * ρ₀) := by rw [hconst]
      _ = ρ₀ * (K (xμ - x) * Iα xμ) := by ring
  rw [intrinsicDensity_def, happ, mul_div_cancel_right₀ _ hφ]

/-- Intrinsic phase Cauchy stress tensor `τ̂_α = τ_α / φ_α = φ_α⁻¹ • τ_α` (line 162). -/
noncomputable def intrinsicStress {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) (φα : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := φα⁻¹ • τα

theorem intrinsicStress_def {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) (φα : ℝ) :
    intrinsicStress τα φα = φα⁻¹ • τα := rfl

@[simp, grind =]
theorem intrinsicStress_apply {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) (φα : ℝ) (i j : Fin d) :
    intrinsicStress τα φα i j = τα i j / φα := by
  simp [intrinsicStress_def, div_eq_inv_mul]

theorem intrinsicStress_smul_volumeFraction {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) {φα : ℝ}
    (hφ : φα ≠ 0) : φα • intrinsicStress τα φα = τα := by
  rw [intrinsicStress_def, smul_smul, mul_inv_cancel₀ hφ, one_smul]

/-- Fluid volume fraction `φ_f = 1 - φ` in a biphasic mixture with solid volume fraction
`φ = φ_s` (line 169). -/
def fluidVolumeFraction (φ : ℝ) : ℝ := 1 - φ

theorem fluidVolumeFraction_def (φ : ℝ) : fluidVolumeFraction φ = 1 - φ := rfl

theorem volumeFraction_add_fluidVolumeFraction (φ : ℝ) : φ + fluidVolumeFraction φ = 1 := by
  simp [fluidVolumeFraction_def]

/-- Biphasic volume-fraction partition (line 169): if `I_s + I_f = 1` everywhere and the kernel
`K` is normalized (`∫ x_μ, K(x_μ - x) = 1`), then `⟨1⟩_s(x) + ⟨1⟩_f(x) = 1`. -/
theorem phaseVolumeFraction_add_eq_one {d : ℕ}
    {K Is If : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpart : ∀ xμ, Is xμ + If xμ = 1)
    (hK_norm : ∫ xμ, K (xμ - x) = 1)
    (hIs_int : Integrable (fun xμ ↦ K (xμ - x) * Is xμ))
    (hIf_int : Integrable (fun xμ ↦ K (xμ - x) * If xμ)) :
    phaseVolumeFraction K Is x + phaseVolumeFraction K If x = 1 := by
  rw [phaseVolumeFraction_def, phaseVolumeFraction_def, ← integral_add hIs_int hIf_int]
  have hsum : (fun xμ ↦ K (xμ - x) * Is xμ + K (xμ - x) * If xμ) = fun xμ ↦ K (xμ - x) := by
    ext xμ
    calc
      K (xμ - x) * Is xμ + K (xμ - x) * If xμ = K (xμ - x) * (Is xμ + If xμ) := by ring
      _ = K (xμ - x) := by rw [hpart, mul_one]
  rw [hsum, hK_norm]

theorem phaseVolumeFraction_fluid_eq {d : ℕ}
    {K Is If : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpart : ∀ xμ, Is xμ + If xμ = 1) (hK_norm : ∫ xμ, K (xμ - x) = 1)
    (hIs_int : Integrable (fun xμ ↦ K (xμ - x) * Is xμ))
    (hIf_int : Integrable (fun xμ ↦ K (xμ - x) * If xμ)) :
    phaseVolumeFraction K If x = fluidVolumeFraction (phaseVolumeFraction K Is x) := by
  have h := phaseVolumeFraction_add_eq_one hpart hK_norm hIs_int hIf_int
  rw [fluidVolumeFraction_def]; linarith

theorem phaseVolumeFraction_le_one {d : ℕ}
    {K Is If : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ y, 0 ≤ K y) (hIf : ∀ xμ, 0 ≤ If xμ)
    (hpart : ∀ xμ, Is xμ + If xμ = 1) (hK_norm : ∫ xμ, K (xμ - x) = 1)
    (hIs_int : Integrable (fun xμ ↦ K (xμ - x) * Is xμ))
    (hIf_int : Integrable (fun xμ ↦ K (xμ - x) * If xμ)) :
    phaseVolumeFraction K Is x ≤ 1 := by
  have h1 := phaseVolumeFraction_add_eq_one hpart hK_norm hIs_int hIf_int
  have h2 := phaseVolumeFraction_nonneg (x := x) hK hIf
  linarith

end PhaseAveraging

/-! ### 3. Conservation of Mass and Biphasic Incompressibility (Section 2.1, Eqs. 3–6) -/

section MassConservation

/-- Phase conservation of mass (Eq. 3, line 175):
`∂_t ρ_α + ∇ · (ρ_α v_α) = s_{α←β} + s_α`. -/
noncomputable def IsPhaseMassBalance {d : ℕ}
    (ρα : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vα : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (s_ab s_a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  deriv (ρα x) t + spatialDiv (fun y ↦ ρα y t • vα y t) x = s_ab x t + s_a x t

/-- Volume-fraction conservation equation for an incompressible constituent with constant
intrinsic density `ρ̂_α` (Eq. 4, line 181):
`∂_t φ_α + ∇ · (φ_α v_α) = (s_{α←β} + s_α) / ρ̂_α`. -/
noncomputable def IsPhaseVolumeFractionBalance {d : ℕ}
    (φα : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vα : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (s_ab s_a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρhat : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  deriv (φα x) t + spatialDiv (fun y ↦ φα y t • vα y t) x = (s_ab x t + s_a x t) / ρhat

/-- Equivalence between phase mass conservation (Eq. 3) and volume-fraction conservation (Eq. 4)
when the intrinsic density `ρ̂_α > 0` is constant and `ρ_α = ρ̂_α φ_α` (lines 175–182). -/
theorem phaseMassBalance_iff_volumeFractionBalance {d : ℕ}
    {φα : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vα : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {s_ab s_a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρhat : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hρhat : 0 < ρhat) (hφ_t : DifferentiableAt ℝ (φα x) t)
    (hflux_x : DifferentiableAt ℝ (fun y ↦ φα y t • vα y t) x) :
    IsPhaseMassBalance (fun y s ↦ ρhat * φα y s) vα s_ab s_a x t ↔
      IsPhaseVolumeFractionBalance φα vα s_ab s_a ρhat x t := by
  have ht : deriv (fun s ↦ ρhat * φα x s) t = ρhat * deriv (φα x) t :=
    (deriv_const_smul ρhat hφ_t).trans (smul_eq_mul _ _)
  have hx : spatialDiv (fun y ↦ (ρhat * φα y t) • vα y t) x =
      ρhat * spatialDiv (fun y ↦ φα y t • vα y t) x := by
    have hfn : (fun y ↦ (ρhat * φα y t) • vα y t) = fun y ↦ ρhat • (φα y t • vα y t) := by
      ext y; rw [mul_smul]
    rw [hfn, spatialDiv_const_smul ρhat hflux_x]
  simp only [IsPhaseMassBalance, IsPhaseVolumeFractionBalance, ht, hx]
  rw [← mul_add, eq_div_iff hρhat.ne', mul_comm]

/-- Coupled solid volume-fraction conservation and mean-velocity divergence constraint
(Eqs. 5a–5b, lines 187–191). -/
noncomputable def IsCoupledVolumeFractionIncompressibility {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (s_sf s_s s_f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρhat_s ρhat_f : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  (deriv (φ x) t + spatialDiv (fun y ↦ φ y t • vs y t) x = s_sf x t / ρhat_s) ∧
  (spatialDiv (fun y ↦ φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) x =
    (1 / ρhat_s - 1 / ρhat_f) * s_sf x t + s_s x t / ρhat_s + s_f x t / ρhat_f)

/-- General equivalence between the pair of phase volume-fraction conservation laws (Eq. 4 for
`s` and `f`, with `φ_s = φ`, `φ_f = 1 - φ`, `s_{f←s} = -s_{s←f}`) and the coupled system with
general source `s_s` (lines 181–191). -/
theorem phaseVolumeFractionBalance_iff_coupled_general {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {s_sf s_s s_f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρhat_s ρhat_f : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hφ_t : DifferentiableAt ℝ (φ x) t)
    (hflux_s : DifferentiableAt ℝ (fun y ↦ φ y t • vs y t) x)
    (hflux_f : DifferentiableAt ℝ (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x) :
    (IsPhaseVolumeFractionBalance φ vs s_sf s_s ρhat_s x t ∧
      IsPhaseVolumeFractionBalance (fun y s ↦ fluidVolumeFraction (φ y s)) vf
        (fun y s ↦ -s_sf y s) s_f ρhat_f x t) ↔
    ((deriv (φ x) t + spatialDiv (fun y ↦ φ y t • vs y t) x =
        (s_sf x t + s_s x t) / ρhat_s) ∧
      (spatialDiv (fun y ↦ φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) x =
        (1 / ρhat_s - 1 / ρhat_f) * s_sf x t + s_s x t / ρhat_s + s_f x t / ρhat_f)) := by
  have ht_f : deriv (fun s ↦ fluidVolumeFraction (φ x s)) t = -deriv (φ x) t := by
    have hfn : (fun s ↦ fluidVolumeFraction (φ x s)) = (fun _ ↦ (1 : ℝ)) - φ x := by
      ext s; simp [fluidVolumeFraction_def]
    rw [hfn, deriv_sub (differentiableAt_const (1 : ℝ)) hφ_t, deriv_const, zero_sub]
  have hdiv_sum :
      spatialDiv (fun y ↦ φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) x =
        spatialDiv (fun y ↦ φ y t • vs y t) x +
          spatialDiv (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x :=
    spatialDiv_add hflux_s hflux_f
  have hrhs : (s_sf x t + s_s x t) / ρhat_s + (-s_sf x t + s_f x t) / ρhat_f =
      (1 / ρhat_s - 1 / ρhat_f) * s_sf x t + s_s x t / ρhat_s + s_f x t / ρhat_f := by ring
  simp only [IsPhaseVolumeFractionBalance, ht_f, hdiv_sum]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, ?_⟩
    calc
      spatialDiv (fun y ↦ φ y t • vs y t) x +
          spatialDiv (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x =
        (deriv (φ x) t + spatialDiv (fun y ↦ φ y t • vs y t) x) +
          (-deriv (φ x) t + spatialDiv (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x) := by ring
      _ = (s_sf x t + s_s x t) / ρhat_s + (-s_sf x t + s_f x t) / ρhat_f := by rw [hs, hf]
      _ = (1 / ρhat_s - 1 / ρhat_f) * s_sf x t + s_s x t / ρhat_s + s_f x t / ρhat_f := hrhs
  · rintro ⟨hs, hinc⟩
    refine ⟨hs, ?_⟩
    calc
      -deriv (φ x) t + spatialDiv (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x =
        (spatialDiv (fun y ↦ φ y t • vs y t) x +
          spatialDiv (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x) -
          (deriv (φ x) t + spatialDiv (fun y ↦ φ y t • vs y t) x) := by ring
      _ = ((1 / ρhat_s - 1 / ρhat_f) * s_sf x t + s_s x t / ρhat_s + s_f x t / ρhat_f) -
          (s_sf x t + s_s x t) / ρhat_s := by rw [hinc, hs]
      _ = (-s_sf x t + s_f x t) / ρhat_f := by linarith [hrhs]

/-- Equivalence theorem (Eqs. 5a–5b, lines 187–191): when `s_s(x, t) = 0`, the pair of phase
volume-fraction balance laws (Eq. 4 for `s` and `f`) is equivalent to Eqs. (5a)–(5b). -/
theorem phaseVolumeFractionBalance_iff_coupled {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {s_sf s_s s_f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρhat_s ρhat_f : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hs_s : s_s x t = 0) (hφ_t : DifferentiableAt ℝ (φ x) t)
    (hflux_s : DifferentiableAt ℝ (fun y ↦ φ y t • vs y t) x)
    (hflux_f : DifferentiableAt ℝ (fun y ↦ fluidVolumeFraction (φ y t) • vf y t) x) :
    (IsPhaseVolumeFractionBalance φ vs s_sf s_s ρhat_s x t ∧
      IsPhaseVolumeFractionBalance (fun y s ↦ fluidVolumeFraction (φ y s)) vf
        (fun y s ↦ -s_sf y s) s_f ρhat_f x t) ↔
      IsCoupledVolumeFractionIncompressibility φ vs vf s_sf s_s s_f ρhat_s ρhat_f x t := by
  rw [phaseVolumeFractionBalance_iff_coupled_general hφ_t hflux_s hflux_f]
  simp [IsCoupledVolumeFractionIncompressibility, hs_s]

/-- Zero-source specialization (Eq. 6, line 197): when `s_{s←f} = s_s = s_f = 0`, the mean
material velocity `φ v_s + (1 - φ) v_f` is divergence-free. -/
theorem incompressibility_of_zero_sources {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {s_sf s_s s_f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρhat_s ρhat_f : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hcoupled : IsCoupledVolumeFractionIncompressibility φ vs vf s_sf s_s s_f ρhat_s ρhat_f x t)
    (hsf : s_sf x t = 0) (hss : s_s x t = 0) (hsf' : s_f x t = 0) :
    spatialDiv (fun y ↦ φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) x = 0 := by
  have h := hcoupled.2; rw [hsf, hss, hsf'] at h; simpa using h

end MassConservation

/-! ### 4. Momentum Balance, Carman–Kozeny Drag, Effective Stress, and Darcy Law (Eqs. 7–11) -/

section MomentumAndDarcy

/-- Carman–Kozeny interphase drag coefficient `Γ(φ) = Γ₀ φ² / (1 - φ)` (line 213). -/
noncomputable def carmanKozenyDrag (Γ₀ φ : ℝ) : ℝ := Γ₀ * φ ^ 2 / (1 - φ)

theorem carmanKozenyDrag_def (Γ₀ φ : ℝ) :
    carmanKozenyDrag Γ₀ φ = Γ₀ * φ ^ 2 / (1 - φ) := rfl

@[simp]
theorem carmanKozenyDrag_zero (Γ₀ : ℝ) : carmanKozenyDrag Γ₀ 0 = 0 := by
  simp [carmanKozenyDrag_def]

theorem carmanKozenyDrag_nonneg {Γ₀ φ : ℝ} (hΓ₀ : 0 ≤ Γ₀) (hφ₁ : φ < 1) :
    0 ≤ carmanKozenyDrag Γ₀ φ := by
  rw [carmanKozenyDrag_def]; have h1 : 0 < 1 - φ := sub_pos.mpr hφ₁; positivity

theorem carmanKozenyDrag_pos {Γ₀ φ : ℝ} (hΓ₀ : 0 < Γ₀) (hφ₀ : 0 < φ) (hφ₁ : φ < 1) :
    0 < carmanKozenyDrag Γ₀ φ := by
  rw [carmanKozenyDrag_def]; have h1 : 0 < 1 - φ := sub_pos.mpr hφ₁; positivity

/-- Interphase interaction force `f_{α←β} = p ∇φ_α + Γ(φ)(v_β - v_α)` (Eq. 8, line 210). -/
noncomputable def interphaseForce {d : ℕ} (p Γ₀ φ : ℝ)
    (gradPhiα vα vβ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  p • gradPhiα + carmanKozenyDrag Γ₀ φ • (vβ - vα)

theorem interphaseForce_def {d : ℕ} (p Γ₀ φ : ℝ)
    (gradPhiα vα vβ : EuclideanSpace ℝ (Fin d)) :
    interphaseForce p Γ₀ φ gradPhiα vα vβ =
      p • gradPhiα + carmanKozenyDrag Γ₀ φ • (vβ - vα) := rfl

/-- Newton's third law for interphase interaction forces (line 205 & Eq. 8):
`f_{s←f} + f_{f←s} = 0` whenever `∇φ_s + ∇φ_f = 0`. -/
theorem interphaseForce_add_symm {d : ℕ} (p Γ₀ φ : ℝ)
    {gradPhiS gradPhiF vs vf : EuclideanSpace ℝ (Fin d)}
    (hgrad : gradPhiS + gradPhiF = 0) :
    interphaseForce p Γ₀ φ gradPhiS vs vf + interphaseForce p Γ₀ φ gradPhiF vf vs = 0 := by
  simp only [interphaseForce_def]
  have h1 : p • gradPhiS + p • gradPhiF = 0 := by rw [← smul_add, hgrad, smul_zero]
  have h2 : carmanKozenyDrag Γ₀ φ • (vf - vs) + carmanKozenyDrag Γ₀ φ • (vs - vf) = 0 := by
    rw [← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
  calc
    (p • gradPhiS + carmanKozenyDrag Γ₀ φ • (vf - vs)) +
        (p • gradPhiF + carmanKozenyDrag Γ₀ φ • (vs - vf)) =
      (p • gradPhiS + p • gradPhiF) +
        (carmanKozenyDrag Γ₀ φ • (vf - vs) + carmanKozenyDrag Γ₀ φ • (vs - vf)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

/-- Effective stress decomposition `σ_α = τ_α + p I` (line 215). -/
def effectiveStress {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := τα + p • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem effectiveStress_def {d : ℕ} (τα : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    effectiveStress τα p = τα + p • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Vanishing fluid effective stress `σ_f = 0` is equivalent to `τ_f = -p I` (line 216). -/
theorem effectiveStress_eq_zero_iff {d : ℕ} (τf : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    effectiveStress τf p = 0 ↔ τf = -(p • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [effectiveStress_def, add_eq_zero_iff_eq_neg]

/-- Phase Cauchy momentum balance equation (Eq. 7, line 203):
`ρ_α (∂_t v_α + (v_α · ∇) v_α) = ∇ · τ_α + f_{α←β} + f_α`. -/
noncomputable def IsMomentumBalance {d : ℕ}
    (ρα : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vα : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (τα : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f_ab f_a : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  ρα x t • (deriv (vα x) t + fderiv ℝ (fun y ↦ vα y t) x (vα x t)) =
    tensorDiv (fun y ↦ τα y t) x + f_ab x t + f_a x t

/-- Creeping-flow poroelastic PDE system (Eqs. 9a–9d, lines 222–233):
- (9a) `∂_t φ + ∇ · (φ v_s) = 0`
- (9b) `∇ · σ_s - φ ∇p + Γ(φ)(v_f - v_s) = 0`
- (9c) `-(1 - φ) ∇p - Γ(φ)(v_f - v_s) = 0`
- (9d) `∇ · [φ v_s + (1 - φ) v_f] = 0`. -/
noncomputable def IsCreepingPoroelasticSystem {d : ℕ}
    (φ p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σs : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Γ₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  (deriv (φ x) t + spatialDiv (fun y ↦ φ y t • vs y t) x = 0) ∧
  (tensorDiv (fun y ↦ σs y t) x - φ x t • spatialGrad (fun y ↦ p y t) x +
    carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) = 0) ∧
  (-((1 - φ x t) • spatialGrad (fun y ↦ p y t) x) -
    carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) = 0) ∧
  (spatialDiv (fun y ↦ φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) x = 0)

/-- Total mechanical equilibrium theorem (Eq. 10, line 236): summing the solid and fluid
momentum balance equations yields `∇ · (-p I + σ_s) + f_s + f_f = 0`. -/
theorem total_mechanical_equilibrium {d : ℕ}
    {φ p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf fs ff : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σs : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Γ₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hσs : DifferentiableAt ℝ (fun y ↦ σs y t) x)
    (hmom_s : tensorDiv (fun y ↦ σs y t) x - φ x t • spatialGrad (fun y ↦ p y t) x +
      carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) + fs x t = 0)
    (hmom_f : -((1 - φ x t) • spatialGrad (fun y ↦ p y t) x) -
      carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) + ff x t = 0) :
    tensorDiv (fun y ↦ -(p y t • (1 : Matrix (Fin d) (Fin d) ℝ)) + σs y t) x +
      fs x t + ff x t = 0 := by
  have hp_neg : DifferentiableAt ℝ (fun y ↦ -(p y t • (1 : Matrix (Fin d) (Fin d) ℝ))) x :=
    (hp.smul_const (1 : Matrix (Fin d) (Fin d) ℝ)).neg
  rw [tensorDiv_add hp_neg hσs, tensorDiv_neg_smul_one]
  have hgrad_p : -spatialGrad (fun y ↦ p y t) x =
      -(φ x t • spatialGrad (fun y ↦ p y t) x) -
        (1 - φ x t) • spatialGrad (fun y ↦ p y t) x := by rw [sub_smul, one_smul]; abel
  calc
    -spatialGrad (fun y ↦ p y t) x + tensorDiv (fun y ↦ σs y t) x + fs x t + ff x t =
      (tensorDiv (fun y ↦ σs y t) x - φ x t • spatialGrad (fun y ↦ p y t) x +
          carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) + fs x t) +
        (-((1 - φ x t) • spatialGrad (fun y ↦ p y t) x) -
          carmanKozenyDrag Γ₀ (φ x t) • (vf x t - vs x t) + ff x t) := by rw [hgrad_p]; abel
    _ = 0 := by rw [hmom_s, hmom_f, add_zero]

/-- Corollary of total mechanical equilibrium (Eq. 10) for `IsCreepingPoroelasticSystem`
with zero external body forces: `∇ · (-p I + σ_s) = 0`. -/
theorem IsCreepingPoroelasticSystem.total_mechanical_equilibrium {d : ℕ}
    {φ p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σs : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Γ₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsys : IsCreepingPoroelasticSystem φ p vs vf σs Γ₀ x t)
    (hp : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hσs : DifferentiableAt ℝ (fun y ↦ σs y t) x) :
    tensorDiv (fun y ↦ -(p y t • (1 : Matrix (Fin d) (Fin d) ℝ)) + σs y t) x = 0 := by
  obtain ⟨_, hs, hf, _⟩ := hsys
  simpa using Papers.arxiv_2206_14379.total_mechanical_equilibrium
    (fs := fun _ _ ↦ 0) (ff := fun _ _ ↦ 0) hp hσs (by simpa using hs) (by simpa using hf)

/-- Volumetric fluid flux relative to the solid matrix `q = (1 - φ)(v_f - v_s)` (line 238). -/
def volumetricFlux {d : ℕ} (φ : ℝ) (vs vf : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 - φ) • (vf - vs)

theorem volumetricFlux_def {d : ℕ} (φ : ℝ) (vs vf : EuclideanSpace ℝ (Fin d)) :
    volumetricFlux φ vs vf = (1 - φ) • (vf - vs) := rfl

/-- Carman–Kozeny Darcy flux theorem (Eq. 11, line 240): for `Γ₀ ≠ 0` and `0 < φ < 1`, the
zero-body-force fluid momentum balance `-(1 - φ) ∇p - Γ(φ)(v_f - v_s) = 0` is equivalent to the
Darcy relation `q = -((1 - φ)³ / (Γ₀ φ²)) ∇p`. -/
theorem fluidMomentum_iff_darcyFlux {d : ℕ} {Γ₀ φ : ℝ}
    {gradP vs vf : EuclideanSpace ℝ (Fin d)}
    (hΓ₀ : Γ₀ ≠ 0) (hφ₀ : 0 < φ) (hφ₁ : φ < 1) :
    -((1 - φ) • gradP) - carmanKozenyDrag Γ₀ φ • (vf - vs) = 0 ↔
      volumetricFlux φ vs vf = -((1 - φ) ^ 3 / (Γ₀ * φ ^ 2)) • gradP := by
  have hφ_ne : φ ≠ 0 := hφ₀.ne'
  have h1φ_ne : 1 - φ ≠ 0 := (sub_pos.mpr hφ₁).ne'
  rw [carmanKozenyDrag_def, volumetricFlux_def]
  constructor
  · intro hmom
    have hdrag : (Γ₀ * φ ^ 2 / (1 - φ)) • (vf - vs) = -((1 - φ) • gradP) :=
      (sub_eq_zero.mp hmom).symm
    have hscale := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((1 - φ) ^ 2 / (Γ₀ * φ ^ 2)) • w) hdrag
    rw [smul_smul, smul_neg, smul_smul, ← neg_smul] at hscale
    have hc1 : ((1 - φ) ^ 2 / (Γ₀ * φ ^ 2)) * (Γ₀ * φ ^ 2 / (1 - φ)) = 1 - φ := by
      field_simp [hΓ₀, hφ_ne, h1φ_ne]
    have hc2 : ((1 - φ) ^ 2 / (Γ₀ * φ ^ 2)) * (1 - φ) = (1 - φ) ^ 3 / (Γ₀ * φ ^ 2) := by
      field_simp [hΓ₀, hφ_ne]
    rwa [hc1, hc2] at hscale
  · intro hdarcy
    have hscale := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((Γ₀ * φ ^ 2) / (1 - φ) ^ 2) • w) hdarcy
    rw [smul_smul, neg_smul, smul_neg, smul_smul] at hscale
    have hc1 : ((Γ₀ * φ ^ 2) / (1 - φ) ^ 2) * (1 - φ) = Γ₀ * φ ^ 2 / (1 - φ) := by
      field_simp [h1φ_ne]
    have hc2 : ((Γ₀ * φ ^ 2) / (1 - φ) ^ 2) * ((1 - φ) ^ 3 / (Γ₀ * φ ^ 2)) = 1 - φ := by
      field_simp [hΓ₀, hφ_ne, h1φ_ne]
    rw [hc1, hc2] at hscale
    rw [hscale, sub_neg_eq_add, neg_add_cancel]

/-- Corollary of `fluidMomentum_iff_darcyFlux`: any solution of `IsCreepingPoroelasticSystem`
with `Γ₀ ≠ 0` and `0 < φ(x, t) < 1` satisfies the Carman–Kozeny Darcy law (Eq. 11). -/
theorem IsCreepingPoroelasticSystem.darcyFlux {d : ℕ}
    {φ p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vs vf : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σs : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Γ₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hsys : IsCreepingPoroelasticSystem φ p vs vf σs Γ₀ x t)
    (hΓ₀ : Γ₀ ≠ 0) (hφ₀ : 0 < φ x t) (hφ₁ : φ x t < 1) :
    volumetricFlux (φ x t) (vs x t) (vf x t) =
      -((1 - φ x t) ^ 3 / (Γ₀ * φ x t ^ 2)) • spatialGrad (fun y ↦ p y t) x :=
  (fluidMomentum_iff_darcyFlux hΓ₀ hφ₀ hφ₁).mp hsys.2.2.1

end MomentumAndDarcy

/-! ### 5. Non-Vacuity Witness on a Concrete 2D Porous Flow -/

section NonVacuity

/-- Concrete 2D (`d = 2`) stationary porous-flow witness satisfying `IsCreepingPoroelasticSystem`
with `φ = 1/3 ∈ (0, 1)`, `Γ₀ = 1`, uniform linear pressure `p(x, t) = x₀`, `v_s = 0`,
`v_f = -4 e₀`, and `σ_s(x, t) = x₀ I`, demonstrating joint non-vacuity of Eqs. (9a–9d). -/
theorem exists_creepingPoroelasticSystem_two :
    ∃ (φ p : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (vs vf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (σs : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Γ₀ : ℝ),
      0 < Γ₀ ∧
      (∀ x t, 0 < φ x t ∧ φ x t < 1) ∧
      (∀ x t, volumetricFlux (φ x t) (vs x t) (vf x t) ≠ 0) ∧
      (∀ x t, IsCreepingPoroelasticSystem φ p vs vf σs Γ₀ x t) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1 / 3
  let p : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x 0
  let vs : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let vf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ (-4 : ℝ) • EuclideanSpace.single 0 1
  let σs : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x _ ↦ x 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨φ, p, vs, vf, σs, 1, zero_lt_one, fun _ _ ↦ by norm_num [φ], ?_, ?_⟩
  · intro _ _ hq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hq
    norm_num [volumetricFlux_def, φ, vs, vf, EuclideanSpace.single, PiLp.single_apply] at h0
  · intro x t
    let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    have hgrad_p : spatialGrad (fun y ↦ p y t) x = EuclideanSpace.single 0 1 := by
      ext i
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ p y t) = proj0 := rfl
      rw [spatialGrad_apply, hfn, proj0.fderiv]
      fin_cases i <;> simp [proj0, EuclideanSpace.single]
    have hdiv_σ : tensorDiv (fun y ↦ σs y t) x = EuclideanSpace.single 0 1 := by
      have h00 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ σs y t 0 0) = proj0 := by
        ext y; simp [σs, proj0]
      have h01 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ σs y t 0 1) = 0 := by ext y; simp [σs]
      have h10 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ σs y t 1 0) = 0 := by ext y; simp [σs]
      have h11 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ σs y t 1 1) = proj0 := by
        ext y; simp [σs, proj0]
      ext i; fin_cases i
      · simp only [tensorDiv_apply, Fin.sum_univ_two, Fin.isValue]
        change (fderiv ℝ (fun y ↦ σs y t 0 0) x) (EuclideanSpace.single 0 1) +
          (fderiv ℝ (fun y ↦ σs y t 0 1) x) (EuclideanSpace.single 1 1) = _
        rw [h00, h01, proj0.fderiv]; simp [proj0, EuclideanSpace.single]
      · simp only [tensorDiv_apply, Fin.sum_univ_two, Fin.isValue]
        change (fderiv ℝ (fun y ↦ σs y t 1 0) x) (EuclideanSpace.single 0 1) +
          (fderiv ℝ (fun y ↦ σs y t 1 1) x) (EuclideanSpace.single 1 1) = _
        rw [h10, h11, proj0.fderiv]; simp [proj0, EuclideanSpace.single]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y t • vs y t) = fun _ ↦ 0 := by
        ext y; simp [vs]
      rw [h2, spatialDiv_const]; simp [φ]
    · rw [hdiv_σ, hgrad_p]; ext i; fin_cases i <;>
        simp [Fin.isValue, φ, vs, vf, carmanKozenyDrag_def, EuclideanSpace.single]; norm_num
    · rw [hgrad_p]; ext i; fin_cases i <;>
        simp [Fin.isValue, φ, vs, vf, carmanKozenyDrag_def, EuclideanSpace.single]; norm_num
    · have htot : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          φ y t • vs y t + fluidVolumeFraction (φ y t) • vf y t) =
          fun _ ↦ fluidVolumeFraction (1 / 3 : ℝ) • ((-4 : ℝ) • EuclideanSpace.single 0 1) := by
        ext y; simp [φ, vs, vf]
      rw [htot, spatialDiv_const]

end NonVacuity

end Papers.arxiv_2206_14379
