module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Conservative and Godunov–Powell Ideal MHD

Formalization of the three-dimensional conservative and Godunov–Powell modified ideal
magnetohydrodynamics (MHD) governing equations from Chertock, Kurganov, Redle, and Wu
(`arXiv:2212.02682v1`) under
standard Lean axioms:

- Equation-of-state energy and pressure round-trips and positivity (`idealMHDEnergy3D`,
  `idealMHDPressure3D`).
- Momentum and energy flux vectors (`idealMHDMomFluxRow3D`, `idealMHDEnergyFlux3D`).
- Classical PDE solution predicates (`IsClassicalIdealMHD3D`, `IsClassicalGodunovPowellMHD3D`),
  their equivalence on divergence-free magnetic fields, exact preservation of
  $\nabla \cdot \bm b = 0$ under conservative 3D induction, the Godunov–Powell divergence-advection
  law, and non-degenerate positive and negative solution witnesses.

## Main declarations

- `idealMHDEnergy3D`, `idealMHDPressure3D`, `idealMHDPressure3D_idealMHDEnergy3D`,
  `idealMHDEnergy3D_idealMHDPressure3D`, `idealMHDEnergy3D_pos`.
- `idealMHDMomFluxRow3D`, `idealMHDEnergyFlux3D`, `IsClassicalIdealMHD3D`,
  `IsClassicalGodunovPowellMHD3D`, `isClassicalGodunovPowellMHD3D_iff_idealMHD3D_of_divFree`.
- `deriv_spatialDiv_eq_zero_of_induction3D`, `spatialDiv_eq_zero_of_induction3D`,
  `deriv_spatialDiv_add_div_advection_eq_zero_of_godunovPowell3D`.
- `exists_nontrivial_isClassicalIdealMHD3D`, `not_isClassicalIdealMHD3D_nonzero_pressure_grad`.

## Source correspondence

- `main.tex` lines 269–312 (`arXiv:2212.02682v1`): `\label{sec21}`, `\label{2.4}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE TauCeti.PDE
open scoped ContDiff Matrix RealInnerProductSpace

section IdealMHD3D

/-- Total energy $\mathcal{E} = \frac{p}{\gamma - 1} + \frac{\rho}{2} \|\bm u\|^2 +
\frac{1}{2} \|\bm b\|^2$ from the 3D ideal MHD equation of state. -/
def idealMHDEnergy3D (γ ρ p : ℝ) (u b : Vec3) : ℝ :=
  p / (γ - 1) + (ρ / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2

lemma idealMHDEnergy3D_def (γ ρ p : ℝ) (u b : Vec3) :
    idealMHDEnergy3D γ ρ p u b = p / (γ - 1) + (ρ / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 := rfl

/-- Gas pressure $p = (\gamma - 1)(\mathcal{E} - \frac{\rho}{2}\|\bm u\|^2 -
\frac{1}{2}\|\bm b\|^2)$ recovered from the 3D ideal MHD equation of state. -/
def idealMHDPressure3D (γ ρ E : ℝ) (u b : Vec3) : ℝ :=
  (γ - 1) * (E - (ρ / 2) * ‖u‖ ^ 2 - (1 / 2) * ‖b‖ ^ 2)

lemma idealMHDPressure3D_def (γ ρ E : ℝ) (u b : Vec3) :
    idealMHDPressure3D γ ρ E u b =
      (γ - 1) * (E - (ρ / 2) * ‖u‖ ^ 2 - (1 / 2) * ‖b‖ ^ 2) := rfl

@[simp, grind =]
lemma idealMHDPressure3D_idealMHDEnergy3D {γ : ℝ} (hγ : γ ≠ 1) (ρ p : ℝ) (u b : Vec3) :
    idealMHDPressure3D γ ρ (idealMHDEnergy3D γ ρ p u b) u b = p := by
  rw [idealMHDPressure3D_def, idealMHDEnergy3D_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]
  ring

@[simp, grind =]
lemma idealMHDEnergy3D_idealMHDPressure3D {γ : ℝ} (hγ : γ ≠ 1) (ρ E : ℝ) (u b : Vec3) :
    idealMHDEnergy3D γ ρ (idealMHDPressure3D γ ρ E u b) u b = E := by
  rw [idealMHDEnergy3D_def, idealMHDPressure3D_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]
  ring

/-- Positivity of the 3D ideal MHD total energy for $\gamma > 1$, $\rho \ge 0$, and $p > 0$. -/
theorem idealMHDEnergy3D_pos {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (u b : Vec3) : 0 < idealMHDEnergy3D γ ρ p u b := by
  rw [idealMHDEnergy3D_def]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h1 : 0 < p / (γ - 1) := div_pos hp hγ1
  have h2 : 0 ≤ (ρ / 2) * ‖u‖ ^ 2 := mul_nonneg (div_nonneg hρ (by norm_num)) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-- The $i$-th row of the 3D ideal MHD momentum flux tensor
$\rho \bm u \bm u^\top + \bigl(p + \frac{1}{2}\|\bm b\|^2\bigr)I - \bm b \bm b^\top$. -/
def idealMHDMomFluxRow3D (ρ p : ℝ) (u b : Vec3) (i : Fin 3) : Vec3 :=
  (ρ * u i) • u + (p + (1 / 2) * ‖b‖ ^ 2) • single i (1 : ℝ) - b i • b

lemma idealMHDMomFluxRow3D_def (ρ p : ℝ) (u b : Vec3) (i : Fin 3) :
    idealMHDMomFluxRow3D ρ p u b i =
      (ρ * u i) • u + (p + (1 / 2) * ‖b‖ ^ 2) • single i (1 : ℝ) - b i • b := rfl

@[simp, grind =]
lemma idealMHDMomFluxRow3D_apply (ρ p : ℝ) (u b : Vec3) (i j : Fin 3) :
    idealMHDMomFluxRow3D ρ p u b i j =
      ρ * u i * u j + (if j = i then p + (1 / 2) * ‖b‖ ^ 2 else 0) - b i * b j := by
  rw [idealMHDMomFluxRow3D_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsingle : (single i (1 : ℝ)) j = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp
  rw [hsingle]
  split_ifs <;> ring

/-- The 3D ideal MHD energy flux vector
$\bigl(\mathcal{E} + p + \frac{1}{2}\|\bm b\|^2\bigr)\bm u - \langle\bm u, \bm b\rangle \bm b$. -/
def idealMHDEnergyFlux3D (p E : ℝ) (u b : Vec3) : Vec3 :=
  (E + p + (1 / 2) * ‖b‖ ^ 2) • u - ⟪u, b⟫_ℝ • b

lemma idealMHDEnergyFlux3D_def (p E : ℝ) (u b : Vec3) :
    idealMHDEnergyFlux3D p E u b =
      (E + p + (1 / 2) * ‖b‖ ^ 2) • u - ⟪u, b⟫_ℝ • b := rfl

@[simp, grind =]
lemma idealMHDEnergyFlux3D_apply (p E : ℝ) (u b : Vec3) (i : Fin 3) :
    idealMHDEnergyFlux3D p E u b i =
      (E + p + (1 / 2) * ‖b‖ ^ 2) * u i - ⟪u, b⟫_ℝ * b i := by
  rw [idealMHDEnergyFlux3D_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Classical pointwise solution predicate for the 3D conservative ideal MHD system closed by
the EOS with $\gamma \ne 1$ and differentiable
space-time fields on `Spacetime3`. -/
def IsClassicalIdealMHD3D (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) : Prop :=
  γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
    Differentiable ℝ u ∧ Differentiable ℝ b ∧
    ∀ z : Spacetime3,
      E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
      deriv (fun s ↦ ρ (z.1, s)) z.2 +
        spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
      deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 + WithLp.toLp 2 (fun i ↦
        spatialDiv (fun y ↦ idealMHDMomFluxRow3D (ρ (y, z.2)) (p (y, z.2))
          (u (y, z.2)) (b (y, z.2)) i) z.1) = 0 ∧
      deriv (fun s ↦ b (z.1, s)) z.2 -
        vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 = 0 ∧
      deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
        (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 = 0

lemma isClassicalIdealMHD3D_def (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) :
    IsClassicalIdealMHD3D γ ρ p E u b =
      (γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
        Differentiable ℝ u ∧ Differentiable ℝ b ∧
        ∀ z : Spacetime3, E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
          deriv (fun s ↦ ρ (z.1, s)) z.2 + spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
          deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 +
            WithLp.toLp 2 (fun i ↦ spatialDiv (fun y ↦ idealMHDMomFluxRow3D
              (ρ (y, z.2)) (p (y, z.2)) (u (y, z.2)) (b (y, z.2)) i) z.1) = 0 ∧
          deriv (fun s ↦ b (z.1, s)) z.2 -
            vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 = 0 ∧
          deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
            (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 = 0) := rfl

@[simp, grind =]
lemma isClassicalIdealMHD3D_iff (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) :
    IsClassicalIdealMHD3D γ ρ p E u b ↔
      γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
        Differentiable ℝ u ∧ Differentiable ℝ b ∧
        ∀ z : Spacetime3, E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
          deriv (fun s ↦ ρ (z.1, s)) z.2 + spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
          deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 +
            WithLp.toLp 2 (fun i ↦ spatialDiv (fun y ↦ idealMHDMomFluxRow3D
              (ρ (y, z.2)) (p (y, z.2)) (u (y, z.2)) (b (y, z.2)) i) z.1) = 0 ∧
          deriv (fun s ↦ b (z.1, s)) z.2 -
            vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 = 0 ∧
          deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
            (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 = 0 := Iff.rfl

/-- Classical pointwise solution predicate for the 3D Godunov–Powell modified ideal MHD system
closed by the EOS with $\gamma \ne 1$ and differentiable
space-time fields on `Spacetime3`. -/
def IsClassicalGodunovPowellMHD3D (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) : Prop :=
  γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
    Differentiable ℝ u ∧ Differentiable ℝ b ∧ ∀ z : Spacetime3,
      E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
      deriv (fun s ↦ ρ (z.1, s)) z.2 + spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
      deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 + WithLp.toLp 2 (fun i ↦
        spatialDiv (fun y ↦ idealMHDMomFluxRow3D (ρ (y, z.2)) (p (y, z.2))
          (u (y, z.2)) (b (y, z.2)) i) z.1) = -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • b z) ∧
      deriv (fun s ↦ b (z.1, s)) z.2 -
        vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 =
        -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • u z) ∧
      deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
        (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 =
        -⟪u z, b z⟫_ℝ * spatialDiv (fun y ↦ b (y, z.2)) z.1

lemma isClassicalGodunovPowellMHD3D_def (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) :
    IsClassicalGodunovPowellMHD3D γ ρ p E u b =
      (γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
        Differentiable ℝ u ∧ Differentiable ℝ b ∧
        ∀ z : Spacetime3, E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
          deriv (fun s ↦ ρ (z.1, s)) z.2 + spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
          deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 +
            WithLp.toLp 2 (fun i ↦ spatialDiv (fun y ↦ idealMHDMomFluxRow3D
              (ρ (y, z.2)) (p (y, z.2)) (u (y, z.2)) (b (y, z.2)) i) z.1) =
            -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • b z) ∧
          deriv (fun s ↦ b (z.1, s)) z.2 -
            vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 =
            -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • u z) ∧
          deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
            (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 =
            -⟪u z, b z⟫_ℝ * spatialDiv (fun y ↦ b (y, z.2)) z.1) := rfl

@[simp, grind =]
lemma isClassicalGodunovPowellMHD3D_iff (γ : ℝ) (ρ p E : Spacetime3 → ℝ)
    (u b : Spacetime3 → Vec3) :
    IsClassicalGodunovPowellMHD3D γ ρ p E u b ↔
      γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ p ∧ Differentiable ℝ E ∧
        Differentiable ℝ u ∧ Differentiable ℝ b ∧
        ∀ z : Spacetime3, E z = idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z) ∧
          deriv (fun s ↦ ρ (z.1, s)) z.2 + spatialDiv (fun y ↦ ρ (y, z.2) • u (y, z.2)) z.1 = 0 ∧
          deriv (fun s ↦ ρ (z.1, s) • u (z.1, s)) z.2 +
            WithLp.toLp 2 (fun i ↦ spatialDiv (fun y ↦ idealMHDMomFluxRow3D
              (ρ (y, z.2)) (p (y, z.2)) (u (y, z.2)) (b (y, z.2)) i) z.1) =
            -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • b z) ∧
          deriv (fun s ↦ b (z.1, s)) z.2 -
            vecCurl (fun y ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) z.1 =
            -(spatialDiv (fun y ↦ b (y, z.2)) z.1 • u z) ∧
          deriv (fun s ↦ E (z.1, s)) z.2 + spatialDiv (fun y ↦ idealMHDEnergyFlux3D
            (p (y, z.2)) (E (y, z.2)) (u (y, z.2)) (b (y, z.2))) z.1 =
            -⟪u z, b z⟫_ℝ * spatialDiv (fun y ↦ b (y, z.2)) z.1 := Iff.rfl

/-- On divergence-free magnetic fields $\nabla \cdot \bm b = 0$, the 3D Godunov–Powell modified
system is equivalent to the conservative 3D ideal MHD system. -/
theorem isClassicalGodunovPowellMHD3D_iff_idealMHD3D_of_divFree
    {γ : ℝ} {ρ p E : Spacetime3 → ℝ} {u b : Spacetime3 → Vec3}
    (hdiv : ∀ z : Spacetime3, spatialDiv (fun x ↦ b (x, z.2)) z.1 = 0) :
    IsClassicalGodunovPowellMHD3D γ ρ p E u b ↔ IsClassicalIdealMHD3D γ ρ p E u b := by
  rw [isClassicalGodunovPowellMHD3D_def, isClassicalIdealMHD3D_def]
  constructor <;>
  · rintro ⟨hγ, hρ, hp, hE, hu, hb, h⟩
    refine ⟨hγ, hρ, hp, hE, hu, hb, fun z ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h z
    simp only [hdiv z, zero_smul, neg_zero, mul_zero] at h3 h4 h5 ⊢
    exact ⟨h1, h2, h3, h4, h5⟩

private lemma contDiff_crossProduct3D {n : WithTop ℕ∞} {f g : Vec3 → Vec3}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y ↦ crossProduct3D (f y) (g y)) := by
  have hfc : ∀ i : Fin 3, ContDiff ℝ n (fun y ↦ f y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hf
  have hgc : ∀ i : Fin 3, ContDiff ℝ n (fun y ↦ g y i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hg
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  fin_cases m
  · exact ((hfc 1).mul (hgc 2)).sub ((hfc 2).mul (hgc 1))
  · exact ((hfc 2).mul (hgc 0)).sub ((hfc 0).mul (hgc 2))
  · exact ((hfc 0).mul (hgc 1)).sub ((hfc 1).mul (hgc 0))

/-- For $C^2$ velocity and magnetic fields satisfying the conservative 3D induction equation
$\partial_t \bm b - \nabla \times (\bm u \times \bm b) = \bm 0$, the time derivative of
$\nabla \cdot \bm b$ vanishes identically. -/
theorem deriv_spatialDiv_eq_zero_of_induction3D {u b : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hb : ContDiff ℝ 2 b)
    (hind : ∀ x t, deriv (fun s ↦ b (x, s)) t -
      vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t))) x = 0)
    (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ spatialDiv (fun y ↦ b (y, s)) x) t = 0 := by
  rw [deriv_spatialDiv_eq_spatialDiv_deriv hb x t]
  have heq : (fun y ↦ deriv (fun s ↦ b (y, s)) t) =
      vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t))) :=
    funext fun y ↦ sub_eq_zero.mp (hind y t)
  rw [heq]
  have hslice_u : ContDiff ℝ 2 (fun y ↦ u (y, t)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hslice_b : ContDiff ℝ 2 (fun y ↦ b (y, t)) := hb.comp (contDiff_id.prodMk contDiff_const)
  exact spatialDiv_vecCurl_eq_zero (contDiff_crossProduct3D hslice_u hslice_b) x

/-- Preservation of $\nabla \cdot \bm b = 0$: if $C^2$ fields $\bm u, \bm b$
satisfy the conservative 3D induction equation everywhere and $\nabla \cdot \bm b(\cdot, 0) = 0$,
then $\nabla \cdot \bm b(\cdot, t) = 0$ for all $t \in \mathbb{R}$. -/
theorem spatialDiv_eq_zero_of_induction3D {u b : Spacetime3 → Vec3}
    (hu : ContDiff ℝ 2 u) (hb : ContDiff ℝ 2 b)
    (hind : ∀ x t, deriv (fun s ↦ b (x, s)) t -
      vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t))) x = 0)
    (hinit : ∀ x, spatialDiv (fun y ↦ b (y, 0)) x = 0) (t : ℝ) (x : Vec3) :
    spatialDiv (fun y ↦ b (y, t)) x = 0 := by
  have hdiff_div : Differentiable ℝ (fun s ↦ spatialDiv (fun y ↦ b (y, s)) x) := by
    have hsum : (fun s ↦ spatialDiv (fun y ↦ b (y, s)) x) = fun s ↦
        ∑ i : Fin 3, fderiv ℝ (fun z : Spacetime3 ↦ b z i) (x, s) (single i 1, 0) := by
      ext s
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbc : ContDiff ℝ 2 (fun z : Spacetime3 ↦ b z i) :=
        (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hb
      have hcomp := (hbc.differentiable (by norm_num) (x, s)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
      have hfn : (fun z : Spacetime3 ↦ b z i) ∘ (fun y : Vec3 ↦ (y, s)) =
          fun y : Vec3 ↦ b (y, s) i := rfl
      rw [hfn] at hcomp
      rw [hcomp.fderiv]
      rfl
    rw [hsum]
    refine Differentiable.fun_sum fun i _ ↦ ?_
    have hbc : ContDiff ℝ 2 (fun z : Spacetime3 ↦ b z i) :=
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hb
    have hd1 : Differentiable ℝ
        (fun z : Spacetime3 ↦ fderiv ℝ (fun w ↦ b w i) z (single i 1, 0)) :=
      ((hbc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero
    exact hd1.comp ((differentiable_const x).prodMk differentiable_id)
  have hconst := is_const_of_deriv_eq_zero hdiff_div
    (fun s ↦ deriv_spatialDiv_eq_zero_of_induction3D hu hb hind x s) t 0
  exact hconst.trans (hinit x)

/-- Godunov–Powell divergence-advection identity: for $C^2$ fields $\bm u, \bm b$ satisfying the
3D Godunov–Powell induction equation $\partial_t \bm b - \nabla \times (\bm u \times \bm b) =
-(\nabla \cdot \bm b)\bm u$, $\partial_t (\nabla \cdot \bm b) + \nabla \cdot ((\nabla \cdot
\bm b)\bm u) = 0$. -/
theorem deriv_spatialDiv_add_div_advection_eq_zero_of_godunovPowell3D
    {u b : Spacetime3 → Vec3} (hu : ContDiff ℝ 2 u) (hb : ContDiff ℝ 2 b)
    (hgp : ∀ x t, deriv (fun s ↦ b (x, s)) t -
      vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t))) x =
      -(spatialDiv (fun y ↦ b (y, t)) x • u (x, t)))
    (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ spatialDiv (fun y ↦ b (y, s)) x) t +
      spatialDiv (fun y ↦ spatialDiv (fun z ↦ b (z, t)) y • u (y, t)) x = 0 := by
  rw [deriv_spatialDiv_eq_spatialDiv_deriv hb x t]
  have heq : (fun y ↦ deriv (fun s ↦ b (y, s)) t) =
      vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t))) -
        fun y ↦ spatialDiv (fun z ↦ b (z, t)) y • u (y, t) := by
    ext y i
    have hy := congr_arg (fun v : Vec3 ↦ v i) (hgp y t)
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply]
      at hy ⊢
    linarith
  have hslice_u : ContDiff ℝ 2 (fun y ↦ u (y, t)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hslice_b : ContDiff ℝ 2 (fun y ↦ b (y, t)) := hb.comp (contDiff_id.prodMk contDiff_const)
  have hcurl_diff : DifferentiableAt ℝ
      (vecCurl (fun y ↦ crossProduct3D (u (y, t)) (b (y, t)))) x :=
    ((contDiff_crossProduct3D hslice_u hslice_b).vecCurl (m := 1) le_rfl).differentiable
      one_ne_zero x
  have hadv_diff : DifferentiableAt ℝ
      (fun y ↦ spatialDiv (fun z ↦ b (z, t)) y • u (y, t)) x :=
    ((hslice_b.spatialDiv (m := 1) le_rfl).smul (hslice_u.of_le (by norm_num))).differentiable
      one_ne_zero x
  rw [heq, spatialDiv_sub hcurl_diff hadv_diff,
    spatialDiv_vecCurl_eq_zero (contDiff_crossProduct3D hslice_u hslice_b) x, zero_sub,
    neg_add_cancel]

private lemma fderiv_comp_proj0_ne_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (y : Vec3) {i : Fin 3} (hi : i ≠ 0) :
    fderiv ℝ (fun w : Vec3 ↦ g (w 0)) y (single i 1) = 0 := by
  have hcomp : (fun w : Vec3 ↦ g (w 0)) = g ∘ ⇑(proj 0 : Vec3 →L[ℝ] ℝ) := rfl
  have hd := ((hg (y 0)).hasDerivAt.comp_hasFDerivAt y
    (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt).fderiv
  rw [hcomp, hd]
  simp [hi]

private lemma spatialDiv_single1_of_x0 {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : Vec3) :
    spatialDiv (fun y : Vec3 ↦ single (1 : Fin 3) (g (y 0))) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have hc0 : (fun y : Vec3 ↦ (single (1 : Fin 3) (g (y 0))) 0) = fun _ ↦ 0 := by
    ext y; simp
  have hc1 : (fun y : Vec3 ↦ (single (1 : Fin 3) (g (y 0))) 1) = fun y ↦ g (y 0) := by
    ext y; simp
  have hc2 : (fun y : Vec3 ↦ (single (1 : Fin 3) (g (y 0))) 2) = fun _ ↦ 0 := by
    ext y; simp
  rw [hc0, hc1, hc2]
  simp [fderiv_comp_proj0_ne_zero hg x (by decide : (1 : Fin 3) ≠ 0)]

/-- Non-vacuity witness for `IsClassicalIdealMHD3D`: a nonconstant, everywhere positive-density,
positive-pressure, divergence-free shear solution with nonzero velocity and magnetic fields for
any adiabatic index $\gamma > 1$. -/
theorem exists_nontrivial_isClassicalIdealMHD3D {γ : ℝ} (hγ : 1 < γ) :
    ∃ (ρ p E : Spacetime3 → ℝ) (u b : Spacetime3 → Vec3),
      IsClassicalIdealMHD3D γ ρ p E u b ∧
      (∀ z, 0 < ρ z ∧ 0 < p z) ∧
      u ≠ 0 ∧ b ≠ 0 ∧
      ∀ z : Spacetime3, spatialDiv (fun y ↦ b (y, z.2)) z.1 = 0 := by
  let ρ : Spacetime3 → ℝ := fun _ ↦ 1
  let u : Spacetime3 → Vec3 := fun z ↦ single (1 : Fin 3) (Real.sin (z.1 0))
  let b : Spacetime3 → Vec3 := fun z ↦ single (1 : Fin 3) (Real.cos (z.1 0))
  let p : Spacetime3 → ℝ := fun z ↦ 2 - (1 / 2) * (Real.cos (z.1 0)) ^ 2
  let E : Spacetime3 → ℝ := fun z ↦ idealMHDEnergy3D γ (ρ z) (p z) (u z) (b z)
  have hx0_d : Differentiable ℝ (fun y : Vec3 ↦ y 0) := (proj 0 : Vec3 →L[ℝ] ℝ).differentiable
  have hx0_st : Differentiable ℝ (fun z : Spacetime3 ↦ z.1 0) := hx0_d.comp differentiable_fst
  have hu_d : Differentiable ℝ u := by
    have hsmul : u = fun z : Spacetime3 ↦ Real.sin (z.1 0) • single (1 : Fin 3) (1 : ℝ) := by
      ext z i; fin_cases i <;> simp [u]
    rw [hsmul]
    exact (Real.differentiable_sin.comp hx0_st).smul_const _
  have hb_d : Differentiable ℝ b := by
    have hsmul : b = fun z : Spacetime3 ↦ Real.cos (z.1 0) • single (1 : Fin 3) (1 : ℝ) := by
      ext z i; fin_cases i <;> simp [b]
    rw [hsmul]
    exact (Real.differentiable_cos.comp hx0_st).smul_const _
  have hp_d : Differentiable ℝ p :=
    (differentiable_const _).sub ((differentiable_const _).mul
      ((Real.differentiable_cos.comp hx0_st).pow 2))
  have hE_d : Differentiable ℝ E := by
    have hE_eq : E = fun z ↦ p z / (γ - 1) + (ρ z / 2) * ⟪u z, u z⟫_ℝ +
        (1 / 2) * ⟪b z, b z⟫_ℝ := by
      ext z; simp only [E, idealMHDEnergy3D_def, real_inner_self_eq_norm_sq]
    rw [hE_eq]
    have h1 : Differentiable ℝ (fun z ↦ p z / (γ - 1)) := by
      simpa [div_eq_mul_inv] using hp_d.mul_const (γ - 1)⁻¹
    have h2 : Differentiable ℝ (fun z ↦ (ρ z / 2) * ⟪u z, u z⟫_ℝ) :=
      (differentiable_const (1 / 2 : ℝ)).fun_mul (hu_d.inner ℝ hu_d)
    have h3 : Differentiable ℝ (fun z ↦ (1 / 2 : ℝ) * ⟪b z, b z⟫_ℝ) :=
      (differentiable_const (1 / 2 : ℝ)).fun_mul (hb_d.inner ℝ hb_d)
    exact (h1.fun_add h2).fun_add h3
  refine ⟨ρ, p, E, u, b, ⟨hγ.ne', differentiable_const _, hp_d, hE_d, hu_d, hb_d, fun z ↦ ?_⟩,
    fun z ↦ ⟨zero_lt_one, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp only [ρ, deriv_const, one_smul, zero_add]
      exact spatialDiv_single1_of_x0 Real.differentiable_sin z.1
    · simp only [ρ, u, deriv_const, zero_add]
      ext i; rw [PiLp.zero_apply]
      have hrow_const : ∀ k : Fin 3, k ≠ 1 →
          (fun y : Vec3 ↦ idealMHDMomFluxRow3D 1 (p (y, z.2))
            (single 1 (Real.sin (y 0))) (single 1 (Real.cos (y 0))) k) =
            fun _ ↦ single k (2 : ℝ) := fun k hk ↦ by
        ext y j
        rw [idealMHDMomFluxRow3D_apply, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
        fin_cases k <;> fin_cases j <;> simp [p] at hk ⊢
      fin_cases i
      · exact (congr_arg (spatialDiv · z.1) (hrow_const 0 (by decide))).trans (spatialDiv_const _ _)
      · change spatialDiv (fun y ↦ idealMHDMomFluxRow3D 1 (p (y, z.2))
            (single 1 (Real.sin (y 0))) (single 1 (Real.cos (y 0))) 1) z.1 = 0
        let g : ℝ → ℝ := fun r ↦ Real.sin r ^ 2 + 2 - Real.cos r ^ 2
        have hg_d : Differentiable ℝ g :=
          ((Real.differentiable_sin.pow 2).add (differentiable_const _)).sub
            (Real.differentiable_cos.pow 2)
        have hrow1 : (fun y : Vec3 ↦ idealMHDMomFluxRow3D 1 (p (y, z.2))
              (single 1 (Real.sin (y 0))) (single 1 (Real.cos (y 0))) 1) =
            fun y ↦ single (1 : Fin 3) (g (y 0)) := by
          ext y j
          rw [idealMHDMomFluxRow3D_apply, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
          fin_cases j <;> simp [p, g]; ring
        rw [hrow1]
        exact spatialDiv_single1_of_x0 hg_d z.1
      · exact (congr_arg (spatialDiv · z.1) (hrow_const 2 (by decide))).trans (spatialDiv_const _ _)
    · have hcross : (fun y : Vec3 ↦ crossProduct3D (u (y, z.2)) (b (y, z.2))) = 0 := by
        ext y m; fin_cases m <;> simp [u, b]
      simp only [b, deriv_const, hcross, vecCurl_zero, sub_self]
    · let gE : ℝ → ℝ := fun r ↦
        (idealMHDEnergy3D γ 1 (2 - (1 / 2) * Real.cos r ^ 2)
          (single 1 (Real.sin r)) (single 1 (Real.cos r)) + 2) * Real.sin r -
          Real.sin r * Real.cos r * Real.cos r
      have hgE_eq : gE = fun r ↦ ((2 - (1 / 2) * Real.cos r ^ 2) / (γ - 1) +
          (1 / 2) * Real.sin r ^ 2 + (1 / 2) * Real.cos r ^ 2 + 2) * Real.sin r -
          Real.sin r * Real.cos r * Real.cos r := by
        ext r; simp only [gE, idealMHDEnergy3D_def, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
      have hgE_d : Differentiable ℝ gE := by
        rw [hgE_eq]
        have ha : Differentiable ℝ (fun r ↦ (2 - (1 / 2 : ℝ) * Real.cos r ^ 2) / (γ - 1)) := by
          simpa [div_eq_mul_inv] using ((differentiable_const _).sub
            ((differentiable_const _).mul (Real.differentiable_cos.pow 2))).mul_const (γ - 1)⁻¹
        exact ((((ha.add ((differentiable_const _).mul (Real.differentiable_sin.pow 2))).add
          ((differentiable_const _).mul (Real.differentiable_cos.pow 2))).add
          (differentiable_const _)).mul Real.differentiable_sin).sub
          ((Real.differentiable_sin.mul Real.differentiable_cos).mul Real.differentiable_cos)
      have hflux_eq : (fun y : Vec3 ↦ idealMHDEnergyFlux3D (p (y, z.2)) (E (y, z.2))
            (u (y, z.2)) (b (y, z.2))) = fun y ↦ single (1 : Fin 3) (gE (y 0)) := by
        ext y i
        rw [idealMHDEnergyFlux3D_apply]
        have hub : ⟪u (y, z.2), b (y, z.2)⟫_ℝ = Real.sin (y 0) * Real.cos (y 0) := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u, b, mul_comm]
        have hbn : ‖b (y, z.2)‖ ^ 2 = Real.cos (y 0) ^ 2 := by simp [b, PiLp.norm_single]
        have hun : ‖u (y, z.2)‖ ^ 2 = Real.sin (y 0) ^ 2 := by simp [u, PiLp.norm_single]
        rw [hub, hbn]
        fin_cases i
        · simp [u, b]
        · change (E (y, z.2) + p (y, z.2) + 1 / 2 * Real.cos (y 0) ^ 2) * u (y, z.2) 1 -
              Real.sin (y 0) * Real.cos (y 0) * b (y, z.2) 1 = single (1 : Fin 3) (gE (y 0)) 1
          have hs1 : (single (1 : Fin 3) (gE (y 0))) 1 = gE (y 0) := by simp
          have hu1 : u (y, z.2) 1 = Real.sin (y 0) := by simp [u]
          have hb1 : b (y, z.2) 1 = Real.cos (y 0) := by simp [b]
          rw [hs1, hu1, hb1]
          simp only [gE, E, ρ, p, idealMHDEnergy3D_def, hun, hbn, PiLp.norm_single,
            Real.norm_eq_abs, sq_abs]
          ring
        · simp [u, b]
      simp only [E, ρ, p, u, b, deriv_const, zero_add] at hflux_eq ⊢
      rw [hflux_eq]; exact spatialDiv_single1_of_x0 hgE_d z.1
  · have hcos : Real.cos (z.1 0) ^ 2 ≤ 1 := Real.cos_sq_le_one _; dsimp only [p]; linarith
  · intro hu0
    have hval := congr_arg (fun v : Vec3 ↦ v 1) (congr_fun hu0 (single 0 (Real.pi / 2), 0))
    simp [u] at hval
  · intro hb0
    have hval := congr_arg (fun v : Vec3 ↦ v 1) (congr_fun hb0 (0, 0))
    simp [b] at hval
  · intro z; exact spatialDiv_single1_of_x0 Real.differentiable_cos z.1

/-- Negative witness for `IsClassicalIdealMHD3D`: a static uniform-density, zero-velocity,
zero-magnetic-field configuration with nonconstant pressure $p(x, t) = 1 + x_0$ violates the
momentum balance even though $\rho = 1 > 0$, differentiability, and the EOS hold. -/
theorem not_isClassicalIdealMHD3D_nonzero_pressure_grad (γ : ℝ) :
    ¬ IsClassicalIdealMHD3D γ (fun _ ↦ 1) (fun z ↦ 1 + z.1 0)
      (fun z ↦ (1 + z.1 0) / (γ - 1)) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rintro ⟨_, _, _, _, _, _, h⟩
  have hmom := congr_arg (fun v : Vec3 ↦ v 0) (h (0, 0)).2.2.1
  simp only [smul_zero, deriv_const, zero_add, PiLp.zero_apply] at hmom
  have hrow0 : (fun y : Vec3 ↦ idealMHDMomFluxRow3D 1 (1 + y 0) 0 0 0) =
      fun y ↦ single (0 : Fin 3) (1 + y 0) := by
    ext y j; fin_cases j <;> simp
  rw [hrow0, spatialDiv_apply, Fin.sum_univ_three] at hmom
  have hc0 : (fun y : Vec3 ↦ (single (0 : Fin 3) (1 + y 0)) 0) =
      fun y ↦ 1 + (proj 0 : Vec3 →L[ℝ] ℝ) y := by ext y; simp
  have hc1 : (fun y : Vec3 ↦ (single (0 : Fin 3) (1 + y 0)) 1) = fun _ ↦ 0 := by ext y; simp
  have hc2 : (fun y : Vec3 ↦ (single (0 : Fin 3) (1 + y 0)) 2) = fun _ ↦ 0 := by ext y; simp
  rw [hc0, hc1, hc2] at hmom
  have hd0 : fderiv ℝ (fun y : Vec3 ↦ 1 + (proj 0 : Vec3 →L[ℝ] ℝ) y) 0 =
      (proj 0 : Vec3 →L[ℝ] ℝ) := by
    have ha := ((hasFDerivAt_const (1 : ℝ) (0 : Vec3)).add
      (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt).fderiv
    have hfn : (fun y : Vec3 ↦ 1 + (proj 0 : Vec3 →L[ℝ] ℝ) y) =
        (fun _ ↦ 1) + ⇑(proj 0 : Vec3 →L[ℝ] ℝ) := rfl
    rw [hfn, ha, zero_add]
  rw [hd0] at hmom
  simp at hmom

end IdealMHD3D

end Papers.arxiv_2212_02682
