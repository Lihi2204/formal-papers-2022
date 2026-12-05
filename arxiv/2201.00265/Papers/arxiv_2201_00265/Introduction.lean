module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 1 (Part I): The $b$-Family PDE, Galilean Removal, and Helmholtz Identity

This module formalizes Section 1.1–1.2 (lines 199–243) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v1`).

## Main declarations

* `Papers.arxiv_2201_00265.momentumDensity`, `Papers.arxiv_2201_00265.spacetimeMomentum`,
  `Papers.arxiv_2201_00265.bFamilyResidual`, `Papers.arxiv_2201_00265.IsBFamilySolOn`,
  `Papers.arxiv_2201_00265.IsBFamilySol`, `Papers.arxiv_2201_00265.momentumEquationResidual`,
  `Papers.arxiv_2201_00265.IsMomentumDensitySolOn`,
  `Papers.arxiv_2201_00265.IsMomentumDensitySol`,
  `Papers.arxiv_2201_00265.momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual`,
  `Papers.arxiv_2201_00265.isMomentumDensitySolOn_iff_isBFamilySolOn`,
  `Papers.arxiv_2201_00265.isMomentumDensitySol_iff_isBFamilySol`: the dispersionless $b$-family
  PDE $u_t - u_{xxt} + (b + 1) u u_x = b u_x u_{xx} + u u_{xxx}$ and its
  equivalence with the momentum density formulation $m_t + u m_x + b u_x m = 0$, $m = u -
  u_{xx}$, guarded by genuine pointwise differentiability witnesses.
* `Papers.arxiv_2201_00265.shallowWaterLevelTheta`,
  `Papers.arxiv_2201_00265.shallowWaterLevelTheta_nonneg`,
  `Papers.arxiv_2201_00265.shallowWaterLevelTheta_le_one_of_ge`,
  `Papers.arxiv_2201_00265.shallowWaterLevelTheta_le_one_of_le`,
  `Papers.arxiv_2201_00265.galileanBackgroundShift`,
  `Papers.arxiv_2201_00265.galileanFrameVelocity`,
  `Papers.arxiv_2201_00265.dispersiveBFamilyResidual`,
  `Papers.arxiv_2201_00265.galileanTransform`,
  `Papers.arxiv_2201_00265.galilean_dispersion_cancellation`: shallow-water fluid level
  $\theta = \sqrt{(11b - 10)/(12b)} \in [0, 1]$ and removal of linear dispersion
  $\kappa_1 u_x + \kappa_3 u_{xxx}$ via the Galilean moving-frame and constant-background
  transformation acting on spacetime velocity fields.
* `Papers.arxiv_2201_00265.helmholtzGreen`, `Papers.arxiv_2201_00265.helmholtzConv`,
  `Papers.arxiv_2201_00265.momentumDensity_helmholtzGreen_of_ne_zero`,
  `Papers.arxiv_2201_00265.helmholtzGreen_deriv_jump_at_zero`,
  `Papers.arxiv_2201_00265.helmholtzGreen_distributional_ode`,
  `Papers.arxiv_2201_00265.momentumDensity_helmholtzConv_eq`: the Helmholtz Green's function
  $g(x) = \frac{1}{2}\exp(-|x|)$, distributional identity
  $(1 - D_x^2) g = \delta_0$ in $\mathcal{D}'(\mathbb{R})$, and nonlocal convolution inverse
  $(1 - D_x^2)(g * m) = m$.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v1`, Section 1, lines 199–243):
  -  (eq. 1.1): `bFamilyResidual`, `IsBFamilySolOn`, `IsBFamilySol`.
  -  (eq. 1.2): `momentumDensity`, `spacetimeMomentum`,
    `momentumEquationResidual`, `IsMomentumDensitySolOn`, `IsMomentumDensitySol`,
    `momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual`,
    `isMomentumDensitySol_iff_isBFamilySol`.
  - Lines 216–224: `shallowWaterLevelTheta`, `galileanBackgroundShift`, `galileanFrameVelocity`,
    `dispersiveBFamilyResidual`, `galileanTransform`, `galilean_dispersion_cancellation`.
  -  (eq. 1.3) and  (eq. 1.4): `helmholtzGreen`,
    `helmholtzConv`, `momentumDensity_helmholtzGreen_of_ne_zero`,
    `helmholtzGreen_deriv_jump_at_zero`, `helmholtzGreen_distributional_ode`,
    `momentumDensity_helmholtzConv_eq`.

## Formalization Notes

None in Section 1.
-/

@[expose] public section

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2201_00265

/-! ### 1.1 The $b$-family PDE, momentum density, and Galilean dispersion removal -/

/-- The 1D Helmholtz momentum density operator $m(x) = (1 - D_x^2) u(x) = u(x) - u''(x)$. -/
def momentumDensity (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - deriv (deriv u) x

/-- Definitional formula for `momentumDensity`. -/
theorem momentumDensity_def (u : ℝ → ℝ) (x : ℝ) :
    momentumDensity u x = u x - deriv (deriv u) x := rfl

@[simp, grind =]
theorem momentumDensity_apply (u : ℝ → ℝ) (x : ℝ) :
    momentumDensity u x = u x - deriv (deriv u) x := rfl

theorem momentumDensity_const (c x : ℝ) :
    momentumDensity (fun _ ↦ c) x = c := by
  simp

theorem momentumDensity_zero (x : ℝ) :
    momentumDensity (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp

/-- The spacetime momentum density $m(x, t) = u(x, t) - u_{xx}(x, t)$ associated with a velocity
field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def spacetimeMomentum (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  momentumDensity (fun y ↦ u y t) x

/-- Definitional formula for `spacetimeMomentum`. -/
theorem spacetimeMomentum_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum u x t = u x t - deriv (deriv (fun y ↦ u y t)) x := rfl

@[simp, grind =]
theorem spacetimeMomentum_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum u x t = u x t - deriv (deriv (fun y ↦ u y t)) x := rfl

/-- Pointwise residual of the dispersionless $b$-family partial differential equation
$u_t - u_{xxt} + (b + 1) u u_x - (b u_x u_{xx} + u u_{xxx}) = 0$. -/
def bFamilyResidual (b : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (u x) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
    (b + 1) * u x t * deriv (fun y ↦ u y t) x -
    (b * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x +
      u x t * deriv (deriv (deriv (fun y ↦ u y t))) x)

/-- Definitional formula for `bFamilyResidual`. -/
theorem bFamilyResidual_def (b : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyResidual b u x t =
      deriv (u x) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t +
        (b + 1) * u x t * deriv (fun y ↦ u y t) x -
        (b * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x +
          u x t * deriv (deriv (deriv (fun y ↦ u y t))) x) := rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the dispersionless
$b$-family PDE on a spacetime subset $S \subseteq \mathbb{R} \times \mathbb{R}$ if $u$ admits all
derivatives appearing in (\ref{bfam}) at every $(x, t) \in S$ and `bFamilyResidual b u x t = 0`. -/
def IsBFamilySolOn (b : ℝ) (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ S →
    DifferentiableAt ℝ (u x) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
      DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
      bFamilyResidual b u x t = 0

/-- Definitional formula for `IsBFamilySolOn`. -/
theorem isBFamilySolOn_def (b : ℝ) (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsBFamilySolOn b u S =
      (∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (u x) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
          DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
          bFamilyResidual b u x t = 0) := rfl

@[simp, grind =]
theorem isBFamilySolOn_iff {b : ℝ} {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsBFamilySolOn b u S ↔
      ∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (u x) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
          DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
          bFamilyResidual b u x t = 0 := Iff.rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the global dispersionless
$b$-family PDE if $u$ is globally differentiable in the derivatives appearing in (\ref{bfam}) and
`bFamilyResidual b u x t = 0` for all $x, t \in \mathbb{R}$. -/
def IsBFamilySol (b : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (u x) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
      DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
      bFamilyResidual b u x t = 0

/-- Definitional formula for `IsBFamilySol`. -/
theorem isBFamilySol_def (b : ℝ) (u : ℝ → ℝ → ℝ) :
    IsBFamilySol b u =
      (∀ x t : ℝ,
        DifferentiableAt ℝ (u x) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
          DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
          bFamilyResidual b u x t = 0) := rfl

@[simp, grind =]
theorem isBFamilySol_iff {b : ℝ} {u : ℝ → ℝ → ℝ} :
    IsBFamilySol b u ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (u x) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
          DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
          bFamilyResidual b u x t = 0 := Iff.rfl

/-- Pointwise residual of the momentum density evolution equation
$m_t + u m_x + b u_x m = 0$. -/
def momentumEquationResidual (b : ℝ) (u m : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (m x) t + u x t * deriv (fun y ↦ m y t) x + b * deriv (fun y ↦ u y t) x * m x t

/-- Definitional formula for `momentumEquationResidual`. -/
theorem momentumEquationResidual_def (b : ℝ) (u m : ℝ → ℝ → ℝ) (x t : ℝ) :
    momentumEquationResidual b u m x t =
      deriv (m x) t + u x t * deriv (fun y ↦ m y t) x +
        b * deriv (fun y ↦ u y t) x * m x t := rfl

/-- A pair $(u, m)$ solves the momentum density formulation of the $b$-family PDE on
$S \subseteq \mathbb{R} \times \mathbb{R}$ if $u$ and $m$ are differentiable in the derivatives
appearing in (\ref{meq}), $m = u - u_{xx}$, and $m_t + u m_x + b u_x m = 0$ on $S$. -/
def IsMomentumDensitySolOn (b : ℝ) (u m : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  (∀ x t : ℝ, (x, t) ∈ S →
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      m x t = spacetimeMomentum u x t) ∧
    ∀ x t : ℝ, (x, t) ∈ S →
      DifferentiableAt ℝ (m x) t ∧
        DifferentiableAt ℝ (fun y ↦ m y t) x ∧
        momentumEquationResidual b u m x t = 0

/-- Definitional formula for `IsMomentumDensitySolOn`. -/
theorem isMomentumDensitySolOn_def (b : ℝ) (u m : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsMomentumDensitySolOn b u m S =
      ((∀ x t : ℝ, (x, t) ∈ S →
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
            m x t = spacetimeMomentum u x t) ∧
        ∀ x t : ℝ, (x, t) ∈ S →
          DifferentiableAt ℝ (m x) t ∧
            DifferentiableAt ℝ (fun y ↦ m y t) x ∧
            momentumEquationResidual b u m x t = 0) := rfl

@[simp, grind =]
theorem isMomentumDensitySolOn_iff {b : ℝ} {u m : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsMomentumDensitySolOn b u m S ↔
      (∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          m x t = spacetimeMomentum u x t) ∧
        ∀ x t : ℝ, (x, t) ∈ S →
          DifferentiableAt ℝ (m x) t ∧
            DifferentiableAt ℝ (fun y ↦ m y t) x ∧
            momentumEquationResidual b u m x t = 0 := Iff.rfl

/-- A pair $(u, m)$ solves the global momentum density formulation of the $b$-family PDE if $u$ and
$m$ are differentiable in the derivatives appearing in (\ref{meq}), $m(x, t) = u(x, t) -
u_{xx}(x, t)$, and $m_t + u m_x + b u_x m = 0$ for all $x, t \in \mathbb{R}$. -/
def IsMomentumDensitySol (b : ℝ) (u m : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      m x t = spacetimeMomentum u x t) ∧
    ∀ x t : ℝ,
      DifferentiableAt ℝ (m x) t ∧
        DifferentiableAt ℝ (fun y ↦ m y t) x ∧
        momentumEquationResidual b u m x t = 0

/-- Definitional formula for `IsMomentumDensitySol`. -/
theorem isMomentumDensitySol_def (b : ℝ) (u m : ℝ → ℝ → ℝ) :
    IsMomentumDensitySol b u m =
      ((∀ x t : ℝ,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
            m x t = spacetimeMomentum u x t) ∧
        ∀ x t : ℝ,
          DifferentiableAt ℝ (m x) t ∧
            DifferentiableAt ℝ (fun y ↦ m y t) x ∧
            momentumEquationResidual b u m x t = 0) := rfl

@[simp, grind =]
theorem isMomentumDensitySol_iff {b : ℝ} {u m : ℝ → ℝ → ℝ} :
    IsMomentumDensitySol b u m ↔
      (∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          m x t = spacetimeMomentum u x t) ∧
        ∀ x t : ℝ,
          DifferentiableAt ℝ (m x) t ∧
            DifferentiableAt ℝ (fun y ↦ m y t) x ∧
            momentumEquationResidual b u m x t = 0 := Iff.rfl

/-- Pointwise equivalence between the momentum density equation residual for
$m = u - u_{xx}$ and the $b$-family PDE residual. -/
theorem momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual (b : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hut : DifferentiableAt ℝ (u x) t)
    (huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    momentumEquationResidual b u (spacetimeMomentum u) x t = bFamilyResidual b u x t := by
  have hmt : deriv (spacetimeMomentum u x) t =
      deriv (u x) t - deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t := by
    change deriv (fun s ↦ u x s - deriv (deriv (fun y ↦ u y s)) x) t = _
    exact deriv_sub hut huxxt
  have hmx : deriv (fun y ↦ spacetimeMomentum u y t) x =
      deriv (fun y ↦ u y t) x - deriv (deriv (deriv (fun y ↦ u y t))) x := by
    change deriv (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y) x = _
    exact deriv_sub hux huxxx
  rw [momentumEquationResidual_def, bFamilyResidual_def, hmt, hmx, spacetimeMomentum_apply]
  ring

/-- For a suitably differentiable velocity field $u$, $(u, u - u_{xx})$ solves the momentum density
formulation of the $b$-family PDE if and only if $u$ solves the $b$-family PDE. -/
theorem isMomentumDensitySol_iff_isBFamilySol (b : ℝ) (u : ℝ → ℝ → ℝ)
    (hut : ∀ x t, DifferentiableAt ℝ (u x) t)
    (huxxt : ∀ x t, DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : ∀ x t, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxx : ∀ x t, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (huxxx : ∀ x t, DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    IsMomentumDensitySol b u (spacetimeMomentum u) ↔ IsBFamilySol b u := by
  constructor
  · intro h x t
    refine ⟨hut x t, hux x t, huxx x t, huxxx x t, huxxt x t, ?_⟩
    rw [← momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual b u x t
      (hut x t) (huxxt x t) (hux x t) (huxxx x t)]
    exact (h.2 x t).2.2
  · intro h
    refine ⟨fun x t ↦ ⟨hux x t, huxx x t, rfl⟩, fun x t ↦ ?_⟩
    have hmt : DifferentiableAt ℝ (spacetimeMomentum u x) t := by
      change DifferentiableAt ℝ (fun s ↦ u x s - deriv (deriv (fun y ↦ u y s)) x) t
      exact (hut x t).sub (huxxt x t)
    have hmx : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x := by
      change DifferentiableAt ℝ (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y) x
      exact (hux x t).sub (huxxx x t)
    refine ⟨hmt, hmx, ?_⟩
    rw [momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual b u x t
      (hut x t) (huxxt x t) (hux x t) (huxxx x t)]
    exact (h x t).2.2.2.2.2

/-- On any spacetime subset $S \subseteq \mathbb{R} \times \mathbb{R}$, for a velocity field $u$
admitting the required derivatives on $S$, $(u, u - u_{xx})$ solves the momentum density
formulation of the $b$-family PDE on $S$ if and only if $u$ solves the $b$-family PDE on $S$. -/
theorem isMomentumDensitySolOn_iff_isBFamilySolOn (b : ℝ) (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hut : ∀ x t, (x, t) ∈ S → DifferentiableAt ℝ (u x) t)
    (huxxt : ∀ x t, (x, t) ∈ S →
      DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t)
    (hux : ∀ x t, (x, t) ∈ S → DifferentiableAt ℝ (fun y ↦ u y t) x)
    (huxx : ∀ x t, (x, t) ∈ S → DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (huxxx : ∀ x t, (x, t) ∈ S →
      DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) :
    IsMomentumDensitySolOn b u (spacetimeMomentum u) S ↔ IsBFamilySolOn b u S := by
  constructor
  · intro h x t hxt
    refine ⟨hut x t hxt, hux x t hxt, huxx x t hxt, huxxx x t hxt, huxxt x t hxt, ?_⟩
    rw [← momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual b u x t
      (hut x t hxt) (huxxt x t hxt) (hux x t hxt) (huxxx x t hxt)]
    exact (h.2 x t hxt).2.2
  · intro h
    refine ⟨fun x t hxt ↦ ⟨hux x t hxt, huxx x t hxt, rfl⟩, fun x t hxt ↦ ?_⟩
    have hmt : DifferentiableAt ℝ (spacetimeMomentum u x) t := by
      change DifferentiableAt ℝ (fun s ↦ u x s - deriv (deriv (fun y ↦ u y s)) x) t
      exact (hut x t hxt).sub (huxxt x t hxt)
    have hmx : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x := by
      change DifferentiableAt ℝ (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y) x
      exact (hux x t hxt).sub (huxxx x t hxt)
    refine ⟨hmt, hmx, ?_⟩
    rw [momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual b u x t
      (hut x t hxt) (huxxt x t hxt) (hux x t hxt) (huxxx x t hxt)]
    exact (h x t hxt).2.2.2.2.2

/-- The dimensionless fluid level parameter $\theta = \sqrt{(11b - 10) / (12b)}$ from the
Constantin–Lannes / Ivanov shallow-water derivation of the $b$-family. -/
def shallowWaterLevelTheta (b : ℝ) : ℝ :=
  Real.sqrt ((11 * b - 10) / (12 * b))

/-- Definitional formula for `shallowWaterLevelTheta`. -/
theorem shallowWaterLevelTheta_def (b : ℝ) :
    shallowWaterLevelTheta b = Real.sqrt ((11 * b - 10) / (12 * b)) := rfl

/-- The shallow-water level parameter $\theta(b)$ is always nonnegative. -/
theorem shallowWaterLevelTheta_nonneg (b : ℝ) : 0 ≤ shallowWaterLevelTheta b :=
  Real.sqrt_nonneg _

/-- For $b \ge 10 / 11$, the shallow-water level parameter satisfies
$0 \le \theta(b) \le 1$. -/
theorem shallowWaterLevelTheta_le_one_of_ge {b : ℝ} (hb : 10 / 11 ≤ b) :
    shallowWaterLevelTheta b ≤ 1 := by
  rw [shallowWaterLevelTheta_def, Real.sqrt_le_one]
  have hbpos : 0 < 12 * b := by linarith
  rw [div_le_one hbpos]
  linarith

/-- For $b \le -10$, the shallow-water level parameter satisfies
$0 \le \theta(b) \le 1$. -/
theorem shallowWaterLevelTheta_le_one_of_le {b : ℝ} (hb : b ≤ -10) :
    shallowWaterLevelTheta b ≤ 1 := by
  rw [shallowWaterLevelTheta_def, Real.sqrt_le_one]
  have h1 : (11 * b - 10) / (12 * b) = (10 - 11 * b) / (-12 * b) := by ring
  rw [h1, div_le_one (by linarith)]
  linarith

/-- The constant background shift $h = (\kappa_1 + \kappa_3) / b$ used to eliminate linear
dispersion terms $\kappa_1 u_x + \kappa_3 u_{xxx}$ from the dispersive $b$-family equation. -/
def galileanBackgroundShift (b κ₁ κ₃ : ℝ) : ℝ :=
  (κ₁ + κ₃) / b

/-- Definitional formula for `galileanBackgroundShift`. -/
theorem galileanBackgroundShift_def (b κ₁ κ₃ : ℝ) :
    galileanBackgroundShift b κ₁ κ₃ = (κ₁ + κ₃) / b := rfl

/-- The Galilean moving-frame velocity $v = -\kappa_3 - (\kappa_1 + \kappa_3) / b$ used alongside
`galileanBackgroundShift` to eliminate linear dispersion $\kappa_1 u_x + \kappa_3 u_{xxx}$. -/
def galileanFrameVelocity (b κ₁ κ₃ : ℝ) : ℝ :=
  -κ₃ - (κ₁ + κ₃) / b

/-- Definitional formula for `galileanFrameVelocity`. -/
theorem galileanFrameVelocity_def (b κ₁ κ₃ : ℝ) :
    galileanFrameVelocity b κ₁ κ₃ = -κ₃ - (κ₁ + κ₃) / b := rfl

/-- Pointwise residual of the dispersive $b$-family PDE
$u_t - u_{xxt} + (b + 1) u u_x + \kappa_1 u_x + \kappa_3 u_{xxx} - (b u_x u_{xx} + u u_{xxx}) = 0$.
-/
def dispersiveBFamilyResidual (b κ₁ κ₃ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  bFamilyResidual b u x t + κ₁ * deriv (fun y ↦ u y t) x +
    κ₃ * deriv (deriv (deriv (fun y ↦ u y t))) x

/-- Definitional formula for `dispersiveBFamilyResidual`. -/
theorem dispersiveBFamilyResidual_def (b κ₁ κ₃ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    dispersiveBFamilyResidual b κ₁ κ₃ u x t =
      bFamilyResidual b u x t + κ₁ * deriv (fun y ↦ u y t) x +
        κ₃ * deriv (deriv (deriv (fun y ↦ u y t))) x := rfl

/-- The Galilean moving-frame and constant-background transformation
$u(x, t) = u'(x - v t, t) - h$ with $v = \mathrm{galileanFrameVelocity}\,b\,\kappa_1\,\kappa_3$ and
$h = \mathrm{galileanBackgroundShift}\,b\,\kappa_1\,\kappa_3$ (lines 221–224). -/
def galileanTransform (b κ₁ κ₃ : ℝ) (u' : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u' (x - galileanFrameVelocity b κ₁ κ₃ * t) t - galileanBackgroundShift b κ₁ κ₃

/-- Definitional formula for `galileanTransform`. -/
theorem galileanTransform_def (b κ₁ κ₃ : ℝ) (u' : ℝ → ℝ → ℝ) (x t : ℝ) :
    galileanTransform b κ₁ κ₃ u' x t =
      u' (x - galileanFrameVelocity b κ₁ κ₃ * t) t - galileanBackgroundShift b κ₁ κ₃ := rfl

private lemma deriv_sub_shift {f : ℝ → ℝ} {c x : ℝ} (hf : DifferentiableAt ℝ f (x - c)) :
    deriv (fun y ↦ f (y - c)) x = deriv f (x - c) := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (y - c)) (deriv f (x - c) * 1) x :=
    hf.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const c)
  simpa using hd.deriv

private lemma hasDerivAt_f_sub_mul {F : ℝ × ℝ → ℝ} {x v t : ℝ}
    (hF : DifferentiableAt ℝ F (x - v * t, t)) :
    HasDerivAt (fun s : ℝ ↦ F (x - v * s, s))
      (fderiv ℝ F (x - v * t, t) (-v, 1)) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (x - v * s, s)) (-v, (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
      refine ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul v)).congr_deriv ?_
      ring
    exact h1.prodMk (hasDerivAt_id' t)
  exact hF.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x - v * s, s)) t hcurve

private lemma hasDerivAt_const_fst {F : ℝ × ℝ → ℝ} {y t : ℝ} (hF : DifferentiableAt ℝ F (y, t)) :
    HasDerivAt (fun z : ℝ ↦ F (z, t)) (fderiv ℝ F (y, t) (1, 0)) y := by
  have hcurve : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_id' y).prodMk (hasDerivAt_const y t)
  exact hF.hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ (z, t)) y hcurve

private lemma hasDerivAt_const_snd {F : ℝ × ℝ → ℝ} {y t : ℝ} (hF : DifferentiableAt ℝ F (y, t)) :
    HasDerivAt (fun s : ℝ ↦ F (y, s)) (fderiv ℝ F (y, t) (0, 1)) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
  exact hF.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (y, s)) t hcurve

/-- **Galilean dispersion removal (lines 220–224)**: for any $b \ne 0$ and any $C^3$ velocity
profile $u'$, the transformed field $u(x, t) = u'(x - v t, t) - h$ eliminates linear dispersion
$\kappa_1 u_x + \kappa_3 u_{xxx}$, equating the dispersive $b$-family PDE residual of $u$
at $(x, t)$ with the dispersionless $b$-family PDE residual of $u'$ at $(x - v t, t)$. -/
theorem galilean_dispersion_cancellation {b : ℝ} (hb : b ≠ 0) (κ₁ κ₃ : ℝ)
    (u' : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu' : ContDiffAt ℝ 3 (Function.uncurry u')
      (x - galileanFrameVelocity b κ₁ κ₃ * t, t)) :
    dispersiveBFamilyResidual b κ₁ κ₃ (galileanTransform b κ₁ κ₃ u') x t =
      bFamilyResidual b u' (x - galileanFrameVelocity b κ₁ κ₃ * t) t := by
  set v := galileanFrameVelocity b κ₁ κ₃
  set h := galileanBackgroundShift b κ₁ κ₃
  set x' := x - v * t
  set F : ℝ × ℝ → ℝ := Function.uncurry u'
  have hF_c3 : ContDiffAt ℝ 3 F (x', t) := hu'
  obtain ⟨U, hU_mem, hU_c3⟩ := hF_c3.contDiffOn (m := 3) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hx't_mem⟩
  have hV_c3 : ContDiffOn ℝ 3 F V := hU_c3.mono hVU
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let F1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p e1
  let F2 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F1 p e1
  let F3 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F2 p e1
  have hF_c : ∀ p ∈ V, ContDiffAt ℝ 3 F p :=
    fun p hp ↦ (hV_c3 p hp).contDiffAt (hV_open.mem_nhds hp)
  have hF1_c : ContDiffOn ℝ 2 F1 V := by
    intro p hp
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ F) p := (hF_c p hp).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp p hfd).contDiffWithinAt
  have hF1_at : ∀ p ∈ V, ContDiffAt ℝ 2 F1 p :=
    fun p hp ↦ (hF1_c p hp).contDiffAt (hV_open.mem_nhds hp)
  have hF2_c : ContDiffOn ℝ 1 F2 V := by
    intro p hp
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ F1) p := (hF1_at p hp).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp p hfd).contDiffWithinAt
  have hF2_at : ∀ p ∈ V, ContDiffAt ℝ 1 F2 p :=
    fun p hp ↦ (hF2_c p hp).contDiffAt (hV_open.mem_nhds hp)
  have hF_diff : ∀ p ∈ V, DifferentiableAt ℝ F p :=
    fun p hp ↦ (hF_c p hp).differentiableAt (by norm_num)
  have hF1_diff : ∀ p ∈ V, DifferentiableAt ℝ F1 p :=
    fun p hp ↦ (hF1_at p hp).differentiableAt (by norm_num)
  have hF2_diff : ∀ p ∈ V, DifferentiableAt ℝ F2 p :=
    fun p hp ↦ (hF2_at p hp).differentiableAt (by norm_num)
  have hu'_x_eq : ∀ p ∈ V, deriv (fun y ↦ u' y p.2) p.1 = F1 p := fun p hp ↦
    (hasDerivAt_const_fst (hF_diff p hp)).deriv
  have hu'_xx_eq : ∀ p ∈ V, deriv (deriv (fun y ↦ u' y p.2)) p.1 = F2 p := by
    intro p hp
    have hev : deriv (fun y ↦ u' y p.2) =ᶠ[𝓝 p.1] fun y ↦ F1 (y, p.2) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ (y, p.2)) p.1 :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.eventually (hV_open.mem_nhds hp)] with y hy
      exact hu'_x_eq (y, p.2) hy
    rw [hev.deriv_eq]
    exact (hasDerivAt_const_fst (hF1_diff p hp)).deriv
  have hu'_xxx_eq : deriv (deriv (deriv (fun y ↦ u' y t))) x' = F3 (x', t) := by
    have hev : deriv (deriv (fun y ↦ u' y t)) =ᶠ[𝓝 x'] fun y ↦ F2 (y, t) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ (y, t)) x' :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.eventually (hV_open.mem_nhds hx't_mem)] with y hy
      exact hu'_xx_eq (y, t) hy
    rw [hev.deriv_eq]
    exact (hasDerivAt_const_fst (hF2_diff (x', t) hx't_mem)).deriv
  have hu_x_eq : ∀ y s, (y - v * s, s) ∈ V →
      deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z s) y = F1 (y - v * s, s) := by
    intro y s hys
    have hd1 : HasDerivAt (fun z ↦ u' (z - v * s) s) (F1 (y - v * s, s)) y := by
      refine ((hasDerivAt_const_fst (hF_diff _ hys)).comp y
        ((hasDerivAt_id' y).sub_const (v * s))).congr_deriv ?_
      change fderiv ℝ F (y - v * s, s) (1, 0) * 1 = F1 (y - v * s, s)
      ring
    simpa [galileanTransform_def] using (hd1.sub_const h).deriv
  have hu_xx_eq : ∀ y s, (y - v * s, s) ∈ V →
      deriv (deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z s)) y = F2 (y - v * s, s) := by
    intro y s hys
    have hcont : ContinuousAt (fun z : ℝ ↦ (z - v * s, s)) y :=
      (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
    have hev : deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z s) =ᶠ[𝓝 y]
        fun z ↦ F1 (z - v * s, s) := by
      filter_upwards [hcont.eventually (hV_open.mem_nhds hys)] with z hz
      exact hu_x_eq z s hz
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z ↦ F1 (z - v * s, s)) (F2 (y - v * s, s)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_const_fst (hF1_diff _ hys)).comp y ((hasDerivAt_id' y).sub_const (v * s))
    exact hd.deriv
  have hu_xxx_eq :
      deriv (deriv (deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z t))) x = F3 (x', t) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ (z - v * t, t)) x :=
      (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
    have hev : deriv (deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z t)) =ᶠ[𝓝 x]
        fun z ↦ F2 (z - v * t, t) := by
      filter_upwards [hcont.eventually (hV_open.mem_nhds hx't_mem)] with z hz
      exact hu_xx_eq z t hz
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z ↦ F2 (z - v * t, t)) (F3 (x', t)) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_const_fst (hF2_diff _ hx't_mem)).comp x ((hasDerivAt_id' x).sub_const (v * t))
    exact hd.deriv
  have hut_eq : deriv (galileanTransform b κ₁ κ₃ u' x) t =
      -v * F1 (x', t) + fderiv ℝ F (x', t) e2 := by
    have hd := (hasDerivAt_f_sub_mul (hF_diff (x', t) hx't_mem)).sub_const h
    have hlin : fderiv ℝ F (x', t) (-v, 1) = -v * F1 (x', t) + fderiv ℝ F (x', t) e2 := by
      have hvec : ((-v, (1 : ℝ)) : ℝ × ℝ) = (-v) • e1 + e2 := by
        ext <;> simp [e1, e2]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    rw [← hlin]
    exact hd.deriv
  have huxxt_eq : deriv (fun s ↦ deriv (deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z s)) x) t =
      -v * F3 (x', t) + fderiv ℝ F2 (x', t) e2 := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (x - v * s, s)) t :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).prodMk continuousAt_id
    have hev : (fun s ↦ deriv (deriv (fun z ↦ galileanTransform b κ₁ κ₃ u' z s)) x) =ᶠ[𝓝 t]
        fun s ↦ F2 (x - v * s, s) := by
      filter_upwards [hcont.eventually (hV_open.mem_nhds hx't_mem)] with s hs
      exact hu_xx_eq x s hs
    rw [hev.deriv_eq]
    have hd := hasDerivAt_f_sub_mul (hF2_diff (x', t) hx't_mem)
    have hlin : fderiv ℝ F2 (x', t) (-v, 1) = -v * F3 (x', t) + fderiv ℝ F2 (x', t) e2 := by
      have hvec : ((-v, (1 : ℝ)) : ℝ × ℝ) = (-v) • e1 + e2 := by
        ext <;> simp [e1, e2]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    rw [← hlin]
    exact hd.deriv
  have hu't_eq : deriv (u' x') t = fderiv ℝ F (x', t) e2 :=
    (hasDerivAt_const_snd (hF_diff (x', t) hx't_mem)).deriv
  have hu'xxt_eq : deriv (fun s ↦ deriv (deriv (fun z ↦ u' z s)) x') t =
      fderiv ℝ F2 (x', t) e2 := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (x', s)) t :=
      continuousAt_const.prodMk continuousAt_id
    have hev : (fun s ↦ deriv (deriv (fun z ↦ u' z s)) x') =ᶠ[𝓝 t]
        fun s ↦ F2 (x', s) := by
      filter_upwards [hcont.eventually (hV_open.mem_nhds hx't_mem)] with s hs
      exact hu'_xx_eq (x', s) hs
    rw [hev.deriv_eq]
    exact (hasDerivAt_const_snd (hF2_diff (x', t) hx't_mem)).deriv
  rw [dispersiveBFamilyResidual_def, bFamilyResidual_def, bFamilyResidual_def,
    hut_eq, huxxt_eq, hu_x_eq x t hx't_mem, hu_xx_eq x t hx't_mem, hu_xxx_eq,
    hu't_eq, hu'xxt_eq, hu'_x_eq (x', t) hx't_mem, hu'_xx_eq (x', t) hx't_mem, hu'_xxx_eq,
    galileanTransform_def]
  change ( -v * F1 (x', t) + fderiv ℝ F (x', t) e2) - (-v * F3 (x', t) + fderiv ℝ F2 (x', t) e2) +
      (b + 1) * (u' x' t - h) * F1 (x', t) -
      (b * F1 (x', t) * F2 (x', t) + (u' x' t - h) * F3 (x', t)) +
      κ₁ * F1 (x', t) + κ₃ * F3 (x', t) =
    fderiv ℝ F (x', t) e2 - fderiv ℝ F2 (x', t) e2 + (b + 1) * u' x' t * F1 (x', t) -
      (b * F1 (x', t) * F2 (x', t) + u' x' t * F3 (x', t))
  dsimp only [v, h, galileanFrameVelocity, galileanBackgroundShift]
  field_simp [hb]
  ring

/-! ### 1.2 Helmholtz Green's function, distributional identity, and nonlocal convolution -/

/-- The Green's function $g(x) = \frac{1}{2}\exp(-|x|)$ of the 1D Helmholtz operator $1 - D_x^2$ on
the real line. -/
def helmholtzGreen (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-|x|)

/-- Definitional formula for `helmholtzGreen`. -/
theorem helmholtzGreen_def (x : ℝ) :
    helmholtzGreen x = (1 / 2 : ℝ) * Real.exp (-|x|) := rfl

@[simp, grind =]
theorem helmholtzGreen_zero : helmholtzGreen 0 = 1 / 2 := by
  simp [helmholtzGreen_def]

@[simp]
theorem helmholtzGreen_neg (x : ℝ) : helmholtzGreen (-x) = helmholtzGreen x := by
  simp [helmholtzGreen_def]

/-- The Helmholtz Green's function $g(x) = \frac{1}{2}\exp(-|x|)$ is strictly positive for all
$x \in \mathbb{R}$. -/
theorem helmholtzGreen_pos (x : ℝ) : 0 < helmholtzGreen x := by
  rw [helmholtzGreen_def]
  positivity

/-- The Helmholtz Green's function satisfies $g(x) \le \frac{1}{2}$ everywhere on $\mathbb{R}$. -/
theorem helmholtzGreen_le_half (x : ℝ) : helmholtzGreen x ≤ 1 / 2 := by
  rw [helmholtzGreen_def]
  have hexp : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  linarith

/-- Continuity of `helmholtzGreen` on $\mathbb{R}$. -/
theorem continuous_helmholtzGreen : Continuous helmholtzGreen := by
  unfold helmholtzGreen
  fun_prop

/-- For $x \ge 0$, $g(x) = \frac{1}{2}\exp(-x)$. -/
theorem helmholtzGreen_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    helmholtzGreen x = (1 / 2 : ℝ) * Real.exp (-x) := by
  rw [helmholtzGreen_def, abs_of_nonneg hx]

/-- For $x \le 0$, $g(x) = \frac{1}{2}\exp(x)$. -/
theorem helmholtzGreen_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    helmholtzGreen x = (1 / 2 : ℝ) * Real.exp x := by
  rw [helmholtzGreen_def, abs_of_nonpos hx, neg_neg]

/-- The nonlocal convolution $u(x) = (g * m)(x) = \int_{\mathbb{R}} g(x - y) m(y)\,\mathrm{d}y$
recovering the velocity profile $u$ from the momentum density $m$. -/
def helmholtzConv (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, helmholtzGreen (x - y) * m y

/-- Definitional formula for `helmholtzConv`. -/
theorem helmholtzConv_def (m : ℝ → ℝ) (x : ℝ) :
    helmholtzConv m x = ∫ y : ℝ, helmholtzGreen (x - y) * m y := rfl

/-- Derivative of `helmholtzGreen` on $(0, \infty)$: $g'(x) = -g(x)$. -/
theorem hasDerivAt_helmholtzGreen_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt helmholtzGreen (-helmholtzGreen x) x := by
  have hev : helmholtzGreen =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * Real.exp (-y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact helmholtzGreen_of_nonneg hy.le
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-y))
      (-((1 / 2 : ℝ) * Real.exp (-x))) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_neg x).exp.const_mul (1 / 2 : ℝ))
  rw [helmholtzGreen_of_nonneg hx.le]
  exact hd.congr_of_eventuallyEq hev

/-- Derivative of `helmholtzGreen` on $(-\infty, 0)$: $g'(x) = g(x)$. -/
theorem hasDerivAt_helmholtzGreen_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt helmholtzGreen (helmholtzGreen x) x := by
  have hev : helmholtzGreen =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * Real.exp y := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact helmholtzGreen_of_nonpos hy.le
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp y)
      ((1 / 2 : ℝ) * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
  rw [helmholtzGreen_of_nonpos hx.le]
  exact hd.congr_of_eventuallyEq hev

/-- Away from the origin $x \ne 0$, the Helmholtz Green's function satisfies the homogeneous
Helmholtz equation $(1 - D_x^2) g(x) = 0$. -/
theorem momentumDensity_helmholtzGreen_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    momentumDensity helmholtzGreen x = 0 := by
  rw [momentumDensity_def]
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : deriv helmholtzGreen =ᶠ[𝓝 x] helmholtzGreen := by
      filter_upwards [gt_mem_nhds hneg] with y hy
      exact (hasDerivAt_helmholtzGreen_of_neg hy).deriv
    have hd2 : HasDerivAt (deriv helmholtzGreen) (helmholtzGreen x) x :=
      (hasDerivAt_helmholtzGreen_of_neg hneg).congr_of_eventuallyEq hev
    rw [hd2.deriv, sub_self]
  · have hev : deriv helmholtzGreen =ᶠ[𝓝 x] fun y ↦ -helmholtzGreen y := by
      filter_upwards [lt_mem_nhds hpos] with y hy
      exact (hasDerivAt_helmholtzGreen_of_pos hy).deriv
    have hd2 : HasDerivAt (deriv helmholtzGreen) (-(-helmholtzGreen x)) x :=
      (hasDerivAt_helmholtzGreen_of_pos hpos).neg.congr_of_eventuallyEq hev
    rw [hd2.deriv, neg_neg, sub_self]

/-- The fundamental-solution derivative jump of `helmholtzGreen` across $x = 0$:
$\lim_{x \to 0^-} g'(x) - \lim_{x \to 0^+} g'(x) = \frac{1}{2} - (-\frac{1}{2}) = 1$, encoding the
distributional identity $(1 - D_x^2) g(x) = \delta(x)$. -/
theorem helmholtzGreen_deriv_jump_at_zero :
    Tendsto (fun x : ℝ ↦ deriv helmholtzGreen (-x) - deriv helmholtzGreen x)
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous helmholtzGreen := continuous_helmholtzGreen
  have hlim : Tendsto (fun x : ℝ ↦ helmholtzGreen (-x) - (-helmholtzGreen x))
      (𝓝[>] 0) (𝓝 (helmholtzGreen (-0) - (-helmholtzGreen 0))) :=
    ((hcont.comp continuous_neg).sub hcont.neg).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hval : helmholtzGreen (-0) - (-helmholtzGreen 0) = 1 := by
    simp [helmholtzGreen_zero]
    norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hpos : 0 < x := hx
  have hneg : -x < 0 := neg_lt_zero.mpr hpos
  rw [(hasDerivAt_helmholtzGreen_of_neg hneg).deriv,
    (hasDerivAt_helmholtzGreen_of_pos hpos).deriv]

private lemma testFunction_lineDerivOp_one_eq_deriv (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (∂_{(1 : ℝ)} φ) x = deriv (φ : ℝ → ℝ) x := by
  have h1 : (∂_{(1 : ℝ)} φ) x = TestFunction.lineDerivCLM ℝ (1 : ℝ) φ x := rfl
  rw [h1, TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- **Distributional Helmholtz Green's identity (, line 242)**: in
$\mathcal{D}'(\mathbb{R})$, $g(x) = \frac{1}{2}\exp(-|x|)$ satisfies
$(1 - D_x^2) g = \delta_0$. -/
theorem helmholtzGreen_distributional_ode :
    Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤ -
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤)) =
      Distribution.delta (0 : ℝ) := by
  ext φ
  have hg_loc : LocallyIntegrableOn helmholtzGreen (⊤ : Opens ℝ) volume :=
    continuous_helmholtzGreen.locallyIntegrable.locallyIntegrableOn _
  let φ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} φ
  let φ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := ∂_{(1 : ℝ)} φ₁
  have hφ₁ : ∀ x : ℝ, deriv (φ : ℝ → ℝ) x = φ₁ x := fun x ↦
    (testFunction_lineDerivOp_one_eq_deriv φ x).symm
  have hφ₂ : ∀ x : ℝ, deriv (φ₁ : ℝ → ℝ) x = φ₂ x := fun x ↦
    (testFunction_lineDerivOp_one_eq_deriv φ₁ x).symm
  have h_of : (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤) φ =
      ∫ x : ℝ, φ x * helmholtzGreen x := by
    rw [Distribution.ofFun_apply hg_loc]
    simp_rw [smul_eq_mul]
  have h_d2 : (∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
        (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤))) φ =
      ∫ x : ℝ, φ₂ x * helmholtzGreen x := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.lineDerivOp_apply_apply,
      map_neg, neg_neg, Distribution.ofFun_apply hg_loc]
    simp_rw [smul_eq_mul]
    rfl
  have h_sub :
      (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤ -
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤))) φ =
      ∫ x : ℝ, (φ x - φ₂ x) * helmholtzGreen x := by
    change (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤) φ -
        (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) helmholtzGreen volume ⊤))) φ = _
    rw [h_of, h_d2, ← integral_sub
      (by simpa [smul_eq_mul] using φ.integrable_smul hg_loc)
      (by simpa [smul_eq_mul] using φ₂.integrable_smul hg_loc)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  obtain ⟨R, hR_pos, hR_ball⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (φ : ℝ → ℝ) ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball 0
    refine ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have h_out : ∀ x : ℝ, R ≤ |x| → φ x = 0 ∧ φ₁ x = 0 ∧ φ₂ x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
      have hb := hR_ball hm
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    have hev0 : (φ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev1 : (φ₁ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev0.eventually_nhds] with y hy
      rw [← hφ₁ y, Filter.EventuallyEq.deriv_eq hy, deriv_const]
    have hev2 : (φ₂ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev1.eventually_nhds] with y hy
      rw [← hφ₂ y, Filter.EventuallyEq.deriv_eq hy, deriv_const]
    exact ⟨hev0.self_of_nhds, hev1.self_of_nhds, hev2.self_of_nhds⟩
  have hφ_mR := h_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hφ_R := h_out R (by rw [abs_of_pos hR_pos])
  have h_int_eq :
      (∫ x : ℝ, (φ x - φ₂ x) * helmholtzGreen x) =
      ∫ x in (-R)..R, (φ x - φ₂ x) * helmholtzGreen x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxR : R ≤ |x| := by
      rcases hx with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rcases h_out x hxR with ⟨h0, _, h2⟩
    simp [h0, h2]
  have hcont_int : Continuous fun x : ℝ ↦ (φ x - φ₂ x) * helmholtzGreen x :=
    (φ.continuous.sub φ₂.continuous).mul continuous_helmholtzGreen
  have hdφ : ∀ x : ℝ, HasDerivAt (φ : ℝ → ℝ) (φ₁ x) x := fun x ↦ by
    rw [← hφ₁ x]
    exact (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hdφ₁ : ∀ x : ℝ, HasDerivAt (φ₁ : ℝ → ℝ) (φ₂ x) x := fun x ↦ by
    rw [← hφ₂ x]
    exact (φ₁.contDiff.differentiable (by simp) x).hasDerivAt
  let uL : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp x
  have hduL : ∀ x : ℝ, HasDerivAt uL (uL x) x := fun x ↦
    (Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
  have huL_cont : Continuous uL := by unfold uL; fun_prop
  have h_left :
      ∫ x in (-R)..0, (φ x - φ₂ x) * helmholtzGreen x =
        (1 / 2 : ℝ) * φ 0 - (1 / 2 : ℝ) * φ₁ 0 := by
    have hcongr :
        ∫ x in (-R)..0, (φ x - φ₂ x) * helmholtzGreen x =
        ∫ x in (-R)..0, (uL x * φ x - uL x * φ₂ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [helmholtzGreen_of_nonpos hx.2]
      dsimp only [uL]
      ring
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := 0) (fun x _ ↦ hduL x) (fun x _ ↦ hdφ₁ x)
      (huL_cont.intervalIntegrable (-R) 0) (φ₂.continuous.intervalIntegrable (-R) 0)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := 0) (fun x _ ↦ hduL x) (fun x _ ↦ hdφ x)
      (huL_cont.intervalIntegrable (-R) 0) (φ₁.continuous.intervalIntegrable (-R) 0)
    rw [hcongr, intervalIntegral.integral_sub
      (f := fun x ↦ uL x * φ x) (g := fun x ↦ uL x * φ₂ x)
      ((huL_cont.mul φ.continuous).intervalIntegrable (-R) 0)
      ((huL_cont.mul φ₂.continuous).intervalIntegrable (-R) 0), hibp1, hibp2]
    simp only [uL, Real.exp_zero, mul_one, hφ_mR.1, hφ_mR.2.1, mul_zero, sub_zero]
    ring
  let uR : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)
  let uR' : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-x)
  have hduR : ∀ x : ℝ, HasDerivAt uR (uR' x) x := fun x ↦ by
    refine ((hasDerivAt_neg x).exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [uR']
    ring
  have hduR' : ∀ x : ℝ, HasDerivAt uR' (uR x) x := fun x ↦ by
    refine ((hasDerivAt_neg x).exp.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp only [uR]
    ring
  have huR_cont : Continuous uR := by unfold uR; fun_prop
  have huR'_cont : Continuous uR' := by unfold uR'; fun_prop
  have h_right :
      ∫ x in (0 : ℝ)..R, (φ x - φ₂ x) * helmholtzGreen x =
        (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ₁ 0 := by
    have hcongr :
        ∫ x in (0 : ℝ)..R, (φ x - φ₂ x) * helmholtzGreen x =
        ∫ x in (0 : ℝ)..R, (uR x * φ x - uR x * φ₂ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      rw [helmholtzGreen_of_nonneg hx.1]
      dsimp only [uR]
      ring
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (fun x _ ↦ hduR x) (fun x _ ↦ hdφ₁ x)
      (huR'_cont.intervalIntegrable 0 R) (φ₂.continuous.intervalIntegrable 0 R)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (fun x _ ↦ hduR' x) (fun x _ ↦ hdφ x)
      (huR_cont.intervalIntegrable 0 R) (φ₁.continuous.intervalIntegrable 0 R)
    rw [hcongr, intervalIntegral.integral_sub
      (f := fun x ↦ uR x * φ x) (g := fun x ↦ uR x * φ₂ x)
      ((huR_cont.mul φ.continuous).intervalIntegrable 0 R)
      ((huR_cont.mul φ₂.continuous).intervalIntegrable 0 R), hibp1, hibp2]
    simp only [uR, uR', neg_zero, Real.exp_zero, mul_one, hφ_R.1, hφ_R.2.1, mul_zero, zero_sub]
    ring
  rw [h_sub, h_int_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_int.intervalIntegrable (-R) 0) (hcont_int.intervalIntegrable 0 R),
    h_left, h_right, Distribution.delta_apply]
  ring

/-- For any integrable function $m : \mathbb{R} \to \mathbb{R}$ and $x \in \mathbb{R}$, the
Helmholtz convolution integrand $y \mapsto g(x - y) m(y)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem helmholtzConv_integrable {m : ℝ → ℝ} (hm_int : Integrable m) (x : ℝ) :
    Integrable fun y : ℝ ↦ helmholtzGreen (x - y) * m y := by
  have hg_meas : Continuous fun y : ℝ ↦ helmholtzGreen (x - y) :=
    continuous_helmholtzGreen.comp (continuous_const.sub continuous_id)
  refine (hm_int.norm.const_mul (1 / 2 : ℝ)).mono'
    (hg_meas.aestronglyMeasurable.mul hm_int.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (helmholtzGreen_pos _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (helmholtzGreen_le_half _) (abs_nonneg _)

/-- **Nonlocal convolution inverse (, eq. 1.3)**: for any continuous, integrable
momentum density $m : \mathbb{R} \to \mathbb{R}$, the nonlocal velocity $u = g * m$ satisfies
$(1 - D_x^2)(g * m)(x) = m(x)$ at every $x \in \mathbb{R}$. -/
theorem momentumDensity_helmholtzConv_eq {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_int : Integrable m) (x : ℝ) :
    momentumDensity (helmholtzConv m) x = m x := by
  let A : ℝ → ℝ := fun z ↦ ∫ y in Iic z, Real.exp y * m y
  let B : ℝ → ℝ := fun z ↦ ∫ y in Ioi z, Real.exp (-y) * m y
  have hA_int : ∀ a : ℝ, IntegrableOn (fun y : ℝ ↦ Real.exp y * m y) (Iic a) := by
    intro a
    refine ((hm_int.norm.const_mul (Real.exp a)).restrict).mono'
      (((Real.continuous_exp.mul hm_cont).aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos y), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (abs_nonneg _)
  have hB_int : ∀ a : ℝ, IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * m y) (Ioi a) := by
    intro a
    refine ((hm_int.norm.const_mul (Real.exp (-a))).restrict).mono'
      (((Real.continuous_exp.comp continuous_neg |>.mul hm_cont).aestronglyMeasurable).restrict)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-y)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hy))) (abs_nonneg _)
  have hconv_split : ∀ z : ℝ,
      helmholtzConv m z = (1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp z * B z := by
    intro z
    have hsplit : (∫ y in Iic z, helmholtzGreen (z - y) * m y) +
        (∫ y in Ioi z, helmholtzGreen (z - y) * m y) =
        ∫ y : ℝ, helmholtzGreen (z - y) * m y := by
      simpa [compl_Iic] using
        integral_add_compl measurableSet_Iic (helmholtzConv_integrable hm_int z)
    have h1 : (∫ y in Iic z, helmholtzGreen (z - y) * m y) =
        (1 / 2 : ℝ) * Real.exp (-z) * A z := by
      have hcongr : Set.EqOn (fun y ↦ helmholtzGreen (z - y) * m y)
          (fun y ↦ ((1 / 2 : ℝ) * Real.exp (-z)) * (Real.exp y * m y)) (Iic z) := by
        intro y hy
        dsimp only
        rw [helmholtzGreen_of_nonneg (sub_nonneg.mpr hy),
          show -(z - y) = -z + y by ring, Real.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul]
    have h2 : (∫ y in Ioi z, helmholtzGreen (z - y) * m y) =
        (1 / 2 : ℝ) * Real.exp z * B z := by
      have hcongr : Set.EqOn (fun y ↦ helmholtzGreen (z - y) * m y)
          (fun y ↦ ((1 / 2 : ℝ) * Real.exp z) * (Real.exp (-y) * m y)) (Ioi z) := by
        intro y hy
        dsimp only
        rw [helmholtzGreen_of_nonpos (sub_nonpos.mpr (le_of_lt hy)),
          show z - y = z + -y by ring, Real.exp_add]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    rw [helmholtzConv_def, ← hsplit, h1, h2]
  have hA_deriv : ∀ z ∈ Ioo (x - 1) (x + 1), HasDerivAt A (Real.exp z * m z) z := by
    intro z hz
    have heq : ∀ w ∈ Ioo (x - 1) (x + 1),
        A w = A (x - 1) + ∫ y in (x - 1)..w, Real.exp y * m y := by
      intro w hw
      have hsub : Iic w = Iic (x - 1) ∪ Ioc (x - 1) w := by
        ext y
        simp only [mem_union, mem_Iic, mem_Ioc]
        constructor
        · intro hy
          rcases le_or_gt y (x - 1) with hle | hgt
          · exact Or.inl hle
          · exact Or.inr ⟨hgt, hy⟩
        · rintro (h1 | h2)
          · exact h1.trans hw.1.le
          · exact h2.2
      have hdisj : Disjoint (Iic (x - 1)) (Ioc (x - 1) w) :=
        Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [mem_Iic.mp h1, (mem_Ioc.mp h2).1]
      have h_ioc : IntegrableOn (fun y ↦ Real.exp y * m y) (Ioc (x - 1) w) :=
        (Real.continuous_exp.mul hm_cont).integrableOn_Ioc
      dsimp only [A]
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc (hA_int (x - 1)) h_ioc,
        intervalIntegral.integral_of_le hw.1.le]
    have hftc : HasDerivAt (fun w ↦ A (x - 1) + ∫ y in (x - 1)..w, Real.exp y * m y)
        (Real.exp z * m z) z := by
      have hf : Continuous fun y : ℝ ↦ Real.exp y * m y := Real.continuous_exp.mul hm_cont
      exact (intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
        hf.continuousAt).const_add (A (x - 1))
    exact hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) heq)
  have hB_deriv : ∀ z ∈ Ioo (x - 1) (x + 1), HasDerivAt B (-Real.exp (-z) * m z) z := by
    intro z hz
    have heq : ∀ w ∈ Ioo (x - 1) (x + 1),
        B w = B (x + 1) + ∫ y in w..(x + 1), Real.exp (-y) * m y := by
      intro w hw
      have hsub : Ioi w = Ioc w (x + 1) ∪ Ioi (x + 1) := by
        ext y
        simp only [mem_union, mem_Ioi, mem_Ioc]
        constructor
        · intro hy
          rcases le_or_gt y (x + 1) with hle | hgt
          · exact Or.inl ⟨hy, hle⟩
          · exact Or.inr hgt
        · rintro (h1 | h2)
          · exact h1.1
          · exact hw.2.trans h2
      have hdisj : Disjoint (Ioc w (x + 1)) (Ioi (x + 1)) :=
        Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [(mem_Ioc.mp h1).2, mem_Ioi.mp h2]
      have h_ioc : IntegrableOn (fun y ↦ Real.exp (-y) * m y) (Ioc w (x + 1)) :=
        (Real.continuous_exp.comp continuous_neg |>.mul hm_cont).integrableOn_Ioc
      dsimp only [B]
      rw [hsub, setIntegral_union hdisj measurableSet_Ioi h_ioc (hB_int (x + 1)),
        intervalIntegral.integral_of_le hw.2.le, add_comm]
    have hftc : HasDerivAt (fun w ↦ B (x + 1) + ∫ y in w..(x + 1), Real.exp (-y) * m y)
        (-Real.exp (-z) * m z) z := by
      have hf : Continuous fun y : ℝ ↦ Real.exp (-y) * m y :=
        (Real.continuous_exp.comp continuous_neg).mul hm_cont
      refine ((intervalIntegral.integral_hasDerivAt_left
        (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
        hf.continuousAt).const_add (B (x + 1))).congr_deriv ?_
      ring
    exact hftc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) heq)
  have hconv_d1 : ∀ z ∈ Ioo (x - 1) (x + 1),
      HasDerivAt (helmholtzConv m)
        (-(1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp z * B z) z := by
    intro z hz
    have h1 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.exp (-w))
        (-(1 / 2 : ℝ) * Real.exp (-z)) z := by
      refine ((hasDerivAt_neg z).exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.exp w) ((1 / 2 : ℝ) * Real.exp z) z :=
      (Real.hasDerivAt_exp z).const_mul (1 / 2 : ℝ)
    have hd : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.exp (-w) * A w +
        (1 / 2 : ℝ) * Real.exp w * B w) _ z :=
      (h1.fun_mul (hA_deriv z hz)).add (h2.fun_mul (hB_deriv z hz))
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ hconv_split w)).congr_deriv ?_
    have hexp_cancel : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      -(1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp (-z) * (Real.exp z * m z) +
          ((1 / 2 : ℝ) * Real.exp z * B z + (1 / 2 : ℝ) * Real.exp z * (-Real.exp (-z) * m z))
        = -(1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp z * B z +
            (1 / 2 : ℝ) * (Real.exp (-z) * Real.exp z) * m z -
            (1 / 2 : ℝ) * (Real.exp (-z) * Real.exp z) * m z := by ring
      _ = -(1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp z * B z := by
            rw [hexp_cancel]; ring
  have hx_mem : x ∈ Ioo (x - 1) (x + 1) := by constructor <;> linarith
  have hev_d1 : deriv (helmholtzConv m) =ᶠ[𝓝 x]
      fun z ↦ -(1 / 2 : ℝ) * Real.exp (-z) * A z + (1 / 2 : ℝ) * Real.exp z * B z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with z hz
    exact (hconv_d1 z hz).deriv
  have h1 : HasDerivAt (fun w ↦ -(1 / 2 : ℝ) * Real.exp (-w))
      ((1 / 2 : ℝ) * Real.exp (-x)) x := by
    refine ((hasDerivAt_neg x).exp.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Real.exp w) ((1 / 2 : ℝ) * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
  have hd2 : HasDerivAt (fun w ↦ -(1 / 2 : ℝ) * Real.exp (-w) * A w +
      (1 / 2 : ℝ) * Real.exp w * B w) _ x :=
    (h1.fun_mul (hA_deriv x hx_mem)).add (h2.fun_mul (hB_deriv x hx_mem))
  have hconv_d2 : deriv (deriv (helmholtzConv m)) x = helmholtzConv m x - m x := by
    rw [hev_d1.deriv_eq, hd2.deriv, hconv_split x]
    have hexp_cancel : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      (1 / 2 : ℝ) * Real.exp (-x) * A x + -(1 / 2 : ℝ) * Real.exp (-x) * (Real.exp x * m x) +
          ((1 / 2 : ℝ) * Real.exp x * B x + (1 / 2 : ℝ) * Real.exp x * (-Real.exp (-x) * m x))
        = (1 / 2 : ℝ) * Real.exp (-x) * A x + (1 / 2 : ℝ) * Real.exp x * B x -
            (Real.exp (-x) * Real.exp x) * m x := by ring
      _ = (1 / 2 : ℝ) * Real.exp (-x) * A x + (1 / 2 : ℝ) * Real.exp x * B x - m x := by
            rw [hexp_cancel, one_mul]
  rw [momentumDensity_def, hconv_d2]
  ring

end Papers.arxiv_2201_00265

end
