module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2201_00265.Introduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4: Cubic Peakon Equations (FORQ / Modified Camassa–Holm and Novikov Equations)

Formalizes Section 4 (Conclusions) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`).

## Main declarations

* `forqResidual`, `IsFORQSolOn`, `IsFORQSol`, `forqResidual_eq_expanded`, `isFORQSol_const`,
  `isFORQSol_exp`, `forqResidual_cubicScaling`, `isFORQSolOn_cubicScaledField`,
  `isFORQSol_cubicScaledField`: the FORQ / modified Camassa–Holm equation
  $m_t + (m (u^2 - u_x^2))_x = 0$, guarded by pointwise differentiability,
  with explicit solutions and cubic scaling invariance
  $u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$.
* `novikovResidual`, `IsNovikovSolOn`, `IsNovikovSol`, `novikovConservation_rpow_eq`,
  `novikov_eq_iff_conservation_law`, `isNovikovSol_const`, `isNovikovSol_exp`,
  `novikovResidual_cubicScaling`, `isNovikovSolOn_cubicScaledField`,
  `isNovikovSol_cubicScaledField`: Novikov's equation $m_t + u^2 m_x + 3 u u_x m = 0$, $m^{2/3}$
  conservation law, explicit solutions, and cubic scaling invariance.
* `cubicSimilarityField`, `forqSimilarityODE`, `novikovSimilarityODE`,
  `forqResidual_cubicSimilarityField`, `novikovResidual_cubicSimilarityField`,
  `isFORQSolOn_cubicSimilarityField`, `isNovikovSolOn_cubicSimilarityField`: scaling similarity
  reduction $u(x, t) = t^{-1/2} U(x + a \log t)$ to third-order ODEs and $C^3$ solution lift.

## Source correspondence (`main.tex`, `arXiv:2201.00265v5`)

*  (eq. 4.1, lines 1134–1137): FORQ residual, solutions, scaling, and ODE lift.
*  (eq. 4.2, lines 1139–1143): Novikov residual, conservation law, scaling, ODE lift.

## Formalization Notes

None in Section 4.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2201_00265

/-! ### 4.1 The FORQ / modified Camassa–Holm equation -/

/-- Pointwise residual of the Fokas–Olver–Rosenau–Qiao (FORQ / modified Camassa–Holm) equation
$m_t + \bigl(m (u^2 - u_x^2)\bigr)_x = 0$ with $m = u - u_{xx}$. -/
def forqResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let m := fun y s ↦ spacetimeMomentum u y s
  deriv (m x) t + deriv (fun y ↦ m y t * ((u y t) ^ 2 - (deriv (fun z ↦ u z t) y) ^ 2)) x

/-- Definitional formula for `forqResidual`. -/
theorem forqResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    forqResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        deriv (fun y ↦
          spacetimeMomentum u y t * ((u y t) ^ 2 - (deriv (fun z ↦ u z t) y) ^ 2)) x := by rfl

@[simp, grind =]
theorem forqResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    forqResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        deriv (fun y ↦
          spacetimeMomentum u y t * ((u y t) ^ 2 - (deriv (fun z ↦ u z t) y) ^ 2)) x := by rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the FORQ equation on
$S \subseteq \mathbb{R} \times \mathbb{R}$ if $u$ and $m = u - u_{xx}$
admit all derivatives appearing in and `forqResidual u x t = 0` for all
$(x, t) \in S$. -/
def IsFORQSolOn (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ S →
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
      forqResidual u x t = 0

/-- Definitional formula for `IsFORQSolOn`. -/
theorem isFORQSolOn_def (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsFORQSolOn u S =
      (∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          forqResidual u x t = 0) := by rfl

@[simp, grind =]
theorem isFORQSolOn_iff {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsFORQSolOn u S ↔
      ∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          forqResidual u x t = 0 := by exact Iff.rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the FORQ equation
globally if $u$ and $m = u - u_{xx}$ admit all derivatives appearing in and `forqResidual u x t
= 0` for all $x, t \in \mathbb{R}$. -/
def IsFORQSol (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
      forqResidual u x t = 0

/-- Definitional formula for `IsFORQSol`. -/
theorem isFORQSol_def (u : ℝ → ℝ → ℝ) :
    IsFORQSol u =
      (∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          forqResidual u x t = 0) := by rfl

@[simp, grind =]
theorem isFORQSol_iff {u : ℝ → ℝ → ℝ} :
    IsFORQSol u ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          forqResidual u x t = 0 := by exact Iff.rfl

/-- Expanded form of the FORQ equation: for $m = u - u_{xx}$,
$m_t + (m (u^2 - u_x^2))_x = m_t + (u^2 - u_x^2) m_x + 2 u_x m^2$. -/
theorem forqResidual_eq_expanded (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hm : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x)
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hux : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) :
    let m := spacetimeMomentum u x t
    let ux := deriv (fun y ↦ u y t) x
    forqResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        ((u x t) ^ 2 - ux ^ 2) * deriv (fun y ↦ spacetimeMomentum u y t) x +
        2 * ux * m ^ 2 := by
  intro m ux
  have hflux :
      HasDerivAt (fun y ↦ (u y t) ^ 2 - (deriv (fun z ↦ u z t) y) ^ 2)
        (2 * u x t * deriv (fun y ↦ u y t) x -
          2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x) x := by
    refine ((hu.hasDerivAt.pow 2).sub (hux.hasDerivAt.pow 2)).congr_deriv ?_
    simp
  have hprod := hm.hasDerivAt.fun_mul hflux
  rw [forqResidual_def, hprod.deriv, spacetimeMomentum_apply]
  dsimp only [m, ux]
  rw [spacetimeMomentum_apply]
  ring

private lemma spacetimeMomentum_exp (a : ℝ → ℝ) (y s : ℝ) :
    spacetimeMomentum (fun z s' ↦ a s' * Real.exp z) y s = 0 := by
  have h1 : deriv (fun z ↦ a s * Real.exp z) = fun z ↦ a s * Real.exp z :=
    funext fun z ↦ ((Real.hasDerivAt_exp z).const_mul (a s)).deriv
  have h2 : deriv (deriv (fun z ↦ a s * Real.exp z)) y = a s * Real.exp y := by
    rw [h1]; exact ((Real.hasDerivAt_exp y).const_mul (a s)).deriv
  rw [spacetimeMomentum_apply, h2, sub_self]

/-- Any spatially and temporally constant field $u(x, t) = c$ solves the FORQ equation. -/
theorem isFORQSol_const (c : ℝ) : IsFORQSol (fun _ _ ↦ c) := by
  intro x t
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  have hm : ∀ y s : ℝ, spacetimeMomentum (fun _ _ ↦ c) y s = c := fun y s ↦ by
    simp [spacetimeMomentum_apply]
  refine ⟨differentiableAt_const c, ?_, ?_, ?_, by simp [spacetimeMomentum_apply]⟩
  · rw [hd]; exact differentiableAt_const 0
  · simp_rw [hm]; exact differentiableAt_const c
  · simp_rw [hm]; exact differentiableAt_const c

/-- Any exponential profile $u(x, t) = a(t) e^x$ lies in the kernel of $1 - D_x^2$, so its
momentum density vanishes identically and it solves the FORQ equation. -/
theorem isFORQSol_exp (a : ℝ → ℝ) :
    IsFORQSol (fun x t ↦ a t * Real.exp x) := by
  intro x t
  have h1 : deriv (fun y ↦ a t * Real.exp y) = fun y ↦ a t * Real.exp y :=
    funext fun y ↦ ((Real.hasDerivAt_exp y).const_mul (a t)).deriv
  refine ⟨Real.differentiableAt_exp.const_mul (a t), ?_, ?_, ?_, by simp⟩
  · rw [h1]; exact Real.differentiableAt_exp.const_mul (a t)
  · simp_rw [spacetimeMomentum_exp]; exact differentiableAt_const 0
  · simp_rw [spacetimeMomentum_exp]; exact differentiableAt_const 0

/-! ### 4.2 Novikov's equation and its $m^{2/3}$ conservation law -/

/-- Pointwise residual of Novikov's integrable cubic peakon equation
$m_t + u^2 m_x + 3 u u_x m = 0$ with $m = u - u_{xx}$. -/
def novikovResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let m := fun y s ↦ spacetimeMomentum u y s
  deriv (m x) t + (u x t) ^ 2 * deriv (fun y ↦ m y t) x +
    3 * u x t * deriv (fun z ↦ u z t) x * m x t

/-- Definitional formula for `novikovResidual`. -/
theorem novikovResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    novikovResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        (u x t) ^ 2 * deriv (fun y ↦ spacetimeMomentum u y t) x +
        3 * u x t * deriv (fun z ↦ u z t) x * spacetimeMomentum u x t := by rfl

@[simp, grind =]
theorem novikovResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    novikovResidual u x t =
      deriv (fun s ↦ spacetimeMomentum u x s) t +
        (u x t) ^ 2 * deriv (fun y ↦ spacetimeMomentum u y t) x +
        3 * u x t * deriv (fun z ↦ u z t) x * spacetimeMomentum u x t := by rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves Novikov's equation on
$S \subseteq \mathbb{R} \times \mathbb{R}$ if $u$ and $m = u - u_{xx}$
admit all derivatives appearing in and `novikovResidual u x t = 0` for all
$(x, t) \in S$. -/
def IsNovikovSolOn (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ S →
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
      novikovResidual u x t = 0

/-- Definitional formula for `IsNovikovSolOn`. -/
theorem isNovikovSolOn_def (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsNovikovSolOn u S =
      (∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          novikovResidual u x t = 0) := by rfl

@[simp, grind =]
theorem isNovikovSolOn_iff {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsNovikovSolOn u S ↔
      ∀ x t : ℝ, (x, t) ∈ S →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          novikovResidual u x t = 0 := by exact Iff.rfl

/-- A velocity field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves Novikov's equation
globally if $u$ and $m = u - u_{xx}$ admit all derivatives appearing in and `novikovResidual u x
t = 0` for all $x, t \in \mathbb{R}$. -/
def IsNovikovSol (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
      novikovResidual u x t = 0

/-- Definitional formula for `IsNovikovSol`. -/
theorem isNovikovSol_def (u : ℝ → ℝ → ℝ) :
    IsNovikovSol u =
      (∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          novikovResidual u x t = 0) := by rfl

@[simp, grind =]
theorem isNovikovSol_iff {u : ℝ → ℝ → ℝ} :
    IsNovikovSol u ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x ∧
          novikovResidual u x t = 0 := by exact Iff.rfl

/-- **Two-thirds conservation law for Novikov's equation**: when $m = u - u_{xx} > 0$,
$(m^{2/3})_t + (u^2 m^{2/3})_x = \frac{2}{3} m^{-1/3} (m_t + u^2 m_x + 3 u u_x m)$. -/
theorem novikovConservation_rpow_eq (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hm_pos : 0 < spacetimeMomentum u x t)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t)
    (hmx : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    let m := fun y s ↦ spacetimeMomentum u y s
    deriv (fun s ↦ (m x s) ^ (2 / 3 : ℝ)) t +
        deriv (fun y ↦ (u y t) ^ 2 * (m y t) ^ (2 / 3 : ℝ)) x =
      (2 / 3 : ℝ) * (m x t) ^ (-1 / 3 : ℝ) * novikovResidual u x t := by
  intro m
  have hm_ne : m x t ≠ 0 := hm_pos.ne'
  have hdt : HasDerivAt (fun s ↦ (m x s) ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * (m x t) ^ (2 / 3 - 1 : ℝ) * deriv (fun s ↦ m x s) t) t :=
    (hmt.hasDerivAt.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hm_ne)).congr_deriv (by ring)
  have hdm_x : HasDerivAt (fun y ↦ (m y t) ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * (m x t) ^ (2 / 3 - 1 : ℝ) * deriv (fun y ↦ m y t) x) x :=
    (hmx.hasDerivAt.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hm_ne)).congr_deriv (by ring)
  have hdx := (hux.hasDerivAt.fun_pow 2).fun_mul hdm_x
  have hexp : (2 / 3 - 1 : ℝ) = (-1 / 3 : ℝ) := by norm_num
  have hpow : (m x t) ^ (2 / 3 : ℝ) = (m x t) ^ (-1 / 3 : ℝ) * m x t := by
    rw [← Real.rpow_add_one hm_ne]
    congr 2; norm_num
  rw [hdt.deriv, hdx.deriv, hexp, hpow, novikovResidual_def]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- When $m(x, t) = (u - u_{xx})(x, t) > 0$, Novikov's equation holds at $(x, t)$ if and only if
the conservation law $(m^{2/3})_t + (u^2 m^{2/3})_x = 0$ holds at $(x, t)$. -/
theorem novikov_eq_iff_conservation_law (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hm_pos : 0 < spacetimeMomentum u x t)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) t)
    (hmx : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    novikovResidual u x t = 0 ↔
      deriv (fun s ↦ (spacetimeMomentum u x s) ^ (2 / 3 : ℝ)) t +
        deriv (fun y ↦ (u y t) ^ 2 * (spacetimeMomentum u y t) ^ (2 / 3 : ℝ)) x = 0 := by
  rw [novikovConservation_rpow_eq u x t hm_pos hmt hmx hux, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hm_pos (-1 / 3 : ℝ)).ne'),
    eq_comm]

/-- Any spatially and temporally constant field $u(x, t) = c$ solves Novikov's equation, providing
a global positive-momentum ($m = c > 0$) solution for $c > 0$. -/
theorem isNovikovSol_const (c : ℝ) : IsNovikovSol (fun _ _ ↦ c) := by
  intro x t
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  have hm : ∀ y s : ℝ, spacetimeMomentum (fun _ _ ↦ c) y s = c := fun y s ↦ by
    simp [spacetimeMomentum_apply]
  refine ⟨differentiableAt_const c, ?_, ?_, ?_, by simp [spacetimeMomentum_apply]⟩
  · rw [hd]; exact differentiableAt_const 0
  · simp_rw [hm]; exact differentiableAt_const c
  · simp_rw [hm]; exact differentiableAt_const c

/-- Any exponential profile $u(x, t) = a(t) e^x$ has vanishing momentum density and solves Novikov's
equation globally. -/
theorem isNovikovSol_exp (a : ℝ → ℝ) :
    IsNovikovSol (fun x t ↦ a t * Real.exp x) := by
  intro x t
  have h1 : deriv (fun y ↦ a t * Real.exp y) = fun y ↦ a t * Real.exp y :=
    funext fun y ↦ ((Real.hasDerivAt_exp y).const_mul (a t)).deriv
  refine ⟨Real.differentiableAt_exp.const_mul (a t), ?_, ?_, ?_, by simp⟩
  · rw [h1]; exact Real.differentiableAt_exp.const_mul (a t)
  · simp_rw [spacetimeMomentum_exp]; exact differentiableAt_const 0
  · simp_rw [spacetimeMomentum_exp]; exact differentiableAt_const 0

/-! ### 4.3 Cubic scaling symmetry and similarity reduction ansatz -/

/-- The cubic scaling action $u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ preserving both the
FORQ and Novikov equations. -/
def cubicScaledField (lam : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  lam ^ (1 / 2 : ℝ) * u x (lam * t)

/-- Definitional formula for `cubicScaledField`. -/
theorem cubicScaledField_def (lam : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cubicScaledField lam u x t = lam ^ (1 / 2 : ℝ) * u x (lam * t) := by rfl

@[simp, grind =]
theorem cubicScaledField_apply (lam : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cubicScaledField lam u x t = lam ^ (1 / 2 : ℝ) * u x (lam * t) := by rfl

private lemma spacetimeMomentum_cubicScaledField (lam : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum (cubicScaledField lam u) x t =
      lam ^ (1 / 2 : ℝ) * spacetimeMomentum u x (lam * t) := by
  have h1 : deriv (fun y ↦ cubicScaledField lam u y t) =
      fun y ↦ lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) y :=
    funext fun _ ↦ by simp only [cubicScaledField_apply]; exact deriv_const_mul_field _
  have h2 : deriv (deriv (fun y ↦ cubicScaledField lam u y t)) x =
      lam ^ (1 / 2 : ℝ) * deriv (deriv (fun z ↦ u z (lam * t))) x := by
    rw [h1]; exact deriv_const_mul_field _
  rw [spacetimeMomentum_apply, spacetimeMomentum_apply, cubicScaledField_apply, h2, mul_sub]

private lemma deriv_spacetimeMomentum_cubicScaledField_t {lam : ℝ}
    (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) (lam * t)) :
    deriv (fun s ↦ spacetimeMomentum (cubicScaledField lam u) x s) t =
      lam ^ (1 / 2 : ℝ) * lam * deriv (fun s ↦ spacetimeMomentum u x s) (lam * t) := by
  have heq : (fun s ↦ spacetimeMomentum (cubicScaledField lam u) x s) =
      fun s ↦ lam ^ (1 / 2 : ℝ) * spacetimeMomentum u x (lam * s) :=
    funext fun s ↦ spacetimeMomentum_cubicScaledField lam u x s
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id' t).const_mul lam
  have hcomp : HasDerivAt (fun s ↦ spacetimeMomentum u x (lam * s))
      (deriv (fun s ↦ spacetimeMomentum u x s) (lam * t) * lam) t := by
    simpa [Function.comp_def] using hmt.hasDerivAt.comp t hlin
  rw [heq, (hcomp.const_mul (lam ^ (1 / 2 : ℝ))).deriv]
  ring

private lemma rpow_one_half_mul_self {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (1 / 2 : ℝ) * lam = lam ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_add_one hlam.ne']
  norm_num

private lemma rpow_one_half_pow_three {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ (1 / 2 : ℝ)) ^ 3 = lam ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  norm_num

/-- **Cubic scaling covariance of the FORQ equation**: if $\lambda > 0$, then
$u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ scales the FORQ residual by $\lambda^{3/2}$. -/
theorem forqResidual_cubicScaling {lam : ℝ} (hlam : 0 < lam) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) (lam * t)) :
    forqResidual (cubicScaledField lam u) x t =
      lam ^ (3 / 2 : ℝ) * forqResidual u x (lam * t) := by
  have hux : ∀ y, deriv (fun z ↦ cubicScaledField lam u z t) y =
      lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) y :=
    fun _ ↦ by simp only [cubicScaledField_apply]; exact deriv_const_mul_field _
  have hflux_fn :
      (fun y ↦ spacetimeMomentum (cubicScaledField lam u) y t *
          ((cubicScaledField lam u y t) ^ 2 -
            (deriv (fun z ↦ cubicScaledField lam u z t) y) ^ 2)) =
        fun y ↦ lam ^ (3 / 2 : ℝ) *
          (spacetimeMomentum u y (lam * t) *
            ((u y (lam * t)) ^ 2 - (deriv (fun z ↦ u z (lam * t)) y) ^ 2)) := by
    ext y
    rw [spacetimeMomentum_cubicScaledField, cubicScaledField_apply, hux y]
    have hpow :
        lam ^ (1 / 2 : ℝ) * spacetimeMomentum u y (lam * t) *
            ((lam ^ (1 / 2 : ℝ) * u y (lam * t)) ^ 2 -
              (lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) y) ^ 2) =
          (lam ^ (1 / 2 : ℝ)) ^ 3 *
            (spacetimeMomentum u y (lam * t) *
              ((u y (lam * t)) ^ 2 - (deriv (fun z ↦ u z (lam * t)) y) ^ 2)) := by ring
    rw [hpow, rpow_one_half_pow_three hlam]
  rw [forqResidual_def, deriv_spacetimeMomentum_cubicScaledField_t u x t hmt,
    rpow_one_half_mul_self hlam, hflux_fn, deriv_const_mul_field, forqResidual_def]
  ring

/-- **Cubic scaling covariance of Novikov's equation**: if $\lambda > 0$, then
$u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ scales Novikov's residual by $\lambda^{3/2}$. -/
theorem novikovResidual_cubicScaling {lam : ℝ} (hlam : 0 < lam) (u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) (lam * t)) :
    novikovResidual (cubicScaledField lam u) x t =
      lam ^ (3 / 2 : ℝ) * novikovResidual u x (lam * t) := by
  have hux : deriv (fun z ↦ cubicScaledField lam u z t) x =
      lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) x := by
    simp only [cubicScaledField_apply]; exact deriv_const_mul_field _
  have hmx : deriv (fun y ↦ spacetimeMomentum (cubicScaledField lam u) y t) x =
      lam ^ (1 / 2 : ℝ) * deriv (fun y ↦ spacetimeMomentum u y (lam * t)) x := by
    have heq : (fun y ↦ spacetimeMomentum (cubicScaledField lam u) y t) =
        fun y ↦ lam ^ (1 / 2 : ℝ) * spacetimeMomentum u y (lam * t) :=
      funext fun y ↦ spacetimeMomentum_cubicScaledField lam u y t
    rw [heq]; exact deriv_const_mul_field _
  rw [novikovResidual_def, deriv_spacetimeMomentum_cubicScaledField_t u x t hmt,
    rpow_one_half_mul_self hlam, cubicScaledField_apply, hux, hmx,
    spacetimeMomentum_cubicScaledField, novikovResidual_def]
  have halg :
      lam ^ (3 / 2 : ℝ) * deriv (fun s ↦ spacetimeMomentum u x s) (lam * t) +
          (lam ^ (1 / 2 : ℝ) * u x (lam * t)) ^ 2 *
            (lam ^ (1 / 2 : ℝ) * deriv (fun y ↦ spacetimeMomentum u y (lam * t)) x) +
          3 * (lam ^ (1 / 2 : ℝ) * u x (lam * t)) *
            (lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) x) *
            (lam ^ (1 / 2 : ℝ) * spacetimeMomentum u x (lam * t)) =
        lam ^ (3 / 2 : ℝ) * deriv (fun s ↦ spacetimeMomentum u x s) (lam * t) +
          (lam ^ (1 / 2 : ℝ)) ^ 3 *
            ((u x (lam * t)) ^ 2 * deriv (fun y ↦ spacetimeMomentum u y (lam * t)) x +
              3 * u x (lam * t) * deriv (fun z ↦ u z (lam * t)) x *
                spacetimeMomentum u x (lam * t)) := by ring
  rw [halg, rpow_one_half_pow_three hlam]
  ring

private lemma cubicScaledField_derivs {lam : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u y (lam * t)) x)
    (huxx : DifferentiableAt ℝ (deriv (fun y ↦ u y (lam * t))) x)
    (hmt : DifferentiableAt ℝ (fun s ↦ spacetimeMomentum u x s) (lam * t))
    (hmx : DifferentiableAt ℝ (fun y ↦ spacetimeMomentum u y (lam * t)) x) :
    DifferentiableAt ℝ (fun y ↦ cubicScaledField lam u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ cubicScaledField lam u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum (cubicScaledField lam u) x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum (cubicScaledField lam u) y t) x := by
  have h1 : deriv (fun y ↦ cubicScaledField lam u y t) =
      fun y ↦ lam ^ (1 / 2 : ℝ) * deriv (fun z ↦ u z (lam * t)) y :=
    funext fun _ ↦ by simp only [cubicScaledField_apply]; exact deriv_const_mul_field _
  have hm_t : (fun s ↦ spacetimeMomentum (cubicScaledField lam u) x s) =
      fun s ↦ lam ^ (1 / 2 : ℝ) * spacetimeMomentum u x (lam * s) :=
    funext fun s ↦ spacetimeMomentum_cubicScaledField lam u x s
  have hm_x : (fun y ↦ spacetimeMomentum (cubicScaledField lam u) y t) =
      fun y ↦ lam ^ (1 / 2 : ℝ) * spacetimeMomentum u y (lam * t) :=
    funext fun y ↦ spacetimeMomentum_cubicScaledField lam u y t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cubicScaledField_apply] using hux.const_mul (lam ^ (1 / 2 : ℝ))
  · rw [h1]; exact huxx.const_mul _
  · rw [hm_t]; exact (hmt.comp t (differentiableAt_id.const_mul lam)).const_mul _
  · rw [hm_x]; exact hmx.const_mul _

/-- **Cubic scaling invariance of FORQ solutions**: if $\lambda > 0$ and $u$ solves the FORQ
equation on $\{(x, \lambda t) \mid (x, t) \in S\}$, then
$u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ solves the FORQ equation on $S$. -/
theorem isFORQSolOn_cubicScaledField {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)}
    (hu : IsFORQSolOn u ((fun p : ℝ × ℝ ↦ (p.1, lam * p.2)) '' S)) :
    IsFORQSolOn (cubicScaledField lam u) S := by
  intro x t hxt
  rcases hu x (lam * t) ⟨(x, t), hxt, rfl⟩ with ⟨hux, huxx, hmt, hmx, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := cubicScaledField_derivs hux huxx hmt hmx
  exact ⟨h1, h2, h3, h4, by rw [forqResidual_cubicScaling hlam u x t hmt, hres, mul_zero]⟩

/-- **Global cubic scaling invariance of FORQ solutions**: if $\lambda > 0$ and $u$ solves the
FORQ equation globally, then $u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ also solves the
FORQ equation globally. -/
theorem isFORQSol_cubicScaledField {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ → ℝ}
    (hu : IsFORQSol u) : IsFORQSol (cubicScaledField lam u) := by
  intro x t
  rcases hu x (lam * t) with ⟨hux, huxx, hmt, hmx, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := cubicScaledField_derivs hux huxx hmt hmx
  exact ⟨h1, h2, h3, h4, by rw [forqResidual_cubicScaling hlam u x t hmt, hres, mul_zero]⟩

/-- **Cubic scaling invariance of Novikov solutions**: if $\lambda > 0$ and $u$ solves Novikov's
equation on $\{(x, \lambda t) \mid (x, t) \in S\}$, then
$u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ solves Novikov's equation on $S$. -/
theorem isNovikovSolOn_cubicScaledField {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ)}
    (hu : IsNovikovSolOn u ((fun p : ℝ × ℝ ↦ (p.1, lam * p.2)) '' S)) :
    IsNovikovSolOn (cubicScaledField lam u) S := by
  intro x t hxt
  rcases hu x (lam * t) ⟨(x, t), hxt, rfl⟩ with ⟨hux, huxx, hmt, hmx, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := cubicScaledField_derivs hux huxx hmt hmx
  exact ⟨h1, h2, h3, h4, by rw [novikovResidual_cubicScaling hlam u x t hmt, hres, mul_zero]⟩

/-- **Global cubic scaling invariance of Novikov solutions**: if $\lambda > 0$ and $u$ solves
Novikov's equation globally, then $u_\lambda(x, t) = \lambda^{1/2} u(x, \lambda t)$ also solves
Novikov's equation globally. -/
theorem isNovikovSol_cubicScaledField {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ → ℝ}
    (hu : IsNovikovSol u) : IsNovikovSol (cubicScaledField lam u) := by
  intro x t
  rcases hu x (lam * t) with ⟨hux, huxx, hmt, hmx, hres⟩
  obtain ⟨h1, h2, h3, h4⟩ := cubicScaledField_derivs hux huxx hmt hmx
  exact ⟨h1, h2, h3, h4, by rw [novikovResidual_cubicScaling hlam u x t hmt, hres, mul_zero]⟩

/-- Scaling similarity ansatz $u(x, t) = t^{-1/2} U(x + a \log t)$ adapted to the cubic scaling
invariance of the FORQ and Novikov equations. -/
def cubicSimilarityField (a : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-1 / 2 : ℝ) * U (x + a * Real.log t)

/-- Definitional formula for `cubicSimilarityField`. -/
theorem cubicSimilarityField_def (a : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    cubicSimilarityField a U x t = t ^ (-1 / 2 : ℝ) * U (x + a * Real.log t) := by rfl

@[simp, grind =]
theorem cubicSimilarityField_apply (a : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    cubicSimilarityField a U x t = t ^ (-1 / 2 : ℝ) * U (x + a * Real.log t) := by rfl

/-- Reduced autonomous third-order ODE residual
$-\frac{1}{2} M + a M' + \bigl(M (U^2 - (U')^2)\bigr)'$ with $M = U - U''$ for the FORQ
scaling similarity reduction. -/
def forqSimilarityODE (a : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
    deriv (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2)) z

/-- Definitional formula for `forqSimilarityODE`. -/
theorem forqSimilarityODE_def (a : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    forqSimilarityODE a U z =
      -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
        deriv (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2)) z := by rfl

@[simp, grind =]
theorem forqSimilarityODE_apply (a : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    forqSimilarityODE a U z =
      -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
        deriv (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2)) z := by rfl

/-- Reduced autonomous third-order ODE residual
$-\frac{1}{2} M + a M' + U^2 M' + 3 U U' M$ with $M = U - U''$ for Novikov's scaling
similarity reduction. -/
def novikovSimilarityODE (a : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
    (U z) ^ 2 * deriv (momentumDensity U) z + 3 * U z * deriv U z * momentumDensity U z

/-- Definitional formula for `novikovSimilarityODE`. -/
theorem novikovSimilarityODE_def (a : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    novikovSimilarityODE a U z =
      -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
        (U z) ^ 2 * deriv (momentumDensity U) z + 3 * U z * deriv U z * momentumDensity U z := by
  rfl

@[simp, grind =]
theorem novikovSimilarityODE_apply (a : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    novikovSimilarityODE a U z =
      -(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z +
        (U z) ^ 2 * deriv (momentumDensity U) z + 3 * U z * deriv U z * momentumDensity U z := by
  rfl

private lemma deriv_shift_comp {f : ℝ → ℝ} {c x : ℝ} (hf : DifferentiableAt ℝ f (x + c)) :
    deriv (fun y ↦ f (y + c)) x = deriv f (x + c) := by
  have hc : HasDerivAt (fun y : ℝ ↦ y + c) 1 x := (hasDerivAt_id' x).add_const c
  simpa [Function.comp_def] using (hf.hasDerivAt.comp x hc).deriv

private lemma spacetimeMomentum_cubicSimilarityField {a : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y) :
    spacetimeMomentum (cubicSimilarityField a U) x t =
      t ^ (-1 / 2 : ℝ) * momentumDensity U (x + a * Real.log t) := by
  have h1 : deriv (fun y ↦ cubicSimilarityField a U y t) =
      fun y ↦ t ^ (-1 / 2 : ℝ) * deriv U (y + a * Real.log t) := funext fun y ↦ by
    simp only [cubicSimilarityField_apply]
    rw [deriv_const_mul_field, deriv_shift_comp (hU (y + a * Real.log t))]
  have h2 : deriv (deriv (fun y ↦ cubicSimilarityField a U y t)) x =
      t ^ (-1 / 2 : ℝ) * deriv (deriv U) (x + a * Real.log t) := by
    rw [h1, deriv_const_mul_field, deriv_shift_comp (hU' (x + a * Real.log t))]
  rw [spacetimeMomentum_apply, cubicSimilarityField_apply, h2, momentumDensity_apply, mul_sub]

private lemma hasDerivAt_cubicSimilarityField_m_t {a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hM : DifferentiableAt ℝ (momentumDensity U) (x + a * Real.log t)) :
    HasDerivAt (fun s ↦ spacetimeMomentum (cubicSimilarityField a U) x s)
      (t ^ (-3 / 2 : ℝ) *
        (-(1 / 2 : ℝ) * momentumDensity U (x + a * Real.log t) +
          a * deriv (momentumDensity U) (x + a * Real.log t))) t := by
  have heq : (fun s ↦ spacetimeMomentum (cubicSimilarityField a U) x s) =
      fun s ↦ s ^ (-1 / 2 : ℝ) * momentumDensity U (x + a * Real.log s) :=
    funext fun _ ↦ spacetimeMomentum_cubicSimilarityField hU hU'
  have htpow : HasDerivAt (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) t := by
    have hd := (hasDerivAt_id' t).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')
    rwa [one_mul, show (-1 / 2 - 1 : ℝ) = (-3 / 2 : ℝ) by norm_num] at hd
  have hlog : HasDerivAt (fun s : ℝ ↦ x + a * Real.log s) (a * t⁻¹) t := by
    simpa [mul_comm] using ((Real.hasDerivAt_log ht.ne').const_mul a).const_add x
  have hMc : HasDerivAt (fun s ↦ momentumDensity U (x + a * Real.log s))
      (deriv (momentumDensity U) (x + a * Real.log t) * (a * t⁻¹)) t := by
    simpa [Function.comp_def] using hM.hasDerivAt.comp t hlog
  have hpow2 : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
  rw [heq]
  refine (htpow.fun_mul hMc).congr_deriv ?_
  have halg :
      (-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) * momentumDensity U (x + a * Real.log t) +
          t ^ (-1 / 2 : ℝ) * (deriv (momentumDensity U) (x + a * Real.log t) * (a * t⁻¹)) =
        t ^ (-3 / 2 : ℝ) * (-(1 / 2 : ℝ) * momentumDensity U (x + a * Real.log t)) +
          (t ^ (-1 / 2 : ℝ) * t⁻¹) * (a * deriv (momentumDensity U) (x + a * Real.log t)) := by
    ring
  rw [halg, hpow2]; ring

private lemma rpow_neg_one_half_cube {t : ℝ} (ht : 0 < t) :
    (t ^ (-1 / 2 : ℝ)) ^ 3 = t ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

/-- **Scaling similarity reduction of the FORQ equation**: for $t > 0$, substituting
$u(x, t) = t^{-1/2} U(x + a \log t)$ reduces `forqResidual u x t` to
$t^{-3/2} \cdot \mathrm{forqSimilarityODE}\,a\,U\,(x + a \log t)$. -/
theorem forqResidual_cubicSimilarityField {a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hM : DifferentiableAt ℝ (momentumDensity U) (x + a * Real.log t))
    (hF : DifferentiableAt ℝ (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2))
      (x + a * Real.log t)) :
    forqResidual (cubicSimilarityField a U) x t =
      t ^ (-3 / 2 : ℝ) * forqSimilarityODE a U (x + a * Real.log t) := by
  have hflux_fn :
      (fun y ↦ spacetimeMomentum (cubicSimilarityField a U) y t *
          ((cubicSimilarityField a U y t) ^ 2 -
            (deriv (fun z ↦ cubicSimilarityField a U z t) y) ^ 2)) =
        fun y ↦ t ^ (-3 / 2 : ℝ) *
          (momentumDensity U (y + a * Real.log t) *
            ((U (y + a * Real.log t)) ^ 2 - (deriv U (y + a * Real.log t)) ^ 2)) := by
    ext y
    have hux : deriv (fun z ↦ cubicSimilarityField a U z t) y =
        t ^ (-1 / 2 : ℝ) * deriv U (y + a * Real.log t) := by
      simp only [cubicSimilarityField_apply]
      rw [deriv_const_mul_field, deriv_shift_comp (hU (y + a * Real.log t))]
    rw [spacetimeMomentum_cubicSimilarityField hU hU', cubicSimilarityField_apply, hux]
    have hpow :
        t ^ (-1 / 2 : ℝ) * momentumDensity U (y + a * Real.log t) *
            ((t ^ (-1 / 2 : ℝ) * U (y + a * Real.log t)) ^ 2 -
              (t ^ (-1 / 2 : ℝ) * deriv U (y + a * Real.log t)) ^ 2) =
          (t ^ (-1 / 2 : ℝ)) ^ 3 *
            (momentumDensity U (y + a * Real.log t) *
              ((U (y + a * Real.log t)) ^ 2 - (deriv U (y + a * Real.log t)) ^ 2)) := by ring
    rw [hpow, rpow_neg_one_half_cube ht]
  rw [forqResidual_def, (hasDerivAt_cubicSimilarityField_m_t ht hU hU' hM).deriv, hflux_fn,
    deriv_const_mul_field, deriv_shift_comp hF, forqSimilarityODE_def]
  ring

/-- **Scaling similarity reduction of Novikov's equation**: for $t > 0$, substituting
$u(x, t) = t^{-1/2} U(x + a \log t)$ reduces `novikovResidual u x t` to
$t^{-3/2} \cdot \mathrm{novikovSimilarityODE}\,a\,U\,(x + a \log t)$. -/
theorem novikovResidual_cubicSimilarityField {a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hM : DifferentiableAt ℝ (momentumDensity U) (x + a * Real.log t)) :
    novikovResidual (cubicSimilarityField a U) x t =
      t ^ (-3 / 2 : ℝ) * novikovSimilarityODE a U (x + a * Real.log t) := by
  have hux : deriv (fun z ↦ cubicSimilarityField a U z t) x =
      t ^ (-1 / 2 : ℝ) * deriv U (x + a * Real.log t) := by
    simp only [cubicSimilarityField_apply]
    rw [deriv_const_mul_field, deriv_shift_comp (hU (x + a * Real.log t))]
  have hmx : deriv (fun y ↦ spacetimeMomentum (cubicSimilarityField a U) y t) x =
      t ^ (-1 / 2 : ℝ) * deriv (momentumDensity U) (x + a * Real.log t) := by
    have heq : (fun y ↦ spacetimeMomentum (cubicSimilarityField a U) y t) =
        fun y ↦ t ^ (-1 / 2 : ℝ) * momentumDensity U (y + a * Real.log t) :=
      funext fun _ ↦ spacetimeMomentum_cubicSimilarityField hU hU'
    rw [heq, deriv_const_mul_field, deriv_shift_comp hM]
  rw [novikovResidual_def, (hasDerivAt_cubicSimilarityField_m_t ht hU hU' hM).deriv,
    cubicSimilarityField_apply, hux, hmx, spacetimeMomentum_cubicSimilarityField hU hU',
    novikovSimilarityODE_def]
  set r := t ^ (-1 / 2 : ℝ)
  set z := x + a * Real.log t
  have hr : r ^ 3 = t ^ (-3 / 2 : ℝ) := rpow_neg_one_half_cube ht
  have halg :
      t ^ (-3 / 2 : ℝ) * (-(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z) +
          (r * U z) ^ 2 * (r * deriv (momentumDensity U) z) +
          3 * (r * U z) * (r * deriv U z) * (r * momentumDensity U z) =
        t ^ (-3 / 2 : ℝ) * (-(1 / 2 : ℝ) * momentumDensity U z + a * deriv (momentumDensity U) z) +
          r ^ 3 * ((U z) ^ 2 * deriv (momentumDensity U) z +
            3 * U z * deriv U z * momentumDensity U z) := by ring
  rw [halg, hr]
  ring

private lemma cubicSimilarityField_derivs {a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ContDiff ℝ 3 U) :
    (∀ y : ℝ, DifferentiableAt ℝ U y) ∧ (∀ y : ℝ, DifferentiableAt ℝ (deriv U) y) ∧
      DifferentiableAt ℝ (momentumDensity U) (x + a * Real.log t) ∧
      DifferentiableAt ℝ (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2))
        (x + a * Real.log t) ∧
      DifferentiableAt ℝ (fun y ↦ cubicSimilarityField a U y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ cubicSimilarityField a U y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ spacetimeMomentum (cubicSimilarityField a U) x s) t ∧
      DifferentiableAt ℝ (fun y ↦ spacetimeMomentum (cubicSimilarityField a U) y t) x := by
  have hU_diff : Differentiable ℝ U := hU.differentiable (by decide)
  have hU1 : ContDiff ℝ 2 (deriv U) := hU.deriv'
  have hU'_diff : Differentiable ℝ (deriv U) := hU1.differentiable (by decide)
  have hU''_diff : Differentiable ℝ (deriv (deriv U)) := hU1.deriv'.differentiable_one
  have hM_diff : Differentiable ℝ (momentumDensity U) := by
    rw [show momentumDensity U = fun w ↦ U w - deriv (deriv U) w from
      funext fun w ↦ momentumDensity_apply U w]
    exact hU_diff.sub hU''_diff
  have hF_diff : Differentiable ℝ
      (fun w ↦ momentumDensity U w * ((U w) ^ 2 - (deriv U w) ^ 2)) :=
    hM_diff.mul ((hU_diff.pow 2).sub (hU'_diff.pow 2))
  have h1 : deriv (fun y ↦ cubicSimilarityField a U y t) =
      fun y ↦ t ^ (-1 / 2 : ℝ) * deriv U (y + a * Real.log t) := funext fun y ↦ by
    simp only [cubicSimilarityField_apply]
    rw [deriv_const_mul_field, deriv_shift_comp (hU_diff _)]
  have hm_x : (fun y ↦ spacetimeMomentum (cubicSimilarityField a U) y t) =
      fun y ↦ t ^ (-1 / 2 : ℝ) * momentumDensity U (y + a * Real.log t) :=
    funext fun _ ↦ spacetimeMomentum_cubicSimilarityField (fun z ↦ hU_diff z) (fun z ↦ hU'_diff z)
  refine ⟨fun y ↦ hU_diff y, fun y ↦ hU'_diff y, hM_diff _, hF_diff _, ?_, ?_, ?_, ?_⟩
  · simp only [cubicSimilarityField_apply]
    exact ((hU_diff _).comp x (differentiableAt_id.add_const _)).const_mul _
  · rw [h1]; exact ((hU'_diff _).comp x (differentiableAt_id.add_const _)).const_mul _
  · exact (hasDerivAt_cubicSimilarityField_m_t ht (fun y ↦ hU_diff y) (fun y ↦ hU'_diff y)
      (hM_diff _)).differentiableAt
  · rw [hm_x]; exact ((hM_diff _).comp x (differentiableAt_id.add_const _)).const_mul _

/-- **Scaling similarity solutions of the FORQ equation**: if $S \subseteq \mathbb{R} \times
(0, \infty)$ and $U \in C^3(\mathbb{R})$ solves `forqSimilarityODE a U (x + a \log t) = 0` for
all $(x, t) \in S$, then $u(x, t) = t^{-1/2} U(x + a \log t)$ solves the FORQ equation on $S$.
-/
theorem isFORQSolOn_cubicSimilarityField {a : ℝ} {U : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ x t : ℝ, (x, t) ∈ S → 0 < t)
    (hU : ContDiff ℝ 3 U)
    (hODE : ∀ x t : ℝ, (x, t) ∈ S → forqSimilarityODE a U (x + a * Real.log t) = 0) :
    IsFORQSolOn (cubicSimilarityField a U) S := by
  intro x t hxt
  have ht : 0 < t := hS x t hxt
  obtain ⟨hU0, hU1, hM, hF, hx, hxx, hmt, hmx⟩ := cubicSimilarityField_derivs (a := a) ht hU
  refine ⟨hx, hxx, hmt, hmx, ?_⟩
  rw [forqResidual_cubicSimilarityField ht hU0 hU1 hM hF, hODE x t hxt, mul_zero]

/-- **Scaling similarity solutions of Novikov's equation**: if $S \subseteq \mathbb{R} \times
(0, \infty)$ and $U \in C^3(\mathbb{R})$ solves `novikovSimilarityODE a U (x + a \log t) = 0`
for all $(x, t) \in S$, then $u(x, t) = t^{-1/2} U(x + a \log t)$ solves Novikov's equation on
$S$. -/
theorem isNovikovSolOn_cubicSimilarityField {a : ℝ} {U : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ x t : ℝ, (x, t) ∈ S → 0 < t)
    (hU : ContDiff ℝ 3 U)
    (hODE : ∀ x t : ℝ, (x, t) ∈ S → novikovSimilarityODE a U (x + a * Real.log t) = 0) :
    IsNovikovSolOn (cubicSimilarityField a U) S := by
  intro x t hxt
  have ht : 0 < t := hS x t hxt
  obtain ⟨hU0, hU1, hM, _, hx, hxx, hmt, hmx⟩ := cubicSimilarityField_derivs (a := a) ht hU
  refine ⟨hx, hxx, hmt, hmx, ?_⟩
  rw [novikovResidual_cubicSimilarityField ht hU0 hU1 hM, hODE x t hxt, mul_zero]

/-- For any similarity parameter $a \in \mathbb{R}$ and amplitude $c \in \mathbb{R}$, the
exponential profile $U(z) = c e^z$ lies in $\ker(1 - D_z^2)$ and hence solves
`forqSimilarityODE a U z = 0` identically. -/
theorem forqSimilarityODE_exp_eq_zero (a c z : ℝ) :
    forqSimilarityODE a (fun w ↦ c * Real.exp w) z = 0 := by
  have hM : momentumDensity (fun w ↦ c * Real.exp w) = fun _ ↦ 0 := funext fun y ↦ by
    have h1 : deriv (fun w ↦ c * Real.exp w) = fun w ↦ c * Real.exp w :=
      funext fun w ↦ ((Real.hasDerivAt_exp w).const_mul c).deriv
    have h2 : deriv (deriv (fun w ↦ c * Real.exp w)) y = c * Real.exp y := by
      rw [h1]; exact ((Real.hasDerivAt_exp y).const_mul c).deriv
    rw [momentumDensity_apply, h2, sub_self]
  simp [hM]

/-- For any similarity parameter $a \in \mathbb{R}$ and amplitude $c \in \mathbb{R}$, the
exponential profile $U(z) = c e^z$ solves `novikovSimilarityODE a U z = 0` identically. -/
theorem novikovSimilarityODE_exp_eq_zero (a c z : ℝ) :
    novikovSimilarityODE a (fun w ↦ c * Real.exp w) z = 0 := by
  have hM : momentumDensity (fun w ↦ c * Real.exp w) = fun _ ↦ 0 := funext fun y ↦ by
    have h1 : deriv (fun w ↦ c * Real.exp w) = fun w ↦ c * Real.exp w :=
      funext fun w ↦ ((Real.hasDerivAt_exp w).const_mul c).deriv
    have h2 : deriv (deriv (fun w ↦ c * Real.exp w)) y = c * Real.exp y := by
      rw [h1]; exact ((Real.hasDerivAt_exp y).const_mul c).deriv
    rw [momentumDensity_apply, h2, sub_self]
  simp [hM]

/-- Joint non-vacuity witness for `isFORQSolOn_cubicSimilarityField` and
`isNovikovSolOn_cubicSimilarityField`: for any $a, c \in \mathbb{R}$, the scaling similarity field
$u(x, t) = t^{-1/2} c e^{x + a \log t}$ solves both FORQ and Novikov on
$\mathbb{R} \times (0, \infty)$. -/
theorem cubicSimilarityField_exp_solves_both (a c : ℝ) :
    let S : Set (ℝ × ℝ) := {p | 0 < p.2}
    let U : ℝ → ℝ := fun z ↦ c * Real.exp z
    IsFORQSolOn (cubicSimilarityField a U) S ∧
      IsNovikovSolOn (cubicSimilarityField a U) S := by
  intro S U
  have hU : ContDiff ℝ 3 U := contDiff_const.mul Real.contDiff_exp
  exact ⟨isFORQSolOn_cubicSimilarityField (fun _ _ h ↦ h) hU
      (fun x t _ ↦ forqSimilarityODE_exp_eq_zero a c _),
    isNovikovSolOn_cubicSimilarityField (fun _ _ h ↦ h) hU
      (fun x t _ ↦ novikovSimilarityODE_exp_eq_zero a c _)⟩

end Papers.arxiv_2201_00265

end
