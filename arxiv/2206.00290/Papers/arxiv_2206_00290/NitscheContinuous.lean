module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric Elliptic Tensors and Continuous Nitsche Variational Coercivity

This module formalizes the elliptic diffusion tensor bounds and the continuous Nitsche energy
formulation and coercivity analysis from Sections 3 and 3.1–3.2 of *Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks* (`arXiv:2206.00290v1`), built directly on `EuclideanSpace ℝ (Fin d)`, Mathlib's Fréchet
`gradient`, and `TauCeti.PDE.UniformlyEllipticOn`.

## Main declarations

- `Papers.«arxiv-2206.00290».abs_dotProduct_mulVec_le_of_isSymm_bounds`,
  `Papers.«arxiv-2206.00290».uniformlyEllipticOn_of_isSymm_quadratic_bounds`,
  `Papers.«arxiv-2206.00290».norm_mulVec_le_of_symmetric_elliptic`: equivalence between symmetric
  quadratic ellipticity bounds and `TauCeti.PDE.UniformlyEllipticOn`.
- `Papers.«arxiv-2206.00290».continuousNitscheEnergy`,
  `Papers.«arxiv-2206.00290».continuousNitscheEnergy_eq_of_ae_eq_dirichlet`,
  `Papers.«arxiv-2206.00290».continuousNitscheEnergy_coercive_of_inverse_trace`,
  `Papers.«arxiv-2206.00290».continuousTimeNitscheLoss`,
  `Papers.«arxiv-2206.00290».continuousTimeNitscheLoss_coercive`: continuous Nitsche functional,
  consistency, finite-element coercivity, and continuous backward-Euler Nitsche loss.
- `Papers.«arxiv-2206.00290».exists_nondegenerate_continuousNitsche_coercive`: genuine
  intended-domain non-vacuity witness on `[0, 1]²` with 2D Lebesgue domain measure and 1D
  arc-length boundary measure on `{1} × [0, 1]`.

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):
- `\label{eq:uniform}` (Section 3.1, line 284): `uniformlyEllipticOn_of_isSymm_quadratic_bounds`,
  `norm_mulVec_le_of_symmetric_elliptic`.
- `\label{eq:Nitsche_energy}` and `\label{eq:L2_grad_concrete}` (Sections 3 & 3.1, lines 259–262,
  288–296): `continuousNitscheEnergy`, `continuousNitscheEnergy_eq_of_ae_eq_dirichlet`,
  `continuousTimeNitscheLoss`, `continuousTimeNitscheLoss_coercive`.
- `\label{eq:inv_in_poly}` and Section 3.2 (lines 371–388):
  `continuousNitscheEnergy_coercive_of_inverse_trace`,
  `exists_nondegenerate_continuousNitsche_coercive`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open MeasureTheory Matrix TauCeti.PDE
open scoped InnerProductSpace Real Gradient

/-! ### Uniformly Elliptic Symmetric Diffusion Tensors via `TauCeti.PDE.UniformlyEllipticOn` -/

section EllipticTensor

variable {d : ℕ}

/-- For a symmetric real matrix `M` satisfying `0 ≤ ξᵀ M ξ ≤ λ_d ‖ξ‖²` for all `ξ ∈ ℝᵈ`, the
bilinear form satisfies `|ηᵀ M ξ| ≤ λ_d ‖η‖ ‖ξ‖`. -/
theorem abs_dotProduct_mulVec_le_of_isSymm_bounds {M : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : M.IsSymm) {lamd : ℝ} (hlamd : 0 ≤ lamd)
    (hnonneg : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))
    (hupper : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ lamd * ‖ξ‖ ^ 2)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    |η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)| ≤ lamd * ‖η‖ * ‖ξ‖ := by
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d),
      u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := fun u v ↦ by
    rw [← Matrix.dotProduct_transpose_mulVec, hSymm.eq]
  have hdisc : (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ^ 2 ≤
      (η.ofLp ⬝ᵥ (M *ᵥ η.ofLp)) * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) := by
    have hq : ∀ t : ℝ, 0 ≤ (η + t • ξ).ofLp ⬝ᵥ (M *ᵥ (η + t • ξ).ofLp) := fun t ↦ hnonneg _
    have hexp : ∀ t : ℝ, (η + t • ξ).ofLp ⬝ᵥ (M *ᵥ (η + t • ξ).ofLp) =
        (η.ofLp ⬝ᵥ (M *ᵥ η.ofLp)) + 2 * t * (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) +
          t ^ 2 * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) := fun t ↦ by
      have h1 : (η + t • ξ).ofLp = η.ofLp + t • ξ.ofLp := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        hsym ξ η]
      simp only [smul_eq_mul]; ring
    set a := ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)
    set b := η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)
    set c := η.ofLp ⬝ᵥ (M *ᵥ η.ofLp)
    have ha : 0 ≤ a := hnonneg ξ
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        by_contra hbne
        have h1 := hq (-(c + 1) / (2 * b))
        rw [hexp, ha0] at h1
        have hcalc : c + 2 * (-(c + 1) / (2 * b)) * b + (-(c + 1) / (2 * b)) ^ 2 * 0 = -1 := by
          field_simp; ring
        linarith
      rw [hb0, ha0]; simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hq (-b / a)
      rw [hexp] at hmin
      have hcalc : c + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (a * c - b ^ 2) / a := by
        field_simp; ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ a * c - b ^ 2 := by
        rcases div_nonneg_iff.mp hmin with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      linarith
  have hsq : (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ^ 2 ≤ (lamd * ‖η‖ * ‖ξ‖) ^ 2 := by
    calc (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) ^ 2
        ≤ (η.ofLp ⬝ᵥ (M *ᵥ η.ofLp)) * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) := hdisc
      _ ≤ (lamd * ‖η‖ ^ 2) * (lamd * ‖ξ‖ ^ 2) :=
        mul_le_mul (hupper η) (hupper ξ) (hnonneg ξ) (by positivity)
      _ = (lamd * ‖η‖ * ‖ξ‖) ^ 2 := by ring
  have hrhs : 0 ≤ lamd * ‖η‖ * ‖ξ‖ := by positivity
  nlinarith [sq_abs (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)), abs_nonneg (η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))]

/-- A symmetric diffusion tensor field `A` satisfying the two-sided quadratic ellipticity bounds
`λ₁ ‖ξ‖² ≤ ξᵀ A(x) ξ ≤ λ_d ‖ξ‖²` on `Ω` (with `0 < λ₁ ≤ λ_d`) satisfies `TauCeti`'s canonical
`TauCeti.PDE.UniformlyEllipticOn Ω A λ₁ λ_d`. -/
theorem uniformlyEllipticOn_of_isSymm_quadratic_bounds {X : Type*} {Ω : Set X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd : ℝ}
    (hlam1 : 0 < lam1) (hle : lam1 ≤ lamd)
    (hSymm : ∀ x ∈ Ω, (A x).IsSymm)
    (hLower : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d), lam1 * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp))
    (hUpper : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ξ.ofLp ⬝ᵥ (A x *ᵥ ξ.ofLp) ≤ lamd * ‖ξ‖ ^ 2) :
    UniformlyEllipticOn Ω A lam1 lamd := by
  refine UniformlyEllipticOn.of_bounds hlam1 hle
    (fun {x} hx ξ ↦ by simpa [Matrix.toQuadraticForm'_apply] using hLower x hx ξ)
    (fun {x} hx η ξ ↦ abs_dotProduct_mulVec_le_of_isSymm_bounds (hSymm x hx)
      (hlam1.le.trans hle)
      (fun v ↦ le_trans (by positivity) (hLower x hx v)) (hUpper x hx) η ξ)

/-- Spectral operator-norm bound `‖A ξ‖ ≤ λ_d ‖ξ‖` for a symmetric uniformly elliptic matrix
`A` satisfying `0 ≤ ξᵀ A ξ ≤ λ_d ‖ξ‖²`. -/
theorem norm_mulVec_le_of_symmetric_elliptic {M : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : M.IsSymm) {lamd : ℝ} (hlamd : 0 ≤ lamd)
    (hnonneg : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))
    (hupper : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) ≤ lamd * ‖ξ‖ ^ 2)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (M *ᵥ ξ.ofLp) : EuclideanSpace ℝ (Fin d))‖ ≤ lamd * ‖ξ‖ := by
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M *ᵥ ξ.ofLp)
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp [v]
  have hle := abs_dotProduct_mulVec_le_of_isSymm_bounds hSymm hlamd hnonneg hupper v ξ
  have hbound : ‖v‖ ^ 2 ≤ lamd * ‖v‖ * ‖ξ‖ := by
    rw [hnorm_sq]; exact (le_abs_self _).trans hle
  by_cases hv : ‖v‖ = 0
  · rw [hv]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    nlinarith

end EllipticTensor

/-! ### Continuous Nitsche Functional and Finite-Element Coercivity -/

section ContinuousNitsche

variable {d : ℕ}

/-- The continuous Nitsche energy functional `N(w)` on `EuclideanSpace ℝ (Fin d)` evaluated using
the genuine Euclidean Fréchet gradient `∇ w = gradient w`, for diffusion tensor `A`, interior
forcing `F`, outward unit normal `nVec`, Dirichlet boundary data `gD` with penalty `σ`, and
Neumann boundary data `gN`, integrated against domain measure `μΩ`, Dirichlet boundary measure
`μD`, and Neumann boundary measure `μN`. -/
def continuousNitscheEnergy
    (μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD σ gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x, ((1 / 2 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ) -
    (∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD) +
    (∫ x, (σ x / 2) * (w x - gD x) ^ 2 ∂μD) -
    (∫ x, gN x * w x ∂μN)

lemma continuousNitscheEnergy_def
    (μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD σ gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousNitscheEnergy μΩ μD μN A F nVec gD σ gN w =
      (∫ x, ((1 / 2 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ) -
        (∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD) +
        (∫ x, (σ x / 2) * (w x - gD x) ^ 2 ∂μD) -
        (∫ x, gN x * w x ∂μN) := by rfl

/-- Consistency of the continuous Nitsche functional: whenever `w = gD` `μD`-almost everywhere
on the Dirichlet boundary, the two Dirichlet boundary terms vanish identically. -/
theorem continuousNitscheEnergy_eq_of_ae_eq_dirichlet
    (μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD σ gN : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hbc : ∀ᵐ x ∂μD, w x = gD x) :
    continuousNitscheEnergy μΩ μD μN A F nVec gD σ gN w =
      (∫ x, ((1 / 2 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ) -
        (∫ x, gN x * w x ∂μN) := by
  rw [continuousNitscheEnergy_def]
  have h1 : ∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hbc.mono fun x hx ↦ by simp [hx]), integral_zero]
  have h2 : ∫ x, (σ x / 2) * (w x - gD x) ^ 2 ∂μD = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hbc.mono fun x hx ↦ by simp [hx]), integral_zero]
  rw [h1, h2]; ring

/-- Continuous Nitsche coercivity analysis under an inverse trace inequality: for a uniformly
elliptic diffusion tensor `A` on `Ω` (via `TauCeti.PDE.UniformlyEllipticOn Ω A λ₁ λ_d`), measures
`μΩ, μD` supported on `Ω`, unit normals `‖nVec x‖ ≤ 1`, positive local mesh function `h > 0`, and
inverse trace inequality `∫_{Γ_D} h ‖∇w‖² dμ_D ≤ C² ∫_Ω ‖∇w‖² dμ_Ω`, the Nitsche functional obeys
`N(w) ≥ ∫_Ω ((1 / 4) ∇wᵀ A ∇w - F w) dμ_Ω
  + (1 / 2) ∫_{Γ_D} (σ - 2 C² λ_d² / (λ₁ h)) (w - g_D)² dμ_D - ∫_{Γ_N} g_N w dμ_N`. -/
theorem continuousNitscheEnergy_coercive_of_inverse_trace
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    (hμΩ : ∀ᵐ x ∂μΩ, x ∈ Ω) (hμD : ∀ᵐ x ∂μD, x ∈ Ω)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd C : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd)
    (hC : 0 ≤ C)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ᵐ x ∂μD, ‖nVec x‖ ≤ 1)
    {gD σ gN h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ x, 0 < h x)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hIntEnergy : Integrable (fun x ↦ (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) μΩ)
    (hIntGradSq : Integrable (fun x ↦ ‖∇ w x‖ ^ 2) μΩ)
    (hIntFw : Integrable (fun x ↦ F x * w x) μΩ)
    (hIntFlux : Integrable (fun x ↦ ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x)) μD)
    (hIntTrace : Integrable (fun x ↦ h x * ‖∇ w x‖ ^ 2) μD)
    (hIntJumpH : Integrable (fun x ↦ (w x - gD x) ^ 2 / h x) μD)
    (hIntPen : Integrable (fun x ↦ (σ x / 2) * (w x - gD x) ^ 2) μD)
    (hInvTrace : ∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD ≤ C ^ 2 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) :
    continuousNitscheEnergy μΩ μD μN A F nVec gD σ gN w ≥
      (∫ x, ((1 / 4 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ) +
        (1 / 2 : ℝ) *
          (∫ x, (σ x - 2 * C ^ 2 * lamd ^ 2 / (lam1 * h x)) * (w x - gD x) ^ 2 ∂μD) -
        (∫ x, gN x * w x ∂μN) := by
  have hlam1 : 0 < lam1 := hA.pos
  have hlamd : 0 < lamd := lt_of_lt_of_le hlam1 hA.le
  have hFluxBound :
      ∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD ≤
        (1 / 4 : ℝ) * (∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ) +
          (C ^ 2 * lamd ^ 2 / lam1) * (∫ x, (w x - gD x) ^ 2 / h x ∂μD) := by
    by_cases hC0 : C = 0
    · have htr0 : ∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD = 0 := by
        have hnonneg : 0 ≤ ∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD :=
          integral_nonneg fun x ↦ mul_nonneg (hh x).le (sq_nonneg _)
        rw [hC0] at hInvTrace
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hInvTrace
        linarith
      have hae0 : (fun x ↦ h x * ‖∇ w x‖ ^ 2) =ᵐ[μD] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hh x).le (sq_nonneg _))
          hIntTrace).mp htr0
      have hflux0 : ∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD = 0 := by
        have haeF : (fun x ↦ ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x)) =ᵐ[μD]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae0] with x hx
          have hgx : ∇ w x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((mul_eq_zero.mp hx).resolve_left (hh x).ne'))
          simp [hgx]
        rw [integral_congr_ae haeF, integral_zero]
      rw [hflux0, hC0]
      have hEnNonneg : 0 ≤ ∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ :=
        integral_nonneg_of_ae (hμΩ.mono fun x hx ↦ by
          simpa [Matrix.toQuadraticForm'_apply] using hA.quadraticForm_nonneg hx (∇ w x))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero]
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hpt : ∀ᵐ x ∂μD,
          ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ≤
            (lam1 / (4 * C ^ 2)) * (h x * ‖∇ w x‖ ^ 2) +
              (C ^ 2 * lamd ^ 2 / lam1) * ((w x - gD x) ^ 2 / h x) := by
        filter_upwards [hμD, hn] with x hx hnx
        have hflux_abs : |((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x)| ≤
            lamd * ‖∇ w x‖ * |w x - gD x| := by
          rw [abs_mul]
          have h1 := hA.upper_bound hx (nVec x) (∇ w x)
          have h2 : lamd * ‖nVec x‖ * ‖∇ w x‖ ≤ lamd * 1 * ‖∇ w x‖ := by gcongr
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have hyoung : lamd * ‖∇ w x‖ * |w x - gD x| ≤
            (lam1 / (4 * C ^ 2)) * (h x * ‖∇ w x‖ ^ 2) +
              (C ^ 2 * lamd ^ 2 / lam1) * ((w x - gD x) ^ 2 / h x) := by
          have hden : 0 < 4 * C ^ 2 * lam1 * h x := by have := hh x; positivity
          have hdiff : (lam1 / (4 * C ^ 2)) * (h x * ‖∇ w x‖ ^ 2) +
              (C ^ 2 * lamd ^ 2 / lam1) * ((w x - gD x) ^ 2 / h x) -
              lamd * ‖∇ w x‖ * |w x - gD x| =
              (lam1 * h x * ‖∇ w x‖ - 2 * C ^ 2 * lamd * |w x - gD x|) ^ 2 /
                (4 * C ^ 2 * lam1 * h x) := by
            have hC_ne : C ≠ 0 := hCpos.ne'
            have hlam1_ne : lam1 ≠ 0 := hlam1.ne'
            have hh_ne : h x ≠ 0 := (hh x).ne'
            rw [← sq_abs (w x - gD x)]
            field_simp [hC_ne, hlam1_ne, hh_ne]; ring
          have hpos : 0 ≤ (lam1 * h x * ‖∇ w x‖ - 2 * C ^ 2 * lamd * |w x - gD x|) ^ 2 /
              (4 * C ^ 2 * lam1 * h x) := div_nonneg (sq_nonneg _) hden.le
          linarith
        exact (le_abs_self _).trans (hflux_abs.trans hyoung)
      have hint_le : ∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD ≤
          (lam1 / (4 * C ^ 2)) * (∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD) +
            (C ^ 2 * lamd ^ 2 / lam1) * (∫ x, (w x - gD x) ^ 2 / h x ∂μD) := by
        calc ∫ x, ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x) ∂μD
            ≤ ∫ x, ((lam1 / (4 * C ^ 2)) * (h x * ‖∇ w x‖ ^ 2) +
                (C ^ 2 * lamd ^ 2 / lam1) * ((w x - gD x) ^ 2 / h x)) ∂μD :=
              integral_mono_ae hIntFlux ((hIntTrace.const_mul _).add (hIntJumpH.const_mul _)) hpt
          _ = (lam1 / (4 * C ^ 2)) * (∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD) +
                (C ^ 2 * lamd ^ 2 / lam1) * (∫ x, (w x - gD x) ^ 2 / h x ∂μD) := by
              rw [integral_add (hIntTrace.const_mul _) (hIntJumpH.const_mul _),
                integral_const_mul, integral_const_mul]
      have hEllInt : lam1 * (∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) ≤
          ∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ := by
        rw [← integral_const_mul]
        exact integral_mono_ae (hIntGradSq.const_mul lam1) hIntEnergy
          (hμΩ.mono fun x hx ↦ by
            simpa [Matrix.toQuadraticForm'_apply] using hA.lower_bound hx (∇ w x))
      have hTraceStep : (lam1 / (4 * C ^ 2)) * (∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD) ≤
          (1 / 4 : ℝ) * (∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ) := by
        have h1 : (lam1 / (4 * C ^ 2)) * (∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD) ≤
            (lam1 / (4 * C ^ 2)) * (C ^ 2 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) :=
          mul_le_mul_of_nonneg_left hInvTrace (by positivity)
        have hC_ne : C ≠ 0 := hCpos.ne'
        have h2 : (lam1 / (4 * C ^ 2)) * (C ^ 2 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) =
            (1 / 4 : ℝ) * (lam1 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) := by field_simp [hC_ne]
        linarith
      linarith
  rw [continuousNitscheEnergy_def]
  have hΩ_lhs : ∫ x, ((1 / 2 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ =
      (1 / 2 : ℝ) * (∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ) - (∫ x, F x * w x ∂μΩ) := by
    rw [integral_sub (hIntEnergy.const_mul _) hIntFw, integral_const_mul]
  have hΩ_rhs : ∫ x, ((1 / 4 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ =
      (1 / 4 : ℝ) * (∫ x, (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp) ∂μΩ) - (∫ x, F x * w x ∂μΩ) := by
    rw [integral_sub (hIntEnergy.const_mul _) hIntFw, integral_const_mul]
  have hD_rhs : (1 / 2 : ℝ) *
      (∫ x, (σ x - 2 * C ^ 2 * lamd ^ 2 / (lam1 * h x)) * (w x - gD x) ^ 2 ∂μD) =
      (∫ x, (σ x / 2) * (w x - gD x) ^ 2 ∂μD) -
        (C ^ 2 * lamd ^ 2 / lam1) * (∫ x, (w x - gD x) ^ 2 / h x ∂μD) := by
    have hsplit : (fun x ↦ (σ x - 2 * C ^ 2 * lamd ^ 2 / (lam1 * h x)) * (w x - gD x) ^ 2) =
        fun x ↦ 2 * ((σ x / 2) * (w x - gD x) ^ 2) -
          (2 * C ^ 2 * lamd ^ 2 / lam1) * ((w x - gD x) ^ 2 / h x) := by
      ext x; have hlam1_ne : lam1 ≠ 0 := hlam1.ne'; have hh_ne : h x ≠ 0 := (hh x).ne'
      field_simp [hlam1_ne, hh_ne]
    rw [hsplit, integral_sub (hIntPen.const_mul 2) (hIntJumpH.const_mul _),
      integral_const_mul, integral_const_mul]; ring
  rw [hΩ_lhs, hΩ_rhs, hD_rhs]; linarith

/-- Continuous backward-Euler Nitsche time-step functional:
`(1 / 2) ∫_Ω (w - uPrev)² dμ_Ω + τ_k N(w)`. -/
def continuousTimeNitscheLoss (τk : ℝ)
    (μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD σ gN uPrev w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, (w x - uPrev x) ^ 2 ∂μΩ) +
    τk * continuousNitscheEnergy μΩ μD μN A F nVec gD σ gN w

lemma continuousTimeNitscheLoss_def (τk : ℝ)
    (μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gD σ gN uPrev w : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousTimeNitscheLoss τk μΩ μD μN A F nVec gD σ gN uPrev w =
      (1 / 2 : ℝ) * (∫ x, (w x - uPrev x) ^ 2 ∂μΩ) +
        τk * continuousNitscheEnergy μΩ μD μN A F nVec gD σ gN w := by rfl

/-- Coercivity lower bound for the continuous backward-Euler Nitsche step objective when `τ_k ≥ 0`
and an inverse trace estimate holds. -/
theorem continuousTimeNitscheLoss_coercive
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μΩ μD μN : Measure (EuclideanSpace ℝ (Fin d))}
    (hμΩ : ∀ᵐ x ∂μΩ, x ∈ Ω) (hμD : ∀ᵐ x ∂μD, x ∈ Ω)
    {τk : ℝ} (hτk : 0 ≤ τk)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam1 lamd C : ℝ}
    (hA : UniformlyEllipticOn Ω A lam1 lamd)
    (hC : 0 ≤ C)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {nVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ᵐ x ∂μD, ‖nVec x‖ ≤ 1)
    {gD σ gN h uPrev w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ x, 0 < h x)
    (hIntEnergy : Integrable (fun x ↦ (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) μΩ)
    (hIntGradSq : Integrable (fun x ↦ ‖∇ w x‖ ^ 2) μΩ)
    (hIntFw : Integrable (fun x ↦ F x * w x) μΩ)
    (hIntFlux : Integrable (fun x ↦ ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - gD x)) μD)
    (hIntTrace : Integrable (fun x ↦ h x * ‖∇ w x‖ ^ 2) μD)
    (hIntJumpH : Integrable (fun x ↦ (w x - gD x) ^ 2 / h x) μD)
    (hIntPen : Integrable (fun x ↦ (σ x / 2) * (w x - gD x) ^ 2) μD)
    (hInvTrace : ∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD ≤ C ^ 2 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) :
    continuousTimeNitscheLoss τk μΩ μD μN A F nVec gD σ gN uPrev w ≥
      (1 / 2 : ℝ) * (∫ x, (w x - uPrev x) ^ 2 ∂μΩ) +
        τk * ((∫ x, ((1 / 4 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - F x * w x) ∂μΩ) +
          (1 / 2 : ℝ) *
            (∫ x, (σ x - 2 * C ^ 2 * lamd ^ 2 / (lam1 * h x)) * (w x - gD x) ^ 2 ∂μD) -
          (∫ x, gN x * w x ∂μN)) := by
  rw [continuousTimeNitscheLoss_def]
  have hN := continuousNitscheEnergy_coercive_of_inverse_trace (μN := μN) (gN := gN)
    hμΩ hμD hA hC hn hh hIntEnergy hIntGradSq hIntFw hIntFlux hIntTrace hIntJumpH hIntPen hInvTrace
  nlinarith

/-! ### Intended-Domain Joint Non-Vacuity Witness on `[0, 1]²` -/

private def contWitnessGrad : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def contWitnessAffine (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪contWitnessGrad, x⟫_ℝ

private lemma contWitnessAffine_eq (x : EuclideanSpace ℝ (Fin 2)) :
    contWitnessAffine x = x.ofLp 0 + 2 * x.ofLp 1 := by
  simp [contWitnessAffine, contWitnessGrad, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left]

private lemma gradient_contWitnessAffine (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ contWitnessAffine x = contWitnessGrad := by
  have h : HasGradientAt contWitnessAffine contWitnessGrad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) contWitnessGrad).hasFDerivAt
  exact h.gradient

private lemma norm_sq_contWitnessGrad : ‖contWitnessGrad‖ ^ 2 = 5 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [contWitnessGrad, dotProduct]; norm_num

/-- Genuine intended-domain non-vacuity witness for both
`continuousNitscheEnergy_coercive_of_inverse_trace` and `continuousTimeNitscheLoss_coercive` on
the closed unit square `Ω = [0, 1]²` with 2D Lebesgue domain measure `μΩ = volume.restrict Ω`
(`μΩ Ω = μΩ Set.univ = 1`), 1D arc-length Dirichlet boundary measure `μD` on `{1} × [0, 1]`
(`μD Set.univ = 1`), `A = I₂`, outward normal `nVec = (1, 0)`, affine test function
`w(x) = x₀ + 2 x₁` (`‖∇ w x‖² = 5`), `h = 1`, `C = 1`, `σ = 4`, `gD = F = gN = uPrev = 0`,
`μN = 0`, and `τk = 1 / 100`. -/
theorem exists_nondegenerate_continuousNitsche_coercive :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1}
    let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω
    let μD : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map
        (fun s ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
    let z : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      μΩ Set.univ = 1 ∧ μΩ Ω = 1 ∧ μD Set.univ = 1 ∧
      (∀ᵐ x ∂μΩ, x ∈ Ω) ∧ (∀ᵐ x ∂μD, x ∈ Ω ∧ x.ofLp 0 = 1) ∧
      UniformlyEllipticOn Ω A 1 1 ∧
      (∀ᵐ x ∂μD, ‖nVec x‖ ≤ 1) ∧
      (∀ x, 0 < h x) ∧
      (∀ x, w x = x.ofLp 0 + 2 * x.ofLp 1) ∧
      (∀ x, ‖∇ w x‖ ^ 2 = 5) ∧
      Integrable (fun x ↦ (∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) μΩ ∧
      Integrable (fun x ↦ ‖∇ w x‖ ^ 2) μΩ ∧
      Integrable (fun x ↦ z x * w x) μΩ ∧
      Integrable (fun x ↦ ((nVec x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) * (w x - z x)) μD ∧
      Integrable (fun x ↦ h x * ‖∇ w x‖ ^ 2) μD ∧
      Integrable (fun x ↦ (w x - z x) ^ 2 / h x) μD ∧
      Integrable (fun x ↦ (σ x / 2) * (w x - z x) ^ 2) μD ∧
      (∫ x, h x * ‖∇ w x‖ ^ 2 ∂μD ≤ (1 : ℝ) ^ 2 * ∫ x, ‖∇ w x‖ ^ 2 ∂μΩ) ∧
      continuousNitscheEnergy μΩ μD 0 A z nVec z σ z w ≥
        (∫ x, ((1 / 4 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - z x * w x) ∂μΩ) +
          (1 / 2 : ℝ) *
            (∫ x, (σ x - 2 * (1 : ℝ) ^ 2 * 1 ^ 2 / (1 * h x)) * (w x - z x) ^ 2 ∂μD) -
          (∫ x, z x * w x ∂(0 : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      continuousTimeNitscheLoss (1 / 100 : ℝ) μΩ μD 0 A z nVec z σ z z w ≥
        (1 / 2 : ℝ) * (∫ x, (w x - z x) ^ 2 ∂μΩ) +
          (1 / 100 : ℝ) *
            ((∫ x, ((1 / 4 : ℝ) * ((∇ w x).ofLp ⬝ᵥ (A x *ᵥ (∇ w x).ofLp)) - z x * w x) ∂μΩ) +
              (1 / 2 : ℝ) *
                (∫ x, (σ x - 2 * (1 : ℝ) ^ 2 * 1 ^ 2 / (1 * h x)) * (w x - z x) ^ 2 ∂μD) -
              (∫ x, z x * w x ∂(0 : Measure (EuclideanSpace ℝ (Fin 2))))) := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1}
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set μΩ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω
  set μD : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map γ
  have hΩ_closed : IsClosed Ω := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    have hEq : Ω = ({x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ x.ofLp 0} ∩
        {x | x.ofLp 0 ≤ 1}) ∩ ({x | (0 : ℝ) ≤ x.ofLp 1} ∩ {x | x.ofLp 1 ≤ 1}) := by
      ext x; simp only [Ω, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]
    exact ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))
  have hΩ_meas : MeasurableSet Ω := hΩ_closed.measurableSet
  have hvolΩ : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω = 1 := by
    have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' Ω =
        Set.Icc (0 : Fin 2 → ℝ) 1 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Icc, Ω, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two,
        Pi.zero_apply, Pi.one_apply]
      tauto
    have hmp := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hΩ_meas.nullMeasurableSet
    rw [hpre, Real.volume_Icc_pi] at hmp
    simpa using hmp.symm
  have hμΩ_univ : μΩ Set.univ = 1 := by rw [Measure.restrict_apply_univ, hvolΩ]
  have hμΩ_Ω : μΩ Ω = 1 := by rw [Measure.restrict_apply hΩ_meas, Set.inter_self, hvolΩ]
  have : IsFiniteMeasure μΩ := ⟨by rw [hμΩ_univ]; exact ENNReal.one_lt_top⟩
  have hγ_meas : Measurable γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hμD_univ : μD Set.univ = 1 := by
    rw [Measure.map_apply hγ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have : IsFiniteMeasure μD := ⟨by rw [hμD_univ]; exact ENNReal.one_lt_top⟩
  have hμΩ_ae : ∀ᵐ x ∂μΩ, x ∈ Ω := ae_restrict_mem hΩ_meas
  have hμD_ae_edge : ∀ᵐ x ∂μD, x ∈ Ω ∧ x.ofLp 0 = 1 := by
    have hS_closed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x ∈ Ω ∧ x.ofLp 0 = 1} :=
      hΩ_closed.inter (isClosed_eq ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
        continuous_const)
    rw [ae_map_iff hγ_meas.aemeasurable hS_closed.measurableSet, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun s hs ↦ by simp [Ω, γ, hs.1, hs.2]
  have hμD_ae : ∀ᵐ x ∂μD, x ∈ Ω := hμD_ae_edge.mono fun _ h ↦ h.1
  have hsqId : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ξ.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ.ofLp) = ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hA : UniformlyEllipticOn Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
    uniformlyEllipticOn_of_isSymm_quadratic_bounds zero_lt_one le_rfl (fun _ _ ↦ Matrix.isSymm_one)
      (fun _ _ ξ ↦ by rw [hsqId]; linarith) (fun _ _ ξ ↦ by rw [hsqId]; linarith)
  have hn : ∀ᵐ x ∂μD, ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ by simp
  have hgradSq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖∇ contWitnessAffine x‖ ^ 2 = 5 := fun x ↦ by
    rw [gradient_contWitnessAffine, norm_sq_contWitnessGrad]
  have hEnergyEq : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∇ contWitnessAffine x).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ contWitnessAffine x).ofLp) = 5 := fun x ↦ by
    rw [gradient_contWitnessAffine, hsqId, norm_sq_contWitnessGrad]
  have hIntEnergy : Integrable (fun x ↦ (∇ contWitnessAffine x).ofLp ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ contWitnessAffine x).ofLp)) μΩ := by
    simp_rw [hEnergyEq]; exact integrable_const 5
  have hIntGradSq : Integrable (fun x ↦ ‖∇ contWitnessAffine x‖ ^ 2) μΩ := by
    simp_rw [hgradSq]; exact integrable_const 5
  have hIntFw : Integrable (fun x ↦ (0 : ℝ) * contWitnessAffine x) μΩ := by
    simp only [zero_mul]; exact integrable_zero _ _ _
  have hw_cont : Continuous contWitnessAffine :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) contWitnessGrad).continuous
  have hw_bound : ∀ x ∈ Ω, |contWitnessAffine x| ≤ 3 := fun x hx ↦ by
    rw [contWitnessAffine_eq, abs_le]
    exact ⟨by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2]⟩
  have hFluxEq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ contWitnessAffine x).ofLp)) *
        (contWitnessAffine x - 0) = contWitnessAffine x := fun x ↦ by
    rw [gradient_contWitnessAffine, Matrix.one_mulVec, sub_zero]
    have hdot : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp ⬝ᵥ contWitnessGrad.ofLp = 1 := by
      simp [contWitnessGrad, dotProduct]
    rw [hdot, one_mul]
  have hIntFlux : Integrable (fun x ↦ ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (∇ contWitnessAffine x).ofLp)) *
      (contWitnessAffine x - 0)) μD := by
    simp_rw [hFluxEq]
    exact (integrable_const (3 : ℝ)).mono' hw_cont.aestronglyMeasurable
      (hμD_ae.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hw_bound x hx)
  have hIntTrace : Integrable (fun x ↦ (1 : ℝ) * ‖∇ contWitnessAffine x‖ ^ 2) μD := by
    simp_rw [hgradSq]; exact integrable_const _
  have hIntJumpH : Integrable (fun x ↦ (contWitnessAffine x - 0) ^ 2 / (1 : ℝ)) μD := by
    refine (integrable_const (9 : ℝ)).mono'
      (((hw_cont.sub continuous_const).pow 2).div_const 1).aestronglyMeasurable
      (hμD_ae.mono fun x hx ↦ ?_)
    have hb := hw_bound x hx
    rw [sub_zero, div_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (contWitnessAffine x)]
  have hIntPen : Integrable (fun x ↦ ((4 : ℝ) / 2) * (contWitnessAffine x - 0) ^ 2) μD := by
    refine (integrable_const (18 : ℝ)).mono'
      (continuous_const.mul ((hw_cont.sub continuous_const).pow 2)).aestronglyMeasurable
      (hμD_ae.mono fun x hx ↦ ?_)
    have hb := hw_bound x hx
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
    nlinarith [abs_nonneg (contWitnessAffine x)]
  have hInvTrace : ∫ x, (1 : ℝ) * ‖∇ contWitnessAffine x‖ ^ 2 ∂μD ≤
      (1 : ℝ) ^ 2 * ∫ x, ‖∇ contWitnessAffine x‖ ^ 2 ∂μΩ := by
    simp_rw [hgradSq, one_mul, integral_const, Measure.real, hμD_univ, hμΩ_univ]; norm_num
  refine ⟨contWitnessAffine, hμΩ_univ, hμΩ_Ω, hμD_univ, hμΩ_ae, hμD_ae_edge, hA, hn,
    fun _ ↦ zero_lt_one, contWitnessAffine_eq, hgradSq, hIntEnergy, hIntGradSq, hIntFw,
    hIntFlux, hIntTrace, hIntJumpH, hIntPen, hInvTrace, ?_, ?_⟩
  · exact continuousNitscheEnergy_coercive_of_inverse_trace hμΩ_ae hμD_ae hA zero_le_one hn
      (fun _ ↦ zero_lt_one) hIntEnergy hIntGradSq hIntFw hIntFlux hIntTrace hIntJumpH hIntPen
      hInvTrace
  · exact continuousTimeNitscheLoss_coercive hμΩ_ae hμD_ae (by norm_num) hA zero_le_one hn
      (fun _ ↦ zero_lt_one) hIntEnergy hIntGradSq hIntFw hIntFlux hIntTrace hIntJumpH hIntPen
      hInvTrace

end ContinuousNitsche

end Papers.arxiv_2206_00290
