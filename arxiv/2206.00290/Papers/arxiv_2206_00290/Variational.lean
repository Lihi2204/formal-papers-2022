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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Variational Formulations and Backward-Euler Discrete Gradient Flows

This module formalizes the continuous variational interpretations, Deep Ritz `H⁻¹(Ω)` dual-norm
error equivalence, and backward-Euler `L²`-gradient flow steps on `H¹₀(Ω)` and `H¹(Ω)` from
Sections 2 and 3 of *Discrete Gradient Flow Approximations of High Dimensional Evolution Partial
Differential Equations via Deep Neural Networks* (`arXiv:2206.00290v1`).

## Main declarations

- **Dirichlet energy and variational uniqueness** (`\label{eq:dirichlet}`, `\label{eq:L2_grad}`):
  `Papers.«arxiv-2206.00290».dirichletEnergy`, `Papers.«arxiv-2206.00290».dirichletFunctional`,
  `Papers.«arxiv-2206.00290».isGlobalMin_dirichletFunctional_iff`,
  `Papers.«arxiv-2206.00290».existsUnique_min_dirichletFunctional_of_isCoercive`, and
  `Papers.«arxiv-2206.00290».existsUnique_min_dirichletFunctional`.
- **Deep Ritz error and `H⁻¹(Ω)` dual-norm equivalence** (`\label{eq:dirichlet_energy_pde}`):
  `Papers.«arxiv-2206.00290».dirichletFunctional_sub_eq_half_grad_norm_sq`,
  `Papers.«arxiv-2206.00290».poissonWeakResidual`, `Papers.«arxiv-2206.00290».hNegOneNorm`,
  `Papers.«arxiv-2206.00290».hNegOneNorm_poissonWeakResidual_eq`,
  `Papers.«arxiv-2206.00290».grad_norm_sq_eq_hNegOneNorm_sq`, and
  `Papers.«arxiv-2206.00290».dirichletFunctional_sub_eq_half_hNegOneNorm_sq`.
- **Backward-Euler `L²`-gradient flow on `H¹₀(Ω)` and `H¹(Ω)`** (`\label{eq:backward_Euler}`,
  `\label{eq:L2_grad}`): `Papers.«arxiv-2206.00290».backwardEulerFunctional`,
  `Papers.«arxiv-2206.00290».IsWeakBackwardEulerStep`,
  `Papers.«arxiv-2206.00290».isGlobalMin_backwardEulerFunctional_iff`,
  `Papers.«arxiv-2206.00290».existsUnique_min_backwardEulerFunctional`,
  `Papers.«arxiv-2206.00290».backwardEulerFunctionalH1`,
  `Papers.«arxiv-2206.00290».IsWeakBackwardEulerStepH1`,
  `Papers.«arxiv-2206.00290».isGlobalMin_backwardEulerFunctionalH1_iff`, and
  `Papers.«arxiv-2206.00290».existsUnique_min_backwardEulerFunctionalH1`.

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):

- `\label{eq:dirichlet}`, `\label{eq:backward_Euler}`, `\label{eq:L2_grad}` (Section 2, lines
  177 and 198): Dirichlet energy and backward-Euler steps on `H¹₀(Ω)` and `H¹(Ω)`.
- `\label{eq:Poisson}`, `\label{eq:dirichlet_energy_pde}` (Section 3, line 254): Deep Ritz
  gradient-error and `H⁻¹(Ω)` dual-norm equivalences.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Real

/-! ### Dirichlet Energy and Backward-Euler L²-Gradient Flow on Sobolev Spaces -/

section VariationalSobolev

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

private lemma eq_zero_of_forall_quad_nonneg {d q : ℝ} (hq : 0 ≤ q)
    (hquad : ∀ t : ℝ, 0 ≤ t * d + (1 / 2 : ℝ) * t ^ 2 * q) : d = 0 := by
  by_contra hd
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hspec := hquad (-d / (q + 1))
  have hcalc : (-d / (q + 1)) * d + (1 / 2 : ℝ) * (-d / (q + 1)) ^ 2 * q =
      -d ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by
    field_simp
    ring
  have hneg : -d ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- The classical Dirichlet energy `I(w) = (1 / 2) ‖∇w‖²_{L²(Ω)}` on `H¹(Ω) = W^{1,2}(Ω)`. -/
def dirichletEnergy (w : W1p mu Omega 2) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2

lemma dirichletEnergy_def (w : W1p mu Omega 2) :
    dirichletEnergy w = (1 / 2 : ℝ) * ‖W1p.gradient w‖ ^ 2 := by rfl

/-- The Dirichlet energy equals half of the Laplacian energy form `a(w, w) = ∫_Ω ‖∇w‖²`. -/
theorem dirichletEnergy_eq_half_energyFormH1 [DecidableEq ι] (w : W1p mu Omega 2) :
    dirichletEnergy w = energyFormH1 (fun _ ↦ 1) 0 0 w w / 2 := by
  rw [dirichletEnergy_def, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  ring

/-- The Dirichlet energy equals `(1 / 2) ∫_Ω ‖∇w(x)‖² dμ(x)`. -/
theorem dirichletEnergy_eq_half_setIntegral (w : W1p mu Omega 2) :
    dirichletEnergy w =
      (1 / 2 : ℝ) * ∫ x in Omega, ‖W1p.gradient w x‖ ^ 2 ∂mu := by
  classical
  rw [dirichletEnergy_eq_half_energyFormH1, energyFormH1_one_zero_zero_apply]
  have hdot : ∀ x : EuclideanSpace ℝ ι,
      W1p.gradient w x ⬝ᵥ W1p.gradient w x = ‖W1p.gradient w x‖ ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  simp_rw [hdot]
  ring

/-- The Dirichlet energy is nonnegative. -/
theorem dirichletEnergy_nonneg (w : W1p mu Omega 2) : 0 ≤ dirichletEnergy w := by
  rw [dirichletEnergy_def]
  positivity

/-- The elliptic Dirichlet variational functional `J(w) = I(w) - ∫_Ω F w dx` on `H¹₀(Ω)`. -/
def dirichletFunctional (F : Lp ℝ 2 (mu.restrict Omega)) (w : W1p0 mu Omega 2) : ℝ :=
  dirichletEnergy (w : W1p mu Omega 2) - dirichletForcing F w

lemma dirichletFunctional_def (F : Lp ℝ 2 (mu.restrict Omega)) (w : W1p0 mu Omega 2) :
    dirichletFunctional F w =
      dirichletEnergy (w : W1p mu Omega 2) - dirichletForcing F w := by rfl

/-- The Dirichlet functional written in integral form
`(1 / 2) ∫_Ω ‖∇w‖² - ∫_Ω F w`. -/
theorem dirichletFunctional_eq_integral (F : Lp ℝ 2 (mu.restrict Omega)) (w : W1p0 mu Omega 2) :
    dirichletFunctional F w =
      (1 / 2 : ℝ) * ∫ x in Omega, ‖W1p.gradient (w : W1p mu Omega 2) x‖ ^ 2 ∂mu -
        ∫ x in Omega, F x * W1p.value (w : W1p mu Omega 2) x ∂mu := by
  rw [dirichletFunctional_def, dirichletEnergy_eq_half_setIntegral,
    dirichletForcing_apply_eq_setIntegral]

/-- **Deep Ritz error identity**: for a weak solution `u ∈ H¹(Ω)` of `-Δu = F` (i.e.
`∫_Ω ∇u · ∇v = ∫_Ω F v` for all `v ∈ H¹₀(Ω)`) and any competitor `w ∈ H¹(Ω)` with the same
boundary trace (`w - u ∈ H¹₀(Ω)`), the excess Dirichlet functional equals half the squared
`L²`-norm of the gradient error:
`(I(w) - ∫_Ω F w) - (I(u) - ∫_Ω F u) = (1 / 2) ‖∇(u - w)‖²_{L²(Ω)}`. -/
theorem dirichletFunctional_sub_eq_half_grad_norm_sq [DecidableEq ι]
    (F : Lp ℝ 2 (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 u (v : W1p mu Omega 2) = dirichletForcing F v)
    (hwu : w - u ∈ w1p0Submodule mu Omega 2) :
    (dirichletEnergy w - ⟪F, W1p.value w⟫_ℝ) - (dirichletEnergy u - ⟪F, W1p.value u⟫_ℝ) =
      (1 / 2 : ℝ) * ‖W1p.gradient (u - w)‖ ^ 2 := by
  set v : W1p0 mu Omega 2 := ⟨w - u, hwu⟩
  have hgw_sub : W1p.gradient (v : W1p mu Omega 2) = W1p.gradient w - W1p.gradient u := by
    simpa only [W1p.gradientL_apply] using map_sub W1p.gradientL w u
  have hgw : W1p.gradient w = W1p.gradient u + W1p.gradient (v : W1p mu Omega 2) := by
    rw [hgw_sub]; abel
  have hvw_sub : W1p.value (v : W1p mu Omega 2) = W1p.value w - W1p.value u := by
    simpa only [W1p.valueL_apply] using map_sub W1p.valueL w u
  have hvw : W1p.value w = W1p.value u + W1p.value (v : W1p mu Omega 2) := by
    rw [hvw_sub]; abel
  have hguw : ‖W1p.gradient (u - w)‖ = ‖W1p.gradient (v : W1p mu Omega 2)‖ := by
    have hneg : W1p.gradient (u - w) = -(W1p.gradient (v : W1p mu Omega 2)) := by
      rw [hgw_sub, W1p.gradient_sub, neg_sub]
    rw [hneg, norm_neg]
  have hel : ⟪W1p.gradient u, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
      ⟪F, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
    simpa only [energyFormH1_one_zero_zero_eq_inner, dirichletForcing_apply] using hu v
  rw [dirichletEnergy_def, dirichletEnergy_def, hgw, hvw, norm_add_sq_real, inner_add_right,
    hel, hguw]
  ring

/-- Weak Poisson residual functional `v ↦ ∫_Ω F v - ∫_Ω ∇w · ∇v` on `H¹₀(Ω)` representing
`Δw + F ∈ H⁻¹(Ω)` in distributional pairing against test functions `v ∈ H¹₀(Ω)`. -/
def poissonWeakResidual (F : Lp ℝ 2 (mu.restrict Omega)) (w : W1p mu Omega 2)
    (v : W1p0 mu Omega 2) : ℝ :=
  ⟪F, W1p.value (v : W1p mu Omega 2)⟫_ℝ -
    ⟪W1p.gradient w, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ

lemma poissonWeakResidual_def (F : Lp ℝ 2 (mu.restrict Omega)) (w : W1p mu Omega 2)
    (v : W1p0 mu Omega 2) :
    poissonWeakResidual F w v =
      ⟪F, W1p.value (v : W1p mu Omega 2)⟫_ℝ -
        ⟪W1p.gradient w, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by rfl

/-- Canonical `H⁻¹(Ω)` dual norm of a functional `Λ : H¹₀(Ω) → ℝ` with respect to the Dirichlet
seminorm `‖∇v‖_{L²(Ω)}`: `‖Λ‖_{H⁻¹(Ω)} = sup { |Λ(v)| : v ∈ H¹₀(Ω), ‖∇v‖_{L²(Ω)} ≤ 1 }`. -/
def hNegOneNorm (Λ : W1p0 mu Omega 2 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : W1p0 mu Omega 2,
    ‖W1p.gradient (v : W1p mu Omega 2)‖ ≤ 1 ∧ r = |Λ v| }

lemma hNegOneNorm_def (Λ : W1p0 mu Omega 2 → ℝ) :
    hNegOneNorm Λ =
      sSup { r : ℝ | ∃ v : W1p0 mu Omega 2,
        ‖W1p.gradient (v : W1p mu Omega 2)‖ ≤ 1 ∧ r = |Λ v| } := by rfl

/-- Dual-norm error equivalence `‖Δw + F‖_{H⁻¹(Ω)} = ‖∇(u - w)‖_{L²(Ω)}` for a weak solution
`u ∈ H¹(Ω)` of `-Δu = F` and any competitor `w ∈ H¹(Ω)` matching the boundary trace of `u`. -/
theorem hNegOneNorm_poissonWeakResidual_eq [DecidableEq ι]
    (F : Lp ℝ 2 (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 u (v : W1p mu Omega 2) = dirichletForcing F v)
    (hwu : w - u ∈ w1p0Submodule mu Omega 2) :
    hNegOneNorm (poissonWeakResidual F w) = ‖W1p.gradient (u - w)‖ := by
  have hres : ∀ v : W1p0 mu Omega 2,
      poissonWeakResidual F w v =
        ⟪W1p.gradient (u - w), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
    intro v
    have h1 := hu v
    rw [energyFormH1_one_zero_zero_eq_inner, dirichletForcing_apply] at h1
    rw [poissonWeakResidual_def, ← h1, ← inner_sub_left, W1p.gradient_sub]
  set S : Set ℝ := { r : ℝ | ∃ v : W1p0 mu Omega 2,
    ‖W1p.gradient (v : W1p mu Omega 2)‖ ≤ 1 ∧ r = |poissonWeakResidual F w v| }
  have hzero_mem : (0 : ℝ) ∈ S := by
    refine ⟨0, ?_, ?_⟩
    · simp only [ZeroMemClass.coe_zero, ← W1p.gradientL_apply, map_zero, norm_zero, zero_le_one]
    · simp [hres, ← W1p.gradientL_apply]
  have hupper : ∀ r ∈ S, r ≤ ‖W1p.gradient (u - w)‖ := by
    rintro r ⟨v, hv, rfl⟩
    rw [hres v]
    calc |⟪W1p.gradient (u - w), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ|
        ≤ ‖W1p.gradient (u - w)‖ * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖W1p.gradient (u - w)‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = ‖W1p.gradient (u - w)‖ := mul_one _
  have hbdd : BddAbove S := ⟨‖W1p.gradient (u - w)‖, hupper⟩
  rw [hNegOneNorm_def]
  refine le_antisymm (csSup_le ⟨0, hzero_mem⟩ hupper) ?_
  by_cases h0 : ‖W1p.gradient (u - w)‖ = 0
  · rw [h0]; exact le_csSup hbdd hzero_mem
  · have hpos : 0 < ‖W1p.gradient (u - w)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have huw : u - w ∈ w1p0Submodule mu Omega 2 := by
      simpa [neg_sub] using (w1p0Submodule mu Omega 2).toSubmodule.neg_mem hwu
    set v0 : W1p0 mu Omega 2 := (‖W1p.gradient (u - w)‖⁻¹) • ⟨u - w, huw⟩
    have hgv0 : W1p.gradient (v0 : W1p mu Omega 2) =
        ‖W1p.gradient (u - w)‖⁻¹ • W1p.gradient (u - w) := by
      simp only [v0, SetLike.val_smul, ← W1p.gradientL_apply, map_smul]
    refine le_csSup hbdd ⟨v0, ?_, ?_⟩
    · rw [hgv0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    · rw [hres v0, hgv0, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ h0, one_mul, abs_of_pos hpos]

/-- Squared gradient-error equivalence `‖∇(u - w)‖²_{L²(Ω)} = ‖Δw + F‖²_{H⁻¹(Ω)}`. -/
theorem grad_norm_sq_eq_hNegOneNorm_sq [DecidableEq ι]
    (F : Lp ℝ 2 (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 u (v : W1p mu Omega 2) = dirichletForcing F v)
    (hwu : w - u ∈ w1p0Submodule mu Omega 2) :
    ‖W1p.gradient (u - w)‖ ^ 2 = hNegOneNorm (poissonWeakResidual F w) ^ 2 := by
  rw [hNegOneNorm_poissonWeakResidual_eq F hu hwu]

/-- Excess Dirichlet functional expressed in terms of the `H⁻¹(Ω)` residual norm:
`(I(w) - ∫_Ω F w) - (I(u) - ∫_Ω F u) = (1 / 2) ‖Δw + F‖²_{H⁻¹(Ω)}`. -/
theorem dirichletFunctional_sub_eq_half_hNegOneNorm_sq [DecidableEq ι]
    (F : Lp ℝ 2 (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 u (v : W1p mu Omega 2) = dirichletForcing F v)
    (hwu : w - u ∈ w1p0Submodule mu Omega 2) :
    (dirichletEnergy w - ⟪F, W1p.value w⟫_ℝ) - (dirichletEnergy u - ⟪F, W1p.value u⟫_ℝ) =
      (1 / 2 : ℝ) * hNegOneNorm (poissonWeakResidual F w) ^ 2 := by
  rw [dirichletFunctional_sub_eq_half_grad_norm_sq F hu hwu,
    grad_norm_sq_eq_hNegOneNorm_sq F hu hwu]

/-- Global minimization of `dirichletFunctional F` on `H¹₀(Ω)` is equivalent to being a weak
solution of `-Δu = F` in `H¹₀(Ω)`. -/
theorem isGlobalMin_dirichletFunctional_iff [DecidableEq ι] (F : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    (∀ w : W1p0 mu Omega 2, dirichletFunctional F u ≤ dirichletFunctional F w) ↔
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 F u := by
  rw [isWeakSolutionDirichlet_iff]
  constructor
  · intro hmin v
    rw [← dirichletForcing_apply_eq_setIntegral, energyFormH1_one_zero_zero_eq_inner,
      dirichletForcing_apply]
    have hquad : ∀ t : ℝ, 0 ≤ t * (⟪W1p.gradient (u : W1p mu Omega 2),
        W1p.gradient (v : W1p mu Omega 2)⟫_ℝ - ⟪F, W1p.value (v : W1p mu Omega 2)⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * ‖W1p.gradient (v : W1p mu Omega 2)‖ ^ 2 := by
      intro t
      have hle := hmin (u + t • v)
      simp only [dirichletFunctional_def, dirichletEnergy_def, dirichletForcing_apply] at hle
      have hg : W1p.gradient ((u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) =
          W1p.gradient (u : W1p mu Omega 2) + t • W1p.gradient (v : W1p mu Omega 2) := by
        simp only [Submodule.coe_add, SetLike.val_smul, ← W1p.gradientL_apply, map_add, map_smul]
      have hv : W1p.value ((u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) =
          W1p.value (u : W1p mu Omega 2) + t • W1p.value (v : W1p mu Omega 2) := by
        simp only [Submodule.coe_add, SetLike.val_smul, ← W1p.valueL_apply, map_add, map_smul]
      rw [hg, hv, norm_add_sq_real, inner_smul_right, inner_add_right, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
      linarith
    exact sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg (sq_nonneg _) hquad)
  · intro hu w
    have hu' : ∀ v : W1p0 mu Omega 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
          dirichletForcing F v := fun v ↦
      (hu v).trans (dirichletForcing_apply_eq_setIntegral F v).symm
    have hwu : (w : W1p mu Omega 2) - (u : W1p mu Omega 2) ∈ w1p0Submodule mu Omega 2 :=
      Submodule.sub_mem _ w.2 u.2
    have hdiff := dirichletFunctional_sub_eq_half_grad_norm_sq F hu' hwu
    simp only [dirichletFunctional_def, dirichletForcing_apply]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖W1p.gradient ((u : W1p mu Omega 2) -
        (w : W1p mu Omega 2))‖ ^ 2 := by positivity
    linarith

/-- **Existence and uniqueness of the Dirichlet energy minimizer** on `H¹₀(Ω)` when the Laplacian
energy form is coercive (which holds on every bounded open domain `Ω ⊂ ℝᵈ` by Lax–Milgram). -/
theorem existsUnique_min_dirichletFunctional_of_isCoercive [DecidableEq ι]
    (hcoeff : MemLp (fun x : EuclideanSpace ℝ ι ↦
      energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
        ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Omega))
    (hcoer : IsCoercive (energyFormH1L0 hcoeff))
    (F : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, ∀ w : W1p0 mu Omega 2,
      dirichletFunctional F u ≤ dirichletFunctional F w := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isWeakSolutionDirichlet hcoeff hcoer F
  exact ⟨u, (isGlobalMin_dirichletFunctional_iff F u).mpr hu,
    fun w hw ↦ huniq w ((isGlobalMin_dirichletFunctional_iff F w).mp hw)⟩

/-- **Existence and uniqueness of the Dirichlet energy minimizer on bounded domains** in `ℝ^{d+1}`:
for any bounded open `Ω ⊂ ℝ^{d+1}` and `F ∈ L²(Ω)`, there is a unique global minimizer of
`w ↦ (1 / 2) ∫_Ω ‖∇w‖² - ∫_Ω F w` in `H¹₀(Ω)`. -/
theorem existsUnique_min_dirichletFunctional {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (F : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : W1p0 volume Omega 2, ∀ w : W1p0 volume Omega 2,
      dirichletFunctional F u ≤ dirichletFunctional F w := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨u, hu, huniq⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball F
  exact ⟨u, (isGlobalMin_dirichletFunctional_iff F u).mpr hu,
    fun w hw ↦ huniq w ((isGlobalMin_dirichletFunctional_iff F w).mp hw)⟩

/-! ### Backward-Euler Discrete L²-Gradient Flow Step on H¹₀(Ω) -/

/-- The backward-Euler discrete `L²`-gradient flow functional at time step `τ`:
`J_τ(w) = (1 / 2) ‖w - u_prev‖²_{L²(Ω)} + τ (I(w) - ∫_Ω F w dx)` on `H¹₀(Ω)`. -/
def backwardEulerFunctional (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (w : W1p0 mu Omega 2) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p.value (w : W1p mu Omega 2) - uPrev‖ ^ 2 +
    τ * dirichletFunctional F w

lemma backwardEulerFunctional_def (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (w : W1p0 mu Omega 2) :
    backwardEulerFunctional τ uPrev F w =
      (1 / 2 : ℝ) * ‖W1p.value (w : W1p mu Omega 2) - uPrev‖ ^ 2 +
        τ * dirichletFunctional F w := by rfl

/-- The weak backward-Euler equation `(u - u_prev) / τ - Δu = F` written in variational form:
`⟪u - u_prev, v⟫_{L²(Ω)} + τ ⟪∇u, ∇v⟫_{L²(Ω)} = τ ∫_Ω F v dx` for all `v ∈ H¹₀(Ω)`. -/
def IsWeakBackwardEulerStep (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) : Prop :=
  ∀ v : W1p0 mu Omega 2,
    ⟪W1p.value (u : W1p mu Omega 2) - uPrev, W1p.value (v : W1p mu Omega 2)⟫_ℝ +
      τ * ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
      τ * dirichletForcing F v

lemma isWeakBackwardEulerStep_iff (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) :
    IsWeakBackwardEulerStep τ uPrev F u ↔
      ∀ v : W1p0 mu Omega 2,
        ⟪W1p.value (u : W1p mu Omega 2) - uPrev, W1p.value (v : W1p mu Omega 2)⟫_ℝ +
          τ * ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          τ * dirichletForcing F v := Iff.rfl

/-- Exact quadratic excess identity for the backward-Euler discrete gradient flow functional:
when `u` solves the weak backward-Euler equation,
`J_τ(w) - J_τ(u) = (1 / 2) ‖w - u‖²_{L²(Ω)} + (τ / 2) ‖∇(w - u)‖²_{L²(Ω)}`. -/
theorem backwardEulerFunctional_sub_eq_of_isWeakBackwardEulerStep
    {τ : ℝ} {uPrev F : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu : IsWeakBackwardEulerStep τ uPrev F u) (w : W1p0 mu Omega 2) :
    backwardEulerFunctional τ uPrev F w - backwardEulerFunctional τ uPrev F u =
      (1 / 2 : ℝ) * ‖W1p.value ((w - u : W1p0 mu Omega 2) : W1p mu Omega 2)‖ ^ 2 +
        (τ / 2) * ‖W1p.gradient ((w - u : W1p0 mu Omega 2) : W1p mu Omega 2)‖ ^ 2 := by
  set d : W1p0 mu Omega 2 := w - u
  have hdv : W1p.value (d : W1p mu Omega 2) =
      W1p.value (w : W1p mu Omega 2) - W1p.value (u : W1p mu Omega 2) := by
    simp only [d, Submodule.coe_sub, ← W1p.valueL_apply, map_sub]
  have hvw : W1p.value (w : W1p mu Omega 2) =
      W1p.value (u : W1p mu Omega 2) + W1p.value (d : W1p mu Omega 2) := by rw [hdv]; abel
  have hv : W1p.value (w : W1p mu Omega 2) - uPrev =
      (W1p.value (u : W1p mu Omega 2) - uPrev) + W1p.value (d : W1p mu Omega 2) := by rw [hdv]; abel
  have hgw : W1p.gradient (w : W1p mu Omega 2) =
      W1p.gradient (u : W1p mu Omega 2) + W1p.gradient (d : W1p mu Omega 2) := by
    have hd : W1p.gradient (d : W1p mu Omega 2) =
        W1p.gradient (w : W1p mu Omega 2) - W1p.gradient (u : W1p mu Omega 2) := by
      simp only [d, Submodule.coe_sub, ← W1p.gradientL_apply, map_sub]
    rw [hd]; abel
  have hel := hu d
  simp only [backwardEulerFunctional_def, dirichletFunctional_def, dirichletEnergy_def,
    dirichletForcing_apply] at hel ⊢
  rw [hv, hvw, hgw, norm_add_sq_real, norm_add_sq_real, inner_add_right]
  linarith

/-- Euler–Lagrange characterization of the discrete gradient flow step: for `τ > 0`, a function
`u ∈ H¹₀(Ω)` minimizes the backward-Euler functional
`w ↦ (1 / 2) ‖w - u_prev‖²_{L²} + τ (I(w) - ∫_Ω F w)` if and only if `u` satisfies the weak
backward-Euler equation `(u - u_prev) / τ - Δu = F`. -/
theorem isGlobalMin_backwardEulerFunctional_iff {τ : ℝ} (hτ : 0 < τ)
    (uPrev F : Lp ℝ 2 (mu.restrict Omega)) (u : W1p0 mu Omega 2) :
    (∀ w : W1p0 mu Omega 2,
      backwardEulerFunctional τ uPrev F u ≤ backwardEulerFunctional τ uPrev F w) ↔
      IsWeakBackwardEulerStep τ uPrev F u := by
  constructor
  · intro hmin v
    set vu : Lp ℝ 2 (mu.restrict Omega) := W1p.value (u : W1p mu Omega 2)
    set vv : Lp ℝ 2 (mu.restrict Omega) := W1p.value (v : W1p mu Omega 2)
    set gu : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) := W1p.gradient (u : W1p mu Omega 2)
    set gv : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) := W1p.gradient (v : W1p mu Omega 2)
    have hquad : ∀ t : ℝ, 0 ≤ t * (⟪vu - uPrev, vv⟫_ℝ + τ * ⟪gu, gv⟫_ℝ - τ * ⟪F, vv⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * (‖vv‖ ^ 2 + τ * ‖gv‖ ^ 2) := by
      intro t
      have hle := hmin (u + t • v)
      have hv_add : W1p.value ((u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) = vu + t • vv := by
        simp only [vu, vv, Submodule.coe_add, SetLike.val_smul, ← W1p.valueL_apply, map_add,
          map_smul]
      have hg_add : W1p.gradient ((u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) =
          gu + t • gv := by
        simp only [gu, gv, Submodule.coe_add, SetLike.val_smul, ← W1p.gradientL_apply, map_add,
          map_smul]
      have h1 : ‖(vu + t • vv) - uPrev‖ ^ 2 =
          ‖vu - uPrev‖ ^ 2 + 2 * t * ⟪vu - uPrev, vv⟫_ℝ + t ^ 2 * ‖vv‖ ^ 2 := by
        rw [show (vu + t • vv) - uPrev = (vu - uPrev) + t • vv by abel, norm_add_sq_real,
          inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have h2 : ‖gu + t • gv‖ ^ 2 = ‖gu‖ ^ 2 + 2 * t * ⟪gu, gv⟫_ℝ + t ^ 2 * ‖gv‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have h3 : ⟪F, vu + t • vv⟫_ℝ = ⟪F, vu⟫_ℝ + t * ⟪F, vv⟫_ℝ := by
        rw [inner_add_right, inner_smul_right]
      simp only [backwardEulerFunctional_def, dirichletFunctional_def, dirichletEnergy_def,
        dirichletForcing_apply] at hle
      rw [hv_add, hg_add, h1, h2, h3] at hle
      linarith
    rw [dirichletForcing_apply]
    exact sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg (by positivity) hquad)
  · intro hu w
    have hdiff := backwardEulerFunctional_sub_eq_of_isWeakBackwardEulerStep hu w
    have hnonneg : 0 ≤ (1 / 2 : ℝ) *
        ‖W1p.value ((w - u : W1p0 mu Omega 2) : W1p mu Omega 2)‖ ^ 2 +
        (τ / 2) * ‖W1p.gradient ((w - u : W1p0 mu Omega 2) : W1p mu Omega 2)‖ ^ 2 := by
      positivity
    linarith

private lemma energyFormH1_tau_laplacian_add_mass [DecidableEq ι] (τ : ℝ)
    (w v : W1p0 mu Omega 2) :
    energyFormH1 (fun _ ↦ τ • (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ 1)
        (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
      τ * ⟪W1p.gradient (w : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ +
        ⟪W1p.value (w : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [energyFormH1_def]
  have hpt : ∀ x,
      energyIntegrand ((fun _ ↦ τ • (1 : Matrix ι ι ℝ)) x)
        ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((fun _ ↦ (1 : ℝ)) x)
        (jetField (w : W1p mu Omega 2) x) (jetField (v : W1p mu Omega 2) x) =
      τ * ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ +
        W1p.value (w : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x := fun x ↦ by
    simp [energyIntegrand_apply, driftForm_apply, massForm_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint1 : Integrable (fun x ↦ τ *
      ⟪W1p.gradient (w : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ)
      (mu.restrict Omega) :=
    ((L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (w : W1p mu Omega 2))
      (W1p.gradient (v : W1p mu Omega 2))).const_mul τ)
  have hint2 : Integrable (fun x ↦
      W1p.value (w : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) := by
    simpa [RCLike.inner_apply, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (W1p.value (w : W1p mu Omega 2))
        (W1p.value (v : W1p mu Omega 2))
  rw [integral_add hint1 hint2, integral_const_mul, L2.inner_def, L2.inner_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Existence and uniqueness of the backward-Euler `L²`-gradient flow step: for any open domain
`Ω ⊂ ℝᵈ`, any `τ > 0`, and any `u_prev, F ∈ L²(Ω)`, there exists a unique global minimizer
`u ∈ H¹₀(Ω)` of the discrete gradient flow functional
`w ↦ (1 / 2) ‖w - u_prev‖²_{L²} + τ (I(w) - ∫_Ω F w)`. -/
theorem existsUnique_min_backwardEulerFunctional {τ : ℝ} (hτ : 0 < τ)
    (uPrev F : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, ∀ w : W1p0 mu Omega 2,
      backwardEulerFunctional τ uPrev F u ≤ backwardEulerFunctional τ uPrev F w := by
  classical
  have hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι))
      (fun _ ↦ τ • (1 : Matrix ι ι ℝ)) τ τ :=
    uniformlyEllipticOn_const_smul_one_self (Omega : Set (EuclideanSpace ℝ ι)) hτ
  obtain ⟨u, hu, huniq⟩ :=
    hell.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound
      (b := 0) (c := fun _ ↦ (1 : ℝ)) (beta := 0) (gamma := 1) (delta := 1)
      aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      (by linarith) (uPrev + τ • F)
  have hiff : ∀ w : W1p0 mu Omega 2,
      IsWeakBackwardEulerStep τ uPrev F w ↔
        IsWeakSolutionDirichlet (fun _ ↦ τ • (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ 1)
          (uPrev + τ • F) w := by
    intro w
    rw [isWeakBackwardEulerStep_iff, isWeakSolutionDirichlet_iff]
    constructor <;> intro hw v <;> have hv := hw v
    · rw [← dirichletForcing_apply_eq_setIntegral, energyFormH1_tau_laplacian_add_mass,
        dirichletForcing_apply, inner_add_left, inner_smul_left]
      simp only [conj_trivial, inner_sub_left, dirichletForcing_apply] at hv ⊢
      linarith
    · rw [← dirichletForcing_apply_eq_setIntegral, energyFormH1_tau_laplacian_add_mass,
        dirichletForcing_apply, inner_add_left, inner_smul_left] at hv
      simp only [conj_trivial, inner_sub_left, dirichletForcing_apply] at hv ⊢
      linarith
  exact ⟨u, (isGlobalMin_backwardEulerFunctional_iff hτ uPrev F u).mpr ((hiff u).mpr hu),
    fun w hw ↦ huniq w ((hiff w).mp ((isGlobalMin_backwardEulerFunctional_iff hτ uPrev F w).mp hw))⟩

/-! ### Backward-Euler Discrete L²-Gradient Flow Step on H¹(Ω) (Homogeneous Neumann) -/

/-- The backward-Euler discrete `L²`-gradient flow functional on the full Sobolev space
`H¹(Ω) = W^{1,2}(Ω)` (homogeneous Neumann boundary conditions):
`J_τ(w) = (1 / 2) ‖w - u_prev‖²_{L²(Ω)} + τ (I(w) - ∫_Ω F w dx)`. -/
def backwardEulerFunctionalH1 (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (w : W1p mu Omega 2) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p.value w - uPrev‖ ^ 2 + τ * (dirichletEnergy w - ⟪F, W1p.value w⟫_ℝ)

lemma backwardEulerFunctionalH1_def (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (w : W1p mu Omega 2) :
    backwardEulerFunctionalH1 τ uPrev F w =
      (1 / 2 : ℝ) * ‖W1p.value w - uPrev‖ ^ 2 +
        τ * (dirichletEnergy w - ⟪F, W1p.value w⟫_ℝ) := by rfl

/-- The weak backward-Euler equation on `H¹(Ω)` (homogeneous Neumann boundary conditions):
`⟪u - u_prev, v⟫_{L²(Ω)} + τ ⟪∇u, ∇v⟫_{L²(Ω)} = τ ⟪F, v⟫_{L²(Ω)}` for all `v ∈ H¹(Ω)`. -/
def IsWeakBackwardEulerStepH1 (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) : Prop :=
  ∀ v : W1p mu Omega 2,
    ⟪W1p.value u - uPrev, W1p.value v⟫_ℝ + τ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
      τ * ⟪F, W1p.value v⟫_ℝ

lemma isWeakBackwardEulerStepH1_iff (τ : ℝ) (uPrev F : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p mu Omega 2) :
    IsWeakBackwardEulerStepH1 τ uPrev F u ↔
      ∀ v : W1p mu Omega 2,
        ⟪W1p.value u - uPrev, W1p.value v⟫_ℝ + τ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
          τ * ⟪F, W1p.value v⟫_ℝ := Iff.rfl

/-- Exact quadratic excess identity for the backward-Euler functional on `H¹(Ω)`: when `u ∈ H¹(Ω)`
solves the weak Neumann backward-Euler equation,
`J_τ(w) - J_τ(u) = (1 / 2) ‖w - u‖²_{L²(Ω)} + (τ / 2) ‖∇(w - u)‖²_{L²(Ω)}`. -/
theorem backwardEulerFunctionalH1_sub_eq_of_isWeakBackwardEulerStepH1
    {τ : ℝ} {uPrev F : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : IsWeakBackwardEulerStepH1 τ uPrev F u) (w : W1p mu Omega 2) :
    backwardEulerFunctionalH1 τ uPrev F w - backwardEulerFunctionalH1 τ uPrev F u =
      (1 / 2 : ℝ) * ‖W1p.value (w - u)‖ ^ 2 + (τ / 2) * ‖W1p.gradient (w - u)‖ ^ 2 := by
  have hdv : W1p.value (w - u) = W1p.value w - W1p.value u := by
    simpa only [W1p.valueL_apply] using map_sub W1p.valueL w u
  have hvw : W1p.value w = W1p.value u + W1p.value (w - u) := by rw [hdv]; abel
  have hv : W1p.value w - uPrev = (W1p.value u - uPrev) + W1p.value (w - u) := by rw [hvw]; abel
  have hgw : W1p.gradient w = W1p.gradient u + W1p.gradient (w - u) := by
    rw [W1p.gradient_sub]; abel
  have hel := hu (w - u)
  simp only [backwardEulerFunctionalH1_def, dirichletEnergy_def]
  rw [hv, hvw, hgw, norm_add_sq_real, norm_add_sq_real, inner_add_right]
  linarith

/-- Euler–Lagrange characterization of the discrete gradient flow step on `H¹(Ω)`: for `τ > 0`,
`u ∈ H¹(Ω)` globally minimizes `backwardEulerFunctionalH1 τ uPrev F` if and only if `u` solves the
weak homogeneous-Neumann backward-Euler equation. -/
theorem isGlobalMin_backwardEulerFunctionalH1_iff {τ : ℝ} (hτ : 0 < τ)
    (uPrev F : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    (∀ w : W1p mu Omega 2,
      backwardEulerFunctionalH1 τ uPrev F u ≤ backwardEulerFunctionalH1 τ uPrev F w) ↔
      IsWeakBackwardEulerStepH1 τ uPrev F u := by
  constructor
  · intro hmin v
    set vu := W1p.value u; set vv := W1p.value v
    set gu := W1p.gradient u; set gv := W1p.gradient v
    have hquad : ∀ t : ℝ, 0 ≤ t * (⟪vu - uPrev, vv⟫_ℝ + τ * ⟪gu, gv⟫_ℝ - τ * ⟪F, vv⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * (‖vv‖ ^ 2 + τ * ‖gv‖ ^ 2) := by
      intro t
      have hle := hmin (u + t • v)
      have hv_add : W1p.value (u + t • v) = vu + t • vv := by
        simp only [vu, vv, ← W1p.valueL_apply, map_add, map_smul]
      have hg_add : W1p.gradient (u + t • v) = gu + t • gv := by
        simp only [gu, gv, ← W1p.gradientL_apply, map_add, map_smul]
      have h1 : ‖(vu + t • vv) - uPrev‖ ^ 2 =
          ‖vu - uPrev‖ ^ 2 + 2 * t * ⟪vu - uPrev, vv⟫_ℝ + t ^ 2 * ‖vv‖ ^ 2 := by
        rw [show (vu + t • vv) - uPrev = (vu - uPrev) + t • vv by abel, norm_add_sq_real,
          inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have h2 : ‖gu + t • gv‖ ^ 2 = ‖gu‖ ^ 2 + 2 * t * ⟪gu, gv⟫_ℝ + t ^ 2 * ‖gv‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have h3 : ⟪F, vu + t • vv⟫_ℝ = ⟪F, vu⟫_ℝ + t * ⟪F, vv⟫_ℝ := by
        rw [inner_add_right, inner_smul_right]
      simp only [backwardEulerFunctionalH1_def, dirichletEnergy_def] at hle
      rw [hv_add, hg_add, h1, h2, h3] at hle
      linarith
    exact sub_eq_zero.mp (eq_zero_of_forall_quad_nonneg (by positivity) hquad)
  · intro hu w
    have hdiff := backwardEulerFunctionalH1_sub_eq_of_isWeakBackwardEulerStepH1 hu w
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖W1p.value (w - u)‖ ^ 2 +
        (τ / 2) * ‖W1p.gradient (w - u)‖ ^ 2 := by positivity
    linarith

/-- Unconditional existence and uniqueness of the backward-Euler `L²`-gradient flow step on
`H¹(Ω)` (homogeneous Neumann boundary conditions): for any open `Ω ⊂ ℝᵈ`, any Haar measure `μ`,
any `τ > 0`, and any `u_prev, F ∈ L²(Ω)`, there exists a unique global minimizer `u ∈ H¹(Ω)` of
`w ↦ (1 / 2) ‖w - u_prev‖²_{L²} + τ (I(w) - ∫_Ω F w)`. -/
theorem existsUnique_min_backwardEulerFunctionalH1 {τ : ℝ} (hτ : 0 < τ)
    (uPrev F : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p mu Omega 2, ∀ w : W1p mu Omega 2,
      backwardEulerFunctionalH1 τ uPrev F u ≤ backwardEulerFunctionalH1 τ uPrev F w := by
  let B : W1p mu Omega 2 →L[ℝ] W1p mu Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp W1p.valueL W1p.valueL +
      τ • ((innerSL ℝ).bilinearComp W1p.gradientL W1p.gradientL)
  let ℓ : StrongDual ℝ (W1p mu Omega 2) := (innerSL ℝ (uPrev + τ • F)).comp W1p.valueL
  have hB_apply : ∀ u v : W1p mu Omega 2,
      B u v = ⟪W1p.value u, W1p.value v⟫_ℝ + τ * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
    intro u v; simp [B]
  have hℓ_apply : ∀ v : W1p mu Omega 2, ℓ v = ⟪uPrev, W1p.value v⟫_ℝ + τ * ⟪F, W1p.value v⟫_ℝ := by
    intro v; simp [ℓ]
  have hcoer : IsCoercive B := by
    refine ⟨min 1 τ, lt_min zero_lt_one hτ, fun v ↦ ?_⟩
    rw [hB_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v, mul_add]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 τ) (sq_nonneg ‖W1p.value v‖))
      (mul_le_mul_of_nonneg_right (min_le_right 1 τ) (sq_nonneg ‖W1p.gradient v‖))
  obtain ⟨u, hu, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  have hiff : ∀ w : W1p mu Omega 2,
      IsWeakBackwardEulerStepH1 τ uPrev F w ↔ ∀ v : W1p mu Omega 2, B w v = ℓ v := by
    intro w
    rw [isWeakBackwardEulerStepH1_iff]
    refine forall_congr' fun v ↦ ?_
    rw [hB_apply, hℓ_apply, inner_sub_left]
    constructor <;> intro h <;> linarith
  refine ⟨u, (isGlobalMin_backwardEulerFunctionalH1_iff hτ uPrev F u).mpr ((hiff u).mpr hu), ?_⟩
  intro w hw
  exact huniq w ((hiff w).mp ((isGlobalMin_backwardEulerFunctionalH1_iff hτ uPrev F w).mp hw))

end VariationalSobolev

end Papers.arxiv_2206_00290
