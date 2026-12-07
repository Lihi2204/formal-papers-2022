module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v2. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import Papers.arxiv_2210_00518.PINNLoss

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# PINN Applications: Burgers and Allen–Cahn Equations

Formalizes Sections 5.1 and 5.2 (Burgers and Allen–Cahn equations) of Marat S. Mukhametzhanov,
*High Precision Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by
Physics-Informed Neural Networks* (`arXiv:2210.00518v2`, lines 375–459), building on the
5-hidden-layer PINN architecture and Taylor `PointSetBC` loss functionals in
`Papers.arxiv_2210_00518.PINNLoss`.

## Main declarations (`Papers.arxiv_2210_00518.*`)

- **Burgers equation**: `burgersNu`, `burgersNu_pos`, `burgersOp`,
  `burgersOp_eq_tauCeti_viscousBurgersResidual`, `burgersRHS`, `burgersIC`, `burgersIC_endpoints`,
  `burgersBoundaryTrace`, `burgersPINNLoss`, `burgersTaylorPINNLoss`, `burgersANNPINNLoss`,
  `burgersANNTaylorPINNLoss`, `burgersPINNLoss_nonneg`, `burgersTaylorPINNLoss_nonneg`,
  `burgersANNPINNLoss_nonneg`, `burgersANNTaylorPINNLoss_nonneg`, `burgersPINNLoss_eq_zero_iff`,
  `burgersPINNLoss_eq_zero_of_exact`, `isMinOn_burgersPINNLoss_of_exact`,
  `burgersTaylorPINNLoss_eq_zero_iff`, `burgersANNPINNLoss_eq_zero_iff`,
  `burgersANNTaylorPINNLoss_eq_zero_iff`, `burgersTaylorPINNLoss_exact_le`,
  `burgers_paperAlgDeriv_one`, `burgers_paperAlgDeriv_two`, `woodBurgersSol_burgersOp_eq_zero`,
  `burgersPINNLoss_zero_pos`, `burgersANNPINNLoss_zeroPaperPINN_pos`.
- **Allen–Cahn equation**: `allenCahnD`, `allenCahnD_pos`, `allenCahnOp`, `allenCahnRHS`,
  `allenCahnIC`, `allenCahnPeriodicTrace`, `allenCahnPINNLoss`, `allenCahnTaylorPINNLoss`,
  `allenCahnANNPINNLoss`, `allenCahnANNTaylorPINNLoss`, `allenCahnPINNLoss_nonneg`,
  `allenCahnTaylorPINNLoss_nonneg`, `allenCahnANNPINNLoss_nonneg`,
  `allenCahnANNTaylorPINNLoss_nonneg`, `allenCahnPINNLoss_eq_zero_iff`,
  `allenCahnPINNLoss_eq_zero_of_exact`, `isMinOn_allenCahnPINNLoss_of_exact`,
  `allenCahnTaylorPINNLoss_eq_zero_iff`, `allenCahnANNPINNLoss_eq_zero_iff`,
  `allenCahnANNTaylorPINNLoss_eq_zero_iff`, `allenCahnTaylorPINNLoss_exact_le`,
  `allenCahnIC_endpoint_value_eq`, `allenCahnIC_endpoint_deriv_ne`, `allenCahn_paperAlgDeriv_one`,
  `allenCahnPINNLoss_const_one_pos`, `allenCahnANNPINNLoss_zeroPaperPINN_pos`.

## Source correspondence

`pde_diff.tex` (`arXiv:2210.00518v2`):
- Section 5.1, Eqs. (32)–(33) (lines 375–415): Burgers equation
  ($\nu = 0.01 / \pi$, Dirichlet BCs at $x = \pm 1$, initial data $-\sin(\pi x)$), field/ANN
  PINN and Taylor losses, Algorithm 1 time derivatives, Wood Cole–Hopf bridge, and witnesses.
- Section 5.2, Eqs. (34)–(35) (lines 417–459): Allen–Cahn
  equation ($d = 0.0001$, periodic BCs on $(U, U_x)$ at $x = \pm 1$, initial data
  $x^2 \cos(\pi x)$), field/ANN PINN and Taylor losses, endpoint slope jump, Algorithm 1 first
  time derivative, and witnesses.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_00518

open PaperLib (TruncatedPolynomial)
open Set
open scoped ContDiff Nat

private lemma mul_dirichletLoss_pos {X Y : Type*} [NormedAddCommGroup Y] {ι : Type*} [Fintype ι]
    {w : ℝ} (hw : 0 < w) (target : X → Y) (pts : ι → X) (u : X → Y) {k₀ : ι}
    (hk₀ : u (pts k₀) ≠ target (pts k₀)) :
    0 < w * NeuralNetwork.dirichletBoundaryLoss target pts u := by
  rw [NeuralNetwork.dirichletBoundaryLoss_eq]
  have hk : 0 < ‖u (pts k₀) - target (pts k₀)‖ ^ 2 := by
    positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hk₀)]
  exact mul_pos hw (div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, hk⟩)
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k₀⟩)))

private lemma deriv_fin1_const (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun ξ (_ : Fin 1) ↦ g ξ) x = fun _ ↦ deriv g x := by
  classical
  by_cases hg : DifferentiableAt ℝ g x
  · exact (hasDerivAt_pi.mpr fun _ ↦ hg.hasDerivAt).deriv
  · have hpi : ¬ DifferentiableAt ℝ (fun ξ (_ : Fin 1) ↦ g ξ) x := fun hd ↦
      hg (((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).differentiableAt).comp x hd)
    rw [deriv_zero_of_not_differentiableAt hpi, deriv_zero_of_not_differentiableAt hg]; rfl

private lemma scalar_dataLoss_eq_euclid {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (obs : ι → Fin 1 → ℝ) (u : X → ℝ) :
    NeuralNetwork.dataLoss pts (fun p ↦ obs p 0) u =
      NeuralNetwork.dataLoss pts (fun p ↦ WithLp.toLp 2 (obs p))
        (fun q ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u q)) := by
  rw [NeuralNetwork.dataLoss_def, NeuralNetwork.dataLoss_def]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply, Real.norm_eq_abs]

/-! ### 1. Burgers Equation -/

section Burgers

/-- Paper viscosity constant `ν = 0.01 / π` (`pde_diff.tex`, eq. 32). -/
@[expose] noncomputable def burgersNu : ℝ := 0.01 / Real.pi

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersNu`. -/
theorem burgersNu_def : burgersNu = 0.01 / Real.pi := rfl

/-- Positivity of `Papers.arxiv_2210_00518.burgersNu`. -/
theorem burgersNu_pos : 0 < burgersNu := div_pos (by norm_num) Real.pi_pos

/-- Pointwise Burgers PDE residual `U_t + U U_x - ν U_{xx}` at `p = (t, x)`. -/
@[expose] noncomputable def burgersOp (ν : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst u p + u p * partialSnd u p - ν * partialSnd (partialSnd u) p

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersOp`. -/
theorem burgersOp_def (ν : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersOp ν u p = partialFst u p + u p * partialSnd u p - ν * partialSnd (partialSnd u) p := rfl

/-- Exact bridge between `Papers.arxiv_2210_00518.burgersOp` and
`TauCeti.PDE.viscousBurgersResidual`. -/
theorem burgersOp_eq_tauCeti_viscousBurgersResidual (ν : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersOp ν u p = TauCeti.PDE.viscousBurgersResidual ν (fun x t ↦ u (t, x)) p.2 p.1 := by
  rw [burgersOp_def, TauCeti.PDE.viscousBurgersResidual_apply, partialFst_def, partialSnd_def]
  change _ - ν * deriv (deriv (fun y ↦ u (p.1, y))) p.2 = _; ring

/-- First-order PDE RHS `F(u, u_x, u_{xx}, t, x) = -u u_x + ν u_{xx}` for Burgers. -/
@[expose] def burgersRHS (ν : ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
  fun u ux uxx _ _ j ↦ -u j * ux j + ν * uxx j

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersRHS`. -/
theorem burgersRHS_def (ν : ℝ) (u ux uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) :
    burgersRHS ν u ux uxx t x j = -u j * ux j + ν * uxx j := rfl

/-- Burgers initial condition `g(x) = -sin(π x)` (`pde_diff.tex`, eq. 33). -/
@[expose] noncomputable def burgersIC (x : ℝ) : ℝ := -Real.sin (Real.pi * x)

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersIC`. -/
theorem burgersIC_def (x : ℝ) : burgersIC x = -Real.sin (Real.pi * x) := rfl

/-- Burgers initial condition vanishes at both spatial endpoints `x = ±1`. -/
theorem burgersIC_endpoints : burgersIC (-1) = 0 ∧ burgersIC 1 = 0 := by simp [burgersIC_def]

/-- Boundary trace `(u(t, -1), u(t, 1))` in `EuclideanSpace ℝ (Fin 2)` for Burgers Dirichlet BC. -/
@[expose] def burgersBoundaryTrace (u : ℝ × ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u (t, -1), u (t, 1)]

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersBoundaryTrace`. -/
theorem burgersBoundaryTrace_def (u : ℝ × ℝ → ℝ) (t : ℝ) :
    burgersBoundaryTrace u t = WithLp.toLp 2 ![u (t, -1), u (t, 1)] := rfl

section BurgersLosses

variable {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
  (ν w_p w_b w_ic w_t : ℝ) (K : ℕ) (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ)
  (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)

/-- Standard PINN loss for the Burgers problem (eqs. 32–33). -/
@[expose] noncomputable def burgersPINNLoss (u : ℝ × ℝ → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_p w_b (burgersOp ν) 0 (fun v p ↦ burgersBoundaryTrace v p.1) 0
      pts_p (fun j ↦ (pts_b j, 0)) u +
    w_ic * NeuralNetwork.dirichletBoundaryLoss burgersIC pts_ic (fun x ↦ u (0, x))

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersPINNLoss`. -/
theorem burgersPINNLoss_def (u : ℝ × ℝ → ℝ) : burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u =
    NeuralNetwork.pinnLoss w_p w_b (burgersOp ν) 0 (fun v p ↦ burgersBoundaryTrace v p.1) 0
        pts_p (fun j ↦ (pts_b j, 0)) u +
      w_ic * NeuralNetwork.dirichletBoundaryLoss burgersIC pts_ic (fun x ↦ u (0, x)) := rfl

/-- Taylor `PointSetBC`-augmented PINN loss for the Burgers problem. -/
@[expose] noncomputable def burgersTaylorPINNLoss (u : ℝ × ℝ → ℝ) : ℝ :=
  burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u +
    w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
      (fun p ↦ taylorPointSetObs (burgersRHS ν) (fun x _ ↦ burgersIC x) K pts_x p 0) u

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersTaylorPINNLoss`. -/
theorem burgersTaylorPINNLoss_def (u : ℝ × ℝ → ℝ) :
    burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u =
      burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u +
        w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
          (fun p ↦ taylorPointSetObs (burgersRHS ν) (fun x _ ↦ burgersIC x) K pts_x p 0) u := rfl

/-- Standard PINN loss for a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN solving the Burgers
equation via `evalScalarPINN`. -/
@[expose]
noncomputable def burgersANNPINNLoss (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) : ℝ :=
  burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersANNPINNLoss`. -/
theorem burgersANNPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    burgersANNPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ =
      burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic
        (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

/-- Taylor `PointSetBC`-augmented PINN loss for a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN
solving the Burgers equation via `evalScalarPINN`. -/
@[expose] noncomputable def burgersANNTaylorPINNLoss (Φ : NeuralNetwork.ANN)
    (hΦ : IsPaperPINNArch 1 Φ) : ℝ :=
  burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
    (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.burgersANNTaylorPINNLoss`. -/
theorem burgersANNTaylorPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    burgersANNTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ =
      burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
        (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

variable {ν w_p w_b w_ic w_t} in
/-- `burgersPINNLoss` is nonnegative for nonnegative weights. -/
theorem burgersPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (u : ℝ × ℝ → ℝ) : 0 ≤ burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg hwp hwb _ _ _ _ _ _ _)
    (mul_nonneg hwic (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _))

variable {ν w_p w_b w_ic w_t} in
/-- `burgersTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem burgersTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (u : ℝ × ℝ → ℝ) :
    0 ≤ burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u :=
  add_nonneg (burgersPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic u)
    (mul_nonneg hwt (NeuralNetwork.dataLoss_nonneg _ _ _))

variable {ν w_p w_b w_ic} in
/-- `burgersANNPINNLoss` is nonnegative for nonnegative weights. -/
theorem burgersANNPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    0 ≤ burgersANNPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ :=
  burgersPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic _

variable {ν w_p w_b w_ic w_t} in
/-- `burgersANNTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem burgersANNTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    0 ≤ burgersANNTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ :=
  burgersTaylorPINNLoss_nonneg K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

variable {ν w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.burgersPINNLoss` on nonempty grids. -/
theorem burgersPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (u : ℝ × ℝ → ℝ) :
    burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u = 0 ↔
      (∀ i, burgersOp ν u (pts_p i) = 0) ∧
      (∀ j, u (pts_b j, -1) = 0 ∧ u (pts_b j, 1) = 0) ∧
      (∀ k, u (0, pts_ic k) = burgersIC (pts_ic k)) := by
  rw [burgersPINNLoss_def,
    add_eq_zero_iff_of_nonneg (NeuralNetwork.pinnLoss_nonneg hwp.le hwb.le _ _ _ _ _ _ _)
      (mul_nonneg hwic.le (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwic.ne', NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb,
    NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [Pi.zero_apply, burgersBoundaryTrace_def]
  exact ⟨fun hb j ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hb j),
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hb j)⟩,
    fun hb j ↦ by ext r; fin_cases r <;> [exact (hb j).1; exact (hb j).2]⟩

/-- Any exact Burgers PDE + BC + IC solution achieves zero `burgersPINNLoss`. -/
theorem burgersPINNLoss_eq_zero_of_exact {u : ℝ × ℝ → ℝ} (hp : ∀ i, burgersOp ν u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, -1) = 0 ∧ u (pts_b j, 1) = 0)
    (hic : ∀ k, u (0, pts_ic k) = burgersIC (pts_ic k)) :
    burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic u = 0 := by
  have hbc : ∀ j, burgersBoundaryTrace u (pts_b j) = 0 := fun j ↦ by
    ext r; fin_cases r <;> [exact (hb j).1; exact (hb j).2]
  rw [burgersPINNLoss_def, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hbc,
    NeuralNetwork.dirichletBoundaryLoss_def,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hic]; ring

variable {ν w_p w_b w_ic w_t} in
/-- An exact Burgers solution globally minimizes `burgersPINNLoss`. -/
theorem isMinOn_burgersPINNLoss_of_exact (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    {u : ℝ × ℝ → ℝ} (hp : ∀ i, burgersOp ν u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, -1) = 0 ∧ u (pts_b j, 1) = 0)
    (hic : ∀ k, u (0, pts_ic k) = burgersIC (pts_ic k)) :
    IsMinOn (burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic) Set.univ u := fun v _ ↦ by
  rw [burgersPINNLoss_eq_zero_of_exact ν w_p w_b w_ic pts_p pts_b pts_ic hp hb hic]
  exact burgersPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic v

variable {ν w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.burgersTaylorPINNLoss` on
nonempty grids. -/
theorem burgersTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (u : ℝ × ℝ → ℝ) :
    burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u = 0 ↔
      (∀ i, burgersOp ν u (pts_p i) = 0) ∧
      (∀ j, u (pts_b j, -1) = 0 ∧ u (pts_b j, 1) = 0) ∧
      (∀ k, u (0, pts_ic k) = burgersIC (pts_ic k)) ∧
      (∀ p, u (taylorPointSetGrid pts_x p) =
        taylorPointSetObs (burgersRHS ν) (fun x _ ↦ burgersIC x) K pts_x p 0) := by
  rw [burgersTaylorPINNLoss_def,
    add_eq_zero_iff_of_nonneg (burgersPINNLoss_nonneg pts_p pts_b pts_ic hwp.le hwb.le hwic.le u)
      (mul_nonneg hwt.le (NeuralNetwork.dataLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwt.ne', burgersPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb hwic,
    NeuralNetwork.dataLoss_eq_zero_iff, and_assoc, and_assoc]

variable {ν w_p w_b w_ic} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.burgersANNPINNLoss` on nonempty
grids. -/
theorem burgersANNPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    burgersANNPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ = 0 ↔
      (∀ i, burgersOp ν (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, -1) = 0 ∧
        evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, 1) = 0) ∧
      (∀ k, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = burgersIC (pts_ic k)) :=
  burgersPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb hwic _

variable {ν w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.burgersANNTaylorPINNLoss` on
nonempty grids. -/
theorem burgersANNTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    burgersANNTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ = 0 ↔
      (∀ i, burgersOp ν (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, -1) = 0 ∧
        evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, 1) = 0) ∧
      (∀ k, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = burgersIC (pts_ic k)) ∧
      (∀ p, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (taylorPointSetGrid pts_x p) =
        taylorPointSetObs (burgersRHS ν) (fun x _ ↦ burgersIC x) K pts_x p 0) :=
  burgersTaylorPINNLoss_eq_zero_iff K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

end BurgersLosses

/-- Quantitative upper bound on `burgersTaylorPINNLoss` on an exact `C^(K+2)` Burgers solution. -/
theorem burgersTaylorPINNLoss_exact_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K : ℕ}
    {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
    {ν w_p w_b w_ic w_t B : ℝ} (hwt : 0 ≤ w_t)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)
    {D_x : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hseg : ∀ i k τ, τ ∈ uIcc 0 (taylorPointSetTimes k) → (τ, pts_x i) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D_x)
    (hsol : IsScalarFirstOrderPDESolutionOn (fun u ux uxx _ _ ↦ -u * ux + ν * uxx)
      burgersIC 0 D_x Ω u)
    (hu : ContDiffOn ℝ (K + 2 : ℕ) u Ω) (hp : ∀ i, burgersOp ν u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, -1) = 0 ∧ u (pts_b j, 1) = 0)
    (hic : ∀ k, u (0, pts_ic k) = burgersIC (pts_ic k))
    (hB : ∀ i k τ, τ ∈ uIoo 0 (taylorPointSetTimes k) →
      |iteratedDeriv (K + 1) (fun t ↦ u (t, pts_x i)) τ| ≤ B) :
    burgersTaylorPINNLoss ν w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u ≤
      w_t * (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2 := by
  have hsol' : IsFirstOrderPDESolutionOn (burgersRHS ν) (fun x _ ↦ burgersIC x) 0 D_x Ω
      (fun q _ ↦ u q) := by
    rwa [show burgersRHS ν = fun (v vx vxx : Fin 1 → ℝ) t x _ ↦ -v 0 * vx 0 + ν * vxx 0 from
      by ext v vx vxx t x j; rw [Fin.eq_zero j]; rfl]
  have hF : ∀ i, ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
      burgersRHS ν q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((fun q _ ↦ u q) (0, pts_x i), partialSnd (fun q _ ↦ u q) (0, pts_x i),
        partialSnd (partialSnd (fun q _ ↦ u q)) (0, pts_x i), 0, pts_x i) := fun _ ↦
    (contDiff_pi.mpr fun j ↦ by
      change ContDiff ℝ K fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
        -q.1 j * q.2.1 j + ν * q.2.2.1 j
      fun_prop).contDiffAt
  have hbound := taylorPointSetDataLoss_exact_le hΩ (u := fun q _ ↦ u q) pts_x hseg hD hsol'
    (contDiffOn_pi.mpr fun _ ↦ hu) hF (fun i k _ τ hτ ↦ hB i k τ hτ)
  rw [burgersTaylorPINNLoss_def,
    burgersPINNLoss_eq_zero_of_exact ν w_p w_b w_ic pts_p pts_b pts_ic hp hb hic, zero_add,
    scalar_dataLoss_eq_euclid]
  simpa using mul_le_mul_of_nonneg_left hbound hwt

private lemma hasDerivAt_burgersIC (x : ℝ) :
    HasDerivAt burgersIC (-Real.pi * Real.cos (Real.pi * x)) x :=
  (((Real.hasDerivAt_sin (Real.pi * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul Real.pi)).neg).congr_deriv (by ring)

private lemma hasDerivAt_deriv_burgersIC (x : ℝ) :
    HasDerivAt (deriv burgersIC) (Real.pi ^ 2 * Real.sin (Real.pi * x)) x := by
  rw [show deriv burgersIC = fun ξ ↦ -Real.pi * Real.cos (Real.pi * ξ) from
    funext fun ξ ↦ (hasDerivAt_burgersIC ξ).deriv]
  exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul Real.pi)).const_mul (-Real.pi)).congr_deriv
    (by ring)

/-- First-order time derivative computed by Algorithm 1 for the Burgers equation. -/
theorem burgers_paperAlgDeriv_one (ν : ℝ) (K : ℕ) (x : ℝ) :
    paperAlgDeriv (burgersRHS ν) (fun ξ _ ↦ burgersIC ξ) K 1 x 0 =
      -Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) +
        ν * Real.pi ^ 2 * Real.sin (Real.pi * x) := by
  have hg : ContDiff ℝ 2 (fun ξ (_ : Fin 1) ↦ burgersIC ξ) :=
    contDiff_pi.mpr fun _ ↦ (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
  rw [← (printedAlg1Deriv_eq_paperAlgDeriv_one (burgersRHS ν) (fun ξ _ ↦ burgersIC ξ)
      K hg.contDiffAt 0).2, printedAlg1Deriv_one, firstTimeDeriv_def, burgersRHS_def,
    show deriv (fun ξ (_ : Fin 1) ↦ burgersIC ξ) = fun ξ _ ↦ deriv burgersIC ξ from
      funext (deriv_fin1_const burgersIC), deriv_fin1_const (deriv burgersIC) x]
  dsimp only
  rw [(hasDerivAt_burgersIC x).deriv, (hasDerivAt_deriv_burgersIC x).deriv, burgersIC_def]; ring

private lemma jetEvalRHS_apply {K M : ℕ}
    (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
    (u ux uxx : Fin M → TruncatedPolynomial ℝ K) (x : ℝ) (j : Fin M) :
    TaylorJet.jetEvalRHS K F u ux uxx x j = TaylorJet.taylorJet K (fun t ↦ F
      (fun i ↦ (u i).eval t) (fun i ↦ (ux i).eval t) (fun i ↦ (uxx i).eval t)
      ((TruncatedPolynomial.eps ℝ K).eval t) x j) 0 := by
  rw [TaylorJet.jetEvalRHS_def, TaylorJet.vecSmoothJetLift_def, TaylorJet.smoothJetLift_def]
  congr 1; ext t
  have hp : (fun idx ↦ (TaylorJet.packJet u ux uxx (TruncatedPolynomial.eps ℝ K) idx).eval t) =
      TaylorJet.packJet (fun i ↦ (u i).eval t) (fun i ↦ (ux i).eval t) (fun i ↦ (uxx i).eval t)
        ((TruncatedPolynomial.eps ℝ K).eval t) := by
    ext idx; rw [TaylorJet.packJet_def, TaylorJet.packJet_def]; dsimp only; split_ifs <;> rfl
  rw [hp, TaylorJet.packedRHS_packJet]

/-- Second-order time derivative computed by Algorithm 1 for the Burgers equation (`1 ≤ K`). -/
theorem burgers_paperAlgDeriv_two (ν : ℝ) {K : ℕ} (hK : 1 ≤ K) (x : ℝ) :
    paperAlgDeriv (burgersRHS ν) (fun ξ _ ↦ burgersIC ξ) K 2 x 0 =
      Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 3 -
        2 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) ^ 2 +
        6 * ν * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) -
        ν ^ 2 * Real.pi ^ 4 * Real.sin (Real.pi * x) := by
  let g : ℝ → Fin 1 → ℝ := fun ξ _ ↦ burgersIC ξ
  let u₁ : ℝ → ℝ := fun ξ ↦ -Real.pi * Real.sin (Real.pi * ξ) * Real.cos (Real.pi * ξ) +
    ν * Real.pi ^ 2 * Real.sin (Real.pi * ξ)
  have hg : ContDiff ℝ 2 g :=
    contDiff_pi.mpr fun _ ↦ (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
  have hu₁_eq : ∀ ξ, firstTimeDeriv (burgersRHS ν) g ξ 0 = u₁ ξ := fun ξ ↦ by
    have h1 := burgers_paperAlgDeriv_one ν K ξ
    rwa [← (printedAlg1Deriv_eq_paperAlgDeriv_one (burgersRHS ν) g K hg.contDiffAt 0).2,
      printedAlg1Deriv_one] at h1
  let U : ℝ → Fin 1 → TruncatedPolynomial ℝ K := TaylorJet.ckJetIter (burgersRHS ν) g K 1
  have hU_eq : ∀ ξ, U ξ 0 = algebraMap ℝ (TruncatedPolynomial ℝ K) (burgersIC ξ) +
      u₁ ξ • TruncatedPolynomial.eps ℝ K := fun ξ ↦ by
    change TaylorJet.ckJetIter (burgersRHS ν) g K 1 ξ 0 = _
    rw [← firstOrderJet_eq_ckJetIter (burgersRHS ν) g K hg.contDiffAt, firstOrderJet_def, hu₁_eq ξ]
  have hU0 : ∀ ξ, TruncatedPolynomial.coeff 0 (U ξ 0) = burgersIC ξ := fun ξ ↦ by
    rw [hU_eq ξ, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_algebraMap,
      TruncatedPolynomial.coeff_smul, TruncatedPolynomial.coeff_eps]; simp
  have hU1 : ∀ ξ, TruncatedPolynomial.coeff 1 (U ξ 0) = u₁ ξ := fun ξ ↦ by
    rw [hU_eq ξ, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_algebraMap,
      TruncatedPolynomial.coeff_smul, TruncatedPolynomial.coeff_eps]; simp [Nat.ne_of_gt hK]
  have hu₁_d1 : ∀ ξ, HasDerivAt u₁ (Real.pi ^ 2 * Real.sin (Real.pi * ξ) ^ 2 -
      Real.pi ^ 2 * Real.cos (Real.pi * ξ) ^ 2 + ν * Real.pi ^ 3 * Real.cos (Real.pi * ξ)) ξ :=
    fun ξ ↦ by
      have hs := (Real.hasDerivAt_sin (Real.pi * ξ)).comp ξ
        (by simpa using (hasDerivAt_id ξ).const_mul Real.pi)
      have hc := (Real.hasDerivAt_cos (Real.pi * ξ)).comp ξ
        (by simpa using (hasDerivAt_id ξ).const_mul Real.pi)
      refine (((hs.const_mul (-Real.pi)).mul hc).add
        (hs.const_mul (ν * Real.pi ^ 2))).congr_deriv ?_
      dsimp only [Function.comp_apply, id_eq]; ring
  have hu₁_d2 : HasDerivAt (deriv u₁) (4 * Real.pi ^ 3 * Real.sin (Real.pi * x) *
      Real.cos (Real.pi * x) - ν * Real.pi ^ 4 * Real.sin (Real.pi * x)) x := by
    rw [show deriv u₁ = fun ξ ↦ Real.pi ^ 2 * Real.sin (Real.pi * ξ) ^ 2 -
        Real.pi ^ 2 * Real.cos (Real.pi * ξ) ^ 2 + ν * Real.pi ^ 3 * Real.cos (Real.pi * ξ) from
      funext fun ξ ↦ (hu₁_d1 ξ).deriv]
    have hs := (Real.hasDerivAt_sin (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)
    have hc := (Real.hasDerivAt_cos (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)
    refine ((((hs.pow 2).const_mul (Real.pi ^ 2)).sub
      ((hc.pow 2).const_mul (Real.pi ^ 2))).add (hc.const_mul (ν * Real.pi ^ 3))).congr_deriv ?_
    dsimp only [Function.comp_apply, id_eq]; ring
  have heval_eq : ∀ a b c : Fin 1 → TruncatedPolynomial ℝ K,
      TaylorJet.jetEvalRHS K (burgersRHS ν) a b c x 0 = -(a 0 * b 0) + ν • c 0 := fun a b c ↦ by
    have hcd : ∀ p : TruncatedPolynomial ℝ K, ContDiff ℝ K (fun t ↦ p.eval t) := fun p ↦ by
      rw [show (fun t ↦ p.eval t) = fun t ↦ ∑ i : Fin (K + 1),
          TruncatedPolynomial.coeff (i : ℕ) p * t ^ (i : ℕ) from
        funext fun t ↦ TruncatedPolynomial.eval_def p t]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow (i : ℕ))
    rw [jetEvalRHS_apply]
    have hfun : (fun t ↦ burgersRHS ν (fun i ↦ (a i).eval t) (fun i ↦ (b i).eval t)
        (fun i ↦ (c i).eval t) ((TruncatedPolynomial.eps ℝ K).eval t) x 0) =
        fun t ↦ -((a 0).eval t * (b 0).eval t) + ν * (c 0).eval t := by
      ext t; rw [burgersRHS_def]; ring
    rw [hfun, TaylorJet.taylorJet_add (((hcd (a 0)).mul (hcd (b 0))).neg).contDiffAt
        (contDiff_const.mul (hcd (c 0))).contDiffAt,
      TaylorJet.taylorJet_neg,
      TaylorJet.taylorJet_mul (hcd (a 0)).contDiffAt (hcd (b 0)).contDiffAt,
      TaylorJet.taylorJet_smul, TaylorJet.taylorJet_eval, TaylorJet.taylorJet_eval,
      TaylorJet.taylorJet_eval]
  rw [paperAlgDeriv_def, TaylorJet.ckTimeDeriv_succ, Nat.factorial_one, Nat.cast_one, one_mul]
  change TruncatedPolynomial.coeff 1 (TaylorJet.jetEvalRHS K (burgersRHS ν) (U x)
    (TaylorJet.ckSpatialDeriv K U x) (TaylorJet.ckSpatialDeriv K (TaylorJet.ckSpatialDeriv K U) x)
    x 0) = _
  rw [heval_eq, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_neg,
    TruncatedPolynomial.coeff_mul_eq_sum_range hK, TruncatedPolynomial.coeff_smul,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
    TaylorJet.coeff_ckSpatialDeriv, TaylorJet.coeff_ckSpatialDeriv, TaylorJet.coeff_ckSpatialDeriv,
    ite_eq_left (Nat.zero_le K), ite_eq_left hK, ite_eq_left hK]
  simp only [show (fun ξ ↦ TruncatedPolynomial.coeff 0 (U ξ 0)) = burgersIC from funext hU0,
    show (fun ξ ↦ TruncatedPolynomial.coeff 1 (U ξ 0)) = u₁ from funext hU1,
    show (fun ξ ↦ TruncatedPolynomial.coeff 1 (TaylorJet.ckSpatialDeriv K U ξ 0)) =
      deriv u₁ from funext fun ξ ↦ by
        rw [TaylorJet.coeff_ckSpatialDeriv, ite_eq_left hK]
        exact congrArg (fun f ↦ deriv f ξ) (funext hU1)]
  rw [hU0 x, hU1 x, (hasDerivAt_burgersIC x).deriv, (hu₁_d1 x).deriv, hu₁_d2.deriv,
    burgersIC_def]
  dsimp only [u₁]; ring

/-- Bridge from Wood's exact viscous Burgers solution to `Papers.arxiv_2210_00518.burgersOp`. -/
theorem woodBurgersSol_burgersOp_eq_zero {α ν : ℝ} (hα : 1 < α) (hν : 0 < ν)
    {p : ℝ × ℝ} (ht : p.1 ∈ Set.Ici 0) :
    burgersOp ν (fun q ↦ TauCeti.PDE.woodBurgersSol α ν q.2 q.1) p = 0 := by
  rw [burgersOp_eq_tauCeti_viscousBurgersResidual]
  have hwood := TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol hα hν
    (I := Set.Ici 0) Subset.rfl
  exact ((TauCeti.PDE.isClassicalViscousBurgersOn_iff.mp hwood).2 p.2 (Set.mem_univ _) p.1 ht).2.2.2

/-- Non-vacuity witness for `burgersPINNLoss`: the zero field solves the PDE and boundary trace
but has positive `burgersPINNLoss` when `1/2` is an initial point (`burgersIC (1/2) = -1 ≠ 0`). -/
theorem burgersPINNLoss_zero_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (ν w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 1 / 2) :
    0 < burgersPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic 0 := by
  obtain ⟨k₀, hk₀⟩ := hk
  have hp : ∀ i, burgersOp ν 0 (pts_p i) = 0 := fun i ↦ by
    rw [burgersOp_def]; simp [partialFst_def, partialSnd_def]
  have hb : ∀ j, burgersBoundaryTrace 0 (pts_b j) = 0 := fun j ↦ by ext r; fin_cases r <;> rfl
  have hz : NeuralNetwork.pinnLoss w_p w_b (burgersOp ν) 0 (fun v p ↦ burgersBoundaryTrace v p.1) 0
      pts_p (fun j ↦ (pts_b j, 0)) 0 = 0 := by
    rw [NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hb]; ring
  rw [burgersPINNLoss_def, hz, zero_add]
  exact mul_dirichletLoss_pos hwic burgersIC pts_ic (fun _ ↦ 0) (k₀ := k₀) (by
    rw [hk₀, burgersIC_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num)

/-- Non-vacuity witness on a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN: `zeroPaperPINN 1` solves
the Burgers PDE and boundary trace identically, yet has strictly positive `burgersANNPINNLoss`
when `1/2` is sampled as an initial point (`burgersIC (1/2) = -1 ≠ 0`). -/
theorem burgersANNPINNLoss_zeroPaperPINN_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (ν w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 1 / 2) :
    0 < burgersANNPINNLoss ν w_p w_b w_ic pts_p pts_b pts_ic (zeroPaperPINN 1)
      (isPaperPINNArch_zeroPaperPINN 1) := by
  rw [burgersANNPINNLoss_def, evalScalarPINN_zeroPaperPINN]
  exact burgersPINNLoss_zero_pos ν w_p w_b hwic pts_p pts_b pts_ic hk

end Burgers

/-! ### 2. Allen–Cahn Equation -/

section AllenCahn

/-- Diffusion parameter `d = 0.0001` (`pde_diff.tex`, eq. 34). -/
@[expose] def allenCahnD : ℝ := 0.0001

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnD`. -/
theorem allenCahnD_def : allenCahnD = 0.0001 := rfl

/-- Positivity of `Papers.arxiv_2210_00518.allenCahnD`. -/
theorem allenCahnD_pos : 0 < allenCahnD := by norm_num [allenCahnD_def]

/-- Pointwise Allen–Cahn PDE residual `U_t - d U_{xx} - 5(U - U^3)` at `p = (t, x)`. -/
@[expose] noncomputable def allenCahnOp (d : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst u p - d * partialSnd (partialSnd u) p - 5 * (u p - u p ^ 3)

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnOp`. -/
theorem allenCahnOp_def (d : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    allenCahnOp d u p = partialFst u p - d * partialSnd (partialSnd u) p - 5 * (u p - u p ^ 3) :=
  rfl

/-- First-order PDE RHS `F(u, u_x, u_{xx}, t, x) = d u_{xx} + 5(u - u^3)` for Allen–Cahn. -/
@[expose] def allenCahnRHS (d : ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
  fun u _ uxx _ _ j ↦ d * uxx j + 5 * (u j - u j ^ 3)

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnRHS`. -/
theorem allenCahnRHS_def (d : ℝ) (u ux uxx : Fin 1 → ℝ) (t x : ℝ) (j : Fin 1) :
    allenCahnRHS d u ux uxx t x j = d * uxx j + 5 * (u j - u j ^ 3) := rfl

/-- Allen–Cahn initial condition `g(x) = x^2 cos(π x)` (`pde_diff.tex`, eq. 35). -/
@[expose] noncomputable def allenCahnIC (x : ℝ) : ℝ := x ^ 2 * Real.cos (Real.pi * x)

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnIC`. -/
theorem allenCahnIC_def (x : ℝ) : allenCahnIC x = x ^ 2 * Real.cos (Real.pi * x) := rfl

/-- Periodic boundary trace `(u(t, 1) - u(t, -1), u_x(t, 1) - u_x(t, -1))` for Allen–Cahn. -/
@[expose]
noncomputable def allenCahnPeriodicTrace (u : ℝ × ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u (t, 1) - u (t, -1), partialSnd u (t, 1) - partialSnd u (t, -1)]

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnPeriodicTrace`. -/
theorem allenCahnPeriodicTrace_def (u : ℝ × ℝ → ℝ) (t : ℝ) : allenCahnPeriodicTrace u t =
    WithLp.toLp 2 ![u (t, 1) - u (t, -1), partialSnd u (t, 1) - partialSnd u (t, -1)] := rfl

section AllenCahnLosses

variable {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
  (d w_p w_b w_ic w_t : ℝ) (K : ℕ) (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ)
  (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)

/-- Standard PINN loss for the Allen–Cahn problem (eqs. 34–35). -/
@[expose] noncomputable def allenCahnPINNLoss (u : ℝ × ℝ → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_p w_b (allenCahnOp d) 0 (fun v p ↦ allenCahnPeriodicTrace v p.1) 0
      pts_p (fun j ↦ (pts_b j, 0)) u +
    w_ic * NeuralNetwork.dirichletBoundaryLoss allenCahnIC pts_ic (fun x ↦ u (0, x))

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnPINNLoss`. -/
theorem allenCahnPINNLoss_def (u : ℝ × ℝ → ℝ) :
    allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u =
      NeuralNetwork.pinnLoss w_p w_b (allenCahnOp d) 0 (fun v p ↦ allenCahnPeriodicTrace v p.1) 0
          pts_p (fun j ↦ (pts_b j, 0)) u +
        w_ic * NeuralNetwork.dirichletBoundaryLoss allenCahnIC pts_ic (fun x ↦ u (0, x)) := rfl

/-- Taylor `PointSetBC`-augmented PINN loss for the Allen–Cahn problem. -/
@[expose] noncomputable def allenCahnTaylorPINNLoss (u : ℝ × ℝ → ℝ) : ℝ :=
  allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u +
    w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
      (fun p ↦ taylorPointSetObs (allenCahnRHS d) (fun x _ ↦ allenCahnIC x) K pts_x p 0) u

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnTaylorPINNLoss`. -/
theorem allenCahnTaylorPINNLoss_def (u : ℝ × ℝ → ℝ) :
    allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u =
      allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u +
        w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
          (fun p ↦ taylorPointSetObs (allenCahnRHS d) (fun x _ ↦ allenCahnIC x) K pts_x p 0)
          u := rfl

/-- Standard PINN loss for a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN solving the Allen–Cahn
equation via `evalScalarPINN`. -/
@[expose]
noncomputable def allenCahnANNPINNLoss (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) : ℝ :=
  allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic
    (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnANNPINNLoss`. -/
theorem allenCahnANNPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    allenCahnANNPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ =
      allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic
        (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

/-- Taylor `PointSetBC`-augmented PINN loss for a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN
solving the Allen–Cahn equation via `evalScalarPINN`. -/
@[expose] noncomputable def allenCahnANNTaylorPINNLoss (Φ : NeuralNetwork.ANN)
    (hΦ : IsPaperPINNArch 1 Φ) : ℝ :=
  allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
    (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.allenCahnANNTaylorPINNLoss`. -/
theorem allenCahnANNTaylorPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    allenCahnANNTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ =
      allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
        (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

variable {d w_p w_b w_ic w_t} in
/-- `allenCahnPINNLoss` is nonnegative for nonnegative weights. -/
theorem allenCahnPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (u : ℝ × ℝ → ℝ) : 0 ≤ allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg hwp hwb _ _ _ _ _ _ _)
    (mul_nonneg hwic (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _))

variable {d w_p w_b w_ic w_t} in
/-- `allenCahnTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem allenCahnTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (u : ℝ × ℝ → ℝ) :
    0 ≤ allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u :=
  add_nonneg (allenCahnPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic u)
    (mul_nonneg hwt (NeuralNetwork.dataLoss_nonneg _ _ _))

variable {d w_p w_b w_ic} in
/-- `allenCahnANNPINNLoss` is nonnegative for nonnegative weights. -/
theorem allenCahnANNPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    0 ≤ allenCahnANNPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ :=
  allenCahnPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic _

variable {d w_p w_b w_ic w_t} in
/-- `allenCahnANNTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem allenCahnANNTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    0 ≤ allenCahnANNTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ :=
  allenCahnTaylorPINNLoss_nonneg K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

variable {d w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.allenCahnPINNLoss` on nonempty
grids. -/
theorem allenCahnPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (u : ℝ × ℝ → ℝ) :
    allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u = 0 ↔
      (∀ i, allenCahnOp d u (pts_p i) = 0) ∧
      (∀ j, u (pts_b j, 1) = u (pts_b j, -1) ∧
        partialSnd u (pts_b j, 1) = partialSnd u (pts_b j, -1)) ∧
      (∀ k, u (0, pts_ic k) = allenCahnIC (pts_ic k)) := by
  rw [allenCahnPINNLoss_def,
    add_eq_zero_iff_of_nonneg (NeuralNetwork.pinnLoss_nonneg hwp.le hwb.le _ _ _ _ _ _ _)
      (mul_nonneg hwic.le (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwic.ne', NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb,
    NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [Pi.zero_apply, allenCahnPeriodicTrace_def]
  exact ⟨fun hb j ↦
      ⟨sub_eq_zero.mp (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hb j)),
        sub_eq_zero.mp (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hb j))⟩,
    fun hb j ↦ by ext r; fin_cases r <;> [exact sub_eq_zero.mpr (hb j).1;
      exact sub_eq_zero.mpr (hb j).2]⟩

/-- Any exact Allen–Cahn solution achieves zero `allenCahnPINNLoss`. -/
theorem allenCahnPINNLoss_eq_zero_of_exact {u : ℝ × ℝ → ℝ}
    (hp : ∀ i, allenCahnOp d u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, 1) = u (pts_b j, -1) ∧
      partialSnd u (pts_b j, 1) = partialSnd u (pts_b j, -1))
    (hic : ∀ k, u (0, pts_ic k) = allenCahnIC (pts_ic k)) :
    allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic u = 0 := by
  have hbc : ∀ j, allenCahnPeriodicTrace u (pts_b j) = 0 := fun j ↦ by
    ext r; fin_cases r <;> [exact sub_eq_zero.mpr (hb j).1; exact sub_eq_zero.mpr (hb j).2]
  rw [allenCahnPINNLoss_def, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hbc,
    NeuralNetwork.dirichletBoundaryLoss_def,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hic]; ring

variable {d w_p w_b w_ic w_t} in
/-- Any exact Allen–Cahn solution globally minimizes `allenCahnPINNLoss`. -/
theorem isMinOn_allenCahnPINNLoss_of_exact (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    {u : ℝ × ℝ → ℝ} (hp : ∀ i, allenCahnOp d u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, 1) = u (pts_b j, -1) ∧
      partialSnd u (pts_b j, 1) = partialSnd u (pts_b j, -1))
    (hic : ∀ k, u (0, pts_ic k) = allenCahnIC (pts_ic k)) :
    IsMinOn (allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic) Set.univ u := fun v _ ↦ by
  rw [allenCahnPINNLoss_eq_zero_of_exact d w_p w_b w_ic pts_p pts_b pts_ic hp hb hic]
  exact allenCahnPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic v

variable {d w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.allenCahnTaylorPINNLoss` on
nonempty grids. -/
theorem allenCahnTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (u : ℝ × ℝ → ℝ) :
    allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u = 0 ↔
      (∀ i, allenCahnOp d u (pts_p i) = 0) ∧
      (∀ j, u (pts_b j, 1) = u (pts_b j, -1) ∧
        partialSnd u (pts_b j, 1) = partialSnd u (pts_b j, -1)) ∧
      (∀ k, u (0, pts_ic k) = allenCahnIC (pts_ic k)) ∧
      (∀ p, u (taylorPointSetGrid pts_x p) =
        taylorPointSetObs (allenCahnRHS d) (fun x _ ↦ allenCahnIC x) K pts_x p 0) := by
  rw [allenCahnTaylorPINNLoss_def,
    add_eq_zero_iff_of_nonneg (allenCahnPINNLoss_nonneg pts_p pts_b pts_ic hwp.le hwb.le hwic.le u)
      (mul_nonneg hwt.le (NeuralNetwork.dataLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwt.ne', allenCahnPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb
      hwic, NeuralNetwork.dataLoss_eq_zero_iff, and_assoc, and_assoc]

variable {d w_p w_b w_ic} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.allenCahnANNPINNLoss` on
nonempty grids. -/
theorem allenCahnANNPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    allenCahnANNPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ = 0 ↔
      (∀ i, allenCahnOp d (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, 1) =
          evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, -1) ∧
        partialSnd (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j, 1) =
          partialSnd (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j, -1)) ∧
      (∀ k, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = allenCahnIC (pts_ic k)) :=
  allenCahnPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb hwic _

variable {d w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.allenCahnANNTaylorPINNLoss` on
nonempty grids. -/
theorem allenCahnANNTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 1 Φ) :
    allenCahnANNTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ = 0 ↔
      (∀ i, allenCahnOp d (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, 1) =
          evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (pts_b j, -1) ∧
        partialSnd (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j, 1) =
          partialSnd (evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j, -1)) ∧
      (∀ k, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = allenCahnIC (pts_ic k)) ∧
      (∀ p, evalScalarPINN Φ hΦ.inDim_eq hΦ.outDim_eq (taylorPointSetGrid pts_x p) =
        taylorPointSetObs (allenCahnRHS d) (fun x _ ↦ allenCahnIC x) K pts_x p 0) :=
  allenCahnTaylorPINNLoss_eq_zero_iff K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

end AllenCahnLosses

/-- Quantitative upper bound on `allenCahnTaylorPINNLoss` on an exact `C^(K+2)` Allen–Cahn
solution. -/
theorem allenCahnTaylorPINNLoss_exact_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K : ℕ}
    {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
    {d w_p w_b w_ic w_t B : ℝ} (hwt : 0 ≤ w_t)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)
    {D_x : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hseg : ∀ i k τ, τ ∈ uIcc 0 (taylorPointSetTimes k) → (τ, pts_x i) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D_x)
    (hsol : IsScalarFirstOrderPDESolutionOn (fun u _ uxx _ _ ↦ d * uxx + 5 * (u - u ^ 3))
      allenCahnIC 0 D_x Ω u)
    (hu : ContDiffOn ℝ (K + 2 : ℕ) u Ω) (hp : ∀ i, allenCahnOp d u (pts_p i) = 0)
    (hb : ∀ j, u (pts_b j, 1) = u (pts_b j, -1) ∧
      partialSnd u (pts_b j, 1) = partialSnd u (pts_b j, -1))
    (hic : ∀ k, u (0, pts_ic k) = allenCahnIC (pts_ic k))
    (hB : ∀ i k τ, τ ∈ uIoo 0 (taylorPointSetTimes k) →
      |iteratedDeriv (K + 1) (fun t ↦ u (t, pts_x i)) τ| ≤ B) :
    allenCahnTaylorPINNLoss d w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x u ≤
      w_t * (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2 := by
  have hsol' : IsFirstOrderPDESolutionOn (allenCahnRHS d) (fun x _ ↦ allenCahnIC x) 0 D_x Ω
      (fun q _ ↦ u q) := by
    rwa [show allenCahnRHS d = fun (v _ vxx : Fin 1 → ℝ) t x _ ↦ d * vxx 0 + 5 * (v 0 - v 0 ^ 3)
      from by ext v vx vxx t x j; rw [Fin.eq_zero j]; rfl]
  have hF : ∀ i, ContDiffAt ℝ K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
      allenCahnRHS d q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((fun q _ ↦ u q) (0, pts_x i), partialSnd (fun q _ ↦ u q) (0, pts_x i),
        partialSnd (partialSnd (fun q _ ↦ u q)) (0, pts_x i), 0, pts_x i) := fun _ ↦
    (contDiff_pi.mpr fun j ↦ by
      change ContDiff ℝ K fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ × ℝ ↦
        d * q.2.2.1 j + 5 * (q.1 j - q.1 j ^ 3)
      fun_prop).contDiffAt
  have hbound := taylorPointSetDataLoss_exact_le hΩ (u := fun q _ ↦ u q) pts_x hseg hD hsol'
    (contDiffOn_pi.mpr fun _ ↦ hu) hF (fun i k _ τ hτ ↦ hB i k τ hτ)
  rw [allenCahnTaylorPINNLoss_def,
    allenCahnPINNLoss_eq_zero_of_exact d w_p w_b w_ic pts_p pts_b pts_ic hp hb hic, zero_add,
    scalar_dataLoss_eq_euclid]
  simpa using mul_le_mul_of_nonneg_left hbound hwt

/-- Endpoint value periodicity of `allenCahnIC`: `allenCahnIC (-1) = allenCahnIC 1`. -/
theorem allenCahnIC_endpoint_value_eq : allenCahnIC (-1) = allenCahnIC 1 := by
  simp [allenCahnIC_def]

private lemma hasDerivAt_allenCahnIC (x : ℝ) :
    HasDerivAt allenCahnIC
      (2 * x * Real.cos (Real.pi * x) - Real.pi * x ^ 2 * Real.sin (Real.pi * x)) x := by
  have hc := (Real.hasDerivAt_cos (Real.pi * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul Real.pi)
  refine (((hasDerivAt_id x).pow 2).mul hc).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.pow_apply, id_eq]; norm_num; ring

private lemma hasDerivAt_deriv_allenCahnIC (x : ℝ) : HasDerivAt (deriv allenCahnIC)
    ((2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x) - 4 * Real.pi * x * Real.sin (Real.pi * x))
    x := by
  rw [show deriv allenCahnIC = fun ξ ↦
      2 * ξ * Real.cos (Real.pi * ξ) - Real.pi * ξ ^ 2 * Real.sin (Real.pi * ξ) from
    funext fun ξ ↦ (hasDerivAt_allenCahnIC ξ).deriv]
  have hs := (Real.hasDerivAt_sin (Real.pi * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul Real.pi)
  have hc := (Real.hasDerivAt_cos (Real.pi * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul Real.pi)
  refine ((((hasDerivAt_id x).const_mul 2).mul hc).sub
    ((((hasDerivAt_id x).pow 2).const_mul Real.pi).mul hs)).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.pow_apply, id_eq]; norm_num; ring

/-- Initial boundary-slope jump for eq. (35): `allenCahnIC'(-1) = 2 ≠ -2 = allenCahnIC'(1)`. -/
theorem allenCahnIC_endpoint_deriv_ne :
    deriv allenCahnIC (-1) = 2 ∧ deriv allenCahnIC 1 = -2 ∧
      deriv allenCahnIC (-1) ≠ deriv allenCahnIC 1 := by
  have hm : deriv allenCahnIC (-1) = 2 := by rw [(hasDerivAt_allenCahnIC (-1)).deriv]; simp
  have hp : deriv allenCahnIC 1 = -2 := by rw [(hasDerivAt_allenCahnIC 1).deriv]; simp
  exact ⟨hm, hp, by rw [hm, hp]; norm_num⟩

/-- First-order time derivative computed by Algorithm 1 for the Allen–Cahn equation. -/
theorem allenCahn_paperAlgDeriv_one (d : ℝ) (K : ℕ) (x : ℝ) :
    paperAlgDeriv (allenCahnRHS d) (fun ξ _ ↦ allenCahnIC ξ) K 1 x 0 =
      d * ((2 - Real.pi ^ 2 * x ^ 2) * Real.cos (Real.pi * x) -
          4 * Real.pi * x * Real.sin (Real.pi * x)) +
        5 * (x ^ 2 * Real.cos (Real.pi * x) - (x ^ 2 * Real.cos (Real.pi * x)) ^ 3) := by
  have hg : ContDiff ℝ 2 (fun ξ (_ : Fin 1) ↦ allenCahnIC ξ) :=
    contDiff_pi.mpr fun _ ↦ (contDiff_id.pow 2).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  rw [← (printedAlg1Deriv_eq_paperAlgDeriv_one (allenCahnRHS d) (fun ξ _ ↦ allenCahnIC ξ)
      K hg.contDiffAt 0).2, printedAlg1Deriv_one, firstTimeDeriv_def, allenCahnRHS_def,
    show deriv (fun ξ (_ : Fin 1) ↦ allenCahnIC ξ) = fun ξ _ ↦ deriv allenCahnIC ξ from
      funext (deriv_fin1_const allenCahnIC),
    deriv_fin1_const (deriv allenCahnIC) x, (hasDerivAt_deriv_allenCahnIC x).deriv, allenCahnIC_def]

/-- Non-vacuity witness: `u ≡ 1` solves the Allen–Cahn PDE and periodic boundary trace but
fails the initial condition at `x = 0` (`1 ≠ 0`). -/
theorem allenCahnPINNLoss_const_one_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (d w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 0) :
    0 < allenCahnPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic (fun _ ↦ 1) := by
  obtain ⟨k₀, hk₀⟩ := hk
  have hp : ∀ i, allenCahnOp d (fun _ ↦ 1) (pts_p i) = 0 := fun i ↦ by
    rw [allenCahnOp_def]; simp [partialSnd_def]
  have hb : ∀ j, allenCahnPeriodicTrace (fun _ ↦ 1) (pts_b j) = 0 := fun j ↦ by
    ext r; fin_cases r <;> simp [allenCahnPeriodicTrace_def]
  have hz : NeuralNetwork.pinnLoss w_p w_b (allenCahnOp d) 0
      (fun v p ↦ allenCahnPeriodicTrace v p.1) 0 pts_p (fun j ↦ (pts_b j, 0)) (fun _ ↦ 1) = 0 := by
    rw [NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hb]; ring
  rw [allenCahnPINNLoss_def, hz, zero_add]
  exact mul_dirichletLoss_pos hwic allenCahnIC pts_ic (fun _ ↦ 1) (k₀ := k₀)
    (by rw [hk₀, allenCahnIC_def]; norm_num)

/-- Non-vacuity witness on a scalar `[2, 64, 64, 64, 64, 64, 1]` ANN: `zeroPaperPINN 1` solves
the Allen–Cahn PDE and periodic boundary trace identically, yet has strictly positive
`allenCahnANNPINNLoss` when `1` is sampled as an initial point (`allenCahnIC 1 = -1 ≠ 0`). -/
theorem allenCahnANNPINNLoss_zeroPaperPINN_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (d w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 1) :
    0 < allenCahnANNPINNLoss d w_p w_b w_ic pts_p pts_b pts_ic (zeroPaperPINN 1)
      (isPaperPINNArch_zeroPaperPINN 1) := by
  obtain ⟨k₀, hk₀⟩ := hk
  rw [allenCahnANNPINNLoss_def, evalScalarPINN_zeroPaperPINN, allenCahnPINNLoss_def]
  have hp : ∀ i, allenCahnOp d 0 (pts_p i) = 0 := fun i ↦ by
    rw [allenCahnOp_def]; simp [partialFst_def, partialSnd_def]
  have hb : ∀ j, allenCahnPeriodicTrace 0 (pts_b j) = 0 := fun j ↦ by
    ext r; fin_cases r <;> simp [allenCahnPeriodicTrace_def, partialSnd_def]
  have hz : NeuralNetwork.pinnLoss w_p w_b (allenCahnOp d) 0
      (fun v p ↦ allenCahnPeriodicTrace v p.1) 0 pts_p (fun j ↦ (pts_b j, 0)) 0 = 0 := by
    rw [NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hb]; ring
  rw [hz, zero_add]
  exact mul_dirichletLoss_pos hwic allenCahnIC pts_ic (fun _ ↦ 0) (k₀ := k₀)
    (by rw [hk₀, allenCahnIC_def]; simp)

end AllenCahn

end Papers.arxiv_2210_00518
