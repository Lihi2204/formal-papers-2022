module

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Physics-Informed Neural Network Losses and 1D Oscillatory Elliptic Operator

This module formalizes the pointwise PDE and Dirichlet boundary residuals, the general and
oscillatory PINN loss functionals, the illustrative 1D multiscale Poisson problem, and the
one-dimensional oscillatory divergence-form elliptic operator `L^ε` from Arnav Gangal, Luis Kim,
and Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory
differential operators*, `arXiv:2212.13531v2` (2023). All results are proved under standard Lean
axioms.

## Main declarations

- **PINN residuals and losses**:
  `Papers.arxiv_2212_13531.residualPde`, `Papers.arxiv_2212_13531.residualB`,
  `Papers.arxiv_2212_13531.genPinnLoss`, `Papers.arxiv_2212_13531.darcyLoss`,
  `Papers.arxiv_2212_13531.residualPde_eq_physicsResidual`,
  `Papers.arxiv_2212_13531.darcyLoss_eq_genPinnLoss`,
  `Papers.arxiv_2212_13531.darcyLoss_eq_physicsLoss_add_dirichletBoundaryLoss`,
  `Papers.arxiv_2212_13531.darcyLoss_eq_half_pinnLoss`,
  `Papers.arxiv_2212_13531.darcyLoss_nonneg`,
  `Papers.arxiv_2212_13531.poisson1DForcing`,
  `Papers.arxiv_2212_13531.poisson1DLoss_eq_genPinnLoss`.
- **One-dimensional oscillatory elliptic operator**:
  `Papers.arxiv_2212_13531.ellipticOp1D`,
  `Papers.arxiv_2212_13531.ellipticOp1D_const`,
  `Papers.arxiv_2212_13531.ellipticOp1D_smul`,
  `Papers.arxiv_2212_13531.ellipticOp1D_neg`,
  `Papers.arxiv_2212_13531.differentiableAt_ellipticFlux`,
  `Papers.arxiv_2212_13531.ellipticOp1D_add`,
  `Papers.arxiv_2212_13531.ellipticOp1D_sum`,
  `Papers.arxiv_2212_13531.ellipticOp1D_expanded`.

## Source correspondence

- `introduction.tex:30–40`: `genPinnLoss`.
- `motivation.tex:25–37`: `poisson1DForcing`, `poisson1DLoss_eq_genPinnLoss`.
- `ntk_theory.tex:10–41`: `residualPde`, `residualB`, `darcyLoss`, `darcyLoss_eq_half_pinnLoss`.
- `ntk_theory.tex:181–195`: `ellipticOp1D`, `ellipticOp1D_expanded`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Topology

/-! ### General and Oscillatory PINN Loss Functionals -/

section Losses

/-- Pointwise PDE residual `L_op (u th) x - f x`. -/
def residualPde {X Y W Θ : Type*} [Sub W] (L_op : (X → Y) → X → W) (u : Θ → X → Y)
    (f : X → W) (x : X) (th : Θ) : W :=
  L_op (u th) x - f x

lemma residualPde_def {X Y W Θ : Type*} [Sub W] (L_op : (X → Y) → X → W) (u : Θ → X → Y)
    (f : X → W) (x : X) (th : Θ) :
    residualPde L_op u f x th = L_op (u th) x - f x := rfl

@[simp, grind =]
lemma residualPde_apply {X Y W Θ : Type*} [Sub W] (L_op : (X → Y) → X → W) (u : Θ → X → Y)
    (f : X → W) (x : X) (th : Θ) :
    residualPde L_op u f x th = L_op (u th) x - f x := rfl

/-- Compatibility between `residualPde` and `NeuralNetwork.physicsResidual`. -/
theorem residualPde_eq_physicsResidual {X Y W Θ : Type*} [AddGroup W]
    (L_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (x : X) (th : Θ) :
    residualPde L_op u f x th = NeuralNetwork.physicsResidual L_op f (u th) x := rfl

/-- Pointwise Dirichlet boundary residual `u th s - g s`. -/
def residualB {X Y Θ : Type*} [Sub Y] (u : Θ → X → Y) (g : X → Y) (s : X) (th : Θ) : Y :=
  u th s - g s

lemma residualB_def {X Y Θ : Type*} [Sub Y] (u : Θ → X → Y) (g : X → Y) (s : X) (th : Θ) :
    residualB u g s th = u th s - g s := rfl

@[simp, grind =]
lemma residualB_apply {X Y Θ : Type*} [Sub Y] (u : Θ → X → Y) (g : X → Y) (s : X) (th : Θ) :
    residualB u g s th = u th s - g s := rfl

/-- General PINN collocation loss combining mean half-squared PDE residuals over `pts_c` and
`lam`-weighted mean half-squared Dirichlet boundary residuals over `pts_b`. -/
noncomputable def genPinnLoss {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (N_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) : ℝ :=
  (1 / (Fintype.card ι_c : ℝ)) *
      ∑ i : ι_c, (1 / 2 : ℝ) * ‖N_op (u th) (pts_c i) - f (pts_c i)‖ ^ 2 +
    (lam / (Fintype.card ι_b : ℝ)) *
      ∑ i : ι_b, (1 / 2 : ℝ) * ‖u th (pts_b i) - g (pts_b i)‖ ^ 2

lemma genPinnLoss_def {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (N_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) :
    genPinnLoss N_op u f g pts_c pts_b lam th =
      (1 / (Fintype.card ι_c : ℝ)) *
          ∑ i : ι_c, (1 / 2 : ℝ) * ‖N_op (u th) (pts_c i) - f (pts_c i)‖ ^ 2 +
        (lam / (Fintype.card ι_b : ℝ)) *
          ∑ i : ι_b, (1 / 2 : ℝ) * ‖u th (pts_b i) - g (pts_b i)‖ ^ 2 := rfl

/-- Oscillatory elliptic PINN loss expressed via `residualPde` and `residualB`. -/
noncomputable def darcyLoss {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (L_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) : ℝ :=
  (1 / (Fintype.card ι_c : ℝ)) *
      ∑ i : ι_c, (1 / 2 : ℝ) * ‖residualPde L_op u f (pts_c i) th‖ ^ 2 +
    (lam / (Fintype.card ι_b : ℝ)) *
      ∑ i : ι_b, (1 / 2 : ℝ) * ‖residualB u g (pts_b i) th‖ ^ 2

lemma darcyLoss_def {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (L_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) :
    darcyLoss L_op u f g pts_c pts_b lam th =
      (1 / (Fintype.card ι_c : ℝ)) *
          ∑ i : ι_c, (1 / 2 : ℝ) * ‖residualPde L_op u f (pts_c i) th‖ ^ 2 +
        (lam / (Fintype.card ι_b : ℝ)) *
          ∑ i : ι_b, (1 / 2 : ℝ) * ‖residualB u g (pts_b i) th‖ ^ 2 := rfl

/-- `darcyLoss` coincides definitionally with `genPinnLoss`. -/
theorem darcyLoss_eq_genPinnLoss {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (L_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) :
    darcyLoss L_op u f g pts_c pts_b lam th =
      genPinnLoss L_op u f g pts_c pts_b lam th := rfl

/-- Decomposition of `darcyLoss` in terms of `NeuralNetwork.physicsLoss` and
`NeuralNetwork.dirichletBoundaryLoss`. -/
theorem darcyLoss_eq_physicsLoss_add_dirichletBoundaryLoss {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (N_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) :
    darcyLoss N_op u f g pts_c pts_b lam th =
      (1 / 2 : ℝ) * NeuralNetwork.physicsLoss N_op f pts_c (u th) +
        (lam / 2) * NeuralNetwork.dirichletBoundaryLoss g pts_b (u th) := by
  rw [darcyLoss_def, NeuralNetwork.physicsLoss_def, NeuralNetwork.dirichletBoundaryLoss_def,
    NeuralNetwork.boundaryLoss_def, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [residualPde_apply, residualB_apply, NeuralNetwork.physicsResidual_apply, id_eq]
  ring

/-- `darcyLoss` equals `(1 / 2) * NeuralNetwork.pinnLoss 1 lam N_op f id g pts_c pts_b (u th)`. -/
theorem darcyLoss_eq_half_pinnLoss {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    (N_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W) (g : X → Y)
    (pts_c : ι_c → X) (pts_b : ι_b → X) (lam : ℝ) (th : Θ) :
    darcyLoss N_op u f g pts_c pts_b lam th =
      (1 / 2 : ℝ) * NeuralNetwork.pinnLoss 1 lam N_op f id g pts_c pts_b (u th) := by
  rw [darcyLoss_eq_physicsLoss_add_dirichletBoundaryLoss, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.dirichletBoundaryLoss_def]
  ring

/-- `darcyLoss` is nonnegative whenever the boundary weight `lam` is nonnegative. -/
theorem darcyLoss_nonneg {X Y W Θ ι_c ι_b : Type*}
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W] [Fintype ι_c] [Fintype ι_b]
    {lam : ℝ} (hlam : 0 ≤ lam) (N_op : (X → Y) → X → W) (u : Θ → X → Y) (f : X → W)
    (g : X → Y) (pts_c : ι_c → X) (pts_b : ι_b → X) (th : Θ) :
    0 ≤ darcyLoss N_op u f g pts_c pts_b lam th := by
  rw [darcyLoss_eq_half_pinnLoss]
  exact mul_nonneg (by positivity) (NeuralNetwork.pinnLoss_nonneg zero_le_one hlam _ _ _ _ _ _ _)

/-- Multiscale trigonometric forcing for the illustrative 1D Poisson BVP on `(-π, π)`. -/
noncomputable def poisson1DForcing (x : ℝ) : ℝ :=
  Real.sin x + Real.sin (5 * x) + Real.sin (15 * x) + Real.sin (55 * x)

lemma poisson1DForcing_def (x : ℝ) :
    poisson1DForcing x =
      Real.sin x + Real.sin (5 * x) + Real.sin (15 * x) + Real.sin (55 * x) := rfl

/-- Specialization of `genPinnLoss` to the 1D Poisson BVP `-u'' = poisson1DForcing` on `(-π, π)`
with homogeneous Dirichlet conditions at `±π`. -/
theorem poisson1DLoss_eq_genPinnLoss {Θ ι_c : Type*} [Fintype ι_c]
    (u : Θ → ℝ → ℝ) (pts_c : ι_c → ℝ) (lam : ℝ) (th : Θ) :
    genPinnLoss (fun φ x ↦ -deriv (deriv φ) x) u poisson1DForcing 0
        pts_c ![-Real.pi, Real.pi] lam th =
      (1 / (Fintype.card ι_c : ℝ)) *
          ∑ i : ι_c, (1 / 2 : ℝ) *
            (deriv (deriv (u th)) (pts_c i) + poisson1DForcing (pts_c i)) ^ 2 +
        (1 / 4 : ℝ) * lam * (u th (-Real.pi) ^ 2 + u th Real.pi ^ 2) := by
  rw [genPinnLoss_def]
  simp only [Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  have hsq : ∀ i : ι_c,
      (-deriv (deriv (u th)) (pts_c i) - poisson1DForcing (pts_c i)) ^ 2 =
        (deriv (deriv (u th)) (pts_c i) + poisson1DForcing (pts_c i)) ^ 2 := fun i ↦ by ring
  simp_rw [hsq]
  ring

end Losses

/-! ### One-Dimensional Divergence-Form Elliptic Operator -/

section EllipticOp1D

/-- One-dimensional oscillatory divergence-form elliptic operator
`L^ε φ(x) = -d/dx (a(x / ε) φ'(x))`. -/
noncomputable def ellipticOp1D (a : ℝ → ℝ) (eps : ℝ) (phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi)) x

lemma ellipticOp1D_def (a : ℝ → ℝ) (eps : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    ellipticOp1D a eps phi x =
      -deriv (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi)) x := rfl

/-- `ellipticOp1D` annihilates constant functions. -/
theorem ellipticOp1D_const (a : ℝ → ℝ) (eps c x : ℝ) :
    ellipticOp1D a eps (fun _ ↦ c) x = 0 := by
  rw [ellipticOp1D_def]
  have hflux : TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv fun _ : ℝ ↦ c) =
      fun _ ↦ 0 := by
    ext z
    rw [TauCeti.PDE.ellipticFlux_def, deriv_const, mul_zero]
  rw [hflux, deriv_const, neg_zero]

/-- `ellipticOp1D` commutes with scalar multiplication. -/
theorem ellipticOp1D_smul (a : ℝ → ℝ) (eps c : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    ellipticOp1D a eps (c • phi) x = c * ellipticOp1D a eps phi x := by
  rw [ellipticOp1D_def, ellipticOp1D_def]
  have hd : deriv (c • phi) = c • deriv phi := funext fun y ↦ deriv_const_smul_field c phi
  have hflux : TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (c • phi)) =
      c • TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi) := by
    ext z
    rw [hd, Pi.smul_apply, smul_eq_mul, TauCeti.PDE.ellipticFlux_def,
      TauCeti.PDE.ellipticFlux_def, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hflux, deriv_const_smul_field, smul_eq_mul]
  ring

/-- `ellipticOp1D` commutes with negation. -/
theorem ellipticOp1D_neg (a : ℝ → ℝ) (eps : ℝ) (phi : ℝ → ℝ) (x : ℝ) :
    ellipticOp1D a eps (-phi) x = -ellipticOp1D a eps phi x := by
  have h := ellipticOp1D_smul a eps (-1) phi x
  simpa using h

/-- Pointwise differentiability of the scaled divergence flux `z ↦ a(z / ε) φ'(z)`. -/
theorem differentiableAt_ellipticFlux {a phi : ℝ → ℝ} {eps x : ℝ}
    (ha : DifferentiableAt ℝ a (x / eps)) (hphi' : DifferentiableAt ℝ (deriv phi) x) :
    DifferentiableAt ℝ (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi)) x := by
  have hflux : TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi) =
      fun z ↦ a (z / eps) * deriv phi z :=
    funext fun z ↦ TauCeti.PDE.ellipticFlux_def _ _ z
  rw [hflux]
  exact ((ha.hasDerivAt.comp x ((hasDerivAt_id x).div_const eps)).mul
    hphi'.hasDerivAt).differentiableAt

/-- Additivity of `ellipticOp1D` for functions differentiable near `x` with differentiable flux. -/
theorem ellipticOp1D_add {a : ℝ → ℝ} {eps x : ℝ} {phi psi : ℝ → ℝ}
    (hphi : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ phi y)
    (hpsi : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ psi y)
    (hfl₁ : DifferentiableAt ℝ
      (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi)) x)
    (hfl₂ : DifferentiableAt ℝ
      (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv psi)) x) :
    ellipticOp1D a eps (phi + psi) x =
      ellipticOp1D a eps phi x + ellipticOp1D a eps psi x := by
  rw [ellipticOp1D_def, ellipticOp1D_def, ellipticOp1D_def]
  have hev : TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (phi + psi)) =ᶠ[𝓝 x]
      TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi) +
        TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv psi) := by
    filter_upwards [hphi, hpsi] with y hy₁ hy₂
    change TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (phi + psi)) y =
      TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi) y +
        TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv psi) y
    rw [TauCeti.PDE.ellipticFlux_def, TauCeti.PDE.ellipticFlux_def,
      TauCeti.PDE.ellipticFlux_def, deriv_add hy₁ hy₂, mul_add]
  rw [hev.deriv_eq, deriv_add hfl₁ hfl₂]
  ring

private lemma eventually_finset_all {α ι : Type*} {l : Filter α} (s : Finset ι)
    {p : ι → α → Prop} (h : ∀ k ∈ s, ∀ᶠ y in l, p k y) :
    ∀ᶠ y in l, ∀ k ∈ s, p k y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hk ↦ False.elim (Finset.notMem_empty _ hk)
  | @insert k₀ s hk₀ ih =>
    have h0 := h k₀ (Finset.mem_insert_self k₀ s)
    have hs := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
    filter_upwards [h0, hs] with y hy0 hys k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hy0
    · exact hys k hks

/-- Finite-sum linearity of `ellipticOp1D` under local differentiability and flux
differentiability of each summand. -/
theorem ellipticOp1D_sum {ι : Type*} (s : Finset ι) {a : ℝ → ℝ} {eps x : ℝ}
    {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f k) y)
    (hfl : ∀ k ∈ s, DifferentiableAt ℝ
      (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (f k))) x) :
    ellipticOp1D a eps (∑ k ∈ s, f k) x = ∑ k ∈ s, ellipticOp1D a eps (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ellipticOp1D_const a eps 0 x
  | @insert k₀ s hk₀ ih =>
    have hf₀ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f k₀) y :=
      hf k₀ (Finset.mem_insert_self k₀ s)
    have hfs : ∀ k ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f k) y :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfl₀ : DifferentiableAt ℝ
        (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (f k₀))) x :=
      hfl k₀ (Finset.mem_insert_self k₀ s)
    have hfls : ∀ k ∈ s, DifferentiableAt ℝ
        (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (f k))) x :=
      fun k hk ↦ hfl k (Finset.mem_insert_of_mem hk)
    have hsum_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (∑ k ∈ s, f k) y := by
      refine (eventually_finset_all s hfs).mono fun y hy ↦ ?_
      have hfun : (∑ k ∈ s, f k) = fun z ↦ ∑ k ∈ s, f k z := by ext z; simp
      rw [hfun]
      exact DifferentiableAt.fun_sum hy
    have hsum_flux_eq :
        TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (∑ k ∈ s, f k)) =ᶠ[𝓝 x]
          ∑ k ∈ s, TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (f k)) := by
      refine (eventually_finset_all s hfs).mono fun y hy ↦ ?_
      have hfun : (∑ k ∈ s, f k) = fun z ↦ ∑ k ∈ s, f k z := by ext z; simp
      have hdsum : deriv (∑ k ∈ s, f k) y = ∑ k ∈ s, deriv (f k) y := by
        rw [hfun]
        exact deriv_fun_sum hy
      rw [TauCeti.PDE.ellipticFlux_def, hdsum, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TauCeti.PDE.ellipticFlux_def]
    have hsum_fl : DifferentiableAt ℝ
        (TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv (∑ k ∈ s, f k))) x := by
      rw [hsum_flux_eq.differentiableAt_iff]
      have hfun : (∑ k ∈ s, TauCeti.PDE.ellipticFlux (fun w ↦ a (w / eps)) (deriv (f k))) =
          fun z ↦ ∑ k ∈ s, TauCeti.PDE.ellipticFlux (fun w ↦ a (w / eps)) (deriv (f k)) z := by
        ext z; simp
      rw [hfun]
      exact DifferentiableAt.fun_sum hfls
    rw [Finset.sum_insert hk₀, ellipticOp1D_add hf₀ hsum_diff hfl₀ hsum_fl,
      ih hfs hfls, Finset.sum_insert hk₀]

/-- Product-rule expansion of the 1D oscillatory divergence operator:
`L^ε φ(x) = -(a(x / ε) φ''(x) + (1 / ε) a'(x / ε) φ'(x))`. -/
theorem ellipticOp1D_expanded {a phi : ℝ → ℝ} {eps x : ℝ}
    (ha : DifferentiableAt ℝ a (x / eps)) (hphi' : DifferentiableAt ℝ (deriv phi) x) :
    ellipticOp1D a eps phi x =
      -(a (x / eps) * deriv (deriv phi) x + (1 / eps) * deriv a (x / eps) * deriv phi x) := by
  rw [ellipticOp1D_def]
  have hflux : TauCeti.PDE.ellipticFlux (fun z ↦ a (z / eps)) (deriv phi) =
      fun z ↦ a (z / eps) * deriv phi z :=
    funext fun z ↦ TauCeti.PDE.ellipticFlux_def _ _ z
  rw [hflux]
  have ha_eps : HasDerivAt (fun z ↦ a (z / eps)) (deriv a (x / eps) * (1 / eps)) x :=
    ha.hasDerivAt.comp x ((hasDerivAt_id x).div_const eps)
  have hmul : HasDerivAt (fun z ↦ a (z / eps) * deriv phi z)
      (deriv a (x / eps) * (1 / eps) * deriv phi x + a (x / eps) * deriv (deriv phi) x) x :=
    ha_eps.mul hphi'.hasDerivAt
  rw [hmul.deriv]
  ring

end EllipticOp1D

end Papers.arxiv_2212_13531
