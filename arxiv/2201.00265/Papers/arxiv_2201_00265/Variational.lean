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

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 1 (Part III): Conservation Law, Potential, and Lagrangian Form

This module formalizes the conservation law, potential formulation, and Lagrangian variational
equation in Section 1.4 (lines 278–290) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`), building
on `Papers.arxiv_2201_00265.Introduction`.

## Main declarations

* `Papers.arxiv_2201_00265.momentumEquationResidual_rpow_eq`,
  `Papers.arxiv_2201_00265.momentum_eq_iff_conservation_law`,
  `Papers.arxiv_2201_00265.conservation_law_of_potential`: conservation-law reformulation
  $p_t + (u p)_x = 0$ with $p = m^{1/b}$ and potential $\varphi$.
* `Papers.arxiv_2201_00265.bFamilyLagrangianDensity`,
  `Papers.arxiv_2201_00265.bFamilyLagrangianJet`,
  `Papers.arxiv_2201_00265.bFamilyEulerLagrange`,
  `Papers.arxiv_2201_00265.bFamilyEulerLagrange_eq_neg_inv_mul_deriv`,
  `Papers.arxiv_2201_00265.isBFamilySolOn_of_potential`: jet-coordinate Lagrangian $\mathcal{L}$,
  partial derivative checks, Euler–Lagrange equation, and PDE solution lift from $\varphi$.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

/-- For $m(x, t) = p(x, t)^b$ with $p(x, t) > 0$, the momentum evolution residual satisfies the
factorization $m_t + u m_x + b u_x m = b p^{b - 1} (p_t + (u p)_x)$. -/
theorem momentumEquationResidual_rpow_eq (b : ℝ) (u p : ℝ → ℝ → ℝ) (x t : ℝ)
    (hp : 0 < p x t)
    (hpt : DifferentiableAt ℝ (p x) t)
    (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    momentumEquationResidual b u (fun y s ↦ (p y s) ^ b) x t =
      b * (p x t) ^ (b - 1) *
        (deriv (p x) t + deriv (fun y ↦ u y t * p y t) x) := by
  have hmt : deriv (fun s ↦ (p x s) ^ b) t = b * (p x t) ^ (b - 1) * deriv (p x) t := by
    have hd := (hpt.hasDerivAt.rpow_const (p := b) (Or.inl hp.ne')).deriv
    rw [hd]
    ring
  have hmx : deriv (fun y ↦ (p y t) ^ b) x =
      b * (p x t) ^ (b - 1) * deriv (fun y ↦ p y t) x := by
    have hd := (hpx.hasDerivAt.rpow_const (p := b) (Or.inl hp.ne')).deriv
    rw [hd]
    ring
  have hupx : deriv (fun y ↦ u y t * p y t) x =
      deriv (fun y ↦ u y t) x * p x t + u x t * deriv (fun y ↦ p y t) x :=
    deriv_mul hux hpx
  have hrpow : (p x t) ^ b = (p x t) ^ (b - 1) * p x t := by
    rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  rw [momentumEquationResidual_def, hmt, hmx, hupx, hrpow]
  ring

/-- When $b \ne 0$ and $p(x, t) > 0$, the momentum density equation $m_t + u m_x + b u_x m = 0$
for $m = p^b$ holds at $(x, t)$ if and only if the conservation law $p_t + (u p)_x = 0$ holds at
$(x, t)$. -/
theorem momentum_eq_iff_conservation_law {b : ℝ} (hb : b ≠ 0) (u p : ℝ → ℝ → ℝ) (x t : ℝ)
    (hp : 0 < p x t)
    (hpt : DifferentiableAt ℝ (p x) t)
    (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hux : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    momentumEquationResidual b u (fun y s ↦ (p y s) ^ b) x t = 0 ↔
      deriv (p x) t + deriv (fun y ↦ u y t * p y t) x = 0 := by
  rw [momentumEquationResidual_rpow_eq b u p x t hp hpt hpx hux, mul_eq_zero,
    or_iff_right (mul_ne_zero hb (Real.rpow_pos_of_pos hp (b - 1)).ne')]

/-- Introducing a potential $\varphi(x, t)$ with $p = \varphi_x$ and $u = -\varphi_t / \varphi_x$
automatically satisfies the conservation law $p_t + (u p)_x = 0$ whenever
$\varphi_{xt} = \varphi_{tx}$ and $\varphi_x \ne 0$. -/
theorem conservation_law_of_potential (φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hφx_ne : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ φ z t) y ≠ 0)
    (hcomm : deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t =
      deriv (fun y ↦ deriv (φ y) t) x) :
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y
    let u : ℝ → ℝ → ℝ := fun y s ↦ -deriv (φ y) s / p y s
    deriv (p x) t + deriv (fun y ↦ u y t * p y t) x = 0 := by
  intro p u
  have hev : (fun y ↦ u y t * p y t) =ᶠ[𝓝 x] fun y ↦ -deriv (φ y) t := by
    filter_upwards [hφx_ne] with y hy
    dsimp only [u, p]
    exact div_mul_cancel₀ (-deriv (φ y) t) hy
  have hup : deriv (fun y ↦ u y t * p y t) x = -deriv (fun y ↦ deriv (φ y) t) x := by
    rw [hev.deriv_eq, deriv.fun_neg]
  dsimp only [p]
  rw [hup, hcomm, add_neg_cancel]

/-- The Lagrangian density
$\mathcal{L} = \frac{\varphi_t}{2\varphi_x}\bigl((\log \varphi_x)_{xx} + 1\bigr) -
\frac{\varphi_x^b}{b - 1}$ for the $b$-family PDE. -/
def bFamilyLagrangianDensity (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let φx := fun y ↦ deriv (fun z ↦ φ z t) y
  let φt := deriv (φ x) t
  (φt / (2 * φx x)) * (deriv (deriv (fun y ↦ Real.log (φx y))) x + 1) -
    (φx x) ^ b / (b - 1)

/-- Definitional formula for `bFamilyLagrangianDensity`. -/
theorem bFamilyLagrangianDensity_def (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyLagrangianDensity b φ x t =
      (deriv (φ x) t / (2 * deriv (fun z ↦ φ z t) x)) *
        (deriv (deriv (fun y ↦ Real.log (deriv (fun z ↦ φ z t) y))) x + 1) -
        (deriv (fun z ↦ φ z t) x) ^ b / (b - 1) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianDensity_apply (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyLagrangianDensity b φ x t =
      (deriv (φ x) t / (2 * deriv (fun z ↦ φ z t) x)) *
        (deriv (deriv (fun y ↦ Real.log (deriv (fun z ↦ φ z t) y))) x + 1) -
        (deriv (fun z ↦ φ z t) x) ^ b / (b - 1) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial \varphi_t} =
\frac{1}{2 p}\bigl(\frac{p_{xx}}{p} - \frac{p_x^2}{p^2} + 1\bigr)$ of the $b$-family Lagrangian
density $\mathcal{L}(\varphi_t, p, p_x, p_{xx})$ expressed in jet coordinates
$(\varphi_t, p, p_x, p_{xx}) = (\varphi_t, \varphi_x, \varphi_{xx}, \varphi_{xxx})$. -/
def bFamilyLagrangianDPhiT (_b _φt p px pxx : ℝ) : ℝ :=
  (1 / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1)

/-- Definitional formula for `bFamilyLagrangianDPhiT`. -/
theorem bFamilyLagrangianDPhiT_def (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiT b φt p px pxx =
      (1 / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianDPhiT_apply (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiT b φt p px pxx =
      (1 / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial \varphi_x} =
-\frac{\varphi_t p_{xx}}{p^3} + \frac{3 \varphi_t p_x^2}{2 p^4} - \frac{\varphi_t}{2 p^2} -
\frac{b}{b - 1} p^{b - 1}$ of the $b$-family Lagrangian density. -/
def bFamilyLagrangianDPhiX (b φt p px pxx : ℝ) : ℝ :=
  -(φt * pxx / p ^ 3) + 3 * φt * px ^ 2 / (2 * p ^ 4) - φt / (2 * p ^ 2) -
    (b / (b - 1)) * p ^ (b - 1)

/-- Definitional formula for `bFamilyLagrangianDPhiX`. -/
theorem bFamilyLagrangianDPhiX_def (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiX b φt p px pxx =
      -(φt * pxx / p ^ 3) + 3 * φt * px ^ 2 / (2 * p ^ 4) - φt / (2 * p ^ 2) -
        (b / (b - 1)) * p ^ (b - 1) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianDPhiX_apply (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiX b φt p px pxx =
      -(φt * pxx / p ^ 3) + 3 * φt * px ^ 2 / (2 * p ^ 4) - φt / (2 * p ^ 2) -
        (b / (b - 1)) * p ^ (b - 1) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial \varphi_{xx}} =
-\frac{\varphi_t p_x}{p^3}$ of the $b$-family Lagrangian density. -/
def bFamilyLagrangianDPhiXX (_b φt p px _pxx : ℝ) : ℝ :=
  -(φt * px / p ^ 3)

/-- Definitional formula for `bFamilyLagrangianDPhiXX`. -/
theorem bFamilyLagrangianDPhiXX_def (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiXX b φt p px pxx = -(φt * px / p ^ 3) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianDPhiXX_apply (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiXX b φt p px pxx = -(φt * px / p ^ 3) := by rfl

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial \varphi_{xxx}} =
\frac{\varphi_t}{2 p^2}$ of the $b$-family Lagrangian density. -/
def bFamilyLagrangianDPhiXXX (_b φt p _px _pxx : ℝ) : ℝ :=
  φt / (2 * p ^ 2)

/-- Definitional formula for `bFamilyLagrangianDPhiXXX`. -/
theorem bFamilyLagrangianDPhiXXX_def (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiXXX b φt p px pxx = φt / (2 * p ^ 2) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianDPhiXXX_apply (b φt p px pxx : ℝ) :
    bFamilyLagrangianDPhiXXX b φt p px pxx = φt / (2 * p ^ 2) := by rfl

/-- Euler–Lagrange variational derivative
$-\partial_t(\partial_{\varphi_t} \mathcal{L}) - \partial_x(\partial_{\varphi_x} \mathcal{L}) +
\partial_x^2(\partial_{\varphi_{xx}} \mathcal{L}) -
\partial_x^3(\partial_{\varphi_{xxx}} \mathcal{L})$ of `bFamilyLagrangianDensity`. -/
def bFamilyEulerLagrange (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y;
  let px : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ p z s) y;
  let pxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ px z s) y;
  let φt : ℝ → ℝ → ℝ := fun y s ↦ deriv (φ y) s;
  -deriv (fun s ↦ bFamilyLagrangianDPhiT b (φt x s) (p x s) (px x s) (pxx x s)) t -
    deriv (fun y ↦ bFamilyLagrangianDPhiX b (φt y t) (p y t) (px y t) (pxx y t)) x +
    deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXX b (φt y t) (p y t) (px y t) (pxx y t))) x -
    deriv (deriv (deriv (fun y ↦
      bFamilyLagrangianDPhiXXX b (φt y t) (p y t) (px y t) (pxx y t)))) x

/-- Definitional formula for `bFamilyEulerLagrange`. -/
theorem bFamilyEulerLagrange_def (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyEulerLagrange b φ x t =
      (let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y;
      let px : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ p z s) y;
      let pxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ px z s) y;
      let φt : ℝ → ℝ → ℝ := fun y s ↦ deriv (φ y) s;
      -deriv (fun s ↦ bFamilyLagrangianDPhiT b (φt x s) (p x s) (px x s) (pxx x s)) t -
        deriv (fun y ↦ bFamilyLagrangianDPhiX b (φt y t) (p y t) (px y t) (pxx y t)) x +
        deriv (deriv (fun y ↦
          bFamilyLagrangianDPhiXX b (φt y t) (p y t) (px y t) (pxx y t))) x -
        deriv (deriv (deriv (fun y ↦
          bFamilyLagrangianDPhiXXX b (φt y t) (p y t) (px y t) (pxx y t)))) x) := by rfl

@[simp, grind =]
theorem bFamilyEulerLagrange_apply (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bFamilyEulerLagrange b φ x t =
      (let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y;
      let px : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ p z s) y;
      let pxx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ px z s) y;
      let φt : ℝ → ℝ → ℝ := fun y s ↦ deriv (φ y) s;
      -deriv (fun s ↦ bFamilyLagrangianDPhiT b (φt x s) (p x s) (px x s) (pxx x s)) t -
        deriv (fun y ↦ bFamilyLagrangianDPhiX b (φt y t) (p y t) (px y t) (pxx y t)) x +
        deriv (deriv (fun y ↦
          bFamilyLagrangianDPhiXX b (φt y t) (p y t) (px y t) (pxx y t))) x -
        deriv (deriv (deriv (fun y ↦
          bFamilyLagrangianDPhiXXX b (φt y t) (p y t) (px y t) (pxx y t)))) x) := by rfl

private lemma hasDerivAt_const_fst {F : ℝ × ℝ → ℝ} {y s : ℝ} (hF : DifferentiableAt ℝ F (y, s)) :
    HasDerivAt (fun z : ℝ ↦ F (z, s)) (fderiv ℝ F (y, s) ((1 : ℝ), (0 : ℝ))) y :=
  hF.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s))

private lemma hasDerivAt_const_snd {F : ℝ × ℝ → ℝ} {y s : ℝ} (hF : DifferentiableAt ℝ F (y, s)) :
    HasDerivAt (fun r : ℝ ↦ F (y, r)) (fderiv ℝ F (y, s) ((0 : ℝ), (1 : ℝ))) s :=
  hF.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))

private lemma fderiv_fderiv_apply_comm {G : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hG : ContDiffAt ℝ 2 G q) (v w : ℝ × ℝ) :
    fderiv ℝ (fun r ↦ fderiv ℝ G r v) q w = fderiv ℝ (fun r ↦ fderiv ℝ G r w) q v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) q :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : HasFDerivAt (fun r ↦ fderiv ℝ G r v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hd.hasFDerivAt
  have hw : HasFDerivAt (fun r ↦ fderiv ℝ G r w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ G) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q hd.hasFDerivAt
  rw [hv.fderiv, hw.fderiv]
  exact (hG.isSymmSndFDerivAt (by simp)).eq w v

/-- **Euler–Lagrange equation of `bFamilyLagrangianDensity`**: for $b \ne 1$, any $C^4$ potential
$\varphi$ with $p = \varphi_x > 0$ and $u = -\varphi_t / \varphi_x$ satisfies
$\frac{\delta \mathcal{L}}{\delta \varphi} = -\frac{1}{p} \partial_x (u - u_{xx} - p^b)$. -/
theorem bFamilyEulerLagrange_eq_neg_inv_mul_deriv {b : ℝ} (hb : b ≠ 1)
    (φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hφ : ContDiffAt ℝ 4 (Function.uncurry φ) (x, t))
    (hp_pos : 0 < deriv (fun y ↦ φ y t) x) :
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y
    let u : ℝ → ℝ → ℝ := fun y s ↦ -deriv (φ y) s / p y s
    bFamilyEulerLagrange b φ x t =
      -(1 / p x t) * deriv (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y - (p y t) ^ b) x := by
  intro p u
  set F : ℝ × ℝ → ℝ := Function.uncurry φ
  obtain ⟨U, hU_mem, hU_c4⟩ := hφ.contDiffOn (m := 4) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hxt_mem⟩
  have hV_c4 : ContDiffOn ℝ 4 F V := hU_c4.mono hVU
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let Fx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q e1
  let Fxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Fx q e1
  let Fxxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Fxx q e1
  let Fxxxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Fxxx q e1
  let Ft : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q e2
  let Ftx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Ft q e1
  let Ftxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Ftx q e1
  let Ftxxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Ftxx q e1
  have hF_c4 : ∀ q ∈ V, ContDiffAt ℝ 4 F q :=
    fun q hq ↦ (hV_c4 q hq).contDiffAt (hV_open.mem_nhds hq)
  have hFx_c3 : ∀ q ∈ V, ContDiffAt ℝ 3 Fx q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
      ((hF_c4 q hq).fderiv_right (by norm_num))
  have hFxx_c2 : ∀ q ∈ V, ContDiffAt ℝ 2 Fxx q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
      ((hFx_c3 q hq).fderiv_right (by norm_num))
  have hFxxx_c1 : ∀ q ∈ V, ContDiffAt ℝ 1 Fxxx q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
      ((hFxx_c2 q hq).fderiv_right (by norm_num))
  have hFt_c3 : ∀ q ∈ V, ContDiffAt ℝ 3 Ft q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e2).contDiff.contDiffAt.comp q
      ((hF_c4 q hq).fderiv_right (by norm_num))
  have hFtx_c2 : ∀ q ∈ V, ContDiffAt ℝ 2 Ftx q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
      ((hFt_c3 q hq).fderiv_right (by norm_num))
  have hFtxx_c1 : ∀ q ∈ V, ContDiffAt ℝ 1 Ftxx q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
      ((hFtx_c2 q hq).fderiv_right (by norm_num))
  have hF_diff : ∀ q ∈ V, DifferentiableAt ℝ F q :=
    fun q hq ↦ (hF_c4 q hq).differentiableAt (by norm_num)
  have hFx_diff : ∀ q ∈ V, DifferentiableAt ℝ Fx q :=
    fun q hq ↦ (hFx_c3 q hq).differentiableAt (by norm_num)
  have hFxx_diff : ∀ q ∈ V, DifferentiableAt ℝ Fxx q :=
    fun q hq ↦ (hFxx_c2 q hq).differentiableAt (by norm_num)
  have hFxxx_diff : ∀ q ∈ V, DifferentiableAt ℝ Fxxx q :=
    fun q hq ↦ (hFxxx_c1 q hq).differentiableAt (by norm_num)
  have hFt_diff : ∀ q ∈ V, DifferentiableAt ℝ Ft q :=
    fun q hq ↦ (hFt_c3 q hq).differentiableAt (by norm_num)
  have hFtx_diff : ∀ q ∈ V, DifferentiableAt ℝ Ftx q :=
    fun q hq ↦ (hFtx_c2 q hq).differentiableAt (by norm_num)
  have hFtxx_diff : ∀ q ∈ V, DifferentiableAt ℝ Ftxx q :=
    fun q hq ↦ (hFtxx_c1 q hq).differentiableAt (by norm_num)
  have hp_eq : ∀ q ∈ V, p q.1 q.2 = Fx q := fun q hq ↦
    (hasDerivAt_const_fst (hF_diff q hq)).deriv
  have hpx_eq : ∀ q ∈ V, deriv (fun z ↦ p z q.2) q.1 = Fxx q := by
    intro q hq
    have hev : (fun z ↦ p z q.2) =ᶠ[𝓝 q.1] fun z ↦ Fx (z, q.2) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hq)] with z hz
      exact hp_eq (z, q.2) hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_const_fst (hFx_diff q hq)).deriv
  have hpxx_eq : ∀ q ∈ V, deriv (fun z ↦ deriv (fun w ↦ p w q.2) z) q.1 = Fxxx q := by
    intro q hq
    have hev : (fun z ↦ deriv (fun w ↦ p w q.2) z) =ᶠ[𝓝 q.1] fun z ↦ Fxx (z, q.2) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hq)] with z hz
      exact hpx_eq (z, q.2) hz
    rw [hev.deriv_eq]
    exact (hasDerivAt_const_fst (hFxx_diff q hq)).deriv
  have hφt_eq : ∀ q ∈ V, deriv (φ q.1) q.2 = Ft q := fun q hq ↦
    (hasDerivAt_const_snd (hF_diff q hq)).deriv
  have hFx_t : ∀ q ∈ V, fderiv ℝ Fx q e2 = Ftx q := fun q hq ↦
    fderiv_fderiv_apply_comm ((hF_c4 q hq).of_le (by norm_num)) e1 e2
  have hFxx_t : ∀ q ∈ V, fderiv ℝ Fxx q e2 = Ftxx q := by
    intro q hq
    have hev : (fun r ↦ fderiv ℝ Fx r e2) =ᶠ[𝓝 q] Ftx := by
      filter_upwards [hV_open.mem_nhds hq] with r hr
      exact hFx_t r hr
    rw [fderiv_fderiv_apply_comm (hFx_c3 q hq |>.of_le (by norm_num)) e1 e2, hev.fderiv_eq]
  have hFxxx_t : fderiv ℝ Fxxx (x, t) e2 = Ftxxx (x, t) := by
    have hev : (fun r ↦ fderiv ℝ Fxx r e2) =ᶠ[𝓝 (x, t)] Ftxx := by
      filter_upwards [hV_open.mem_nhds hxt_mem] with r hr
      exact hFxx_t r hr
    rw [fderiv_fderiv_apply_comm (hFxx_c2 (x, t) hxt_mem) e1 e2, hev.fderiv_eq]
  have hFx_cont : ContinuousOn Fx V :=
    fun q hq ↦ (hFx_diff q hq).continuousAt.continuousWithinAt
  have hW_open : IsOpen (V ∩ {q | 0 < Fx q}) :=
    ContinuousOn.isOpen_inter_preimage hFx_cont hV_open isOpen_Ioi
  let W : Set (ℝ × ℝ) := V ∩ {q | 0 < Fx q}
  have hxt_W : (x, t) ∈ W := ⟨hxt_mem, by simpa [p, hp_eq (x, t) hxt_mem] using hp_pos⟩
  have hW_V : W ⊆ V := Set.inter_subset_left
  have hFx_pos : ∀ q ∈ W, 0 < Fx q := fun _ hq ↦ hq.2
  have hFx_ne : ∀ q ∈ W, Fx q ≠ 0 := fun q hq ↦ (hFx_pos q hq).ne'
  set p₀ := Fx (x, t)
  set p₁ := Fxx (x, t)
  set p₂ := Fxxx (x, t)
  set p₃ := Fxxxx (x, t)
  set v₀ := Ft (x, t)
  set v₁ := Ftx (x, t)
  set v₂ := Ftxx (x, t)
  set v₃ := Ftxxx (x, t)
  have hp₀_pos : 0 < p₀ := hFx_pos (x, t) hxt_W
  have hp₀_ne : p₀ ≠ 0 := hp₀_pos.ne'
  have hdt_Fx : HasDerivAt (fun s ↦ Fx (x, s)) v₁ t :=
    (hasDerivAt_const_snd (hFx_diff (x, t) hxt_mem)).congr_deriv (hFx_t (x, t) hxt_mem)
  have hdt_Fxx : HasDerivAt (fun s ↦ Fxx (x, s)) v₂ t :=
    (hasDerivAt_const_snd (hFxx_diff (x, t) hxt_mem)).congr_deriv (hFxx_t (x, t) hxt_mem)
  have hdt_Fxxx : HasDerivAt (fun s ↦ Fxxx (x, s)) v₃ t :=
    (hasDerivAt_const_snd (hFxxx_diff (x, t) hxt_mem)).congr_deriv hFxxx_t
  have hd_DPhiT :
      HasDerivAt (fun s ↦ (1 / (2 * Fx (x, s))) *
          (Fxxx (x, s) / Fx (x, s) - Fxx (x, s) ^ 2 / Fx (x, s) ^ 2 + 1))
        ((-(2 * v₁) / (2 * p₀) ^ 2) * (p₂ / p₀ - p₁ ^ 2 / p₀ ^ 2 + 1) +
          (1 / (2 * p₀)) * ((v₃ * p₀ - p₂ * v₁) / p₀ ^ 2 -
            ((2 * p₁ * v₂) * p₀ ^ 2 - p₁ ^ 2 * (2 * p₀ * v₁)) / (p₀ ^ 2) ^ 2)) t := by
    have h1 : HasDerivAt (fun s ↦ 1 / (2 * Fx (x, s))) (-(2 * v₁) / (2 * p₀) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_div (hdt_Fx.const_mul 2)
        (mul_ne_zero two_ne_zero hp₀_ne)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ Fxxx (x, s) / Fx (x, s) - Fxx (x, s) ^ 2 / Fx (x, s) ^ 2 + 1)
        ((v₃ * p₀ - p₂ * v₁) / p₀ ^ 2 -
          ((2 * p₁ * v₂) * p₀ ^ 2 - p₁ ^ 2 * (2 * p₀ * v₁)) / (p₀ ^ 2) ^ 2) t := by
      have ha := hdt_Fxxx.fun_div hdt_Fx hp₀_ne
      have hb1 : HasDerivAt (fun s ↦ Fxx (x, s) ^ 2) (2 * p₁ * v₂) t :=
        (hdt_Fxx.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      have hb2 : HasDerivAt (fun s ↦ Fx (x, s) ^ 2) (2 * p₀ * v₁) t :=
        (hdt_Fx.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      exact ((ha.fun_sub (hb1.fun_div hb2 (pow_ne_zero 2 hp₀_ne))).add_const 1).congr_deriv
        (by ring)
    exact h1.fun_mul h2
  have hEL_t :
      deriv (fun s ↦ bFamilyLagrangianDPhiT b (deriv (φ x) s) (p x s)
          (deriv (fun z ↦ p z s) x) (deriv (fun z ↦ deriv (fun w ↦ p w s) z) x)) t =
        (-(2 * v₁) / (2 * p₀) ^ 2) * (p₂ / p₀ - p₁ ^ 2 / p₀ ^ 2 + 1) +
          (1 / (2 * p₀)) * ((v₃ * p₀ - p₂ * v₁) / p₀ ^ 2 -
            ((2 * p₁ * v₂) * p₀ ^ 2 - p₁ ^ 2 * (2 * p₀ * v₁)) / (p₀ ^ 2) ^ 2) := by
    have hev : (fun s ↦ bFamilyLagrangianDPhiT b (deriv (φ x) s) (p x s)
          (deriv (fun z ↦ p z s) x) (deriv (fun z ↦ deriv (fun w ↦ p w s) z) x)) =ᶠ[𝓝 t]
        fun s ↦ (1 / (2 * Fx (x, s))) *
          (Fxxx (x, s) / Fx (x, s) - Fxx (x, s) ^ 2 / Fx (x, s) ^ 2 + 1) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hV_open.mem_nhds hxt_mem)] with s hs
      rw [hφt_eq (x, s) hs, hp_eq (x, s) hs, hpx_eq (x, s) hs, hpxx_eq (x, s) hs,
        bFamilyLagrangianDPhiT_apply]
    rw [hev.deriv_eq, hd_DPhiT.deriv]
  have hdx_Fx : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Fx (z, t)) (Fxx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFx_diff (y, t) (hW_V hy))
  have hdx_Fxx : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Fxx (z, t)) (Fxxx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFxx_diff (y, t) (hW_V hy))
  have hdx_Fxxx : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Fxxx (z, t)) (Fxxxx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFxxx_diff (y, t) (hW_V hy))
  have hdx_Ft : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Ft (z, t)) (Ftx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFt_diff (y, t) (hW_V hy))
  have hdx_Ftx : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Ftx (z, t)) (Ftxx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFtx_diff (y, t) (hW_V hy))
  have hdx_Ftxx : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ Ftxx (z, t)) (Ftxxx (y, t)) y :=
    fun y hy ↦ hasDerivAt_const_fst (hFtxx_diff (y, t) (hW_V hy))
  have hx_Fx := hdx_Fx x hxt_W
  have hx_Fxx := hdx_Fxx x hxt_W
  have hx_Fxxx := hdx_Fxxx x hxt_W
  have hx_Ft := hdx_Ft x hxt_W
  have hx_Ftx := hdx_Ftx x hxt_W
  have hx_Ftxx := hdx_Ftxx x hxt_W
  have hEL_x :
      deriv (fun y ↦ bFamilyLagrangianDPhiX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) x =
        -((v₁ * p₂ + v₀ * p₃) * p₀ ^ 3 - v₀ * p₂ * (3 * p₀ ^ 2 * p₁)) / (p₀ ^ 3) ^ 2 +
          ((3 * v₁ * p₁ ^ 2 + 3 * v₀ * (2 * p₁ * p₂)) * (2 * p₀ ^ 4) -
            3 * v₀ * p₁ ^ 2 * (2 * (4 * p₀ ^ 3 * p₁))) / (2 * p₀ ^ 4) ^ 2 -
          (v₁ * (2 * p₀ ^ 2) - v₀ * (2 * (2 * p₀ * p₁))) / (2 * p₀ ^ 2) ^ 2 -
          (b / (b - 1)) * ((b - 1) * p₀ ^ (b - 2) * p₁) := by
    have hev : (fun y ↦ bFamilyLagrangianDPhiX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) =ᶠ[𝓝 x]
        fun y ↦ -(Ft (y, t) * Fxxx (y, t) / Fx (y, t) ^ 3) +
          3 * Ft (y, t) * Fxx (y, t) ^ 2 / (2 * Fx (y, t) ^ 4) -
          Ft (y, t) / (2 * Fx (y, t) ^ 2) - (b / (b - 1)) * (Fx (y, t)) ^ (b - 1) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hxt_mem)] with y hy
      rw [hφt_eq (y, t) hy, hp_eq (y, t) hy, hpx_eq (y, t) hy, hpxx_eq (y, t) hy,
        bFamilyLagrangianDPhiX_apply]
    have ht1 : HasDerivAt (fun y ↦ -(Ft (y, t) * Fxxx (y, t) / Fx (y, t) ^ 3))
        (-((v₁ * p₂ + v₀ * p₃) * p₀ ^ 3 - v₀ * p₂ * (3 * p₀ ^ 2 * p₁)) / (p₀ ^ 3) ^ 2) x := by
      have hd := ((hx_Ft.fun_mul hx_Fxxx).fun_div (hx_Fx.fun_pow 3)
        (pow_ne_zero 3 hp₀_ne)).fun_neg
      refine hd.congr_deriv ?_
      simp only [p₀, p₁, p₂, p₃, v₀, v₁, Nat.cast_ofNat]
      ring
    have ht2 : HasDerivAt (fun y ↦ 3 * Ft (y, t) * Fxx (y, t) ^ 2 / (2 * Fx (y, t) ^ 4))
        (((3 * v₁ * p₁ ^ 2 + 3 * v₀ * (2 * p₁ * p₂)) * (2 * p₀ ^ 4) -
          3 * v₀ * p₁ ^ 2 * (2 * (4 * p₀ ^ 3 * p₁))) / (2 * p₀ ^ 4) ^ 2) x := by
      have hd := (((hx_Ft.const_mul 3).fun_mul (hx_Fxx.fun_pow 2)).fun_div
        ((hx_Fx.fun_pow 4).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 4 hp₀_ne)))
      refine hd.congr_deriv ?_
      simp only [p₀, p₁, p₂, v₀, v₁, Nat.cast_ofNat]
      ring
    have ht3 : HasDerivAt (fun y ↦ Ft (y, t) / (2 * Fx (y, t) ^ 2))
        ((v₁ * (2 * p₀ ^ 2) - v₀ * (2 * (2 * p₀ * p₁))) / (2 * p₀ ^ 2) ^ 2) x := by
      have hd := hx_Ft.fun_div ((hx_Fx.fun_pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp₀_ne))
      refine hd.congr_deriv ?_
      simp only [p₀, p₁, v₀, v₁, Nat.cast_ofNat]
      ring
    have ht4 : HasDerivAt (fun y ↦ (b / (b - 1)) * (Fx (y, t)) ^ (b - 1))
        ((b / (b - 1)) * ((b - 1) * p₀ ^ (b - 2) * p₁)) x := by
      have hd := (hx_Fx.rpow_const (p := b - 1) (Or.inl hp₀_ne)).const_mul (b / (b - 1))
      refine hd.congr_deriv ?_
      rw [show b - 1 - 1 = b - 2 by ring]
      ring
    rw [hev.deriv_eq, (((ht1.fun_add ht2).fun_sub ht3).fun_sub ht4).deriv]
  let d1_xx : ℝ → ℝ := fun y ↦
    -((Ftx (y, t) * Fxx (y, t) + Ft (y, t) * Fxxx (y, t)) * Fx (y, t) ^ 3 -
      Ft (y, t) * Fxx (y, t) * (3 * Fx (y, t) ^ 2 * Fxx (y, t))) / (Fx (y, t) ^ 3) ^ 2
  have hd_xx1 : ∀ y, (y, t) ∈ W →
      HasDerivAt (fun z ↦ -(Ft (z, t) * Fxx (z, t) / Fx (z, t) ^ 3)) (d1_xx y) y := by
    intro y hy
    have hd := (((hdx_Ft y hy).fun_mul (hdx_Fxx y hy)).fun_div ((hdx_Fx y hy).fun_pow 3)
      (pow_ne_zero 3 (hFx_ne _ hy))).fun_neg
    refine hd.congr_deriv ?_
    dsimp only [d1_xx]
    simp only [Nat.cast_ofNat]
    ring
  have hEL_xx :
      deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y))) x =
        -(((v₂ * p₁ + v₁ * p₂ + (v₁ * p₂ + v₀ * p₃)) * p₀ ^ 3 +
            (v₁ * p₁ + v₀ * p₂) * (3 * p₀ ^ 2 * p₁) -
            ((v₁ * p₁ + v₀ * p₂) * (3 * p₀ ^ 2 * p₁) +
              v₀ * p₁ * (3 * (2 * p₀ * p₁) * p₁ + 3 * p₀ ^ 2 * p₂))) * (p₀ ^ 3) ^ 2 -
          ((v₁ * p₁ + v₀ * p₂) * p₀ ^ 3 - v₀ * p₁ * (3 * p₀ ^ 2 * p₁)) *
            (2 * p₀ ^ 3 * (3 * p₀ ^ 2 * p₁))) / ((p₀ ^ 3) ^ 2) ^ 2 := by
    have hev1 : (fun y ↦ bFamilyLagrangianDPhiXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) =ᶠ[𝓝 x]
        fun y ↦ -(Ft (y, t) * Fxx (y, t) / Fx (y, t) ^ 3) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hxt_mem)] with y hy
      rw [hφt_eq (y, t) hy, hp_eq (y, t) hy, hpx_eq (y, t) hy, hpxx_eq (y, t) hy,
        bFamilyLagrangianDPhiXX_apply]
    have hev2 : deriv (fun y ↦ bFamilyLagrangianDPhiXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) =ᶠ[𝓝 x]
        d1_xx := by
      have hopen : ∀ᶠ y in 𝓝 x, (y, t) ∈ W :=
        (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hxt_W)
      filter_upwards [hopen, hev1.eventually_nhds] with y hy hevy
      rw [Filter.EventuallyEq.deriv_eq hevy, (hd_xx1 y hy).deriv]
    rw [hev2.deriv_eq]
    have hnum : HasDerivAt (fun y ↦
        -((Ftx (y, t) * Fxx (y, t) + Ft (y, t) * Fxxx (y, t)) * Fx (y, t) ^ 3 -
          Ft (y, t) * Fxx (y, t) * (3 * Fx (y, t) ^ 2 * Fxx (y, t))))
        (-(((v₂ * p₁ + v₁ * p₂ + (v₁ * p₂ + v₀ * p₃)) * p₀ ^ 3 +
            (v₁ * p₁ + v₀ * p₂) * (3 * p₀ ^ 2 * p₁) -
            ((v₁ * p₁ + v₀ * p₂) * (3 * p₀ ^ 2 * p₁) +
              v₀ * p₁ * (3 * (2 * p₀ * p₁) * p₁ + 3 * p₀ ^ 2 * p₂))))) x := by
      have ha1 := ((hx_Ftx.fun_mul hx_Fxx).fun_add (hx_Ft.fun_mul hx_Fxxx)).fun_mul
        (hx_Fx.fun_pow 3)
      have ha2 := (hx_Ft.fun_mul hx_Fxx).fun_mul
        (((hx_Fx.fun_pow 2).const_mul 3).fun_mul hx_Fxx)
      refine (ha1.fun_sub ha2).fun_neg.congr_deriv ?_
      simp only [p₀, p₁, p₂, p₃, v₀, v₁, v₂, Nat.cast_ofNat]
      ring
    have hden : HasDerivAt (fun y ↦ (Fx (y, t) ^ 3) ^ 2) (2 * p₀ ^ 3 * (3 * p₀ ^ 2 * p₁)) x := by
      refine ((hx_Fx.fun_pow 3).fun_pow 2).congr_deriv ?_
      simp only [p₀, p₁, Nat.cast_ofNat]
      ring
    refine (hnum.fun_div hden (pow_ne_zero 2 (pow_ne_zero 3 hp₀_ne))).deriv.trans ?_
    ring
  let d1_xxx : ℝ → ℝ := fun y ↦
    (Ftx (y, t) * Fx (y, t) - 2 * Ft (y, t) * Fxx (y, t)) / (2 * Fx (y, t) ^ 3)
  let d2_xxx : ℝ → ℝ := fun y ↦
    ((Ftxx (y, t) * Fx (y, t) - Ftx (y, t) * Fxx (y, t) - 2 * Ft (y, t) * Fxxx (y, t)) *
        Fx (y, t) -
      3 * (Ftx (y, t) * Fx (y, t) - 2 * Ft (y, t) * Fxx (y, t)) * Fxx (y, t)) /
      (2 * Fx (y, t) ^ 4)
  have hd_xxx1 : ∀ y, (y, t) ∈ W →
      HasDerivAt (fun z ↦ Ft (z, t) / (2 * Fx (z, t) ^ 2)) (d1_xxx y) y := by
    intro y hy
    have hne : Fx (y, t) ≠ 0 := hFx_ne _ hy
    have hd := (hdx_Ft y hy).fun_div (((hdx_Fx y hy).fun_pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne))
    refine hd.congr_deriv ?_
    dsimp only [d1_xxx]
    simp only [Nat.cast_ofNat]
    field_simp [hne]
    ring
  have hd_xxx2 : ∀ y, (y, t) ∈ W → HasDerivAt d1_xxx (d2_xxx y) y := by
    intro y hy
    have hne : Fx (y, t) ≠ 0 := hFx_ne _ hy
    have hnum := ((hdx_Ftx y hy).fun_mul (hdx_Fx y hy)).fun_sub
      (((hdx_Ft y hy).const_mul 2).fun_mul (hdx_Fxx y hy))
    have hden := ((hdx_Fx y hy).fun_pow 3).const_mul 2
    have hd := hnum.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hne))
    refine hd.congr_deriv ?_
    dsimp only [d2_xxx]
    simp only [Nat.cast_ofNat]
    field_simp [hne]
    ring
  have hd_xxx3 : HasDerivAt d2_xxx
      ((((v₃ * p₀ + v₂ * p₁ - (v₂ * p₁ + v₁ * p₂) - 2 * (v₁ * p₂ + v₀ * p₃)) * p₀ +
          (v₂ * p₀ - v₁ * p₁ - 2 * v₀ * p₂) * p₁ -
          3 * ((v₂ * p₀ + v₁ * p₁ - 2 * (v₁ * p₁ + v₀ * p₂)) * p₁ +
            (v₁ * p₀ - 2 * v₀ * p₁) * p₂)) * (2 * p₀ ^ 4) -
        ((v₂ * p₀ - v₁ * p₁ - 2 * v₀ * p₂) * p₀ - 3 * (v₁ * p₀ - 2 * v₀ * p₁) * p₁) *
          (2 * (4 * p₀ ^ 3 * p₁))) / (2 * p₀ ^ 4) ^ 2) x := by
    have ha := ((hx_Ftxx.fun_mul hx_Fx).fun_sub (hx_Ftx.fun_mul hx_Fxx)).fun_sub
      ((hx_Ft.const_mul 2).fun_mul hx_Fxxx)
    have hb1 := ha.fun_mul hx_Fx
    have hc := ((hx_Ftx.fun_mul hx_Fx).fun_sub ((hx_Ft.const_mul 2).fun_mul hx_Fxx)).const_mul 3
    have hb2 := hc.fun_mul hx_Fxx
    have hnum := hb1.fun_sub hb2
    have hden := (hx_Fx.fun_pow 4).const_mul 2
    refine (hnum.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero 4 hp₀_ne))).congr_deriv ?_
    simp only [p₀, p₁, p₂, p₃, v₀, v₁, v₂, v₃, Nat.cast_ofNat]
    ring
  have hEL_xxx :
      deriv (deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)))) x =
        (((v₃ * p₀ + v₂ * p₁ - (v₂ * p₁ + v₁ * p₂) - 2 * (v₁ * p₂ + v₀ * p₃)) * p₀ +
            (v₂ * p₀ - v₁ * p₁ - 2 * v₀ * p₂) * p₁ -
            3 * ((v₂ * p₀ + v₁ * p₁ - 2 * (v₁ * p₁ + v₀ * p₂)) * p₁ +
              (v₁ * p₀ - 2 * v₀ * p₁) * p₂)) * (2 * p₀ ^ 4) -
          ((v₂ * p₀ - v₁ * p₁ - 2 * v₀ * p₂) * p₀ - 3 * (v₁ * p₀ - 2 * v₀ * p₁) * p₁) *
            (2 * (4 * p₀ ^ 3 * p₁))) / (2 * p₀ ^ 4) ^ 2 := by
    have hopen : ∀ᶠ y in 𝓝 x, (y, t) ∈ W :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hxt_W)
    have hev1 : (fun y ↦ bFamilyLagrangianDPhiXXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) =ᶠ[𝓝 x]
        fun y ↦ Ft (y, t) / (2 * Fx (y, t) ^ 2) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hxt_mem)] with y hy
      rw [hφt_eq (y, t) hy, hp_eq (y, t) hy, hpx_eq (y, t) hy, hpxx_eq (y, t) hy,
        bFamilyLagrangianDPhiXXX_apply]
    have hev2 : deriv (fun y ↦ bFamilyLagrangianDPhiXXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) =ᶠ[𝓝 x]
        d1_xxx := by
      filter_upwards [hopen, hev1.eventually_nhds] with y hy hevy
      rw [Filter.EventuallyEq.deriv_eq hevy, (hd_xxx1 y hy).deriv]
    have hev3 : deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXXX b (deriv (φ y) t) (p y t)
          (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y))) =ᶠ[𝓝 x]
        d2_xxx := by
      filter_upwards [hopen, hev2.eventually_nhds] with y hy hevy
      rw [Filter.EventuallyEq.deriv_eq hevy, (hd_xxx2 y hy).deriv]
    rw [hev3.deriv_eq, hd_xxx3.deriv]
  let u1 : ℝ → ℝ := fun y ↦ (-Ftx (y, t) * Fx (y, t) + Ft (y, t) * Fxx (y, t)) / Fx (y, t) ^ 2
  let u2 : ℝ → ℝ := fun y ↦
    ((-Ftxx (y, t) * Fx (y, t) + Ft (y, t) * Fxxx (y, t)) * Fx (y, t) -
      2 * (-Ftx (y, t) * Fx (y, t) + Ft (y, t) * Fxx (y, t)) * Fxx (y, t)) / Fx (y, t) ^ 3
  have hd_u1 : ∀ y, (y, t) ∈ W → HasDerivAt (fun z ↦ -Ft (z, t) / Fx (z, t)) (u1 y) y := by
    intro y hy
    have hd := (hdx_Ft y hy).fun_neg.fun_div (hdx_Fx y hy) (hFx_ne _ hy)
    refine hd.congr_deriv ?_
    dsimp only [u1]
    ring
  have hd_u2 : ∀ y, (y, t) ∈ W → HasDerivAt u1 (u2 y) y := by
    intro y hy
    have hne : Fx (y, t) ≠ 0 := hFx_ne _ hy
    have hnum := ((hdx_Ftx y hy).fun_neg.fun_mul (hdx_Fx y hy)).fun_add
      ((hdx_Ft y hy).fun_mul (hdx_Fxx y hy))
    have hden := (hdx_Fx y hy).fun_pow 2
    have hd := hnum.fun_div hden (pow_ne_zero 2 hne)
    refine hd.congr_deriv ?_
    dsimp only [u2]
    simp only [Nat.cast_ofNat]
    field_simp [hne]
    ring
  have hd_u3 : HasDerivAt u2
      ((((-v₃ * p₀ - v₂ * p₁ + (v₁ * p₂ + v₀ * p₃)) * p₀ + (-v₂ * p₀ + v₀ * p₂) * p₁ -
          2 * ((-v₂ * p₀ + v₀ * p₂) * p₁ + (-v₁ * p₀ + v₀ * p₁) * p₂)) * p₀ ^ 3 -
        ((-v₂ * p₀ + v₀ * p₂) * p₀ - 2 * (-v₁ * p₀ + v₀ * p₁) * p₁) * (3 * p₀ ^ 2 * p₁)) /
        (p₀ ^ 3) ^ 2) x := by
    have ha := (hx_Ftxx.fun_neg.fun_mul hx_Fx).fun_add (hx_Ft.fun_mul hx_Fxxx)
    have hb1 := ha.fun_mul hx_Fx
    have hc := ((hx_Ftx.fun_neg.fun_mul hx_Fx).fun_add (hx_Ft.fun_mul hx_Fxx)).const_mul 2
    have hb2 := hc.fun_mul hx_Fxx
    have hnum := hb1.fun_sub hb2
    have hden := hx_Fx.fun_pow 3
    refine (hnum.fun_div hden (pow_ne_zero 3 hp₀_ne)).congr_deriv ?_
    simp only [p₀, p₁, p₂, p₃, v₀, v₁, v₂, v₃, Nat.cast_ofNat]
    ring
  have hrhs_deriv :
      deriv (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y - (p y t) ^ b) x =
        (-v₁ * p₀ + v₀ * p₁) / p₀ ^ 2 -
          ((((-v₃ * p₀ - v₂ * p₁ + (v₁ * p₂ + v₀ * p₃)) * p₀ + (-v₂ * p₀ + v₀ * p₂) * p₁ -
              2 * ((-v₂ * p₀ + v₀ * p₂) * p₁ + (-v₁ * p₀ + v₀ * p₁) * p₂)) * p₀ ^ 3 -
            ((-v₂ * p₀ + v₀ * p₂) * p₀ - 2 * (-v₁ * p₀ + v₀ * p₁) * p₁) * (3 * p₀ ^ 2 * p₁)) /
            (p₀ ^ 3) ^ 2) -
          b * p₀ ^ (b - 1) * p₁ := by
    have hopen : ∀ᶠ y in 𝓝 x, (y, t) ∈ W :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hxt_W)
    have hev_u : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ -Ft (y, t) / Fx (y, t) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hxt_mem)] with y hy
      dsimp only [u]
      rw [hφt_eq (y, t) hy, hp_eq (y, t) hy]
    have hev_u2 : deriv (deriv (fun z ↦ u z t)) =ᶠ[𝓝 x] u2 := by
      have hev_u1 : deriv (fun z ↦ u z t) =ᶠ[𝓝 x] u1 := by
        filter_upwards [hopen, hev_u.eventually_nhds] with y hy hevy
        rw [Filter.EventuallyEq.deriv_eq hevy, (hd_u1 y hy).deriv]
      filter_upwards [hopen, hev_u1.eventually_nhds] with y hy hevy
      rw [Filter.EventuallyEq.deriv_eq hevy, (hd_u2 y hy).deriv]
    have hev_pb : (fun y ↦ (p y t) ^ b) =ᶠ[𝓝 x] fun y ↦ (Fx (y, t)) ^ b := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hxt_mem)] with y hy
      rw [hp_eq (y, t) hy]
    have hev_all : (fun y ↦ u y t - deriv (deriv (fun z ↦ u z t)) y - (p y t) ^ b) =ᶠ[𝓝 x]
        fun y ↦ -Ft (y, t) / Fx (y, t) - u2 y - (Fx (y, t)) ^ b := by
      filter_upwards [hev_u, hev_u2, hev_pb] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    have hd_pb : HasDerivAt (fun y ↦ (Fx (y, t)) ^ b) (b * p₀ ^ (b - 1) * p₁) x := by
      refine (hx_Fx.rpow_const (p := b) (Or.inl hp₀_ne)).congr_deriv ?_
      ring
    rw [hev_all.deriv_eq, (((hd_u1 x hxt_W).fun_sub hd_u3).fun_sub hd_pb).deriv]
  have hrpow : p₀ ^ (b - 1) = p₀ ^ (b - 2) * p₀ := by
    rw [← Real.rpow_add_one hp₀_ne]
    congr 2
    ring
  rw [bFamilyEulerLagrange_apply]
  change -deriv (fun s ↦ bFamilyLagrangianDPhiT b (deriv (φ x) s) (p x s)
      (deriv (fun z ↦ p z s) x) (deriv (fun z ↦ deriv (fun w ↦ p w s) z) x)) t -
    deriv (fun y ↦ bFamilyLagrangianDPhiX b (deriv (φ y) t) (p y t)
      (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)) x +
    deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXX b (deriv (φ y) t) (p y t)
      (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y))) x -
    deriv (deriv (deriv (fun y ↦ bFamilyLagrangianDPhiXXX b (deriv (φ y) t) (p y t)
      (deriv (fun z ↦ p z t) y) (deriv (fun z ↦ deriv (fun w ↦ p w t) z) y)))) x = _
  rw [hEL_t, hEL_x, hEL_xx, hEL_xxx, hrhs_deriv, hp_eq (x, t) hxt_mem]
  change _ = -(1 / p₀) * _
  rw [hrpow]
  field_simp [hp₀_ne, sub_ne_zero.mpr hb]
  ring

/-- Non-vacuity sanity check for `bFamilyEulerLagrange`: on the linear potential
$\varphi(x, t) = x - c t$, we have $p = \varphi_x = 1 > 0$, $u = -\varphi_t / \varphi_x = c$, and
`bFamilyEulerLagrange b φ x t = 0`. -/
theorem bFamilyEulerLagrange_linear_eq_zero (b c x t : ℝ) :
    let φ : ℝ → ℝ → ℝ := fun y s ↦ y - c * s
    0 < deriv (fun y ↦ φ y t) x ∧
      (-deriv (φ x) t / deriv (fun y ↦ φ y t) x) = c ∧
      bFamilyEulerLagrange b φ x t = 0 := by
  intro φ
  have hp_eq : ∀ y s : ℝ, deriv (fun z ↦ φ z s) y = 1 := fun y s ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ z - c * s) 1 y :=
      (hasDerivAt_id' y).sub_const (c * s)
    exact hd.deriv
  have hφt_eq : ∀ y s : ℝ, deriv (φ y) s = -c := fun y s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ y - c * r) (-c) s := by
      refine ((hasDerivAt_const s y).sub ((hasDerivAt_id' s).const_mul c)).congr_deriv ?_
      ring
    exact hd.deriv
  refine ⟨by rw [hp_eq]; norm_num, by rw [hφt_eq, hp_eq]; ring, ?_⟩
  rw [bFamilyEulerLagrange_apply]
  dsimp only
  simp_rw [hp_eq, hφt_eq]
  simp [deriv_const']


/-- Jet-coordinate Lagrangian function
$\mathcal{L}_{\mathrm{jet}}(\varphi_t, p, p_x, p_{xx}) =
\frac{\varphi_t}{2 p}\bigl(\frac{p_{xx}}{p} - \frac{p_x^2}{p^2} + 1\bigr) - \frac{p^b}{b - 1}$.
-/
def bFamilyLagrangianJet (b φt p px pxx : ℝ) : ℝ :=
  (φt / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1) - p ^ b / (b - 1)

/-- Definitional formula for `bFamilyLagrangianJet`. -/
theorem bFamilyLagrangianJet_def (b φt p px pxx : ℝ) :
    bFamilyLagrangianJet b φt p px pxx =
      (φt / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1) - p ^ b / (b - 1) := by rfl

@[simp, grind =]
theorem bFamilyLagrangianJet_apply (b φt p px pxx : ℝ) :
    bFamilyLagrangianJet b φt p px pxx =
      (φt / (2 * p)) * (pxx / p - px ^ 2 / p ^ 2 + 1) - p ^ b / (b - 1) := by rfl

/-- When $p = \varphi_x > 0$ is twice differentiable near $x$, `bFamilyLagrangianDensity` equals
`bFamilyLagrangianJet` evaluated on $(\varphi_t, p, p_x, p_{xx})$. -/
theorem bFamilyLagrangianDensity_eq_jet (b : ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hp_pos : 0 < deriv (fun z ↦ φ z t) x)
    (hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ φ w t) z) y)
    (hp'_diff : DifferentiableAt ℝ (deriv (fun z ↦ deriv (fun w ↦ φ w t) z)) x) :
    let p : ℝ → ℝ := fun y ↦ deriv (fun z ↦ φ z t) y
    bFamilyLagrangianDensity b φ x t =
      bFamilyLagrangianJet b (deriv (φ x) t) (p x) (deriv p x) (deriv (deriv p) x) := by
  intro p
  have hp_pos_nhds : ∀ᶠ y in 𝓝 x, 0 < p y :=
    hp_nhds.self_of_nhds.continuousAt.eventually (isOpen_Ioi.mem_nhds hp_pos)
  have hev : deriv (fun y ↦ Real.log (p y)) =ᶠ[𝓝 x] fun y ↦ deriv p y / p y := by
    filter_upwards [hp_nhds, hp_pos_nhds] with y hy hpy
    exact (hy.hasDerivAt.log hpy.ne').deriv
  have hd : HasDerivAt (fun y ↦ deriv p y / p y)
      ((deriv (deriv p) x * p x - deriv p x * deriv p x) / (p x) ^ 2) x :=
    hp'_diff.hasDerivAt.div hp_nhds.self_of_nhds.hasDerivAt hp_pos.ne'
  rw [bFamilyLagrangianDensity_apply, bFamilyLagrangianJet_apply]
  change (deriv (φ x) t / (2 * p x)) * (deriv (deriv (fun y ↦ Real.log (p y))) x + 1) -
      (p x) ^ b / (b - 1) = _
  rw [hev.deriv_eq, hd.deriv]
  have hne : p x ≠ 0 := hp_pos.ne'
  field_simp [hne]

/-- The jet partial derivative with respect to $\varphi_t$ equals `bFamilyLagrangianDPhiT`. -/
theorem hasDerivAt_bFamilyLagrangianJet_phiT (b φt p px pxx : ℝ) :
    HasDerivAt (fun w ↦ bFamilyLagrangianJet b w p px pxx)
      (bFamilyLagrangianDPhiT b φt p px pxx) φt := by
  simp only [bFamilyLagrangianJet_def, bFamilyLagrangianDPhiT_def]
  have hd := (((hasDerivAt_id' φt).div_const (2 * p)).mul_const
    (pxx / p - px ^ 2 / p ^ 2 + 1)).sub_const (p ^ b / (b - 1))
  refine hd.congr_deriv ?_
  ring

/-- For $b \ne 1$ and $p > 0$, the jet partial derivative with respect to $p = \varphi_x$ equals
`bFamilyLagrangianDPhiX`. -/
theorem hasDerivAt_bFamilyLagrangianJet_p {b : ℝ} (hb : b ≠ 1) (φt : ℝ) {p : ℝ} (hp : 0 < p)
    (px pxx : ℝ) :
    HasDerivAt (fun w ↦ bFamilyLagrangianJet b φt w px pxx)
      (bFamilyLagrangianDPhiX b φt p px pxx) p := by
  simp only [bFamilyLagrangianJet_def, bFamilyLagrangianDPhiX_def]
  have h1 : HasDerivAt (fun w ↦ φt / (2 * w)) (-(φt * 2) / (2 * p) ^ 2) p := by
    have ha := (hasDerivAt_const p φt).fun_div ((hasDerivAt_id' p).const_mul 2)
      (mul_ne_zero two_ne_zero hp.ne')
    refine ha.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun w ↦ pxx / w - px ^ 2 / w ^ 2 + 1)
      (-pxx / p ^ 2 - -(px ^ 2 * (2 * p)) / (p ^ 2) ^ 2) p := by
    have ha := (hasDerivAt_const p pxx).fun_div (hasDerivAt_id' p) hp.ne'
    have hb1 := (hasDerivAt_const p (px ^ 2)).fun_div ((hasDerivAt_id' p).fun_pow 2)
      (pow_ne_zero 2 hp.ne')
    refine ((ha.fun_sub hb1).add_const 1).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h3 : HasDerivAt (fun w ↦ w ^ b / (b - 1)) ((b * p ^ (b - 1)) / (b - 1)) p := by
    simpa [one_mul] using ((hasDerivAt_id' p).rpow_const (p := b) (Or.inl hp.ne')).div_const (b - 1)
  refine ((h1.fun_mul h2).fun_sub h3).congr_deriv ?_
  field_simp [hp.ne', sub_ne_zero.mpr hb]
  ring

/-- The jet partial derivative with respect to $p_x = \varphi_{xx}$ equals
`bFamilyLagrangianDPhiXX`. -/
theorem hasDerivAt_bFamilyLagrangianJet_px (b φt p px pxx : ℝ) :
    HasDerivAt (fun w ↦ bFamilyLagrangianJet b φt p w pxx)
      (bFamilyLagrangianDPhiXX b φt p px pxx) px := by
  simp only [bFamilyLagrangianJet_def, bFamilyLagrangianDPhiXX_def]
  have hd : HasDerivAt (fun w : ℝ ↦ pxx / p - w ^ 2 / p ^ 2 + 1) (-(2 * px) / p ^ 2) px := by
    have hp2 := ((hasDerivAt_id' px).fun_pow 2).div_const (p ^ 2)
    refine (((hasDerivAt_const px (pxx / p)).fun_sub hp2).add_const 1).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine ((hd.const_mul (φt / (2 * p))).sub_const (p ^ b / (b - 1))).congr_deriv ?_
  ring

/-- The jet partial derivative with respect to $p_{xx} = \varphi_{xxx}$ equals
`bFamilyLagrangianDPhiXXX`. -/
theorem hasDerivAt_bFamilyLagrangianJet_pxx (b φt p px pxx : ℝ) :
    HasDerivAt (fun w ↦ bFamilyLagrangianJet b φt p px w)
      (bFamilyLagrangianDPhiXXX b φt p px pxx) pxx := by
  simp only [bFamilyLagrangianJet_def, bFamilyLagrangianDPhiXXX_def]
  have hd : HasDerivAt (fun w : ℝ ↦ w / p - px ^ 2 / p ^ 2 + 1) (1 / p) pxx := by
    refine ((((hasDerivAt_id' pxx).div_const p).sub_const (px ^ 2 / p ^ 2)).add_const
      1).congr_deriv ?_
    ring
  refine ((hd.const_mul (φt / (2 * p))).sub_const (p ^ b / (b - 1))).congr_deriv ?_
  ring

/-- For $b \ne 1$, any $C^4$ potential $\varphi$ with $p = \varphi_x > 0$ has vanishing
Euler–Lagrange expression `bFamilyEulerLagrange b φ x t = 0` if and only if
$\partial_x(u - u_{xx} - p^b) = 0$ at $(x, t)$, where $u = -\varphi_t / \varphi_x$. -/
theorem bFamilyEulerLagrange_eq_zero_iff {b : ℝ} (hb : b ≠ 1) (φ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hφ : ContDiffAt ℝ 4 (Function.uncurry φ) (x, t))
    (hp_pos : 0 < deriv (fun y ↦ φ y t) x) :
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y
    let u : ℝ → ℝ → ℝ := fun y s ↦ -deriv (φ y) s / p y s
    bFamilyEulerLagrange b φ x t = 0 ↔
      deriv (fun y ↦ momentumDensity (fun z ↦ u z t) y - (p y t) ^ b) x = 0 := by
  intro p u
  rw [bFamilyEulerLagrange_eq_neg_inv_mul_deriv hb φ x t hφ hp_pos, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (one_div_ne_zero hp_pos.ne'))]
  simp only [p, u, momentumDensity_apply]

/-- **PDE solutions from potential $\varphi$**: if $S \subseteq \mathbb{R}^2$ is open,
$\varphi$ is $C^4$ on $S$ with $p = \varphi_x > 0$, $u = -\varphi_t / \varphi_x$, and the nonlocal
Helmholtz closure $u - u_{xx} = p^b$ holds on $S$, then:
1. $(u, p^b)$ solves the momentum density equation on $S$;
2. $u$ solves the $b$-family PDE on $S$;
3. for $b \ne 1$, the Euler–Lagrange equation `bFamilyEulerLagrange b φ x t = 0` holds on $S$. -/
theorem isBFamilySolOn_of_potential (b : ℝ) (φ : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hS : IsOpen S)
    (hφ : ∀ x t : ℝ, (x, t) ∈ S → ContDiffAt ℝ 4 (Function.uncurry φ) (x, t))
    (hp_pos : ∀ x t : ℝ, (x, t) ∈ S → 0 < deriv (fun y ↦ φ y t) x)
    (hclosure : ∀ x t : ℝ, (x, t) ∈ S →
      spacetimeMomentum (fun y s ↦ -deriv (φ y) s / deriv (fun z ↦ φ z s) y) x t =
        (deriv (fun z ↦ φ z t) x) ^ b) :
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y
    let u : ℝ → ℝ → ℝ := fun y s ↦ -deriv (φ y) s / p y s
    let m : ℝ → ℝ → ℝ := fun y s ↦ (p y s) ^ b
    IsMomentumDensitySolOn b u m S ∧
      IsBFamilySolOn b u S ∧
      (b ≠ 1 → ∀ x t : ℝ, (x, t) ∈ S → bFamilyEulerLagrange b φ x t = 0) := by
  intro p u m
  have hderivs : ∀ x t : ℝ, (x, t) ∈ S →
      DifferentiableAt ℝ (u x) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x ∧
      DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t ∧
      DifferentiableAt ℝ (m x) t ∧
      DifferentiableAt ℝ (fun y ↦ m y t) x ∧
      (∀ᶠ y in 𝓝 x, p y t ≠ 0) ∧
      deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t = deriv (fun y ↦ deriv (φ y) t) x := by
    intro x t hxt
    set F : ℝ × ℝ → ℝ := Function.uncurry φ
    obtain ⟨U, hU_mem, hU_c4⟩ := (hφ x t hxt).contDiffOn (m := 4) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hxt_mem⟩
    have hV_c4 : ContDiffOn ℝ 4 F V := hU_c4.mono hVU
    let e1 : ℝ × ℝ := (1, 0)
    let e2 : ℝ × ℝ := (0, 1)
    let Fx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q e1
    let Ft : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q e2
    have hF_c4 : ∀ q ∈ V, ContDiffAt ℝ 4 F q :=
      fun q hq ↦ (hV_c4 q hq).contDiffAt (hV_open.mem_nhds hq)
    have hFx_c3 : ∀ q ∈ V, ContDiffAt ℝ 3 Fx q := fun q hq ↦
      (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
        ((hF_c4 q hq).fderiv_right (m := 3) (by norm_num))
    have hFt_c3 : ∀ q ∈ V, ContDiffAt ℝ 3 Ft q := fun q hq ↦
      (ContinuousLinearMap.apply ℝ ℝ e2).contDiff.contDiffAt.comp q
        ((hF_c4 q hq).fderiv_right (m := 3) (by norm_num))
    have hFx_diff : ∀ q ∈ V, DifferentiableAt ℝ Fx q :=
      fun q hq ↦ (hFx_c3 q hq).differentiableAt (by norm_num)
    have hFt_diff : ∀ q ∈ V, DifferentiableAt ℝ Ft q :=
      fun q hq ↦ (hFt_c3 q hq).differentiableAt (by norm_num)
    have hp_eq : ∀ q ∈ V, p q.1 q.2 = Fx q := fun q hq ↦
      (hasDerivAt_const_fst ((hF_c4 q hq).differentiableAt (by norm_num))).deriv
    have hφt_eq : ∀ q ∈ V, deriv (φ q.1) q.2 = Ft q := fun q hq ↦
      (hasDerivAt_const_snd ((hF_c4 q hq).differentiableAt (by norm_num))).deriv
    have hW_open : IsOpen (V ∩ {q | 0 < Fx q}) :=
      (ContinuousOn.isOpen_inter_preimage
        (fun q hq ↦ (hFx_diff q hq).continuousAt.continuousWithinAt)
        hV_open isOpen_Ioi)
    let W : Set (ℝ × ℝ) := V ∩ {q | 0 < Fx q}
    have hxt_W : (x, t) ∈ W := ⟨hxt_mem, by simpa [p, hp_eq (x, t) hxt_mem] using hp_pos x t hxt⟩
    have hu_c3 : ∀ q ∈ W, ContDiffAt ℝ 3 (fun r ↦ -Ft r / Fx r) q := fun q hq ↦
      (hFt_c3 q hq.1).neg.div (hFx_c3 q hq.1) hq.2.ne'
    have hu_eq : ∀ q ∈ W, u q.1 q.2 = -Ft q / Fx q := fun q hq ↦ by
      dsimp only [u]
      rw [hφt_eq q hq.1, hp_eq q hq.1]
    have hx_open : ∀ᶠ y in 𝓝 x, (y, t) ∈ W :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hxt_W)
    have ht_open : ∀ᶠ s in 𝓝 t, (x, s) ∈ W :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hW_open.mem_nhds hxt_W)
    have hu_slice_x_c3 : ContDiffAt ℝ 3 (fun y ↦ -Ft (y, t) / Fx (y, t)) x :=
      (hu_c3 (x, t) hxt_W).comp x ((contDiffAt_id).prodMk contDiffAt_const)
    have hev_ux : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ -Ft (y, t) / Fx (y, t) := by
      filter_upwards [hx_open] with y hy
      exact hu_eq (y, t) hy
    have hev_ut : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ -Ft (x, s) / Fx (x, s) := by
      filter_upwards [ht_open] with s hs
      exact hu_eq (x, s) hs
    have hut : DifferentiableAt ℝ (u x) t := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_ut
      exact ((hu_c3 (x, t) hxt_W).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)
    have hux : DifferentiableAt ℝ (fun y ↦ u y t) x :=
      (hu_slice_x_c3.differentiableAt (by norm_num)).congr_of_eventuallyEq hev_ux
    let ux_fn : ℝ → ℝ := fun y ↦ fderiv ℝ (fun z ↦ -Ft (z, t) / Fx (z, t)) y 1
    have hux_fn_c2 : ContDiffAt ℝ 2 ux_fn x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
        (hu_slice_x_c3.fderiv_right (m := 2) (by norm_num))
    have hev_ux1 : deriv (fun y ↦ u y t) =ᶠ[𝓝 x] ux_fn := by
      have hev_d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (fun z ↦ -Ft (z, t) / Fx (z, t)) y :=
        (hu_slice_x_c3.eventually (by simp))
      filter_upwards [hx_open, hev_ux.eventually_nhds, hev_d] with y _ hevy _
      rw [Filter.EventuallyEq.deriv_eq hevy, ← fderiv_apply_one_eq_deriv]
    have huxx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
      (hux_fn_c2.differentiableAt (by norm_num)).congr_of_eventuallyEq hev_ux1
    let uxx_fn : ℝ → ℝ := fun y ↦ fderiv ℝ ux_fn y 1
    have huxx_fn_c1 : ContDiffAt ℝ 1 uxx_fn x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
        (hux_fn_c2.fderiv_right (m := 1) (by norm_num))
    have hev_ux2 : deriv (deriv (fun y ↦ u y t)) =ᶠ[𝓝 x] uxx_fn := by
      have hev_d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ux_fn y := hux_fn_c2.eventually (by simp)
      filter_upwards [hev_ux1.eventually_nhds, hev_d] with y hevy _
      rw [Filter.EventuallyEq.deriv_eq hevy, ← fderiv_apply_one_eq_deriv]
    have huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x :=
      (huxx_fn_c1.differentiableAt (by norm_num)).congr_of_eventuallyEq hev_ux2
    have huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t := by
      let G : ℝ × ℝ → ℝ := fun q ↦ -Ft q / Fx q
      let Gx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ G q e1
      let Gxx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Gx q e1
      have hG_c3 : ∀ q ∈ W, ContDiffAt ℝ 3 G q := hu_c3
      have hGx_c2 : ∀ q ∈ W, ContDiffAt ℝ 2 Gx q := fun q hq ↦
        (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
          ((hG_c3 q hq).fderiv_right (m := 2) (by norm_num))
      have hGxx_c1 : ∀ q ∈ W, ContDiffAt ℝ 1 Gxx q := fun q hq ↦
        (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp q
          ((hGx_c2 q hq).fderiv_right (m := 1) (by norm_num))
      have hev_t : (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) =ᶠ[𝓝 t] fun s ↦ Gxx (x, s) := by
        filter_upwards [ht_open] with s hs
        have hopen_y : ∀ᶠ y in 𝓝 x, (y, s) ∈ W :=
          (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hs)
        have hev_u_y : (fun y ↦ u y s) =ᶠ[𝓝 x] fun y ↦ G (y, s) := by
          filter_upwards [hopen_y] with y hy
          exact hu_eq (y, s) hy
        have hev_u1_y : deriv (fun y ↦ u y s) =ᶠ[𝓝 x] fun y ↦ Gx (y, s) := by
          filter_upwards [hopen_y, hev_u_y.eventually_nhds] with y hy hevy
          rw [Filter.EventuallyEq.deriv_eq hevy]
          exact (hasDerivAt_const_fst ((hG_c3 (y, s) hy).differentiableAt (by norm_num))).deriv
        rw [hev_u1_y.deriv_eq]
        exact (hasDerivAt_const_fst ((hGx_c2 (x, s) hs).differentiableAt (by norm_num))).deriv
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev_t
      exact ((hGxx_c1 (x, t) hxt_W).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)
    have hmt : DifferentiableAt ℝ (m x) t := by
      have hev : m x =ᶠ[𝓝 t] fun s ↦ (Fx (x, s)) ^ b := by
        filter_upwards [ht_open] with s hs
        dsimp only [m]
        rw [hp_eq (x, s) hs.1]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hasDerivAt_const_snd (hFx_diff (x, t) hxt_mem)).rpow_const (p := b)
        (Or.inl hxt_W.2.ne')).differentiableAt
    have hmx : DifferentiableAt ℝ (fun y ↦ m y t) x := by
      have hev : (fun y ↦ m y t) =ᶠ[𝓝 x] fun y ↦ (Fx (y, t)) ^ b := by
        filter_upwards [hx_open] with y hy
        dsimp only [m]
        rw [hp_eq (y, t) hy.1]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hasDerivAt_const_fst (hFx_diff (x, t) hxt_mem)).rpow_const (p := b)
        (Or.inl hxt_W.2.ne')).differentiableAt
    have hp_ne : ∀ᶠ y in 𝓝 x, p y t ≠ 0 := by
      filter_upwards [hx_open] with y hy
      rw [hp_eq (y, t) hy.1]
      exact hy.2.ne'
    have hcomm : deriv (fun s ↦ deriv (fun y ↦ φ y s) x) t =
        deriv (fun y ↦ deriv (φ y) t) x := by
      have hev1 : (fun s ↦ deriv (fun y ↦ φ y s) x) =ᶠ[𝓝 t] fun s ↦ Fx (x, s) := by
        filter_upwards [ht_open] with s hs
        exact hp_eq (x, s) hs.1
      have hev2 : (fun y ↦ deriv (φ y) t) =ᶠ[𝓝 x] fun y ↦ Ft (y, t) := by
        filter_upwards [hx_open] with y hy
        exact hφt_eq (y, t) hy.1
      rw [hev1.deriv_eq, hev2.deriv_eq,
        (hasDerivAt_const_snd (hFx_diff (x, t) hxt_mem)).deriv,
        (hasDerivAt_const_fst (hFt_diff (x, t) hxt_mem)).deriv]
      exact fderiv_fderiv_apply_comm ((hF_c4 (x, t) hxt_mem).of_le (by norm_num)) e1 e2
    exact ⟨hut, hux, huxx, huxxx, huxxt, hmt, hmx, hp_ne, hcomm⟩
  have hm_sol : IsMomentumDensitySolOn b u m S := by
    refine ⟨fun x t hxt ↦ ?_, fun x t hxt ↦ ?_⟩
    · obtain ⟨_, hux, huxx, _, _, _, _, _, _⟩ := hderivs x t hxt
      exact ⟨hux, huxx, (hclosure x t hxt).symm⟩
    · obtain ⟨_, hux, _, _, _, hmt, hmx, hp_ne, hcomm⟩ := hderivs x t hxt
      refine ⟨hmt, hmx, ?_⟩
      have hpt : DifferentiableAt ℝ (p x) t := by
        have hF := hφ x t hxt
        have hF1 : ContDiffAt ℝ 3 (fun q ↦ fderiv ℝ (Function.uncurry φ) q (1, 0)) (x, t) :=
          (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, t)
            (hF.fderiv_right (m := 3) (by norm_num))
        obtain ⟨U, hU_mem, hU_c4⟩ := hF.contDiffOn (m := 4) le_rfl (by simp)
        rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hxt_mem⟩
        have hV_c4 : ContDiffOn ℝ 4 (Function.uncurry φ) V := hU_c4.mono hVU
        let Fx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry φ) q (1, 0)
        have hev : p x =ᶠ[𝓝 t] fun s ↦ Fx (x, s) := by
          filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
            (hV_open.mem_nhds hxt_mem)] with s hs
          exact (hasDerivAt_const_fst
            (((hV_c4 (x, s) hs).contDiffAt (hV_open.mem_nhds hs)).differentiableAt
              (by norm_num))).deriv
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        exact ((hF1.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by norm_num))
      have hpx : DifferentiableAt ℝ (fun y ↦ p y t) x := by
        obtain ⟨U, hU_mem, hU_c4⟩ := (hφ x t hxt).contDiffOn (m := 4) le_rfl (by simp)
        rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hxt_mem⟩
        have hV_c4 : ContDiffOn ℝ 4 (Function.uncurry φ) V := hU_c4.mono hVU
        let Fx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry φ) q (1, 0)
        have hev : (fun y ↦ p y t) =ᶠ[𝓝 x] fun y ↦ Fx (y, t) := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
            (hV_open.mem_nhds hxt_mem)] with y hy
          exact (hasDerivAt_const_fst
            (((hV_c4 (y, t) hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt
              (by norm_num))).deriv
        have hFx_c3 : ContDiffAt ℝ 3 Fx (x, t) :=
          (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, t)
            ((hφ x t hxt).fderiv_right (m := 3) (by norm_num))
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        exact ((hFx_c3.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by norm_num))
      have hcons := conservation_law_of_potential φ x t hp_ne hcomm
      rw [momentumEquationResidual_rpow_eq b u p x t (hp_pos x t hxt) hpt hpx hux]
      dsimp only [p, u] at hcons
      rw [hcons, mul_zero]
  have hsm_sol : IsMomentumDensitySolOn b u (spacetimeMomentum u) S := by
    refine ⟨fun x t hxt ↦ ?_, fun x t hxt ↦ ?_⟩
    · obtain ⟨_, hux, huxx, _, _, _, _, _, _⟩ := hderivs x t hxt
      exact ⟨hux, huxx, rfl⟩
    · obtain ⟨_, _, _, _, _, hmt, hmx, _, _⟩ := hderivs x t hxt
      have hx_open : ∀ᶠ y in 𝓝 x, (y, t) ∈ S :=
        (continuousAt_id.prodMk continuousAt_const).eventually (hS.mem_nhds hxt)
      have ht_open : ∀ᶠ s in 𝓝 t, (x, s) ∈ S :=
        (continuousAt_const.prodMk continuousAt_id).eventually (hS.mem_nhds hxt)
      have hev_x : (fun y ↦ spacetimeMomentum u y t) =ᶠ[𝓝 x] fun y ↦ m y t := by
        filter_upwards [hx_open] with y hy
        exact hclosure y t hy
      have hev_t : spacetimeMomentum u x =ᶠ[𝓝 t] m x := by
        filter_upwards [ht_open] with s hs
        exact hclosure x s hs
      refine ⟨hmt.congr_of_eventuallyEq hev_t, hmx.congr_of_eventuallyEq hev_x, ?_⟩
      rw [momentumEquationResidual_def, hev_t.deriv_eq, hev_x.deriv_eq, hclosure x t hxt]
      exact (hm_sol.2 x t hxt).2.2
  have hb_sol : IsBFamilySolOn b u S :=
    (isMomentumDensitySolOn_iff_isBFamilySolOn b u S
      (fun x t hxt ↦ (hderivs x t hxt).1)
      (fun x t hxt ↦ (hderivs x t hxt).2.2.2.2.1)
      (fun x t hxt ↦ (hderivs x t hxt).2.1)
      (fun x t hxt ↦ (hderivs x t hxt).2.2.1)
      (fun x t hxt ↦ (hderivs x t hxt).2.2.2.1)).mp hsm_sol
  refine ⟨hm_sol, hb_sol, fun hb x t hxt ↦ ?_⟩
  have hel := bFamilyEulerLagrange_eq_zero_iff hb φ x t (hφ x t hxt) (hp_pos x t hxt)
  dsimp only at hel
  rw [hel]
  have hx_open : ∀ᶠ y in 𝓝 x, (y, t) ∈ S :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hS.mem_nhds hxt)
  have hev : (fun y ↦ momentumDensity (fun z ↦ -deriv (φ z) t / deriv (fun w ↦ φ w t) z) y -
      (deriv (fun z ↦ φ z t) y) ^ b) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hx_open] with y hy
    change spacetimeMomentum (fun z s ↦ -deriv (φ z) s / deriv (fun w ↦ φ w s) z) y t -
        (deriv (fun z ↦ φ z t) y) ^ b = 0
    rw [hclosure y t hy, sub_self]
  rw [hev.deriv_eq, deriv_const]

/-- Global non-vacuity witness for `isBFamilySolOn_of_potential`: for $\varphi(x, t) = x - t$, we
have $p = \varphi_x = 1$, $u = -\varphi_t / \varphi_x = 1$, $u - u_{xx} = p^b$, and both the
$b$-family PDE and Euler–Lagrange equation hold on $\mathbb{R}^2$. -/
theorem potential_unit_linear_solves_bFamily (b : ℝ) :
    let φ : ℝ → ℝ → ℝ := fun y s ↦ y - s
    let p : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ φ z s) y
    let u : ℝ → ℝ → ℝ := fun y s ↦ -deriv (φ y) s / p y s
    IsMomentumDensitySolOn b u (fun y s ↦ (p y s) ^ b) Set.univ ∧
      IsBFamilySolOn b u Set.univ ∧
      (b ≠ 1 → ∀ x t : ℝ, bFamilyEulerLagrange b φ x t = 0) := by
  intro φ p u
  have hφ : ContDiff ℝ 4 (Function.uncurry φ) :=
    contDiff_fst.sub contDiff_snd
  have hp_eq : ∀ y s : ℝ, deriv (fun z ↦ φ z s) y = 1 := fun y s ↦
    ((hasDerivAt_id' y).sub_const s).deriv
  have hφt_eq : ∀ y s : ℝ, deriv (φ y) s = -1 := fun y s ↦ by
    refine ((hasDerivAt_const s y).sub (hasDerivAt_id' s)).congr_deriv (by ring) |>.deriv
  have hm_eq : ∀ x t : ℝ,
      spacetimeMomentum (fun y s ↦ -deriv (φ y) s / deriv (fun z ↦ φ z s) y) x t =
        (deriv (fun z ↦ φ z t) x) ^ b := fun x t ↦ by
    have hu_fn : ∀ s : ℝ, (fun y ↦ -deriv (φ y) s / deriv (fun z ↦ φ z s) y) = fun _ ↦ 1 :=
      fun s ↦ funext fun y ↦ by rw [hφt_eq y s, hp_eq y s]; ring
    have hu_pt : -deriv (φ x) t / deriv (fun z ↦ φ z t) x = 1 := congrFun (hu_fn t) x
    rw [spacetimeMomentum_def]
    rw [hu_fn t, hu_pt, deriv_const', deriv_const, sub_zero, hp_eq x t, Real.one_rpow]
  have res := isBFamilySolOn_of_potential b φ Set.univ isOpen_univ
    (fun x t _ ↦ hφ.contDiffAt)
    (fun x t _ ↦ by rw [hp_eq x t]; norm_num)
    (fun x t _ ↦ hm_eq x t)
  exact ⟨res.1, res.2.1, fun hb x t ↦ res.2.2 hb x t (Set.mem_univ _)⟩

end Papers.arxiv_2201_00265

end
