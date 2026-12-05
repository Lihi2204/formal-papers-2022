module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hard-Sphere Poisson–Nernst–Planck Model: Definitions and Algebraic Structure

Core mathematical definitions and foundational algebraic identities for the one-dimensional
steady-state Poisson–Nernst–Planck (PNP) model with a local hard-sphere excess chemical potential
and piecewise constant permanent charge profile, following Weishi Liu and Hamid Mofidi
(`arXiv:2203.09113v1`, Section 2).

## Main declarations

* `Papers.arxiv_2203_09113.muHS`: dimensionless local hard-sphere chemical potential
  $\mu_k^{\mathrm{HS}} / (k_B T)$ for two mobile ion species.
* `Papers.arxiv_2203_09113.f1Gen`, `f2Gen`, `g1Gen`, `g2Gen`, `f1`, `f2`, `g1`, `g2`:
  hard-sphere drift and diffusion coefficients in general $(d_1, d_2)$ and rescaled
  $(d, \lambda d)$ forms, together with the exact matrix-inversion derivation
  (`det_hsSystemMatrix`, `pnp_system_equiv_fg`) and strict positivity
  `z1_f1Gen_add_z2_f2Gen_pos` / `z1_f1_add_z2_f2_pos`.
* `Papers.arxiv_2203_09113.permCharge`, `currentI`, `totalFluxT`, `weightedFlux`, `sigmaVal`,
  `channelH`, `Z0Val`, `wFunc`: piecewise constant permanent charge profile and standard model
  abbreviations.
* `Papers.arxiv_2203_09113.stateVec`, `slowManifold`, `boundarySet`, `limitingFastField`,
  `fastZeroOrderField`, `fastFirstOrderField`: seven-dimensional phase space, slow manifold
  $\mathscr{Z}$, boundary manifolds $B_j$, and limiting fast vector fields.
* `Papers.arxiv_2203_09113.psi1Full`, `psi2Full`, `energyFull`, `H10`–`H60`, `H11`–`H51`:
  exact full-$d$, zeroth-order, and first-order first integrals of the limiting fast systems.

## Source correspondence

* Source: `arXiv:2203.09113v1`, `main.tex`,
  Section 2:
  * `\eqref{hsphere}`: `muHS`
  * `\eqref{hsphere2}`: `hasDerivAt_muHS_c1`, `hasDerivAt_muHS_c2`
  * `\eqref{PNP2}`, `\eqref{fg2}`: `f1Gen`, `f2Gen`, `g1Gen`, `g2Gen`, `f1`, `f2`, `g1`, `g2`,
    `det_hsSystemMatrix`, `pnp_system_equiv_fg`
  * `\eqref{Q}`: `permCharge`
  * `\eqref{Abbrev}`: `currentI`, `totalFluxT`, `weightedFlux`, `sigmaVal`, `channelH`, `Z0Val`,
    `wFunc`
  * `\eqref{Sloweps1}`, `\eqref{feps02}`, `\eqref{fzero02}`, `\eqref{0th12}`, `\eqref{1st12}`:
    `slowManifold`, `boundarySet`, `limitingFastField`, `fastZeroOrderField`, `fastFirstOrderField`
  * , : `H10`–`H60`, `H11`–`H51`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09113

open MeasureTheory

/-! ### Hard-sphere excess chemical potential and coefficient functions -/

/-- Dimensionless local hard-sphere excess chemical potential
$\mu_k^{\mathrm{HS}} / (k_B T) = -\ln(1 - d_1 c_1 - d_2 c_2)
+ d_k (c_1 + c_2) / (1 - d_1 c_1 - d_2 c_2)$ for two ion species. -/
noncomputable def muHS (d₁ d₂ d_k c₁ c₂ : ℝ) : ℝ :=
  -Real.log (1 - d₁ * c₁ - d₂ * c₂) + d_k * (c₁ + c₂) / (1 - d₁ * c₁ - d₂ * c₂)

/-- Definitional equation for `muHS`. -/
lemma muHS_def (d₁ d₂ d_k c₁ c₂ : ℝ) :
    muHS d₁ d₂ d_k c₁ c₂ =
      -Real.log (1 - d₁ * c₁ - d₂ * c₂) + d_k * (c₁ + c₂) / (1 - d₁ * c₁ - d₂ * c₂) := by
  rfl

/-- Partial derivative of `muHS d₁ d₂ d₁ · c₂` with respect to $c_1$. -/
theorem hasDerivAt_muHS_c1 {d₁ d₂ c₁ c₂ : ℝ} (hD : 1 - d₁ * c₁ - d₂ * c₂ ≠ 0) :
    HasDerivAt (fun x ↦ muHS d₁ d₂ d₁ x c₂)
      (d₁ * (2 + d₁ * (c₂ - c₁) - 2 * d₂ * c₂) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2) c₁ := by
  simp only [muHS_def]
  have h1 : HasDerivAt (fun x ↦ 1 - d₁ * x - d₂ * c₂) (-d₁) c₁ := by
    have hmul : HasDerivAt (fun x ↦ d₁ * x) d₁ c₁ := by
      simpa using (hasDerivAt_id c₁).const_mul d₁
    simpa using ((hasDerivAt_const c₁ (1 : ℝ)).fun_sub hmul).sub_const (d₂ * c₂)
  have hlog : HasDerivAt (fun x ↦ -Real.log (1 - d₁ * x - d₂ * c₂))
      (-(-d₁ / (1 - d₁ * c₁ - d₂ * c₂))) c₁ :=
    (h1.log hD).fun_neg
  have hnum : HasDerivAt (fun x ↦ d₁ * (x + c₂)) d₁ c₁ := by
    simpa using ((hasDerivAt_id c₁).add_const c₂).const_mul d₁
  have hdiv := hnum.fun_div h1 hD
  have hsum := hlog.fun_add hdiv
  convert hsum using 1
  field_simp [hD]
  ring

/-- Partial derivative of `muHS d₁ d₂ d₁ c₁ ·` with respect to $c_2$. -/
theorem hasDerivAt_muHS_c2 {d₁ d₂ c₁ c₂ : ℝ} (hD : 1 - d₁ * c₁ - d₂ * c₂ ≠ 0) :
    HasDerivAt (fun y ↦ muHS d₁ d₂ d₁ c₁ y)
      ((d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2) c₂ := by
  simp only [muHS_def]
  have h1 : HasDerivAt (fun y ↦ 1 - d₁ * c₁ - d₂ * y) (-d₂) c₂ := by
    have hmul : HasDerivAt (fun y ↦ d₂ * y) d₂ c₂ := by
      simpa using (hasDerivAt_id c₂).const_mul d₂
    simpa using (hasDerivAt_const c₂ (1 - d₁ * c₁)).fun_sub hmul
  have hlog : HasDerivAt (fun y ↦ -Real.log (1 - d₁ * c₁ - d₂ * y))
      (-(-d₂ / (1 - d₁ * c₁ - d₂ * c₂))) c₂ :=
    (h1.log hD).fun_neg
  have hnum : HasDerivAt (fun y ↦ d₁ * (c₁ + y)) d₁ c₂ := by
    simpa using ((hasDerivAt_id c₂).const_add c₁).const_mul d₁
  have hdiv := hnum.fun_div h1 hD
  have hsum := hlog.fun_add hdiv
  convert hsum using 1
  field_simp [hD]
  ring

/-- Drift coefficient $f_1(c_1, c_2; d_1, d_2)$ in the local hard-sphere PNP ODE system. -/
def f1Gen (z₁ z₂ d₁ d₂ c₁ c₂ : ℝ) : ℝ :=
  z₁ * c₁ - (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₁ -
    z₁ * (d₁ - d₂) * c₁ ^ 2

/-- Drift coefficient $f_2(c_1, c_2; d_1, d_2)$ in the local hard-sphere PNP ODE system. -/
def f2Gen (z₁ z₂ d₁ d₂ c₁ c₂ : ℝ) : ℝ :=
  z₂ * c₂ - (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₂ +
    z₂ * (d₁ - d₂) * c₂ ^ 2

/-- Flux coefficient $g_1(c_1, c_2, J_1, J_2; d_1, d_2)$ in the local hard-sphere PNP ODE system. -/
def g1Gen (d₁ d₂ c₁ c₂ J₁ J₂ : ℝ) : ℝ :=
  ((1 - d₁ * c₁) ^ 2 + d₂ ^ 2 * c₁ * c₂) * J₁ -
    c₁ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * J₂

/-- Flux coefficient $g_2(c_1, c_2, J_1, J_2; d_1, d_2)$ in the local hard-sphere PNP ODE system. -/
def g2Gen (d₁ d₂ c₁ c₂ J₁ J₂ : ℝ) : ℝ :=
  ((1 - d₂ * c₂) ^ 2 + d₁ ^ 2 * c₁ * c₂) * J₂ -
    c₂ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * J₁

/-- Definitional equation for `f1Gen`. -/
lemma f1Gen_def (z₁ z₂ d₁ d₂ c₁ c₂ : ℝ) :
    f1Gen z₁ z₂ d₁ d₂ c₁ c₂ =
      z₁ * c₁ - (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₁ -
        z₁ * (d₁ - d₂) * c₁ ^ 2 := by
  rfl

/-- Definitional equation for `f2Gen`. -/
lemma f2Gen_def (z₁ z₂ d₁ d₂ c₁ c₂ : ℝ) :
    f2Gen z₁ z₂ d₁ d₂ c₁ c₂ =
      z₂ * c₂ - (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₂ +
        z₂ * (d₁ - d₂) * c₂ ^ 2 := by
  rfl

/-- Definitional equation for `g1Gen`. -/
lemma g1Gen_def (d₁ d₂ c₁ c₂ J₁ J₂ : ℝ) :
    g1Gen d₁ d₂ c₁ c₂ J₁ J₂ =
      ((1 - d₁ * c₁) ^ 2 + d₂ ^ 2 * c₁ * c₂) * J₁ -
        c₁ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * J₂ := by
  rfl

/-- Definitional equation for `g2Gen`. -/
lemma g2Gen_def (d₁ d₂ c₁ c₂ J₁ J₂ : ℝ) :
    g2Gen d₁ d₂ c₁ c₂ J₁ J₂ =
      ((1 - d₂ * c₂) ^ 2 + d₁ ^ 2 * c₁ * c₂) * J₂ -
        c₂ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * J₁ := by
  rfl

/-- Rescaled drift coefficient $f_1(c_1, c_2, d)$ with $d_1 = d$ and $d_2 = \lambda d$. -/
def f1 (z₁ z₂ lam c₁ c₂ d : ℝ) : ℝ :=
  z₁ * c₁ - (2 * z₁ * c₁ + (1 + lam) * z₂ * c₂) * c₁ * d +
    (c₁ + lam ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₁ * d ^ 2

/-- Rescaled drift coefficient $f_2(c_1, c_2, d)$ with $d_1 = d$ and $d_2 = \lambda d$. -/
def f2 (z₁ z₂ lam c₁ c₂ d : ℝ) : ℝ :=
  z₂ * c₂ - (2 * lam * z₂ * c₂ + (1 + lam) * z₁ * c₁) * c₂ * d +
    (c₁ + lam ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₂ * d ^ 2

/-- Rescaled flux coefficient $g_1(c_1, c_2, J_1, J_2, d)$ with $d_1 = d$ and $d_2 = \lambda d$. -/
def g1 (lam c₁ c₂ J₁ J₂ d : ℝ) : ℝ :=
  J₁ - (2 * J₁ + (1 + lam) * J₂) * c₁ * d +
    (c₁ + lam ^ 2 * c₂) * (J₁ + J₂) * c₁ * d ^ 2

/-- Rescaled flux coefficient $g_2(c_1, c_2, J_1, J_2, d)$ with $d_1 = d$ and $d_2 = \lambda d$. -/
def g2 (lam c₁ c₂ J₁ J₂ d : ℝ) : ℝ :=
  J₂ - (2 * lam * J₂ + (1 + lam) * J₁) * c₂ * d +
    (c₁ + lam ^ 2 * c₂) * (J₁ + J₂) * c₂ * d ^ 2

/-- Definitional equation for `f1`. -/
lemma f1_def (z₁ z₂ lam c₁ c₂ d : ℝ) :
    f1 z₁ z₂ lam c₁ c₂ d =
      z₁ * c₁ - (2 * z₁ * c₁ + (1 + lam) * z₂ * c₂) * c₁ * d +
        (c₁ + lam ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₁ * d ^ 2 := by
  rfl

/-- Definitional equation for `f2`. -/
lemma f2_def (z₁ z₂ lam c₁ c₂ d : ℝ) :
    f2 z₁ z₂ lam c₁ c₂ d =
      z₂ * c₂ - (2 * lam * z₂ * c₂ + (1 + lam) * z₁ * c₁) * c₂ * d +
        (c₁ + lam ^ 2 * c₂) * (z₁ * c₁ + z₂ * c₂) * c₂ * d ^ 2 := by
  rfl

/-- Definitional equation for `g1`. -/
lemma g1_def (lam c₁ c₂ J₁ J₂ d : ℝ) :
    g1 lam c₁ c₂ J₁ J₂ d =
      J₁ - (2 * J₁ + (1 + lam) * J₂) * c₁ * d +
        (c₁ + lam ^ 2 * c₂) * (J₁ + J₂) * c₁ * d ^ 2 := by
  rfl

/-- Definitional equation for `g2`. -/
lemma g2_def (lam c₁ c₂ J₁ J₂ d : ℝ) :
    g2 lam c₁ c₂ J₁ J₂ d =
      J₂ - (2 * lam * J₂ + (1 + lam) * J₁) * c₂ * d +
        (c₁ + lam ^ 2 * c₂) * (J₁ + J₂) * c₂ * d ^ 2 := by
  rfl

/-- Agreement of `f1` with `f1Gen` under $d_1 = d, d_2 = \lambda d$. -/
lemma f1_eq_f1Gen (z₁ z₂ lam c₁ c₂ d : ℝ) :
    f1 z₁ z₂ lam c₁ c₂ d = f1Gen z₁ z₂ d (lam * d) c₁ c₂ := by
  unfold f1 f1Gen
  ring

/-- Agreement of `f2` with `f2Gen` under $d_1 = d, d_2 = \lambda d$. -/
lemma f2_eq_f2Gen (z₁ z₂ lam c₁ c₂ d : ℝ) :
    f2 z₁ z₂ lam c₁ c₂ d = f2Gen z₁ z₂ d (lam * d) c₁ c₂ := by
  unfold f2 f2Gen
  ring

/-- Agreement of `g1` with `g1Gen` under $d_1 = d, d_2 = \lambda d$. -/
lemma g1_eq_g1Gen (lam c₁ c₂ J₁ J₂ d : ℝ) :
    g1 lam c₁ c₂ J₁ J₂ d = g1Gen d (lam * d) c₁ c₂ J₁ J₂ := by
  unfold g1 g1Gen
  ring

/-- Agreement of `g2` with `g2Gen` under $d_1 = d, d_2 = \lambda d$. -/
lemma g2_eq_g2Gen (lam c₁ c₂ J₁ J₂ d : ℝ) :
    g2 lam c₁ c₂ J₁ J₂ d = g2Gen d (lam * d) c₁ c₂ J₁ J₂ := by
  unfold g2 g2Gen
  ring

/-- At $d = 0$, $f_1$ reduces to $z_1 c_1$. -/
@[simp] lemma f1_zero (z₁ z₂ lam c₁ c₂ : ℝ) : f1 z₁ z₂ lam c₁ c₂ 0 = z₁ * c₁ := by
  simp [f1]

/-- At $d = 0$, $f_2$ reduces to $z_2 c_2$. -/
@[simp] lemma f2_zero (z₁ z₂ lam c₁ c₂ : ℝ) : f2 z₁ z₂ lam c₁ c₂ 0 = z₂ * c₂ := by
  simp [f2]

/-- At $d = 0$, $g_1$ reduces to $J_1$. -/
@[simp] lemma g1_zero (lam c₁ c₂ J₁ J₂ : ℝ) : g1 lam c₁ c₂ J₁ J₂ 0 = J₁ := by
  simp [g1]

/-- At $d = 0$, $g_2$ reduces to $J_2$. -/
@[simp] lemma g2_zero (lam c₁ c₂ J₁ J₂ : ℝ) : g2 lam c₁ c₂ J₁ J₂ 0 = J₂ := by
  simp [g2]

/-- The $2 \times 2$ Jacobian matrix multiplying $(dc_1/dx, dc_2/dx)^T$ when substituting the
local hard-sphere chemical potential derivatives into the dimensionless Nernst–Planck equations. -/
noncomputable def hsSystemMatrix (d₁ d₂ c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let D := 1 - d₁ * c₁ - d₂ * c₂
    match i, j with
    | 0, 0 => 1 + c₁ * (d₁ * (2 + d₁ * (c₂ - c₁) - 2 * d₂ * c₂) / D ^ 2)
    | 0, 1 => c₁ * ((d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) / D ^ 2)
    | 1, 0 => c₂ * ((d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) / D ^ 2)
    | 1, 1 => 1 + c₂ * (d₂ * (2 + d₂ * (c₁ - c₂) - 2 * d₁ * c₁) / D ^ 2)

/-- The determinant of `hsSystemMatrix` equals $(1 - d_1 c_1 - d_2 c_2)^{-2}$. -/
theorem det_hsSystemMatrix {d₁ d₂ c₁ c₂ : ℝ} (hD : 1 - d₁ * c₁ - d₂ * c₂ ≠ 0) :
    (hsSystemMatrix d₁ d₂ c₁ c₂).det = (1 - d₁ * c₁ - d₂ * c₂)⁻¹ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [hsSystemMatrix, Matrix.of_apply]
  set D := 1 - d₁ * c₁ - d₂ * c₂ with hD_def
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  field_simp [hD, hD2]
  rw [hD_def]
  ring

/-- Exact equivalence between the dimensionless hard-sphere Nernst–Planck linear system for
$(c_1', c_2')$ and the explicit solved form using $f_1, f_2, g_1, g_2$. -/
theorem pnp_system_equiv_fg {z₁ z₂ d₁ d₂ c₁ c₂ J₁ J₂ hval φ' dc₁ dc₂ : ℝ}
    (hD : 1 - d₁ * c₁ - d₂ * c₂ ≠ 0) (hh : hval ≠ 0) :
    (hval * dc₁ + z₁ * hval * c₁ * φ' +
      hval * c₁ * (d₁ * (2 + d₁ * (c₂ - c₁) - 2 * d₂ * c₂) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2 * dc₁ +
        (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2 * dc₂) = -J₁ ∧
     hval * dc₂ + z₂ * hval * c₂ * φ' +
      hval * c₂ * ((d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2 * dc₁ +
        d₂ * (2 + d₂ * (c₁ - c₂) - 2 * d₁ * c₁) / (1 - d₁ * c₁ - d₂ * c₂) ^ 2 * dc₂) = -J₂) ↔
    (dc₁ = -f1Gen z₁ z₂ d₁ d₂ c₁ c₂ * φ' - hval⁻¹ * g1Gen d₁ d₂ c₁ c₂ J₁ J₂ ∧
     dc₂ = -f2Gen z₁ z₂ d₁ d₂ c₁ c₂ * φ' - hval⁻¹ * g2Gen d₁ d₂ c₁ c₂ J₁ J₂) := by
  set D := 1 - d₁ * c₁ - d₂ * c₂ with hD_def
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : ((1 - d₂ * c₂) ^ 2 + d₁ ^ 2 * c₁ * c₂) * dc₁ +
        c₁ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * dc₂ =
        -D ^ 2 * (z₁ * c₁ * φ' + hval⁻¹ * J₁) := by
      have h1' : hval * (D ^ 2 * dc₁ + z₁ * c₁ * D ^ 2 * φ' +
          c₁ * (d₁ * (2 + d₁ * (c₂ - c₁) - 2 * d₂ * c₂) * dc₁ +
            (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * dc₂)) = -J₁ * D ^ 2 := by
        have := congrArg (· * D ^ 2) h1
        field_simp [hD] at this ⊢
        linarith
      apply mul_left_cancel₀ hh
      have : hval * (-D ^ 2 * (z₁ * c₁ * φ' + hval⁻¹ * J₁)) =
          -hval * D ^ 2 * z₁ * c₁ * φ' - J₁ * D ^ 2 := by
        field_simp [hh]
        ring
      rw [this]
      rw [hD_def] at h1' ⊢
      linear_combination h1'
    have e2 : c₂ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * dc₁ +
        ((1 - d₁ * c₁) ^ 2 + d₂ ^ 2 * c₁ * c₂) * dc₂ =
        -D ^ 2 * (z₂ * c₂ * φ' + hval⁻¹ * J₂) := by
      have h2' : hval * (D ^ 2 * dc₂ + z₂ * c₂ * D ^ 2 * φ' +
          c₂ * ((d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * dc₁ +
            d₂ * (2 + d₂ * (c₁ - c₂) - 2 * d₁ * c₁) * dc₂)) = -J₂ * D ^ 2 := by
        have := congrArg (· * D ^ 2) h2
        field_simp [hD] at this ⊢
        linarith
      apply mul_left_cancel₀ hh
      have : hval * (-D ^ 2 * (z₂ * c₂ * φ' + hval⁻¹ * J₂)) =
          -hval * D ^ 2 * z₂ * c₂ * φ' - J₂ * D ^ 2 := by
        field_simp [hh]
        ring
      rw [this]
      rw [hD_def] at h2' ⊢
      linear_combination h2'
    constructor
    · apply mul_left_cancel₀ hD2
      unfold f1Gen g1Gen
      linear_combination ((1 - d₁ * c₁) ^ 2 + d₂ ^ 2 * c₁ * c₂) * e1 -
        c₁ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * e2
    · apply mul_left_cancel₀ hD2
      unfold f2Gen g2Gen
      linear_combination ((1 - d₂ * c₂) ^ 2 + d₁ ^ 2 * c₁ * c₂) * e2 -
        c₂ * (d₁ + d₂ - d₁ ^ 2 * c₁ - d₂ ^ 2 * c₂) * e1
  · rintro ⟨hc1, hc2⟩
    subst hc1 hc2
    unfold f1Gen f2Gen g1Gen g2Gen
    constructor
    · apply mul_right_cancel₀ hD2
      field_simp [hD2]
      rw [hD_def]
      field_simp [hh]
      ring
    · apply mul_right_cancel₀ hD2
      field_simp [hD2]
      rw [hD_def]
      field_simp [hh]
      ring

/-- Exact sum-of-squares factorization showing $z_1 f_1 + z_2 f_2 > 0$ on the physical hard-sphere
domain $c_1 > 0$, $c_2 > 0$, $1 - d_1 c_1 - d_2 c_2 \neq 0$, whenever $(z_1, z_2) \neq (0, 0)$. -/
theorem z1_f1Gen_add_z2_f2Gen_pos {z₁ z₂ d₁ d₂ c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD : 1 - d₁ * c₁ - d₂ * c₂ ≠ 0) (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    0 < z₁ * f1Gen z₁ z₂ d₁ d₂ c₁ c₂ + z₂ * f2Gen z₁ z₂ d₁ d₂ c₁ c₂ := by
  have hq : z₁ * f1Gen z₁ z₂ d₁ d₂ c₁ c₂ + z₂ * f2Gen z₁ z₂ d₁ d₂ c₁ c₂ =
      c₁ * (z₁ * (1 - d₁ * c₁) - z₂ * d₁ * c₂) ^ 2 +
      c₂ * (z₂ * (1 - d₂ * c₂) - z₁ * d₂ * c₁) ^ 2 := by
    unfold f1Gen f2Gen
    ring
  rw [hq]
  have h1 : 0 ≤ c₁ * (z₁ * (1 - d₁ * c₁) - z₂ * d₁ * c₂) ^ 2 := by positivity
  have h2 : 0 ≤ c₂ * (z₂ * (1 - d₂ * c₂) - z₁ * d₂ * c₁) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : c₁ * (z₁ * (1 - d₁ * c₁) - z₂ * d₁ * c₂) ^ 2 = 0 := by linarith
  have hz2 : c₂ * (z₂ * (1 - d₂ * c₂) - z₁ * d₂ * c₁) ^ 2 = 0 := by linarith
  have ha : z₁ * (1 - d₁ * c₁) - z₂ * d₁ * c₂ = 0 := by
    have := (mul_eq_zero.mp hz1).resolve_left hc₁.ne'
    exact sq_eq_zero_iff.mp this
  have hb : z₂ * (1 - d₂ * c₂) - z₁ * d₂ * c₁ = 0 := by
    have := (mul_eq_zero.mp hz2).resolve_left hc₂.ne'
    exact sq_eq_zero_iff.mp this
  have hdet1 : z₁ * (1 - d₁ * c₁ - d₂ * c₂) = 0 := by
    linear_combination (1 - d₂ * c₂) * ha + d₁ * c₂ * hb
  have hdet2 : z₂ * (1 - d₁ * c₁ - d₂ * c₂) = 0 := by
    linear_combination d₂ * c₁ * ha + (1 - d₁ * c₁) * hb
  rcases hz with h | h
  · exact h ((mul_eq_zero.mp hdet1).resolve_right hD)
  · exact h ((mul_eq_zero.mp hdet2).resolve_right hD)

/-- Strict positivity of $z_1 f_1 + z_2 f_2$ in the rescaled $(d, \lambda d)$ parameterization. -/
theorem z1_f1_add_z2_f2_pos {z₁ z₂ lam c₁ c₂ d : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hD : 1 - d * c₁ - lam * d * c₂ ≠ 0) (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    0 < z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d := by
  rw [f1_eq_f1Gen, f2_eq_f2Gen]
  exact z1_f1Gen_add_z2_f2Gen_pos hc₁ hc₂ hD hz

/-- On the electroneutral slow manifold $\mathscr{Z}_1$ ($z_1 c_1 + z_2 c_2 = 0$),
$z_1 f_1 + z_2 f_2$ simplifies identically to $z_1 (z_1 - z_2) c_1$ for all $d$. -/
theorem z1_f1_add_z2_f2_on_Z1 {z₁ z₂ lam c₁ d : ℝ} (hz₂ : z₂ ≠ 0) :
    z₁ * f1 z₁ z₂ lam c₁ (-(z₁ * c₁ / z₂)) d + z₂ * f2 z₁ z₂ lam c₁ (-(z₁ * c₁ / z₂)) d =
      z₁ * (z₁ - z₂) * c₁ := by
  unfold f1 f2
  field_simp [hz₂]
  ring

/-- Exact polynomial identity for $z_1 f_1 + z_2 f_2$ on the general slow manifold $\mathscr{Z}_2$
($z_1 c_1 + z_2 c_2 + Q = 0$). -/
theorem z1_f1_add_z2_f2_on_Z2 {z₁ z₂ lam Q c₁ d : ℝ} (hz₂ : z₂ ≠ 0) :
    z₁ * f1 z₁ z₂ lam c₁ (-(z₁ * c₁ + Q) / z₂) d +
      z₂ * f2 z₁ z₂ lam c₁ (-(z₁ * c₁ + Q) / z₂) d =
      (z₁ - z₂) * z₁ * c₁ - z₂ * Q +
        2 * ((1 - lam) * z₁ * c₁ - lam * Q) * Q * d +
        (c₁ - lam ^ 2 * (z₁ * c₁ + Q) / z₂) * Q ^ 2 * d ^ 2 := by
  unfold f1 f2
  field_simp [hz₂]
  ring

/-! ### Permanent charge profile and standard model abbreviations -/

/-- Piecewise constant permanent charge profile $Q(x)$ equal to $Q_2$ on $(a, b)$ and $0$
elsewhere. -/
noncomputable def permCharge (Q₂ a b x : ℝ) : ℝ :=
  if a < x ∧ x < b then Q₂ else 0

/-- Definitional equation for `permCharge`. -/
lemma permCharge_def (Q₂ a b x : ℝ) :
    permCharge Q₂ a b x = if a < x ∧ x < b then Q₂ else 0 := by
  rfl

/-- `permCharge` evaluates to $Q_2$ on $(a, b)$. -/
@[simp] lemma permCharge_of_mem {Q₂ a b x : ℝ} (hx : a < x ∧ x < b) :
    permCharge Q₂ a b x = Q₂ := by
  simp [permCharge, hx]

/-- `permCharge` vanishes on $(0, a)$ (in fact whenever $x \le a$). -/
lemma permCharge_of_le_left {Q₂ a b x : ℝ} (hx : x ≤ a) :
    permCharge Q₂ a b x = 0 := by
  simp [permCharge, not_lt.mpr hx]

/-- `permCharge` vanishes on $(b, 1)$ (in fact whenever $b \le x$). -/
lemma permCharge_of_ge_right {Q₂ a b x : ℝ} (hx : b ≤ x) :
    permCharge Q₂ a b x = 0 := by
  simp [permCharge, not_lt.mpr hx]

/-- Dimensionless electric current $I_k = z_1 J_{1k} + z_2 J_{2k}$. -/
def currentI (z₁ z₂ J₁ J₂ : ℝ) : ℝ := z₁ * J₁ + z₂ * J₂

/-- Total flux of matter $T_k = J_{1k} + J_{2k}$. -/
def totalFluxT (J₁ J₂ : ℝ) : ℝ := J₁ + J₂

/-- Diameter-weighted flux $\Lambda_k = J_{1k} + \lambda J_{2k}$. -/
def weightedFlux (lam J₁ J₂ : ℝ) : ℝ := J₁ + lam * J₂

/-- Conductance-like denominator $\sigma(c_{10}) = (z_1 - z_2) z_1 c_{10} - z_2 Q$. -/
def sigmaVal (z₁ z₂ Q c₁₀ : ℝ) : ℝ := (z₁ - z₂) * z₁ * c₁₀ - z₂ * Q

/-- Geometric resistance integral $H(x) = \int_0^x h(s)^{-1}\,ds$. -/
noncomputable def channelH (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (h s)⁻¹

/-- Integrating-factor coefficient $Z_0 = z_1 z_2 I_0 Q / \sigma$. -/
noncomputable def Z0Val (z₁ z₂ I₀ Q c₁₀ : ℝ) : ℝ :=
  z₁ * z₂ * I₀ * Q / sigmaVal z₁ z₂ Q c₁₀

/-- Auxiliary linear functional
$w(a, b) = a + \lambda b + \frac{\lambda z_1 - z_2}{z_1 - z_2}(a + b)$. -/
noncomputable def wFunc (z₁ z₂ lam a b : ℝ) : ℝ :=
  a + lam * b + (lam * z₁ - z₂) / (z₁ - z₂) * (a + b)

/-- Definitional equation for `currentI`. -/
@[simp] lemma currentI_apply (z₁ z₂ J₁ J₂ : ℝ) :
    currentI z₁ z₂ J₁ J₂ = z₁ * J₁ + z₂ * J₂ := by
  rfl

/-- Definitional equation for `totalFluxT`. -/
@[simp] lemma totalFluxT_apply (J₁ J₂ : ℝ) :
    totalFluxT J₁ J₂ = J₁ + J₂ := by
  rfl

/-- Definitional equation for `weightedFlux`. -/
@[simp] lemma weightedFlux_apply (lam J₁ J₂ : ℝ) :
    weightedFlux lam J₁ J₂ = J₁ + lam * J₂ := by
  rfl

/-- Definitional equation for `sigmaVal`. -/
@[simp] lemma sigmaVal_apply (z₁ z₂ Q c₁₀ : ℝ) :
    sigmaVal z₁ z₂ Q c₁₀ = (z₁ - z₂) * z₁ * c₁₀ - z₂ * Q := by
  rfl

/-- Definitional equation for `channelH`. -/
lemma channelH_def (h : ℝ → ℝ) (x : ℝ) :
    channelH h x = ∫ s in (0 : ℝ)..x, (h s)⁻¹ := by
  rfl

/-- At $x = 0$, the geometric resistance integral $H(0)$ vanishes. -/
@[simp] lemma channelH_zero (h : ℝ → ℝ) : channelH h 0 = 0 := by
  simp [channelH]

/-- Definitional equation for `Z0Val`. -/
@[simp] lemma Z0Val_apply (z₁ z₂ I₀ Q c₁₀ : ℝ) :
    Z0Val z₁ z₂ I₀ Q c₁₀ = z₁ * z₂ * I₀ * Q / sigmaVal z₁ z₂ Q c₁₀ := by
  rfl

/-- Definitional equation for `wFunc`. -/
@[simp] lemma wFunc_apply (z₁ z₂ lam a b : ℝ) :
    wFunc z₁ z₂ lam a b = a + lam * b + (lam * z₁ - z₂) / (z₁ - z₂) * (a + b) := by
  rfl

/-- Positivity of $\sigma$ when $z_1 > 0 > z_2$, $c_{10} > 0$,
and $c_{20} = -(z_1 c_{10} + Q)/z_2 > 0$. -/
lemma sigmaVal_pos {z₁ z₂ Q c₁₀ : ℝ} (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁₀)
    (hc₂ : 0 < -(z₁ * c₁₀ + Q) / z₂) : 0 < sigmaVal z₁ z₂ Q c₁₀ := by
  have hneg : 0 < -z₂ := neg_pos.mpr hz₂
  have h1 : 0 < z₁ * c₁₀ + Q := by
    have hmul : 0 < (-z₂) * (-(z₁ * c₁₀ + Q) / z₂) := mul_pos hneg hc₂
    have heq : (-z₂) * (-(z₁ * c₁₀ + Q) / z₂) = z₁ * c₁₀ + Q := by
      field_simp [hz₂.ne]
    linarith
  have h2 : sigmaVal z₁ z₂ Q c₁₀ = z₁ ^ 2 * c₁₀ + (-z₂) * (z₁ * c₁₀ + Q) := by
    simp only [sigmaVal_apply]; ring
  rw [h2]
  positivity

/-! ### Phase space $\mathbb{R}^7$, slow manifold $\mathscr{Z}$, boundary sets, and fast systems -/

/-- Convenience constructor for a state $(\phi, u, c_1, c_2, J_1, J_2, \tau) \in \mathbb{R}^7$. -/
def stateVec (φ u c₁ c₂ J₁ J₂ τ : ℝ) : Fin 7 → ℝ :=
  ![φ, u, c₁, c₂, J₁, J₂, τ]

@[simp] lemma stateVec_zero (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 0 = φ := by rfl
@[simp] lemma stateVec_one (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 1 = u := by rfl
@[simp] lemma stateVec_two (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 2 = c₁ := by rfl
@[simp] lemma stateVec_three (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 3 = c₂ := by rfl
@[simp] lemma stateVec_four (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 4 = J₁ := by rfl
@[simp] lemma stateVec_five (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 5 = J₂ := by rfl
@[simp] lemma stateVec_six (φ u c₁ c₂ J₁ J₂ τ : ℝ) :
    stateVec φ u c₁ c₂ J₁ J₂ τ 6 = τ := by rfl

/-- The five-dimensional slow manifold $\mathscr{Z} = \{u = 0, z_1 c_1 + z_2 c_2 + Q = 0\}$
in $\mathbb{R}^7$. -/
def slowManifold (z₁ z₂ Q : ℝ) : Set (Fin 7 → ℝ) :=
  {x | x 1 = 0 ∧ z₁ * x 2 + z₂ * x 3 + Q = 0}

/-- Membership characterization for `slowManifold`. -/
@[simp] lemma mem_slowManifold_iff {z₁ z₂ Q : ℝ} {x : Fin 7 → ℝ} :
    x ∈ slowManifold z₁ z₂ Q ↔ x 1 = 0 ∧ z₁ * x 2 + z₂ * x 3 + Q = 0 := by
  rfl

/-- Boundary / jump manifold $B_j = \{\phi = \phi^{[j]}, c_1 = c_1^{[j]}, c_2 = c_2^{[j]},
\tau = x_j\} \subset \mathbb{R}^7$ with arbitrary $u, J_1, J_2$. -/
def boundarySet (φ₀ c₁₀ c₂₀ τ₀ : ℝ) : Set (Fin 7 → ℝ) :=
  {x | x 0 = φ₀ ∧ x 2 = c₁₀ ∧ x 3 = c₂₀ ∧ x 6 = τ₀}

/-- Membership characterization for `boundarySet`. -/
@[simp] lemma mem_boundarySet_iff {φ₀ c₁₀ c₂₀ τ₀ : ℝ} {x : Fin 7 → ℝ} :
    x ∈ boundarySet φ₀ c₁₀ c₂₀ τ₀ ↔ x 0 = φ₀ ∧ x 2 = c₁₀ ∧ x 3 = c₂₀ ∧ x 6 = τ₀ := by
  rfl

/-- Limiting fast vector field ($\varepsilon = 0$) on $\mathbb{R}^7$ for constant permanent charge
$Q$ and hard-sphere parameter $d$ ($d_1 = d, d_2 = \lambda d$). -/
def limitingFastField (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  stateVec
    (x 1)
    (-z₁ * x 2 - z₂ * x 3 - Q)
    (-f1 z₁ z₂ lam (x 2) (x 3) d * x 1)
    (-f2 z₁ z₂ lam (x 2) (x 3) d * x 1)
    0
    0
    0

/-- Definitional equation for `limitingFastField`. -/
lemma limitingFastField_def (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x =
      stateVec (x 1) (-z₁ * x 2 - z₂ * x 3 - Q)
        (-f1 z₁ z₂ lam (x 2) (x 3) d * x 1) (-f2 z₁ z₂ lam (x 2) (x 3) d * x 1) 0 0 0 := by
  rfl

@[simp] lemma limitingFastField_zero (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 0 = x 1 := by rfl
@[simp] lemma limitingFastField_one (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 1 = -z₁ * x 2 - z₂ * x 3 - Q := by rfl
@[simp] lemma limitingFastField_two (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 2 = -f1 z₁ z₂ lam (x 2) (x 3) d * x 1 := by rfl
@[simp] lemma limitingFastField_three (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 3 = -f2 z₁ z₂ lam (x 2) (x 3) d * x 1 := by rfl
@[simp] lemma limitingFastField_four (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 4 = 0 := by rfl
@[simp] lemma limitingFastField_five (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 5 = 0 := by rfl
@[simp] lemma limitingFastField_six (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x 6 = 0 := by rfl

/-- The equilibrium set of `limitingFastField` is precisely the slow manifold $\mathscr{Z}$. -/
theorem limitingFastField_eq_zero_iff (z₁ z₂ lam Q d : ℝ) (x : Fin 7 → ℝ) :
    limitingFastField z₁ z₂ lam Q d x = 0 ↔ x ∈ slowManifold z₁ z₂ Q := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [limitingFastField_zero, limitingFastField_one, Pi.zero_apply] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨hu, hq⟩
    ext i
    fin_cases i <;> simp [hu]
    linarith

/-- Zeroth-order (in $d$) limiting fast vector field on $\mathbb{R}^7$. -/
def fastZeroOrderField (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  stateVec
    (x 1)
    (-z₁ * x 2 - z₂ * x 3 - Q)
    (-z₁ * x 2 * x 1)
    (-z₂ * x 3 * x 1)
    0
    0
    0

@[simp] lemma fastZeroOrderField_zero (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 0 = x 1 := by rfl
@[simp] lemma fastZeroOrderField_one (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 1 = -z₁ * x 2 - z₂ * x 3 - Q := by rfl
@[simp] lemma fastZeroOrderField_two (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 2 = -z₁ * x 2 * x 1 := by rfl
@[simp] lemma fastZeroOrderField_three (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 3 = -z₂ * x 3 * x 1 := by rfl
@[simp] lemma fastZeroOrderField_four (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 4 = 0 := by rfl
@[simp] lemma fastZeroOrderField_five (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 5 = 0 := by rfl
@[simp] lemma fastZeroOrderField_six (z₁ z₂ Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x 6 = 0 := by rfl

/-- `fastZeroOrderField` agrees with `limitingFastField` at $d = 0$. -/
lemma fastZeroOrderField_eq_limitingFastField_zero (z₁ z₂ lam Q : ℝ) (x : Fin 7 → ℝ) :
    fastZeroOrderField z₁ z₂ Q x = limitingFastField z₁ z₂ lam Q 0 x := by
  ext i
  fin_cases i <;> simp

/-- First-order (in $d$) limiting fast vector field for $(\phi_1, u_1, c_{11}, c_{21}, J_{11},
J_{21}) \in \mathbb{R}^6$ coupled to a zeroth-order state $x_0 \in \mathbb{R}^7$. -/
def fastFirstOrderField (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x₁ 1,
    -z₁ * x₁ 2 - z₂ * x₁ 3,
    -z₁ * x₁ 2 * x₀ 1 - z₁ * x₀ 2 * x₁ 1 +
      (2 * z₁ * x₀ 2 + (1 + lam) * z₂ * x₀ 3) * x₀ 2 * x₀ 1,
    -z₂ * x₁ 3 * x₀ 1 - z₂ * x₀ 3 * x₁ 1 +
      ((1 + lam) * z₁ * x₀ 2 + 2 * lam * z₂ * x₀ 3) * x₀ 3 * x₀ 1,
    0,
    0]

/-- Definitional equation for `fastFirstOrderField`. -/
lemma fastFirstOrderField_def (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ =
      ![x₁ 1,
        -z₁ * x₁ 2 - z₂ * x₁ 3,
        -z₁ * x₁ 2 * x₀ 1 - z₁ * x₀ 2 * x₁ 1 +
          (2 * z₁ * x₀ 2 + (1 + lam) * z₂ * x₀ 3) * x₀ 2 * x₀ 1,
        -z₂ * x₁ 3 * x₀ 1 - z₂ * x₀ 3 * x₁ 1 +
          ((1 + lam) * z₁ * x₀ 2 + 2 * lam * z₂ * x₀ 3) * x₀ 3 * x₀ 1,
        0,
        0] := by
  rfl

@[simp] lemma fastFirstOrderField_zero (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 0 = x₁ 1 := by rfl
@[simp] lemma fastFirstOrderField_one (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 1 = -z₁ * x₁ 2 - z₂ * x₁ 3 := by rfl
@[simp] lemma fastFirstOrderField_two (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 2 =
      -z₁ * x₁ 2 * x₀ 1 - z₁ * x₀ 2 * x₁ 1 +
        (2 * z₁ * x₀ 2 + (1 + lam) * z₂ * x₀ 3) * x₀ 2 * x₀ 1 := by rfl
@[simp] lemma fastFirstOrderField_three (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 3 =
      -z₂ * x₁ 3 * x₀ 1 - z₂ * x₀ 3 * x₁ 1 +
        ((1 + lam) * z₁ * x₀ 2 + 2 * lam * z₂ * x₀ 3) * x₀ 3 * x₀ 1 := by rfl
@[simp] lemma fastFirstOrderField_four (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 4 = 0 := by rfl
@[simp] lemma fastFirstOrderField_five (z₁ z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    fastFirstOrderField z₁ z₂ lam x₀ x₁ 5 = 0 := by rfl

/-! ### Exact full-$d$, zeroth-order, and first-order first integrals -/

/-- Exact full-$d$ electrochemical potential integral $\Psi_1$ for species $1$. -/
noncomputable def psi1Full (z₁ lam d φ c₁ c₂ : ℝ) : ℝ :=
  z₁ * φ + Real.log c₁ + muHS d (lam * d) d c₁ c₂

/-- Exact full-$d$ electrochemical potential integral $\Psi_2$ for species $2$. -/
noncomputable def psi2Full (z₂ lam d φ c₁ c₂ : ℝ) : ℝ :=
  z₂ * φ + Real.log c₂ + muHS d (lam * d) (lam * d) c₁ c₂

/-- Exact full-$d$ mechanical energy integral $\mathcal{H}_E$ of the limiting fast system. -/
noncomputable def energyFull (lam Q d φ u c₁ c₂ : ℝ) : ℝ :=
  (c₁ + c₂) / (1 - d * c₁ - lam * d * c₂) - u ^ 2 / 2 - Q * φ

/-- Definitional equation for `psi1Full`. -/
lemma psi1Full_def (z₁ lam d φ c₁ c₂ : ℝ) :
    psi1Full z₁ lam d φ c₁ c₂ = z₁ * φ + Real.log c₁ + muHS d (lam * d) d c₁ c₂ := by
  rfl

/-- Definitional equation for `psi2Full`. -/
lemma psi2Full_def (z₂ lam d φ c₁ c₂ : ℝ) :
    psi2Full z₂ lam d φ c₁ c₂ = z₂ * φ + Real.log c₂ + muHS d (lam * d) (lam * d) c₁ c₂ := by
  rfl

/-- Definitional equation for `energyFull`. -/
lemma energyFull_def (lam Q d φ u c₁ c₂ : ℝ) :
    energyFull lam Q d φ u c₁ c₂ =
      (c₁ + c₂) / (1 - d * c₁ - lam * d * c₂) - u ^ 2 / 2 - Q * φ := by
  rfl

/-- Zeroth-order first integral $\mathcal{H}_{10} = e^{z_1 \phi_0} c_{10}$. -/
noncomputable def H10 (z₁ : ℝ) (x : Fin 7 → ℝ) : ℝ := Real.exp (z₁ * x 0) * x 2

/-- Zeroth-order first integral $\mathcal{H}_{20} = e^{z_2 \phi_0} c_{20}$. -/
noncomputable def H20 (z₂ : ℝ) (x : Fin 7 → ℝ) : ℝ := Real.exp (z₂ * x 0) * x 3

/-- Zeroth-order first integral $\mathcal{H}_{30} = J_{10}$. -/
def H30 (x : Fin 7 → ℝ) : ℝ := x 4

/-- Zeroth-order first integral $\mathcal{H}_{40} = J_{20}$. -/
def H40 (x : Fin 7 → ℝ) : ℝ := x 5

/-- Zeroth-order first integral
$\mathcal{H}_{50} = c_{10} + c_{20} - \frac{1}{2} u_0^2 - Q \phi_0$. -/
noncomputable def H50 (Q : ℝ) (x : Fin 7 → ℝ) : ℝ := x 2 + x 3 - x 1 ^ 2 / 2 - Q * x 0

/-- Zeroth-order first integral $\mathcal{H}_{60} = \tau$. -/
def H60 (x : Fin 7 → ℝ) : ℝ := x 6

/-- First-order first integral
$\mathcal{H}_{11} = z_1 \phi_1 + c_{11}/c_{10} + 2 c_{10} + (\lambda + 1) c_{20}$. -/
noncomputable def H11 (z₁ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) : ℝ :=
  z₁ * x₁ 0 + x₁ 2 / x₀ 2 + 2 * x₀ 2 + (lam + 1) * x₀ 3

/-- First-order first integral
$\mathcal{H}_{21} = z_2 \phi_1 + c_{21}/c_{20} + 2 \lambda c_{20} + (\lambda + 1) c_{10}$. -/
noncomputable def H21 (z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) : ℝ :=
  z₂ * x₁ 0 + x₁ 3 / x₀ 3 + 2 * lam * x₀ 3 + (lam + 1) * x₀ 2

/-- First-order first integral
$\mathcal{H}_{31} = u_0 u_1 - c_{11} - c_{21} - (\lambda + 1) c_{10} c_{20} - c_{10}^2
- \lambda c_{20}^2 + \phi_1 Q$. -/
def H31 (lam Q : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) : ℝ :=
  x₀ 1 * x₁ 1 - x₁ 2 - x₁ 3 - (lam + 1) * x₀ 2 * x₀ 3 - x₀ 2 ^ 2 - lam * x₀ 3 ^ 2 + x₁ 0 * Q

/-- First-order first integral $\mathcal{H}_{41} = J_{11}$. -/
def H41 (x₁ : Fin 6 → ℝ) : ℝ := x₁ 4

/-- First-order first integral $\mathcal{H}_{51} = J_{21}$. -/
def H51 (x₁ : Fin 6 → ℝ) : ℝ := x₁ 5

@[simp] lemma H10_apply (z₁ : ℝ) (x : Fin 7 → ℝ) :
    H10 z₁ x = Real.exp (z₁ * x 0) * x 2 := by rfl
@[simp] lemma H20_apply (z₂ : ℝ) (x : Fin 7 → ℝ) :
    H20 z₂ x = Real.exp (z₂ * x 0) * x 3 := by rfl
@[simp] lemma H30_apply (x : Fin 7 → ℝ) : H30 x = x 4 := by rfl
@[simp] lemma H40_apply (x : Fin 7 → ℝ) : H40 x = x 5 := by rfl
@[simp] lemma H50_apply (Q : ℝ) (x : Fin 7 → ℝ) :
    H50 Q x = x 2 + x 3 - x 1 ^ 2 / 2 - Q * x 0 := by rfl
@[simp] lemma H60_apply (x : Fin 7 → ℝ) : H60 x = x 6 := by rfl
@[simp] lemma H11_apply (z₁ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    H11 z₁ lam x₀ x₁ = z₁ * x₁ 0 + x₁ 2 / x₀ 2 + 2 * x₀ 2 + (lam + 1) * x₀ 3 := by rfl
@[simp] lemma H21_apply (z₂ lam : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    H21 z₂ lam x₀ x₁ = z₂ * x₁ 0 + x₁ 3 / x₀ 3 + 2 * lam * x₀ 3 + (lam + 1) * x₀ 2 := by rfl
@[simp] lemma H31_apply (lam Q : ℝ) (x₀ : Fin 7 → ℝ) (x₁ : Fin 6 → ℝ) :
    H31 lam Q x₀ x₁ = x₀ 1 * x₁ 1 - x₁ 2 - x₁ 3 - (lam + 1) * x₀ 2 * x₀ 3 -
      x₀ 2 ^ 2 - lam * x₀ 3 ^ 2 + x₁ 0 * Q := by rfl
@[simp] lemma H41_apply (x₁ : Fin 6 → ℝ) : H41 x₁ = x₁ 4 := by rfl
@[simp] lemma H51_apply (x₁ : Fin 6 → ℝ) : H51 x₁ = x₁ 5 := by rfl

end Papers.arxiv_2203_09113
