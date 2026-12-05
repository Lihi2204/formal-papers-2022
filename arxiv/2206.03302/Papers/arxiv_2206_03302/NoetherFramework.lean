module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.VectorField
public import Papers.arxiv_2206_03302.Defs
public import Papers.arxiv_2206_03302.FieldEquations
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

/-!
# General Noether and Lie Point-Symmetry Framework (`\label{Lie.0}`–`\label{Lie.6}`)

Formalizes Section 3 of `arXiv:2206.03302v1` on a real normed space `E`:
the dynamical vector field `A`, first and second prolongations
`X^{[1]}, X^{[2]}`, point-symmetry condition, Lie bracket
characterization `[X^{[1]}, A] = -Dξ(1, y') • A`, time-dependent Noether
condition, Noether integral, Noether's theorem, and
bridges to `TauCeti.lagrangianVariation`, `TauCeti.noetherCharge`, and
`TauCeti.energy_eq_of_eulerLagrange`.

## Formalization Notes

* `\label{Lie.4}`: prints `\partial_{\mathbf{y}}` instead of `\partial_{\dot{\mathbf{y}}}` for
  the velocity-derivative component `ω(t, y, y') ∂_{y'}` (corrected in `dynamicalVectorField`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Set Topology

/-! ### 1. Dynamical Vector Field and Jet Prolongations (`\label{Lie.0}`–`\label{Lie.4}`) -/

section GeneralNoether

variable {E : Type*}

/-- Dynamical vector field `A = ∂_t + y' ∂_y + ω(t, y, y') ∂_{y'}` on 1-jet space
`ℝ × (E × E)` corresponding to `y'' = ω(t, y, y')`. -/
def dynamicalVectorField (ω : ℝ → E × E → E) (t : ℝ) (x : E × E) : ℝ × (E × E) :=
  (1, x.2, ω t x)

@[simp]
lemma dynamicalVectorField_apply (ω : ℝ → E × E → E) (t : ℝ) (x : E × E) :
    dynamicalVectorField ω t x = (1, x.2, ω t x) := by
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a second-order trajectory `q` solving `q'' = ω(t, q, q')`, the directional derivative
along `dynamicalVectorField ω` gives the total time derivative. -/
theorem hasDerivAt_dynamicalVectorField_traj {ω : ℝ → E × E → E} {q v : ℝ → E}
    {F : ℝ × (E × E) → ℝ} {t : ℝ} (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (ω t (q t, v t)) t)
    (hF : DifferentiableAt ℝ F (t, q t, v t)) :
    HasDerivAt (fun s ↦ F (s, q s, v s))
      (fderiv ℝ F (t, q t, v t) (dynamicalVectorField ω t (q t, v t))) t := by
  have htraj : HasDerivAt (fun s : ℝ ↦ (s, q s, v s))
      (dynamicalVectorField ω t (q t, v t)) t := by
    rw [dynamicalVectorField_apply]
    exact (hasDerivAt_id t).prodMk (hq.prodMk hv)
  exact hF.hasFDerivAt.comp_hasDerivAt t htraj

/-- First prolongation velocity component `η̇ - ξ̇ • y'` of a point generator
`X = ξ(t, y) ∂_t + η(t, y) ∂_y`. -/
def noetherProlongationVel (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (t : ℝ) (x : E × E) : E :=
  fderiv ℝ η (t, x.1) (1, x.2) - (fderiv ℝ ξ (t, x.1) (1, x.2)) • x.2

lemma noetherProlongationVel_apply (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (t : ℝ) (x : E × E) :
    noetherProlongationVel ξ η t x =
      fderiv ℝ η (t, x.1) (1, x.2) - (fderiv ℝ ξ (t, x.1) (1, x.2)) • x.2 := by
  rfl

@[simp]
lemma noetherProlongationVel_zero_ξ (η : ℝ × E → E) (t : ℝ) (x : E × E) :
    noetherProlongationVel (0 : ℝ × E → ℝ) η t x = fderiv ℝ η (t, x.1) (1, x.2) := by
  simp [noetherProlongationVel_apply]

/-- First prolongation vector field `X^{[1]} = (ξ, η, η̇ - ξ̇ • y')` on 1-jet space
`ℝ × (E × E)`. -/
def firstProlongationVF (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (z : ℝ × (E × E)) :
    ℝ × (E × E) :=
  (ξ (z.1, z.2.1), η (z.1, z.2.1), noetherProlongationVel ξ η z.1 z.2)

@[simp]
lemma firstProlongationVF_apply (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (z : ℝ × (E × E)) :
    firstProlongationVF ξ η z =
      (ξ (z.1, z.2.1), η (z.1, z.2.1), noetherProlongationVel ξ η z.1 z.2) := by
  rfl

/-- Second prolongation acceleration component `η̈ - ẏ ξ̈ - 2 ω ξ̇` evaluated along
`y'' = ω(t, y, y')`. -/
def secondProlongationAcc (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (ω : ℝ → E × E → E)
    (t : ℝ) (x : E × E) : E :=
  (fderiv ℝ (fderiv ℝ η) (t, x.1) (1, x.2) (1, x.2) + fderiv ℝ η (t, x.1) (0, ω t x)) -
    (fderiv ℝ (fderiv ℝ ξ) (t, x.1) (1, x.2) (1, x.2) +
      fderiv ℝ ξ (t, x.1) (0, ω t x)) • x.2 -
    (2 * fderiv ℝ ξ (t, x.1) (1, x.2)) • ω t x

lemma secondProlongationAcc_apply (ξ : ℝ × E → ℝ) (η : ℝ × E → E) (ω : ℝ → E × E → E)
    (t : ℝ) (x : E × E) :
    secondProlongationAcc ξ η ω t x =
      (fderiv ℝ (fderiv ℝ η) (t, x.1) (1, x.2) (1, x.2) + fderiv ℝ η (t, x.1) (0, ω t x)) -
        (fderiv ℝ (fderiv ℝ ξ) (t, x.1) (1, x.2) (1, x.2) +
          fderiv ℝ ξ (t, x.1) (0, ω t x)) • x.2 -
        (2 * fderiv ℝ ξ (t, x.1) (1, x.2)) • ω t x := by
  rfl

/-- Point symmetry condition `X^{[2]}(y'' - ω(t, y, y')) = 0` evaluated at `y'' = ω(t, y, y')`. -/
def isPointSymmetry (ω : ℝ → E × E → E) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (t : ℝ) (x : E × E) : Prop :=
  secondProlongationAcc ξ η ω t x -
    fderiv ℝ (Function.uncurry ω) (t, x) (firstProlongationVF ξ η (t, x)) = 0

lemma isPointSymmetry_def (ω : ℝ → E × E → E) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (t : ℝ) (x : E × E) :
    isPointSymmetry ω ξ η t x ↔
      secondProlongationAcc ξ η ω t x -
        fderiv ℝ (Function.uncurry ω) (t, x) (firstProlongationVF ξ η (t, x)) = 0 := by
  rfl

lemma isPointSymmetry_iff (ω : ℝ → E × E → E) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (t : ℝ) (x : E × E) :
    isPointSymmetry ω ξ η t x ↔
      secondProlongationAcc ξ η ω t x =
        fderiv ℝ (Function.uncurry ω) (t, x) (firstProlongationVF ξ η (t, x)) := by
  rw [isPointSymmetry_def, sub_eq_zero]

private def jetBaseProj :
    (ℝ × (E × E)) →L[ℝ] (ℝ × E) :=
  (fst ℝ ℝ (E × E)).prod ((fst ℝ E E).comp (snd ℝ ℝ (E × E)))

private lemma hasFDerivAt_totalDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {t : ℝ} {x : E × E} (hf : ContDiffAt ℝ 2 f (t, x.1)) :
    HasFDerivAt (fun z : ℝ × (E × E) ↦ fderiv ℝ f (z.1, z.2.1) (1, z.2.2))
      ((ContinuousLinearMap.apply ℝ F (1, x.2)).comp
          ((fderiv ℝ (fderiv ℝ f) (t, x.1)).comp jetBaseProj) +
        (fderiv ℝ f (t, x.1)).comp
          ((0 : (ℝ × (E × E)) →L[ℝ] ℝ).prod ((snd ℝ E E).comp (snd ℝ ℝ (E × E)))))
      (t, x) := by
  have hdf : HasFDerivAt (fun z : ℝ × (E × E) ↦ fderiv ℝ f (z.1, z.2.1))
      ((fderiv ℝ (fderiv ℝ f) (t, x.1)).comp jetBaseProj) (t, x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
      (t, x) (jetBaseProj (E := E)).hasFDerivAt
  have hv : HasFDerivAt (fun z : ℝ × (E × E) ↦ ((1 : ℝ), z.2.2))
      ((0 : (ℝ × (E × E)) →L[ℝ] ℝ).prod ((snd ℝ E E).comp (snd ℝ ℝ (E × E)))) (t, x) :=
    (hasFDerivAt_const (1 : ℝ) (t, x)).prodMk ((snd ℝ E E).comp (snd ℝ ℝ (E × E))).hasFDerivAt
  refine (hdf.clm_apply hv).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, comp_apply, apply_apply, ContinuousLinearMap.prod_apply, zero_apply,
    coe_snd', flip_apply]
  exact add_comm _ _

/-- Lie bracket characterization: for `C²` generator components `(ξ, η)` and
differentiable acceleration `ω`, `[X^{[1]}, A] = (-Dξ(1, y')) • A` at `(t, x)` iff `X`
satisfies the point-symmetry condition `isPointSymmetry ω ξ η t x`. -/
theorem lieBracketFirstProlongation_dynamical {ω : ℝ → E × E → E} {ξ : ℝ × E → ℝ}
    {η : ℝ × E → E} {t : ℝ} {x : E × E} (hξ : ContDiffAt ℝ 2 ξ (t, x.1))
    (hη : ContDiffAt ℝ 2 η (t, x.1))
    (hω : DifferentiableAt ℝ (Function.uncurry ω) (t, x)) :
    VectorField.lieBracket ℝ (firstProlongationVF ξ η)
        (fun z ↦ dynamicalVectorField ω z.1 z.2) (t, x) =
      (-fderiv ℝ ξ (t, x.1) (1, x.2)) • dynamicalVectorField ω t x ↔
      isPointSymmetry ω ξ η t x := by
  have hξ_diff := (hξ.differentiableAt (by norm_num)).hasFDerivAt.comp (t, x)
    (jetBaseProj (E := E)).hasFDerivAt
  have hη_diff := (hη.differentiableAt (by norm_num)).hasFDerivAt.comp (t, x)
    (jetBaseProj (E := E)).hasFDerivAt
  have hvel : HasFDerivAt (fun z : ℝ × (E × E) ↦ z.2.2)
      ((snd ℝ E E).comp (snd ℝ ℝ (E × E))) (t, x) :=
    ((snd ℝ E E).comp (snd ℝ ℝ (E × E))).hasFDerivAt
  have hX1 : HasFDerivAt (firstProlongationVF ξ η) _ (t, x) :=
    hξ_diff.prodMk (hη_diff.prodMk
      ((hasFDerivAt_totalDeriv hη).sub ((hasFDerivAt_totalDeriv hξ).smul hvel)))
  have hA : HasFDerivAt (fun z : ℝ × (E × E) ↦ dynamicalVectorField ω z.1 z.2) _ (t, x) :=
    (hasFDerivAt_const (1 : ℝ) (t, x)).prodMk (hvel.prodMk hω.hasFDerivAt)
  rw [VectorField.lieBracket, hA.fderiv, hX1.fderiv, isPointSymmetry_iff]
  simp only [Prod.sub_def, Prod.smul_def, dynamicalVectorField_apply, firstProlongationVF_apply,
    ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, smulRight_apply,
    comp_apply, apply_apply, zero_apply, coe_fst', coe_snd', jetBaseProj, smul_eq_mul,
    Prod.ext_iff, mul_one, zero_sub, true_and]
  have h2 : noetherProlongationVel ξ η t x - fderiv ℝ η (t, x.1) (1, x.2) =
      (-fderiv ℝ ξ (t, x.1) (1, x.2)) • x.2 := by
    rw [noetherProlongationVel_apply, neg_smul]
    abel
  rw [h2]
  simp only [true_and]
  rw [secondProlongationAcc_apply, neg_smul]
  simp_rw [two_mul, add_smul]
  constructor <;> intro h
  · rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  · rw [← h]
    abel

/-! ### 2. Time-Dependent Noether Condition and Conservation Law
-/

/-- Time-dependent first-prolongation variation `X^{[1]} L` of a Lagrangian `L(t, q, v)`
under `X = ξ ∂_t + η ∂_y`. -/
def timeDepLagrangianVariation (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (t : ℝ) (x : E × E) : ℝ :=
  ξ (t, x.1) * deriv (fun s ↦ L s x) t +
    fderiv ℝ (fun y ↦ L t (y, x.2)) x.1 (η (t, x.1)) +
    fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (noetherProlongationVel ξ η t x)

lemma timeDepLagrangianVariation_apply (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ)
    (η : ℝ × E → E) (t : ℝ) (x : E × E) :
    timeDepLagrangianVariation L ξ η t x =
      ξ (t, x.1) * deriv (fun s ↦ L s x) t +
        fderiv ℝ (fun y ↦ L t (y, x.2)) x.1 (η (t, x.1)) +
        fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (noetherProlongationVel ξ η t x) := by
  rfl

/-- Bridge lemma: when `ξ = 0` and `L t` is differentiable at `x`,
`timeDepLagrangianVariation` coincides with `TauCeti.lagrangianVariation`. -/
theorem timeDepLagrangianVariation_zero_ξ {L : ℝ → E × E → ℝ} {t : ℝ} {x : E × E}
    (hL : DifferentiableAt ℝ (L t) x) (η : ℝ × E → E) :
    timeDepLagrangianVariation L 0 η t x = TauCeti.lagrangianVariation L η t x := by
  rw [timeDepLagrangianVariation_apply, Pi.zero_apply, zero_mul, zero_add,
    noetherProlongationVel_zero_ξ, TauCeti.lagrangianVariation_eq_add hL]

/-- Noether symmetry condition `X^{[1]} L + L dξ/dt = dB/dt`. -/
def isNoetherSymmetry (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (B : ℝ × E → ℝ) (t : ℝ) (x : E × E) : Prop :=
  timeDepLagrangianVariation L ξ η t x + L t x * fderiv ℝ ξ (t, x.1) (1, x.2) =
    fderiv ℝ B (t, x.1) (1, x.2)

lemma isNoetherSymmetry_def (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (B : ℝ × E → ℝ) (t : ℝ) (x : E × E) :
    isNoetherSymmetry L ξ η B t x ↔
      timeDepLagrangianVariation L ξ η t x + L t x * fderiv ℝ ξ (t, x.1) (1, x.2) =
        fderiv ℝ B (t, x.1) (1, x.2) := by
  rfl

/-- When `ξ = 0` and `L t` is differentiable at `x`, `isNoetherSymmetry` reduces to
`TauCeti.lagrangianVariation L η t x = fderiv ℝ B (t, x.1) (1, x.2)`. -/
theorem isNoetherSymmetry_zero_ξ_iff {L : ℝ → E × E → ℝ} {η : ℝ × E → E}
    {B : ℝ × E → ℝ} {t : ℝ} {x : E × E} (hL : DifferentiableAt ℝ (L t) x) :
    isNoetherSymmetry L 0 η B t x ↔
      TauCeti.lagrangianVariation L η t x = fderiv ℝ B (t, x.1) (1, x.2) := by
  rw [isNoetherSymmetry_def, timeDepLagrangianVariation_zero_ξ hL]
  simp

/-- Autonomous time translation `X_1 = ∂_t` (`ξ = 1, η = 0, B = 0`) is unconditionally a
Noether symmetry of any time-independent Lagrangian `L₀`. -/
theorem isNoetherSymmetry_autonomous_timeTranslation (L₀ : E × E → ℝ) (t : ℝ) (x : E × E) :
    isNoetherSymmetry (fun _ ↦ L₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) t x := by
  rw [isNoetherSymmetry_def, timeDepLagrangianVariation_apply, noetherProlongationVel_apply]
  simp

/-- Noether first integral `I(X) = ξ (∂_v L(v) - L) - ∂_v L(η) + B`. -/
def noetherIntegral (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (B : ℝ × E → ℝ) (t : ℝ) (x : E × E) : ℝ :=
  ξ (t, x.1) * (fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 x.2 - L t x) -
    fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (η (t, x.1)) + B (t, x.1)

lemma noetherIntegral_apply (L : ℝ → E × E → ℝ) (ξ : ℝ × E → ℝ) (η : ℝ × E → E)
    (B : ℝ × E → ℝ) (t : ℝ) (x : E × E) :
    noetherIntegral L ξ η B t x =
      ξ (t, x.1) * (fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 x.2 - L t x) -
        fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (η (t, x.1)) + B (t, x.1) := by
  rfl

/-- Bridge lemma: when `ξ = 0`, `noetherIntegral` equals `- TauCeti.noetherCharge`. -/
theorem noetherIntegral_zero_ξ (L : ℝ → E × E → ℝ) (η : ℝ × E → E) (B : ℝ × E → ℝ)
    (t : ℝ) (x : E × E) :
    noetherIntegral L 0 η B t x = - TauCeti.noetherCharge L η B t x := by
  rw [noetherIntegral_apply, TauCeti.noetherCharge_apply, Pi.zero_apply, zero_mul, zero_sub]
  ring

/-- For an autonomous Lagrangian `L₀`, the Noether integral of `∂_t` is the energy
`∂_v L₀(q, v)(v) - L₀(q, v)`. -/
theorem noetherIntegral_autonomous_timeTranslation (L₀ : E × E → ℝ) (t : ℝ) (x : E × E) :
    noetherIntegral (fun _ ↦ L₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) t x =
      fderiv ℝ (fun u ↦ L₀ (x.1, u)) x.2 x.2 - L₀ x := by
  simp [noetherIntegral_apply]

/-- Pointwise Noether's theorem for time-dependent symmetries: if `(q, v)` solves the
Euler–Lagrange equation and `(ξ, η, B)` satisfies `isNoetherSymmetry` at `t`, then
`s ↦ noetherIntegral L ξ η B s (q s, v s)` has derivative `0` at `t`. -/
theorem hasDerivAt_noetherIntegral {L : ℝ → E × E → ℝ} {ξ : ℝ × E → ℝ}
    {η : ℝ × E → E} {B : ℝ × E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hq : HasDerivAt q (v t) t) (hv : DifferentiableAt ℝ v t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (Function.uncurry L) (t, (q t, v t)))
    (hξ : DifferentiableAt ℝ ξ (t, q t)) (hη : DifferentiableAt ℝ η (t, q t))
    (hB : DifferentiableAt ℝ B (t, q t))
    (hsym : isNoetherSymmetry L ξ η B t (q t, v t)) :
    HasDerivAt (fun s ↦ noetherIntegral L ξ η B s (q s, v s)) 0 t := by
  have hγ : HasDerivAt (fun s ↦ (s, q s)) (1, v t) t := (hasDerivAt_id t).prodMk hq
  have hξc := hξ.hasFDerivAt.comp_hasDerivAt t hγ
  have hηc := hη.hasFDerivAt.comp_hasDerivAt t hγ
  have hBc := hB.hasFDerivAt.comp_hasDerivAt t hγ
  have htraj : HasDerivAt (fun s ↦ (s, (q s, v s))) (1, (v t, deriv v t)) t :=
    (hasDerivAt_id t).prodMk (hq.prodMk hv.hasDerivAt)
  have hLc_raw : HasDerivAt (fun s ↦ L s (q s, v s))
      (fderiv ℝ (Function.uncurry L) (t, (q t, v t)) (1, (v t, deriv v t))) t := by
    simpa [Function.comp_def] using hL.hasFDerivAt.comp_hasDerivAt t htraj
  have hLt : DifferentiableAt ℝ (L t) (q t, v t) :=
    hL.comp (q t, v t) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hsplit1 : fderiv ℝ (Function.uncurry L) (t, (q t, v t)) (1, (v t, deriv v t)) =
      deriv (fun s ↦ L s (q t, v t)) t + fderiv ℝ (L t) (q t, v t) (v t, deriv v t) := by
    have hvec : ((1 : ℝ), (v t, deriv v t)) = (1, 0) + (0, (v t, deriv v t)) := by ext <;> simp
    rw [hvec, map_add, TauCeti.fderiv_apply_mk_one_zero hL]
    exact congrArg (deriv (fun s ↦ L s (q t, v t)) t + ·)
      (congrArg (· (v t, deriv v t)) (TauCeti.fderiv_slice_right hL).symm)
  have hsplit2 : fderiv ℝ (L t) (q t, v t) (v t, deriv v t) =
      fderiv ℝ (fun y ↦ L t (y, v t)) (q t) (v t) +
        fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (deriv v t) :=
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLt (v t, deriv v t)
  have hLc : HasDerivAt (fun s ↦ L s (q s, v s))
      (deriv (fun s ↦ L s (q t, v t)) t + fderiv ℝ (fun y ↦ L t (y, v t)) (q t) (v t) +
        fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (deriv v t)) t := by
    refine hLc_raw.congr_deriv ?_
    rw [hsplit1, hsplit2]
    ring
  have hE : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s) (v s) - L s (q s, v s))
      (-deriv (fun s ↦ L s (q t, v t)) t) t := by
    refine ((hEL.clm_apply hv.hasDerivAt).sub hLc).congr_deriv ?_
    ring
  have hfull : HasDerivAt (fun s ↦ noetherIntegral L ξ η B s (q s, v s))
      (fderiv ℝ ξ (t, q t) (1, v t) *
          (fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (v t) - L t (q t, v t)) +
        ξ (t, q t) * (-deriv (fun s ↦ L s (q t, v t)) t) -
        (fderiv ℝ (fun y ↦ L t (y, v t)) (q t) (η (t, q t)) +
          fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (fderiv ℝ η (t, q t) (1, v t))) +
        fderiv ℝ B (t, q t) (1, v t)) t := by
    have hfun : (fun s ↦ noetherIntegral L ξ η B s (q s, v s)) =
        fun s ↦ ξ (s, q s) *
            (fderiv ℝ (fun u ↦ L s (q s, u)) (v s) (v s) - L s (q s, v s)) -
          fderiv ℝ (fun u ↦ L s (q s, u)) (v s) (η (s, q s)) + B (s, q s) :=
      funext fun s ↦ noetherIntegral_apply L ξ η B s (q s, v s)
    rw [hfun]
    exact ((hξc.mul hE).sub (hEL.clm_apply hηc)).add hBc
  refine hfull.congr_deriv ?_
  rw [isNoetherSymmetry_def, timeDepLagrangianVariation_apply,
    noetherProlongationVel_apply] at hsym
  have hlin : fderiv ℝ (fun u ↦ L t (q t, u)) (v t)
      (fderiv ℝ η (t, q t) (1, v t) - (fderiv ℝ ξ (t, q t) (1, v t)) • v t) =
      fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (fderiv ℝ η (t, q t) (1, v t)) -
        fderiv ℝ ξ (t, q t) (1, v t) * fderiv ℝ (fun u ↦ L t (q t, u)) (v t) (v t) := by
    rw [map_sub, map_smul, smul_eq_mul]
  rw [hlin] at hsym
  linarith

/-- Pointwise Noether's theorem for `ξ = 0` via `TauCeti.hasDerivAt_noetherCharge`, without
requiring differentiability of `v`. -/
theorem hasDerivAt_noetherIntegral_zero_ξ {L : ℝ → E × E → ℝ} {η : ℝ × E → E}
    {B : ℝ × E → ℝ} {q v : ℝ → E} {t : ℝ} (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (L t) (q t, v t)) (hη : DifferentiableAt ℝ η (t, q t))
    (hB : DifferentiableAt ℝ B (t, q t))
    (hsym : isNoetherSymmetry L 0 η B t (q t, v t)) :
    HasDerivAt (fun s ↦ noetherIntegral L 0 η B s (q s, v s)) 0 t := by
  have hfun : (fun s ↦ noetherIntegral L 0 η B s (q s, v s)) =
      fun s ↦ -TauCeti.noetherCharge L η B s (q s, v s) :=
    funext fun s ↦ noetherIntegral_zero_ξ L η B s (q s, v s)
  rw [hfun]
  have hnc := TauCeti.hasDerivAt_noetherCharge hq hEL hL hη hB
    ((isNoetherSymmetry_zero_ξ_iff hL).mp hsym)
  simpa using hnc.fun_neg

/-- Conservation of `noetherIntegral` along any Euler–Lagrange curve on an open preconnected
time set `s`. -/
theorem noetherIntegral_eq_of_eulerLagrange {L : ℝ → E × E → ℝ} {ξ : ℝ × E → ℝ}
    {η : ℝ × E → E} {B : ℝ × E → ℝ} {q v : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry L) (t, (q t, v t)))
    (hξ : ∀ t ∈ s, DifferentiableAt ℝ ξ (t, q t))
    (hη : ∀ t ∈ s, DifferentiableAt ℝ η (t, q t))
    (hB : ∀ t ∈ s, DifferentiableAt ℝ B (t, q t))
    (hsym : ∀ t ∈ s, isNoetherSymmetry L ξ η B t (q t, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    noetherIntegral L ξ η B t₀ (q t₀, v t₀) = noetherIntegral L ξ η B t₁ (q t₁, v t₁) := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r ↦ noetherIntegral L ξ η B r (q r, v r)) 0 t :=
    hasDerivAt_noetherIntegral (hq t ht) (hv t ht) (hEL t ht) (hL t ht) (hξ t ht)
      (hη t ht) (hB t ht) (hsym t ht)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) h₀ h₁

/-- Conservation of `noetherIntegral` when `ξ = 0`, proved directly from
`TauCeti.noetherCharge_eq_of_eulerLagrange`. -/
theorem noetherIntegral_zero_ξ_eq_of_eulerLagrange {L : ℝ → E × E → ℝ}
    {η : ℝ × E → E} {B : ℝ × E → ℝ} {q v : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (L t) (q t, v t))
    (hη : ∀ t ∈ s, DifferentiableAt ℝ η (t, q t))
    (hB : ∀ t ∈ s, DifferentiableAt ℝ B (t, q t))
    (hsym : ∀ t ∈ s, isNoetherSymmetry L 0 η B t (q t, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    noetherIntegral L 0 η B t₀ (q t₀, v t₀) = noetherIntegral L 0 η B t₁ (q t₁, v t₁) := by
  rw [noetherIntegral_zero_ξ, noetherIntegral_zero_ξ]
  congr 1
  exact TauCeti.noetherCharge_eq_of_eulerLagrange hs hs' hq hEL hL hη hB
    (fun t ht ↦ (isNoetherSymmetry_zero_ξ_iff (hL t ht)).mp (hsym t ht)) h₀ h₁

/-- Conservation of the time-translation Noether integral (`X_1 = ∂_t`) for any global
Euler–Lagrange trajectory of an autonomous Lagrangian `L₀`, proved via
`TauCeti.energy_eq_of_eulerLagrange`. -/
theorem noetherIntegral_timeTranslation_eq_of_eulerLagrange {L₀ : E × E → ℝ}
    {q v : ℝ → E} (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L₀ (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L₀ (y, v t)) (q t)) t)
    (hL : ∀ t, DifferentiableAt ℝ L₀ (q t, v t)) (hv : ∀ t, DifferentiableAt ℝ v t)
    (s t : ℝ) :
    noetherIntegral (fun _ ↦ L₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) s (q s, v s) =
      noetherIntegral (fun _ ↦ L₀) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) t (q t, v t) := by
  rw [noetherIntegral_autonomous_timeTranslation, noetherIntegral_autonomous_timeTranslation]
  exact TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t

end GeneralNoether

/-- The time-translation Noether integral `I(X_1)` of `jordanLagrangian` equals
`jordanEnergy`. -/
theorem noetherIntegral_jordan_X1 (ωBD : ℝ) (F V : ℝ → ℝ) (t : ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    noetherIntegral (fun _ ↦ jordanLagrangian ωBD F V) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ 0) t (q, v) = jordanEnergy ωBD F V (q, v) := by
  rw [noetherIntegral_autonomous_timeTranslation, fderiv_vel_sub_jordanLagrangian]

end Papers.arxiv_2206_03302

end
