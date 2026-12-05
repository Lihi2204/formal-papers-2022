module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.PeakonHierarchy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling Similarity Reduction of Novikov's Equation, Painlevé V/III Reductions, and Bäcklund Maps

This module formalizes the first part of Section 3.3 ("Scaling similarity solutions") of L. E.
Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon equations:
integrable cubic equations* (`arXiv:2205.14767v1`), under standard Lean axioms:
1. Logarithmic scaling similarity reduction $u(x, t) = t^{-1/2} U(x + \alpha \log t)$ of Novikov's
   equation to its third-order autonomous ODE, bridged to `novikovMomentumResidual` and
   `novikovExpandedResidual`.
2. Scaling similarity reduction of the negative Sawada–Kotera system, first integral
   $\alpha Q(Z) = Z / 3 - R(Z)^2$, similarity potential $\Phi(X, T) = \varphi(X T^{1/3}) - \alpha
   \log T$ (Remark 3.5), and second-order $R(Z)$ ODE.
3. Möbius and power-law equivalence between the $R(Z)$ ODE and Painlevé V (Lemma 3.6), linked to
   `painleveVRHS` and `IsPainleveVSolOn`.
4. Gromak–Bäcklund correspondence between the $R(Z)$ ODE and the negative Kaup–Kupershmidt
   Painlevé III ODE (Proposition 3.7), linked to `painleveIIIRHS` and `IsPainleveIIISolOn`, and
   discrete sign-reflection and parameter-shift Bäcklund maps (Corollary 3.8).

## Main declarations
* `Papers.arxiv_2205_14767.novikovSimAnsatz`, `Papers.arxiv_2205_14767.novikovSimThirdOrderODE`,
  `Papers.arxiv_2205_14767.novikovMomentumResidual_novikovSimAnsatz`,
  `Papers.arxiv_2205_14767.novikovExpandedResidual_novikovSimAnsatz`,
  `Papers.arxiv_2205_14767.novikovSimAnsatz_solves_novikovPDE`.
* `Papers.arxiv_2205_14767.novikovSimPotential`,
  `Papers.arxiv_2205_14767.novikovSimSecondOrderRODE`,
  `Papers.arxiv_2205_14767.novikovSimSKSecondODE_iff_secondOrderRODE`.
* `Papers.arxiv_2205_14767.novikovSimRFromPainleveV`,
  `Papers.arxiv_2205_14767.novikovSimPainleveVODE`,
  `Papers.arxiv_2205_14767.novikovSimSecondOrderRODE_rFromPainleveV_iff`.
* `Papers.arxiv_2205_14767.novikovSimKKPainleveIIIODE`,
  `Papers.arxiv_2205_14767.novikovSimRFromKKP`, `Papers.arxiv_2205_14767.novikovSimKKPFromR`,
  `Papers.arxiv_2205_14767.novikovSimRFromKKP_solves_secondOrderRODE`,
  `Papers.arxiv_2205_14767.novikovSimKKPFromR_solves_kkPainleveIIIODE`,
  `Papers.arxiv_2205_14767.novikovSimBacklundNeg_solves_kkPainleveIIIODE`,
  `Papers.arxiv_2205_14767.novikovSimBacklundShift3_solves_kkPainleveIIIODE`.

## Source correspondence
* Section 3.3 (`\label{vnsimred}`–`\label{RPV}`, Remark 3.5 `\label{simpot}`) $\leftrightarrow$
  `novikovSimCoord`, `novikovSimAnsatz`, `novikovSimThirdOrderODE`,
  `novikovMomentumResidual_novikovSimAnsatz`, `novikovSimPotential_deriv_T_div_deriv_X`,
  `novikovSimSKSecondODE_iff_secondOrderRODE`.
* Lemma 3.6 (`\label{Rpv}`, `\label{Zwtrans}`–`\label{wzesq}`) $\leftrightarrow$
  `novikovSimRFromPainleveV`, `novikovSimPainleveVGeneralODE_iff_painleveVRHS`,
  `novikovSimSecondOrderRODE_rFromPainleveV_iff`.
* Proposition 3.7 & Corollary 3.8 $\leftrightarrow$
  `novikovSimPainleveIIIODE_iff_painleveIIIRHS`, `novikovSimKKPainleveIIIODE_iff_painleveIIIODE`,
  `novikovSimRFromKKP_solves_secondOrderRODE`, `novikovSimKKPFromR_solves_kkPainleveIIIODE`,
  `novikovSimBacklundNeg_solves_kkPainleveIIIODE`, `novikovSimR_neg_sub_three_eq`,
  `novikovSimBacklundShift3_solves_kkPainleveIIIODE`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Papers.arxiv_2205_14767

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_fun_inv {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y)⁻¹) (-f' / f x ^ 2) x := hf.inv hne
private theorem hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hne
private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by
  have hfun : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [hfun]; convert hasDerivAt_fun_mul hf hf using 1; ring
private theorem hasDerivAt_fun_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ g (f y)) (g' * f') x := hg.comp x hf
private theorem hasDerivAt_scomp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun y ↦ g (f y)) (g' * f') x := hg.comp x hf

/-! ### 1. Scaling Similarity Reduction of Novikov's Equation and Negative Sawada–Kotera System -/
/-- Logarithmic scaling similarity coordinate $z = x + \alpha \log t$ for Novikov's equation. -/
def novikovSimCoord (α x t : ℝ) : ℝ := x + α * Real.log t
@[simp, grind =] theorem novikovSimCoord_def (α x t : ℝ) :
    novikovSimCoord α x t = x + α * Real.log t := rfl
/-- Scaling similarity velocity ansatz $u(x, t) = t^{-1/2} U(x + \alpha \log t)$. -/
def novikovSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-1 / 2 : ℝ) * U (novikovSimCoord α x t)
@[simp, grind =] theorem novikovSimAnsatz_def (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    novikovSimAnsatz α U x t = t ^ (-1 / 2 : ℝ) * U (novikovSimCoord α x t) := rfl
/-- Scaling similarity momentum ansatz $m(x, t) = t^{-1/2} M(x + \alpha \log t)$. -/
def novikovSimMomentumAnsatz (α : ℝ) (M : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-1 / 2 : ℝ) * M (novikovSimCoord α x t)
@[simp, grind =] theorem novikovSimMomentumAnsatz_def (α : ℝ) (M : ℝ → ℝ) (x t : ℝ) :
    novikovSimMomentumAnsatz α M x t = t ^ (-1 / 2 : ℝ) * M (novikovSimCoord α x t) := rfl
/-- Reduced Helmholtz momentum profile $M(z) = U(z) - U''(z)$ associated with $U(z)$. -/
def novikovSimProfileM (U : ℝ → ℝ) (z : ℝ) : ℝ := U z - deriv (deriv U) z
@[simp, grind =] theorem novikovSimProfileM_def (U : ℝ → ℝ) (z : ℝ) :
    novikovSimProfileM U z = U z - deriv (deriv U) z := rfl
/-- The reduced momentum profile `novikovSimProfileM` coincides with `helmholtzMomentum`. -/
theorem novikovSimProfileM_eq_helmholtzMomentum (U : ℝ → ℝ) (z : ℝ) :
    novikovSimProfileM U z = helmholtzMomentum U z := by
  rw [novikovSimProfileM_def, helmholtzMomentum_def]
/-- Third-order autonomous ODE residual
$(U(z)^2 + \alpha)(U'''(z) - U'(z)) + (3 U(z) U'(z) - \tfrac{1}{2})(U''(z) - U(z))$. -/
def novikovSimThirdOrderResidual (α : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  (U z ^ 2 + α) * (deriv (deriv (deriv U)) z - deriv U z) +
    (3 * U z * deriv U z - 1 / 2) * (deriv (deriv U) z - U z)
theorem novikovSimThirdOrderResidual_def (α : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    novikovSimThirdOrderResidual α U z =
      (U z ^ 2 + α) * (deriv (deriv (deriv U)) z - deriv U z) +
        (3 * U z * deriv U z - 1 / 2) * (deriv (deriv U) z - U z) := rfl
/-- Third-order autonomous ODE governing scaling similarity solutions of Novikov's equation. -/
def novikovSimThirdOrderODE (α : ℝ) (U : ℝ → ℝ) (z : ℝ) : Prop :=
  novikovSimThirdOrderResidual α U z = 0
theorem novikovSimThirdOrderODE_iff (α : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    novikovSimThirdOrderODE α U z ↔ novikovSimThirdOrderResidual α U z = 0 := Iff.rfl
private theorem hasDerivAt_novikovSimCoord_x (α x t : ℝ) :
    HasDerivAt (fun x' ↦ novikovSimCoord α x' t) 1 x :=
  (hasDerivAt_id' x).add_const (α * Real.log t)
private theorem hasDerivAt_novikovSimCoord_t (α x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t' ↦ novikovSimCoord α x t') (α * t⁻¹) t :=
  ((Real.hasDerivAt_log ht.ne').const_mul α).const_add x
/-- Spatial derivative $\partial_x u(x, t) = t^{-1/2} U'(x + \alpha \log t)$. -/
theorem novikovSimAnsatz_deriv_x (α : ℝ) (U : ℝ → ℝ) (x t : ℝ)
    (hU : DifferentiableAt ℝ U (novikovSimCoord α x t)) :
    deriv (fun x' ↦ novikovSimAnsatz α U x' t) x =
      t ^ (-1 / 2 : ℝ) * deriv U (novikovSimCoord α x t) :=
  (((hU.hasDerivAt.comp x (hasDerivAt_novikovSimCoord_x α x t)).const_mul
    (t ^ (-1 / 2 : ℝ))).congr_deriv (by ring)).deriv
/-- Second spatial derivative $\partial_x^2 u(x, t) = t^{-1/2} U''(x + \alpha \log t)$. -/
theorem novikovSimAnsatz_deriv_xx (α : ℝ) (U : ℝ → ℝ) (x t : ℝ)
    (hU1 : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ U (novikovSimCoord α x' t))
    (hU2 : DifferentiableAt ℝ (deriv U) (novikovSimCoord α x t)) :
    deriv (deriv (fun x' ↦ novikovSimAnsatz α U x' t)) x =
      t ^ (-1 / 2 : ℝ) * deriv (deriv U) (novikovSimCoord α x t) := by
  have hev : deriv (fun x' ↦ novikovSimAnsatz α U x' t) =ᶠ[𝓝 x]
      fun x' ↦ t ^ (-1 / 2 : ℝ) * (deriv U ∘ fun y ↦ novikovSimCoord α y t) x' := by
    filter_upwards [hU1] with x' hx' using novikovSimAnsatz_deriv_x α U x' t hx'
  exact ((((hU2.hasDerivAt.comp x (hasDerivAt_novikovSimCoord_x α x t)).const_mul
    (t ^ (-1 / 2 : ℝ))).congr_of_eventuallyEq hev).congr_deriv (by ring)).deriv
/-- Under the scaling similarity ansatz, $u - u_{xx} = t^{-1/2} M(z)$ with $M = U - U''$. -/
theorem novikovSimAnsatz_momentum_eq (α : ℝ) (U : ℝ → ℝ) (x t : ℝ)
    (hU1 : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ U (novikovSimCoord α x' t))
    (hU2 : DifferentiableAt ℝ (deriv U) (novikovSimCoord α x t)) :
    novikovSimAnsatz α U x t - deriv (deriv (fun x' ↦ novikovSimAnsatz α U x' t)) x =
      novikovSimMomentumAnsatz α (novikovSimProfileM U) x t := by
  rw [novikovSimAnsatz_deriv_xx α U x t hU1 hU2, novikovSimAnsatz, novikovSimMomentumAnsatz,
    novikovSimProfileM]; ring
/-- Evaluation of `spacetimeMomentum` on `novikovSimAnsatz α U`. -/
theorem spacetimeMomentum_novikovSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ)
    (hU1 : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ U (novikovSimCoord α x' t))
    (hU2 : DifferentiableAt ℝ (deriv U) (novikovSimCoord α x t)) :
    spacetimeMomentum (novikovSimAnsatz α U) x t =
      novikovSimMomentumAnsatz α (novikovSimProfileM U) x t :=
  spacetimeMomentum_def (novikovSimAnsatz α U) x t ▸ novikovSimAnsatz_momentum_eq α U x t hU1 hU2
/-- Substituting $u = t^{-1/2} U(z)$ and $m = t^{-1/2}(U(z) - U''(z))$ into
$m_t + u^2 m_x + 3 u u_x m$ produces $-t^{-3/2}$ times `novikovSimThirdOrderResidual α U z`. -/
theorem novikovSimAnsatz_pde_residual (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (novikovSimCoord α x t))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoord α x t)) :
    let u := novikovSimAnsatz α U
    let m := novikovSimMomentumAnsatz α (novikovSimProfileM U)
    deriv (fun t' ↦ m x t') t + u x t ^ 2 * deriv (fun x' ↦ m x' t) x +
      3 * u x t * deriv (fun x' ↦ u x' t) x * m x t =
      -(t ^ (-3 / 2 : ℝ)) * novikovSimThirdOrderResidual α U (novikovSimCoord α x t) := by
  dsimp only; set z := novikovSimCoord α x t
  have hM := hasDerivAt_fun_sub hU.hasDerivAt hU2.hasDerivAt
  have hMc := hasDerivAt_fun_comp (f := fun t' ↦ novikovSimCoord α x t') hM
    (hasDerivAt_novikovSimCoord_t α x ht)
  have hcx := hasDerivAt_novikovSimCoord_x α x t
  have hmt := (hasDerivAt_fun_mul
    (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')) hMc).deriv
  have hmx := ((hasDerivAt_scomp hcx hM).const_mul (t ^ (-1 / 2 : ℝ))).deriv
  have hux := ((hasDerivAt_scomp hcx hU.hasDerivAt).const_mul (t ^ (-1 / 2 : ℝ))).deriv
  have hp1 : t ^ (-1 / 2 - 1 : ℝ) = t ^ (-3 / 2 : ℝ) := by congr 1; ring
  have hp2 : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
  have hp3 : (t ^ (-1 / 2 : ℝ)) ^ 2 * t ^ (-1 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) := by
    rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  dsimp only [novikovSimAnsatz, novikovSimMomentumAnsatz, novikovSimProfileM]
  change deriv (fun y ↦ y ^ (-1 / 2 : ℝ) * (U (novikovSimCoord α x y) -
      deriv (deriv U) (novikovSimCoord α x y))) t +
    (t ^ (-1 / 2 : ℝ) * U z) ^ 2 *
      deriv (fun y ↦ t ^ (-1 / 2 : ℝ) * (U (novikovSimCoord α y t) -
        deriv (deriv U) (novikovSimCoord α y t))) x +
    3 * (t ^ (-1 / 2 : ℝ) * U z) * deriv (fun y ↦ t ^ (-1 / 2 : ℝ) * U (novikovSimCoord α y t)) x *
      (t ^ (-1 / 2 : ℝ) * (U z - deriv (deriv U) z)) =
    -(t ^ (-3 / 2 : ℝ)) * novikovSimThirdOrderResidual α U z
  rw [hmt, hmx, hux, show novikovSimCoord α x t = z from rfl, novikovSimThirdOrderResidual, hp1]
  linear_combination (α * (deriv U z - deriv (deriv (deriv U)) z)) * hp2 +
    (U z ^ 2 * (deriv U z - deriv (deriv (deriv U)) z) +
      3 * U z * deriv U z * (U z - deriv (deriv U) z)) * hp3
/-- For $t > 0$, the scaling similarity ansatz satisfies the Novikov PDE at $(x, t)$ iff $U$
satisfies `novikovSimThirdOrderODE α U` at $z = x + \alpha \log t$. -/
theorem novikovSimAnsatz_pde_iff_thirdOrderODE (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (novikovSimCoord α x t))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoord α x t)) :
    (let u := novikovSimAnsatz α U
     let m := novikovSimMomentumAnsatz α (novikovSimProfileM U)
     deriv (fun t' ↦ m x t') t + u x t ^ 2 * deriv (fun x' ↦ m x' t) x +
       3 * u x t * deriv (fun x' ↦ u x' t) x * m x t = 0) ↔
      novikovSimThirdOrderODE α U (novikovSimCoord α x t) := by
  dsimp only
  rw [novikovSimAnsatz_pde_residual α U x ht hU hU2, mul_eq_zero, neg_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos ht _).ne', novikovSimThirdOrderODE]
private theorem eventually_deriv_xx_novikovSimAnsatz_t (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : 0 < t) (hU1 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ U z')
    (hU2 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ (deriv U) z') :
    (fun s ↦ deriv (deriv (fun y ↦ novikovSimAnsatz α U y s)) x) =ᶠ[𝓝 t]
      fun s ↦ s ^ (-1 / 2 : ℝ) * deriv (deriv U) (novikovSimCoord α x s) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ novikovSimCoord α p.1 p.2) (x, t) :=
    continuousAt_fst.add (continuousAt_const.mul
      (ContinuousAt.comp (Real.continuousAt_log ht.ne') continuousAt_snd))
  rcases mem_nhds_prod_iff.mp ((hc.eventually hU1).and (hc.eventually hU2)) with
    ⟨u₀, hu₀, w₀, hw₀, huw⟩
  rcases mem_nhds_iff.mp hu₀ with ⟨u₁, hu₁u₀, hu₁_open, hxu₁⟩
  filter_upwards [hw₀] with s hs
  refine novikovSimAnsatz_deriv_xx α U x s ?_ (@huw (x, s) ⟨hu₁u₀ hxu₁, hs⟩).2
  filter_upwards [hu₁_open.mem_nhds hxu₁] with y hy using (@huw (y, s) ⟨hu₁u₀ hy, hs⟩).1
/-- Exact bridge between `novikovMomentumResidual` on `novikovSimAnsatz α U` and
`novikovSimThirdOrderResidual α U (novikovSimCoord α x t)` for $t > 0$. -/
theorem novikovMomentumResidual_novikovSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hU1 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ U z')
    (hU2 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ (deriv U) z')
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoord α x t)) :
    novikovMomentumResidual (novikovSimAnsatz α U) x t =
      -(t ^ (-3 / 2 : ℝ)) * novikovSimThirdOrderResidual α U (novikovSimCoord α x t) := by
  have hev_t : (fun s ↦ spacetimeMomentum (novikovSimAnsatz α U) x s) =ᶠ[𝓝 t]
      fun s ↦ novikovSimMomentumAnsatz α (novikovSimProfileM U) x s := by
    filter_upwards [eventually_deriv_xx_novikovSimAnsatz_t α U x ht hU1 hU2] with s hs
    rw [spacetimeMomentum_def, hs, novikovSimAnsatz, novikovSimMomentumAnsatz, novikovSimProfileM]
    ring
  have hcx : Continuous fun y ↦ novikovSimCoord α y t := continuous_id.add continuous_const
  have hev_x : (fun y ↦ spacetimeMomentum (novikovSimAnsatz α U) y t) =ᶠ[𝓝 x]
      fun y ↦ novikovSimMomentumAnsatz α (novikovSimProfileM U) y t := by
    filter_upwards [(hcx.continuousAt.eventually hU1).eventually_nhds,
      hcx.continuousAt.eventually hU2] with y hy1 hy2 using
      spacetimeMomentum_novikovSimAnsatz α U y t hy1 hy2
  have hx0 : spacetimeMomentum (novikovSimAnsatz α U) x t =
      novikovSimMomentumAnsatz α (novikovSimProfileM U) x t := hev_x.self_of_nhds
  rw [novikovMomentumResidual_def, hev_t.deriv_eq, hev_x.deriv_eq, hx0]
  exact novikovSimAnsatz_pde_residual α U x ht hU1.self_of_nhds hU3
/-- Exact bridge between `novikovExpandedResidual` on `novikovSimAnsatz α U` and
`novikovSimThirdOrderResidual α U (novikovSimCoord α x t)` for $t > 0$. -/
theorem novikovExpandedResidual_novikovSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hU1 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ U z')
    (hU2 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ (deriv U) z')
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoord α x t)) :
    novikovExpandedResidual (novikovSimAnsatz α U) x t =
      -(t ^ (-3 / 2 : ℝ)) * novikovSimThirdOrderResidual α U (novikovSimCoord α x t) := by
  have hut := (hasDerivAt_fun_mul (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne'))
    (hU1.self_of_nhds.hasDerivAt.scomp t (hasDerivAt_novikovSimCoord_t α x ht))).differentiableAt
  have huxxt := ((hasDerivAt_fun_mul
    (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne'))
    (hU3.hasDerivAt.scomp t
      (hasDerivAt_novikovSimCoord_t α x ht))).differentiableAt).congr_of_eventuallyEq
    (eventually_deriv_xx_novikovSimAnsatz_t α U x ht hU1 hU2)
  have hux := ((hU1.self_of_nhds.hasDerivAt.comp x (hasDerivAt_novikovSimCoord_x α x t)).const_mul
    (t ^ (-1 / 2 : ℝ))).differentiableAt
  have hcx : Continuous fun x' ↦ novikovSimCoord α x' t := continuous_id.add continuous_const
  have hev_xx : deriv (deriv (fun x' ↦ novikovSimAnsatz α U x' t)) =ᶠ[𝓝 x]
      fun x' ↦ t ^ (-1 / 2 : ℝ) * (deriv (deriv U) ∘ fun y ↦ novikovSimCoord α y t) x' := by
    filter_upwards [(hcx.continuousAt.eventually hU1).eventually_nhds,
      hcx.continuousAt.eventually hU2] with x' hx1 hx2 using
      novikovSimAnsatz_deriv_xx α U x' t hx1 hx2
  have huxxx := ((hU3.hasDerivAt.comp x (hasDerivAt_novikovSimCoord_x α x t)).const_mul
    (t ^ (-1 / 2 : ℝ))).differentiableAt.congr_of_eventuallyEq hev_xx
  rw [novikovExpandedResidual_eq_novikovMomentumResidual _ x t hut huxxt hux huxxx]
  exact novikovMomentumResidual_novikovSimAnsatz α U x ht hU1 hU2 hU3
/-- If $U$ solves `novikovSimThirdOrderODE α U` at $z = x + \alpha \log t$ ($t > 0$), then
`novikovSimAnsatz α U` solves Novikov's equation in both momentum and expanded forms at $(x, t)$. -/
theorem novikovSimAnsatz_solves_novikovPDE (α : ℝ) (U : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hU1 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ U z')
    (hU2 : ∀ᶠ z' in 𝓝 (novikovSimCoord α x t), DifferentiableAt ℝ (deriv U) z')
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoord α x t))
    (hode : novikovSimThirdOrderODE α U (novikovSimCoord α x t)) :
    novikovMomentumResidual (novikovSimAnsatz α U) x t = 0 ∧
      novikovExpandedResidual (novikovSimAnsatz α U) x t = 0 := by
  rw [novikovMomentumResidual_novikovSimAnsatz α U x ht hU1 hU2 hU3,
    novikovExpandedResidual_novikovSimAnsatz α U x ht hU1 hU2 hU3,
    (novikovSimThirdOrderODE_iff α U (novikovSimCoord α x t)).mp hode, mul_zero]
  exact ⟨rfl, rfl⟩
/-- Scaling similarity ansatz $q(x, t) = t^{-1/3} Q(x + \alpha \log t)$ for $q = m^{2/3}$. -/
def novikovSimQAnsatz (α : ℝ) (Q : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-1 / 3 : ℝ) * Q (novikovSimCoord α x t)
@[simp, grind =] theorem novikovSimQAnsatz_def (α : ℝ) (Q : ℝ → ℝ) (x t : ℝ) :
    novikovSimQAnsatz α Q x t = t ^ (-1 / 3 : ℝ) * Q (novikovSimCoord α x t) := rfl
/-- Scaling similarity ansatz $r(x, t) = t^{-2/3} R(x + \alpha \log t)$ for $r = u m^{1/3}$. -/
def novikovSimRAnsatz (α : ℝ) (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-2 / 3 : ℝ) * R (novikovSimCoord α x t)
@[simp, grind =] theorem novikovSimRAnsatz_def (α : ℝ) (R : ℝ → ℝ) (x t : ℝ) :
    novikovSimRAnsatz α R x t = t ^ (-2 / 3 : ℝ) * R (novikovSimCoord α x t) := rfl
/-- Scaling similarity coordinate $Z = X T^{1/3}$ for the negative Sawada–Kotera system. -/
def novikovSimSKCoord (X T : ℝ) : ℝ := X * T ^ (1 / 3 : ℝ)
@[simp, grind =] theorem novikovSimSKCoord_def (X T : ℝ) :
    novikovSimSKCoord X T = X * T ^ (1 / 3 : ℝ) := rfl
/-- Scaling similarity ansatz $q(X, T) = T^{-1/3} Q(X T^{1/3})$ for negative Sawada–Kotera. -/
def novikovSimSKQAnsatz (Q : ℝ → ℝ) (X T : ℝ) : ℝ :=
  T ^ (-1 / 3 : ℝ) * Q (novikovSimSKCoord X T)
@[simp, grind =] theorem novikovSimSKQAnsatz_def (Q : ℝ → ℝ) (X T : ℝ) :
    novikovSimSKQAnsatz Q X T = T ^ (-1 / 3 : ℝ) * Q (novikovSimSKCoord X T) := rfl
/-- Scaling similarity ansatz $r(X, T) = T^{-2/3} R(X T^{1/3})$ for negative Sawada–Kotera. -/
def novikovSimSKRAnsatz (R : ℝ → ℝ) (X T : ℝ) : ℝ :=
  T ^ (-2 / 3 : ℝ) * R (novikovSimSKCoord X T)
@[simp, grind =] theorem novikovSimSKRAnsatz_def (R : ℝ → ℝ) (X T : ℝ) :
    novikovSimSKRAnsatz R X T = T ^ (-2 / 3 : ℝ) * R (novikovSimSKCoord X T) := rfl
/-- Reduced negative Sawada–Kotera conservation ODE
$\tfrac{1}{3} \frac{\mathrm{d}}{\mathrm{d}Z}(Z Q(Z)^{-1}) =
\frac{\mathrm{d}}{\mathrm{d}Z}(R(Z)^2 Q(Z)^{-1})$. -/
def novikovSimSKConservationODE (Q R : ℝ → ℝ) (Z : ℝ) : Prop :=
  1 / 3 * deriv (fun Y ↦ Y * (Q Y)⁻¹) Z = deriv (fun Y ↦ R Y ^ 2 * (Q Y)⁻¹) Z
theorem novikovSimSKConservationODE_iff (Q R : ℝ → ℝ) (Z : ℝ) :
    novikovSimSKConservationODE Q R Z ↔
      1 / 3 * deriv (fun Y ↦ Y * (Q Y)⁻¹) Z = deriv (fun Y ↦ R Y ^ 2 * (Q Y)⁻¹) Z := Iff.rfl
/-- First integral relation $\alpha Q(Z) = \tfrac{1}{3} Z - R(Z)^2$ of the reduced conservation
law. -/
def novikovSimFirstIntegralRel (α : ℝ) (Q R : ℝ → ℝ) (Z : ℝ) : Prop := α * Q Z = Z / 3 - R Z ^ 2
theorem novikovSimFirstIntegralRel_iff (α : ℝ) (Q R : ℝ → ℝ) (Z : ℝ) :
    novikovSimFirstIntegralRel α Q R Z ↔ α * Q Z = Z / 3 - R Z ^ 2 := Iff.rfl
/-- Explicit expression $Q(Z) = (\tfrac{1}{3} Z - R(Z)^2) / \alpha$ for $\alpha \neq 0$. -/
def novikovSimQFromR (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) : ℝ := (Z / 3 - R Z ^ 2) / α
@[simp, grind =] theorem novikovSimQFromR_def (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimQFromR α R Z = (Z / 3 - R Z ^ 2) / α := rfl
/-- When $\alpha \neq 0$, `novikovSimQFromR α R` satisfies `novikovSimFirstIntegralRel α Q R`. -/
theorem novikovSimFirstIntegralRel_qFromR {α : ℝ} (hα : α ≠ 0) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimFirstIntegralRel α (novikovSimQFromR α R) R Z := by
  rw [novikovSimFirstIntegralRel, novikovSimQFromR, mul_div_cancel₀ _ hα]
/-- Any pair $(Q, R)$ satisfying $\alpha Q = Y / 3 - R^2$ with $Q \neq 0$ near $Z$ satisfies
`novikovSimSKConservationODE Q R Z`. -/
theorem novikovSimSKConservationODE_of_firstIntegralRel (α : ℝ) (Q R : ℝ → ℝ) (Z : ℝ)
    (hQ : DifferentiableAt ℝ Q Z) (hR : DifferentiableAt ℝ R Z) (hQZ : Q Z ≠ 0)
    (hrel : ∀ᶠ Y in 𝓝 Z, novikovSimFirstIntegralRel α Q R Y) :
    novikovSimSKConservationODE Q R Z := by
  rw [novikovSimSKConservationODE]
  have hd1 := hasDerivAt_fun_mul (hasDerivAt_id' Z) (hasDerivAt_fun_inv hQ.hasDerivAt hQZ)
  have hd2 := hasDerivAt_fun_mul (hasDerivAt_sq hR.hasDerivAt)
    (hasDerivAt_fun_inv hQ.hasDerivAt hQZ)
  have hev : (fun Y ↦ 1 / 3 * (Y * (Q Y)⁻¹) - R Y ^ 2 * (Q Y)⁻¹) =ᶠ[𝓝 Z] fun _ ↦ α := by
    filter_upwards [hrel, hQ.continuousAt.eventually_ne hQZ] with Y hY hQY
    rw [novikovSimFirstIntegralRel] at hY; field_simp [hQY]; linarith
  have hsub := (hasDerivAt_fun_sub (hd1.const_mul (1 / 3 : ℝ)) hd2).unique
    ((hasDerivAt_const Z α).congr_of_eventuallyEq hev)
  rw [hd1.deriv, hd2.deriv]; linarith
/-- Similarity potential $\Phi(X, T) = \varphi(X T^{1/3}) - \alpha \log T$ (Remark 3.5). -/
def novikovSimPotential (α : ℝ) (φ : ℝ → ℝ) (X T : ℝ) : ℝ :=
  φ (novikovSimSKCoord X T) - α * Real.log T
@[simp, grind =] theorem novikovSimPotential_def (α : ℝ) (φ : ℝ → ℝ) (X T : ℝ) :
    novikovSimPotential α φ X T = φ (novikovSimSKCoord X T) - α * Real.log T := rfl
/-- When $\varphi'(Z) = Q(Z)^{-1}$ and $T > 0$, $\Phi_X(X, T) = q(X, T)^{-1}$. -/
theorem novikovSimPotential_deriv_X (α : ℝ) (φ Q : ℝ → ℝ) (X : ℝ) {T : ℝ} (hT : 0 < T)
    (hφ : HasDerivAt φ (Q (novikovSimSKCoord X T))⁻¹ (novikovSimSKCoord X T)) :
    deriv (fun X' ↦ novikovSimPotential α φ X' T) X = (novikovSimSKQAnsatz Q X T)⁻¹ := by
  have hc : HasDerivAt (fun X' ↦ novikovSimSKCoord X' T) (T ^ (1 / 3 : ℝ)) X := by
    simpa [novikovSimSKCoord] using (hasDerivAt_id' X).mul_const (T ^ (1 / 3 : ℝ))
  dsimp only [novikovSimPotential]
  rw [((hasDerivAt_scomp hc hφ).sub_const (α * Real.log T)).deriv, novikovSimSKQAnsatz,
    show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, mul_inv, Real.rpow_neg hT.le, inv_inv, mul_comm]
/-- When $\varphi'(Z) = Q(Z)^{-1}$, $\alpha Q(Z) = Z / 3 - R(Z)^2$, $Q(Z) \neq 0$, and $T > 0$,
$\Phi_T / \Phi_X = r(X, T)^2 = T^{-4/3} R(Z)^2$. -/
theorem novikovSimPotential_deriv_T_div_deriv_X (α : ℝ) (φ Q R : ℝ → ℝ) (X : ℝ) {T : ℝ}
    (hT : 0 < T) (hQZ : Q (novikovSimSKCoord X T) ≠ 0)
    (hrel : novikovSimFirstIntegralRel α Q R (novikovSimSKCoord X T))
    (hφ : HasDerivAt φ (Q (novikovSimSKCoord X T))⁻¹ (novikovSimSKCoord X T)) :
    deriv (fun T' ↦ novikovSimPotential α φ X T') T /
      deriv (fun X' ↦ novikovSimPotential α φ X' T) X = novikovSimSKRAnsatz R X T ^ 2 := by
  set Z := novikovSimSKCoord X T
  have hc : HasDerivAt (fun T' ↦ novikovSimSKCoord X T')
      (X * ((1 / 3 : ℝ) * T ^ (1 / 3 - 1 : ℝ))) T :=
    (Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul X
  have hdT := hasDerivAt_fun_sub (hasDerivAt_scomp hc hφ)
    ((Real.hasDerivAt_log hT.ne').const_mul α)
  rw [novikovSimPotential_deriv_X α φ Q X hT hφ]
  dsimp only [novikovSimPotential]
  rw [hdT.deriv, novikovSimSKQAnsatz,
    novikovSimSKRAnsatz, show novikovSimSKCoord X T = Z from rfl]
  have hZ : X * ((1 / 3 : ℝ) * T ^ (1 / 3 - 1 : ℝ)) = Z / 3 * T⁻¹ := by
    dsimp only [Z, novikovSimSKCoord]
    rw [show (1 / 3 - 1 : ℝ) = (1 / 3 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hT, Real.rpow_neg_one]
    ring
  have hpow : (T ^ (-2 / 3 : ℝ)) ^ 2 = T⁻¹ * T ^ (-1 / 3 : ℝ) := by
    rw [sq, ← Real.rpow_add hT, ← Real.rpow_neg_one, ← Real.rpow_add hT]; congr 1; ring
  rw [hZ, mul_pow, hpow]; rw [novikovSimFirstIntegralRel] at hrel
  field_simp [hQZ, hT.ne', (Real.rpow_pos_of_pos hT (-1 / 3 : ℝ)).ne']; linarith
/-- Reduced second negative Sawada–Kotera equation
$\frac{(Q^{1/2})_{ZZ}}{Q^{1/2}} + \frac{1}{Q^2} = \frac{R_{ZZ} + 1}{R}$. -/
def novikovSimSKSecondODE (Q R : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) + 1 / Q Z ^ 2 =
    (deriv (deriv R) Z + 1) / R Z
theorem novikovSimSKSecondODE_iff (Q R : ℝ → ℝ) (Z : ℝ) :
    novikovSimSKSecondODE Q R Z ↔
      deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) + 1 / Q Z ^ 2 =
        (deriv (deriv R) Z + 1) / R Z := Iff.rfl
/-- Right-hand side of the second-order ODE for $R(Z)$. -/
def novikovSimSecondOrderRRHS (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) : ℝ :=
  1 / (R Z ^ 2 - 1 / 3 * Z) *
    (R Z * deriv R Z ^ 2 - R Z ^ 2 / Z * deriv R Z + 3 / Z * R Z ^ 4 - 2 * R Z ^ 2 +
      (1 / 12 - 3 * α ^ 2) / Z * R Z + 1 / 3 * Z)
theorem novikovSimSecondOrderRRHS_def (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimSecondOrderRRHS α R Z =
      1 / (R Z ^ 2 - 1 / 3 * Z) *
        (R Z * deriv R Z ^ 2 - R Z ^ 2 / Z * deriv R Z + 3 / Z * R Z ^ 4 - 2 * R Z ^ 2 +
          (1 / 12 - 3 * α ^ 2) / Z * R Z + 1 / 3 * Z) := rfl
/-- Second-order ODE $R_{ZZ} = \mathrm{novikovSimSecondOrderRRHS}(\alpha, R, Z)$. -/
def novikovSimSecondOrderRODE (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv R) Z = novikovSimSecondOrderRRHS α R Z
theorem novikovSimSecondOrderRODE_iff (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimSecondOrderRODE α R Z ↔ deriv (deriv R) Z = novikovSimSecondOrderRRHS α R Z :=
  Iff.rfl
/-- Identity $\frac{(\sqrt{Q})''(Z)}{\sqrt{Q(Z)}} = \frac{2 Q(Z) Q''(Z) - Q'(Z)^2}{4 Q(Z)^2}$ for
positive twice-differentiable $Q$ near $Z$. -/
theorem novikovSimSqrt_second_deriv_div (Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) =
      (2 * Q Z * deriv (deriv Q) Z - deriv Q Z ^ 2) / (4 * Q Z ^ 2) := by
  have hQZ : 0 < Q Z := hQpos.self_of_nhds
  have hev : deriv (fun Y ↦ Real.sqrt (Q Y)) =ᶠ[𝓝 Z]
      fun Y ↦ deriv Q Y / (2 * Real.sqrt (Q Y)) := by
    filter_upwards [hQpos, hQ1] with Y hYpos hY1 using (hY1.hasDerivAt.sqrt hYpos.ne').deriv
  have hd_den := (hQ1.self_of_nhds.hasDerivAt.sqrt hQZ.ne').const_mul 2
  have hd2 := (hasDerivAt_fun_div hQ2.hasDerivAt hd_den (by positivity)).congr_of_eventuallyEq hev
  rw [hd2.deriv]
  set s := Real.sqrt (Q Z)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hQZ).ne'
  have hsq : Q Z = s ^ 2 := (Real.sq_sqrt hQZ.le).symm
  rw [hsq]; field_simp [hs_ne]; ring
/-- First derivative $Q_Z = \alpha^{-1}(\tfrac{1}{3} - 2 R R_Z)$ of `novikovSimQFromR α R`. -/
theorem novikovSimDeriv_qFromR (α : ℝ) (R : ℝ → ℝ) (Z : ℝ) (hR : DifferentiableAt ℝ R Z) :
    deriv (novikovSimQFromR α R) Z = (1 / 3 - 2 * R Z * deriv R Z) / α :=
  ((hasDerivAt_fun_sub ((hasDerivAt_id' Z).div_const 3)
    (hasDerivAt_sq hR.hasDerivAt)).div_const α).deriv
/-- Second derivative $Q_{ZZ} = -2 \alpha^{-1}(R R_{ZZ} + R_Z^2)$ of `novikovSimQFromR α R`. -/
theorem novikovSimDeriv2_qFromR (α : ℝ) (R : ℝ → ℝ) (Z : ℝ)
    (hR1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y) (hR2 : DifferentiableAt ℝ (deriv R) Z) :
    deriv (deriv (novikovSimQFromR α R)) Z =
      -2 * (R Z * deriv (deriv R) Z + deriv R Z ^ 2) / α := by
  have hev : deriv (novikovSimQFromR α R) =ᶠ[𝓝 Z] fun Y ↦ (1 / 3 - 2 * R Y * deriv R Y) / α := by
    filter_upwards [hR1] with Y hY using novikovSimDeriv_qFromR α R Y hY
  exact (((hasDerivAt_fun_sub (hasDerivAt_const Z (1 / 3 : ℝ))
    (hasDerivAt_fun_mul (hR1.self_of_nhds.hasDerivAt.const_mul 2)
      hR2.hasDerivAt)).div_const α).congr_deriv (by ring) |>.congr_of_eventuallyEq hev).deriv
/-- With $Q = (\tfrac{1}{3} Z - R^2) / \alpha > 0$, $\alpha \neq 0$, $Z \neq 0$, and $R(Z) \neq 0$,
`novikovSimSKSecondODE Q R Z` holds iff `novikovSimSecondOrderRODE α R Z`. -/
theorem novikovSimSKSecondODE_iff_secondOrderRODE {α : ℝ} (hα : α ≠ 0) (R : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hRZ : R Z ≠ 0) (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < novikovSimQFromR α R Y)
    (hR1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y) (hR2 : DifferentiableAt ℝ (deriv R) Z) :
    novikovSimSKSecondODE (novikovSimQFromR α R) R Z ↔ novikovSimSecondOrderRODE α R Z := by
  have hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (novikovSimQFromR α R) Y := by
    filter_upwards [hR1] with Y hY using
      ((differentiableAt_id.div_const 3).sub (hY.pow 2)).div_const α
  have hev : deriv (novikovSimQFromR α R) =ᶠ[𝓝 Z] fun Y ↦ (1 / 3 - 2 * R Y * deriv R Y) / α := by
    filter_upwards [hR1] with Y hY using novikovSimDeriv_qFromR α R Y hY
  have hQ2 := (((differentiableAt_const (1 / 3 : ℝ)).sub
    ((hR1.self_of_nhds.const_mul 2).mul hR2)).div_const α).congr_of_eventuallyEq hev
  have h3R_ne : 3 * R Z ^ 2 - Z ≠ 0 := fun h0 ↦ hQpos.self_of_nhds.ne'
    (by rw [novikovSimQFromR, show Z / 3 - R Z ^ 2 = -(3 * R Z ^ 2 - Z) / 3 by ring, h0]; ring)
  rw [novikovSimSKSecondODE, novikovSimSecondOrderRODE, novikovSimSecondOrderRRHS,
    novikovSimSqrt_second_deriv_div _ Z hQpos hQ1 hQ2,
    novikovSimDeriv_qFromR α R Z hR1.self_of_nhds, novikovSimDeriv2_qFromR α R Z hR1 hR2,
    novikovSimQFromR, show Z / 3 - R Z ^ 2 = -(3 * R Z ^ 2 - Z) / 3 by ring,
    show R Z ^ 2 - 1 / 3 * Z = (3 * R Z ^ 2 - Z) / 3 by ring]
  constructor <;> intro h <;> { field_simp [hα, hZ, hRZ, h3R_ne] at h ⊢; linarith }

/-! ### 2. Equivalence with Painlevé V (Lemma 3.6) -/
/-- Painlevé V independent variable $\zeta = (4 Z / 3)^{3/2}$. -/
def novikovSimPainleveVCoord (Z : ℝ) : ℝ := (4 * Z / 3) ^ (3 / 2 : ℝ)
@[simp, grind =] theorem novikovSimPainleveVCoord_def (Z : ℝ) :
    novikovSimPainleveVCoord Z = (4 * Z / 3) ^ (3 / 2 : ℝ) := rfl
/-- Inverse coordinate transformation $Z = \tfrac{3}{4} \zeta^{2/3}$ from $\zeta$ to $Z$. -/
def novikovSimPainleveVInvCoord (ζ : ℝ) : ℝ := 3 / 4 * ζ ^ (2 / 3 : ℝ)
@[simp, grind =] theorem novikovSimPainleveVInvCoord_def (ζ : ℝ) :
    novikovSimPainleveVInvCoord ζ = 3 / 4 * ζ ^ (2 / 3 : ℝ) := rfl
/-- `novikovSimPainleveVInvCoord` is left inverse to `novikovSimPainleveVCoord` on $[0, \infty)$. -/
theorem novikovSimPainleveVInvCoord_coord {Z : ℝ} (hZ : 0 ≤ Z) :
    novikovSimPainleveVInvCoord (novikovSimPainleveVCoord Z) = Z := by
  rw [novikovSimPainleveVInvCoord, novikovSimPainleveVCoord,
    ← Real.rpow_mul (by positivity : 0 ≤ 4 * Z / 3),
    show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by ring, Real.rpow_one]; ring
/-- `novikovSimPainleveVCoord` is left inverse to `novikovSimPainleveVInvCoord` on $[0, \infty)$. -/
theorem novikovSimPainleveVCoord_invCoord {ζ : ℝ} (hζ : 0 ≤ ζ) :
    novikovSimPainleveVCoord (novikovSimPainleveVInvCoord ζ) = ζ := by
  rw [novikovSimPainleveVCoord, novikovSimPainleveVInvCoord,
    show 4 * (3 / 4 * ζ ^ (2 / 3 : ℝ)) / 3 = ζ ^ (2 / 3 : ℝ) by ring,
    ← Real.rpow_mul hζ, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by ring, Real.rpow_one]
/-- Möbius map $R(Z) = \sqrt{Z / 3}\,\frac{1 + w((4 Z / 3)^{3/2})}{1 - w((4 Z / 3)^{3/2})}$. -/
def novikovSimRFromPainleveV (w : ℝ → ℝ) (Z : ℝ) : ℝ :=
  Real.sqrt (Z / 3) * ((1 + w (novikovSimPainleveVCoord Z)) / (1 - w (novikovSimPainleveVCoord Z)))
theorem novikovSimRFromPainleveV_def (w : ℝ → ℝ) (Z : ℝ) :
    novikovSimRFromPainleveV w Z = Real.sqrt (Z / 3) *
      ((1 + w (novikovSimPainleveVCoord Z)) / (1 - w (novikovSimPainleveVCoord Z))) := rfl
/-- General four-parameter Painlevé V equation in $\zeta$. -/
def novikovSimPainleveVGeneralODE (α_tilde β_tilde γ_tilde δ_tilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    Prop :=
  deriv (deriv w) ζ =
    (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
      (w ζ - 1) ^ 2 / ζ ^ 2 * (α_tilde * w ζ + β_tilde / w ζ) +
      γ_tilde * w ζ / ζ + δ_tilde * w ζ * (w ζ + 1) / (w ζ - 1)
theorem novikovSimPainleveVGeneralODE_iff
    (α_tilde β_tilde γ_tilde δ_tilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    novikovSimPainleveVGeneralODE α_tilde β_tilde γ_tilde δ_tilde w ζ ↔
      deriv (deriv w) ζ =
        (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
          (w ζ - 1) ^ 2 / ζ ^ 2 * (α_tilde * w ζ + β_tilde / w ζ) +
          γ_tilde * w ζ / ζ + δ_tilde * w ζ * (w ζ + 1) / (w ζ - 1) := Iff.rfl
/-- Exact equivalence between `novikovSimPainleveVGeneralODE` and `painleveVRHS`. -/
theorem novikovSimPainleveVGeneralODE_iff_painleveVRHS
    (α_tilde β_tilde γ_tilde δ_tilde : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    novikovSimPainleveVGeneralODE α_tilde β_tilde γ_tilde δ_tilde w ζ ↔
      deriv (deriv w) ζ = painleveVRHS α_tilde β_tilde γ_tilde δ_tilde w ζ := by
  rw [novikovSimPainleveVGeneralODE_iff, painleveVRHS_def]
/-- Equivalence between `IsPainleveVSolOn` and pointwise `novikovSimPainleveVGeneralODE`. -/
theorem isPainleveVSolOn_iff_novikovSimPainleveVGeneralODE
    (α_tilde β_tilde γ_tilde δ_tilde : ℝ) (w : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveVSolOn α_tilde β_tilde γ_tilde δ_tilde w S ↔
      ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ w ζ ≠ 1 ∧ DifferentiableAt ℝ w ζ ∧
        DifferentiableAt ℝ (deriv w) ζ ∧
        novikovSimPainleveVGeneralODE α_tilde β_tilde γ_tilde δ_tilde w ζ := by
  simp only [isPainleveVSolOn_iff, novikovSimPainleveVGeneralODE_iff_painleveVRHS]
/-- Specialized Painlevé V ODE with parameters
$(\tilde{\alpha}, \tilde{\beta}, \tilde{\gamma}, \tilde{\delta}) =
(\tfrac{1}{2}\alpha^2, -\tfrac{1}{2}\alpha^2, 1, 0)$. -/
def novikovSimPainleveVODE (α : ℝ) (w : ℝ → ℝ) (ζ : ℝ) : Prop :=
  deriv (deriv w) ζ =
    (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
      (w ζ - 1) ^ 2 / ζ ^ 2 * (1 / 2 * α ^ 2 * w ζ - 1 / 2 * α ^ 2 / w ζ) + w ζ / ζ
theorem novikovSimPainleveVODE_iff (α : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    novikovSimPainleveVODE α w ζ ↔
      deriv (deriv w) ζ =
        (1 / (2 * w ζ) + 1 / (w ζ - 1)) * deriv w ζ ^ 2 - deriv w ζ / ζ +
          (w ζ - 1) ^ 2 / ζ ^ 2 * (1 / 2 * α ^ 2 * w ζ - 1 / 2 * α ^ 2 / w ζ) + w ζ / ζ :=
  Iff.rfl
/-- Equivalence between `novikovSimPainleveVODE α` and `novikovSimPainleveVGeneralODE`. -/
theorem novikovSimPainleveVODE_iff_general (α : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    novikovSimPainleveVODE α w ζ ↔
      novikovSimPainleveVGeneralODE (1 / 2 * α ^ 2) (-1 / 2 * α ^ 2) 1 0 w ζ := by
  rw [novikovSimPainleveVODE, novikovSimPainleveVGeneralODE]; ring_nf
/-- Partial-fraction identity $\frac{1}{2 w} + \frac{1}{w - 1} = \frac{3 w - 1}{2 w (w - 1)}$. -/
theorem novikovSimPainleveV_coeff_add_eq {w : ℝ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    1 / (2 * w) + 1 / (w - 1) = (3 * w - 1) / (2 * w * (w - 1)) := by
  field_simp [hw0, sub_ne_zero.mpr hw1]; ring
private theorem sqrt_four_mul_div_three (Z : ℝ) :
    Real.sqrt (4 * Z / 3) = 2 * Real.sqrt (Z / 3) := by
  rw [show 4 * Z / 3 = 4 * (Z / 3) by ring, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
private theorem hasDerivAt_novikovSimPainleveVCoord {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt novikovSimPainleveVCoord (4 * Real.sqrt (Z / 3)) Z := by
  refine ((((hasDerivAt_id' Z).const_mul 4).div_const 3).rpow_const (p := (3 / 2 : ℝ))
    (Or.inl (by positivity))).congr_deriv ?_
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow, sqrt_four_mul_div_three]; ring
private theorem novikovSimPainleveVCoord_eq_eight_mul_sqrt_cube {Z : ℝ} (hZ : 0 < Z) :
    novikovSimPainleveVCoord Z = 8 * Real.sqrt (Z / 3) ^ 3 := by
  rw [novikovSimPainleveVCoord, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    sqrt_four_mul_div_three]; ring
private theorem hasDerivAt_sqrt_div_three_and_mobius (w : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hw1 : w (novikovSimPainleveVCoord Z) ≠ 1)
    (hw : DifferentiableAt ℝ w (novikovSimPainleveVCoord Z)) :
    HasDerivAt (fun Y ↦ Real.sqrt (Y / 3)) (1 / (6 * Real.sqrt (Z / 3))) Z ∧
      HasDerivAt (fun Y ↦ (1 + w (novikovSimPainleveVCoord Y)) /
          (1 - w (novikovSimPainleveVCoord Y)))
        (8 * Real.sqrt (Z / 3) * deriv w (novikovSimPainleveVCoord Z) /
          (1 - w (novikovSimPainleveVCoord Z)) ^ 2) Z := by
  set s := Real.sqrt (Z / 3); set ζ := novikovSimPainleveVCoord Z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have h1w : 1 - w ζ ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hW := hw.hasDerivAt.comp Z (hasDerivAt_novikovSimPainleveVCoord hZ)
  refine ⟨(((hasDerivAt_id' Z).div_const 3).sqrt (by positivity)).congr_deriv
    (by change (1 / 3 : ℝ) / (2 * s) = 1 / (6 * s); field_simp [hs_pos.ne']; ring), ?_⟩
  refine (hasDerivAt_fun_div (hW.const_add 1) (hW.const_sub 1) h1w).congr_deriv ?_
  change (deriv w ζ * (4 * s) * (1 - w ζ) - (1 + w ζ) * -(deriv w ζ * (4 * s))) /
    (1 - w ζ) ^ 2 = _
  field_simp [h1w]; ring
/-- First derivative of `novikovSimRFromPainleveV w` for $Z > 0$. -/
theorem novikovSimDeriv_rFromPainleveV (w : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hw1 : w (novikovSimPainleveVCoord Z) ≠ 1)
    (hw : DifferentiableAt ℝ w (novikovSimPainleveVCoord Z)) :
    let s := Real.sqrt (Z / 3)
    let ζ := novikovSimPainleveVCoord Z
    deriv (novikovSimRFromPainleveV w) Z =
      1 / (6 * s) * ((1 + w ζ) / (1 - w ζ)) + 8 * s ^ 2 * deriv w ζ / (1 - w ζ) ^ 2 := by
  dsimp only; rcases hasDerivAt_sqrt_div_three_and_mobius w hZ hw1 hw with ⟨hs, hmob⟩
  have hs_pos : 0 < Real.sqrt (Z / 3) := Real.sqrt_pos.mpr (by positivity)
  have h1w : 1 - w (novikovSimPainleveVCoord Z) ≠ 0 := sub_ne_zero.mpr hw1.symm
  refine ((hasDerivAt_fun_mul hs hmob).congr_deriv ?_).deriv
  field_simp [hs_pos.ne', h1w]
/-- For $Z > 0$ and $\zeta = (4 Z / 3)^{3/2}$ with $w(\zeta) \neq 0, 1$,
$R = \mathrm{novikovSimRFromPainleveV}(w)$ satisfies `novikovSimSecondOrderRODE α R Z` iff $w$
satisfies `novikovSimPainleveVODE α w ζ` (Lemma 3.6). -/
theorem novikovSimSecondOrderRODE_rFromPainleveV_iff (α : ℝ) (w : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (hw0 : w (novikovSimPainleveVCoord Z) ≠ 0)
    (hw1 : ∀ᶠ Y in 𝓝 Z, w (novikovSimPainleveVCoord Y) ≠ 1)
    (hw_diff1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ w (novikovSimPainleveVCoord Y))
    (hw_diff2 : DifferentiableAt ℝ (deriv w) (novikovSimPainleveVCoord Z)) :
    novikovSimSecondOrderRODE α (novikovSimRFromPainleveV w) Z ↔
      novikovSimPainleveVODE α w (novikovSimPainleveVCoord Z) := by
  rcases hasDerivAt_sqrt_div_three_and_mobius w hZ hw1.self_of_nhds hw_diff1.self_of_nhds with
    ⟨hs_d, hmob⟩
  have hev : deriv (novikovSimRFromPainleveV w) =ᶠ[𝓝 Z] fun Y ↦
      1 / (6 * Real.sqrt (Y / 3)) *
        ((1 + w (novikovSimPainleveVCoord Y)) / (1 - w (novikovSimPainleveVCoord Y))) +
      8 * (Y / 3) * deriv w (novikovSimPainleveVCoord Y) /
        (1 - w (novikovSimPainleveVCoord Y)) ^ 2 := by
    filter_upwards [eventually_gt_nhds hZ, hw1, hw_diff1] with Y hY hYw1 hYdiff
    rw [novikovSimDeriv_rFromPainleveV w hY hYw1 hYdiff, Real.sq_sqrt (by positivity)]
  have hcoord_d := hasDerivAt_novikovSimPainleveVCoord hZ
  set s := Real.sqrt (Z / 3); set ζ := novikovSimPainleveVCoord Z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hZ_eq : Z = 3 * s ^ 2 := by have := Real.sq_sqrt (by positivity : 0 ≤ Z / 3); linarith
  have hζ_eq : ζ = 8 * s ^ 3 := novikovSimPainleveVCoord_eq_eight_mul_sqrt_cube hZ
  have hw1Z : w ζ ≠ 1 := hw1.self_of_nhds
  have h1w : 1 - w ζ ≠ 0 := sub_ne_zero.mpr hw1Z.symm
  have hW := hasDerivAt_fun_comp hw_diff1.self_of_nhds.hasDerivAt hcoord_d
  have hW' := hasDerivAt_fun_comp hw_diff2.hasDerivAt hcoord_d
  have hinv : HasDerivAt (fun Y ↦ 1 / (6 * Real.sqrt (Y / 3))) (-1 / (36 * s ^ 3)) Z :=
    (hasDerivAt_fun_div (hasDerivAt_const Z (1 : ℝ)) (hs_d.const_mul 6)
      (by positivity)).congr_deriv
      (by change (0 * (6 * s) - 1 * (6 * (1 / (6 * s)))) / (6 * s) ^ 2 = _
          field_simp [hs_pos.ne']; ring)
  have hnum : HasDerivAt (fun Y ↦ 8 * (Y / 3) * deriv w (novikovSimPainleveVCoord Y))
      (8 / 3 * deriv w ζ + 32 * s ^ 3 * deriv (deriv w) ζ) Z :=
    (hasDerivAt_fun_mul (((hasDerivAt_id' Z).div_const 3).const_mul 8) hW').congr_deriv
      (by change 8 * (1 / 3) * deriv w ζ + 8 * (Z / 3) * (deriv (deriv w) ζ * (4 * s)) = _
          rw [hZ_eq]; ring)
  have hterm2 : HasDerivAt
      (fun Y ↦ 8 * (Y / 3) * deriv w (novikovSimPainleveVCoord Y) /
        (1 - w (novikovSimPainleveVCoord Y)) ^ 2)
      (((8 / 3 * deriv w ζ + 32 * s ^ 3 * deriv (deriv w) ζ) * (1 - w ζ) +
        64 * s ^ 3 * deriv w ζ ^ 2) / (1 - w ζ) ^ 3) Z := by
    refine (hasDerivAt_fun_div hnum (hasDerivAt_sq (hW.const_sub 1))
      (pow_ne_zero 2 h1w)).congr_deriv ?_
    change ((8 / 3 * deriv w ζ + 32 * s ^ 3 * deriv (deriv w) ζ) * (1 - w ζ) ^ 2 -
      8 * (Z / 3) * deriv w ζ * (2 * (1 - w ζ) * -(deriv w ζ * (4 * s)))) /
      ((1 - w ζ) ^ 2) ^ 2 = _
    rw [hZ_eq]; field_simp [h1w]; ring
  have hd2 := (hasDerivAt_fun_add (hasDerivAt_fun_mul hinv hmob) hterm2).congr_of_eventuallyEq hev
  have hd1 := novikovSimDeriv_rFromPainleveV w hZ hw1Z hw_diff1.self_of_nhds
  dsimp only at hd1
  rw [novikovSimSecondOrderRODE, novikovSimSecondOrderRRHS, novikovSimPainleveVODE, hd2.deriv,
    hd1, novikovSimRFromPainleveV_def, show Real.sqrt (Z / 3) = s from rfl,
    show novikovSimPainleveVCoord Z = ζ from rfl]
  set wZ := w ζ; set dwZ := deriv w ζ; set d2wZ := deriv (deriv w) ζ
  have hdiff_eq : (s * ((1 + wZ) / (1 - wZ))) ^ 2 - 1 / 3 * Z =
      4 * s ^ 2 * wZ / (1 - wZ) ^ 2 := by rw [hZ_eq]; field_simp [h1w]; ring
  rw [hdiff_eq, show wZ - 1 = -(1 - wZ) by ring, hZ_eq, hζ_eq]
  have hZ3_ne : (3 * s ^ 2 : ℝ) ≠ 0 := by positivity
  have hζ8_ne : (8 * s ^ 3 : ℝ) ≠ 0 := by positivity
  have h4sw_ne : 4 * s ^ 2 * wZ ≠ 0 := mul_ne_zero (by positivity) hw0
  constructor <;> intro h <;>
    { field_simp [hs_pos.ne', hw0, h1w, hZ3_ne, hζ8_ne, h4sw_ne] at h ⊢; linarith }

/-! ### 3. Correspondence with Negative Kaup–Kupershmidt Painlevé III ODE and Bäcklund Maps -/
/-- General four-parameter Painlevé III equation in $\eta$. -/
def novikovSimPainleveIIIODE (α_hat β_hat γ_hat δ_hat : ℝ) (w_hat : ℝ → ℝ) (η : ℝ) : Prop :=
  deriv (deriv w_hat) η =
    deriv w_hat η ^ 2 / w_hat η - deriv w_hat η / η +
      (α_hat * w_hat η ^ 2 + β_hat) / η + γ_hat * w_hat η ^ 3 + δ_hat / w_hat η
theorem novikovSimPainleveIIIODE_iff (α_hat β_hat γ_hat δ_hat : ℝ) (w_hat : ℝ → ℝ) (η : ℝ) :
    novikovSimPainleveIIIODE α_hat β_hat γ_hat δ_hat w_hat η ↔
      deriv (deriv w_hat) η =
        deriv w_hat η ^ 2 / w_hat η - deriv w_hat η / η +
          (α_hat * w_hat η ^ 2 + β_hat) / η + γ_hat * w_hat η ^ 3 + δ_hat / w_hat η := Iff.rfl
/-- Exact equivalence between `novikovSimPainleveIIIODE` and `painleveIIIRHS`. -/
theorem novikovSimPainleveIIIODE_iff_painleveIIIRHS
    (α_hat β_hat γ_hat δ_hat : ℝ) (w_hat : ℝ → ℝ) (η : ℝ) :
    novikovSimPainleveIIIODE α_hat β_hat γ_hat δ_hat w_hat η ↔
      deriv (deriv w_hat) η = painleveIIIRHS α_hat β_hat γ_hat δ_hat w_hat η := by
  rw [novikovSimPainleveIIIODE_iff, painleveIIIRHS_def]
/-- Equivalence between `IsPainleveIIISolOn` and pointwise `novikovSimPainleveIIIODE`. -/
theorem isPainleveIIISolOn_iff_novikovSimPainleveIIIODE
    (α_hat β_hat γ_hat δ_hat : ℝ) (w_hat : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveIIISolOn α_hat β_hat γ_hat δ_hat w_hat S ↔
      ∀ η ∈ S, η ≠ 0 ∧ w_hat η ≠ 0 ∧ DifferentiableAt ℝ w_hat η ∧
        DifferentiableAt ℝ (deriv w_hat) η ∧
        novikovSimPainleveIIIODE α_hat β_hat γ_hat δ_hat w_hat η := by
  simp only [isPainleveIIISolOn_iff, novikovSimPainleveIIIODE_iff_painleveIIIRHS]
/-- Scaling similarity ansatz $p(X, T) = T^{-1/3} P(X T^{1/3})$ for negative Kaup–Kupershmidt. -/
def novikovSimKKPAnsatz (P : ℝ → ℝ) (X T : ℝ) : ℝ :=
  T ^ (-1 / 3 : ℝ) * P (novikovSimSKCoord X T)
@[simp, grind =] theorem novikovSimKKPAnsatz_def (P : ℝ → ℝ) (X T : ℝ) :
    novikovSimKKPAnsatz P X T = T ^ (-1 / 3 : ℝ) * P (novikovSimSKCoord X T) := rfl
/-- Second-order ODE $P_{ZZ} = P_Z^2 / P - P_Z / Z + (3 P^3 + a) / Z - 1 / P$. -/
def novikovSimKKPainleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv P) Z = deriv P Z ^ 2 / P Z - deriv P Z / Z + (3 * P Z ^ 3 + a) / Z - 1 / P Z
theorem novikovSimKKPainleveIIIODE_iff (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimKKPainleveIIIODE a P Z ↔
      deriv (deriv P) Z = deriv P Z ^ 2 / P Z - deriv P Z / Z + (3 * P Z ^ 3 + a) / Z - 1 / P Z :=
  Iff.rfl
/-- Painlevé III independent variable $\eta = 4 (Z / 3)^{3/4}$. -/
def novikovSimEtaCoord (Z : ℝ) : ℝ := 4 * (Z / 3) ^ (3 / 4 : ℝ)
@[simp, grind =] theorem novikovSimEtaCoord_def (Z : ℝ) :
    novikovSimEtaCoord Z = 4 * (Z / 3) ^ (3 / 4 : ℝ) := rfl
/-- Inverse coordinate transformation $Z = 3 (\eta / 4)^{4/3}$ from $\eta$ to $Z$. -/
def novikovSimZFromEta (η : ℝ) : ℝ := 3 * (η / 4) ^ (4 / 3 : ℝ)
@[simp, grind =] theorem novikovSimZFromEta_def (η : ℝ) :
    novikovSimZFromEta η = 3 * (η / 4) ^ (4 / 3 : ℝ) := rfl
/-- `novikovSimZFromEta` is left inverse to `novikovSimEtaCoord` on $[0, \infty)$. -/
theorem novikovSimZFromEta_etaCoord {Z : ℝ} (hZ : 0 ≤ Z) :
    novikovSimZFromEta (novikovSimEtaCoord Z) = Z := by
  rw [novikovSimZFromEta, novikovSimEtaCoord,
    show 4 * (Z / 3) ^ (3 / 4 : ℝ) / 4 = (Z / 3) ^ (3 / 4 : ℝ) by ring,
    ← Real.rpow_mul (by positivity : 0 ≤ Z / 3),
    show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by ring, Real.rpow_one]; ring
/-- `novikovSimEtaCoord` is left inverse to `novikovSimZFromEta` on $[0, \infty)$. -/
theorem novikovSimEtaCoord_zFromEta {η : ℝ} (hη : 0 ≤ η) :
    novikovSimEtaCoord (novikovSimZFromEta η) = η := by
  rw [novikovSimEtaCoord, novikovSimZFromEta,
    show 3 * (η / 4) ^ (4 / 3 : ℝ) / 3 = (η / 4) ^ (4 / 3 : ℝ) by ring,
    ← Real.rpow_mul (by positivity : 0 ≤ η / 4),
    show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by ring, Real.rpow_one]; ring
/-- Shared coordinate-power identities for $q = (Z / 3)^{1/4}$ and $\eta = 4 (Z / 3)^{3/4}$
($Z > 0$). -/
theorem novikovSimEtaCoord_quarter_powers {Z : ℝ} (hZ : 0 < Z) :
    let q := (Z / 3) ^ (1 / 4 : ℝ)
    0 < q ∧ Z = 3 * q ^ 4 ∧ novikovSimEtaCoord Z = 4 * q ^ 3 ∧
      (Z / 3) ^ (-1 / 4 : ℝ) = q⁻¹ ∧ (Z / 3) ^ (-3 / 4 : ℝ) = (q ^ 3)⁻¹ := by
  dsimp only; set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hZ3 : 0 ≤ Z / 3 := by positivity
  have hq4 : q ^ 4 = Z / 3 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
      Real.rpow_one]
  have hq3 : (Z / 3) ^ (3 / 4 : ℝ) = q ^ 3 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3, show (1 / 4 : ℝ) * (3 : ℕ) = 3 / 4 by norm_num]
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, by linarith, by rw [novikovSimEtaCoord, hq3],
    ?_, ?_⟩
  · dsimp only [q]; rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hZ3]
  · rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.rpow_neg hZ3, hq3]
/-- Derivative $\frac{\mathrm{d}\eta}{\mathrm{d}Z} = (Z / 3)^{-1/4}$ of `novikovSimEtaCoord`
($Z > 0$). -/
theorem hasDerivAt_novikovSimEtaCoord {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt novikovSimEtaCoord ((Z / 3) ^ (-1 / 4 : ℝ)) Z :=
  ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (3 / 4 : ℝ))
    (Or.inl (by positivity))).const_mul 4).congr_deriv
    (by rw [show (3 / 4 - 1 : ℝ) = -1 / 4 by ring]; ring)
/-- Consistency $\eta = \sqrt{2 \zeta}$ between $\eta$ and $\zeta$ for $Z \ge 0$. -/
theorem novikovSimEtaCoord_eq_sqrt_two_mul_painleveVCoord {Z : ℝ} (hZ : 0 ≤ Z) :
    novikovSimEtaCoord Z = Real.sqrt (2 * novikovSimPainleveVCoord Z) := by
  have h1 : (4 * Z / 3) ^ (3 / 2 : ℝ) = 8 * ((Z / 3) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [show 4 * Z / 3 = 4 * (Z / 3) by ring, Real.mul_rpow (by norm_num) (by positivity),
      show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num,
      ← Real.rpow_natCast ((Z / 3) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 by norm_num]
  rw [novikovSimEtaCoord, novikovSimPainleveVCoord, h1,
    show 2 * (8 * ((Z / 3) ^ (3 / 4 : ℝ)) ^ 2) = (4 * (Z / 3) ^ (3 / 4 : ℝ)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
/-- Dependent-variable transformation $P(Z) = (Z / 3)^{1/4} \hat{w}(4 (Z / 3)^{3/4})$. -/
def novikovSimPFromHatW (w_hat : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (Z / 3) ^ (1 / 4 : ℝ) * w_hat (novikovSimEtaCoord Z)
@[simp, grind =] theorem novikovSimPFromHatW_def (w_hat : ℝ → ℝ) (Z : ℝ) :
    novikovSimPFromHatW w_hat Z = (Z / 3) ^ (1 / 4 : ℝ) * w_hat (novikovSimEtaCoord Z) := rfl
/-- Inverse transformation $\hat{w}(\eta) = (Z / 3)^{-1/4} P(Z)$ evaluated at $Z$. -/
def novikovSimHatWFromP (P : ℝ → ℝ) (Z : ℝ) : ℝ := (Z / 3) ^ (-1 / 4 : ℝ) * P Z
@[simp, grind =] theorem novikovSimHatWFromP_def (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimHatWFromP P Z = (Z / 3) ^ (-1 / 4 : ℝ) * P Z := rfl
/-- Equivalence between `novikovSimKKPainleveIIIODE a (novikovSimPFromHatW w_hat) Z` and
`novikovSimPainleveIIIODE 0 (4 / 3 * a) 1 (-1) w_hat η` for $Z > 0$ with $\hat{w}(\eta) \neq 0$. -/
theorem novikovSimKKPainleveIIIODE_iff_painleveIIIODE (a : ℝ) (w_hat : ℝ → ℝ) {Z : ℝ}
    (hZ : 0 < Z) (hw0 : w_hat (novikovSimEtaCoord Z) ≠ 0)
    (hw1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ w_hat (novikovSimEtaCoord Y))
    (hw2 : DifferentiableAt ℝ (deriv w_hat) (novikovSimEtaCoord Z)) :
    novikovSimKKPainleveIIIODE a (novikovSimPFromHatW w_hat) Z ↔
      novikovSimPainleveIIIODE 0 (4 / 3 * a) 1 (-1) w_hat (novikovSimEtaCoord Z) := by
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, hZ_eq, hη_eq, hqm1, hqm3⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ); set η := novikovSimEtaCoord Z
  have hP_deriv : ∀ {Y : ℝ}, 0 < Y → DifferentiableAt ℝ w_hat (novikovSimEtaCoord Y) →
      HasDerivAt (novikovSimPFromHatW w_hat)
        (1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ) * w_hat (novikovSimEtaCoord Y) +
          deriv w_hat (novikovSimEtaCoord Y)) Y := by
    intro Y hY hYw
    have hqY : HasDerivAt (fun U : ℝ ↦ (U / 3) ^ (1 / 4 : ℝ))
        (1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ)) Y :=
      (((hasDerivAt_id' Y).div_const 3).rpow_const (p := (1 / 4 : ℝ))
        (Or.inl (by positivity))).congr_deriv (by rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring]; ring)
    have hmul : (Y / 3) ^ (1 / 4 : ℝ) * (Y / 3) ^ (-1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity), show (1 / 4 + -1 / 4 : ℝ) = 0 by ring, Real.rpow_zero]
    refine (hasDerivAt_fun_mul hqY
      (hYw.hasDerivAt.comp Y (hasDerivAt_novikovSimEtaCoord hY))).congr_deriv ?_
    change 1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ) * w_hat (novikovSimEtaCoord Y) +
      (Y / 3) ^ (1 / 4 : ℝ) * (deriv w_hat (novikovSimEtaCoord Y) * (Y / 3) ^ (-1 / 4 : ℝ)) = _
    linear_combination deriv w_hat (novikovSimEtaCoord Y) * hmul
  have hev : deriv (novikovSimPFromHatW w_hat) =ᶠ[𝓝 Z] fun Y ↦
      1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ) * w_hat (novikovSimEtaCoord Y) +
        deriv w_hat (novikovSimEtaCoord Y) := by
    filter_upwards [eventually_gt_nhds hZ, hw1] with Y hY hYw using (hP_deriv hY hYw).deriv
  have hqm7 : (Z / 3) ^ (-7 / 4 : ℝ) = (q ^ 7)⁻¹ := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (7 : ℕ) = 7 / 4 by norm_num,
      show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by ring, Real.rpow_neg (by positivity)]
  have hd2_1 : HasDerivAt (fun Y : ℝ ↦ 1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ))
      (-1 / 48 * (q ^ 7)⁻¹) Z :=
    ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (-3 / 4 : ℝ))
      (Or.inl (by positivity))).const_mul (1 / 12 : ℝ)).congr_deriv
      (by rw [show (-3 / 4 - 1 : ℝ) = -7 / 4 by ring, hqm7]; ring)
  have hd2_w : HasDerivAt (fun Y ↦ w_hat (novikovSimEtaCoord Y)) (deriv w_hat η * q⁻¹) Z := by
    rw [← hqm1]; exact hw1.self_of_nhds.hasDerivAt.comp Z (hasDerivAt_novikovSimEtaCoord hZ)
  have hd2_w' : HasDerivAt (fun Y ↦ deriv w_hat (novikovSimEtaCoord Y))
      (deriv (deriv w_hat) η * q⁻¹) Z := by
    rw [← hqm1]; exact hw2.hasDerivAt.comp Z (hasDerivAt_novikovSimEtaCoord hZ)
  have hd2 := (hasDerivAt_fun_add (hasDerivAt_fun_mul hd2_1 hd2_w) hd2_w').congr_of_eventuallyEq hev
  rw [novikovSimKKPainleveIIIODE, novikovSimPainleveIIIODE, hd2.deriv,
    (hP_deriv hZ hw1.self_of_nhds).deriv, hqm3, novikovSimPFromHatW_def,
    show (Z / 3) ^ (1 / 4 : ℝ) = q from rfl, show novikovSimEtaCoord Z = η from rfl]
  set wZ := w_hat η; set dwZ := deriv w_hat η; set d2wZ := deriv (deriv w_hat) η
  rw [hZ_eq, hη_eq]
  have hZ3_ne : (3 * q ^ 4 : ℝ) ≠ 0 := by positivity
  have hη4_ne : (4 * q ^ 3 : ℝ) ≠ 0 := by positivity
  constructor <;> intro h
  · field_simp [hq_pos.ne', hw0, hZ3_ne, hη4_ne] at h ⊢
    have h0 := (mul_eq_zero.mp (show q ^ 3 * (12 * q ^ 3 * wZ * d2wZ -
      (3 * dwZ * (4 * q ^ 3 * dwZ - wZ) + 4 * a * wZ + 12 * q ^ 3 * wZ ^ 4 - 12 * q ^ 3)) = 0
      by linear_combination 1 / 1728 * h)).resolve_left (pow_ne_zero 3 hq_pos.ne')
    linarith
  · field_simp [hq_pos.ne', hw0, hZ3_ne, hη4_ne] at h ⊢
    linear_combination 1728 * q ^ 3 * h
/-- Painlevé III Bäcklund shift $w^*(\eta) = -1 / \hat{w}(\eta) +
(\hat{\beta} + 2) / (\eta (\hat{w}_\eta(\eta) - \hat{w}(\eta)^2 + 1) + \hat{w}(\eta))$. -/
def novikovSimGromakWStar (β_hat : ℝ) (w_hat : ℝ → ℝ) (η : ℝ) : ℝ :=
  -1 / w_hat η + (β_hat + 2) / (η * (deriv w_hat η - w_hat η ^ 2 + 1) + w_hat η)
theorem novikovSimGromakWStar_def (β_hat : ℝ) (w_hat : ℝ → ℝ) (η : ℝ) :
    novikovSimGromakWStar β_hat w_hat η =
      -1 / w_hat η + (β_hat + 2) / (η * (deriv w_hat η - w_hat η ^ 2 + 1) + w_hat η) := rfl
/-- Gromak auxiliary variable $v^*(\eta) = w^*_\eta(\eta) + w^*(\eta)^2 - \eta^{-1} w^*(\eta)$. -/
def novikovSimGromakVStar (w_star : ℝ → ℝ) (η : ℝ) : ℝ :=
  deriv w_star η + w_star η ^ 2 - w_star η / η
theorem novikovSimGromakVStar_def (w_star : ℝ → ℝ) (η : ℝ) :
    novikovSimGromakVStar w_star η = deriv w_star η + w_star η ^ 2 - w_star η / η := rfl
/-- Gromak Möbius transformation $w = (v^* - 1) / (v^* + 1)$ producing a Painlevé V solution. -/
def novikovSimGromakWFromVStar (v_star : ℝ) : ℝ := (v_star - 1) / (v_star + 1)
@[simp, grind =] theorem novikovSimGromakWFromVStar_def (v_star : ℝ) :
    novikovSimGromakWFromVStar v_star = (v_star - 1) / (v_star + 1) := rfl
/-- The Möbius map $(1 + w) / (1 - w)$ inverts `novikovSimGromakWFromVStar`. -/
theorem novikovSimMobius_gromakWFromVStar {v_star : ℝ} (hv : v_star + 1 ≠ 0) :
    (1 + novikovSimGromakWFromVStar v_star) / (1 - novikovSimGromakWFromVStar v_star) = v_star := by
  rw [novikovSimGromakWFromVStar,
    show 1 + (v_star - 1) / (v_star + 1) = 2 * v_star / (v_star + 1) by field_simp [hv]; ring,
    show 1 - (v_star - 1) / (v_star + 1) = 2 / (v_star + 1) by field_simp [hv]; ring]
  field_simp [hv]
/-- Gromak parameter relation $\tfrac{1}{32} (\tfrac{4}{3} a + 2)^2 = \tfrac{1}{2} \alpha^2$ iff
$a = -\tfrac{3}{2} + 3 \alpha$ or $a = -\tfrac{3}{2} - 3 \alpha$. -/
theorem novikovSimGromakParamRel (a α : ℝ) :
    1 / 32 * (4 / 3 * a + 2) ^ 2 = 1 / 2 * α ^ 2 ↔
      a = -3 / 2 + 3 * α ∨ a = -3 / 2 - 3 * α := by
  rw [show (1 / 32 * (4 / 3 * a + 2) ^ 2 = 1 / 2 * α ^ 2) ↔
    (a - (-3 / 2 + 3 * α)) * (a - (-3 / 2 - 3 * α)) = 0 by constructor <;> intro h <;> linarith,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- Forward map $R(Z) = \frac{Z (P_Z + 1)}{3 P^2} - \frac{a + 1}{3 P}$ (Proposition 3.7). -/
def novikovSimRFromKKP (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  Z * (deriv P Z + 1) / (3 * P Z ^ 2) - (a + 1) / (3 * P Z)
theorem novikovSimRFromKKP_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimRFromKKP a P Z = Z * (deriv P Z + 1) / (3 * P Z ^ 2) - (a + 1) / (3 * P Z) := rfl
/-- Inverse transformation $P(Z) = -\frac{Z R_Z + (a + 1) R}{3 R^2 - Z}$ (Proposition 3.7). -/
def novikovSimKKPFromR (a : ℝ) (R : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -(Z * deriv R Z + (a + 1) * R Z) / (3 * R Z ^ 2 - Z)
theorem novikovSimKKPFromR_def (a : ℝ) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimKKPFromR a R Z = -(Z * deriv R Z + (a + 1) * R Z) / (3 * R Z ^ 2 - Z) := rfl
/-- First derivative $R'(Z) = P(Z) - \frac{3 P(Z) R(Z) + a + 1}{Z} R(Z)$ when $P$ solves
`novikovSimKKPainleveIIIODE a P Z`. -/
theorem novikovSimDeriv_rFromKKP (a : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) (hPZ : P Z ≠ 0)
    (hP1 : DifferentiableAt ℝ P Z) (hP2 : DifferentiableAt ℝ (deriv P) Z)
    (hode : novikovSimKKPainleveIIIODE a P Z) :
    deriv (novikovSimRFromKKP a P) Z =
      P Z - (3 * P Z * novikovSimRFromKKP a P Z + (a + 1)) / Z * novikovSimRFromKKP a P Z := by
  have hd1 := hasDerivAt_fun_mul (hasDerivAt_id' Z) (hP2.hasDerivAt.add_const 1)
  have hd2 := ((hasDerivAt_sq hP1.hasDerivAt).const_mul 3).congr_deriv
    (show 3 * (2 * P Z * deriv P Z) = 6 * P Z * deriv P Z by ring)
  have hdR : HasDerivAt (novikovSimRFromKKP a P) _ Z := hasDerivAt_fun_sub
    (hasDerivAt_fun_div hd1 hd2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hPZ)))
    (hasDerivAt_fun_div (hasDerivAt_const Z (a + 1)) (hP1.hasDerivAt.const_mul 3)
      (mul_ne_zero (by norm_num) hPZ))
  rw [hdR.deriv, novikovSimRFromKKP]; rw [novikovSimKKPainleveIIIODE] at hode; rw [hode]
  field_simp [hZ, hPZ]; ring
/-- Inversion `novikovSimKKPFromR a (novikovSimRFromKKP a P) Z = P Z` on solutions of
`novikovSimKKPainleveIIIODE a P Z`. -/
theorem novikovSimKKPFromR_novikovSimRFromKKP (a : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : DifferentiableAt ℝ P Z) (hP2 : DifferentiableAt ℝ (deriv P) Z)
    (hode : novikovSimKKPainleveIIIODE a P Z) :
    novikovSimKKPFromR a (novikovSimRFromKKP a P) Z = P Z := by
  rw [novikovSimKKPFromR, novikovSimDeriv_rFromKKP a P hZ hPZ hP1 hP2 hode]
  field_simp [hZ, hR]; ring
/-- Differentiability of `novikovSimRFromKKP a P` where $P(Z) \neq 0$. -/
theorem differentiableAt_novikovSimRFromKKP (a : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hPZ : P Z ≠ 0)
    (hP1 : DifferentiableAt ℝ P Z) (hP2 : DifferentiableAt ℝ (deriv P) Z) :
    DifferentiableAt ℝ (novikovSimRFromKKP a P) Z :=
  (((differentiableAt_id.mul (hP2.add_const 1)).div ((hP1.pow 2).const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hPZ))).sub
    ((differentiableAt_const (a + 1)).div (hP1.const_mul 3) (mul_ne_zero (by norm_num) hPZ)))
private theorem differentiableAt_deriv_novikovSimRFromKKP (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    DifferentiableAt ℝ (deriv (novikovSimRFromKKP a P)) Z := by
  have hR1 := differentiableAt_novikovSimRFromKKP a P hPZ hP1.self_of_nhds hP2.self_of_nhds
  have hev : deriv (novikovSimRFromKKP a P) =ᶠ[𝓝 Z] fun Y ↦
      P Y - (3 * P Y * novikovSimRFromKKP a P Y + (a + 1)) / Y * novikovSimRFromKKP a P Y := by
    filter_upwards [eventually_ne_nhds hZ, hP1.self_of_nhds.continuousAt.eventually_ne hPZ,
      hP1, hP2, hode] with Y hY hPY hY1 hY2 hYode
      using novikovSimDeriv_rFromKKP a P hY hPY hY1 hY2 hYode
  exact (hP1.self_of_nhds.sub (((((hP1.self_of_nhds.const_mul 3).mul hR1).add_const (a + 1)).div
    differentiableAt_id hZ).mul hR1)).congr_of_eventuallyEq hev
/-- Forward direction of Proposition 3.7: if $P$ solves `novikovSimKKPainleveIIIODE a P` near $Z$
with $a = -\tfrac{3}{2} \pm 3 \alpha$, then $R = \mathrm{novikovSimRFromKKP}(a, P)$ solves
`novikovSimSecondOrderRODE α R Z`. -/
theorem novikovSimRFromKKP_solves_secondOrderRODE (a α : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (ha : a = -3 / 2 + 3 * α ∨ a = -3 / 2 - 3 * α) (hZ : Z ≠ 0) (hPZ : P Z ≠ 0)
    (hRZ : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y) (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimSecondOrderRODE α (novikovSimRFromKKP a P) Z := by
  set R := novikovSimRFromKKP a P
  have hP1Z := hP1.self_of_nhds; have hP2Z := hP2.self_of_nhds
  have hev : deriv R =ᶠ[𝓝 Z] fun Y ↦ P Y - (3 * P Y * R Y + (a + 1)) / Y * R Y := by
    filter_upwards [eventually_ne_nhds hZ, hP1Z.continuousAt.eventually_ne hPZ, hP1, hP2, hode]
      with Y hY hPY hY1 hY2 hYode using novikovSimDeriv_rFromKKP a P hY hPY hY1 hY2 hYode
  have hR1Z := differentiableAt_novikovSimRFromKKP a P hPZ hP1Z hP2Z
  have hd_num : HasDerivAt (fun Y ↦ 3 * P Y * R Y + (a + 1))
      (3 * deriv P Z * R Z + 3 * P Z * deriv R Z) Z := by
    simpa using (hasDerivAt_fun_mul (hP1Z.hasDerivAt.const_mul 3) hR1Z.hasDerivAt).add_const (a + 1)
  have hd2 := (hasDerivAt_fun_sub hP1Z.hasDerivAt
    (hasDerivAt_fun_mul (hasDerivAt_fun_div hd_num (hasDerivAt_id' Z) hZ)
      hR1Z.hasDerivAt)).congr_of_eventuallyEq hev
  have hP'_eq : deriv P Z = (3 * P Z ^ 2 * R Z + (a + 1) * P Z) / Z - 1 := by
    dsimp only [R, novikovSimRFromKKP]; field_simp [hZ, hPZ]; ring
  rw [novikovSimSecondOrderRODE, novikovSimSecondOrderRRHS, hd2.deriv, hP'_eq,
    novikovSimDeriv_rFromKKP a P hZ hPZ hP1Z hP2Z hode.self_of_nhds]
  field_simp [hZ, show R Z ^ 2 - 1 / 3 * Z ≠ 0 from fun h0 ↦ hRZ (by linarith)]
  rcases ha with rfl | rfl <;> ring
/-- First derivative $P'(Z) = \frac{3 P(Z)^2 R(Z) + (a + 1) P(Z)}{Z} - 1$ when $R$ solves
`novikovSimSecondOrderRODE α R Z`. -/
theorem novikovSimDeriv_kkPFromR (a α : ℝ) (R : ℝ → ℝ) {Z : ℝ}
    (ha : a = -3 / 2 + 3 * α ∨ a = -3 / 2 - 3 * α) (hZ : Z ≠ 0) (hRZ : 3 * R Z ^ 2 - Z ≠ 0)
    (hR1 : DifferentiableAt ℝ R Z) (hR2 : DifferentiableAt ℝ (deriv R) Z)
    (hode : novikovSimSecondOrderRODE α R Z) :
    deriv (novikovSimKKPFromR a R) Z =
      (3 * novikovSimKKPFromR a R Z ^ 2 * R Z + (a + 1) * novikovSimKKPFromR a R Z) / Z - 1 := by
  have hd_num := (hasDerivAt_fun_add (hasDerivAt_fun_mul (hasDerivAt_id' Z) hR2.hasDerivAt)
    (hR1.hasDerivAt.const_mul (a + 1))).neg
  have hd_den := (hasDerivAt_fun_sub ((hasDerivAt_sq hR1.hasDerivAt).const_mul 3)
    (hasDerivAt_id' Z)).congr_deriv
    (show 3 * (2 * R Z * deriv R Z) - 1 = 6 * R Z * deriv R Z - 1 by ring)
  have hdP : HasDerivAt (novikovSimKKPFromR a R) _ Z := hasDerivAt_fun_div hd_num hd_den hRZ
  rw [hdP.deriv, novikovSimKKPFromR]
  rw [novikovSimSecondOrderRODE, novikovSimSecondOrderRRHS] at hode; rw [hode]
  rw [show R Z ^ 2 - 1 / 3 * Z = (3 * R Z ^ 2 - Z) / 3 by ring]
  field_simp [hZ, hRZ]; rcases ha with rfl | rfl <;> ring
/-- Inversion `novikovSimRFromKKP a (novikovSimKKPFromR a R) Z = R Z` on solutions of
`novikovSimSecondOrderRODE α R Z`. -/
theorem novikovSimRFromKKP_novikovSimKKPFromR (a α : ℝ) (R : ℝ → ℝ) {Z : ℝ}
    (ha : a = -3 / 2 + 3 * α ∨ a = -3 / 2 - 3 * α) (hZ : Z ≠ 0)
    (hRZ : 3 * R Z ^ 2 - Z ≠ 0) (hPZ : novikovSimKKPFromR a R Z ≠ 0)
    (hR1 : DifferentiableAt ℝ R Z) (hR2 : DifferentiableAt ℝ (deriv R) Z)
    (hode : novikovSimSecondOrderRODE α R Z) :
    novikovSimRFromKKP a (novikovSimKKPFromR a R) Z = R Z := by
  rw [novikovSimRFromKKP, novikovSimDeriv_kkPFromR a α R ha hZ hRZ hR1 hR2 hode]
  field_simp [hZ, hPZ]; ring
/-- Converse direction of Proposition 3.7: if $R$ solves `novikovSimSecondOrderRODE α R` near $Z$
with $a = -\tfrac{3}{2} \pm 3 \alpha$, then $P = \mathrm{novikovSimKKPFromR}(a, R)$ solves
`novikovSimKKPainleveIIIODE a P Z`. -/
theorem novikovSimKKPFromR_solves_kkPainleveIIIODE (a α : ℝ) (R : ℝ → ℝ) {Z : ℝ}
    (ha : a = -3 / 2 + 3 * α ∨ a = -3 / 2 - 3 * α) (hZ : Z ≠ 0)
    (hRZ : 3 * R Z ^ 2 - Z ≠ 0) (hPZ : novikovSimKKPFromR a R Z ≠ 0)
    (hR1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y) (hR2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv R) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimSecondOrderRODE α R Y) :
    novikovSimKKPainleveIIIODE a (novikovSimKKPFromR a R) Z := by
  set P := novikovSimKKPFromR a R
  have hR1Z := hR1.self_of_nhds; have hR2Z := hR2.self_of_nhds
  have hRZ_ev := (((hR1Z.continuousAt.pow 2).const_mul 3).sub continuousAt_id).eventually_ne hRZ
  have hev : deriv P =ᶠ[𝓝 Z] fun Y ↦ (3 * P Y ^ 2 * R Y + (a + 1) * P Y) / Y - 1 := by
    filter_upwards [eventually_ne_nhds hZ, hRZ_ev, hR1, hR2, hode] with Y hY hRY hY1 hY2 hYode
      using novikovSimDeriv_kkPFromR a α R ha hY hRY hY1 hY2 hYode
  have hP_deriv : HasDerivAt P (deriv P Z) Z :=
    ((((differentiableAt_id.mul hR2Z).add (hR1Z.const_mul (a + 1))).neg).div
      (((hR1Z.pow 2).const_mul 3).sub differentiableAt_id) hRZ).hasDerivAt
  have hd_num : HasDerivAt (fun Y ↦ 3 * P Y ^ 2 * R Y + (a + 1) * P Y)
      (6 * P Z * deriv P Z * R Z + 3 * P Z ^ 2 * deriv R Z + (a + 1) * deriv P Z) Z :=
    (hasDerivAt_fun_add (hasDerivAt_fun_mul ((hasDerivAt_sq hP_deriv).const_mul 3) hR1Z.hasDerivAt)
      (hP_deriv.const_mul (a + 1))).congr_deriv (by ring)
  have hd2 :=
    ((hasDerivAt_fun_div hd_num (hasDerivAt_id' Z) hZ).sub_const 1).congr_of_eventuallyEq hev
  have hR'_eq : deriv R Z = (-(3 * R Z ^ 2 - Z) * P Z - (a + 1) * R Z) / Z := by
    dsimp only [P, novikovSimKKPFromR]; field_simp [hZ, hRZ]; ring
  rw [novikovSimKKPainleveIIIODE, hd2.deriv, hR'_eq,
    novikovSimDeriv_kkPFromR a α R ha hZ hRZ hR1Z hR2Z hode.self_of_nhds]
  field_simp [hZ, hPZ]; ring
/-- Sign-reflection Bäcklund transformation $P_{-a}(Z) = -P_a(Z)$ (Corollary 3.8). -/
def novikovSimBacklundNeg (P : ℝ → ℝ) (Z : ℝ) : ℝ := -P Z
@[simp, grind =] theorem novikovSimBacklundNeg_def (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimBacklundNeg P Z = -P Z := rfl
/-- If $P$ solves `novikovSimKKPainleveIIIODE a P Z`, then `-P` solves it for `-a`. -/
theorem novikovSimBacklundNeg_solves_kkPainleveIIIODE (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hode : novikovSimKKPainleveIIIODE a P Z) :
    novikovSimKKPainleveIIIODE (-a) (novikovSimBacklundNeg P) Z := by
  have h1 : deriv (novikovSimBacklundNeg P) = fun Y ↦ -deriv P Y := funext fun _ ↦ deriv.neg
  have h2 : deriv (deriv (novikovSimBacklundNeg P)) Z = -deriv (deriv P) Z := by
    rw [h1]; exact deriv.neg
  rw [novikovSimKKPainleveIIIODE, h2, h1, novikovSimBacklundNeg]
  rw [novikovSimKKPainleveIIIODE] at hode; rw [hode]
  field_simp [hZ, hPZ, neg_ne_zero.mpr hPZ]; ring
/-- Parameter assignment $\alpha(a) = \tfrac{1}{3} a + \tfrac{1}{2}$ so that
$a = -\tfrac{3}{2} + 3 \alpha(a)$. -/
def novikovSimAlphaFromA (a : ℝ) : ℝ := 1 / 3 * a + 1 / 2
@[simp, grind =] theorem novikovSimAlphaFromA_def (a : ℝ) :
    novikovSimAlphaFromA a = 1 / 3 * a + 1 / 2 := rfl
/-- The discrete symmetry $a \mapsto -a - 3$ negates $\alpha(a)$. -/
theorem novikovSimAlphaFromA_neg_sub_three (a : ℝ) :
    novikovSimAlphaFromA (-a - 3) = -novikovSimAlphaFromA a := by
  rw [novikovSimAlphaFromA, novikovSimAlphaFromA]; ring
/-- Partner solution
$P_{-a-3} = \mathrm{novikovSimKKPFromR}(-a - 3, \mathrm{novikovSimRFromKKP}(a, P))$. -/
def novikovSimBacklundPartnerNegSubThree (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  novikovSimKKPFromR (-a - 3) (novikovSimRFromKKP a P) Z
theorem novikovSimBacklundPartnerNegSubThree_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimBacklundPartnerNegSubThree a P Z =
      novikovSimKKPFromR (-a - 3) (novikovSimRFromKKP a P) Z := rfl
/-- Parameter-shift Bäcklund transformation $P_{a+3} = -P_a - \frac{(2 a + 3) R_a}{3 R_a^2 - Z}$
(Corollary 3.8). -/
def novikovSimBacklundShift3 (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -P Z - (2 * a + 3) * novikovSimRFromKKP a P Z / (3 * novikovSimRFromKKP a P Z ^ 2 - Z)
theorem novikovSimBacklundShift3_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimBacklundShift3 a P Z =
      -P Z - (2 * a + 3) * novikovSimRFromKKP a P Z / (3 * novikovSimRFromKKP a P Z ^ 2 - Z) :=
  rfl
/-- Relation $\mathrm{novikovSimBacklundShift3}(a, P_a, Z) = -P_{-a-3}(Z)$ on ODE solutions. -/
theorem novikovSimBacklundShift3_eq_neg_partner (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : DifferentiableAt ℝ P Z) (hP2 : DifferentiableAt ℝ (deriv P) Z)
    (hode : novikovSimKKPainleveIIIODE a P Z) :
    novikovSimBacklundShift3 a P Z = -novikovSimBacklundPartnerNegSubThree a P Z := by
  rw [novikovSimBacklundShift3, novikovSimBacklundPartnerNegSubThree,
    ← novikovSimKKPFromR_novikovSimRFromKKP a P hZ hPZ hR hP1 hP2 hode,
    novikovSimKKPFromR, novikovSimKKPFromR]
  field_simp [hR]; ring
/-- Invariance $R_{-a-3} = R_a$ under the partner transformation $a \mapsto -a - 3$. -/
theorem novikovSimR_neg_sub_three_eq (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y) (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimRFromKKP (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) Z =
      novikovSimRFromKKP a P Z := by
  set α := novikovSimAlphaFromA a
  have ha1 : a = -3 / 2 + 3 * α := by dsimp only [α, novikovSimAlphaFromA]; ring
  have ha2 : -a - 3 = -3 / 2 - 3 * α := by dsimp only [α, novikovSimAlphaFromA]; ring
  exact novikovSimRFromKKP_novikovSimKKPFromR (-a - 3) α (novikovSimRFromKKP a P) (Or.inr ha2) hZ
    hR hPpartner (differentiableAt_novikovSimRFromKKP a P hPZ hP1.self_of_nhds hP2.self_of_nhds)
    (differentiableAt_deriv_novikovSimRFromKKP a P hZ hPZ hP1 hP2 hode)
    (novikovSimRFromKKP_solves_secondOrderRODE a α P (Or.inl ha1) hZ hPZ hR hP1 hP2 hode)
/-- Corollary 3.8: if $P_a$ solves `novikovSimKKPainleveIIIODE a P_a` near $Z$, then
$P_{a+3} = \mathrm{novikovSimBacklundShift3}(a, P_a)$ solves
`novikovSimKKPainleveIIIODE (a + 3) P_{a+3} Z`. -/
theorem novikovSimBacklundShift3_solves_kkPainleveIIIODE (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPshift : novikovSimBacklundShift3 a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y) (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimKKPainleveIIIODE (a + 3) (novikovSimBacklundShift3 a P) Z := by
  set α := novikovSimAlphaFromA a
  have ha1 : a = -3 / 2 + 3 * α := by dsimp only [α, novikovSimAlphaFromA]; ring
  have ha2 : -a - 3 = -3 / 2 - 3 * α := by dsimp only [α, novikovSimAlphaFromA]; ring
  have hPZ_ev := hP1.self_of_nhds.continuousAt.eventually_ne hPZ
  have hR1_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (novikovSimRFromKKP a P) Y := by
    filter_upwards [hPZ_ev, hP1, hP2] with Y hPY hY1 hY2
      using differentiableAt_novikovSimRFromKKP a P hPY hY1 hY2
  have hR_ev := (((hR1_ev.self_of_nhds.continuousAt.pow 2).const_mul 3).sub
    continuousAt_id).eventually_ne hR
  have hR2_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv (novikovSimRFromKKP a P)) Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hP1.eventually_nhds, hP2.eventually_nhds,
      hode.eventually_nhds] with Y hY hPY hY1 hY2 hYode
      using differentiableAt_deriv_novikovSimRFromKKP a P hY hPY hY1 hY2 hYode
  have hRode_ev : ∀ᶠ Y in 𝓝 Z, novikovSimSecondOrderRODE α (novikovSimRFromKKP a P) Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hR_ev, hP1.eventually_nhds,
      hP2.eventually_nhds, hode.eventually_nhds] with Y hY hPY hRY hY1 hY2 hYode
      using novikovSimRFromKKP_solves_secondOrderRODE a α P (Or.inl ha1) hY hPY hRY hY1 hY2 hYode
  have hpartner_eq_ev : novikovSimBacklundShift3 a P =ᶠ[𝓝 Z]
      novikovSimBacklundNeg (novikovSimBacklundPartnerNegSubThree a P) := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hR_ev, hP1, hP2, hode] with
      Y hY hPY hRY hY1 hY2 hYode using
      novikovSimBacklundShift3_eq_neg_partner a P hY hPY hRY hY1 hY2 hYode
  have hpartner_ne : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0 := fun h0 ↦
    hPshift (by rw [hpartner_eq_ev.self_of_nhds, novikovSimBacklundNeg, h0, neg_zero])
  have hneg_ode := novikovSimBacklundNeg_solves_kkPainleveIIIODE (-a - 3)
    (novikovSimBacklundPartnerNegSubThree a P) hZ hpartner_ne
    (novikovSimKKPFromR_solves_kkPainleveIIIODE (-a - 3) α (novikovSimRFromKKP a P)
      (Or.inr ha2) hZ hR hpartner_ne hR1_ev hR2_ev hRode_ev)
  rw [show -(-a - 3) = a + 3 by ring] at hneg_ode
  rw [novikovSimKKPainleveIIIODE, hpartner_eq_ev.self_of_nhds, hpartner_eq_ev.deriv_eq,
    hpartner_eq_ev.deriv.deriv_eq]
  exact hneg_ode

end Papers.arxiv_2205_14767
end
