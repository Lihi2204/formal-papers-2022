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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2205_14767.PeakonHierarchy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scaling Similarity Reduction of the mCH Equation and Painlevé III Correspondence

This module formalizes the first part of Section 2.3 of Barnes, Hone, Senthilvelan, and Stalin
(`arXiv:2205.14767v1`): scaling similarity reduction of the modified Camassa–Holm (mCH) equation,
reciprocal hodograph reduction to the second-degree ODE for $F(Z)$, and the one-to-one
correspondence with Painlevé III at $(2, a, 0, -1)$ with $a = 2\alpha + 1$ (Lemma 2.4), under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2205_14767.mchSimCoord`, `Papers.arxiv_2205_14767.mchSimAnsatz`,
  `Papers.arxiv_2205_14767.isMCHSolOn_mchSimAnsatz`: mCH similarity reduction and PDE bridges.
* `Papers.arxiv_2205_14767.mchSimSecondDegreeFODE`,
  `Papers.arxiv_2205_14767.mchSimPainleveIIIODE`,
  `Papers.arxiv_2205_14767.mchSimFFromP_solves_secondDegreeFODE`,
  `Papers.arxiv_2205_14767.mchSimPFromF_solves_painleveIIIODE`: reciprocal ODE and Lemma 2.4.

## Source correspondence
* Section 2.3, (2.43)–(2.56): `mchSimCoord`, `mchSimAnsatz`, `mchSimMomentumResidual`,
  `mchSimThirdOrderODE`, `isMCHSolOn_mchSimAnsatz`, `mchSimSecondDegreeFODE`, `mchSimVtildeFromF`.
* Section 2.3, (2.57)–(2.64), Lemma 2.4: `mchSimPainleveIIIODE`,
  `mchSimParamA`, `mchSimPFromF`, `mchSimFFromP`, `mchSimFFromP_solves_secondDegreeFODE`,
  `mchSimPFromF_solves_painleveIIIODE`.

## Formalization Notes
None in this part (see `Papers.arxiv_2205_14767.MCHSimilarityAlgebraic` and
`README.md#formalization-notes` for
Example 2.7).
-/
public section
namespace Papers.arxiv_2205_14767
open Filter Topology

private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by convert hf.pow 2 using 1; ring
private theorem hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_add' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x := hf.neg
private theorem hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private theorem hasDerivAt_comp' (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := hf.comp x hg
private theorem eq_of_hasDerivAt_eventuallyEq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : f =ᶠ[𝓝 x] g) : f' = g' :=
  hf.unique (hg.congr_of_eventuallyEq h)

/-! ### 1. Scaling Similarity Reduction of the mCH Equation -/

/-- Similarity coordinate $z = x + \alpha \log t$ for scaling similarity reductions of mCH. -/
@[expose, simp, grind =] noncomputable def mchSimCoord (α x t : ℝ) : ℝ := x + α * Real.log t
/-- Definitional formula for `mchSimCoord`. -/
@[simp, grind =] theorem mchSimCoord_def (α x t : ℝ) :
    mchSimCoord α x t = x + α * Real.log t := rfl
/-- Scaling similarity ansatz $u(x,t) = t^{-1/2} U(x + \alpha \log t)$ for the mCH velocity. -/
@[expose, simp, grind =] noncomputable def mchSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ (-1 / 2 : ℝ) * U (mchSimCoord α x t)
/-- Reduced similarity momentum profile $M(z) = U(z) - U''(z)$. -/
@[expose, simp, grind =] noncomputable def mchSimProfileM (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  U z - deriv (deriv U) z
/-- Definitional formula for `mchSimProfileM`. -/
@[simp, grind =] theorem mchSimProfileM_def (U : ℝ → ℝ) (z : ℝ) :
    mchSimProfileM U z = U z - deriv (deriv U) z := rfl
/-- Reduced squared-gradient invariant profile $F(z) = U(z)^2 - U'(z)^2$. -/
@[expose, simp, grind =] noncomputable def mchSimProfileF (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  U z ^ 2 - deriv U z ^ 2
/-- Definitional formula for `mchSimProfileF`. -/
@[simp, grind =] theorem mchSimProfileF_def (U : ℝ → ℝ) (z : ℝ) :
    mchSimProfileF U z = U z ^ 2 - deriv U z ^ 2 := rfl
/-- Scaling similarity ansatz $m(x,t) = t^{-1/2} M(x + \alpha \log t)$ for the mCH momentum. -/
@[expose, simp, grind =] noncomputable def mchSimMomentumAnsatz (α : ℝ) (U : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  t ^ (-1 / 2 : ℝ) * mchSimProfileM U (mchSimCoord α x t)
/-- At $\alpha = 0$, the scaling similarity coordinate reduces to $z = x$. -/
theorem mchSimCoord_zero (x t : ℝ) : mchSimCoord 0 x t = x := by simp [mchSimCoord]
/-- Momentum-form mCH similarity ODE residual $(\alpha + U^2 - U_z^2)M_z + (2U_zM - 1/2)M$. -/
@[expose, simp, grind =] noncomputable def mchSimMomentumResidual (α : ℝ) (U : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  (α + U z ^ 2 - deriv U z ^ 2) * deriv (fun y ↦ U y - deriv (deriv U) y) z +
    (2 * deriv U z * (U z - deriv (deriv U) z) - 1 / 2) * (U z - deriv (deriv U) z)
/-- Residual of the reduced autonomous third-order mCH similarity ODE for $U(z)$. -/
@[expose, simp, grind =] noncomputable def mchSimThirdOrderResidual (α : ℝ) (U : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  (deriv U z ^ 2 - U z ^ 2 - α) * (deriv (deriv (deriv U)) z - deriv U z) +
    2 * deriv U z * (deriv (deriv U) z - U z) ^ 2 + 1 / 2 * (deriv (deriv U) z - U z)
/-- Reduced autonomous third-order mCH similarity ODE for $U(z)$. -/
@[expose, grind =] def mchSimThirdOrderODE (α : ℝ) (U : ℝ → ℝ) (z : ℝ) : Prop :=
  mchSimThirdOrderResidual α U z = 0
/-- Equivalence between `mchSimThirdOrderODE α U z` and `mchSimThirdOrderResidual α U z = 0`. -/
theorem mchSimThirdOrderODE_iff (α : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    mchSimThirdOrderODE α U z ↔ mchSimThirdOrderResidual α U z = 0 := Iff.rfl
/-- The third-order and momentum-form mCH similarity ODE residuals coincide. -/
theorem mchSimThirdOrderResidual_eq_mchSimMomentumResidual (α : ℝ) (U : ℝ → ℝ) (z : ℝ)
    (hU : DifferentiableAt ℝ U z) (hU2 : DifferentiableAt ℝ (deriv (deriv U)) z) :
    mchSimThirdOrderResidual α U z = mchSimMomentumResidual α U z := by
  rw [mchSimThirdOrderResidual, mchSimMomentumResidual,
    (hasDerivAt_sub' hU.hasDerivAt hU2.hasDerivAt).deriv]; ring
/-- The derivative of $F(z) = U(z)^2 - U'(z)^2$ equals $2 U'(z) M(z)$ where $M = U - U''$. -/
theorem deriv_mchSimProfileF (U : ℝ → ℝ) (z : ℝ)
    (hU : DifferentiableAt ℝ U z) (hU1 : DifferentiableAt ℝ (deriv U) z) :
    deriv (mchSimProfileF U) z = 2 * deriv U z * mchSimProfileM U z := by
  rw [show mchSimProfileF U = fun y ↦ U y ^ 2 - deriv U y ^ 2 from rfl,
    (hasDerivAt_sub' (hasDerivAt_sq hU.hasDerivAt) (hasDerivAt_sq hU1.hasDerivAt)).deriv,
    mchSimProfileM]; ring
/-- Compact total-derivative identity for `mchSimMomentumResidual`. -/
theorem mchSimMomentumResidual_eq_deriv_compact (α : ℝ) (U : ℝ → ℝ) (z : ℝ)
    (hU : DifferentiableAt ℝ U z) (hU1 : DifferentiableAt ℝ (deriv U) z)
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) z) :
    deriv (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 + α)) z -
      1 / 2 * (U z - deriv (deriv U) z) = mchSimMomentumResidual α U z := by
  have hM := hasDerivAt_sub' hU.hasDerivAt hU2.hasDerivAt
  rw [(hasDerivAt_mul' hM ((hasDerivAt_sub' (hasDerivAt_sq hU.hasDerivAt)
    (hasDerivAt_sq hU1.hasDerivAt)).add_const α)).deriv, mchSimMomentumResidual, hM.deriv]; ring
/-- Substitution of $u(x,t) = t^{-1/2}U(z)$ and $m(x,t) = t^{-1/2}M(z)$ into
$m_t + \partial_x(m(u^2 - u_x^2))$ produces $t^{-3/2}$ times `mchSimMomentumResidual`. -/
theorem mchSimAnsatz_pde_reduction (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (mchSimCoord α x t))
    (hU1 : DifferentiableAt ℝ (deriv U) (mchSimCoord α x t))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (mchSimCoord α x t)) :
    deriv (fun s ↦ mchSimMomentumAnsatz α U x s) t +
      deriv (fun y ↦ mchSimMomentumAnsatz α U y t *
        (mchSimAnsatz α U y t ^ 2 - (t ^ (-1 / 2 : ℝ) * deriv U (mchSimCoord α y t)) ^ 2)) x =
      t ^ (-3 / 2 : ℝ) * mchSimMomentumResidual α U (mchSimCoord α x t) := by
  set z := mchSimCoord α x t
  have hM : DifferentiableAt ℝ (mchSimProfileM U) z := hU.sub hU2
  have hct : HasDerivAt (fun s ↦ mchSimCoord α x s) (α / t) t := by
    simpa [mchSimCoord, div_eq_mul_inv] using ((Real.hasDerivAt_log ht.ne').const_mul α).const_add x
  have hcx : HasDerivAt (fun y ↦ mchSimCoord α y t) 1 x := (hasDerivAt_id' x).add_const _
  have hpt : HasDerivAt (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ)) t := by
    convert Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne') using 2; norm_num
  have hMt := hasDerivAt_mul' hpt (hasDerivAt_comp' t hM.hasDerivAt hct)
  have hFx := (hasDerivAt_mul' (hasDerivAt_comp' x hM.hasDerivAt hcx)
    (hasDerivAt_sub' (hasDerivAt_sq (hasDerivAt_comp' x hU.hasDerivAt hcx))
      (hasDerivAt_sq (hasDerivAt_comp' x hU1.hasDerivAt hcx)))).const_mul ((t ^ (-1 / 2 : ℝ)) ^ 3)
  have h_eq : (fun y ↦ mchSimMomentumAnsatz α U y t *
      (mchSimAnsatz α U y t ^ 2 - (t ^ (-1 / 2 : ℝ) * deriv U (mchSimCoord α y t)) ^ 2)) =
      fun y ↦ (t ^ (-1 / 2 : ℝ)) ^ 3 * (mchSimProfileM U (mchSimCoord α y t) *
        (U (mchSimCoord α y t) ^ 2 - deriv U (mchSimCoord α y t) ^ 2)) := by
    ext y; simp only [mchSimMomentumAnsatz, mchSimAnsatz]; ring
  rw [show mchSimMomentumAnsatz α U x =
    fun s ↦ s ^ (-1 / 2 : ℝ) * mchSimProfileM U (mchSimCoord α x s) from rfl, hMt.deriv, h_eq,
    hFx.deriv]
  have ht_div : t ^ (-1 / 2 : ℝ) * (deriv (mchSimProfileM U) z * (α / t)) =
      t ^ (-3 / 2 : ℝ) * (α * deriv (mchSimProfileM U) z) := by
    rw [show t ^ (-1 / 2 : ℝ) * (deriv (mchSimProfileM U) z * (α / t)) =
      (t ^ (-1 / 2 : ℝ) / t) * (α * deriv (mchSimProfileM U) z) by ring,
      ← Real.rpow_sub_one ht.ne']; norm_num
  have ht_cube : (t ^ (-1 / 2 : ℝ)) ^ 3 = t ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht.le]; norm_num
  rw [ht_div, ht_cube, show mchSimProfileM U = fun y ↦ U y - deriv (deriv U) y from rfl,
    mchSimMomentumResidual]; ring
private theorem deriv_mchSimAnsatz_x (α : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    deriv (fun y ↦ mchSimAnsatz α U y t) =
      fun y ↦ t ^ (-1 / 2 : ℝ) * deriv U (mchSimCoord α y t) := by
  ext y; simp only [mchSimAnsatz, mchSimCoord, deriv_const_mul_field, deriv_comp_add_const]
private theorem deriv_deriv_mchSimAnsatz_x (α : ℝ) (U : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun y ↦ mchSimAnsatz α U y t)) =
      fun y ↦ t ^ (-1 / 2 : ℝ) * deriv (deriv U) (mchSimCoord α y t) := by
  ext y; simp only [deriv_mchSimAnsatz_x, mchSimCoord, deriv_const_mul_field, deriv_comp_add_const]
/-- The spacetime Helmholtz momentum of `mchSimAnsatz` equals `mchSimMomentumAnsatz`. -/
theorem spacetimeMomentum_mchSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    spacetimeMomentum (mchSimAnsatz α U) x t = mchSimMomentumAnsatz α U x t := by
  rw [spacetimeMomentum_def, deriv_deriv_mchSimAnsatz_x]
  simp only [mchSimMomentumAnsatz, mchSimProfileM, mchSimAnsatz]; ring
/-- Under $u(x,t) = t^{-1/2}U(x + \alpha\log t)$ ($t > 0$), `mchMomentumResidual` factors as
$t^{-3/2}$ times `mchSimMomentumResidual`. -/
theorem mchMomentumResidual_mchSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (mchSimCoord α x t))
    (hU1 : DifferentiableAt ℝ (deriv U) (mchSimCoord α x t))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (mchSimCoord α x t)) :
    mchMomentumResidual (mchSimAnsatz α U) x t =
      t ^ (-3 / 2 : ℝ) * mchSimMomentumResidual α U (mchSimCoord α x t) := by
  simp only [mchMomentumResidual_def, spacetimeMomentum_mchSimAnsatz, mchFluxFactor_def,
    deriv_mchSimAnsatz_x]
  exact mchSimAnsatz_pde_reduction α U x t ht hU hU1 hU2
/-- Under $u(x,t) = t^{-1/2}U(x + \alpha\log t)$ ($t > 0$), `mchExpandedResidual` factors as
$t^{-3/2}$ times `mchSimThirdOrderResidual`. -/
theorem mchExpandedResidual_mchSimAnsatz (α : ℝ) (U : ℝ → ℝ) (x t : ℝ) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (mchSimCoord α x t))
    (hU1 : DifferentiableAt ℝ (deriv U) (mchSimCoord α x t))
    (hU2 : DifferentiableAt ℝ (deriv (deriv U)) (mchSimCoord α x t)) :
    mchExpandedResidual (mchSimAnsatz α U) x t =
      t ^ (-3 / 2 : ℝ) * mchSimThirdOrderResidual α U (mchSimCoord α x t) := by
  have hct := ((Real.hasDerivAt_log ht.ne').const_mul α).const_add x
  have hpt := (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht.ne')).differentiableAt
  have hx_d {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g (mchSimCoord α x t)) :
      DifferentiableAt ℝ (fun y ↦ t ^ (-1 / 2 : ℝ) * g (mchSimCoord α y t)) x :=
    (hasDerivAt_comp' x hg.hasDerivAt ((hasDerivAt_id' x).add_const _)).differentiableAt.const_mul _
  have huxxt : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ mchSimAnsatz α U y s)) x) t := by
    simp only [deriv_deriv_mchSimAnsatz_x]
    exact hpt.mul (hasDerivAt_comp' t hU2.hasDerivAt hct).differentiableAt
  rw [mchExpandedResidual_eq_mchMomentumResidual _ x t
      (hpt.mul (hasDerivAt_comp' t hU.hasDerivAt hct).differentiableAt) huxxt (hx_d hU)
      ((deriv_mchSimAnsatz_x α U t).symm ▸ hx_d hU1)
      ((deriv_deriv_mchSimAnsatz_x α U t).symm ▸ hx_d hU2),
    mchMomentumResidual_mchSimAnsatz α U x t ht hU hU1 hU2,
    mchSimThirdOrderResidual_eq_mchSimMomentumResidual α U _ hU hU2]
/-- Any profile $U$ solving `mchSimMomentumResidual α U = 0` along $z = x + \alpha\log t$ on
$\Omega \subseteq \mathbb{R} \times (0, \infty)$ yields a solution of both mCH PDE forms. -/
theorem isMCHSolOn_mchSimAnsatz (α : ℝ) (U : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (ht : ∀ p ∈ Ω, 0 < p.2) (hU : ∀ p ∈ Ω, DifferentiableAt ℝ U (mchSimCoord α p.1 p.2))
    (hU1 : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv U) (mchSimCoord α p.1 p.2))
    (hU2 : ∀ p ∈ Ω, DifferentiableAt ℝ (deriv (deriv U)) (mchSimCoord α p.1 p.2))
    (hODE : ∀ p ∈ Ω, mchSimMomentumResidual α U (mchSimCoord α p.1 p.2) = 0) :
    IsMCHMomentumSolOn (mchSimAnsatz α U) Ω ∧ IsMCHExpandedSolOn (mchSimAnsatz α U) Ω :=
  ⟨fun p hp ↦ by rw [mchMomentumResidual_mchSimAnsatz α U p.1 p.2 (ht p hp) (hU p hp) (hU1 p hp)
      (hU2 p hp), hODE p hp, mul_zero],
   fun p hp ↦ by rw [mchExpandedResidual_mchSimAnsatz α U p.1 p.2 (ht p hp) (hU p hp) (hU1 p hp)
      (hU2 p hp), mchSimThirdOrderResidual_eq_mchSimMomentumResidual α U _ (hU p hp) (hU2 p hp),
      hODE p hp, mul_zero]⟩

/-! ### 1b. Reciprocal Scaling Similarity Reduction and Second-Degree ODE for $F(Z)$ -/

/-- Algebraic conservation-law relation $M(Z)(F(Z) + \alpha) = \tfrac{1}{2}Z$. -/
@[expose, simp, grind =] def mchSimAlgebraicRel (α : ℝ) (M F : ℝ → ℝ) (Z : ℝ) : Prop :=
  M Z * (F Z + α) = 1 / 2 * Z
/-- Second-order, second-degree non-autonomous ODE for the reciprocal invariant $F(Z)$. -/
@[expose, simp, grind =] def mchSimSecondDegreeFODE (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) : Prop :=
  (1 / 2 * deriv (deriv F) Z + 1) ^ 2 = (F Z + α) ^ 2 / Z ^ 2 * (deriv F Z ^ 2 + 4 * F Z)
/-- Definitional equivalence for `mchSimSecondDegreeFODE`. -/
theorem mchSimSecondDegreeFODE_def (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) :
    mchSimSecondDegreeFODE α F Z ↔
      (1 / 2 * deriv (deriv F) Z + 1) ^ 2 =
        (F Z + α) ^ 2 / Z ^ 2 * (deriv F Z ^ 2 + 4 * F Z) := Iff.rfl
/-- Under the reciprocal hodograph relations, $F$ satisfies `mchSimSecondDegreeFODE α F Z`. -/
theorem mchSimSecondDegreeFODE_of_hodograph (α : ℝ) (U M F : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hMZ : M Z ≠ 0) (hF : F Z = U Z ^ 2 - (M Z * deriv U Z) ^ 2)
    (hFZ : deriv F Z = 2 * M Z * deriv U Z) (hU : U Z = M Z * (1 / 2 * deriv (deriv F) Z + 1))
    (hal : mchSimAlgebraicRel α M F Z) : mchSimSecondDegreeFODE α F Z := by
  have hU_sq : U Z ^ 2 = 1 / 4 * deriv F Z ^ 2 + F Z := by rw [hF, hFZ]; ring
  rw [mchSimSecondDegreeFODE]; have hal' : M Z * (F Z + α) = 1 / 2 * Z := hal
  apply mul_left_cancel₀ (pow_ne_zero 2 hMZ)
  calc M Z ^ 2 * (1 / 2 * deriv (deriv F) Z + 1) ^ 2
      = (M Z * (1 / 2 * deriv (deriv F) Z + 1)) ^ 2 := by ring
    _ = 1 / 4 * (deriv F Z ^ 2 + 4 * F Z) := by rw [← hU]; linarith [hU_sq]
    _ = (1 / 2 * Z) ^ 2 / Z ^ 2 * (deriv F Z ^ 2 + 4 * F Z) := by field_simp [hZ]; ring
    _ = M Z ^ 2 * ((F Z + α) ^ 2 / Z ^ 2 * (deriv F Z ^ 2 + 4 * F Z)) := by rw [← hal']; ring
/-- Reduced negative mKdV field $\tilde{v}(Z) = 2 Z^{-1}(F(Z) + \alpha)$. -/
@[expose, simp, grind =] noncomputable def mchSimVtildeFromF (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) : ℝ :=
  2 * Z⁻¹ * (F Z + α)
/-- Definitional formula for `mchSimVtildeFromF`. -/
@[simp, grind =] theorem mchSimVtildeFromF_def (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) :
    mchSimVtildeFromF α F Z = 2 * Z⁻¹ * (F Z + α) := rfl
/-- Inverse relation $F(Z) = \tfrac{1}{2}Z\tilde{v}(Z) - \alpha$ from $\tilde{v}$. -/
@[expose, simp, grind =] noncomputable def mchSimFFromVtilde (α : ℝ) (vtilde : ℝ → ℝ)
    (Z : ℝ) : ℝ :=
  1 / 2 * Z * vtilde Z - α
/-- Scaling similarity relation $v(X,T) = \tfrac{1}{2}T^{1/2}\tilde{v}(X T^{1/2})$. -/
@[expose, simp, grind =] noncomputable def mchSimScaledV (vtilde : ℝ → ℝ) (X T : ℝ) : ℝ :=
  1 / 2 * T ^ (1 / 2 : ℝ) * vtilde (X * T ^ (1 / 2 : ℝ))
/-- Converting $F$ to $\tilde{v}$ and back recovers $F(Z)$ for $Z \neq 0$. -/
theorem mchSimFFromVtilde_mchSimVtildeFromF (α : ℝ) (F : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    mchSimFFromVtilde α (mchSimVtildeFromF α F) Z = F Z := by
  simp only [mchSimFFromVtilde, mchSimVtildeFromF]; field_simp [hZ]; ring
/-- Converting $\tilde{v}$ to $F$ and back recovers $\tilde{v}(Z)$ for $Z \neq 0$. -/
theorem mchSimVtildeFromF_mchSimFFromVtilde (α : ℝ) (vtilde : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    mchSimVtildeFromF α (mchSimFFromVtilde α vtilde) Z = vtilde Z := by
  simp only [mchSimVtildeFromF, mchSimFFromVtilde]; field_simp [hZ]; ring
/-- Third-order ODE for the reduced negative mKdV similarity profile $\tilde{v}(Z)$. -/
@[expose, simp, grind =] def mchSimVtildeThirdOrderODE (vtilde : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (fun W ↦ (vtilde W)⁻¹ * (deriv (deriv (fun Y ↦ Y * vtilde Y)) W + 4)) Z =
    vtilde Z * deriv (fun Y ↦ Y * vtilde Y) Z
/-- First derivative of $F(Y) = \tfrac{1}{2}Y\tilde{v}(Y) - \alpha$. -/
theorem deriv_mchSimFFromVtilde (α : ℝ) (vtilde : ℝ → ℝ) :
    deriv (mchSimFFromVtilde α vtilde) = fun W ↦ 1 / 2 * deriv (fun Y ↦ Y * vtilde Y) W := by
  ext W; rw [show mchSimFFromVtilde α vtilde = fun Y ↦ (1 / 2 : ℝ) * (Y * vtilde Y) - α by
    ext Y; simp [mchSimFFromVtilde, mul_assoc], deriv_sub_const, deriv_const_mul_field]
/-- Second derivative of $F(Y) = \tfrac{1}{2}Y\tilde{v}(Y) - \alpha$. -/
theorem deriv_deriv_mchSimFFromVtilde (α : ℝ) (vtilde : ℝ → ℝ) :
    deriv (deriv (mchSimFFromVtilde α vtilde)) =
      fun W ↦ 1 / 2 * deriv (deriv (fun Y ↦ Y * vtilde Y)) W := by
  ext W; rw [deriv_mchSimFFromVtilde, deriv_const_mul_field]
/-- If $F(W) = \tfrac{1}{2}W\tilde{v}(W) - \alpha$ solves `mchSimSecondDegreeFODE α F` near $Z$,
then $\tilde{v}$ satisfies `mchSimVtildeThirdOrderODE vtilde Z`. -/
theorem mchSimVtildeThirdOrderODE_of_secondDegreeFODE (α : ℝ) (vtilde : ℝ → ℝ) (Z : ℝ)
    (hS : DifferentiableAt ℝ (fun Y ↦ Y * vtilde Y) Z)
    (hS1 : DifferentiableAt ℝ (deriv (fun Y ↦ Y * vtilde Y)) Z)
    (hQ : DifferentiableAt ℝ
      (fun W ↦ (vtilde W)⁻¹ * (deriv (deriv (fun Y ↦ Y * vtilde Y)) W + 4)) Z)
    (hvZ : vtilde Z ≠ 0) (hS2Z : deriv (deriv (fun Y ↦ Y * vtilde Y)) Z + 4 ≠ 0)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ vtilde W ≠ 0 ∧
      mchSimSecondDegreeFODE α (mchSimFFromVtilde α vtilde) W) :
    mchSimVtildeThirdOrderODE vtilde Z := by
  set S : ℝ → ℝ := fun Y ↦ Y * vtilde Y
  set Q : ℝ → ℝ := fun W ↦ (vtilde W)⁻¹ * (deriv (deriv S) W + 4)
  have hQ_sq : ∀ᶠ W in 𝓝 Z, Q W ^ 2 = deriv S W ^ 2 + 8 * S W - 16 * α := by
    filter_upwards [hODE] with W ⟨hW, hvW, hFW⟩
    rw [mchSimSecondDegreeFODE, deriv_deriv_mchSimFFromVtilde, deriv_mchSimFFromVtilde] at hFW
    simp only [mchSimFFromVtilde] at hFW
    have h1 : (1 / 2 * (1 / 2 * deriv (deriv S) W) + 1) ^ 2 = 1 / 16 * (vtilde W * Q W) ^ 2 := by
      dsimp [Q, S]; field_simp [hvW]; ring
    have h2 : (1 / 2 * W * vtilde W - α + α) ^ 2 / W ^ 2 *
        ((1 / 2 * deriv S W) ^ 2 + 4 * (1 / 2 * W * vtilde W - α)) =
        1 / 16 * vtilde W ^ 2 * (deriv S W ^ 2 + 8 * S W - 16 * α) := by
      dsimp [S]; field_simp [hW]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hvW) (by linarith [h1, h2, hFW])
  have h_deriv_eq := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_sq hQ.hasDerivAt)
    ((hasDerivAt_add' (hasDerivAt_sq hS1.hasDerivAt) (hS.hasDerivAt.const_mul 8)).sub_const
      (16 * α)) hQ_sq
  rw [mchSimVtildeThirdOrderODE]; change deriv Q Z = vtilde Z * deriv S Z
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero hvZ) hS2Z))
  calc 2 * Q Z * deriv Q Z = 2 * deriv S Z * (deriv (deriv S) Z + 4) := by linarith [h_deriv_eq]
    _ = 2 * Q Z * (vtilde Z * deriv S Z) := by dsimp [Q]; field_simp [hvZ]

/-! ### 2. Correspondence with Painlevé III and Lemma 2.4 -/

/-- Specialization of the Painlevé III equation with parameters $(2, a, 0, -1)$. -/
@[expose, simp, grind =] def mchSimPainleveIIIODE (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : Prop :=
  deriv (deriv P) Z = (deriv P Z) ^ 2 / P Z - deriv P Z / Z + (2 * P Z ^ 2 + a) / Z - 1 / P Z
/-- Definitional equivalence for `mchSimPainleveIIIODE`. -/
theorem mchSimPainleveIIIODE_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimPainleveIIIODE a P Z ↔
      deriv (deriv P) Z =
        (deriv P Z) ^ 2 / P Z - deriv P Z / Z + (2 * P Z ^ 2 + a) / Z - 1 / P Z := Iff.rfl
/-- Pointwise equivalence between `mchSimPainleveIIIODE a P Z` and `painleveIIIRHS 2 a 0 (-1)`. -/
theorem mchSimPainleveIIIODE_iff_painleveIIIRHS (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimPainleveIIIODE a P Z ↔ deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) P Z := by
  rw [mchSimPainleveIIIODE, painleveIIIRHS_def]; constructor <;> intro h <;> rw [h] <;> ring
/-- Equivalence between `IsPainleveIIISolOn 2 a 0 (-1) P S` and `mchSimPainleveIIIODE a P`. -/
theorem isPainleveIIISolOn_iff_mchSimPainleveIIIODE (a : ℝ) (P : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveIIISolOn 2 a 0 (-1) P S ↔ ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧
      DifferentiableAt ℝ (deriv P) Z ∧ mchSimPainleveIIIODE a P Z := by
  simp only [isPainleveIIISolOn_iff, mchSimPainleveIIIODE_iff_painleveIIIRHS]
/-- Parameter relation $a = 2\alpha + 1$ linking Painlevé III and mCH similarity parameters. -/
@[expose, simp, grind =] def mchSimParamA (α : ℝ) : ℝ := 2 * α + 1
/-- Definitional formula for `mchSimParamA`. -/
@[simp, grind =] theorem mchSimParamA_def (α : ℝ) : mchSimParamA α = 2 * α + 1 := rfl
/-- Transformation expressing the Painlevé III transcendent $P(Z)$ in terms of $\tilde{v}(Z)$. -/
@[expose, simp, grind =] noncomputable def mchSimPFromVtilde (vtilde : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (vtilde Z)⁻¹ * (1 / 4 * deriv (deriv (fun Y ↦ Y * vtilde Y)) Z + 1) -
    1 / 4 * deriv (fun Y ↦ Y * vtilde Y) Z
/-- Map $P = \frac{Z}{2(F + \alpha)}(\tfrac{1}{2}F'' + 1) - \tfrac{1}{2}F'$ from $F$. -/
@[expose, simp, grind =] noncomputable def mchSimPFromF (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) : ℝ :=
  Z / (2 * (F Z + α)) * (1 / 2 * deriv (deriv F) Z + 1) - 1 / 2 * deriv F Z
/-- Definitional formula for `mchSimPFromF`. -/
@[simp, grind =] theorem mchSimPFromF_def (α : ℝ) (F : ℝ → ℝ) (Z : ℝ) :
    mchSimPFromF α F Z =
      Z / (2 * (F Z + α)) * (1 / 2 * deriv (deriv F) Z + 1) - 1 / 2 * deriv F Z := rfl
/-- Transformation $\tilde{v}(Z) = -(P'(Z) - 1)/P(Z)$ from $P(Z)$. -/
@[expose, simp, grind =] noncomputable def mchSimVtildeFromP (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -(deriv P Z - 1) / P Z
/-- Definitional formula for `mchSimVtildeFromP`. -/
@[simp, grind =] theorem mchSimVtildeFromP_def (P : ℝ → ℝ) (Z : ℝ) :
    mchSimVtildeFromP P Z = -(deriv P Z - 1) / P Z := rfl
/-- Transformation $F(Z) = -\frac{Z}{2P(Z)}(P'(Z) - 1) - \alpha$ from $P(Z)$. -/
@[expose, simp, grind =] noncomputable def mchSimFFromP (α : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -Z / (2 * P Z) * (deriv P Z - 1) - α
/-- Definitional formula for `mchSimFFromP`. -/
@[simp, grind =] theorem mchSimFFromP_def (α : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimFFromP α P Z = -Z / (2 * P Z) * (deriv P Z - 1) - α := rfl
/-- Under $F(Z) = \tfrac{1}{2}Z\tilde{v}(Z) - \alpha$ ($Z \neq 0$), `mchSimPFromVtilde` and
`mchSimPFromF` coincide. -/
theorem mchSimPFromVtilde_eq_mchSimPFromF (α : ℝ) (vtilde : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    mchSimPFromVtilde vtilde Z = mchSimPFromF α (mchSimFFromVtilde α vtilde) Z := by
  rw [mchSimPFromVtilde, mchSimPFromF, deriv_deriv_mchSimFFromVtilde, deriv_mchSimFFromVtilde]
  simp only [mchSimFFromVtilde]
  rw [show 2 * (1 / 2 * Z * vtilde Z - α + α) = Z * vtilde Z by ring, div_mul_eq_div_div,
    div_self hZ, one_div]; ring
/-- The map `mchSimFFromP` factors as `mchSimFFromVtilde` composed with `mchSimVtildeFromP`. -/
theorem mchSimFFromP_eq_mchSimFFromVtilde (α : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    mchSimFFromP α P Z = mchSimFFromVtilde α (mchSimVtildeFromP P) Z := by
  simp only [mchSimFFromP, mchSimFFromVtilde, mchSimVtildeFromP]; ring
/-- Converting $P$ to $F$ and then to $\tilde{v}$ recovers `mchSimVtildeFromP` ($Z \neq 0$). -/
theorem mchSimVtildeFromF_mchSimFFromP (α : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    mchSimVtildeFromF α (mchSimFFromP α P) Z = mchSimVtildeFromP P Z := by
  rw [show mchSimFFromP α P = mchSimFFromVtilde α (mchSimVtildeFromP P) by
    ext W; exact mchSimFFromP_eq_mchSimFFromVtilde α P W,
    mchSimVtildeFromF_mchSimFFromVtilde α _ hZ]
/-- First derivative of $F = \mathrm{mchSimFFromP}(\alpha, P)$ for a Painlevé III solution $P$. -/
theorem deriv_mchSimFFromP_of_painleveIIIODE (α a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : mchSimPainleveIIIODE a P Z) :
    deriv (mchSimFFromP α P) Z =
      mchSimFFromP α P Z / P Z - P Z + (2 * α + 1 - a) / (2 * P Z) := by
  have hF := (hasDerivAt_div' (hasDerivAt_mul' (hasDerivAt_neg' (hasDerivAt_id' Z))
    (hP1.hasDerivAt.sub_const 1)) (hP.hasDerivAt.const_mul 2)
    (mul_ne_zero two_ne_zero hPZ)).sub_const α
  rw [show mchSimFFromP α P = fun W ↦ (-W * (deriv P W - 1)) / (2 * P W) - α by
    ext W; simp [mchSimFFromP, div_mul_eq_mul_div], hF.deriv]
  rw [mchSimPainleveIIIODE] at hODE; rw [hODE]; dsimp only; field_simp [hZ, hPZ]; ring
/-- Second derivative identity for $F = \mathrm{mchSimFFromP}(\alpha, P)$. -/
theorem deriv_deriv_mchSimFFromP_of_painleveIIIODE (α a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ mchSimPainleveIIIODE a P W) :
    1 / 2 * deriv (deriv (mchSimFFromP α P)) Z + 1 =
      2 * (mchSimFFromP α P Z + α) / Z * (P Z + 1 / 2 * deriv (mchSimFFromP α P) Z) := by
  set F := mchSimFFromP α P
  have hF_ev : deriv F =ᶠ[𝓝 Z] fun W ↦ (F W + (2 * α + 1 - a) / 2) / P W - P W :=
    hODE.mono fun W ⟨hW, hPW, hPd, hP1d, hPODE⟩ ↦ by
      rw [deriv_mchSimFFromP_of_painleveIIIODE α a P W hW hPW hPd hP1d hPODE]
      field_simp [hPW]; ring
  have hFd_diff : DifferentiableAt ℝ F Z := by
    rw [show F = fun W ↦ (-W * (deriv P W - 1)) / (2 * P W) - α by
      ext W; simp [F]; ring]
    exact ((differentiableAt_id.neg.mul (hP1.sub (differentiableAt_const 1))).div
      (hP.const_mul 2) (mul_ne_zero two_ne_zero hPZ)).sub (differentiableAt_const α)
  have h_rhs := hasDerivAt_sub' (hasDerivAt_div'
    (hFd_diff.hasDerivAt.add_const ((2 * α + 1 - a) / 2)) hP.hasDerivAt hPZ) hP.hasDerivAt
  rw [hF_ev.deriv_eq, h_rhs.deriv,
    deriv_mchSimFFromP_of_painleveIIIODE α a P Z hZ hPZ hP hP1 hODE.self_of_nhds.2.2.2.2]
  dsimp [F, mchSimFFromP]; field_simp [hZ, hPZ]; ring
/-- Residual identity on substituting $F = \mathrm{mchSimFFromP}(\alpha, P)$ into the $F$-ODE. -/
theorem mchSimFFromP_secondDegree_residual (α a : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ mchSimPainleveIIIODE a P W) :
    (1 / 2 * deriv (deriv (mchSimFFromP α P)) Z + 1) ^ 2 -
      (mchSimFFromP α P Z + α) ^ 2 / Z ^ 2 *
        (deriv (mchSimFFromP α P) Z ^ 2 + 4 * mchSimFFromP α P Z) =
      1 / 2 * ((deriv P Z - 1) / P Z) ^ 2 * (2 * α + 1 - a) := by
  rw [deriv_deriv_mchSimFFromP_of_painleveIIIODE α a P Z hZ hPZ hP hP1 hODE,
    deriv_mchSimFFromP_of_painleveIIIODE α a P Z hZ hPZ hP hP1 hODE.self_of_nhds.2.2.2.2]
  simp only [mchSimFFromP]; field_simp [hZ, hPZ]; ring
/-- Parameter rigidity $a = 2\alpha + 1$ when $F = \mathrm{mchSimFFromP}(\alpha, P)$ solves the
second-degree ODE and $P'(Z) \neq 1$. -/
theorem mchSimParamA_eq_of_secondDegreeFODE (α a : ℝ) (P : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hP'Z : deriv P Z ≠ 1) (hP : DifferentiableAt ℝ P Z)
    (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ mchSimPainleveIIIODE a P W)
    (hFODE : mchSimSecondDegreeFODE α (mchSimFFromP α P) Z) : a = mchSimParamA α := by
  have hres := mchSimFFromP_secondDegree_residual α a P Z hZ hPZ hP hP1 hODE
  rw [mchSimSecondDegreeFODE] at hFODE; rw [hFODE, sub_self] at hres
  rw [mchSimParamA]; nlinarith [hres, sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hP'Z) hPZ)]
/-- Forward correspondence: if $P$ solves `mchSimPainleveIIIODE (2 * α + 1) P` near $Z$, then
$F = \mathrm{mchSimFFromP}(\alpha, P)$ satisfies `mchSimSecondDegreeFODE α F Z`. -/
theorem mchSimFFromP_solves_secondDegreeFODE (α : ℝ) (P : ℝ → ℝ) (Z : ℝ) (hZ : Z ≠ 0)
    (hPZ : P Z ≠ 0) (hP : DifferentiableAt ℝ P Z) (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ mchSimPainleveIIIODE (2 * α + 1) P W) :
    mchSimSecondDegreeFODE α (mchSimFFromP α P) Z := by
  have hres := mchSimFFromP_secondDegree_residual α (2 * α + 1) P Z hZ hPZ hP hP1 hODE
  rw [mchSimSecondDegreeFODE]; linarith
/-- Left-inverse property: applying `mchSimPFromF α` to `mchSimFFromP α P` recovers $P(Z)$. -/
theorem mchSimPFromF_mchSimFFromP (α a : ℝ) (P : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hP'Z : deriv P Z ≠ 1) (hP : DifferentiableAt ℝ P Z)
    (hP1 : DifferentiableAt ℝ (deriv P) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ P W ≠ 0 ∧ DifferentiableAt ℝ P W ∧
      DifferentiableAt ℝ (deriv P) W ∧ mchSimPainleveIIIODE a P W) :
    mchSimPFromF α (mchSimFFromP α P) Z = P Z := by
  have hF2 := deriv_deriv_mchSimFFromP_of_painleveIIIODE α a P Z hZ hPZ hP hP1 hODE
  have hF_add : mchSimFFromP α P Z + α ≠ 0 := by
    simp only [mchSimFFromP, sub_add_cancel]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hZ) (mul_ne_zero two_ne_zero hPZ))
      (sub_ne_zero.mpr hP'Z)
  rw [mchSimPFromF, hF2]; field_simp [hZ, hF_add]; ring
/-- Quadratic relation $P(Z)^2 + P(Z) F'(Z) - F(Z) = 0$ for `mchSimPFromF α F`. -/
theorem mchSimPFromF_quadratic_rel (α : ℝ) (F : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hFα : F Z + α ≠ 0) (hODE : mchSimSecondDegreeFODE α F Z) :
    mchSimPFromF α F Z ^ 2 + mchSimPFromF α F Z * deriv F Z - F Z = 0 := by
  rw [mchSimSecondDegreeFODE] at hODE
  have h1 : (mchSimPFromF α F Z + 1 / 2 * deriv F Z) ^ 2 = 1 / 4 * deriv F Z ^ 2 + F Z := by
    rw [show mchSimPFromF α F Z + 1 / 2 * deriv F Z =
      Z / (2 * (F Z + α)) * (1 / 2 * deriv (deriv F) Z + 1) by simp [mchSimPFromF], mul_pow, hODE]
    field_simp [hZ, hFα]; ring
  linarith
/-- Derivative formula $P'(Z) - 1 = -\frac{2P(Z)(F(Z) + \alpha)}{Z}$ for `mchSimPFromF α F`. -/
theorem deriv_mchSimPFromF_of_secondDegreeFODE (α : ℝ) (F : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hFα : F Z + α ≠ 0) (hF2Z : 1 / 2 * deriv (deriv F) Z + 1 ≠ 0)
    (hF : DifferentiableAt ℝ F Z) (hF1 : DifferentiableAt ℝ (deriv F) Z)
    (hP : DifferentiableAt ℝ (mchSimPFromF α F) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ F W + α ≠ 0 ∧ mchSimSecondDegreeFODE α F W) :
    deriv (mchSimPFromF α F) Z - 1 = -2 * mchSimPFromF α F Z * (F Z + α) / Z := by
  set P := mchSimPFromF α F
  have h0 := eq_of_hasDerivAt_eventuallyEq (hasDerivAt_sub'
    (hasDerivAt_add' (hasDerivAt_sq hP.hasDerivAt) (hasDerivAt_mul' hP.hasDerivAt hF1.hasDerivAt))
    hF.hasDerivAt) (hasDerivAt_const Z 0)
    (hODE.mono fun W ⟨hW, hFWα, hFODE⟩ ↦ mchSimPFromF_quadratic_rel α F W hW hFWα hFODE)
  have h_rel : Z / (F Z + α) * (1 / 2 * deriv (deriv F) Z + 1) * (deriv P Z - 1) =
      -2 * P Z * (1 / 2 * deriv (deriv F) Z + 1) := by
    rw [← show 2 * P Z + deriv F Z = Z / (F Z + α) * (1 / 2 * deriv (deriv F) Z + 1) by
      dsimp [P, mchSimPFromF]; field_simp [hFα]; ring]; linarith [h0]
  have h_c : Z / (F Z + α) * (deriv P Z - 1) = -2 * P Z :=
    mul_right_cancel₀ hF2Z (by linear_combination h_rel)
  apply mul_left_cancel₀ (div_ne_zero hZ hFα); rw [h_c]; field_simp [hZ, hFα]
/-- Right-inverse property `mchSimFFromP α (mchSimPFromF α F) Z = F Z`. -/
theorem mchSimFFromP_mchSimPFromF (α : ℝ) (F : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hFα : F Z + α ≠ 0) (hF2Z : 1 / 2 * deriv (deriv F) Z + 1 ≠ 0)
    (hPZ : mchSimPFromF α F Z ≠ 0) (hF : DifferentiableAt ℝ F Z)
    (hF1 : DifferentiableAt ℝ (deriv F) Z) (hP : DifferentiableAt ℝ (mchSimPFromF α F) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ F W + α ≠ 0 ∧ mchSimSecondDegreeFODE α F W) :
    mchSimFFromP α (mchSimPFromF α F) Z = F Z := by
  rw [mchSimFFromP, deriv_mchSimPFromF_of_secondDegreeFODE α F Z hZ hFα hF2Z hF hF1 hP hODE]
  field_simp [hZ, hPZ]; ring
/-- Reverse correspondence: if $F$ solves `mchSimSecondDegreeFODE α F` near $Z$, then
$P = \mathrm{mchSimPFromF}(\alpha, F)$ satisfies `mchSimPainleveIIIODE (2 * α + 1) P Z`. -/
theorem mchSimPFromF_solves_painleveIIIODE (α : ℝ) (F : ℝ → ℝ) (Z : ℝ)
    (hZ : Z ≠ 0) (hPZ : mchSimPFromF α F Z ≠ 0) (hF : DifferentiableAt ℝ F Z)
    (hP : DifferentiableAt ℝ (mchSimPFromF α F) Z)
    (hP1 : DifferentiableAt ℝ (deriv (mchSimPFromF α F)) Z)
    (hODE : ∀ᶠ W in 𝓝 Z, W ≠ 0 ∧ F W + α ≠ 0 ∧ 1 / 2 * deriv (deriv F) W + 1 ≠ 0 ∧
      DifferentiableAt ℝ F W ∧ DifferentiableAt ℝ (deriv F) W ∧
      DifferentiableAt ℝ (mchSimPFromF α F) W ∧ mchSimSecondDegreeFODE α F W) :
    mchSimPainleveIIIODE (2 * α + 1) (mchSimPFromF α F) Z := by
  set P := mchSimPFromF α F
  have hP'_ev : ∀ᶠ W in 𝓝 Z, W * (deriv P W - 1) = -2 * P W * (F W + α) := by
    filter_upwards [hODE, hODE.eventually_nhds] with W ⟨hW, hFWα, hF2W, hFd, hF1d, hPd, _⟩ hW_ev
    rw [deriv_mchSimPFromF_of_secondDegreeFODE α F W hW hFWα hF2W hFd hF1d hPd
      (hW_ev.mono fun Y hY ↦ ⟨hY.1, hY.2.1, hY.2.2.2.2.2.2⟩), mul_div_cancel₀ _ hW]
  have h_eq := eq_of_hasDerivAt_eventuallyEq
    (hasDerivAt_mul' (hasDerivAt_id' Z) (hP1.hasDerivAt.sub_const 1))
    (hasDerivAt_mul' (hP.hasDerivAt.const_mul (-2)) (hF.hasDerivAt.add_const α)) hP'_ev
  have hZ_self := hODE.self_of_nhds
  have hP'Z : Z * (deriv P Z - 1) = -2 * P Z * (F Z + α) := hP'_ev.self_of_nhds
  have h_quad := mchSimPFromF_quadratic_rel α F Z hZ hZ_self.2.1 hZ_self.2.2.2.2.2.2
  rw [mchSimPainleveIIIODE]; apply mul_left_cancel₀ (mul_ne_zero hZ hPZ)
  rw [show Z * P Z * ((deriv P Z) ^ 2 / P Z - deriv P Z / Z + (2 * P Z ^ 2 + (2 * α + 1)) / Z -
    1 / P Z) = Z * deriv P Z ^ 2 - P Z * deriv P Z + 2 * P Z ^ 3 + (2 * α + 1) * P Z - Z by
    field_simp [hZ, hPZ]; ring]
  linear_combination P Z * h_eq - (deriv P Z + 1) * hP'Z - 2 * P Z * h_quad

end Papers.arxiv_2205_14767
