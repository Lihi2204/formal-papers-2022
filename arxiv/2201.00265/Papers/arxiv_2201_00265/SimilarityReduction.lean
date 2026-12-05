module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.ReciprocalTransform

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3 (Part I): Scaling Similarity Reductions and Hodograph Representation

This module formalizes Sections 3.1–3.3 (lines 709–825) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v1`).

## Main declarations

* `Papers.arxiv_2201_00265.scalingSimilarityField`,
  `Papers.arxiv_2201_00265.scalingSimilarityMomentum`,
  `Papers.arxiv_2201_00265.scalingSimilarityProfileP`,
  `Papers.arxiv_2201_00265.spacetimeMomentum_scalingSimilarityField`,
  `Papers.arxiv_2201_00265.scalingSimilarityMomentum_rpow_eq`,
  `Papers.arxiv_2201_00265.similarityThirdOrderODE`,
  `Papers.arxiv_2201_00265.bFamilyResidual_scalingSimilarityField`,
  `Papers.arxiv_2201_00265.bFamilyResidual_scalingSimilarityField_eq_zero_iff`: scaling similarity
  ansatz $u(x, t) = t^{-1} U(z)$, $z = x + a b^{-1} \log t$ and
  reduction of to
  $(U + a b^{-1})(U_{zzz} - U_z) + (b U_z - 1)(U_{zz} - U) = 0$.
* `Papers.arxiv_2201_00265.similarityRampU`,
  `Papers.arxiv_2201_00265.similarityThirdOrderODE_similarityRampU`,
  `Papers.arxiv_2201_00265.zeroBSimilarityField`,
  `Papers.arxiv_2201_00265.zeroBSimilarityODE`,
  `Papers.arxiv_2201_00265.bFamilyResidual_zeroBSimilarityField`: ramp profile
  $U(z) = (z - z_0) / (b + 1)$ at $a = 0$ and the $b = 0$ limit with
  $\bar{a} = a b^{-1}$ (Remark 3.1).
* `Papers.arxiv_2201_00265.reciprocalSimilarityP`,
  `Papers.arxiv_2201_00265.similarityReducedU`,
  `Papers.arxiv_2201_00265.reciprocalVelocity_reciprocalSimilarityP`,
  `Papers.arxiv_2201_00265.reciprocalPDEResidual_reciprocalSimilarityP`,
  `Papers.arxiv_2201_00265.similarityHodographU`,
  `Papers.arxiv_2201_00265.similarityLogODE`,
  `Papers.arxiv_2201_00265.similarityReducedU_eq_similarityHodographU_iff_similarityLogODE`,
  `Papers.arxiv_2201_00265.reciprocalPDEResidual_reciprocalSimilarityP_eq_zero_iff_const_Ioo`,
  `Papers.arxiv_2201_00265.hasDerivAt_reciprocalSimilarity_x`,
  `Papers.arxiv_2201_00265.similarityPainleveLikeRHS`,
  `Papers.arxiv_2201_00265.IsSimilarityPainleveLikeSol`,
  `Papers.arxiv_2201_00265.similarityLogODE_eq_mul_sub`,
  `Papers.arxiv_2201_00265.similarityLogODE_eq_zero_iff`,
  `Papers.arxiv_2201_00265.similarity_hodograph_thirdOrderODE`: reciprocal similarity reduction
  $p(X, T) = T^{-1/b} P(X T^{1/b})$, reduced velocity,
  second-order Painlevé-like ODE, differential hodograph
  relation, and hodograph equivalence with .
* `Papers.arxiv_2201_00265.similarityBarPotential`,
  `Papers.arxiv_2201_00265.ermakovPotential_eq_similarityBarPotential`,
  `Papers.arxiv_2201_00265.ermakovPotential_reciprocalSimilarityP`,
  `Papers.arxiv_2201_00265.contDiffAt_three_of_isSimilarityPainleveLikeSol`,
  `Papers.arxiv_2201_00265.similarity_hodograph_parametric`,
  `similarity_hodograph_parametric_constructive`: Theorem 3.2, scaling the Ermakov–Pinney
  potential to $\bar{V}(Z)$,
  $C^3$ regularity bootstrap, and parametric as well as constructive Schrödinger representations.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v1`, Section 3, lines 709–825):
  -  (eq. 3.1),  (eq. 3.2),  (eq. 3.3),
     (eq. 3.4), and Remark 3.1.
  -  (eq. 3.5),  (eq. 3.6),  (eq. 3.7),
     (eq. 3.8), and  (eq. 3.9).
  - Theorem 3.2,  (eq. 3.10),  (eq. 3.11),
    and  (eq. 3.12).

## Formalization Notes

None in lines 709–825 of Section 3.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

/-! ### 3.1 Scaling similarity ansatz, third-order autonomous ODE, and ramp solution -/

/-- The scaling similarity velocity ansatz $u(x, t) = t^{-1} U(z)$ with similarity variable
$z = x + a b^{-1} \log t$. -/
def scalingSimilarityField (b a : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t⁻¹ * U (x + a * b⁻¹ * Real.log t)

@[simp, grind =]
theorem scalingSimilarityField_apply (b a : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    scalingSimilarityField b a U x t = t⁻¹ * U (x + a * b⁻¹ * Real.log t) := by rfl

/-- The scaling similarity momentum density ansatz $m(x, t) = t^{-1} M(z)$ with
$M(z) = U(z) - U_{zz}(z)$. -/
def scalingSimilarityMomentum (b a : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t⁻¹ * momentumDensity U (x + a * b⁻¹ * Real.log t)

@[simp, grind =]
theorem scalingSimilarityMomentum_apply (b a : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    scalingSimilarityMomentum b a U x t =
      t⁻¹ * momentumDensity U (x + a * b⁻¹ * Real.log t) := by rfl

/-- The similarity profile $P(z) = M(z)^{1/b} = (U(z) - U_{zz}(z))^{1/b}$. -/
def scalingSimilarityProfileP (b : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  (momentumDensity U z) ^ (1 / b)

@[simp, grind =]
theorem scalingSimilarityProfileP_apply (b : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    scalingSimilarityProfileP b U z = (momentumDensity U z) ^ (1 / b) := by rfl

private lemma deriv_add_shift {f : ℝ → ℝ} {c x : ℝ} (hf : DifferentiableAt ℝ f (x + c)) :
    deriv (fun y ↦ f (y + c)) x = deriv f (x + c) := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (y + c)) (deriv f (x + c) * 1) x :=
    hf.hasDerivAt.comp x ((hasDerivAt_id' x).add_const c)
  simpa using hd.deriv

private lemma deriv_scalingField_x {b a : ℝ} {U : ℝ → ℝ} (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (x t : ℝ) :
    deriv (fun y ↦ scalingSimilarityField b a U y t) x =
      t⁻¹ * deriv U (x + a * b⁻¹ * Real.log t) := by
  simp only [scalingSimilarityField_apply]
  rw [deriv_const_mul_field, deriv_add_shift (hU _)]

/-- Under $u(x, t) = t^{-1} U(z)$, the spacetime momentum density $m = u - u_{xx}$ equals
`scalingSimilarityMomentum b a U x t`. -/
theorem spacetimeMomentum_scalingSimilarityField {b a : ℝ} {U : ℝ → ℝ} (x t : ℝ)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : DifferentiableAt ℝ (deriv U) (x + a * b⁻¹ * Real.log t)) :
    spacetimeMomentum (scalingSimilarityField b a U) x t =
      scalingSimilarityMomentum b a U x t := by
  have hux : deriv (fun y ↦ scalingSimilarityField b a U y t) =
      fun y ↦ t⁻¹ * deriv U (y + a * b⁻¹ * Real.log t) :=
    funext fun y ↦ deriv_scalingField_x hU y t
  rw [spacetimeMomentum_def, hux, deriv_const_mul_field, deriv_add_shift hU',
    scalingSimilarityMomentum_apply, momentumDensity_def, scalingSimilarityField_apply]
  ring

/-- For $t > 0$ and $M(z) \ge 0$, $m(x, t)^{1/b} = t^{-1/b} P(z)$. -/
theorem scalingSimilarityMomentum_rpow_eq {b a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hM : 0 ≤ momentumDensity U (x + a * b⁻¹ * Real.log t)) :
    (scalingSimilarityMomentum b a U x t) ^ (1 / b) =
      t ^ (-1 / b) * scalingSimilarityProfileP b U (x + a * b⁻¹ * Real.log t) := by
  rw [scalingSimilarityMomentum_apply, scalingSimilarityProfileP_apply,
    Real.mul_rpow (inv_nonneg.mpr ht.le) hM, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]

/-- Left-hand side $(U + a b^{-1})(U_{zzz} - U_z) + (b U_z - 1)(U_{zz} - U)$ of the third-order
autonomous similarity ODE. -/
def similarityThirdOrderODE (b a : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  (U z + a * b⁻¹) * (deriv (deriv (deriv U)) z - deriv U z) +
    (b * deriv U z - 1) * (deriv (deriv U) z - U z)

@[simp, grind =]
theorem similarityThirdOrderODE_apply (b a : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    similarityThirdOrderODE b a U z =
      (U z + a * b⁻¹) * (deriv (deriv (deriv U)) z - deriv U z) +
        (b * deriv U z - 1) * (deriv (deriv U) z - U z) := by rfl

private lemma deriv_t_inv_comp_log {c : ℝ} {f : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (x + c * Real.log t)) :
    deriv (fun s ↦ s⁻¹ * f (x + c * Real.log s)) t =
      t ^ (-2 : ℝ) * (-f (x + c * Real.log t) + c * deriv f (x + c * Real.log t)) := by
  have hlog : HasDerivAt (fun s : ℝ ↦ x + c * Real.log s) (c * t⁻¹) t := by
    refine (((Real.hasDerivAt_log ht.ne').const_mul c).const_add x).congr_deriv ?_; ring
  have hfc : HasDerivAt (fun s : ℝ ↦ f (x + c * Real.log s))
      (deriv f (x + c * Real.log t) * (c * t⁻¹)) t := by
    simpa [Function.comp_def] using hf.hasDerivAt.comp t hlog
  rw [((hasDerivAt_inv ht.ne').fun_mul hfc).deriv, Real.rpow_neg ht.le, Real.rpow_two]
  field_simp [ht.ne']

/-- **Scaling similarity reduction of the $b$-family PDE**: for $t > 0$,
substituting $u(x, t) = t^{-1} U(x + a b^{-1} \log t)$ reduces `bFamilyResidual b u x t` to
$-t^{-2} \cdot \mathrm{similarityThirdOrderODE}\,b\,a\,U\,(x + a b^{-1} \log t)$. -/
theorem bFamilyResidual_scalingSimilarityField {b a : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hU'' : DifferentiableAt ℝ (deriv (deriv U)) (x + a * b⁻¹ * Real.log t)) :
    bFamilyResidual b (scalingSimilarityField b a U) x t =
      -(t ^ (-2 : ℝ) * similarityThirdOrderODE b a U (x + a * b⁻¹ * Real.log t)) := by
  set z := x + a * b⁻¹ * Real.log t
  have hux (s : ℝ) : deriv (fun w ↦ scalingSimilarityField b a U w s) =
      fun y ↦ s⁻¹ * deriv U (y + a * b⁻¹ * Real.log s) :=
    funext fun y ↦ deriv_scalingField_x hU y s
  have huxx (s : ℝ) : deriv (deriv (fun w ↦ scalingSimilarityField b a U w s)) =
      fun y ↦ s⁻¹ * deriv (deriv U) (y + a * b⁻¹ * Real.log s) := by
    ext y; rw [hux s, deriv_const_mul_field, deriv_add_shift (hU' _)]
  have huxxx : deriv (deriv (deriv (fun w ↦ scalingSimilarityField b a U w t))) x =
      t⁻¹ * deriv (deriv (deriv U)) z := by
    rw [huxx t, deriv_const_mul_field, deriv_add_shift hU'']
  have hut : deriv (scalingSimilarityField b a U x) t =
      t ^ (-2 : ℝ) * (-U z + a * b⁻¹ * deriv U z) := deriv_t_inv_comp_log ht (hU z)
  have huxxt : deriv (fun s ↦ deriv (deriv (fun w ↦ scalingSimilarityField b a U w s)) x) t =
      t ^ (-2 : ℝ) * (-deriv (deriv U) z + a * b⁻¹ * deriv (deriv (deriv U)) z) := by
    have heq : (fun s ↦ deriv (deriv (fun w ↦ scalingSimilarityField b a U w s)) x) =
        fun s ↦ s⁻¹ * deriv (deriv U) (x + a * b⁻¹ * Real.log s) := by ext s; rw [huxx s]
    rw [heq]; exact deriv_t_inv_comp_log ht hU''
  have ht2 : t⁻¹ * t⁻¹ = t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_two, ← inv_pow]; ring
  rw [bFamilyResidual_def, hut, huxxt, deriv_scalingField_x hU x t, congrFun (huxx t) x, huxxx,
    scalingSimilarityField_apply, similarityThirdOrderODE_apply]
  have halg :
      t ^ (-2 : ℝ) * (-U z + a * b⁻¹ * deriv U z) -
          t ^ (-2 : ℝ) * (-deriv (deriv U) z + a * b⁻¹ * deriv (deriv (deriv U)) z) +
          (b + 1) * (t⁻¹ * U z) * (t⁻¹ * deriv U z) -
          (b * (t⁻¹ * deriv U z) * (t⁻¹ * deriv (deriv U) z) +
            t⁻¹ * U z * (t⁻¹ * deriv (deriv (deriv U)) z)) =
        (t⁻¹ * t⁻¹ - t ^ (-2 : ℝ)) *
          ((b + 1) * U z * deriv U z - b * deriv U z * deriv (deriv U) z -
            U z * deriv (deriv (deriv U)) z) -
        t ^ (-2 : ℝ) * ((U z + a * b⁻¹) * (deriv (deriv (deriv U)) z - deriv U z) +
          (b * deriv U z - 1) * (deriv (deriv U) z - U z)) := by ring
  rw [halg, ht2, sub_self, zero_mul, zero_sub]

/-- For $t > 0$, $u(x, t) = t^{-1} U(z)$ solves the $b$-family PDE at $(x, t)$ if and only if
$U$ solves the third-order autonomous ODE at $z = x + a b^{-1} \log t$. -/
theorem bFamilyResidual_scalingSimilarityField_eq_zero_iff {b a : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hU'' : DifferentiableAt ℝ (deriv (deriv U)) (x + a * b⁻¹ * Real.log t)) :
    bFamilyResidual b (scalingSimilarityField b a U) x t = 0 ↔
      similarityThirdOrderODE b a U (x + a * b⁻¹ * Real.log t) = 0 := by
  have ht2 : t ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht (-2)).ne'
  rw [bFamilyResidual_scalingSimilarityField ht hU hU' hU'', neg_eq_zero]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left ht2, fun h ↦ mul_eq_zero_of_right _ h⟩

/-- The ramp similarity profile $U(z) = \frac{z - z_0}{b + 1}$. -/
def similarityRampU (b z₀ z : ℝ) : ℝ :=
  (z - z₀) / (b + 1)

@[simp, grind =]
theorem similarityRampU_apply (b z₀ z : ℝ) :
    similarityRampU b z₀ z = (z - z₀) / (b + 1) := by rfl

/-- For $b \ne -1$, $U(z) = \frac{z - z_0}{b + 1}$ solves at $a = 0$. -/
theorem similarityThirdOrderODE_similarityRampU {b z₀ z : ℝ} (hb : b + 1 ≠ 0) :
    similarityThirdOrderODE b 0 (similarityRampU b z₀) z = 0 := by
  have hd1 : deriv (similarityRampU b z₀) = fun _ ↦ 1 / (b + 1) := by
    ext w; exact (((hasDerivAt_id' w).sub_const z₀).div_const (b + 1)).deriv
  have hd2 : deriv (deriv (similarityRampU b z₀)) = fun _ ↦ 0 := by
    ext _; rw [hd1, deriv_const]
  have hd3 : deriv (deriv (deriv (similarityRampU b z₀))) z = 0 := by rw [hd2, deriv_const]
  rw [similarityThirdOrderODE_apply, hd3, hd2, hd1, similarityRampU_apply]
  field_simp [hb]
  ring

/-- For $z_0 = 0$ and $a = 0$, the scaling similarity field of `similarityRampU` coincides with
`rampVelocity`. -/
theorem scalingSimilarityField_similarityRampU_zero (b x t : ℝ) :
    scalingSimilarityField b 0 (similarityRampU b 0) x t = rampVelocity b x t := by
  simp only [scalingSimilarityField_apply, similarityRampU_apply, rampVelocity_apply,
    zero_mul, add_zero, sub_zero, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The $b = 0$ scaling similarity ansatz $u(x, t) = t^{-1} U(x + \bar{a} \log t)$ with
$\bar{a} = a b^{-1}$ (Remark 3.1). -/
def zeroBSimilarityField (aBar : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t⁻¹ * U (x + aBar * Real.log t)

@[simp, grind =]
theorem zeroBSimilarityField_apply (aBar : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    zeroBSimilarityField aBar U x t = t⁻¹ * U (x + aBar * Real.log t) := by rfl

/-- Left-hand side $(U + \bar{a})(U_{zzz} - U_z) - U_{zz} + U$ of the $b = 0$ similarity ODE
(Remark 3.1). -/
def zeroBSimilarityODE (aBar : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  (U z + aBar) * (deriv (deriv (deriv U)) z - deriv U z) - deriv (deriv U) z + U z

@[simp, grind =]
theorem zeroBSimilarityODE_apply (aBar : ℝ) (U : ℝ → ℝ) (z : ℝ) :
    zeroBSimilarityODE aBar U z =
      (U z + aBar) * (deriv (deriv (deriv U)) z - deriv U z) - deriv (deriv U) z + U z := by rfl

/-- **Remark 3.1**: for $b = 0$ and $t > 0$, $u(x, t) = t^{-1} U(x + \bar{a} \log t)$ reduces
`bFamilyResidual 0 u x t` to
$-t^{-2} \cdot \mathrm{zeroBSimilarityODE}\,\bar{a}\,U\,(x + \bar{a} \log t)$. -/
theorem bFamilyResidual_zeroBSimilarityField {aBar : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t)
    (hU : ∀ y : ℝ, DifferentiableAt ℝ U y)
    (hU' : ∀ y : ℝ, DifferentiableAt ℝ (deriv U) y)
    (hU'' : DifferentiableAt ℝ (deriv (deriv U)) (x + aBar * Real.log t)) :
    bFamilyResidual 0 (zeroBSimilarityField aBar U) x t =
      -(t ^ (-2 : ℝ) * zeroBSimilarityODE aBar U (x + aBar * Real.log t)) := by
  have heq : zeroBSimilarityField aBar U = scalingSimilarityField 1 aBar U := by
    ext y s; simp
  have h1 := bFamilyResidual_scalingSimilarityField (b := 1) (a := aBar) ht hU hU' (by simpa)
  have hux : deriv (fun y ↦ zeroBSimilarityField aBar U y t) =
      fun y ↦ t⁻¹ * deriv U (y + aBar * Real.log t) := by
    ext y; rw [heq]; simpa using deriv_scalingField_x (b := 1) (a := aBar) hU y t
  have huxx : deriv (deriv (fun y ↦ zeroBSimilarityField aBar U y t)) x =
      t⁻¹ * deriv (deriv U) (x + aBar * Real.log t) := by
    rw [hux, deriv_const_mul_field, deriv_add_shift (hU' _)]
  have ht2 : t⁻¹ * t⁻¹ = t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_two, ← inv_pow]; ring
  have hdiff : bFamilyResidual 0 (zeroBSimilarityField aBar U) x t -
      bFamilyResidual 1 (scalingSimilarityField 1 aBar U) x t =
        (t⁻¹ * t⁻¹) * (deriv U (x + aBar * Real.log t) *
          (deriv (deriv U) (x + aBar * Real.log t) - U (x + aBar * Real.log t))) := by
    rw [bFamilyResidual_def, bFamilyResidual_def, ← heq, congrFun hux x, huxx,
      zeroBSimilarityField_apply]
    ring
  rw [ht2] at hdiff
  rw [sub_eq_iff_eq_add.mp hdiff, h1]
  simp only [similarityThirdOrderODE_apply, zeroBSimilarityODE_apply, inv_one, mul_one]
  ring

/-! ### 3.2 Reciprocal similarity reduction and hodograph transformation -/

/-- The similarity reduction $p(X, T) = T^{-1/b} P(Z)$ with $Z = X T^{1/b}$ of
the third-order reciprocal $b$-family PDE. -/
def reciprocalSimilarityP (b : ℝ) (P : ℝ → ℝ) (X T : ℝ) : ℝ :=
  T ^ (-1 / b) * P (X * T ^ (1 / b))

@[simp, grind =]
theorem reciprocalSimilarityP_apply (b : ℝ) (P : ℝ → ℝ) (X T : ℝ) :
    reciprocalSimilarityP b P X T = T ^ (-1 / b) * P (X * T ^ (1 / b)) := by rfl

/-- The reduced velocity profile
$U(Z) = P(Z)^b - b^{-1} P(Z)\,\frac{\mathrm{d}}{\mathrm{d}Z}\bigl(Z P_Z / P\bigr)$ under
$p(X, T) = T^{-1/b} P(X T^{1/b})$ (lines 755–756). -/
def similarityReducedU (b : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (P Z) ^ b - b⁻¹ * P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z

@[simp, grind =]
theorem similarityReducedU_apply (b : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    similarityReducedU b P Z =
      (P Z) ^ b - b⁻¹ * P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z := by rfl

private lemma differentiableAt_similarityReducedU_of_contDiffAt3 {b : ℝ} {P : ℝ → ℝ} {Z : ℝ}
    (hP_c3 : ContDiffAt ℝ 3 P Z) (hP_pos : 0 < P Z) :
    DifferentiableAt ℝ (similarityReducedU b P) Z := by
  let g : ℝ → ℝ := fun W ↦ Real.log (P W)
  have hg_c3 : ContDiffAt ℝ 3 g Z := hP_c3.log hP_pos.ne'
  have hdg_c2 : ContDiffAt ℝ 2 (deriv g) Z := hg_c3.derivWithin (m := 2) (by norm_num)
  have hP_c2 : ContDiffAt ℝ 2 P Z := hP_c3.of_le (by norm_num)
  have hP_diff_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W :=
    (hP_c2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun W hW ↦
      hW.differentiableAt two_ne_zero
  have hP_pos_ev : ∀ᶠ W in 𝓝 Z, 0 < P W :=
    hP_c3.continuousAt.tendsto.eventually (lt_mem_nhds hP_pos)
  have hev_log : (fun W ↦ W * (deriv P W / P W)) =ᶠ[𝓝 Z] fun W ↦ W * deriv g W := by
    filter_upwards [hP_diff_ev, hP_pos_ev] with W hWd hWp
    have hgd : deriv g W = deriv P W / P W := (hWd.hasDerivAt.log hWp.ne').deriv
    rw [hgd]
  have hd_diff : DifferentiableAt ℝ (deriv (fun W ↦ W * (deriv P W / P W))) Z := by
    have hmul_c2 : ContDiffAt ℝ 2 (fun W ↦ W * deriv g W) Z := contDiffAt_id.mul hdg_c2
    have hdmul_c1 : ContDiffAt ℝ 1 (deriv (fun W ↦ W * deriv g W)) Z :=
      hmul_c2.derivWithin (m := 1) (by norm_num)
    exact (hdmul_c1.differentiableAt one_ne_zero).congr_of_eventuallyEq hev_log.deriv
  have hP_diff : DifferentiableAt ℝ P Z := hP_c3.differentiableAt (by norm_num)
  have hPb_diff : DifferentiableAt ℝ (fun W ↦ (P W) ^ b) Z :=
    (hP_diff.hasDerivAt.rpow_const (p := b) (Or.inl hP_pos.ne')).differentiableAt
  rw [show similarityReducedU b P =
      fun W ↦ (P W) ^ b - b⁻¹ * P W * deriv (fun V ↦ V * (deriv P V / P V)) W from
    funext (similarityReducedU_apply b P)]
  exact hPb_diff.sub ((hP_diff.const_mul b⁻¹).mul hd_diff)

/-- **Reciprocal velocity under similarity reduction (lines 754–756)**: for $b \ne 0$, $T > 0$,
and $P$ $C^2$ and positive near $Z = X T^{1/b}$ (including at $X = 0$),
`reciprocalVelocity b (reciprocalSimilarityP b P) X T = T⁻¹ * similarityReducedU b P Z`. -/
theorem reciprocalVelocity_reciprocalSimilarityP {b : ℝ} (hb : b ≠ 0) (P : ℝ → ℝ) {X T : ℝ}
    (hT : 0 < T) (hP_c2 : ContDiffAt ℝ 2 P (X * T ^ (1 / b)))
    (hP_pos : 0 < P (X * T ^ (1 / b))) :
    reciprocalVelocity b (reciprocalSimilarityP b P) X T =
      T⁻¹ * similarityReducedU b P (X * T ^ (1 / b)) := by
  set Z : ℝ := X * T ^ (1 / b)
  have hP_c2_ev : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 P W :=
    hP_c2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
  have hP_pos_ev : ∀ᶠ W in 𝓝 Z, 0 < P W :=
    hP_c2.continuousAt.tendsto.eventually (lt_mem_nhds hP_pos)
  have hgood_W : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 P W ∧ 0 < P W := hP_c2_ev.and hP_pos_ev
  have htend_s : Tendsto (fun s : ℝ ↦ X * s ^ (1 / b)) (𝓝 T) (𝓝 Z) :=
    tendsto_const_nhds.mul ((continuousAt_id.rpow_const (Or.inl hT.ne')).tendsto)
  have hlog_ev : (fun s ↦ deriv (fun Y ↦ Real.log (reciprocalSimilarityP b P Y s)) X) =ᶠ[𝓝 T]
      fun s ↦ s ^ (1 / b) * (deriv P (X * s ^ (1 / b)) / P (X * s ^ (1 / b))) := by
    filter_upwards [lt_mem_nhds hT, htend_s.eventually hgood_W] with s hs ⟨hs_c2, hs_pos⟩
    have hs_diff : DifferentiableAt ℝ P (X * s ^ (1 / b)) := hs_c2.differentiableAt two_ne_zero
    have hs_rpow : 0 < s ^ (-1 / b) := Real.rpow_pos_of_pos hs _
    have hp_d : HasDerivAt (fun Y ↦ reciprocalSimilarityP b P Y s)
        (s ^ (-1 / b) * (deriv P (X * s ^ (1 / b)) * s ^ (1 / b))) X := by
      rw [show (fun Y ↦ reciprocalSimilarityP b P Y s) =
          fun Y ↦ s ^ (-1 / b) * P (Y * s ^ (1 / b)) from
        funext fun Y ↦ reciprocalSimilarityP_apply b P Y s]
      refine ((hs_diff.hasDerivAt.comp X ((hasDerivAt_id' X).mul_const (s ^ (1 / b)))).const_mul
        (s ^ (-1 / b))).congr_deriv ?_
      ring
    have hp_ne : reciprocalSimilarityP b P X s ≠ 0 := by
      rw [reciprocalSimilarityP_apply]
      exact mul_ne_zero hs_rpow.ne' hs_pos.ne'
    have hlog_d := (hp_d.log hp_ne).deriv
    rw [reciprocalSimilarityP_apply] at hlog_d
    have hrpow_mul : s ^ (-1 / b) * s ^ (1 / b) = 1 := by
      rw [← Real.rpow_add hs, neg_div, neg_add_cancel, Real.rpow_zero]
    rw [hlog_d]
    calc
      s ^ (-1 / b) * (deriv P (X * s ^ (1 / b)) * s ^ (1 / b)) /
          (s ^ (-1 / b) * P (X * s ^ (1 / b)))
        = ((s ^ (-1 / b) * s ^ (1 / b)) * deriv P (X * s ^ (1 / b))) /
            (s ^ (-1 / b) * P (X * s ^ (1 / b))) := by ring
      _ = deriv P (X * s ^ (1 / b)) / (s ^ (-1 / b) * P (X * s ^ (1 / b))) := by
            rw [hrpow_mul, one_mul]
      _ = (s ^ (-1 / b))⁻¹ * (deriv P (X * s ^ (1 / b)) / P (X * s ^ (1 / b))) := by
            field_simp [hs_rpow.ne', hs_pos.ne']
      _ = s ^ (1 / b) * (deriv P (X * s ^ (1 / b)) / P (X * s ^ (1 / b))) := by
            rw [← Real.rpow_neg hs.le, neg_div, neg_neg]
  let q : ℝ → ℝ := fun W ↦ deriv P W / P W
  have hq_c1 : ContDiffAt ℝ 1 q Z :=
    (hP_c2.derivWithin (m := 1) (by norm_num)).div (hP_c2.of_le (by norm_num)) hP_pos.ne'
  have hq_diff : DifferentiableAt ℝ q Z := hq_c1.differentiableAt one_ne_zero
  have hZ_mul : deriv (fun W ↦ W * q W) Z = q Z + Z * deriv q Z := by
    have hd := ((hasDerivAt_id' Z).fun_mul hq_diff.hasDerivAt).deriv
    simpa [one_mul] using hd
  have hq_comp : HasDerivAt (fun s ↦ s ^ (1 / b) * q (X * s ^ (1 / b)))
      ((1 / b) * T ^ (1 / b - 1) * (q Z + Z * deriv q Z)) T := by
    have hs1 : HasDerivAt (fun s : ℝ ↦ s ^ (1 / b)) ((1 / b) * T ^ (1 / b - 1)) T :=
      (Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl hT.ne')).congr_deriv (by ring)
    have hs2 : HasDerivAt (fun s : ℝ ↦ q (X * s ^ (1 / b)))
        (deriv q Z * (X * ((1 / b) * T ^ (1 / b - 1)))) T :=
      hq_diff.hasDerivAt.comp (h := fun s ↦ X * s ^ (1 / b)) T (hs1.const_mul X)
    refine (hs1.fun_mul hs2).congr_deriv ?_
    change ((1 / b) * T ^ (1 / b - 1)) * q Z +
        T ^ (1 / b) * (deriv q Z * (X * ((1 / b) * T ^ (1 / b - 1)))) =
      (1 / b) * T ^ (1 / b - 1) * (q Z + Z * deriv q Z)
    dsimp only [Z]
    ring
  have hd_xt : deriv (fun s ↦ deriv (fun Y ↦ Real.log (reciprocalSimilarityP b P Y s)) X) T =
      (1 / b) * T ^ (1 / b - 1) * deriv (fun W ↦ W * (deriv P W / P W)) Z := by
    rw [hlog_ev.deriv_eq, hq_comp.deriv, hZ_mul]
  have hp_pow : (reciprocalSimilarityP b P X T) ^ b = T⁻¹ * (P Z) ^ b := by
    rw [reciprocalSimilarityP_apply,
      Real.mul_rpow (Real.rpow_pos_of_pos hT _).le hP_pos.le,
      ← Real.rpow_mul hT.le, show (-1 / b) * b = -1 by field_simp [hb], Real.rpow_neg_one]
  have hT_pow : T ^ (-1 / b) * T ^ (1 / b - 1) = T⁻¹ := by
    rw [← Real.rpow_add hT, show -1 / b + (1 / b - 1) = -1 by ring, Real.rpow_neg_one]
  rw [reciprocalVelocity_apply, hp_pow, hd_xt, reciprocalSimilarityP_apply,
    similarityReducedU_apply]
  calc
    T⁻¹ * (P Z) ^ b -
        T ^ (-1 / b) * P Z *
          ((1 / b) * T ^ (1 / b - 1) * deriv (fun W ↦ W * (deriv P W / P W)) Z)
      = T⁻¹ * (P Z) ^ b -
          (T ^ (-1 / b) * T ^ (1 / b - 1)) *
            (b⁻¹ * P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z) := by
          simp only [one_div]; ring
    _ = T⁻¹ * ((P Z) ^ b - b⁻¹ * P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z) := by
          rw [hT_pow]; ring

/-- **Similarity reduction of the reciprocal PDE (lines 757–761)**: for $b \ne 0$, $T > 0$,
and $P$ $C^3$ and positive near $Z = X T^{1/b}$ (for all $X \in \mathbb{R}$, including $X = 0$),
`reciprocalPDEResidual b (reciprocalSimilarityP b P) X T` reduces to a total $Z$-derivative:
$T^{1/b - 1} \frac{\mathrm{d}}{\mathrm{d}Z}\bigl(b^{-1} Z / P(Z) - U_{\mathrm{red}}(Z)\bigr)$. -/
theorem reciprocalPDEResidual_reciprocalSimilarityP {b : ℝ} (hb : b ≠ 0) (P : ℝ → ℝ) {X T : ℝ}
    (hT : 0 < T) (hP_c3 : ContDiffAt ℝ 3 P (X * T ^ (1 / b)))
    (hP_pos : 0 < P (X * T ^ (1 / b))) :
    reciprocalPDEResidual b (reciprocalSimilarityP b P) X T =
      T ^ (1 / b - 1) *
        deriv (fun W ↦ b⁻¹ * W / P W - similarityReducedU b P W) (X * T ^ (1 / b)) := by
  set Z : ℝ := X * T ^ (1 / b)
  have hP_diff : DifferentiableAt ℝ P Z := hP_c3.differentiableAt (by norm_num)
  have hP_c2 : ContDiffAt ℝ 2 P Z := hP_c3.of_le (by norm_num)
  have hinv_T : deriv (fun s ↦ 1 / reciprocalSimilarityP b P X s) T =
      T ^ (1 / b - 1) * deriv (fun W ↦ b⁻¹ * W / P W) Z := by
    have hs_ev : (fun s ↦ 1 / reciprocalSimilarityP b P X s) =ᶠ[𝓝 T]
        fun s ↦ s ^ (1 / b) / P (X * s ^ (1 / b)) := by
      filter_upwards [lt_mem_nhds hT] with s hs
      rw [reciprocalSimilarityP_apply, one_div, mul_inv_rev,
        ← Real.rpow_neg hs.le, neg_div, neg_neg, mul_comm, div_eq_mul_inv]
      ring
    have hnum_d : HasDerivAt (fun s : ℝ ↦ s ^ (1 / b)) ((1 / b) * T ^ (1 / b - 1)) T :=
      (Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl hT.ne')).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun s : ℝ ↦ P (X * s ^ (1 / b)))
        (deriv P Z * (X * ((1 / b) * T ^ (1 / b - 1)))) T :=
      hP_diff.hasDerivAt.comp T (hnum_d.const_mul X)
    have hq_d := (hnum_d.fun_div hden_d hP_pos.ne').deriv
    have hW_d : HasDerivAt (fun W ↦ b⁻¹ * W / P W)
        ((b⁻¹ * P Z - b⁻¹ * Z * deriv P Z) / (P Z) ^ 2) Z := by
      refine (((hasDerivAt_id' Z).const_mul b⁻¹).fun_div hP_diff.hasDerivAt
        hP_pos.ne').congr_deriv ?_
      ring
    rw [hs_ev.deriv_eq, hq_d, hW_d.deriv]
    dsimp only [Z]
    simp only [one_div]
    ring
  have hflux_X : deriv (fun Y ↦ reciprocalSimilarityP b P Y T *
      deriv (fun s ↦ deriv (fun W ↦ Real.log (reciprocalSimilarityP b P W s)) Y) T -
      (reciprocalSimilarityP b P Y T) ^ b) X =
      -(T ^ (1 / b - 1) * deriv (similarityReducedU b P) Z) := by
    have hP_c2_ev : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 P W :=
      hP_c2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    have hP_pos_ev : ∀ᶠ W in 𝓝 Z, 0 < P W :=
      hP_c3.continuousAt.tendsto.eventually (lt_mem_nhds hP_pos)
    have htend_Y : Tendsto (fun Y : ℝ ↦ Y * T ^ (1 / b)) (𝓝 X) (𝓝 Z) :=
      continuousAt_id.mul continuousAt_const
    have hvel_ev : (fun Y ↦ reciprocalSimilarityP b P Y T *
        deriv (fun s ↦ deriv (fun W ↦ Real.log (reciprocalSimilarityP b P W s)) Y) T -
        (reciprocalSimilarityP b P Y T) ^ b) =ᶠ[𝓝 X]
        fun Y ↦ -(T⁻¹ * similarityReducedU b P (Y * T ^ (1 / b))) := by
      filter_upwards [htend_Y.eventually (hP_c2_ev.and hP_pos_ev)] with Y ⟨hYc2, hYpos⟩
      have hrv := reciprocalVelocity_reciprocalSimilarityP hb P hT hYc2 hYpos
      rw [reciprocalVelocity_apply] at hrv
      linarith
    have hU_diff : DifferentiableAt ℝ (similarityReducedU b P) Z :=
      differentiableAt_similarityReducedU_of_contDiffAt3 hP_c3 hP_pos
    have hd_comp : HasDerivAt (fun Y ↦ -(T⁻¹ * similarityReducedU b P (Y * T ^ (1 / b))))
        (-(T⁻¹ * (deriv (similarityReducedU b P) Z * T ^ (1 / b)))) X := by
      have h1 : HasDerivAt (fun Y ↦ similarityReducedU b P (Y * T ^ (1 / b)))
          (deriv (similarityReducedU b P) Z * T ^ (1 / b)) X :=
        (hU_diff.hasDerivAt.comp (h := fun Y ↦ Y * T ^ (1 / b)) X
          ((hasDerivAt_id' X).mul_const (T ^ (1 / b)))).congr_deriv (by ring)
      exact (h1.const_mul T⁻¹).neg
    have hT_pow : T⁻¹ * T ^ (1 / b) = T ^ (1 / b - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one, mul_comm]
    rw [hvel_ev.deriv_eq, hd_comp.deriv]
    calc
      -(T⁻¹ * (deriv (similarityReducedU b P) Z * T ^ (1 / b)))
        = -((T⁻¹ * T ^ (1 / b)) * deriv (similarityReducedU b P) Z) := by ring
      _ = -(T ^ (1 / b - 1) * deriv (similarityReducedU b P) Z) := by rw [hT_pow]
  have hd_sub : deriv (fun W ↦ b⁻¹ * W / P W - similarityReducedU b P W) Z =
      deriv (fun W ↦ b⁻¹ * W / P W) Z - deriv (similarityReducedU b P) Z := by
    have h1 : DifferentiableAt ℝ (fun W ↦ b⁻¹ * W / P W) Z :=
      (differentiableAt_id.const_mul b⁻¹).div hP_diff hP_pos.ne'
    have h2 : DifferentiableAt ℝ (similarityReducedU b P) Z :=
      differentiableAt_similarityReducedU_of_contDiffAt3 hP_c3 hP_pos
    exact deriv_sub h1 h2
  rw [reciprocalPDEResidual_apply, hinv_T, hflux_X, hd_sub]
  ring

/-- The hodograph profile $U(Z) = \frac{1}{b}\bigl(\frac{Z}{P(Z)} - a\bigr)$. -/
def similarityHodographU (b a Z P_val : ℝ) : ℝ :=
  (1 / b) * (Z / P_val - a)

@[simp, grind =]
theorem similarityHodographU_apply (b a Z P_val : ℝ) :
    similarityHodographU b a Z P_val = (1 / b) * (Z / P_val - a) := by rfl

/-- Left-hand side $P \frac{\mathrm{d}}{\mathrm{d}Z}(Z P_Z / P) - b P^b + Z / P - a$ of the
second-order logarithmic similarity ODE. -/
def similarityLogODE (b a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z - b * (P Z) ^ b + Z / P Z - a

@[simp, grind =]
theorem similarityLogODE_apply (b a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    similarityLogODE b a P Z =
      P Z * deriv (fun W ↦ W * (deriv P W / P W)) Z - b * (P Z) ^ b + Z / P Z - a := by rfl

/-- Exact algebraic identity linking `similarityLogODE`, `similarityHodographU`, and
`similarityReducedU`: for $b \ne 0$,
$\mathrm{similarityLogODE}\,b\,a\,P\,Z =
b\bigl(\mathrm{similarityHodographU}\,b\,a\,Z\,(P\,Z) - \mathrm{similarityReducedU}\,b\,P\,Z\bigr)$.
-/
theorem similarityLogODE_eq_mul_sub_similarityReducedU {b : ℝ} (hb : b ≠ 0) (a : ℝ) (P : ℝ → ℝ)
    (Z : ℝ) :
    similarityLogODE b a P Z =
      b * (similarityHodographU b a Z (P Z) - similarityReducedU b P Z) := by
  rw [similarityLogODE_apply, similarityHodographU_apply, similarityReducedU_apply]
  field_simp [hb]
  ring

/-- For $b \ne 0$, the reduced similarity velocity agrees with the hodograph profile
$U(Z) = \frac{1}{b}(Z / P(Z) - a)$ if and only if $P$ satisfies at $Z$. -/
theorem similarityReducedU_eq_similarityHodographU_iff_similarityLogODE {b : ℝ} (hb : b ≠ 0)
    (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    similarityReducedU b P Z = similarityHodographU b a Z (P Z) ↔ similarityLogODE b a P Z = 0 := by
  rw [similarityLogODE_eq_mul_sub_similarityReducedU hb, mul_eq_zero, or_iff_right hb, sub_eq_zero,
    eq_comm]

/-- Pointwise integration step (lines 759–770): if $b \ne 0$ and
$b^{-1} Z / P(Z) - U_{\mathrm{red}}(Z) = a b^{-1}$, then $U_{\mathrm{red}}(Z)$ equals
`similarityHodographU b a Z (P Z)` and `similarityLogODE b a P Z = 0`. -/
theorem similarityReducedU_eq_and_similarityLogODE_eq_zero_of_sub_eq {b : ℝ} (hb : b ≠ 0)
    (a : ℝ) {P : ℝ → ℝ} {Z : ℝ}
    (hconst : b⁻¹ * Z / P Z - similarityReducedU b P Z = a * b⁻¹) :
    similarityReducedU b P Z = similarityHodographU b a Z (P Z) ∧
      similarityLogODE b a P Z = 0 := by
  have hU : similarityReducedU b P Z = similarityHodographU b a Z (P Z) := by
    rw [similarityHodographU_apply, one_div]
    calc
      similarityReducedU b P Z = b⁻¹ * Z / P Z - a * b⁻¹ := by rw [← hconst]; ring
      _ = b⁻¹ * (Z / P Z - a) := by ring
  exact ⟨hU, (similarityReducedU_eq_similarityHodographU_iff_similarityLogODE hb a P Z).mp hU⟩

/-- **Interval integration equivalence for the reciprocal similarity PDE (lines 757–770)**:
for $b \ne 0$, $T > 0$, and $P$ $C^3$ and positive on $(A, B)$, `reciprocalSimilarityP b P`
solves the reciprocal $b$-family PDE on $\{X : X T^{1/b} \in (A, B)\}$ at time
$T$ if and only if there exists an integration constant $a \in \mathbb{R}$ such that on $(A, B)$,
$b^{-1} Z / P(Z) - U_{\mathrm{red}}(Z) = a b^{-1}$, `similarityReducedU b P Z =
similarityHodographU b a Z (P Z)`, and `similarityLogODE b a P Z = 0`. -/
theorem reciprocalPDEResidual_reciprocalSimilarityP_eq_zero_iff_const_Ioo {b A B T : ℝ}
    (hb : b ≠ 0) (hT : 0 < T) {P : ℝ → ℝ}
    (hP_c3 : ∀ Z ∈ Ioo A B, ContDiffAt ℝ 3 P Z)
    (hP_pos : ∀ Z ∈ Ioo A B, 0 < P Z) :
    (∀ X : ℝ, X * T ^ (1 / b) ∈ Ioo A B →
        reciprocalPDEResidual b (reciprocalSimilarityP b P) X T = 0) ↔
      ∃ a : ℝ, ∀ Z ∈ Ioo A B,
        b⁻¹ * Z / P Z - similarityReducedU b P Z = a * b⁻¹ ∧
          similarityReducedU b P Z = similarityHodographU b a Z (P Z) ∧
          similarityLogODE b a P Z = 0 := by
  constructor
  · intro hpde
    rcases (Ioo A B).eq_empty_or_nonempty with h_empty | ⟨Z₀, hZ₀⟩
    · exact ⟨0, fun Z hZ ↦ (h_empty ▸ hZ).elim⟩
    · let f : ℝ → ℝ := fun W ↦ b⁻¹ * W / P W - similarityReducedU b P W
      have hf_diff : ∀ Z ∈ Ioo A B, DifferentiableAt ℝ f Z := fun Z hZ ↦
        ((differentiableAt_id.const_mul b⁻¹).div ((hP_c3 Z hZ).differentiableAt (by norm_num))
          (hP_pos Z hZ).ne').sub (differentiableAt_similarityReducedU_of_contDiffAt3
          (hP_c3 Z hZ) (hP_pos Z hZ))
      have hf_deriv : ∀ Z ∈ Ioo A B, deriv f Z = 0 := fun Z hZ ↦ by
        let X : ℝ := Z * T ^ (-1 / b)
        have hXZ : X * T ^ (1 / b) = Z := by
          dsimp only [X]
          rw [mul_assoc, ← Real.rpow_add hT, neg_div, neg_add_cancel, Real.rpow_zero, mul_one]
        have hres := hpde X (hXZ ▸ hZ)
        rw [reciprocalPDEResidual_reciprocalSimilarityP hb P hT (hXZ ▸ hP_c3 Z hZ)
          (hXZ ▸ hP_pos Z hZ), hXZ, mul_eq_zero] at hres
        exact hres.resolve_left (Real.rpow_pos_of_pos hT _).ne'
      let a : ℝ := f Z₀ * b
      refine ⟨a, fun Z hZ ↦ ?_⟩
      have hconst : f Z = a * b⁻¹ := by
        calc
          f Z = f Z₀ := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
            (fun W hW ↦ (hf_diff W hW).differentiableWithinAt) hf_deriv hZ hZ₀
          _ = a * b⁻¹ := by dsimp only [a]; field_simp [hb]
      exact ⟨hconst, similarityReducedU_eq_and_similarityLogODE_eq_zero_of_sub_eq hb a hconst⟩
  · rintro ⟨a, ha⟩ X hX
    set Z : ℝ := X * T ^ (1 / b)
    have hev : (fun W ↦ b⁻¹ * W / P W - similarityReducedU b P W) =ᶠ[𝓝 Z] fun _ ↦ a * b⁻¹ :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hX) fun W hW ↦ (ha W hW).1
    rw [reciprocalPDEResidual_reciprocalSimilarityP hb P hT (hP_c3 Z hX) (hP_pos Z hX),
      hev.deriv_eq, deriv_const, mul_zero]

/-- **Differential hodograph relation (, lines 774–782)**: if $z'(W) = 1 / P(W)$
at $Z = X T^{1/b}$ ($T > 0$, $b \ne 0$, $P(Z) \ne 0$), then setting
$x(X, T) = z(X T^{1/b}) - a b^{-1} \log T$ gives
$\partial_X x = 1 / p(X, T)$ and $\partial_T x = T^{-1} U(Z)$ with
$p(X, T) = T^{-1/b} P(Z)$ and $U(Z) = \frac{1}{b}(Z / P(Z) - a)$. -/
theorem hasDerivAt_reciprocalSimilarity_x (b a : ℝ) {P z : ℝ → ℝ} {X T : ℝ}
    (hT : 0 < T) (hP_ne : P (X * T ^ (1 / b)) ≠ 0)
    (hz : HasDerivAt z (1 / P (X * T ^ (1 / b))) (X * T ^ (1 / b))) :
    let x : ℝ → ℝ → ℝ := fun Y s ↦ z (Y * s ^ (1 / b)) - a * b⁻¹ * Real.log s
    HasDerivAt (fun Y ↦ x Y T) (1 / reciprocalSimilarityP b P X T) X ∧
      HasDerivAt (fun s ↦ x X s)
        (T⁻¹ * similarityHodographU b a (X * T ^ (1 / b)) (P (X * T ^ (1 / b)))) T := by
  intro x
  set Z : ℝ := X * T ^ (1 / b)
  constructor
  · have hcomp : HasDerivAt (fun Y ↦ z (Y * T ^ (1 / b)))
        ((1 / P Z) * T ^ (1 / b)) X :=
      (hz.comp X ((hasDerivAt_id' X).mul_const (T ^ (1 / b)))).congr_deriv (by ring)
    have hx_d : HasDerivAt (fun Y ↦ x Y T) ((1 / P Z) * T ^ (1 / b)) X :=
      hcomp.sub_const (a * b⁻¹ * Real.log T)
    refine hx_d.congr_deriv ?_
    rw [reciprocalSimilarityP_apply, one_div_mul_eq_div,
      div_eq_div_iff hP_ne (mul_ne_zero (Real.rpow_pos_of_pos hT _).ne' hP_ne)]
    calc
      T ^ (1 / b) * (T ^ (-1 / b) * P Z) = (T ^ (1 / b) * T ^ (-1 / b)) * P Z := by ring
      _ = 1 * P Z := by
          rw [← Real.rpow_add hT, show 1 / b + -1 / b = 0 by ring, Real.rpow_zero]
  · have hs_rpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 / b)) ((1 / b) * T ^ (1 / b - 1)) T :=
      (Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl hT.ne')).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun s ↦ z (X * s ^ (1 / b)))
        ((1 / P Z) * (X * ((1 / b) * T ^ (1 / b - 1)))) T :=
      hz.comp T (hs_rpow.const_mul X)
    have hlog : HasDerivAt (fun s ↦ a * b⁻¹ * Real.log s) (a * b⁻¹ * T⁻¹) T :=
      (Real.hasDerivAt_log hT.ne').const_mul (a * b⁻¹)
    refine (hcomp.sub hlog).congr_deriv ?_
    have hT_pow : T ^ (1 / b - 1) = T ^ (1 / b) * T⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one]
    rw [hT_pow, similarityHodographU_apply]
    dsimp only [Z]
    simp only [one_div]
    field_simp

/-- **Converse differential hodograph relation (, lines 774–782)**: if $x(X, T)$
satisfies $\partial_X x(X, T) = 1 / p(X, T)$ and $\partial_T x(X, T) = T^{-1} U(Z)$ with
$p(X, T) = T^{-1/b} P(Z)$ and $U(Z) = \frac{1}{b}(Z / P(Z) - a)$ ($T > 0$), then
$z(X, T) := x(X, T) + a b^{-1} \log T$ satisfies $\partial_X z = P(Z)^{-1} \partial_X Z$ and
$\partial_T z = P(Z)^{-1} \partial_T Z$, and its fixed-$T$ slice
$W \mapsto z(W T^{-1/b}, T)$ satisfies $\mathrm{d}z / \mathrm{d}W = 1 / P(Z)$ at $Z = X T^{1/b}$. -/
theorem hasDerivAt_similarity_z_of_reciprocal_x (b a : ℝ) {P : ℝ → ℝ} {x : ℝ → ℝ → ℝ} {X T : ℝ}
    (hT : 0 < T) (hP_ne : P (X * T ^ (1 / b)) ≠ 0)
    (hx_X : HasDerivAt (fun Y ↦ x Y T) (1 / reciprocalSimilarityP b P X T) X)
    (hx_T : HasDerivAt (fun s ↦ x X s)
      (T⁻¹ * similarityHodographU b a (X * T ^ (1 / b)) (P (X * T ^ (1 / b)))) T) :
    let zXT : ℝ → ℝ → ℝ := fun Y s ↦ x Y s + a * b⁻¹ * Real.log s
    HasDerivAt (fun Y ↦ zXT Y T) ((1 / P (X * T ^ (1 / b))) * T ^ (1 / b)) X ∧
      HasDerivAt (fun s ↦ zXT X s)
        ((1 / P (X * T ^ (1 / b))) * (X * ((1 / b) * T ^ (1 / b - 1)))) T ∧
      HasDerivAt (fun W ↦ zXT (W * T ^ (-1 / b)) T)
        (1 / P (X * T ^ (1 / b))) (X * T ^ (1 / b)) := by
  intro zXT
  set Z : ℝ := X * T ^ (1 / b)
  have h1 : HasDerivAt (fun Y ↦ zXT Y T) ((1 / P Z) * T ^ (1 / b)) X := by
    refine (hx_X.add_const (a * b⁻¹ * Real.log T)).congr_deriv ?_
    rw [reciprocalSimilarityP_apply, one_div_mul_eq_div,
      div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hT _).ne' hP_ne) hP_ne]
    calc
      1 * P Z = (T ^ (-1 / b) * T ^ (1 / b)) * P Z := by
          rw [← Real.rpow_add hT, show -1 / b + 1 / b = 0 by ring, Real.rpow_zero, one_mul]
      _ = T ^ (1 / b) * (T ^ (-1 / b) * P Z) := by ring
  have h2 : HasDerivAt (fun s ↦ zXT X s) ((1 / P Z) * (X * ((1 / b) * T ^ (1 / b - 1)))) T := by
    have hlog : HasDerivAt (fun s ↦ a * b⁻¹ * Real.log s) (a * b⁻¹ * T⁻¹) T :=
      (Real.hasDerivAt_log hT.ne').const_mul (a * b⁻¹)
    refine (hx_T.add hlog).congr_deriv ?_
    have hT_pow : T ^ (1 / b - 1) = T ^ (1 / b) * T⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one]
    rw [hT_pow, similarityHodographU_apply]
    dsimp only [Z]
    simp only [one_div]
    field_simp [hP_ne]
    ring
  have h3 : HasDerivAt (fun W ↦ zXT (W * T ^ (-1 / b)) T) (1 / P Z) Z := by
    have hW : HasDerivAt (fun W : ℝ ↦ W * T ^ (-1 / b)) (T ^ (-1 / b)) Z := by
      simpa using (hasDerivAt_id' Z).mul_const (T ^ (-1 / b))
    have hZX : Z * T ^ (-1 / b) = X := by
      dsimp only [Z]
      rw [mul_assoc, ← Real.rpow_add hT, show 1 / b + -1 / b = 0 by ring,
        Real.rpow_zero, mul_one]
    have hcomp := (hZX ▸ h1).comp Z hW
    refine hcomp.congr_deriv ?_
    rw [mul_assoc, ← Real.rpow_add hT, show 1 / b + -1 / b = 0 by ring,
      Real.rpow_zero, mul_one]
  exact ⟨h1, h2, h3⟩

/-- Right-hand side $\frac{1}{P} P_Z^2 - \frac{1}{Z} P_Z + \frac{1}{Z}(b P^b + a) - \frac{1}{P}$
of the Painlevé-like second-order similarity ODE. -/
def similarityPainleveLikeRHS (b a Z P P' : ℝ) : ℝ :=
  P' ^ 2 / P - P' / Z + (b * P ^ b + a) / Z - 1 / P

@[simp, grind =]
theorem similarityPainleveLikeRHS_apply (b a Z P P' : ℝ) :
    similarityPainleveLikeRHS b a Z P P' =
      P' ^ 2 / P - P' / Z + (b * P ^ b + a) / Z - 1 / P := by rfl

/-- A function $P : \mathbb{R} \to \mathbb{R}$ solves the Painlevé-like second-order similarity
ODE on $S \subseteq \mathbb{R}$ if for every $Z \in S$, $Z \ne 0$,
$P(Z) \ne 0$, $P$ is twice differentiable at $Z$, and
$P_{ZZ}(Z) = \mathrm{similarityPainleveLikeRHS}\,b\,a\,Z\,(P\,Z)\,(P_Z\,Z)$. -/
def IsSimilarityPainleveLikeSol (b a : ℝ) (P : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧ DifferentiableAt ℝ (deriv P) Z ∧
    deriv (deriv P) Z = similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)

@[simp, grind =]
theorem isSimilarityPainleveLikeSol_iff {b a : ℝ} {P : ℝ → ℝ} {S : Set ℝ} :
    IsSimilarityPainleveLikeSol b a P S ↔
      ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧ DifferentiableAt ℝ (deriv P) Z ∧
        deriv (deriv P) Z = similarityPainleveLikeRHS b a Z (P Z) (deriv P Z) := by rfl

private lemma hasDerivAt_mul_deriv_div {P : ℝ → ℝ} {Z : ℝ} (hP_ne : P Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hdP : DifferentiableAt ℝ (deriv P) Z) :
    HasDerivAt (fun W ↦ W * (deriv P W / P W))
      (deriv P Z / P Z + Z * ((deriv (deriv P) Z * P Z - (deriv P Z) ^ 2) / (P Z) ^ 2)) Z := by
  refine ((hasDerivAt_id' Z).fun_mul (hdP.hasDerivAt.fun_div hP.hasDerivAt hP_ne)).congr_deriv ?_
  ring

/-- For $Z \ne 0$ and $P(Z) \ne 0$, the logarithmic similarity ODE residual
equals $Z \bigl(P_{ZZ}(Z) - \mathrm{similarityPainleveLikeRHS}\,b\,a\,Z\,(P\,Z)\,(P_Z\,Z)\bigr)$. -/
theorem similarityLogODE_eq_mul_sub (b a : ℝ) {P : ℝ → ℝ} {Z : ℝ} (hZ : Z ≠ 0) (hP_ne : P Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hdP : DifferentiableAt ℝ (deriv P) Z) :
    similarityLogODE b a P Z =
      Z * (deriv (deriv P) Z - similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)) := by
  rw [similarityLogODE_apply, (hasDerivAt_mul_deriv_div hP_ne hP hdP).deriv,
    similarityPainleveLikeRHS_apply]
  field_simp [hZ, hP_ne]
  ring

/-- Equivalence between and for $Z \ne 0$ and
$P(Z) \ne 0$. -/
theorem similarityLogODE_eq_zero_iff (b a : ℝ) {P : ℝ → ℝ} {Z : ℝ} (hZ : Z ≠ 0) (hP_ne : P Z ≠ 0)
    (hP : DifferentiableAt ℝ P Z) (hdP : DifferentiableAt ℝ (deriv P) Z) :
    similarityLogODE b a P Z = 0 ↔
      deriv (deriv P) Z = similarityPainleveLikeRHS b a Z (P Z) (deriv P Z) := by
  rw [similarityLogODE_eq_mul_sub b a hZ hP_ne hP hdP, mul_eq_zero, or_iff_right hZ, sub_eq_zero]

/-- **Hodograph equivalence (, ,  $\Rightarrow$
)**: for $b \ne 0$, if $P$ solves near $Z \ne 0$ with
$P(Z) > 0$, $z'(W) = 1 / P(W)$, and $U(z(W)) = \frac{1}{b}(W / P(W) - a)$ near $Z$, then $U$
solves the third-order autonomous ODE at $z(Z)$. -/
theorem similarity_hodograph_thirdOrderODE {b a : ℝ} (hb : b ≠ 0) {P z U : ℝ → ℝ} {Z : ℝ}
    (hZ : Z ≠ 0) (hP_pos : 0 < P Z)
    (hP_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W)
    (hdP_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv P) W)
    (hP_ode : ∀ᶠ W in 𝓝 Z, deriv (deriv P) W = similarityPainleveLikeRHS b a W (P W) (deriv P W))
    (hz_ev : ∀ᶠ W in 𝓝 Z, HasDerivAt z (1 / P W) W)
    (hU_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ U (z W))
    (hdU_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv U) (z W))
    (hddU : DifferentiableAt ℝ (deriv (deriv U)) (z Z))
    (hUz_ev : ∀ᶠ W in 𝓝 Z, U (z W) = similarityHodographU b a W (P W)) :
    similarityThirdOrderODE b a U (z Z) = 0 := by
  have hP_cont : ContinuousAt P Z :=
    DifferentiableAt.continuousAt (Filter.Eventually.self_of_nhds hP_ev)
  have hP_pos_ev : ∀ᶠ W in 𝓝 Z, 0 < P W := continuousAt_const.eventually_lt hP_cont hP_pos
  have hd1_ev : ∀ᶠ W in 𝓝 Z, deriv U (z W) = (1 / b) * (1 - W * deriv P W / P W) := by
    filter_upwards [hP_pos_ev, hP_ev, hz_ev, hU_ev, hUz_ev.eventually_nhds] with
      W hPW hPW_d hzW hUW hUzW_nhds
    have hP_ne : P W ≠ 0 := hPW.ne'
    have hcomp : HasDerivAt (fun Y ↦ U (z Y)) (deriv U (z W) * (1 / P W)) W := by
      simpa [Function.comp_def] using hUW.hasDerivAt.comp W hzW
    have hhod : HasDerivAt (fun Y ↦ similarityHodographU b a Y (P Y))
        ((1 / b) * ((P W - W * deriv P W) / (P W) ^ 2)) W := by
      rw [show (fun Y ↦ similarityHodographU b a Y (P Y)) =
          fun Y ↦ (1 / b) * (Y / P Y - a) from
        funext fun Y ↦ similarityHodographU_apply b a Y (P Y)]
      refine (((hasDerivAt_id' W).fun_div hPW_d.hasDerivAt hP_ne).sub_const a).const_mul (1 / b)
        |>.congr_deriv ?_; ring
    have heq : deriv U (z W) * (1 / P W) = (1 / b) * ((P W - W * deriv P W) / (P W) ^ 2) := by
      rw [← hcomp.deriv, ← hhod.deriv, Filter.EventuallyEq.deriv_eq hUzW_nhds]
    calc
      deriv U (z W) = (deriv U (z W) * (1 / P W)) * P W := by field_simp [hP_ne]
      _ = (1 / b) * (1 - W * deriv P W / P W) := by rw [heq]; field_simp [hb, hP_ne]
  have hd2_ev : ∀ᶠ W in 𝓝 Z, deriv (deriv U) (z W) - U (z W) = -((P W) ^ b) := by
    filter_upwards [eventually_ne_nhds hZ, hP_pos_ev, hP_ev, hdP_ev, hP_ode, hz_ev, hdU_ev,
      hUz_ev, hd1_ev.eventually_nhds] with W hW hPW hPW_d hdPW_d hodeW hzW hdUW hUzW hd1W_nhds
    have hP_ne : P W ≠ 0 := hPW.ne'
    have hcomp : HasDerivAt (fun Y ↦ deriv U (z Y)) (deriv (deriv U) (z W) * (1 / P W)) W := by
      simpa [Function.comp_def] using hdUW.hasDerivAt.comp W hzW
    have hmul_d := hasDerivAt_mul_deriv_div hP_ne hPW_d hdPW_d
    have hrhs_d : HasDerivAt (fun Y ↦ (1 / b) * (1 - Y * deriv P Y / P Y))
        (-(1 / b) * (deriv P W / P W +
          W * ((deriv (deriv P) W * P W - (deriv P W) ^ 2) / (P W) ^ 2))) W := by
      refine ((((hasDerivAt_const W (1 : ℝ)).sub hmul_d).const_mul (1 / b)).congr_of_eventuallyEq
        (Eventually.of_forall fun Y ↦ by simp [mul_div_assoc])).congr_deriv ?_; ring
    have heq : deriv (deriv U) (z W) * (1 / P W) =
        -(1 / b) * (deriv P W / P W +
          W * ((deriv (deriv P) W * P W - (deriv P W) ^ 2) / (P W) ^ 2)) := by
      rw [← hcomp.deriv, ← hrhs_d.deriv, Filter.EventuallyEq.deriv_eq hd1W_nhds]
    have hddU : deriv (deriv U) (z W) =
        -(1 / b) * (P W * (deriv P W / P W +
          W * ((deriv (deriv P) W * P W - (deriv P W) ^ 2) / (P W) ^ 2))) := by
      calc
        deriv (deriv U) (z W) = (deriv (deriv U) (z W) * (1 / P W)) * P W := by field_simp [hP_ne]
        _ = _ := by rw [heq]; ring
    have hlog : P W * (deriv P W / P W +
          W * ((deriv (deriv P) W * P W - (deriv P W) ^ 2) / (P W) ^ 2)) -
        b * (P W) ^ b + W / P W - a = 0 := by
      have hl := (similarityLogODE_eq_zero_iff b a hW hP_ne hPW_d hdPW_d).mpr hodeW
      rwa [similarityLogODE_apply, hmul_d.deriv] at hl
    rw [hddU, hUzW, similarityHodographU_apply]
    have hb_inv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
    linear_combination -(1 / b) * hlog - hb_inv * ((P W) ^ b)
  have hP_ne : P Z ≠ 0 := hP_pos.ne'
  have hzZ := Filter.Eventually.self_of_nhds hz_ev
  have hcomp3 : HasDerivAt (fun Y ↦ deriv (deriv U) (z Y) - U (z Y))
      ((deriv (deriv (deriv U)) (z Z) - deriv U (z Z)) * (1 / P Z)) Z := by
    simpa [Function.comp_def] using
      (hddU.hasDerivAt.sub (Filter.Eventually.self_of_nhds hU_ev).hasDerivAt).comp Z hzZ
  have hrpow_d : HasDerivAt (fun Y ↦ -((P Y) ^ b)) (-(b * (P Z) ^ (b - 1) * deriv P Z)) Z := by
    refine (((Filter.Eventually.self_of_nhds hP_ev).hasDerivAt.rpow_const
      (p := b) (Or.inl hP_ne)).neg).congr_deriv ?_; ring
  have heq3 : (deriv (deriv (deriv U)) (z Z) - deriv U (z Z)) * (1 / P Z) =
      -(b * (P Z) ^ (b - 1) * deriv P Z) := by
    rw [← hcomp3.deriv, ← hrpow_d.deriv, Filter.EventuallyEq.deriv_eq hd2_ev]
  have hddU_sub : deriv (deriv (deriv U)) (z Z) - deriv U (z Z) = -b * (P Z) ^ b * deriv P Z := by
    have hpow : (P Z) ^ (b - 1) * P Z = (P Z) ^ b := by
      rw [← Real.rpow_add_one hP_ne, sub_add_cancel]
    calc
      deriv (deriv (deriv U)) (z Z) - deriv U (z Z)
        = ((deriv (deriv (deriv U)) (z Z) - deriv U (z Z)) * (1 / P Z)) * P Z := by
            field_simp [hP_ne]
      _ = -b * (P Z) ^ b * deriv P Z := by rw [heq3, ← hpow]; ring
  rw [similarityThirdOrderODE_apply, hddU_sub, Filter.Eventually.self_of_nhds hd2_ev,
    Filter.Eventually.self_of_nhds hd1_ev, Filter.Eventually.self_of_nhds hUz_ev,
    similarityHodographU_apply]
  field_simp [hb, hP_ne]
  ring

/-! ### 3.3 Theorem 3.2: Parametric and constructive Schrödinger representation -/

private lemma contDiffAt_succ_of_hasDerivAt {f f' : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : ContDiffAt ℝ n f' x) :
    ContDiffAt ℝ ((n : ℕ∞ω) + 1) f x := by
  rw [contDiffAt_succ_iff_hasFDerivAt]
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ) 1
  refine ⟨fun y ↦ L (f' y), ?_, L.contDiff.contDiffAt.comp x hf'⟩
  rcases eventually_nhds_iff.mp hf with ⟨U, hU, hU_open, hxU⟩
  have hL : ∀ y, ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' y) = L (f' y) := fun y ↦
    ContinuousLinearMap.ext fun v ↦ by simp [L, ContinuousLinearMap.smulRight_apply]
  refine ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ ?_⟩
  dsimp only
  rw [← hL y]
  exact (hU y hy).hasFDerivAt

/-- **$C^3$ regularity bootstrap for**: any positive solution $P$ of
`IsSimilarityPainleveLikeSol b a P S` on an open set $S \subseteq \mathbb{R}$ is automatically
$C^3$ at every $Z \in S$. -/
theorem contDiffAt_three_of_isSimilarityPainleveLikeSol {b a : ℝ} {P : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hP_pos : ∀ W ∈ S, 0 < P W)
    (hode : IsSimilarityPainleveLikeSol b a P S) {Z : ℝ} (hZ : Z ∈ S) :
    ContDiffAt ℝ 3 P Z := by
  have hP_cont : ContinuousOn P S :=
    continuousOn_of_forall_continuousAt fun W hW ↦ (hode W hW).2.2.1.continuousAt
  have hdP_cont : ContinuousOn (deriv P) S :=
    continuousOn_of_forall_continuousAt fun W hW ↦ (hode W hW).2.2.2.1.continuousAt
  have hP_c1 : ∀ W ∈ S, ContDiffAt ℝ 1 P W := fun W hW ↦ by
    have hf : ∀ᶠ Y in 𝓝 W, HasDerivAt P (deriv P Y) Y :=
      eventually_of_mem (hS.mem_nhds hW) fun Y hY ↦ (hode Y hY).2.2.1.hasDerivAt
    have hd_c0 : ContDiffAt ℝ 0 (deriv P) W := contDiffAt_zero.mpr ⟨S, hS.mem_nhds hW, hdP_cont⟩
    exact contDiffAt_succ_of_hasDerivAt hf hd_c0
  let rhs : ℝ → ℝ := fun Y ↦ similarityPainleveLikeRHS b a Y (P Y) (deriv P Y)
  have hrhs_cont : ContinuousOn rhs S := by
    have hfun : rhs = fun Y ↦ (deriv P Y) ^ 2 / P Y - deriv P Y / Y +
        (b * (P Y) ^ b + a) / Y - 1 / P Y :=
      funext fun Y ↦ similarityPainleveLikeRHS_apply b a Y (P Y) (deriv P Y)
    rw [hfun]
    have h1 : ContinuousOn (fun Y ↦ (deriv P Y) ^ 2 / P Y) S :=
      (hdP_cont.pow 2).div hP_cont fun Y hY ↦ (hP_pos Y hY).ne'
    have h2 : ContinuousOn (fun Y ↦ deriv P Y / Y) S :=
      hdP_cont.div continuousOn_id fun Y hY ↦ (hode Y hY).1
    have h3 : ContinuousOn (fun Y ↦ (b * (P Y) ^ b + a) / Y) S :=
      (((continuousOn_const.mul (hP_cont.rpow_const fun Y hY ↦ Or.inl (hP_pos Y hY).ne')).add
        continuousOn_const)).div continuousOn_id fun Y hY ↦ (hode Y hY).1
    have h4 : ContinuousOn (fun Y ↦ 1 / P Y) S :=
      continuousOn_const.div hP_cont fun Y hY ↦ (hP_pos Y hY).ne'
    exact ((h1.sub h2).add h3).sub h4
  have hddP_cont : ContinuousOn (deriv (deriv P)) S :=
    hrhs_cont.congr fun Y hY ↦ (hode Y hY).2.2.2.2
  have hdP_c1 : ContDiffAt ℝ 1 (deriv P) Z := by
    have hf : ∀ᶠ Y in 𝓝 Z, HasDerivAt (deriv P) (deriv (deriv P) Y) Y :=
      eventually_of_mem (hS.mem_nhds hZ) fun Y hY ↦ (hode Y hY).2.2.2.1.hasDerivAt
    have hdd_c0 : ContDiffAt ℝ 0 (deriv (deriv P)) Z :=
      contDiffAt_zero.mpr ⟨S, hS.mem_nhds hZ, hddP_cont⟩
    exact contDiffAt_succ_of_hasDerivAt hf hdd_c0
  have hrhs_c1 : ContDiffAt ℝ 1 rhs Z := by
    have hfun : rhs = fun Y ↦ (deriv P Y) ^ 2 / P Y - deriv P Y / Y +
        (b * (P Y) ^ b + a) / Y - 1 / P Y :=
      funext fun Y ↦ similarityPainleveLikeRHS_apply b a Y (P Y) (deriv P Y)
    rw [hfun]
    have hZ_ne : Z ≠ 0 := (hode Z hZ).1
    have hP_ne : P Z ≠ 0 := (hP_pos Z hZ).ne'
    have h1 : ContDiffAt ℝ 1 (fun Y ↦ (deriv P Y) ^ 2 / P Y) Z :=
      (hdP_c1.pow 2).div (hP_c1 Z hZ) hP_ne
    have h2 : ContDiffAt ℝ 1 (fun Y ↦ deriv P Y / Y) Z :=
      hdP_c1.div contDiffAt_id hZ_ne
    have h3 : ContDiffAt ℝ 1 (fun Y ↦ (b * (P Y) ^ b + a) / Y) Z :=
      ((contDiffAt_const.mul ((hP_c1 Z hZ).rpow_const_of_ne hP_ne)).add
        contDiffAt_const).div contDiffAt_id hZ_ne
    have h4 : ContDiffAt ℝ 1 (fun Y ↦ 1 / P Y) Z :=
      contDiffAt_const.div (hP_c1 Z hZ) hP_ne
    exact ((h1.sub h2).add h3).sub h4
  have hddP_c1 : ContDiffAt ℝ 1 (deriv (deriv P)) Z := by
    refine hrhs_c1.congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hZ] with Y hY
    exact (hode Y hY).2.2.2.2
  have hdP_c2 : ContDiffAt ℝ 2 (deriv P) Z := by
    have hf : ∀ᶠ Y in 𝓝 Z, HasDerivAt (deriv P) (deriv (deriv P) Y) Y :=
      eventually_of_mem (hS.mem_nhds hZ) fun Y hY ↦ (hode Y hY).2.2.2.1.hasDerivAt
    exact contDiffAt_succ_of_hasDerivAt hf hddP_c1
  have hP_f : ∀ᶠ Y in 𝓝 Z, HasDerivAt P (deriv P Y) Y :=
    eventually_of_mem (hS.mem_nhds hZ) fun Y hY ↦ (hode Y hY).2.2.1.hasDerivAt
  exact contDiffAt_succ_of_hasDerivAt hP_f hdP_c2

/-- The similarity Schrödinger potential
$\bar{V}(Z) = -\frac{1}{4 P^2}(P_Z^2 - 1) + \frac{1}{2 Z P}(P_Z - b P^b - a)$. -/
def similarityBarPotential (b a Z P P' : ℝ) : ℝ :=
  -(1 / (4 * P ^ 2)) * (P' ^ 2 - 1) + (1 / (2 * Z * P)) * (P' - b * P ^ b - a)

@[simp, grind =]
theorem similarityBarPotential_apply (b a Z P P' : ℝ) :
    similarityBarPotential b a Z P P' =
      -(1 / (4 * P ^ 2)) * (P' ^ 2 - 1) + (1 / (2 * Z * P)) * (P' - b * P ^ b - a) := by rfl

/-- When $P$ satisfies at $Z \ne 0$ with $P(Z) \ne 0$,
`ermakovPotential P Z` coincides with `similarityBarPotential`. -/
theorem ermakovPotential_eq_similarityBarPotential {b a : ℝ} {P : ℝ → ℝ} {Z : ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0)
    (hode : deriv (deriv P) Z = similarityPainleveLikeRHS b a Z (P Z) (deriv P Z)) :
    ermakovPotential P Z = similarityBarPotential b a Z (P Z) (deriv P Z) := by
  rw [ermakovPotential_def, hode, similarityPainleveLikeRHS_apply, similarityBarPotential_apply]
  field_simp [hZ, hP]
  ring

/-- **Ermakov potential under reciprocal similarity scaling (lines 820–824)**: for $T > 0$
and $p(X, T) = T^{-1/b} P(X T^{1/b})$,
$\mathrm{ermakovPotential}(p(\cdot, T))(X) =
T^{2/b} \cdot \mathrm{ermakovPotential}\,P\,(X T^{1/b})$. -/
theorem ermakovPotential_reciprocalSimilarityP (b : ℝ) (P : ℝ → ℝ) {X T : ℝ} (hT : 0 < T) :
    ermakovPotential (fun Y ↦ reciprocalSimilarityP b P Y T) X =
      T ^ (2 / b) * ermakovPotential P (X * T ^ (1 / b)) := by
  let c : ℝ := T ^ (1 / b)
  let d : ℝ := T ^ (-1 / b)
  have hd_ne : d ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hfun : (fun Y ↦ reciprocalSimilarityP b P Y T) = fun Y ↦ d * P (c * Y) := by
    ext Y
    rw [reciprocalSimilarityP_apply, mul_comm c Y]
  have hd1 : ∀ Y : ℝ, deriv (fun W ↦ d * P (c * W)) Y = d * (c * deriv P (c * Y)) := fun Y ↦ by
    rw [deriv_const_mul_field, deriv_comp_mul_left c P Y, smul_eq_mul]
  have hd2 : deriv (deriv (fun W ↦ d * P (c * W))) X = d * (c * (c * deriv (deriv P) (c * X))) := by
    have hfun1 : deriv (fun W ↦ d * P (c * W)) = fun Y ↦ d * (c * deriv P (c * Y)) := funext hd1
    rw [hfun1, deriv_const_mul_field, deriv_const_mul_field, deriv_comp_mul_left c (deriv P) X,
      smul_eq_mul]
  have hdc : d * c = 1 := by
    dsimp only [d, c]
    rw [← Real.rpow_add hT, neg_div, neg_add_cancel, Real.rpow_zero]
  have hT2 : d⁻¹ * c = T ^ (2 / b) ∧ (d ^ 2)⁻¹ = T ^ (2 / b) := by
    dsimp only [d, c]
    have h1 : (T ^ (-1 / b))⁻¹ = T ^ (1 / b) := by
      rw [← Real.rpow_neg hT.le, neg_div, neg_neg]
    have h2 : T ^ (1 / b) * T ^ (1 / b) = T ^ (2 / b) := by
      rw [← Real.rpow_add hT]
      congr 1
      ring
    refine ⟨by rw [h1, h2], ?_⟩
    rw [← inv_pow, h1, sq, h2]
  rw [hfun, ermakovPotential_apply, ermakovPotential_apply, hd2, hd1 X, mul_comm c X]
  have hd1_val : d * (c * deriv P (X * c)) = deriv P (X * c) := by
    calc
      d * (c * deriv P (X * c)) = (d * c) * deriv P (X * c) := by ring
      _ = deriv P (X * c) := by rw [hdc, one_mul]
  have hd2_val : d * (c * (c * deriv (deriv P) (X * c))) = c * deriv (deriv P) (X * c) := by
    calc
      d * (c * (c * deriv (deriv P) (X * c))) = (d * c) * (c * deriv (deriv P) (X * c)) := by
          ring
      _ = c * deriv (deriv P) (X * c) := by rw [hdc, one_mul]
  rw [hd1_val, hd2_val]
  by_cases hP0 : P (X * c) = 0
  · have hP0' : P (X * T ^ b⁻¹) = 0 := by simpa [c] using hP0
    simp [hP0, hP0']
  · calc
      -(1 / (2 * (d * P (X * c)))) * (c * deriv (deriv P) (X * c)) +
          1 / (4 * (d * P (X * c)) ^ 2) * ((deriv P (X * c)) ^ 2 - 1)
        = (d⁻¹ * c) * (-(1 / (2 * P (X * c))) * deriv (deriv P) (X * c)) +
            (d ^ 2)⁻¹ * (1 / (4 * (P (X * c)) ^ 2) * ((deriv P (X * c)) ^ 2 - 1)) := by
          field_simp [hd_ne, hP0]
      _ = T ^ (2 / b) *
            (-(1 / (2 * P (X * c))) * deriv (deriv P) (X * c) +
              1 / (4 * (P (X * c)) ^ 2) * ((deriv P (X * c)) ^ 2 - 1)) := by
          rw [hT2.1, hT2.2]; ring

/-- Combining `ermakovPotential_reciprocalSimilarityP` with gives
$V(X, T) = T^{2/b} \bar{V}(Z)$ (, lines 820–824). -/
theorem ermakovPotential_reciprocalSimilarityP_eq_similarityBarPotential
    {b a : ℝ} {P : ℝ → ℝ} {X T : ℝ} (hT : 0 < T)
    (hZ : X * T ^ (1 / b) ≠ 0) (hP : P (X * T ^ (1 / b)) ≠ 0)
    (hode : deriv (deriv P) (X * T ^ (1 / b)) =
      similarityPainleveLikeRHS b a (X * T ^ (1 / b)) (P (X * T ^ (1 / b)))
        (deriv P (X * T ^ (1 / b)))) :
    ermakovPotential (fun Y ↦ reciprocalSimilarityP b P Y T) X =
      T ^ (2 / b) * similarityBarPotential b a (X * T ^ (1 / b))
        (P (X * T ^ (1 / b))) (deriv P (X * T ^ (1 / b))) := by
  rw [ermakovPotential_reciprocalSimilarityP b P hT,
    ermakovPotential_eq_similarityBarPotential hZ hP hode]

/-- **Theorem 3.2**: for $b \ne 0$, if $P$ solves on a
connected open set $S$ containing $Z \ne 0$ with $P > 0$, $\psi_\pm$ solve
$(\partial_Z^2 + \bar{V}(Z))\psi_\pm = 0$ with $W(\psi_+, \psi_-)(Z) = 1$
and $P = \psi_+ \psi_-$, and $z(W) = \log(\psi_+(W)/\psi_-(W)) + z_0$,
$U(z(W)) = \frac{1}{b}(W / P(W) - a)$, then $z'(Z) = 1 / P(Z)$ and $U$ solves
at $z(Z)$. -/
theorem similarity_hodograph_parametric {b a z₀ : ℝ} (hb : b ≠ 0) {P ψ₁ ψ₂ z U : ℝ → ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S) {Z : ℝ} (hZ_mem : Z ∈ S)
    (hZ : Z ≠ 0) (hP_pos : ∀ W ∈ S, 0 < P W)
    (hP_ode : IsSimilarityPainleveLikeSol b a P S)
    (hψ₁ : ∀ W ∈ S, DifferentiableAt ℝ ψ₁ W)
    (hdψ₁ : ∀ W ∈ S, DifferentiableAt ℝ (deriv ψ₁) W)
    (hψ₂ : ∀ W ∈ S, DifferentiableAt ℝ ψ₂ W)
    (hdψ₂ : ∀ W ∈ S, DifferentiableAt ℝ (deriv ψ₂) W)
    (heq₁ : ∀ W ∈ S, deriv (deriv ψ₁) W +
      similarityBarPotential b a W (P W) (deriv P W) * ψ₁ W = 0)
    (heq₂ : ∀ W ∈ S, deriv (deriv ψ₂) W +
      similarityBarPotential b a W (P W) (deriv P W) * ψ₂ W = 0)
    (hW_Z : schrodingerWronskian ψ₁ ψ₂ Z = 1)
    (hprod : ∀ W ∈ S, P W = ψ₁ W * ψ₂ W)
    (hz_def : ∀ W : ℝ, z W = Real.log (ψ₁ W / ψ₂ W) + z₀)
    (hU_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ U (z W))
    (hdU_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv U) (z W))
    (hddU : DifferentiableAt ℝ (deriv (deriv U)) (z Z))
    (hUz_ev : ∀ᶠ W in 𝓝 Z, U (z W) = similarityHodographU b a W (P W)) :
    HasDerivAt z (1 / P Z) Z ∧ similarityThirdOrderODE b a U (z Z) = 0 := by
  have hW_hd : ∀ W ∈ S, HasDerivAt (schrodingerWronskian ψ₁ ψ₂) 0 W := fun W hW ↦
    hasDerivAt_schrodingerWronskian_eq_zero
      (V := fun Y ↦ similarityBarPotential b a Y (P Y) (deriv P Y))
      (hψ₁ W hW) (hdψ₁ W hW) (hψ₂ W hW) (hdψ₂ W hW) (heq₁ W hW) (heq₂ W hW)
  have hW_const : ∀ W ∈ S, schrodingerWronskian ψ₁ ψ₂ W = 1 := fun W hW ↦
    (hS_open.is_const_of_deriv_eq_zero hS_conn
      (fun Y hY ↦ (hW_hd Y hY).differentiableAt.differentiableWithinAt)
      (fun Y hY ↦ (hW_hd Y hY).deriv) hW hZ_mem).trans hW_Z
  have hz_ev : ∀ᶠ W in 𝓝 Z, HasDerivAt z (1 / P W) W := by
    filter_upwards [hS_open.mem_nhds hZ_mem] with W hW
    have hprod_ne : ψ₁ W * ψ₂ W ≠ 0 := by rw [← hprod W hW]; exact (hP_pos W hW).ne'
    have hlog := (hasDerivAt_log_div_psi_eq_inv (hψ₁ W hW) (hψ₂ W hW)
      (left_ne_zero_of_mul hprod_ne) (right_ne_zero_of_mul hprod_ne)
      (hW_const W hW)).add_const z₀
    have hfn : (fun Y ↦ Real.log (ψ₁ Y / ψ₂ Y) + z₀) = z := by ext Y; exact (hz_def Y).symm
    rwa [hfn, ← hprod W hW] at hlog
  have hzZ := Filter.Eventually.self_of_nhds hz_ev
  exact ⟨hzZ, similarity_hodograph_thirdOrderODE hb hZ (hP_pos Z hZ_mem)
    (by filter_upwards [hS_open.mem_nhds hZ_mem] with W hW; exact (hP_ode W hW).2.2.1)
    (by filter_upwards [hS_open.mem_nhds hZ_mem] with W hW; exact (hP_ode W hW).2.2.2.1)
    (by filter_upwards [hS_open.mem_nhds hZ_mem] with W hW; exact (hP_ode W hW).2.2.2.2)
    hz_ev hU_ev hdU_ev hddU hUz_ev⟩

/-- **Constructive Theorem 3.2 (, lines 790–824)**: given any $b \ne 0$ and
positive solution $P$ of on an open interval $(A, B)$ containing $Z_0$,
bootstrapping $P \in C^3$ at $Z_0$, constructing unit-Wronskian Schrödinger wavefunctions
$\psi_\pm$ with $P = \psi_+ \psi_-$ via `exists_schrodinger_product_of_pos`, and inverting
$z(W) = \log(\psi_+(W) / \psi_-(W)) + z_0$ via `ContDiffAt.localInverse` produces $C^3$ local
similarity profiles $U$ solving at $z(Z_0)$. -/
theorem similarity_hodograph_parametric_constructive {b a z₀ A B Z₀ : ℝ}
    (hb : b ≠ 0) (hZ₀ : Z₀ ∈ Ioo A B) {P : ℝ → ℝ}
    (hP_pos : ∀ W ∈ Ioo A B, 0 < P W)
    (hP_ode : IsSimilarityPainleveLikeSol b a P (Ioo A B)) :
    ∃ ψ₁ ψ₂ z U : ℝ → ℝ,
      (∀ W ∈ Ioo A B,
        0 < ψ₁ W ∧ 0 < ψ₂ W ∧
          ψ₁ W * ψ₂ W = P W ∧
          schrodingerWronskian ψ₁ ψ₂ W = 1 ∧
          DifferentiableAt ℝ ψ₁ W ∧ DifferentiableAt ℝ (deriv ψ₁) W ∧
          DifferentiableAt ℝ ψ₂ W ∧ DifferentiableAt ℝ (deriv ψ₂) W ∧
          deriv (deriv ψ₁) W + similarityBarPotential b a W (P W) (deriv P W) * ψ₁ W = 0 ∧
          deriv (deriv ψ₂) W + similarityBarPotential b a W (P W) (deriv P W) * ψ₂ W = 0 ∧
          HasDerivAt z (1 / P W) W ∧
          z W = Real.log (ψ₁ W / ψ₂ W) + z₀) ∧
      ContDiffAt ℝ 3 U (z Z₀) ∧
      (∀ᶠ W in 𝓝 Z₀, U (z W) = similarityHodographU b a W (P W)) ∧
      similarityThirdOrderODE b a U (z Z₀) = 0 := by
  obtain ⟨ψ₁, ψ₂, hψ_prop, _⟩ := exists_schrodinger_product_of_pos hZ₀ P fun W hW ↦
    ⟨hP_pos W hW, (hP_ode W hW).2.2.1, (hP_ode W hW).2.2.2.1⟩
  let z : ℝ → ℝ := fun W ↦ Real.log (ψ₁ W / ψ₂ W) + z₀
  have hz_deriv : ∀ W ∈ Ioo A B, HasDerivAt z (1 / P W) W := fun W hW ↦ by
    rcases hψ_prop W hW with ⟨h1pos, h2pos, hprod, hW_wr, h1d, _, h2d, _⟩
    have hlog := (hasDerivAt_log_div_psi_eq_inv h1d h2d h1pos.ne' h2pos.ne' hW_wr).add_const z₀
    rwa [hprod] at hlog
  have hP_c3 : ContDiffAt ℝ 3 P Z₀ :=
    contDiffAt_three_of_isSimilarityPainleveLikeSol isOpen_Ioo hP_pos hP_ode hZ₀
  have hP0_ne : P Z₀ ≠ 0 := (hP_pos Z₀ hZ₀).ne'
  have hz_c3 : ContDiffAt ℝ 3 z Z₀ := by
    have hinv_c2 : ContDiffAt ℝ 2 (fun W ↦ 1 / P W) Z₀ :=
      (contDiffAt_const.div hP_c3 hP0_ne).of_le (by norm_num)
    exact contDiffAt_succ_of_hasDerivAt
      (eventually_of_mem (isOpen_Ioo.mem_nhds hZ₀) hz_deriv) hinv_c2
  let L_equiv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ (1 / P Z₀) * x
      invFun := fun x ↦ P Z₀ * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by dsimp; field_simp [hP0_ne]
      right_inv := fun x ↦ by dsimp; field_simp [hP0_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hL_fderiv : HasFDerivAt z (L_equiv : ℝ →L[ℝ] ℝ) Z₀ := by
    convert (hz_deriv Z₀ hZ₀).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [L_equiv, mul_comm]
  let Z_of_z : ℝ → ℝ := hz_c3.localInverse hL_fderiv (by decide : (3 : WithTop ℕ∞) ≠ 0)
  have hZ_at : Z_of_z (z Z₀) = Z₀ :=
    hz_c3.localInverse_apply_image hL_fderiv (by decide : (3 : WithTop ℕ∞) ≠ 0)
  have hZ_left : ∀ᶠ W in 𝓝 Z₀, Z_of_z (z W) = W := by
    have h := (hz_c3.hasStrictFDerivAt hL_fderiv
      (by decide : (3 : WithTop ℕ∞) ≠ 0)).eventually_left_inverse
    dsimp only [Z_of_z, ContDiffAt.localInverse]
    exact h
  have hZ_c3 : ContDiffAt ℝ 3 Z_of_z (z Z₀) :=
    hz_c3.to_localInverse hL_fderiv (by decide : (3 : WithTop ℕ∞) ≠ 0)
  let U : ℝ → ℝ := fun y ↦ similarityHodographU b a (Z_of_z y) (P (Z_of_z y))
  have hP_comp_c3 : ContDiffAt ℝ 3 (fun y ↦ P (Z_of_z y)) (z Z₀) :=
    (hZ_at ▸ hP_c3).comp (z Z₀) hZ_c3
  have hU_c3 : ContDiffAt ℝ 3 U (z Z₀) := by
    have hfun : U = fun y ↦ (1 / b) * (Z_of_z y / P (Z_of_z y) - a) :=
      funext fun y ↦ similarityHodographU_apply b a (Z_of_z y) (P (Z_of_z y))
    rw [hfun]
    exact contDiffAt_const.mul ((hZ_c3.div hP_comp_c3 (by rw [hZ_at]; exact hP0_ne)).sub
      contDiffAt_const)
  have hdU_c2 : ContDiffAt ℝ 2 (deriv U) (z Z₀) := hU_c3.derivWithin (m := 2) (by norm_num)
  have hddU_c1 : ContDiffAt ℝ 1 (deriv (deriv U)) (z Z₀) :=
    hdU_c2.derivWithin (m := 1) (by norm_num)
  have hz_cont : ContinuousAt z Z₀ := hz_c3.continuousAt
  have hU_ev : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ U (z W) :=
    hz_cont.tendsto.eventually ((hU_c3.eventually
      (by decide : (3 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt (by norm_num))
  have hdU_ev : ∀ᶠ W in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (z W) :=
    hz_cont.tendsto.eventually ((hdU_c2.eventually
      (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).mono fun y hy ↦
      hy.differentiableAt two_ne_zero)
  have hddU : DifferentiableAt ℝ (deriv (deriv U)) (z Z₀) :=
    hddU_c1.differentiableAt one_ne_zero
  have hUz_ev : ∀ᶠ W in 𝓝 Z₀, U (z W) = similarityHodographU b a W (P W) :=
    hZ_left.mono fun W hW ↦ by dsimp only [U]; rw [hW]
  have h_all : ∀ W ∈ Ioo A B,
      0 < ψ₁ W ∧ 0 < ψ₂ W ∧
        ψ₁ W * ψ₂ W = P W ∧
        schrodingerWronskian ψ₁ ψ₂ W = 1 ∧
        DifferentiableAt ℝ ψ₁ W ∧ DifferentiableAt ℝ (deriv ψ₁) W ∧
        DifferentiableAt ℝ ψ₂ W ∧ DifferentiableAt ℝ (deriv ψ₂) W ∧
        deriv (deriv ψ₁) W + similarityBarPotential b a W (P W) (deriv P W) * ψ₁ W = 0 ∧
        deriv (deriv ψ₂) W + similarityBarPotential b a W (P W) (deriv P W) * ψ₂ W = 0 ∧
        HasDerivAt z (1 / P W) W ∧
        z W = Real.log (ψ₁ W / ψ₂ W) + z₀ := by
    intro W hW
    rcases hψ_prop W hW with ⟨h1p, h2p, hpr, hWr, h1d, h1dd, h2d, h2dd, hs1, hs2, _⟩
    have hV : ermakovPotential P W = similarityBarPotential b a W (P W) (deriv P W) :=
      ermakovPotential_eq_similarityBarPotential (hP_ode W hW).1 (hP_pos W hW).ne'
        (hP_ode W hW).2.2.2.2
    rw [hV] at hs1 hs2
    exact ⟨h1p, h2p, hpr, hWr, h1d, h1dd, h2d, h2dd, hs1, hs2, hz_deriv W hW, rfl⟩
  have hode_third : similarityThirdOrderODE b a U (z Z₀) = 0 :=
    (similarity_hodograph_parametric hb isOpen_Ioo isPreconnected_Ioo hZ₀ (hP_ode Z₀ hZ₀).1
      hP_pos hP_ode
      (fun W hW ↦ (h_all W hW).2.2.2.2.1) (fun W hW ↦ (h_all W hW).2.2.2.2.2.1)
      (fun W hW ↦ (h_all W hW).2.2.2.2.2.2.1) (fun W hW ↦ (h_all W hW).2.2.2.2.2.2.2.1)
      (fun W hW ↦ (h_all W hW).2.2.2.2.2.2.2.2.1) (fun W hW ↦ (h_all W hW).2.2.2.2.2.2.2.2.2.1)
      (h_all Z₀ hZ₀).2.2.2.1 (fun W hW ↦ (h_all W hW).2.2.1.symm)
      (fun _ ↦ rfl) hU_ev hdU_ev hddU hUz_ev).2
  exact ⟨ψ₁, ψ₂, z, U, h_all, hU_c3, hUz_ev, hode_third⟩

end Papers.arxiv_2201_00265

end
