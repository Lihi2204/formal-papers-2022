module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characteristic Calculus, Reparametrization Invariance, and Change of Variables

This module establishes the characteristic-curve and coordinate-transformation lemmas from
Sections 2 and 3 of `char_pal_gen.tex`.

## Main declarations

* `characteristic_quadratic_decomposition_a_ne_zero`,
  `characteristic_quadratic_decomposition_c_ne_zero`,
  `characteristic_quadratic_decomposition_ac_zero`,
  `characteristic_parametric_curve`: Eq. (2.2) factorizations and parametric ODE identity.
* `betaCoeff_sq_of_isCharacteristicOn`, `jacobianDet2_ne_zero_of_isCharDiffeoOn`,
  `betaCoeff_ne_zero`: nonvanishing of the Jacobian determinant and transformed mixed coefficient
  `β`.
* `charParallelogram_comp_strictMono`, `exists_deriv_eq_zero_of_not_monotone`,
  `jacobianDet2_comp_fst_eq`, `monotone_or_antitone_of_jacobianDet2_ne_zero`:
  Remarks 1 and 2 on invariance of `Π` and its vertices under characteristic reparametrization.
* `hyperbolicOp_comp_eq`, `partialX₁_comp_inv`, `partialX₂_comp_inv`:
  the second-order hyperbolic operator transformation formula into characteristic coordinates.
* `intervalIntegral_intervalIntegral_partialX₁X₂`,
  `intervalIntegral_intervalIntegral_mixed`: two-dimensional Fundamental Theorem of Calculus
  on coordinate rectangles.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 2 (, , lines 101–120): quadratic decompositions and
    parametric curve identity.
  - Section 3 (Remarks 1–2, lines 128–152; Lemma 1 transformation, lines 181–201).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Characteristic quadratic factorizations and parametric ODE (Section 2) -/

section CharacteristicAlgebra

/-- Decomposition of the characteristic quadratic form when `a ≠ 0` and `b² - a c ≥ 0`. -/
theorem characteristic_quadratic_decomposition_a_ne_zero {a b c p₁ p₂ : ℝ}
    (ha : a ≠ 0) (hdisc : 0 ≤ b ^ 2 - a * c) :
    a * p₁ ^ 2 + 2 * b * p₁ * p₂ + c * p₂ ^ 2 = 0 ↔
      a * p₁ + (b - Real.sqrt (b ^ 2 - a * c)) * p₂ = 0 ∨
        a * p₁ + (b + Real.sqrt (b ^ 2 - a * c)) * p₂ = 0 := by
  have hsq : Real.sqrt (b ^ 2 - a * c) ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hdisc
  have hid : a * (a * p₁ ^ 2 + 2 * b * p₁ * p₂ + c * p₂ ^ 2) =
      (a * p₁ + (b - Real.sqrt (b ^ 2 - a * c)) * p₂) *
        (a * p₁ + (b + Real.sqrt (b ^ 2 - a * c)) * p₂) := by
    linear_combination p₂ ^ 2 * hsq
  rw [← mul_eq_zero_iff_left ha, hid, mul_eq_zero]

/-- Decomposition of the characteristic quadratic form when `c ≠ 0` and `b² - a c ≥ 0`. -/
theorem characteristic_quadratic_decomposition_c_ne_zero {a b c p₁ p₂ : ℝ}
    (hc : c ≠ 0) (hdisc : 0 ≤ b ^ 2 - a * c) :
    a * p₁ ^ 2 + 2 * b * p₁ * p₂ + c * p₂ ^ 2 = 0 ↔
      c * p₂ + (b - Real.sqrt (b ^ 2 - a * c)) * p₁ = 0 ∨
        c * p₂ + (b + Real.sqrt (b ^ 2 - a * c)) * p₁ = 0 := by
  have hsq : Real.sqrt (b ^ 2 - a * c) ^ 2 = b ^ 2 - a * c := Real.sq_sqrt hdisc
  have hid : c * (a * p₁ ^ 2 + 2 * b * p₁ * p₂ + c * p₂ ^ 2) =
      (c * p₂ + (b - Real.sqrt (b ^ 2 - a * c)) * p₁) *
        (c * p₂ + (b + Real.sqrt (b ^ 2 - a * c)) * p₁) := by
    linear_combination p₁ ^ 2 * hsq
  rw [← mul_eq_zero_iff_left hc, hid, mul_eq_zero]

/-- Decomposition of the characteristic quadratic form when `a = 0`, `c = 0`, and `b ≠ 0`. -/
theorem characteristic_quadratic_decomposition_ac_zero {a b c p₁ p₂ : ℝ}
    (ha : a = 0) (hc : c = 0) (hb : b ≠ 0) :
    a * p₁ ^ 2 + 2 * b * p₁ * p₂ + c * p₂ ^ 2 = 0 ↔ p₁ * p₂ = 0 := by
  subst ha hc
  simp [hb]

/-- Parametric characteristic curve identity (Section 2, lines 116–120):
if `t ↦ (x₁ t, x₂ t)` is differentiable at `t₀` and satisfies `γ (x₁ t, x₂ t) = C` near `t₀`
for a characteristic `γ` with nonvanishing gradient at `(x₁ t₀, x₂ t₀)`, then
`a (x₁ t₀, x₂ t₀) * (x₂'(t₀))² - 2 b (x₁ t₀, x₂ t₀) * x₁'(t₀) * x₂'(t₀) +`
`c (x₁ t₀, x₂ t₀) * (x₁'(t₀))² = 0`. -/
theorem characteristic_parametric_curve {a b c γ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {x₁ x₂ : ℝ → ℝ} {t₀ C : ℝ}
    (hchar : IsCharacteristicOn a b c γ Ω)
    (hxΩ : (x₁ t₀, x₂ t₀) ∈ Ω)
    (hγdiff : DifferentiableAt ℝ γ (x₁ t₀, x₂ t₀))
    (hx₁ : DifferentiableAt ℝ x₁ t₀) (hx₂ : DifferentiableAt ℝ x₂ t₀)
    (hconst : ∀ᶠ t in 𝓝 t₀, γ (x₁ t, x₂ t) = C)
    (hgrad : partialX₁ γ (x₁ t₀, x₂ t₀) ≠ 0 ∨ partialX₂ γ (x₁ t₀, x₂ t₀) ≠ 0) :
    a (x₁ t₀, x₂ t₀) * (deriv x₂ t₀) ^ 2 -
      2 * b (x₁ t₀, x₂ t₀) * deriv x₁ t₀ * deriv x₂ t₀ +
      c (x₁ t₀, x₂ t₀) * (deriv x₁ t₀) ^ 2 = 0 := by
  have hcomp : HasDerivAt (fun t ↦ γ (x₁ t, x₂ t))
      (fderiv ℝ γ (x₁ t₀, x₂ t₀) (deriv x₁ t₀, deriv x₂ t₀)) t₀ :=
    hγdiff.hasFDerivAt.comp_hasDerivAt t₀ (hx₁.hasDerivAt.prodMk hx₂.hasDerivAt)
  have hzero : fderiv ℝ γ (x₁ t₀, x₂ t₀) (deriv x₁ t₀, deriv x₂ t₀) = 0 :=
    hcomp.unique ((hasDerivAt_const t₀ C).congr_of_eventuallyEq hconst)
  have hsplit : ((deriv x₁ t₀, deriv x₂ t₀) : ℝ × ℝ) =
      deriv x₁ t₀ • ((1 : ℝ), (0 : ℝ)) + deriv x₂ t₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX₁_apply, ← partialX₂_apply] at hzero
  set p₁ := partialX₁ γ (x₁ t₀, x₂ t₀)
  set p₂ := partialX₂ γ (x₁ t₀, x₂ t₀)
  have hch := (isCharacteristicOn_iff a b c γ Ω).mp hchar (x₁ t₀, x₂ t₀) hxΩ
  have hmul : (p₁ ^ 2 + p₂ ^ 2) *
      (a (x₁ t₀, x₂ t₀) * (deriv x₂ t₀) ^ 2 -
        2 * b (x₁ t₀, x₂ t₀) * deriv x₁ t₀ * deriv x₂ t₀ +
        c (x₁ t₀, x₂ t₀) * (deriv x₁ t₀) ^ 2) = 0 := by
    linear_combination
      (deriv x₁ t₀ ^ 2 + deriv x₂ t₀ ^ 2) * hch +
      (a (x₁ t₀, x₂ t₀) * (p₂ * deriv x₂ t₀ - p₁ * deriv x₁ t₀) +
        c (x₁ t₀, x₂ t₀) * (p₁ * deriv x₁ t₀ - p₂ * deriv x₂ t₀) -
        2 * b (x₁ t₀, x₂ t₀) * (deriv x₁ t₀ * p₂ + deriv x₂ t₀ * p₁)) * hzero
  have hpos : p₁ ^ 2 + p₂ ^ 2 ≠ 0 := by
    rcases hgrad with h1 | h2
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2))
  exact (mul_eq_zero.mp hmul).resolve_left hpos

/-- Algebraic identity connecting `β²`, the Jacobian determinant, and the discriminant:
`β(x)² = 4 (∂(γ₁, γ₂)/∂(x₁, x₂))² (b(x)² - a(x) c(x))` whenever `γ₁` and `γ₂` satisfy
the characteristic equation (2.3) at `x`. -/
theorem betaCoeff_sq_of_isCharacteristicOn {a b c γ₁ γ₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    {x : ℝ × ℝ} (hx : x ∈ Ω) :
    betaCoeff a b c γ₁ γ₂ x ^ 2 =
      4 * jacobianDet2 γ₁ γ₂ x ^ 2 * ((b x) ^ 2 - a x * c x) := by
  have hc₁ := (isCharacteristicOn_iff a b c γ₁ Ω).mp h₁ x hx
  have hc₂ := (isCharacteristicOn_iff a b c γ₂ Ω).mp h₂ x hx
  have hid : betaCoeff a b c γ₁ γ₂ x ^ 2 -
      4 * jacobianDet2 γ₁ γ₂ x ^ 2 * ((b x) ^ 2 - a x * c x) =
      4 * (a x * partialX₁ γ₁ x ^ 2 + 2 * b x * partialX₁ γ₁ x * partialX₂ γ₁ x +
        c x * partialX₂ γ₁ x ^ 2) *
        (a x * partialX₁ γ₂ x ^ 2 + 2 * b x * partialX₁ γ₂ x * partialX₂ γ₂ x +
          c x * partialX₂ γ₂ x ^ 2) := by
    simp only [betaCoeff_apply, jacobianDet2_apply]
    ring
  rw [hc₁, hc₂] at hid
  exact sub_eq_zero.mp (by simpa using hid)

/-- The inverse Jacobian matrix of a `C²` characteristic diffeomorphism cancels the forward
Jacobian determinant to `1`. -/
theorem jacobianDet2_inv_mul_fwd {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    jacobianDet2 (fun z ↦ (γInv z).1) (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) *
        jacobianDet2 γ₁ γ₂ x = 1 := by
  have hdiff_fwd : DifferentiableAt ℝ (fun y ↦ (γ₁ y, γ₂ y)) x := hd.differentiableAt_fwd hx
  have hdiff_inv : DifferentiableAt ℝ γInv (γ₁ x, γ₂ x) :=
    hd.differentiableAt_inv (hd.mapsTo_fwd hx)
  have hdiff_inv₁ : DifferentiableAt ℝ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) :=
    differentiableAt_fst.comp _ hdiff_inv
  have hdiff_inv₂ : DifferentiableAt ℝ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) :=
    differentiableAt_snd.comp _ hdiff_inv
  have hev : (fun y ↦ (γInv (γ₁ y, γ₂ y)).1) =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [hd.isOpen_dom.mem_nhds hx] with y hy
    simp [hd.left_inv hy]
  have hev₂ : (fun y ↦ (γInv (γ₁ y, γ₂ y)).2) =ᶠ[𝓝 x] Prod.snd := by
    filter_upwards [hd.isOpen_dom.mem_nhds hx] with y hy
    simp [hd.left_inv hy]
  have h11 : partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
      partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₂ x = 1 := by
    have hc := partialX₁_comp (u := fun z ↦ (γInv z).1) (Φ := fun y ↦ (γ₁ y, γ₂ y))
      hdiff_inv₁ hdiff_fwd
    dsimp only [Function.comp_def] at hc
    have hcomp : partialX₁ (fun y ↦ (γInv (γ₁ y, γ₂ y)).1) x = 1 := by
      rw [partialX₁_congr_nhds hev, partialX₁_fst]
    exact hc.symm.trans hcomp
  have h12 : partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
      partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₂ x = 0 := by
    have hc := partialX₂_comp (u := fun z ↦ (γInv z).1) (Φ := fun y ↦ (γ₁ y, γ₂ y))
      hdiff_inv₁ hdiff_fwd
    dsimp only [Function.comp_def] at hc
    have hcomp : partialX₂ (fun y ↦ (γInv (γ₁ y, γ₂ y)).1) x = 0 := by
      rw [partialX₂_congr_nhds hev, partialX₂_fst]
    exact hc.symm.trans hcomp
  have h21 : partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
      partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₂ x = 0 := by
    have hc := partialX₁_comp (u := fun z ↦ (γInv z).2) (Φ := fun y ↦ (γ₁ y, γ₂ y))
      hdiff_inv₂ hdiff_fwd
    dsimp only [Function.comp_def] at hc
    have hcomp : partialX₁ (fun y ↦ (γInv (γ₁ y, γ₂ y)).2) x = 0 := by
      rw [partialX₁_congr_nhds hev₂, partialX₁_snd]
    exact hc.symm.trans hcomp
  have h22 : partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
      partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₂ x = 1 := by
    have hc := partialX₂_comp (u := fun z ↦ (γInv z).2) (Φ := fun y ↦ (γ₁ y, γ₂ y))
      hdiff_inv₂ hdiff_fwd
    dsimp only [Function.comp_def] at hc
    have hcomp : partialX₂ (fun y ↦ (γInv (γ₁ y, γ₂ y)).2) x = 1 := by
      rw [partialX₂_congr_nhds hev₂, partialX₂_snd]
    exact hc.symm.trans hcomp
  have hdet : (partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
        partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₂ x) *
        (partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
          partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₂ x) -
      (partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
        partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₂ x) *
        (partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
          partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₂ x) = 1 := by
    rw [h11, h22, h12, h21]
    norm_num
  calc
    jacobianDet2 (fun z ↦ (γInv z).1) (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) *
        jacobianDet2 γ₁ γ₂ x
      = (partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
          partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₁ γ₂ x) *
          (partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
            partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₂ γ₂ x) -
        (partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₁ x +
          partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) * partialX₂ γ₂ x) *
          (partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₁ x +
            partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) * partialX₁ γ₂ x) := by
          simp only [jacobianDet2_apply]
          ring
    _ = 1 := hdet

/-- For any `IsCharDiffeoOn`, the Jacobian determinant `∂(γ₁, γ₂)/∂(x₁, x₂)` is nonzero on `Ω`. -/
theorem jacobianDet2_ne_zero_of_isCharDiffeoOn {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    jacobianDet2 γ₁ γ₂ x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (jacobianDet2_inv_mul_fwd hd hx)

/-- `betaCoeff a b c γ₁ γ₂ x ≠ 0` everywhere on `Ω` for a strictly hyperbolic operator and
characteristic diffeomorphism `(γ₁, γ₂)`. -/
theorem betaCoeff_ne_zero {a b c γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hhyp : IsHyperbolicOn a b c Ω)
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    betaCoeff a b c γ₁ γ₂ x ≠ 0 := by
  have hsq := betaCoeff_sq_of_isCharacteristicOn h₁ h₂ hx
  have hjac := jacobianDet2_ne_zero_of_isCharDiffeoOn hd hx
  have hdisc := (isHyperbolicOn_iff a b c Ω).mp hhyp x hx
  intro hzero
  rw [hzero, zero_pow two_ne_zero] at hsq
  have hpos : 0 < 4 * jacobianDet2 γ₁ γ₂ x ^ 2 * ((b x) ^ 2 - a x * c x) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hjac)) hdisc
  linarith

end CharacteristicAlgebra

/-! ### Reparametrization invariance of `Π` and vertices (Section 3, Remarks 1 and 2) -/

section ReparametrizationRemarks

/-- Remark 1 (forward image): for any continuous `q`, `q ∘ γ₁` maps `charParallelogram` into the
image parallelogram bounded by `q '' [l₁, l₂]`. -/
theorem charParallelogram_subset_comp {γ₁ γ₂ : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ} (hl : l₁ ≤ l₂)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Icc l₁ l₂)) :
    ∃ l₁' l₂', q '' Icc l₁ l₂ = Icc l₁' l₂' ∧
      charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ⊆ charParallelogram (q ∘ γ₁) γ₂ l₁' l₂' r₁ r₂ := by
  obtain ⟨a, ha, ha_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) hq
  obtain ⟨b, hb, hb_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hq
  refine ⟨q a, q b, Subset.antisymm ?_ ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ha_min ht, hb_max ht⟩
  · intro y hy
    rcases le_total a b with hab | hab
    · have himg : Icc (q a) (q b) ⊆ q '' Icc a b :=
        intermediate_value_Icc hab (hq.mono (Icc_subset_Icc ha.1 hb.2))
      exact Set.image_mono (Icc_subset_Icc ha.1 hb.2) (himg hy)
    · have himg : Icc (q a) (q b) ⊆ q '' Icc b a :=
        intermediate_value_Icc' hab (hq.mono (Icc_subset_Icc hb.1 ha.2))
      exact Set.image_mono (Icc_subset_Icc hb.1 ha.2) (himg hy)
  · simp only [mem_charParallelogram_iff, Function.comp_apply] at hx ⊢
    exact ⟨⟨ha_min hx.1, hb_max hx.1⟩, hx.2⟩

/-- Remark 1 (exact equality for strictly monotone reparametrizations):
when `q` is strictly increasing, `charParallelogram (q ∘ γ₁) γ₂ (q l₁) (q l₂) r₁ r₂`
equals `charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂`. -/
theorem charParallelogram_comp_strictMono {γ₁ γ₂ : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    {q : ℝ → ℝ} (hq : StrictMono q) :
    charParallelogram (q ∘ γ₁) γ₂ (q l₁) (q l₂) r₁ r₂ = charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ := by
  ext x
  simp only [mem_charParallelogram_iff, Function.comp_apply, mem_Icc, hq.le_iff_le]

/-- Remark 1 (strictly antitone version). -/
theorem charParallelogram_comp_strictAnti {γ₁ γ₂ : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    {q : ℝ → ℝ} (hq : StrictAnti q) :
    charParallelogram (q ∘ γ₁) γ₂ (q l₂) (q l₁) r₁ r₂ = charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ := by
  ext x
  have hiff : q l₂ ≤ q (γ₁ x) ∧ q (γ₁ x) ≤ q l₁ ↔ l₁ ≤ γ₁ x ∧ γ₁ x ≤ l₂ := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt.mp fun hlt ↦ (hq hlt).not_ge h2, not_lt.mp fun hlt ↦ (hq hlt).not_ge h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hq.antitone h2, hq.antitone h1⟩
  simp only [mem_charParallelogram_iff, Function.comp_apply, mem_Icc, hiff]

/-- Remark 2 (Fermat/Rolle dichotomy): if `q` is continuous on `[l₁, l₂]` (`l₁ < l₂`),
differentiable on `(l₁, l₂)`, and neither monotone nor antitone on `[l₁, l₂]`, then there exists
`l₀ ∈ (l₁, l₂)` with `deriv q l₀ = 0`. -/
theorem exists_deriv_eq_zero_of_not_monotone {q : ℝ → ℝ} {l₁ l₂ : ℝ} (hl : l₁ < l₂)
    (hcont : ContinuousOn q (Icc l₁ l₂)) (hdiff : ∀ t ∈ Ioo l₁ l₂, DifferentiableAt ℝ q t)
    (hnot_mono : ¬ MonotoneOn q (Icc l₁ l₂)) (hnot_anti : ¬ AntitoneOn q (Icc l₁ l₂)) :
    ∃ l₀ ∈ Ioo l₁ l₂, deriv q l₀ = 0 := by
  obtain ⟨c_max, hc_max_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl.le) hcont
  obtain ⟨c_min, hc_min_mem, hc_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.le) hcont
  by_cases hmax_int : c_max ∈ Ioo l₁ l₂
  · refine ⟨c_max, hmax_int, ?_⟩
    exact (hc_max.isLocalMax (Icc_mem_nhds hmax_int.1 hmax_int.2)).hasDerivAt_eq_zero
      (hdiff c_max hmax_int).hasDerivAt
  by_cases hmin_int : c_min ∈ Ioo l₁ l₂
  · refine ⟨c_min, hmin_int, ?_⟩
    exact (hc_min.isLocalMin (Icc_mem_nhds hmin_int.1 hmin_int.2)).hasDerivAt_eq_zero
      (hdiff c_min hmin_int).hasDerivAt
  have hmax_end : c_max = l₁ ∨ c_max = l₂ := by
    rcases eq_or_lt_of_le hc_max_mem.1 with h1 | h1
    · exact Or.inl h1.symm
    rcases eq_or_lt_of_le hc_max_mem.2 with h2 | h2
    · exact Or.inr h2
    exact False.elim (hmax_int ⟨h1, h2⟩)
  have hmin_end : c_min = l₁ ∨ c_min = l₂ := by
    rcases eq_or_lt_of_le hc_min_mem.1 with h1 | h1
    · exact Or.inl h1.symm
    rcases eq_or_lt_of_le hc_min_mem.2 with h2 | h2
    · exact Or.inr h2
    exact False.elim (hmin_int ⟨h1, h2⟩)
  rcases hmax_end with hmax1 | hmax2 <;> rcases hmin_end with hmin1 | hmin2
  · have hconst : ∀ t ∈ Icc l₁ l₂, q t = q l₁ := fun t ht ↦
      le_antisymm (hmax1 ▸ hc_max ht) (hmin1 ▸ hc_min ht)
    exact False.elim (hnot_mono fun a ha b hb _ ↦ by rw [hconst a ha, hconst b hb])
  · simp only [AntitoneOn, not_forall, not_le] at hnot_anti
    obtain ⟨a, ha, b, hb, hab, hqab⟩ := hnot_anti
    obtain ⟨c, hc_mem, hc_isMax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr ha.2) (hcont.mono (Icc_subset_Icc ha.1 le_rfl))
    have hc_b : q b ≤ q c := hc_isMax ⟨hab, hb.2⟩
    have hc_int : c ∈ Ioo a l₂ := by
      refine ⟨lt_of_le_of_ne hc_mem.1 fun hca ↦ ?_, lt_of_le_of_ne hc_mem.2 fun hcl ↦ ?_⟩
      · linarith [hca ▸ hc_b, hqab]
      · have hmin_a : q l₂ ≤ q a := hmin2 ▸ hc_min ha
        linarith [hcl ▸ hc_b, hqab, hmin_a]
    have hc_mem_open : c ∈ Ioo l₁ l₂ := ⟨lt_of_le_of_lt ha.1 hc_int.1, hc_int.2⟩
    refine ⟨c, hc_mem_open, ?_⟩
    exact (hc_isMax.isLocalMax (Icc_mem_nhds hc_int.1 hc_int.2)).hasDerivAt_eq_zero
      (hdiff c hc_mem_open).hasDerivAt
  · simp only [MonotoneOn, not_forall, not_le] at hnot_mono
    obtain ⟨a, ha, b, hb, hab, hqba⟩ := hnot_mono
    obtain ⟨c, hc_mem, hc_isMax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hb.1) (hcont.mono (Icc_subset_Icc le_rfl hb.2))
    have hc_a : q a ≤ q c := hc_isMax ⟨ha.1, hab⟩
    have hc_int : c ∈ Ioo l₁ b := by
      refine ⟨lt_of_le_of_ne hc_mem.1 fun hcl ↦ ?_, lt_of_le_of_ne hc_mem.2 fun hcb ↦ ?_⟩
      · have hmin_b : q l₁ ≤ q b := hmin1 ▸ hc_min hb
        linarith [hcl ▸ hc_a, hqba, hmin_b]
      · linarith [hcb ▸ hc_a, hqba]
    have hc_mem_open : c ∈ Ioo l₁ l₂ := ⟨hc_int.1, lt_of_lt_of_le hc_int.2 hb.2⟩
    refine ⟨c, hc_mem_open, ?_⟩
    exact (hc_isMax.isLocalMax (Icc_mem_nhds hc_int.1 hc_int.2)).hasDerivAt_eq_zero
      (hdiff c hc_mem_open).hasDerivAt
  · have hconst : ∀ t ∈ Icc l₁ l₂, q t = q l₂ := fun t ht ↦
      le_antisymm (hmax2 ▸ hc_max ht) (hmin2 ▸ hc_min ht)
    exact False.elim (hnot_mono fun a ha b hb _ ↦ by rw [hconst a ha, hconst b hb])

/-- Jacobian determinant of `(q ∘ γ₁, γ₂)` equals `q'(γ₁(x)) * det(∂(γ₁, γ₂)/∂(x₁, x₂))`. -/
theorem jacobianDet2_comp_fst_eq {γ₁ γ₂ : ℝ × ℝ → ℝ} {q : ℝ → ℝ} {x : ℝ × ℝ}
    (hq : DifferentiableAt ℝ q (γ₁ x))
    (hγ₁ : DifferentiableAt ℝ γ₁ x) :
    jacobianDet2 (q ∘ γ₁) γ₂ x = deriv q (γ₁ x) * jacobianDet2 γ₁ γ₂ x := by
  have hd₁ : partialX₁ (q ∘ γ₁) x = deriv q (γ₁ x) * partialX₁ γ₁ x := by
    have hc := (hq.hasDerivAt.comp_hasFDerivAt x hγ₁.hasFDerivAt).fderiv
    rw [partialX₁_apply, hc]
    simp [partialX₁_apply, smul_eq_mul]
  have hd₂ : partialX₂ (q ∘ γ₁) x = deriv q (γ₁ x) * partialX₂ γ₁ x := by
    have hc := (hq.hasDerivAt.comp_hasFDerivAt x hγ₁.hasFDerivAt).fderiv
    rw [partialX₂_apply, hc]
    simp [partialX₂_apply, smul_eq_mul]
  rw [jacobianDet2_apply, jacobianDet2_apply, hd₁, hd₂]
  ring

/-- Remark 2: if `q` is continuous on `[l₁, l₂]` (`l₁ < l₂`), differentiable on `(l₁, l₂)`,
every value `l₀ ∈ (l₁, l₂)` is taken by `γ₁` on `Π`, and `∂(q ∘ γ₁, γ₂)/∂(x₁, x₂)` is nonzero
everywhere on `Π`, then `q` is monotone or antitone on `[l₁, l₂]`. -/
theorem monotone_or_antitone_of_jacobianDet2_ne_zero {γ₁ γ₂ : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {l₁ l₂ r₁ r₂ : ℝ} (hl : l₁ < l₂)
    (hcont : ContinuousOn q (Icc l₁ l₂)) (hdiff : ∀ t ∈ Ioo l₁ l₂, DifferentiableAt ℝ q t)
    (hγ₁ : ∀ x ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂, DifferentiableAt ℝ γ₁ x)
    (hsurj : ∀ l₀ ∈ Ioo l₁ l₂, ∃ x ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂, γ₁ x = l₀)
    (hjac : ∀ x ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂, jacobianDet2 (q ∘ γ₁) γ₂ x ≠ 0) :
    MonotoneOn q (Icc l₁ l₂) ∨ AntitoneOn q (Icc l₁ l₂) := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨l₀, hl₀, hderiv0⟩ :=
    exists_deriv_eq_zero_of_not_monotone hl hcont hdiff hneither.1 hneither.2
  obtain ⟨x, hxP, rfl⟩ := hsurj l₀ hl₀
  have hjac_x := hjac x hxP
  rw [jacobianDet2_comp_fst_eq (hdiff (γ₁ x) hl₀) (hγ₁ x hxP),
    hderiv0, zero_mul] at hjac_x
  exact hjac_x rfl

end ReparametrizationRemarks

/-! ### Second-order change of variables into characteristic coordinates -/

section ChangeOfVariables

/-- Inverse chain rule for first partial derivatives: for `v = u ∘ γInv`,
`∂_{y₁} v(γ(x)) = ∂_{x₁} u(x) ∂_{y₁} γ₁⁻¹(γ(x)) + ∂_{x₂} u(x) ∂_{y₁} γ₂⁻¹(γ(x))`. -/
theorem partialX₁_comp_inv {u : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    {x : ℝ × ℝ} (hx : x ∈ Ω) (hu : DifferentiableAt ℝ u x) :
    partialX₁ (u ∘ γInv) (γ₁ x, γ₂ x) =
      partialX₁ u x * partialX₁ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) +
        partialX₂ u x * partialX₁ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) := by
  have hz : (γ₁ x, γ₂ x) ∈ Ω' := hd.mapsTo_fwd hx
  have hux : DifferentiableAt ℝ u (γInv (γ₁ x, γ₂ x)) := by rwa [hd.left_inv hx]
  have hc := partialX₁_comp hux (hd.differentiableAt_inv hz)
  rwa [hd.left_inv hx] at hc

/-- Inverse chain rule for the second partial derivative:
`∂_{y₂} v(γ(x)) = ∂_{x₁} u(x) ∂_{y₂} γ₁⁻¹(γ(x)) + ∂_{x₂} u(x) ∂_{y₂} γ₂⁻¹(γ(x))`. -/
theorem partialX₂_comp_inv {u : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω')
    {x : ℝ × ℝ} (hx : x ∈ Ω) (hu : DifferentiableAt ℝ u x) :
    partialX₂ (u ∘ γInv) (γ₁ x, γ₂ x) =
      partialX₁ u x * partialX₂ (fun z ↦ (γInv z).1) (γ₁ x, γ₂ x) +
        partialX₂ u x * partialX₂ (fun z ↦ (γInv z).2) (γ₁ x, γ₂ x) := by
  have hz : (γ₁ x, γ₂ x) ∈ Ω' := hd.mapsTo_fwd hx
  have hux : DifferentiableAt ℝ u (γInv (γ₁ x, γ₂ x)) := by rwa [hd.left_inv hx]
  have hc := partialX₂_comp hux (hd.differentiableAt_inv hz)
  rwa [hd.left_inv hx] at hc

/-- Second-order evaluation helper: `(D² g z) e₁ e₂ = D (y ↦ D g y e₂) z e₁`. -/
private lemma snd_fderiv_apply_eq {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g z) (e₁ e₂ : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ g) z e₁ e₂ = fderiv ℝ (fun y ↦ fderiv ℝ g y e₂) z e₁ := by
  rw [(hg.hasFDerivAt_fderiv_apply (by norm_num) e₂).fderiv]
  rfl

/-- Second-order basis expansion of `fderiv ℝ (fderiv ℝ v) z a b` in terms of `partialX₁X₁`,
`partialX₁X₂`, `partialX₂X₂`. -/
private theorem snd_fderiv_expand {v : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hv : ContDiffAt ℝ 2 v z) (a b : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ v) z a b =
      partialX₁X₁ v z * (a.1 * b.1) +
        partialX₁X₂ v z * (a.1 * b.2 + a.2 * b.1) +
        partialX₂X₂ v z * (a.2 * b.2) := by
  have ha : a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hb : b = b.1 • ((1 : ℝ), (0 : ℝ)) + b.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [ha, hb]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have h11 : fderiv ℝ (fderiv ℝ v) z (1, 0) (1, 0) = partialX₁X₁ v z := by
    rw [snd_fderiv_apply_eq hv, partialX₁X₁_apply, partialX₁_def]
  have h12 : fderiv ℝ (fderiv ℝ v) z (1, 0) (0, 1) = partialX₁X₂ v z := by
    rw [snd_fderiv_apply_eq hv, partialX₁X₂_apply, partialX₂_def]
  have h21 : fderiv ℝ (fderiv ℝ v) z (0, 1) (1, 0) = partialX₁X₂ v z := by
    rw [(hv.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0), h12]
  have h22 : fderiv ℝ (fderiv ℝ v) z (0, 1) (0, 1) = partialX₂X₂ v z := by
    rw [snd_fderiv_apply_eq hv, partialX₂X₂_apply, partialX₂_def]
  rw [h11, h12, h21, h22]
  ring

/-- Second directional derivative of `v ∘ γ` along `(e₁, e₂)` expressed in terms of
partial derivatives of `v` and `γ`. -/
private theorem snd_fderiv_comp_basis {v : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (hv : ContDiffAt ℝ 2 v (γ₁ x, γ₂ x))
    (hγ : ContDiffAt ℝ 2 (fun y ↦ (γ₁ y, γ₂ y)) x) (e₁ e₂ : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (v ∘ fun y ↦ (γ₁ y, γ₂ y))) x e₁ e₂ =
      partialX₁X₁ v (γ₁ x, γ₂ x) * (fderiv ℝ γ₁ x e₁ * fderiv ℝ γ₁ x e₂) +
        partialX₁X₂ v (γ₁ x, γ₂ x) *
          (fderiv ℝ γ₁ x e₁ * fderiv ℝ γ₂ x e₂ + fderiv ℝ γ₂ x e₁ * fderiv ℝ γ₁ x e₂) +
        partialX₂X₂ v (γ₁ x, γ₂ x) * (fderiv ℝ γ₂ x e₁ * fderiv ℝ γ₂ x e₂) +
        partialX₁ v (γ₁ x, γ₂ x) * fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂ +
        partialX₂ v (γ₁ x, γ₂ x) * fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂ := by
  have hcomp := TauCeti.fderiv_fderiv_comp_apply (φ := fun y ↦ (γ₁ y, γ₂ y)) hv hγ e₁ e₂
  have hγ₁ : ContDiffAt ℝ 2 γ₁ x := contDiffAt_fst.comp x hγ
  have hγ₂ : ContDiffAt ℝ 2 γ₂ x := contDiffAt_snd.comp x hγ
  have hDγ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ (γ₁ w, γ₂ w)) y :=
    (hγ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hfst : ∀ e : ℝ × ℝ, fderiv ℝ (fun y ↦ (γ₁ y, γ₂ y)) x e =
      (fderiv ℝ γ₁ x e, fderiv ℝ γ₂ x e) := fun e ↦ by
    have hdiff := hγ.differentiableAt (by norm_num)
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (γ₁ x, γ₂ x))).comp x hdiff.hasFDerivAt).fderiv
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (γ₁ x, γ₂ x))).comp x hdiff.hasFDerivAt).fderiv
    change fderiv ℝ γ₁ x = ContinuousLinearMap.fst ℝ ℝ ℝ ∘L fderiv ℝ (fun y ↦ (γ₁ y, γ₂ y)) x at h1
    change fderiv ℝ γ₂ x = ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ (fun y ↦ (γ₁ y, γ₂ y)) x at h2
    ext <;> simp [h1, h2]
  have hsnd : fderiv ℝ (fderiv ℝ (fun y ↦ (γ₁ y, γ₂ y))) x e₁ e₂ =
      (fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂, fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂) := by
    have hev₁ : (fun y ↦ fderiv ℝ γ₁ y e₂) =ᶠ[𝓝 x]
        fun y ↦ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y e₂).1 := by
      filter_upwards [hDγ] with y hy
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (γ₁ y, γ₂ y))).comp y hy.hasFDerivAt).fderiv
      change fderiv ℝ γ₁ y =
        ContinuousLinearMap.fst ℝ ℝ ℝ ∘L fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y at h1
      simp [h1]
    have hev₂ : (fun y ↦ fderiv ℝ γ₂ y e₂) =ᶠ[𝓝 x]
        fun y ↦ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y e₂).2 := by
      filter_upwards [hDγ] with y hy
      have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (γ₁ y, γ₂ y))).comp y hy.hasFDerivAt).fderiv
      change fderiv ℝ γ₂ y =
        ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y at h2
      simp [h2]
    have hDe := hγ.hasFDerivAt_fderiv_apply (by norm_num) e₂
    have hfst_d : HasFDerivAt (fun y ↦ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y e₂).1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
          ((fderiv ℝ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w))) x).flip e₂)) x :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) x e₂)).comp x hDe
    have hsnd_d : HasFDerivAt (fun y ↦ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) y e₂).2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L
          ((fderiv ℝ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w))) x).flip e₂)) x :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w)) x e₂)).comp x hDe
    have hd1 : fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂ =
        (fderiv ℝ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w))) x e₁ e₂).1 := by
      rw [snd_fderiv_apply_eq hγ₁, hev₁.fderiv_eq, hfst_d.fderiv]
      simp
    have hd2 : fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂ =
        (fderiv ℝ (fderiv ℝ (fun w ↦ (γ₁ w, γ₂ w))) x e₁ e₂).2 := by
      rw [snd_fderiv_apply_eq hγ₂, hev₂.fderiv_eq, hsnd_d.fderiv]
      simp
    ext <;> [exact hd1.symm; exact hd2.symm]
  have hfv : fderiv ℝ v (γ₁ x, γ₂ x) (fderiv ℝ (fderiv ℝ (fun y ↦ (γ₁ y, γ₂ y))) x e₁ e₂) =
      partialX₁ v (γ₁ x, γ₂ x) * fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂ +
        partialX₂ v (γ₁ x, γ₂ x) * fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂ := by
    rw [hsnd]
    have hp : (fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂, fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂) =
        fderiv ℝ (fderiv ℝ γ₁) x e₁ e₂ • ((1 : ℝ), (0 : ℝ)) +
          fderiv ℝ (fderiv ℝ γ₂) x e₁ e₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [partialX₁_apply, partialX₂_apply]
    ring
  rw [hcomp, hfst e₁, hfst e₂, snd_fderiv_expand hv, hfv]
  ring

/-- **Fundamental change-of-variables identity for `hyperbolicOp`**:
when `γ₁, γ₂` satisfy the characteristic equation (2.3) on `Ω`, `(γ₁, γ₂)` is a `C²`
diffeomorphism `hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω'`, and `u` is `C²` on `Ω` with `v = u ∘ γInv`,
we have
`A u(x) = β(x) ∂_{y₁} ∂_{y₂} v(γ(x)) + (A γ₁)(x) ∂_{y₁} v(γ(x)) + (A γ₂)(x) ∂_{y₂} v(γ(x))`. -/
theorem hyperbolicOp_comp_eq {a b c : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ × ℝ → ℝ}
    {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h₁ : IsCharacteristicOn a b c γ₁ Ω) (h₂ : IsCharacteristicOn a b c γ₂ Ω)
    (hd : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') (hu : ContDiffOn ℝ 2 u Ω)
    {x : ℝ × ℝ} (hx : x ∈ Ω) :
    hyperbolicOp a b c u x =
      betaCoeff a b c γ₁ γ₂ x * partialX₁X₂ (u ∘ γInv) (γ₁ x, γ₂ x) +
        hyperbolicOp a b c γ₁ x * partialX₁ (u ∘ γInv) (γ₁ x, γ₂ x) +
        hyperbolicOp a b c γ₂ x * partialX₂ (u ∘ γInv) (γ₁ x, γ₂ x) := by
  set v := u ∘ γInv
  have hγx : ContDiffAt ℝ 2 (fun y ↦ (γ₁ y, γ₂ y)) x := hd.contDiffAt_fwd hx
  have hγ₁x : ContDiffAt ℝ 2 γ₁ x := contDiffAt_fst.comp x hγx
  have hγ₂x : ContDiffAt ℝ 2 γ₂ x := contDiffAt_snd.comp x hγx
  have hvx : ContDiffAt ℝ 2 v (γ₁ x, γ₂ x) :=
    (hu.contDiffAt (hd.isOpen_dom.mem_nhds (hd.mapsTo_inv (hd.mapsTo_fwd hx)))).comp
      (γ₁ x, γ₂ x) (hd.contDiffAt_inv (hd.mapsTo_fwd hx))
  have hcomp_c2 : ContDiffAt ℝ 2 (v ∘ fun y ↦ (γ₁ y, γ₂ y)) x := hvx.comp x hγx
  have hev : u =ᶠ[𝓝 x] v ∘ fun y ↦ (γ₁ y, γ₂ y) := by
    filter_upwards [hd.isOpen_dom.mem_nhds hx] with y hy
    simp [v, hd.left_inv hy]
  rw [hyperbolicOp_congr_nhds a b c hev]
  have hp11 : partialX₁X₁ (v ∘ fun y ↦ (γ₁ y, γ₂ y)) x =
      fderiv ℝ (fderiv ℝ (v ∘ fun y ↦ (γ₁ y, γ₂ y))) x (1, 0) (1, 0) := by
    rw [snd_fderiv_apply_eq hcomp_c2, partialX₁X₁_apply, partialX₁_def]
  have hp12 : partialX₁X₂ (v ∘ fun y ↦ (γ₁ y, γ₂ y)) x =
      fderiv ℝ (fderiv ℝ (v ∘ fun y ↦ (γ₁ y, γ₂ y))) x (1, 0) (0, 1) := by
    rw [snd_fderiv_apply_eq hcomp_c2, partialX₁X₂_apply, partialX₂_def]
  have hp22 : partialX₂X₂ (v ∘ fun y ↦ (γ₁ y, γ₂ y)) x =
      fderiv ℝ (fderiv ℝ (v ∘ fun y ↦ (γ₁ y, γ₂ y))) x (0, 1) (0, 1) := by
    rw [snd_fderiv_apply_eq hcomp_c2, partialX₂X₂_apply, partialX₂_def]
  have hγ₁11 : partialX₁X₁ γ₁ x = fderiv ℝ (fderiv ℝ γ₁) x (1, 0) (1, 0) := by
    rw [snd_fderiv_apply_eq hγ₁x, partialX₁X₁_apply, partialX₁_def]
  have hγ₁12 : partialX₁X₂ γ₁ x = fderiv ℝ (fderiv ℝ γ₁) x (1, 0) (0, 1) := by
    rw [snd_fderiv_apply_eq hγ₁x, partialX₁X₂_apply, partialX₂_def]
  have hγ₁22 : partialX₂X₂ γ₁ x = fderiv ℝ (fderiv ℝ γ₁) x (0, 1) (0, 1) := by
    rw [snd_fderiv_apply_eq hγ₁x, partialX₂X₂_apply, partialX₂_def]
  have hγ₂11 : partialX₁X₁ γ₂ x = fderiv ℝ (fderiv ℝ γ₂) x (1, 0) (1, 0) := by
    rw [snd_fderiv_apply_eq hγ₂x, partialX₁X₁_apply, partialX₁_def]
  have hγ₂12 : partialX₁X₂ γ₂ x = fderiv ℝ (fderiv ℝ γ₂) x (1, 0) (0, 1) := by
    rw [snd_fderiv_apply_eq hγ₂x, partialX₁X₂_apply, partialX₂_def]
  have hγ₂22 : partialX₂X₂ γ₂ x = fderiv ℝ (fderiv ℝ γ₂) x (0, 1) (0, 1) := by
    rw [snd_fderiv_apply_eq hγ₂x, partialX₂X₂_apply, partialX₂_def]
  simp only [hyperbolicOp_apply, hp11, hp12, hp22,
    snd_fderiv_comp_basis hvx hγx (1, 0) (1, 0),
    snd_fderiv_comp_basis hvx hγx (1, 0) (0, 1),
    snd_fderiv_comp_basis hvx hγx (0, 1) (0, 1),
    ← partialX₁_apply, ← partialX₂_apply, ← hγ₁11, ← hγ₁12, ← hγ₁22,
    ← hγ₂11, ← hγ₂12, ← hγ₂22, betaCoeff_apply]
  have hc₁ := (isCharacteristicOn_iff a b c γ₁ Ω).mp h₁ x hx
  have hc₂ := (isCharacteristicOn_iff a b c γ₂ Ω).mp h₂ x hx
  linear_combination partialX₁X₁ v (γ₁ x, γ₂ x) * hc₁ + partialX₂X₂ v (γ₁ x, γ₂ x) * hc₂

end ChangeOfVariables

/-! ### Two-dimensional Fundamental Theorem of Calculus on rectangles -/

section RectangleFTC

/-- Two-dimensional Fundamental Theorem of Calculus on a coordinate rectangle `[l₁, l₂] × [r₁, r₂]`
(valid for any orientation of `l₁, l₂` and `r₁, r₂`):
if `v` has vertical derivative `q` on `uIcc l₁ l₂ ×ˢ uIcc r₁ r₂`, `q` is continuous on the
rectangle and has horizontal derivative `w` along horizontal slices, and `w` is continuous on the
rectangle, then
`∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, w (z₁, z₂) = v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁)`.
-/
theorem intervalIntegral_intervalIntegral_mixed {v q w : ℝ × ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    (hq_cont : ContinuousOn q (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂))
    (hw_cont : ContinuousOn w (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂))
    (hv_vert : ∀ z₁ ∈ uIcc l₁ l₂, ∀ z₂ ∈ uIcc r₁ r₂,
      HasDerivAt (fun s ↦ v (z₁, s)) (q (z₁, z₂)) z₂)
    (hq_horiz : ∀ z₁ ∈ uIcc l₁ l₂, ∀ z₂ ∈ uIcc r₁ r₂,
      HasDerivAt (fun t ↦ q (t, z₂)) (w (z₁, z₂)) z₁) :
    (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, w (z₁, z₂)) =
      v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁) := by
  have hint_rect : IntegrableOn w (uIoc l₁ l₂ ×ˢ uIoc r₁ r₂) := by
    have hsub : uIoc l₁ l₂ ×ˢ uIoc r₁ r₂ ⊆ uIcc l₁ l₂ ×ˢ uIcc r₁ r₂ :=
      Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
    exact (hw_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set hsub
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun z₁ z₂ ↦ w (z₁, z₂)) (a := l₁) (b := l₂) (c := r₁) (d := r₂) hint_rect
  rw [hswap]
  have hinner : ∀ z₂ ∈ uIcc r₁ r₂,
      (∫ z₁ in l₁..l₂, w (z₁, z₂)) = q (l₂, z₂) - q (l₁, z₂) := fun z₂ hz₂ ↦ by
    have hint₁ : IntervalIntegrable (fun z₁ ↦ w (z₁, z₂)) volume l₁ l₂ :=
      (hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z₁ hz₁ ↦ ⟨hz₁, hz₂⟩).intervalIntegrable
    exact integral_eq_sub_of_hasDerivAt (fun z₁ hz₁ ↦ hq_horiz z₁ hz₁ z₂ hz₂) hint₁
  have hcongr : ∫ z₂ in r₁..r₂, (∫ z₁ in l₁..l₂, w (z₁, z₂)) =
      ∫ z₂ in r₁..r₂, (q (l₂, z₂) - q (l₁, z₂)) :=
    integral_congr fun z₂ hz₂ ↦ hinner z₂ hz₂
  rw [hcongr]
  have houter : IntervalIntegrable (fun z₂ ↦ q (l₂, z₂) - q (l₁, z₂)) volume r₁ r₂ := by
    have hq₂ : ContinuousOn (fun z₂ ↦ q (l₂, z₂)) (uIcc r₁ r₂) :=
      hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z₂ hz₂ ↦ ⟨right_mem_uIcc, hz₂⟩
    have hq₁ : ContinuousOn (fun z₂ ↦ q (l₁, z₂)) (uIcc r₁ r₂) :=
      hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z₂ hz₂ ↦ ⟨left_mem_uIcc, hz₂⟩
    exact (hq₂.sub hq₁).intervalIntegrable
  have hderiv_diff : ∀ z₂ ∈ uIcc r₁ r₂,
      HasDerivAt (fun s ↦ v (l₂, s) - v (l₁, s)) (q (l₂, z₂) - q (l₁, z₂)) z₂ :=
    fun z₂ hz₂ ↦
      (hv_vert l₂ right_mem_uIcc z₂ hz₂).sub (hv_vert l₁ left_mem_uIcc z₂ hz₂)
  rw [integral_eq_sub_of_hasDerivAt hderiv_diff houter]
  ring

/-- Two-dimensional Fundamental Theorem of Calculus for a `C²` function `v` on an open set `Ω'`
containing the coordinate rectangle `uIcc l₁ l₂ ×ˢ uIcc r₁ r₂`:
`∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, partialX₁X₂ v (z₁, z₂)` equals
`v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁)`. -/
theorem intervalIntegral_intervalIntegral_partialX₁X₂ {v : ℝ × ℝ → ℝ} {Ω' : Set (ℝ × ℝ)}
    {l₁ l₂ r₁ r₂ : ℝ} (hΩ' : IsOpen Ω') (hv : ContDiffOn ℝ 2 v Ω')
    (hrect : uIcc l₁ l₂ ×ˢ uIcc r₁ r₂ ⊆ Ω') :
    (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, partialX₁X₂ v (z₁, z₂)) =
      v (l₁, r₁) - v (l₁, r₂) + v (l₂, r₂) - v (l₂, r₁) := by
  refine intervalIntegral_intervalIntegral_mixed
    ((continuousOn_partialX₂ hΩ' (hv.of_le (by norm_num))).mono hrect)
    ((continuousOn_partialX₁X₂ hΩ' hv).mono hrect)
    (fun z₁ hz₁ z₂ hz₂ ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · exact hasDerivAt_slice_x₂ (x := (z₁, z₂))
      ((hv.contDiffAt (hΩ'.mem_nhds (hrect ⟨hz₁, hz₂⟩))).differentiableAt (by norm_num))
  · have hq : ContDiffAt ℝ 1 (partialX₂ v) (z₁, z₂) :=
      (contDiffOn_partialX₂ hΩ' hv).contDiffAt (hΩ'.mem_nhds (hrect ⟨hz₁, hz₂⟩))
    have hd := hasDerivAt_slice_x₁ (x := (z₁, z₂)) (hq.differentiableAt one_ne_zero)
    simpa only [partialX₁X₂_apply, partialX₁_apply] using hd

end RectangleFTC

end Papers.arxiv_2204_09408

end
