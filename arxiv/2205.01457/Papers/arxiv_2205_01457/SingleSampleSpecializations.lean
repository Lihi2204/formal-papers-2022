module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.ConjugateLosses
public import Papers.arxiv_2205_01457.ConvexDuality
public import Papers.arxiv_2205_01457.RegularizedProx

/-!
# Single-Sample Proximal Specializations and Regularized Loss Classes

Formalization of the remaining single-sample convex-onto-linear models from Section 2.1 of
`arXiv:2205.01457v2` (robust `absLoss` regression, the APROX piecewise-linear model, and the
prox-linear model with its binary cross-entropy neural specialization), together with the
regularized `Logistic` and `Hinge` classes from Sections 3.2.2–3.2.3, the Lasso (`ℓ₁` +
half-squared) and SVM (`ℓ₂²` + hinge) proximal corollaries, and a concrete 1D witness for the
un-halved quadratic coefficient in `IncRegularizedConvexOnLinear.step`. All theorems use standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2205_01457.absLoss_dual_isMaxOn_iff` and
  `Papers.arxiv_2205_01457.proximalMap_absLoss_comp_affine`: dual maximizer and closed-form
  proximal operator for `x ↦ |⟪a, x⟫ + b|`.
* `Papers.arxiv_2205_01457.aproxModel`,
  `Papers.arxiv_2205_01457.aproxModel_eq_relu_comp_affine`, and
  `Papers.arxiv_2205_01457.proximalMap_aproxModel`: APROX piecewise-linear model and its
  closed-form proximal update.
* `Papers.arxiv_2205_01457.proxLinearModel`,
  `Papers.arxiv_2205_01457.proxLinearModel_eq_comp_affine`, and
  `Papers.arxiv_2205_01457.proxLinearModel_binaryCrossEntropy_eq`: prox-linear approximation
  model and its binary cross-entropy specialization.
* `Papers.arxiv_2205_01457.exists_isMaxOn_regCvxLinDual_softplus`,
  `Papers.arxiv_2205_01457.proximalMap_reg_softplus_comp_affine`,
  `Papers.arxiv_2205_01457.exists_isMaxOn_regCvxLinDual_relu`, and
  `Papers.arxiv_2205_01457.proximalMap_reg_relu_comp_affine`: dual attainment on `[0, 1]`
  and regularized proximal recovery for `Real.softplus` and `Real.relu`.
* `Papers.arxiv_2205_01457.proximalMap_halfSquared_l1Reg_eq_softThreshold` and
  `Papers.arxiv_2205_01457.proximalMap_relu_l2SqReg_eq`: Lasso (`ℓ₁` + half-squared) and
  SVM (`ℓ₂²` + hinge) regularized proximal formulas.
* `Papers.arxiv_2205_01457.exists_regCvxLin_code_quad_coef_ne_dual`: 1D counterexample showing
  that omitting the `1 / 2` factor in `quad_coef` alters the dual objective, maximizer, and
  recovered primal point.

## Source correspondence

* Robust regression (`proxpt.tex:181-186`): `absLoss_dual_isMaxOn_iff`,
  `proximalMap_absLoss_comp_affine`.
* APROX model (`proxpt.tex:204-209`, noting the minor bias typo `⟨φ(x_t), x_t⟩` missing `\nabla`
  at `proxpt.tex:209`): `aproxModel`, `aproxModel_eq_relu_comp_affine`,
  `proximalMap_aproxModel`.
* Prox-linear approximation (`proxpt.tex:211-228`, noting the minor index typo `a = ∇g(x)` vs
  `∇g(x_t)` at `proxpt.tex:227`): `proxLinearModel`, `proxLinearModel_eq_comp_affine`,
  `proxLinearModel_binaryCrossEntropy_eq`.
* Regularized `Logistic` and `Hinge` classes and examples (`proxpt.tex:471, 617, 629, 648-735`):
  `exists_isMaxOn_regCvxLinDual_softplus`, `proximalMap_reg_softplus_comp_affine`,
  `exists_isMaxOn_regCvxLinDual_relu`, `proximalMap_reg_relu_comp_affine`,
  `proximalMap_halfSquared_l1Reg_eq_softThreshold`, `proximalMap_relu_l2SqReg_eq`,
  `exists_regCvxLin_code_quad_coef_ne_dual`.
-/

public section

namespace Papers.arxiv_2205_01457

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Section 2.1: Robust regression (`absLoss`), APROX, and prox-linear models -/

section SingleSampleModels

variable {d : ℕ}

/-- The clipped dual point `max (-1) (min 1 (β / α))` belongs to `[-1, 1]`. -/
theorem absLoss_dual_mem_Icc (α β : ℝ) : max (-1 : ℝ) (min 1 (β / α)) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Characterization of maximizers of `s ↦ -(α / 2) * s ^ 2 + β * s` on `[-1, 1]` for `0 < α`.
-/
theorem absLoss_dual_isMaxOn_iff {α : ℝ} (hα : 0 < α) (β : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    IsMaxOn (fun s ↦ -(α / 2) * s ^ 2 + β * s) (Set.Icc (-1) 1) s ↔
      s = max (-1 : ℝ) (min 1 (β / α)) := by
  set sStar := max (-1 : ℝ) (min 1 (β / α))
  have hlin : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (β - α * sStar) * (sStar - x) := fun x hx ↦ by
    rcases le_or_gt β (-α) with hβ | hβ
    · have hs_neg : sStar = -1 :=
        max_eq_left (min_le_of_right_le ((div_le_iff₀ hα).mpr (by linarith)))
      rw [hs_neg, mul_neg_one, sub_neg_eq_add]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hx.1])
    · rcases le_or_gt β α with hβα | hβα
      · have hs_mid : sStar = β / α := by
          rw [show sStar = max (-1 : ℝ) (min 1 (β / α)) from rfl,
            min_eq_right ((div_le_one hα).mpr hβα),
            max_eq_right ((le_div_iff₀ hα).mpr (by linarith))]
        rw [hs_mid, mul_div_cancel₀ _ hα.ne', sub_self, zero_mul]
      · have hs_pos : sStar = 1 := by
          have h1 : 1 ≤ β / α := (one_le_div hα).mpr hβα.le
          simp [sStar, min_eq_left h1]
        rw [hs_pos, mul_one]
        exact mul_nonneg (sub_nonneg.mpr hβα.le) (sub_nonneg.mpr hx.2)
  have hid (x : ℝ) : -(α / 2) * sStar ^ 2 + β * sStar - (-(α / 2) * x ^ 2 + β * x) =
      (α / 2) * (x - sStar) ^ 2 + (β - α * sStar) * (sStar - x) := by ring
  rw [isMaxOn_iff]
  refine ⟨fun hmax ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := hmax sStar (absLoss_dual_mem_Icc α β)
    have h0 : (α / 2) * (s - sStar) ^ 2 = 0 :=
      le_antisymm (by linarith [hid s, hlin s hs]) (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity)))
  · rw [h]; nlinarith [hid x, hlin x hx, mul_nonneg (half_pos hα).le (sq_nonneg (x - sStar))]

/-- For `0 < α`, the absolute-value dual objective has unique maximizer
`max (-1) (min 1 (β / α))` on `[-1, 1]`. -/
theorem absLoss_dual_argmax {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃! sStar ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (fun s ↦ -(α / 2) * s ^ 2 + β * s) (Set.Icc (-1) 1) sStar :=
  ⟨max (-1 : ℝ) (min 1 (β / α)),
    ⟨absLoss_dual_mem_Icc α β,
      (absLoss_dual_isMaxOn_iff hα β (absLoss_dual_mem_Icc α β)).mpr rfl⟩,
    fun _ ⟨hs_mem, hs_max⟩ ↦ (absLoss_dual_isMaxOn_iff hα β hs_mem).mp hs_max⟩

private lemma isMaxOn_cvxLinDual_of_conj_Icc {h : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hconj : ∀ s, TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (h z : EReal)) s =
      TauCeti.erealIndicator (Set.Icc c₁ c₂) s)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) {sStar : ℝ}
    (hs_mem : sStar ∈ Set.Icc c₁ c₂)
    (hmax_icc : IsMaxOn (fun s ↦ -(η * ‖a‖ ^ 2 / 2) * s ^ 2 + (⟪a, xₜ⟫ + b) * s)
      (Set.Icc c₁ c₂) sStar) :
    IsMaxOn (cvxLinDual (fun z ↦ (h z : EReal)) a xₜ b η) Set.univ sStar := by
  refine isMaxOn_univ_iff.2 fun s ↦ ?_
  by_cases hs : s ∈ Set.Icc c₁ c₂
  · rw [cvxLinDual_apply, cvxLinDual_apply, hconj s, hconj sStar,
      TauCeti.erealIndicator_of_mem hs, TauCeti.erealIndicator_of_mem hs_mem,
      sub_zero, sub_zero, EReal.coe_le_coe_iff]
    exact isMaxOn_iff.1 hmax_icc s hs
  · rw [cvxLinDual_apply, hconj s, TauCeti.erealIndicator_of_notMem hs]; simp [sub_eq_add_neg]

/-- Closed-form proximal operator of `x ↦ absLoss (⟪a, x⟫ + b)` for `a ≠ 0` and `0 < η`. -/
theorem proximalMap_absLoss_comp_affine {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (absLoss (⟪a, x⟫ + b) : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * max (-1 : ℝ) (min 1 ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))) • a := by
  have hα : 0 < η * ‖a‖ ^ 2 := mul_pos hη (sq_pos_of_pos (norm_pos_iff.2 ha))
  set sStar := max (-1 : ℝ) (min 1 ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))
  have hs_mem : sStar ∈ Set.Icc (-1 : ℝ) 1 := absLoss_dual_mem_Icc (η * ‖a‖ ^ 2) (⟪a, xₜ⟫ + b)
  have hmax := isMaxOn_cvxLinDual_of_conj_Icc fenchelConjugate_absLoss a xₜ b η hs_mem
    ((absLoss_dual_isMaxOn_iff hα (⟪a, xₜ⟫ + b) hs_mem).mpr rfl)
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual isProper_absLoss
    convex_epigraph_absLoss lowerSemicontinuous_absLoss_ereal a xₜ b hη hmax).symm

/-- The APROX truncated-linear approximation model `x ↦ max (φ xₜ + ⟪gₜ, x - xₜ⟫) 0` around `xₜ`
with slope vector `gₜ`. -/
def aproxModel (φ : EuclideanSpace ℝ (Fin d) → ℝ) (xₜ gₜ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (φ xₜ + ⟪gₜ, x - xₜ⟫) 0

/-- Unapplied defining formula for `aproxModel φ xₜ gₜ`. -/
theorem aproxModel_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (xₜ gₜ : EuclideanSpace ℝ (Fin d)) :
    aproxModel φ xₜ gₜ = fun x ↦ max (φ xₜ + ⟪gₜ, x - xₜ⟫) 0 := by rfl

/-- Pointwise evaluation formula for `aproxModel`. -/
@[simp] theorem aproxModel_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ gₜ x : EuclideanSpace ℝ (Fin d)) :
    aproxModel φ xₜ gₜ x = max (φ xₜ + ⟪gₜ, x - xₜ⟫) 0 := by rfl

/-- Convex-onto-linear representation of `aproxModel` via `Real.relu`:
`aproxModel φ xₜ gₜ x = Real.relu (⟪gₜ, x⟫ + (φ xₜ - ⟪gₜ, xₜ⟫))`. -/
theorem aproxModel_eq_relu_comp_affine (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ gₜ x : EuclideanSpace ℝ (Fin d)) :
    aproxModel φ xₜ gₜ x = Real.relu (⟪gₜ, x⟫ + (φ xₜ - ⟪gₜ, xₜ⟫)) := by
  rw [aproxModel_apply, Real.relu_def, max_comm, inner_sub_right]
  congr 1; ring

/-- Closed-form proximal operator of the APROX model `aproxModel φ xₜ gₜ` for `gₜ ≠ 0` and
`0 < η`. -/
theorem proximalMap_aproxModel (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) {gₜ : EuclideanSpace ℝ (Fin d)} (hg : gₜ ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (aproxModel φ xₜ gₜ x : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * max 0 (min 1 (φ xₜ / (η * ‖gₜ‖ ^ 2)))) • gₜ := by
  set b : ℝ := φ xₜ - ⟪gₜ, xₜ⟫
  have hrew : (fun x ↦ (aproxModel φ xₜ gₜ x : EReal)) =
      fun x ↦ (Real.relu (⟪gₜ, x⟫ + b) : EReal) :=
    funext fun x ↦ congrArg ((↑) : ℝ → EReal) (aproxModel_eq_relu_comp_affine φ xₜ gₜ x)
  rw [hrew]
  have hα : 0 < η * ‖gₜ‖ ^ 2 := mul_pos hη (sq_pos_of_pos (norm_pos_iff.2 hg))
  have hbeta : ⟪gₜ, xₜ⟫ + b = φ xₜ := by simp only [b]; ring
  set sStar := max (0 : ℝ) (min 1 (φ xₜ / (η * ‖gₜ‖ ^ 2)))
  have hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1 := hinge_dual_mem_Icc (η * ‖gₜ‖ ^ 2) (φ xₜ)
  have hmax_icc : IsMaxOn (fun s ↦ -(η * ‖gₜ‖ ^ 2 / 2) * s ^ 2 + (⟪gₜ, xₜ⟫ + b) * s)
      (Set.Icc 0 1) sStar := by
    rw [hbeta]; exact (hinge_dual_isMaxOn_iff hα (φ xₜ) hs_mem).mpr rfl
  have hmax := isMaxOn_cvxLinDual_of_conj_Icc fenchelConjugate_relu gₜ xₜ b η hs_mem hmax_icc
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual isProper_relu
    convex_epigraph_relu lowerSemicontinuous_relu_ereal gₜ xₜ b hη hmax).symm

/-- Simplified APROX proximal step when `0 ≤ φ xₜ`. -/
theorem proximalMap_aproxModel_of_nonneg {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xₜ : EuclideanSpace ℝ (Fin d)} (hφ : 0 ≤ φ xₜ) {gₜ : EuclideanSpace ℝ (Fin d)} (hg : gₜ ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (aproxModel φ xₜ gₜ x : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * min 1 (φ xₜ / (η * ‖gₜ‖ ^ 2))) • gₜ := by
  rw [proximalMap_aproxModel φ xₜ hg hη,
    max_eq_right (le_min zero_le_one (div_nonneg hφ (mul_nonneg hη.le (sq_nonneg _))))]

/-- The prox-linear approximation model `x ↦ h (g xₜ + ⟪Jₜ, x - xₜ⟫)` around `xₜ` with inner
linearization vector `Jₜ`. -/
def proxLinearModel (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ Jₜ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h (g xₜ + ⟪Jₜ, x - xₜ⟫)

/-- Unapplied defining formula for `proxLinearModel h g xₜ Jₜ`. -/
theorem proxLinearModel_def (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ Jₜ : EuclideanSpace ℝ (Fin d)) :
    proxLinearModel h g xₜ Jₜ = fun x ↦ h (g xₜ + ⟪Jₜ, x - xₜ⟫) := by rfl

/-- Pointwise evaluation formula for `proxLinearModel`. -/
@[simp] theorem proxLinearModel_apply (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ Jₜ x : EuclideanSpace ℝ (Fin d)) :
    proxLinearModel h g xₜ Jₜ x = h (g xₜ + ⟪Jₜ, x - xₜ⟫) := by rfl

/-- Convex-onto-linear representation of `proxLinearModel`:
`proxLinearModel h g xₜ Jₜ x = h (⟪Jₜ, x⟫ + (g xₜ - ⟪Jₜ, xₜ⟫))`. -/
theorem proxLinearModel_eq_comp_affine (h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xₜ Jₜ x : EuclideanSpace ℝ (Fin d)) :
    proxLinearModel h g xₜ Jₜ x = h (⟪Jₜ, x⟫ + (g xₜ - ⟪Jₜ, xₜ⟫)) := by
  rw [proxLinearModel_apply, inner_sub_right]
  congr 1; ring

/-- Binary cross-entropy neural specialization of `proxLinearModel`: for `h = Real.softplus`,
`g(x) = -y * u(x)`, and `Jₜ = (-y) • Jᵤ`, the prox-linear approximation equals
`Real.log (1 + Real.exp (-y * (u xₜ + ⟪Jᵤ, x - xₜ⟫)))`. -/
theorem proxLinearModel_binaryCrossEntropy_eq (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : ℝ)
    (xₜ Jᵤ x : EuclideanSpace ℝ (Fin d)) :
    proxLinearModel Real.softplus (fun z ↦ -y * u z) xₜ ((-y) • Jᵤ) x =
      Real.log (1 + Real.exp (-y * (u xₜ + ⟪Jᵤ, x - xₜ⟫))) := by
  rw [proxLinearModel_apply, Real.softplus_def, real_inner_smul_left]
  congr 3; ring

/-- Gradient rule justifying `Jₜ = (-y) • Jᵤ` in `proxLinearModel_binaryCrossEntropy_eq`. -/
theorem hasGradientAt_neg_mul {u : EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ}
    {xₜ Jᵤ : EuclideanSpace ℝ (Fin d)} (hu : HasGradientAt u Jᵤ xₜ) :
    HasGradientAt (fun z ↦ -y * u z) ((-y) • Jᵤ) xₜ := by
  rw [hasGradientAt_iff_hasFDerivAt] at hu ⊢
  simpa only [map_smul] using hu.const_mul (-y)

/-- Dual-to-primal recovery for `proxLinearModel` with proper closed convex outer function `h`. -/
theorem proximalMap_proxLinearModel_eq_of_isMaxOn {h : ℝ → ℝ}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | (h p.1 : EReal) ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous (fun z ↦ (h z : EReal)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (xₜ Jₜ : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    {sStar : ℝ}
    (hsStar : IsMaxOn (cvxLinDual (fun z ↦ (h z : EReal)) Jₜ xₜ (g xₜ - ⟪Jₜ, xₜ⟫) η)
      Set.univ sStar) :
    TauCeti.proximalMap (fun x ↦ (proxLinearModel h g xₜ Jₜ x : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * sStar) • Jₜ := by
  have hrew : (fun x ↦ (proxLinearModel h g xₜ Jₜ x : EReal)) =
      fun x ↦ (h (⟪Jₜ, x⟫ + (g xₜ - ⟪Jₜ, xₜ⟫)) : EReal) :=
    funext fun x ↦ congrArg ((↑) : ℝ → EReal) (proxLinearModel_eq_comp_affine h g xₜ Jₜ x)
  rw [hrew]
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual (TauCeti.isProper_coe h) hh_conv hh_lsc
    Jₜ xₜ (g xₜ - ⟪Jₜ, xₜ⟫) hη hsStar).symm

end SingleSampleModels

/-! ### Sections 3.2.2–3.2.3: Regularized `Logistic` and `Hinge` classes and examples -/

section RegularizedClasses

variable {d : ℕ}

private lemma isMaxOn_regCvxLinDual_univ_iff_of_dom_Icc {h : ℝ → EReal}
    {r : EuclideanSpace ℝ (Fin d) → EReal} {a xₜ : EuclideanSpace ℝ (Fin d)} {b η : ℝ}
    (hdom : {s : ℝ | regCvxLinDual h r a xₜ b η s ≠ ⊥} = Set.Icc 0 1) {sStar : ℝ} :
    IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar ↔
      sStar ∈ Set.Icc (0 : ℝ) 1 ∧ IsMaxOn (regCvxLinDual h r a xₜ b η) (Set.Icc 0 1) sStar := by
  have hnot : ∀ s ∉ Set.Icc (0 : ℝ) 1, regCvxLinDual h r a xₜ b η s = ⊥ := fun s hs ↦ by
    have hmem : s ∉ {t : ℝ | regCvxLinDual h r a xₜ b η t ≠ ⊥} := hdom ▸ hs
    simpa [mem_ofPred_eq] using hmem
  have h0_ne_bot : regCvxLinDual h r a xₜ b η 0 ≠ ⊥ := by
    have h0 : (0 : ℝ) ∈ {t : ℝ | regCvxLinDual h r a xₜ b η t ≠ ⊥} :=
      hdom.symm ▸ ⟨le_rfl, zero_le_one⟩
    simpa [mem_ofPred_eq] using h0
  refine ⟨fun hmax ↦ ⟨?_, isMaxOn_iff.2 fun s _ ↦ isMaxOn_univ_iff.1 hmax s⟩, fun ⟨_, hmax⟩ ↦ ?_⟩
  · have hs_ne_bot : regCvxLinDual h r a xₜ b η sStar ≠ ⊥ :=
      ne_bot_of_le_ne_bot h0_ne_bot (isMaxOn_univ_iff.1 hmax 0)
    exact hdom ▸ hs_ne_bot
  · refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · exact isMaxOn_iff.1 hmax s hs
    · rw [hnot s hs]; exact bot_le

private lemma exists_isMaxOn_regCvxLinDual_of_dom_Icc {h : ℝ → ℝ}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | (h p.1 : EReal) ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous (fun z ↦ (h z : EReal)))
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η)
    (hdom : {s : ℝ | regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η s ≠ ⊥} = Set.Icc 0 1) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η) Set.univ sStar ∧
      IsMaxOn (regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η) (Set.Icc 0 1) sStar := by
  obtain ⟨sStar, hs_univ, _, _⟩ := exists_isMaxOn_regCvxLinDual_of_dom_univ
    (fun z ↦ EReal.coe_ne_bot _) (fun z ↦ EReal.coe_ne_top _) hh_conv hh_lsc
    hr_prop hr_conv hr_lsc a xₜ b hη
  obtain ⟨hs_mem, hs_icc⟩ :=
    (isMaxOn_regCvxLinDual_univ_iff_of_dom_Icc hdom (sStar := sStar)).mp hs_univ
  exact ⟨sStar, hs_mem, hs_univ, hs_icc⟩

private lemma proximalMap_reg_of_dom_Icc {h : ℝ → ℝ}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | (h p.1 : EReal) ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous (fun z ↦ (h z : EReal)))
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η)
    (hdom : {s : ℝ | regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η s ≠ ⊥} = Set.Icc 0 1)
    {sStar : ℝ} (hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1)
    (hs_max : IsMaxOn (regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η) (Set.Icc 0 1) sStar) :
    TauCeti.proximalMap (fun x ↦ (h (⟪a, x⟫ + b) : EReal) + r x) ⟨η, hη.le⟩ xₜ =
      TauCeti.proximalMap r ⟨η, hη.le⟩ (xₜ - (η * sStar) • a) := by
  have hs_univ :
      IsMaxOn (regCvxLinDual (fun z ↦ (h z : EReal)) r a xₜ b η) Set.univ sStar :=
    (isMaxOn_regCvxLinDual_univ_iff_of_dom_Icc hdom).mpr ⟨hs_mem, hs_max⟩
  have hrec := proximalMap_eq_of_isMaxOn_regCvxLinDual (TauCeti.isProper_coe h) hh_conv hh_lsc
    hr_prop hr_conv hr_lsc a xₜ b hη hs_univ
  have hτ : η.toNNReal = ⟨η, hη.le⟩ := Subtype.ext (Real.coe_toNNReal η hη.le)
  simpa only [hτ] using hrec

/-- Existence of a dual maximizer `sStar ∈ [0, 1]` for `regCvxLinDual` with `Real.softplus` and any
proper closed convex regularizer `r`. -/
theorem exists_isMaxOn_regCvxLinDual_softplus {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.softplus z : EReal)) r a xₜ b η) Set.univ sStar ∧
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.softplus z : EReal)) r a xₜ b η)
        (Set.Icc 0 1) sStar :=
  exists_isMaxOn_regCvxLinDual_of_dom_Icc convex_epigraph_softplus
    lowerSemicontinuous_softplus_ereal hr_prop hr_conv hr_lsc a xₜ b hη
    (setOf_regCvxLinDual_softplus_ne_bot r a xₜ b η)

/-- Proximal recovery for `x ↦ Real.softplus (⟪a, x⟫ + b) + r x` from any maximizer `sStar` of
the compact `[0, 1]` regularized dual objective. -/
theorem proximalMap_reg_softplus_comp_affine {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1)
    (hs_max : IsMaxOn (regCvxLinDual (fun z ↦ (Real.softplus z : EReal)) r a xₜ b η)
      (Set.Icc 0 1) sStar) :
    TauCeti.proximalMap (fun x ↦ (Real.softplus (⟪a, x⟫ + b) : EReal) + r x) ⟨η, hη.le⟩ xₜ =
      TauCeti.proximalMap r ⟨η, hη.le⟩ (xₜ - (η * sStar) • a) :=
  proximalMap_reg_of_dom_Icc convex_epigraph_softplus lowerSemicontinuous_softplus_ereal
    hr_prop hr_conv hr_lsc a xₜ b hη (setOf_regCvxLinDual_softplus_ne_bot r a xₜ b η)
    hs_mem hs_max

/-- End-to-end existence and proximal recovery for regularized logistic regression. -/
theorem exists_proximalMap_reg_softplus_comp_affine {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.softplus z : EReal)) r a xₜ b η)
        (Set.Icc 0 1) sStar ∧
      TauCeti.proximalMap (fun x ↦ (Real.softplus (⟪a, x⟫ + b) : EReal) + r x) ⟨η, hη.le⟩ xₜ =
        TauCeti.proximalMap r ⟨η, hη.le⟩ (xₜ - (η * sStar) • a) := by
  obtain ⟨sStar, hs_mem, _, hs_icc⟩ :=
    exists_isMaxOn_regCvxLinDual_softplus hr_prop hr_conv hr_lsc a xₜ b hη
  exact ⟨sStar, hs_mem, hs_icc,
    proximalMap_reg_softplus_comp_affine hr_prop hr_conv hr_lsc a xₜ b hη hs_mem hs_icc⟩

/-- Existence of a dual maximizer `sStar ∈ [0, 1]` for `regCvxLinDual` with `Real.relu` and any
proper closed convex regularizer `r`. -/
theorem exists_isMaxOn_regCvxLinDual_relu {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal)) r a xₜ b η) Set.univ sStar ∧
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal)) r a xₜ b η) (Set.Icc 0 1) sStar :=
  exists_isMaxOn_regCvxLinDual_of_dom_Icc convex_epigraph_relu
    lowerSemicontinuous_relu_ereal hr_prop hr_conv hr_lsc a xₜ b hη
    (setOf_regCvxLinDual_relu_ne_bot r a xₜ b η)

/-- Proximal recovery for `x ↦ Real.relu (⟪a, x⟫ + b) + r x` from any maximizer `sStar` of the
compact `[0, 1]` regularized dual objective. -/
theorem proximalMap_reg_relu_comp_affine {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1)
    (hs_max : IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal)) r a xₜ b η)
      (Set.Icc 0 1) sStar) :
    TauCeti.proximalMap (fun x ↦ (Real.relu (⟪a, x⟫ + b) : EReal) + r x) ⟨η, hη.le⟩ xₜ =
      TauCeti.proximalMap r ⟨η, hη.le⟩ (xₜ - (η * sStar) • a) :=
  proximalMap_reg_of_dom_Icc convex_epigraph_relu lowerSemicontinuous_relu_ereal
    hr_prop hr_conv hr_lsc a xₜ b hη (setOf_regCvxLinDual_relu_ne_bot r a xₜ b η)
    hs_mem hs_max

/-- End-to-end existence and proximal recovery for regularized hinge loss. -/
theorem exists_proximalMap_reg_relu_comp_affine {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal)) r a xₜ b η) (Set.Icc 0 1) sStar ∧
      TauCeti.proximalMap (fun x ↦ (Real.relu (⟪a, x⟫ + b) : EReal) + r x) ⟨η, hη.le⟩ xₜ =
        TauCeti.proximalMap r ⟨η, hη.le⟩ (xₜ - (η * sStar) • a) := by
  obtain ⟨sStar, hs_mem, _, hs_icc⟩ :=
    exists_isMaxOn_regCvxLinDual_relu hr_prop hr_conv hr_lsc a xₜ b hη
  exact ⟨sStar, hs_mem, hs_icc,
    proximalMap_reg_relu_comp_affine hr_prop hr_conv hr_lsc a xₜ b hη hs_mem hs_icc⟩

/-- Lasso (`ℓ₁` + half-squared) proximal update for any global dual maximizer `sStar`. -/
theorem proximalMap_halfSquared_l1Reg_eq_softThreshold_of_isMaxOn {μ : ℝ} (hμ : 0 ≤ μ)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hs_max : IsMaxOn (regCvxLinDual (fun z ↦ (halfSquaredLoss z : EReal))
      (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal)) a xₜ b η) Set.univ sStar) :
    TauCeti.proximalMap
        (fun x ↦ (halfSquaredLoss (⟪a, x⟫ + b) : EReal) +
          ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
        ⟨η, hη.le⟩ xₜ =
      EuclideanSpace.softThreshold (η * μ) (xₜ - (η * sStar) • a) := by
  have hrec := proximalMap_eq_of_isMaxOn_regCvxLinDual isProper_halfSquaredLoss
    convex_epigraph_halfSquaredLoss lowerSemicontinuous_halfSquaredLoss_ereal
    (isProper_mul_l1Norm μ) (convex_epigraph_mul_l1Norm hμ) (lowerSemicontinuous_mul_l1Norm_ereal μ)
    a xₜ b hη hs_max
  have hτ : η.toNNReal = ⟨η, hη.le⟩ := Subtype.ext (Real.coe_toNNReal η hη.le)
  rw [hτ, proximalMap_mul_l1Norm hη hμ] at hrec
  exact hrec

/-- Lasso (`ℓ₁` + half-squared) regularized proximal step: unique dual maximizer `sStar`, dyadic
derivative bracket, and soft-thresholded primal recovery. -/
theorem proximalMap_halfSquared_l1Reg_eq_softThreshold {μ : ℝ} (hμ : 0 ≤ μ)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃! sStar : ℝ,
      IsMaxOn (regCvxLinDual (fun z ↦ (halfSquaredLoss z : EReal))
          (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal)) a xₜ b η) Set.univ sStar ∧
        regCvxLinDualDeriv id (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
          a xₜ b η sStar = 0 ∧
        (∃ j₁ j₂ : ℕ,
          0 < regCvxLinDualDeriv id (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
            a xₜ b η (-(2 : ℝ) ^ j₁) ∧
          regCvxLinDualDeriv id (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
            a xₜ b η ((2 : ℝ) ^ j₂) < 0 ∧
          -(2 : ℝ) ^ j₁ < sStar ∧ sStar < (2 : ℝ) ^ j₂) ∧
        TauCeti.proximalMap
            (fun x ↦ (halfSquaredLoss (⟪a, x⟫ + b) : EReal) +
              ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
            ⟨η, hη.le⟩ xₜ =
          EuclideanSpace.softThreshold (η * μ) (xₜ - (η * sStar) • a) := by
  obtain ⟨sStar, ⟨hs_max, hs_z, hs_br⟩, hs_uniq⟩ :=
    existsUnique_halfSquared_regCvxLinDual_and_dyadic_bracket
      (isProper_mul_l1Norm μ) (convex_epigraph_mul_l1Norm hμ)
      (lowerSemicontinuous_mul_l1Norm_ereal μ) a xₜ b hη
  refine ⟨sStar, ⟨hs_max, hs_z, hs_br,
    proximalMap_halfSquared_l1Reg_eq_softThreshold_of_isMaxOn hμ a xₜ b hη hs_max⟩, ?_⟩
  rintro y ⟨hy_max, hy_z, hy_br, _⟩
  exact hs_uniq y ⟨hy_max, hy_z, hy_br⟩

/-- SVM (`ℓ₂²` + hinge) proximal update for any dual maximizer `sStar ∈ [0, 1]`. -/
theorem proximalMap_relu_l2SqReg_eq_of_isMaxOn {μ : ℝ} (hμ : 0 ≤ μ)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η)
    {sStar : ℝ} (hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1)
    (hs_max : IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal))
      (fun x ↦ (l2SqReg μ x : EReal)) a xₜ b η) (Set.Icc 0 1) sStar) :
    TauCeti.proximalMap
        (fun x ↦ (Real.relu (⟪a, x⟫ + b) : EReal) + (l2SqReg μ x : EReal)) ⟨η, hη.le⟩ xₜ =
      (1 + μ * η)⁻¹ • (xₜ - (η * sStar) • a) := by
  rw [proximalMap_reg_relu_comp_affine (isProper_l2SqReg μ) (convex_epigraph_l2SqReg hμ)
    (lowerSemicontinuous_l2SqReg_ereal μ) a xₜ b hη hs_mem hs_max,
    proximalMap_l2SqReg hη hμ]

/-- SVM (`ℓ₂²` + hinge) regularized proximal step: existence of a dual maximizer `sStar ∈ [0, 1]`
recovering `(1 + μ * η)⁻¹ • (xₜ - (η * sStar) • a)`. -/
theorem proximalMap_relu_l2SqReg_eq {μ : ℝ} (hμ : 0 ≤ μ)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.relu z : EReal))
          (fun x ↦ (l2SqReg μ x : EReal)) a xₜ b η) (Set.Icc 0 1) sStar ∧
        TauCeti.proximalMap
            (fun x ↦ (Real.relu (⟪a, x⟫ + b) : EReal) + (l2SqReg μ x : EReal)) ⟨η, hη.le⟩ xₜ =
          (1 + μ * η)⁻¹ • (xₜ - (η * sStar) • a) := by
  obtain ⟨sStar, hs_mem, _, hs_icc⟩ :=
    exists_isMaxOn_regCvxLinDual_relu (isProper_l2SqReg μ) (convex_epigraph_l2SqReg hμ)
      (lowerSemicontinuous_l2SqReg_ereal μ) a xₜ b hη
  exact ⟨sStar, hs_mem, hs_icc,
    proximalMap_relu_l2SqReg_eq_of_isMaxOn hμ a xₜ b hη hs_mem hs_icc⟩

/-- `ℓ₁`-regularized logistic regression proximal step: existence of a dual maximizer
`sStar ∈ [0, 1]` recovering `EuclideanSpace.softThreshold (η * μ) (xₜ - (η * sStar) • a)`. -/
theorem proximalMap_softplus_l1Reg_eq_softThreshold {μ : ℝ} (hμ : 0 ≤ μ)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ sStar ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (regCvxLinDual (fun z ↦ (Real.softplus z : EReal))
          (fun x ↦ ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal)) a xₜ b η) (Set.Icc 0 1) sStar ∧
        TauCeti.proximalMap
            (fun x ↦ (Real.softplus (⟪a, x⟫ + b) : EReal) +
              ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal))
            ⟨η, hη.le⟩ xₜ =
          EuclideanSpace.softThreshold (η * μ) (xₜ - (η * sStar) • a) := by
  obtain ⟨sStar, hs_mem, hs_icc, hrec⟩ :=
    exists_proximalMap_reg_softplus_comp_affine (isProper_mul_l1Norm μ)
      (convex_epigraph_mul_l1Norm hμ) (lowerSemicontinuous_mul_l1Norm_ereal μ) a xₜ b hη
  rw [proximalMap_mul_l1Norm hη hμ] at hrec
  exact ⟨sStar, hs_mem, hs_icc, hrec⟩

end RegularizedClasses

/-! ### Discrepancy witness for `IncRegularizedConvexOnLinear.step` (`quad_coef`) -/

section CodeDiscrepancy

/-- Concrete 1D witness (`d = 1`, `r = l2SqReg 0`, `a = e₀`, `xₜ = 0`, `b = 1`, `η = 1`,
`s = 1`, `h = halfSquaredLoss`) showing that the un-halved expression
`M_η r (xₜ - η s a) + (⟪a, xₜ⟫ + b) s - (η ‖a‖^2) s^2 - h*(s)` (`proxpt.tex:617, 629`) differs
strictly from `regCvxLinDual h r a xₜ b η s`, has a different unconstrained maximizer
`sCode = 1 / 3 ≠ 1 / 2`, and fails proximal-point recovery. -/
theorem exists_regCvxLin_code_quad_coef_ne_dual :
    ∃ (r : EuclideanSpace ℝ (Fin 1) → EReal) (a xₜ : EuclideanSpace ℝ (Fin 1))
      (b η s sCode sTrue : ℝ),
      TauCeti.IsProper r ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | r p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous r ∧
      0 < η ∧
      let h : ℝ → EReal := fun z ↦ (halfSquaredLoss z : EReal)
      let qCode : ℝ → EReal := fun t ↦
        ((TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * t) • a) +
            (⟪a, xₜ⟫ + b) * t - (η * ‖a‖ ^ 2) * t ^ 2 : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ ℝ) h t
      qCode s ≠ regCvxLinDual h r a xₜ b η s ∧
      IsMaxOn qCode Set.univ sCode ∧
      IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sTrue ∧
      sCode ≠ sTrue ∧
      TauCeti.proximalMap r η.toNNReal (xₜ - (η * sCode) • a) ≠
        TauCeti.proximalMap (fun x ↦ h (⟪a, x⟫ + b) + r x) η.toNNReal xₜ := by
  let r : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (l2SqReg 0 x : EReal)
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let h : ℝ → EReal := fun z ↦ (halfSquaredLoss z : EReal)
  have hr_prop : TauCeti.IsProper r := isProper_l2SqReg 0
  have hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_l2SqReg le_rfl
  have hr_lsc : LowerSemicontinuous r := lowerSemicontinuous_l2SqReg_ereal 0
  have ha_norm : ‖a‖ ^ 2 = 1 := by simp [a]
  have h1_nn : (1 : ℝ).toNNReal = ⟨1, one_pos.le⟩ :=
    Subtype.ext (Real.coe_toNNReal 1 one_pos.le)
  have hme (u : EuclideanSpace ℝ (Fin 1)) :
      TauCeti.moreauEnvelope r (1 : ℝ).toNNReal u = 0 := by
    rw [h1_nn]; simpa [r] using moreauEnvelope_l2SqReg one_pos le_rfl u
  have hprox_r (u : EuclideanSpace ℝ (Fin 1)) :
      TauCeti.proximalMap r (1 : ℝ).toNNReal u = u := by
    rw [h1_nn]; simpa [r] using proximalMap_l2SqReg one_pos le_rfl u
  have hqCode_eq (t : ℝ) :
      ((TauCeti.moreauEnvelope r (1 : ℝ).toNNReal (0 - (1 * t) • a) +
          (⟪a, 0⟫ + 1) * t - (1 * ‖a‖ ^ 2) * t ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h t = ((t - (3 / 2 : ℝ) * t ^ 2 : ℝ) : EReal) := by
    rw [hme, fenchelConjugate_halfSquaredLoss, halfSquaredLoss_apply, ha_norm, inner_zero_right,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  have hqDual_eq (t : ℝ) :
      regCvxLinDual h r a 0 1 1 t = ((t - t ^ 2 : ℝ) : EReal) := by
    rw [regCvxLinDual_apply, hme, fenchelConjugate_halfSquaredLoss, halfSquaredLoss_apply,
      ha_norm, inner_zero_right, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  refine ⟨r, a, 0, 1, 1, 1, 1 / 3, 1 / 2, hr_prop, hr_conv, hr_lsc, one_pos, ?_⟩
  dsimp only
  have hmax_true : IsMaxOn (regCvxLinDual h r a 0 1 1) Set.univ (1 / 2) := by
    refine isMaxOn_univ_iff.2 fun t ↦ ?_
    rw [hqDual_eq t, hqDual_eq (1 / 2), EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨?_, ?_, hmax_true, by norm_num, ?_⟩
  · rw [hqCode_eq 1, hqDual_eq 1, ne_eq, EReal.coe_eq_coe_iff]; norm_num
  · refine isMaxOn_univ_iff.2 fun t ↦ ?_
    rw [hqCode_eq t, hqCode_eq (1 / 3), EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (t - 1 / 3)]
  · have hrec := proximalMap_eq_of_isMaxOn_regCvxLinDual isProper_halfSquaredLoss
      convex_epigraph_halfSquaredLoss lowerSemicontinuous_halfSquaredLoss_ereal
      hr_prop hr_conv hr_lsc a 0 1 one_pos hmax_true
    rw [hrec, hprox_r, hprox_r]
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    simp [a] at h0

end CodeDiscrepancy

end

end Papers.arxiv_2205_01457

end
