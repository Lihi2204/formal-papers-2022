module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher K I Williams, "The Elliptical
   Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy",
   arXiv:2210.04221 (v1), https://arxiv.org/abs/2210.04221. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2210_04221.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Annular Quartic Exponential Distribution: Conditionals, Marginals, and Figure 1 Bimodality

Formalization of Sections 1.4 and 1.5 of Christopher K I Williams, *The Elliptical Quartic
Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy*
(`arXiv:2210.04221v1`, `ms.tex:246-309`), plus the Figure 1 bimodality and joint non-vacuity
witness (`ms.tex:91-100`, `ms.tex:299-300`):

* **Block splitting** (`appendVec`, `vec1`, `vec2`, `vec3`): norm additivity and Lebesgue volume
  preservation for $\mathbb{R}^{D_1} \times \mathbb{R}^{D_2} \simeq^m \mathbb{R}^{D_1 + D_2}$.
* **Conditional distribution (Section 1.4, Eqs. (12)--(13))**: disproof and repair of
  Eq. (12); exact conditional density with shifted parameter `condLam₁` (`condLam₁_def`,
  `condLam₁_eq_mul_one_sub`); phase transition at $\|\mathbf{x}_2\|^2 = R^2$; disproof and
  repair of the 3D slice condition ($|c| < R$ vs. $c < R$).
* **Marginal distribution & Figure 1 (Section 1.5, Eqs. (14)--(15))**: `marginal2D`,
  `marginalMulti` with spherical-shell reduction, unit total mass via Fubini, decay on
  $[R, \infty)$, and bimodal symmetric global peaks strictly inside $(-1, 1)$ for
  $R = 1, \alpha = 8$ ($\lambda_1 = 8, \lambda_2 = 4$).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2210_04221

/-! ### 1. Block splitting of Euclidean space -/

/-- Block concatenation $\mathbb{R}^{D_1} \times \mathbb{R}^{D_2} \to \mathbb{R}^{D_1 + D_2}$. -/
def appendVec {D₁ D₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin D₁))
    (x₂ : EuclideanSpace ℝ (Fin D₂)) : EuclideanSpace ℝ (Fin (D₁ + D₂)) :=
  WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp)
/-- Unfolding lemma for `appendVec`. -/
theorem appendVec_def {D₁ D₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin D₁))
    (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    appendVec x₁ x₂ = WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp) := by rfl
/-- Squared Euclidean norm additivity under block concatenation. -/
theorem norm_sq_appendVec {D₁ D₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin D₁))
    (x₂ : EuclideanSpace ℝ (Fin D₂)) : ‖appendVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [appendVec_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def appendVecLIE (D₁ D₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin D₁) × EuclideanSpace ℝ (Fin D₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (D₁ + D₂)) where
  toFun p := appendVec p.ofLp.1 p.ofLp.2
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin D₁ ↦ x.ofLp (Fin.castAdd D₂ i)),
    WithLp.toLp 2 (fun j : Fin D₂ ↦ x.ofLp (Fin.natAdd D₁ j)))
  map_add' _ _ := by
    ext k; exact Fin.addCases (fun _ ↦ by simp [appendVec_def]) (fun _ ↦ by simp [appendVec_def]) k
  map_smul' _ _ := by
    ext k; exact Fin.addCases (fun _ ↦ by simp [appendVec_def]) (fun _ ↦ by simp [appendVec_def]) k
  left_inv _ := WithLp.ofLp_injective 2 <|
    Prod.ext (by ext _; simp [appendVec_def]) (by ext _; simp [appendVec_def])
  right_inv _ := by
    ext k; exact Fin.addCases (fun _ ↦ by simp [appendVec_def]) (fun _ ↦ by simp [appendVec_def]) k
  norm_map' p := by
    change ‖appendVec p.ofLp.1 p.ofLp.2‖ = ‖p‖
    have hsq : ‖appendVec p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_appendVec, WithLp.prod_norm_sq_eq_of_L2]; rfl
    nlinarith [norm_nonneg (appendVec p.ofLp.1 p.ofLp.2), norm_nonneg p]

/-- Measurable equivalence $\mathbb{R}^{D_1} \times \mathbb{R}^{D_2} \simeq^m \mathbb{R}^{D_1+D_2}$
realizing `appendVec`. -/
def appendVecEquiv (D₁ D₂ : ℕ) :
    (EuclideanSpace ℝ (Fin D₁) × EuclideanSpace ℝ (Fin D₂)) ≃ᵐ
      EuclideanSpace ℝ (Fin (D₁ + D₂)) :=
  (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin D₁) × EuclideanSpace ℝ (Fin D₂))).trans
    (appendVecLIE D₁ D₂).toHomeomorph.toMeasurableEquiv
/-- Evaluation of `appendVecEquiv`. -/
@[simp] theorem appendVecEquiv_apply {D₁ D₂ : ℕ}
    (p : EuclideanSpace ℝ (Fin D₁) × EuclideanSpace ℝ (Fin D₂)) :
    appendVecEquiv D₁ D₂ p = appendVec p.1 p.2 := by rfl
/-- `appendVecEquiv` preserves Lebesgue volume between `volume.prod volume` and `volume`. -/
theorem measurePreserving_appendVecEquiv (D₁ D₂ : ℕ) :
    MeasurePreserving (appendVecEquiv D₁ D₂) (volume.prod volume) volume :=
  (appendVecLIE D₁ D₂).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin D₁)) (EuclideanSpace ℝ (Fin D₂)))
/-- Block concatenation preserves Lebesgue measure between `volume.prod volume` and `volume`. -/
theorem measurePreserving_appendVec (D₁ D₂ : ℕ) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin D₁) × EuclideanSpace ℝ (Fin D₂) ↦ appendVec p.1 p.2)
      (volume.prod volume) volume := measurePreserving_appendVecEquiv D₁ D₂

/-- Canonical coordinate vector in $\mathbb{R}^1$. -/
def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
/-- Unfolding lemma for `vec1`. -/
theorem vec1_def (x : ℝ) : vec1 x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by rfl
/-- Squared Euclidean norm of `vec1 x`. -/
theorem norm_sq_vec1 (x : ℝ) : ‖vec1 x‖ ^ 2 = x ^ 2 := by
  rw [vec1_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private def vec1Equiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
private theorem vec1Equiv_apply (x : ℝ) : vec1Equiv x = vec1 x := by rfl
private theorem measurePreserving_vec1Equiv : MeasurePreserving vec1Equiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

/-- `vec1` preserves Lebesgue volume. -/
theorem measurePreserving_vec1 : MeasurePreserving vec1 volume volume := measurePreserving_vec1Equiv

/-- Canonical coordinate vector in $\mathbb{R}^2$. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]
/-- Unfolding lemma for `vec2`. -/
theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl
/-- Squared Euclidean norm of `vec2 x₁ x₂`. -/
theorem norm_sq_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [vec2_def, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private def vec2Equiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
private theorem vec2Equiv_apply (p : ℝ × ℝ) : vec2Equiv p = vec2 p.1 p.2 := by
  ext i; fin_cases i <;> rfl
private theorem measurePreserving_vec2Equiv :
    MeasurePreserving vec2Equiv (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- `vec2` preserves Lebesgue volume between `volume.prod volume` and `volume`. -/
theorem measurePreserving_vec2 :
    MeasurePreserving (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) (volume.prod volume) volume := by
  rw [show (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = vec2Equiv from funext fun p ↦ (vec2Equiv_apply p).symm]
  exact measurePreserving_vec2Equiv

/-- Canonical coordinate vector in $\mathbb{R}^3$. -/
def vec3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₁, x₂, x₃]
/-- Unfolding lemma for `vec3`. -/
theorem vec3_def (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ = WithLp.toLp 2 ![x₁, x₂, x₃] := by rfl
/-- Squared Euclidean norm of `vec3 x₁ x₂ x₃`. -/
theorem norm_sq_vec3 (x₁ x₂ x₃ : ℝ) : ‖vec3 x₁ x₂ x₃‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  rw [vec3_def, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-! ### 2. Conditional distribution (Section 1.4) -/

/-- Quartic exponential exponent $J(\mathbf{x}) = \lambda_1 \|\mathbf{x}\|^2 -
\lambda_2 \|\mathbf{x}\|^4$. -/
def annularExponent {D : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4

/-- Unfolding lemma for `annularExponent`. -/
theorem annularExponent_def {D : ℕ} (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    annularExponent lam₁ lam₂ x = lam₁ * ‖x‖ ^ 2 - lam₂ * ‖x‖ ^ 4 := by rfl

/-- Disproof of the literal Eq. (12) exponent: replacing $(\|\mathbf{x}_2\|^2)^2$ by
$(\|\mathbf{x}_2\|^2)^4$
fails for every $D_1 \ge 1$, $D_2 \ge 1$, $\lambda_1 \in \mathbb{R}$, and $\lambda_2 > 0$. -/
theorem erratum_eq12_split_exponent_false {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    ¬ ∀ (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)),
      annularExponent lam₁ lam₂ (appendVec x₁ x₂) =
        lam₁ * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) -
          lam₂ * ((‖x₁‖ ^ 2) ^ 2 + (‖x₂‖ ^ 2) ^ 4 + 2 * ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) := by
  intro hall
  let x₁ : EuclideanSpace ℝ (Fin D₁) := EuclideanSpace.single ⟨0, hD₁⟩ (1 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin D₂) := EuclideanSpace.single ⟨0, hD₂⟩ (2 : ℝ)
  have hx₁ : ‖x₁‖ ^ 2 = 1 := by simp [x₁]
  have hx₂ : ‖x₂‖ ^ 2 = 4 := by simp [x₂]; norm_num
  have hspec := hall x₁ x₂
  rw [annularExponent_def, show ‖appendVec x₁ x₂‖ ^ 4 = (‖appendVec x₁ x₂‖ ^ 2) ^ 2 by ring,
    norm_sq_appendVec, hx₁, hx₂] at hspec
  linarith

/-- Sharp repair of the split exponent identity:
$J(\mathbf{x}_1, \mathbf{x}_2) = \lambda_1(\|\mathbf{x}_1\|^2 + \|\mathbf{x}_2\|^2) -
\lambda_2((\|\mathbf{x}_1\|^2)^2 + (\|\mathbf{x}_2\|^2)^2 +
2\|\mathbf{x}_1\|^2 \|\mathbf{x}_2\|^2)$. -/
theorem annularExponent_split {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    annularExponent lam₁ lam₂ (appendVec x₁ x₂) =
      lam₁ * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) -
        lam₂ * ((‖x₁‖ ^ 2) ^ 2 + (‖x₂‖ ^ 2) ^ 2 + 2 * ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2) := by
  rw [annularExponent_def, show ‖appendVec x₁ x₂‖ ^ 4 = (‖appendVec x₁ x₂‖ ^ 2) ^ 2 by ring,
    norm_sq_appendVec]; ring

private theorem unnormAnnular_appendVec_right {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    unnormAnnular lam₁ lam₂ (appendVec x₁ x₂) =
      unnormAnnular lam₁ lam₂ x₂ * unnormAnnular (lam₁ - 2 * lam₂ * ‖x₂‖ ^ 2) lam₂ x₁ := by
  simp only [unnormAnnular_def, ← Real.exp_add]; congr 1
  rw [show ‖appendVec x₁ x₂‖ ^ 4 = (‖appendVec x₁ x₂‖ ^ 2) ^ 2 by ring, norm_sq_appendVec]; ring

private theorem unnormAnnular_appendVec_left {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    unnormAnnular lam₁ lam₂ (appendVec x₁ x₂) =
      unnormAnnular lam₁ lam₂ x₁ * unnormAnnular (lam₁ - 2 * lam₂ * ‖x₁‖ ^ 2) lam₂ x₂ := by
  simp only [unnormAnnular_def, ← Real.exp_add]; congr 1
  rw [show ‖appendVec x₁ x₂‖ ^ 4 = (‖appendVec x₁ x₂‖ ^ 2) ^ 2 by ring, norm_sq_appendVec]; ring

/-- Conditional density $p(\mathbf{x}_1 \mid \mathbf{x}_2)$ of the first block given the second. -/
def conditionalDensity {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) : ℝ :=
  annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec x₁ x₂) /
    ∫ y₁ : EuclideanSpace ℝ (Fin D₁), annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec y₁ x₂)

/-- Unfolding lemma for `conditionalDensity`. -/
theorem conditionalDensity_def {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    conditionalDensity lam₁ lam₂ x₁ x₂ =
      annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec x₁ x₂) /
        ∫ y₁ : EuclideanSpace ℝ (Fin D₁),
          annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec y₁ x₂) := by rfl

/-- Exact conditional density: conditioning on $\mathbf{x}_2$ yields a $D_1$-dimensional
quartic exponential density with shifted parameter
$\lambda'_1 = \lambda_1 - 2\lambda_2\|\mathbf{x}_2\|^2$. -/
theorem conditionalDensity_eq_annularDensity {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁)
    (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) (x₂ : EuclideanSpace ℝ (Fin D₂)) :
    conditionalDensity lam₁ lam₂ x₁ x₂ =
      annularDensity D₁ (lam₁ - 2 * lam₂ * ‖x₂‖ ^ 2) lam₂ x₁ := by
  have hD : 1 ≤ D₁ + D₂ := by omega
  set c : ℝ := (normConst (D₁ + D₂) lam₁ lam₂)⁻¹ * unnormAnnular lam₁ lam₂ x₂
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (normConst_pos hD hlam₂ lam₁).ne')
    (unnormAnnular_pos lam₁ lam₂ x₂).ne'
  have hnum : annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec x₁ x₂) =
      c * unnormAnnular (lam₁ - 2 * lam₂ * ‖x₂‖ ^ 2) lam₂ x₁ := by
    rw [annularDensity_def, unnormAnnular_appendVec_right]; ring
  have hden :
      (∫ y₁ : EuclideanSpace ℝ (Fin D₁),
        annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec y₁ x₂)) =
      c * normConst D₁ (lam₁ - 2 * lam₂ * ‖x₂‖ ^ 2) lam₂ := by
    rw [show (fun y₁ : EuclideanSpace ℝ (Fin D₁) ↦
          annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec y₁ x₂)) =
        fun y₁ ↦ c * unnormAnnular (lam₁ - 2 * lam₂ * ‖x₂‖ ^ 2) lam₂ y₁ from
        funext fun y₁ ↦ by rw [annularDensity_def, unnormAnnular_appendVec_right]; ring,
      integral_const_mul, normConst_def]
  rw [conditionalDensity_def, hnum, hden, mul_div_mul_left _ _ hc, div_eq_inv_mul,
    annularDensity_def]

/-- Shifted conditional quadratic parameter $\lambda'_1(s) = \lambda_1 - 2\lambda_2 s$. -/
def condLam₁ (lam₁ lam₂ s : ℝ) : ℝ := lam₁ - 2 * lam₂ * s

/-- Unfolding lemma for `condLam₁`. -/
theorem condLam₁_def (lam₁ lam₂ s : ℝ) : condLam₁ lam₁ lam₂ s = lam₁ - 2 * lam₂ * s := by rfl

/-- Reparameterized shifted quadratic coefficient: for $\lambda_1 = 2 R^2 \lambda_2$ ($R \ne 0$),
$\lambda'_1(s) = \lambda_1 (1 - s / R^2)$. -/
theorem condLam₁_eq_mul_one_sub {lam₁ lam₂ R : ℝ} (hR : R ≠ 0)
    (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂) (s : ℝ) :
    condLam₁ lam₁ lam₂ s = lam₁ * (1 - s / R ^ 2) := by
  rw [condLam₁_def, hlam₁]; field_simp [hR]

/-- Annular regime of the conditional distribution when $\|\mathbf{x}_2\|^2 < R^2$:
$\lambda'_1 > 0$ and the radial profile is annular with mode $\sqrt{R^2 - \|\mathbf{x}_2\|^2}$. -/
theorem conditional_annular_of_norm_sq_lt {D₂ : ℕ} {lam₁ lam₂ R : ℝ}
    (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂)
    {x₂ : EuclideanSpace ℝ (Fin D₂)} (hx₂ : ‖x₂‖ ^ 2 < R ^ 2) :
    0 < condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2) ∧
      IsAnnularRadialProfile (radialProfile (condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2)) lam₂) ∧
      StrictMonoOn (radialProfile (condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2)) lam₂)
        (Icc 0 (√(R ^ 2 - ‖x₂‖ ^ 2))) ∧
      StrictAntiOn (radialProfile (condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2)) lam₂)
        (Ici (√(R ^ 2 - ‖x₂‖ ^ 2))) := by
  have hpos : 0 < condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2) := by rw [condLam₁_def, hlam₁]; nlinarith
  have hmode : √(condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2) / (2 * lam₂)) = √(R ^ 2 - ‖x₂‖ ^ 2) := by
    congr 1; rw [condLam₁_def, hlam₁]; field_simp [hlam₂.ne']
  refine ⟨hpos, isAnnularRadialProfile_radialProfile hpos hlam₂, ?_, ?_⟩
  · simpa only [hmode] using strictMonoOn_radialProfile_Icc hpos hlam₂
  · simpa only [hmode] using strictAntiOn_radialProfile_Ici hpos hlam₂

/-- Origin-centered unimodal regime of the conditional distribution when
$\|\mathbf{x}_2\|^2 \ge R^2$: $\lambda'_1 \le 0$ and strict radial decay on $[0, \infty)$. -/
theorem conditional_strictAnti_of_norm_sq_ge {D₂ : ℕ} {lam₁ lam₂ R : ℝ}
    (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂)
    {x₂ : EuclideanSpace ℝ (Fin D₂)} (hx₂ : R ^ 2 ≤ ‖x₂‖ ^ 2) :
    condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2) ≤ 0 ∧
      StrictAntiOn (radialProfile (condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2)) lam₂) (Ici 0) := by
  have hle : condLam₁ lam₁ lam₂ (‖x₂‖ ^ 2) ≤ 0 := by rw [condLam₁_def, hlam₁]; nlinarith
  exact ⟨hle, strictAntiOn_radialProfile_of_nonpos hle hlam₂⟩

private theorem not_isAnnularRadialProfile_of_strictAntiOn_Ici {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ici 0)) : ¬ IsAnnularRadialProfile f := by
  rw [isAnnularRadialProfile_iff]
  rintro ⟨R', hR', hmono, -⟩
  linarith [hmono ⟨le_rfl, hR'.le⟩ ⟨hR'.le, le_rfl⟩ hR', hanti le_rfl hR'.le hR']

/-- Disproof of the literal 3D slice condition at $x_3 = c$: the literal condition $c < R$ fails at
$c = -R$ (where $\lambda'_1 = 0$ and the conditional profile decays strictly from the origin). -/
theorem erratum_slice3d_literal_c_lt_R_false {lam₁ lam₂ R : ℝ}
    (hR : 0 < R) (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂) :
    ¬ ∀ c : ℝ, c < R →
      IsAnnularRadialProfile (radialProfile (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂) := by
  intro hall
  have hann := hall (-R) (by linarith)
  rw [show condLam₁ lam₁ lam₂ ((-R) ^ 2) = 0 by rw [condLam₁_def, hlam₁]; ring] at hann
  exact not_isAnnularRadialProfile_of_strictAntiOn_Ici
    (strictAntiOn_radialProfile_of_nonpos le_rfl hlam₂) hann

/-- Sharp repair of the 3D-slice annular regime: for $|c| < R$, the 2D conditional slice at
$x_3 = c$ is annular with mode $\sqrt{R^2 - c^2}$. -/
theorem slice3d_annular_of_abs_lt {lam₁ lam₂ R c : ℝ}
    (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂) (hc : |c| < R) :
    (∀ x₁ : EuclideanSpace ℝ (Fin 2),
      conditionalDensity (D₁ := 2) (D₂ := 1) lam₁ lam₂ x₁ (vec1 c) =
        annularDensity 2 (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂ x₁) ∧
      IsAnnularRadialProfile (radialProfile (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂) ∧
      StrictMonoOn (radialProfile (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂) (Icc 0 (√(R ^ 2 - c ^ 2))) ∧
      StrictAntiOn (radialProfile (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂) (Ici (√(R ^ 2 - c ^ 2))) := by
  have hsq : ‖vec1 c‖ ^ 2 < R ^ 2 := by
    rw [norm_sq_vec1]; exact sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg c) hc)])
  have hcond := conditional_annular_of_norm_sq_lt (x₂ := vec1 c) hlam₂ hlam₁ hsq
  rw [norm_sq_vec1] at hcond
  refine ⟨fun x₁ ↦ ?_, hcond.2⟩
  rw [conditionalDensity_eq_annularDensity (by norm_num) lam₁ hlam₂ x₁ (vec1 c),
    norm_sq_vec1, condLam₁_def]

/-- Sharp repair of the 3D-slice unimodal regime: for $|c| \ge R \ge 0$, the 2D conditional slice
at $x_3 = c$ decays strictly from the origin. -/
theorem slice3d_strictAnti_of_abs_ge {lam₁ lam₂ R c : ℝ}
    (hR : 0 ≤ R) (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂) (hc : R ≤ |c|) :
    (∀ x₁ : EuclideanSpace ℝ (Fin 2),
      conditionalDensity (D₁ := 2) (D₂ := 1) lam₁ lam₂ x₁ (vec1 c) =
        annularDensity 2 (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂ x₁) ∧
      StrictAntiOn (radialProfile (condLam₁ lam₁ lam₂ (c ^ 2)) lam₂) (Ici 0) := by
  have hsq : R ^ 2 ≤ ‖vec1 c‖ ^ 2 := by
    rw [norm_sq_vec1]; exact sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
  have hcond := conditional_strictAnti_of_norm_sq_ge (x₂ := vec1 c) hlam₂ hlam₁ hsq
  rw [norm_sq_vec1] at hcond
  refine ⟨fun x₁ ↦ ?_, hcond.2⟩
  rw [conditionalDensity_eq_annularDensity (by norm_num) lam₁ hlam₂ x₁ (vec1 c),
    norm_sq_vec1, condLam₁_def]

/-! ### 3. Marginal distribution and multivariate marginalization (Section 1.5) -/

/-- Explicit 2D quartic exponential density formula in coordinates $(x_1, x_2)$. -/
theorem annularDensity_two_eq (lam₁ lam₂ x₁ x₂ : ℝ) :
    annularDensity 2 lam₁ lam₂ (vec2 x₁ x₂) =
      (normConst 2 lam₁ lam₂)⁻¹ *
        Real.exp (lam₁ * (x₁ ^ 2 + x₂ ^ 2) - lam₂ * (x₁ ^ 4 + 2 * x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4)) := by
  rw [annularDensity_def, unnormAnnular_def,
    show ‖vec2 x₁ x₂‖ ^ 4 = (‖vec2 x₁ x₂‖ ^ 2) ^ 2 by ring, norm_sq_vec2]; congr 2; ring

/-- 1D marginal density $p(x_1) = \int_{-\infty}^{\infty} p(x_1, x_2)\,dx_2$. -/
def marginal2D (lam₁ lam₂ x₁ : ℝ) : ℝ := ∫ x₂ : ℝ, annularDensity 2 lam₁ lam₂ (vec2 x₁ x₂)

/-- Unfolding lemma for `marginal2D`. -/
theorem marginal2D_def (lam₁ lam₂ x₁ : ℝ) :
    marginal2D lam₁ lam₂ x₁ = ∫ x₂ : ℝ, annularDensity 2 lam₁ lam₂ (vec2 x₁ x₂) := by rfl

/-- Factored integral representation of the 1D marginal $p(x_1)$. -/
theorem marginal2D_eq_exp_mul_integral (lam₁ lam₂ x₁ : ℝ) :
    marginal2D lam₁ lam₂ x₁ =
      (normConst 2 lam₁ lam₂)⁻¹ * Real.exp (lam₁ * x₁ ^ 2 - lam₂ * x₁ ^ 4) *
        ∫ x₂ : ℝ, Real.exp ((lam₁ - 2 * lam₂ * x₁ ^ 2) * x₂ ^ 2 - lam₂ * x₂ ^ 4) := by
  rw [marginal2D_def, ← integral_const_mul]
  congr 1; funext x₂; symm
  rw [mul_assoc, ← Real.exp_add, annularDensity_two_eq]; congr 2; ring

/-- Closed-form expression of the 1D marginal via $Z_1(\lambda_1 - 2\lambda_2 x_1^2, \lambda_2)$. -/
theorem marginal2D_eq_normConst_one (lam₁ lam₂ x₁ : ℝ) :
    marginal2D lam₁ lam₂ x₁ =
      (normConst 2 lam₁ lam₂)⁻¹ * Real.exp (lam₁ * x₁ ^ 2 - lam₂ * x₁ ^ 4) *
        normConst 1 (lam₁ - 2 * lam₂ * x₁ ^ 2) lam₂ := by
  rw [marginal2D_eq_exp_mul_integral]; congr 1
  rw [normConst_def, ← measurePreserving_vec1Equiv.integral_comp'
    (g := unnormAnnular (D := 1) (lam₁ - 2 * lam₂ * x₁ ^ 2) lam₂)]
  congr 1; funext x₂
  rw [vec1Equiv_apply, unnormAnnular_def, show ‖vec1 x₂‖ ^ 4 = (‖vec1 x₂‖ ^ 2) ^ 2 by ring,
    norm_sq_vec1]; ring_nf

/-- Even symmetry of the 1D marginal: $p(-x_1) = p(x_1)$. -/
theorem marginal2D_even (lam₁ lam₂ x₁ : ℝ) :
    marginal2D lam₁ lam₂ (-x₁) = marginal2D lam₁ lam₂ x₁ := by
  simp only [marginal2D_eq_exp_mul_integral, even_two.neg_pow, (by decide : Even 4).neg_pow]

private theorem integral_iterated_of_mp {α β γ : Type*} [MeasureSpace α] [MeasureSpace β]
    [MeasureSpace γ] [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (e : (α × β) ≃ᵐ γ) (he : MeasurePreserving e (volume.prod volume) volume)
    {g : γ → ℝ} (hg : Integrable g) :
    (∫ x : α, ∫ y : β, g (e (x, y))) = ∫ z : γ, g z := by
  have hint : Integrable (fun p : α × β ↦ g (e p)) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding (g := g)).mpr hg
  rw [← integral_prod _ hint]
  exact he.integral_comp' (g := g)

/-- The 1D marginal density integrates to $1$ over $\mathbb{R}$ for every $\lambda_2 > 0$. -/
theorem integral_marginal2D_eq_one (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    (∫ x₁ : ℝ, marginal2D lam₁ lam₂ x₁) = 1 := by
  have h := integral_iterated_of_mp vec2Equiv measurePreserving_vec2Equiv
    (integrable_annularDensity (D := 2) (by norm_num) hlam₂ lam₁)
  simpa only [marginal2D_def, vec2Equiv_apply,
    integral_annularDensity_eq_one (D := 2) (by norm_num) hlam₂ lam₁] using h

/-- Multivariate marginal density
$p(\mathbf{x}_1) = \int_{\mathbb{R}^{D_2}} p(\mathbf{x}_1, \mathbf{x}_2)\,d\mathbf{x}_2$. -/
def marginalMulti {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin D₁)) : ℝ :=
  ∫ x₂ : EuclideanSpace ℝ (Fin D₂), annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec x₁ x₂)

/-- Unfolding lemma for `marginalMulti`. -/
theorem marginalMulti_def {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin D₁)) :
    marginalMulti (D₁ := D₁) (D₂ := D₂) lam₁ lam₂ x₁ =
      ∫ x₂ : EuclideanSpace ℝ (Fin D₂),
        annularDensity (D₁ + D₂) lam₁ lam₂ (appendVec x₁ x₂) := by rfl

/-- Multivariate marginal density expressed via
$Z_{D_2}(\lambda_1 - 2\lambda_2 \|\mathbf{x}_1\|^2, \lambda_2)$. -/
theorem marginalMulti_eq_normConst {D₁ D₂ : ℕ} (lam₁ lam₂ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin D₁)) :
    marginalMulti (D₁ := D₁) (D₂ := D₂) lam₁ lam₂ x₁ =
      (normConst (D₁ + D₂) lam₁ lam₂)⁻¹ * unnormAnnular lam₁ lam₂ x₁ *
        normConst D₂ (lam₁ - 2 * lam₂ * ‖x₁‖ ^ 2) lam₂ := by
  rw [marginalMulti_def, normConst_def D₂, ← integral_const_mul]
  congr 1; funext x₂; rw [annularDensity_def, unnormAnnular_appendVec_left]; ring

/-- Spherical-shell integral formula for the multivariate marginal when $D_2 \ge 1$. -/
theorem marginalMulti_eq_spherical_integral {D₁ D₂ : ℕ} (hD₂ : 1 ≤ D₂)
    (lam₁ lam₂ : ℝ) (x₁ : EuclideanSpace ℝ (Fin D₁)) :
    marginalMulti (D₁ := D₁) (D₂ := D₂) lam₁ lam₂ x₁ =
      (normConst (D₁ + D₂) lam₁ lam₂)⁻¹ * unnormAnnular lam₁ lam₂ x₁ *
        (TauCeti.roundSphereVolume (D₂ - 1) *
          ∫ r₂ in Ioi (0 : ℝ),
            r₂ ^ (D₂ - 1) * radialProfile (lam₁ - 2 * lam₂ * ‖x₁‖ ^ 2) lam₂ r₂) := by
  rw [marginalMulti_eq_normConst, normConst_def D₂]
  simp only [unnormAnnular_eq_radialProfile]
  rw [integral_radial_eq_roundSphereVolume_mul hD₂]

/-- The multivariate marginal density integrates to $1$ over $\mathbb{R}^{D_1}$ whenever
$D_1 + D_2 \ge 1$ and $\lambda_2 > 0$. -/
theorem integral_marginalMulti_eq_one {D₁ D₂ : ℕ} (hD : 1 ≤ D₁ + D₂)
    (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    (∫ x₁ : EuclideanSpace ℝ (Fin D₁),
      marginalMulti (D₁ := D₁) (D₂ := D₂) lam₁ lam₂ x₁) = 1 := by
  have h := integral_iterated_of_mp (appendVecEquiv D₁ D₂) (measurePreserving_appendVecEquiv D₁ D₂)
    (integrable_annularDensity hD hlam₂ lam₁)
  simpa only [marginalMulti_def, appendVecEquiv_apply,
    integral_annularDensity_eq_one hD hlam₂ lam₁] using h

/-! ### 4. Bimodality and joint non-vacuity for Figure 1 ($R = 1, \alpha = 8$) -/

private theorem integrable_pow_mul_exp_quartic {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (lam₁ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (lam₁ * x ^ 2 - lam₂ * x ^ 4)) := by
  have h1 := (measurePreserving_vec1Equiv.integrable_comp_emb vec1Equiv.measurableEmbedding
    (g := fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ k * unnormAnnular lam₁ lam₂ y)).mpr
    (integrable_pow_norm_mul_unnormAnnular (D := 1) le_rfl hlam₂ lam₁ k)
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_def, vec1Equiv_apply, unnormAnnular_def]
  have hnorm : ‖vec1 x‖ = |x| := by
    have hsq : ‖vec1 x‖ ^ 2 = |x| ^ 2 := by rw [norm_sq_vec1, sq_abs]
    nlinarith [norm_nonneg (vec1 x), abs_nonneg x]
  rw [show ‖vec1 x‖ ^ 4 = (‖vec1 x‖ ^ 2) ^ 2 by ring, norm_sq_vec1, hnorm]; ring_nf

private theorem integrable_exp_quartic {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (lam₁ * x ^ 2 - lam₂ * x ^ 4)) := by
  simpa using integrable_pow_mul_exp_quartic hlam₂ lam₁ 0

/-- Continuity of the 1D marginal density $p(x_1)$ for every $\lambda_1 \in \mathbb{R}$ and
$\lambda_2 > 0$. -/
theorem continuous_marginal2D (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    Continuous (marginal2D lam₁ lam₂) := by
  rw [show marginal2D lam₁ lam₂ = fun x₁ ↦
      (normConst 2 lam₁ lam₂)⁻¹ * Real.exp (lam₁ * x₁ ^ 2 - lam₂ * x₁ ^ 4) *
        ∫ x₂ : ℝ, Real.exp ((lam₁ - 2 * lam₂ * x₁ ^ 2) * x₂ ^ 2 - lam₂ * x₂ ^ 4)
    from funext (marginal2D_eq_exp_mul_integral lam₁ lam₂)]
  refine (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 4))))).mul
    (continuous_of_dominated (bound := fun x₂ : ℝ ↦ Real.exp (lam₁ * x₂ ^ 2 - lam₂ * x₂ ^ 4))
      (fun x₁ ↦ (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
        (continuous_const.mul (continuous_id.pow 4)))).aestronglyMeasurable)
      (fun x₁ ↦ Filter.Eventually.of_forall fun x₂ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have : 0 ≤ 2 * lam₂ * x₁ ^ 2 * x₂ ^ 2 := by positivity
        exact Real.exp_le_exp.mpr (by linarith))
      (integrable_exp_quartic hlam₂ lam₁)
      (Filter.Eventually.of_forall fun _ ↦ Real.continuous_exp.comp
        (((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).mul
          continuous_const).sub continuous_const)))

/-- Strict monotonic decay of the 1D marginal on $[R, \infty)$ whenever
$\lambda_1 = 2 R^2 \lambda_2$ with $R > 0$ and $\lambda_2 > 0$. -/
theorem marginal2D_strictAntiOn_Ici_mode {lam₁ lam₂ R : ℝ}
    (hR : 0 < R) (hlam₂ : 0 < lam₂) (hlam₁ : lam₁ = 2 * R ^ 2 * lam₂) :
    StrictAntiOn (marginal2D lam₁ lam₂) (Ici R) := by
  have hlam₁_pos : 0 < lam₁ := by rw [hlam₁]; positivity
  have hmode : √(lam₁ / (2 * lam₂)) = R := by
    rw [show lam₁ / (2 * lam₂) = R ^ 2 by rw [hlam₁]; field_simp [hlam₂.ne'], Real.sqrt_sq hR.le]
  have hanti : StrictAntiOn (radialProfile lam₁ lam₂) (Ici R) := by
    simpa only [hmode] using strictAntiOn_radialProfile_Ici hlam₁_pos hlam₂
  intro a ha b _ hab
  have ha_ge : R ≤ a := ha
  have hZ : 0 < (normConst 2 lam₁ lam₂)⁻¹ := inv_pos.mpr (normConst_pos (by norm_num) hlam₂ lam₁)
  have hrew : ∀ x₁ : ℝ, marginal2D lam₁ lam₂ x₁ =
      (normConst 2 lam₁ lam₂)⁻¹ * ∫ x₂ : ℝ, radialProfile lam₁ lam₂ √(x₁ ^ 2 + x₂ ^ 2) := by
    intro x₁; rw [marginal2D_def, ← integral_const_mul]; congr 1; funext x₂
    rw [annularDensity_def, unnormAnnular_eq_radialProfile,
      show ‖vec2 x₁ x₂‖ = √(x₁ ^ 2 + x₂ ^ 2) by rw [← norm_sq_vec2, Real.sqrt_sq (norm_nonneg _)]]
  have hint_sl : ∀ x₁ : ℝ,
      Integrable (fun x₂ : ℝ ↦ radialProfile lam₁ lam₂ √(x₁ ^ 2 + x₂ ^ 2)) := fun x₁ ↦ by
    refine ((integrable_exp_quartic hlam₂ (lam₁ - 2 * lam₂ * x₁ ^ 2)).const_mul
      (Real.exp (lam₁ * x₁ ^ 2 - lam₂ * x₁ ^ 4))).congr (Filter.Eventually.of_forall fun x₂ ↦ ?_)
    dsimp only; rw [radialProfile_def, ← Real.exp_add]; congr 1
    rw [show √(x₁ ^ 2 + x₂ ^ 2) ^ 4 = (√(x₁ ^ 2 + x₂ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]; ring
  rw [hrew b, hrew a]
  refine mul_lt_mul_of_pos_left ?_ hZ
  have hpt : ∀ x₂ : ℝ,
      radialProfile lam₁ lam₂ √(b ^ 2 + x₂ ^ 2) < radialProfile lam₁ lam₂ √(a ^ 2 + x₂ ^ 2) := by
    intro x₂
    have ha_pos : 0 < a := lt_of_lt_of_le hR ha_ge
    have hra : R ≤ √(a ^ 2 + x₂ ^ 2) := by
      rw [← Real.sqrt_sq hR.le]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x₂])
    have hlt :=
      Real.sqrt_lt_sqrt (by positivity) (show a ^ 2 + x₂ ^ 2 < b ^ 2 + x₂ ^ 2 by nlinarith)
    exact hanti hra (hra.trans hlt.le) hlt
  have hcont_prof : Continuous (radialProfile lam₁ lam₂) := by
    rw [show radialProfile lam₁ lam₂ = fun r ↦ Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)
      from funext (radialProfile_def lam₁ lam₂)]
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul (continuous_id.pow 4)))
  have hcont_sl : ∀ c : ℝ, Continuous (fun x₂ : ℝ ↦ radialProfile lam₁ lam₂ √(c ^ 2 + x₂ ^ 2)) :=
    fun _ ↦ hcont_prof.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
  have hdiff_pos := integral_pos_of_integrable_nonneg_ne_zero
    ((hcont_sl a).sub (hcont_sl b)) ((hint_sl a).sub (hint_sl b))
    (fun x₂ ↦ sub_nonneg.mpr (hpt x₂).le) (sub_pos.mpr (hpt 0)).ne'
  simp only [Pi.sub_apply] at hdiff_pos
  rw [integral_sub (hint_sl a) (hint_sl b)] at hdiff_pos; linarith

private theorem integrable_fig1_shift (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-4 * (x ^ 2 - c) ^ 2)) := by
  refine ((integrable_exp_quartic (lam₂ := 4) (by norm_num) (8 * c)).const_mul
    (Real.exp (-4 * c ^ 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

private theorem integrable_fig1_zero : Integrable (fun x : ℝ ↦ Real.exp (-4 * x ^ 4)) :=
  (integrable_fig1_shift 0).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; congr 1; ring)

private theorem marginal2D_fig1_eq (t : ℝ) :
    marginal2D 8 4 t =
      (normConst 2 8 4)⁻¹ * Real.exp 4 * ∫ x : ℝ, Real.exp (-4 * (x ^ 2 + t ^ 2 - 1) ^ 2) := by
  rw [marginal2D_eq_exp_mul_integral]
  have h1 : Real.exp (8 * t ^ 2 - 4 * t ^ 4) *
      ∫ x : ℝ, Real.exp ((8 - 2 * 4 * t ^ 2) * x ^ 2 - 4 * x ^ 4) =
      Real.exp 4 * ∫ x : ℝ, Real.exp (-4 * (x ^ 2 + t ^ 2 - 1) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext x; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_assoc, h1, ← mul_assoc]

private theorem integral_eq_two_mul_Ioi_of_even {f : ℝ → ℝ}
    (hf : Integrable f) (heven : ∀ x, f (-x) = f x) :
    (∫ x : ℝ, f x) = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf
  rw [compl_Ioi] at hsplit
  have hIic : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ heven x)
  linarith

private theorem fig1_mode_integral_lower :
    (2048 / 3315 : ℝ) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-4 * x ^ 4) := by
  have hsub : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-4 * x ^ 4)) ≤
      ∫ x in Ioi (0 : ℝ), Real.exp (-4 * x ^ 4) :=
    setIntegral_mono_set integrable_fig1_zero.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
  have hpoly_le : (∫ x in Ioc (0 : ℝ) 1, (1 - x ^ 4) ^ 4) ≤
      ∫ x in Ioc (0 : ℝ) 1, Real.exp (-4 * x ^ 4) := by
    refine setIntegral_mono_on
      (((continuous_const.sub (continuous_id.pow 4)).pow 4).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) integrable_fig1_zero.integrableOn measurableSet_Ioc fun x hx ↦ ?_
    have h1 : 0 ≤ 1 - x ^ 4 := by linarith [pow_le_pow_left₀ hx.1.le hx.2 4]
    have h2 : 1 - x ^ 4 ≤ Real.exp (-x ^ 4) := by linarith [Real.add_one_le_exp (-x ^ 4)]
    calc (1 - x ^ 4) ^ 4 ≤ (Real.exp (-x ^ 4)) ^ 4 := pow_le_pow_left₀ h1 h2 4
      _ = Real.exp (-4 * x ^ 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpoly_val : (∫ x in Ioc (0 : ℝ) 1, (1 - x ^ 4) ^ 4) = 2048 / 3315 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun x ↦
      x - 4 / 5 * x ^ 5 + 6 / 9 * x ^ 9 - 4 / 13 * x ^ 13 + 1 / 17 * x ^ 17
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x ^ 4) ^ 4) x := fun x _ ↦ by
      convert ((((hasDerivAt_id x).sub ((hasDerivAt_pow 5 x).const_mul (4 / 5))).add
        ((hasDerivAt_pow 9 x).const_mul (6 / 9))).sub
          ((hasDerivAt_pow 13 x).const_mul (4 / 13))).add
            ((hasDerivAt_pow 17 x).const_mul (1 / 17)) using 1
      · funext t; simp [F]
      · norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub (continuous_id.pow 4)).pow 4).intervalIntegrable _ _)]
    norm_num [F]
  linarith

private theorem fig1_origin_integral_upper :
    (∫ x in Ioi (0 : ℝ), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) < 2048 / 3315 := by
  have hint := integrable_fig1_shift 1
  have hsum : (∫ x in Ioi (0 : ℝ), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) =
      (∫ x in Ioc (0 : ℝ) (1 / 2), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) +
      (∫ x in Ioc (1 / 2 : ℝ) 1, Real.exp (-4 * (x ^ 2 - 1) ^ 2)) +
      (∫ x in Ioi (1 : ℝ), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) := by
    rw [(Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      (Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 1)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      add_assoc]
  have hp1 : (∫ x in Ioc (0 : ℝ) (1 / 2), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤ 16 / 185 := by
    have hexp_bd : Real.exp (-(9 / 4 : ℝ)) ≤ 32 / 185 := by
      have ht := Real.sum_le_exp_of_nonneg (x := (9 / 4 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 185 / 32)
        (show (185 / 32 : ℝ) ≤ Real.exp (9 / 4) by norm_num at ht ⊢; linarith)
      norm_num at hinv ⊢; exact hinv
    have hle : (∫ x in Ioc (0 : ℝ) (1 / 2), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤
        ∫ _x in Ioc (0 : ℝ) (1 / 2), (32 / 185 : ℝ) := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp))
        measurableSet_Ioc fun x hx ↦ (Real.exp_le_exp.mpr ?_).trans hexp_bd
      have : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      nlinarith
    rw [setIntegral_const, smul_eq_mul,
      show (volume : Measure ℝ).real (Ioc (0 : ℝ) (1 / 2)) = 1 / 2 by
        rw [Measure.real, Real.volume_Ioc]; norm_num] at hle; linarith
  have hp2 : (∫ x in Ioc (1 / 2 : ℝ) 1, Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤ √Real.pi / 6 := by
    have hg9 := (integrable_exp_neg_mul_sq (b := (9 : ℝ)) (by norm_num)).comp_sub_left 1
    have h1 : (∫ x in Ioc (1 / 2 : ℝ) 1, Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤
        ∫ x in Ioc (1 / 2 : ℝ) 1, Real.exp (-9 * (1 - x) ^ 2) :=
      setIntegral_mono_on hint.integrableOn hg9.integrableOn measurableSet_Ioc fun x hx ↦
        Real.exp_le_exp.mpr (by
          have : 4 * (x ^ 2 - 1) ^ 2 - 9 * (1 - x) ^ 2 = (1 - x) ^ 2 * (4 * (x + 1) ^ 2 - 9) := by
            ring
          have : 0 ≤ 4 * (x + 1) ^ 2 - 9 := by nlinarith [hx.1]
          nlinarith [sq_nonneg (1 - x)])
    have h2 : (∫ x in Ioc (1 / 2 : ℝ) 1, Real.exp (-9 * (1 - x) ^ 2)) ≤
        ∫ x in Iic (1 : ℝ), Real.exp (-9 * (1 - x) ^ 2) :=
      setIntegral_mono_set hg9.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ hx ↦ hx.2)
    have h3 : (∫ x in Iic (1 : ℝ), Real.exp (-9 * (1 - x) ^ 2)) = √Real.pi / 6 := by
      have hsub := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        1).setIntegral_preimage_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
        (fun u : ℝ ↦ Real.exp (-9 * u ^ 2)) (Ioi 0)
      rw [show (fun x : ℝ ↦ 1 - x) ⁻¹' Ioi 0 = Iio 1 by ext x; simp] at hsub
      rw [integral_Iic_eq_integral_Iio, hsub, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le,
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    linarith
  have hp3 : (∫ x in Ioi (1 : ℝ), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤ √Real.pi / 8 := by
    have hg16 := (integrable_exp_neg_mul_sq (b := (16 : ℝ)) (by norm_num)).comp_sub_right 1
    have h1 : (∫ x in Ioi (1 : ℝ), Real.exp (-4 * (x ^ 2 - 1) ^ 2)) ≤
        ∫ x in Ioi (1 : ℝ), Real.exp (-16 * (x - 1) ^ 2) :=
      setIntegral_mono_on hint.integrableOn hg16.integrableOn measurableSet_Ioi fun x hx ↦
        Real.exp_le_exp.mpr (by
          have hx1 : (1 : ℝ) < x := hx
          have : 4 * (x ^ 2 - 1) ^ 2 - 16 * (x - 1) ^ 2 = 4 * (x - 1) ^ 2 * ((x + 1) ^ 2 - 4) := by
            ring
          nlinarith [sq_nonneg (x - 1)])
    have h2 : (∫ x in Ioi (1 : ℝ), Real.exp (-16 * (x - 1) ^ 2)) = √Real.pi / 8 := by
      have hsub := (measurePreserving_add_right (volume : Measure ℝ)
        (-1 : ℝ)).setIntegral_preimage_emb (MeasurableEquiv.addRight (-1 : ℝ)).measurableEmbedding
        (fun u : ℝ ↦ Real.exp (-16 * u ^ 2)) (Ioi 0)
      rw [show (fun x : ℝ ↦ x + (-1)) ⁻¹' Ioi 0 = Ioi 1 by
        ext x; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith] at hsub
      simp only [← sub_eq_add_neg] at hsub
      rw [hsub, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    linarith
  have hsqrt_pi : √Real.pi < 178 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
  linarith

/-- For the Figure 1 parameters ($R = 1, \alpha = 8$, i.e. $\lambda_1 = 8, \lambda_2 = 4$), the
1D marginal density is strictly lower at the origin than at $x_1 = 1$: $p(0) < p(1)$. -/
theorem marginal2D_fig1_lt_at_mode : marginal2D 8 4 0 < marginal2D 8 4 1 := by
  have hZ : 0 < (normConst 2 8 4)⁻¹ := inv_pos.mpr (normConst_pos (by norm_num) (by norm_num) 8)
  rw [marginal2D_fig1_eq 0, marginal2D_fig1_eq 1]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hZ (Real.exp_pos 4))
  rw [show (∫ x : ℝ, Real.exp (-4 * (x ^ 2 + (0 : ℝ) ^ 2 - 1) ^ 2)) =
        ∫ x : ℝ, Real.exp (-4 * (x ^ 2 - 1) ^ 2) by congr 1; funext x; congr 1; ring,
      show (∫ x : ℝ, Real.exp (-4 * (x ^ 2 + (1 : ℝ) ^ 2 - 1) ^ 2)) =
        ∫ x : ℝ, Real.exp (-4 * x ^ 4) by congr 1; funext x; congr 1; ring,
      integral_eq_two_mul_Ioi_of_even (integrable_fig1_shift 1) (fun x ↦ by ring_nf),
      integral_eq_two_mul_Ioi_of_even integrable_fig1_zero (fun x ↦ by ring_nf)]
  linarith [fig1_origin_integral_upper, fig1_mode_integral_lower]

private theorem exists_fig1_lt_inside :
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, marginal2D 8 4 1 < marginal2D 8 4 x₀ := by
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-4 * x ^ 4)) :=
    (integrable_pow_mul_exp_quartic (lam₂ := 4) (by norm_num) 0 2).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [sq_abs])
  set I₀ : ℝ := ∫ x : ℝ, Real.exp (-4 * x ^ 4)
  set I₂ : ℝ := ∫ x : ℝ, x ^ 2 * Real.exp (-4 * x ^ 4)
  have hI₀ : 0 < I₀ := integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 4)))
    integrable_fig1_zero (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos (-4 * (0 : ℝ) ^ 4)).ne'
  have hI₂ : 0 < I₂ := integral_pos_of_integrable_nonneg_ne_zero
    ((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.pow 4)))) hint2 (fun x ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)
    (show (1 : ℝ) ^ 2 * Real.exp (-4 * 1 ^ 4) ≠ 0 by positivity)
  set δ : ℝ := min (1 / 2) (I₂ / I₀)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hI₂ hI₀)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * I₀ ≤ I₂ := (le_div_iff₀ hI₀).mp (min_le_right _ _)
  set x₀ : ℝ := √(1 - δ)
  refine ⟨x₀, ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩, ?_⟩
  have hx₀_sq : x₀ ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  rw [marginal2D_fig1_eq 1, marginal2D_fig1_eq x₀]
  refine mul_lt_mul_of_pos_left ?_
    (mul_pos (inv_pos.mpr (normConst_pos (by norm_num) (by norm_num) 8)) (Real.exp_pos 4))
  rw [show (∫ x : ℝ, Real.exp (-4 * (x ^ 2 + (1 : ℝ) ^ 2 - 1) ^ 2)) = I₀ by
        congr 1; funext x; congr 1; ring,
      show (∫ x : ℝ, Real.exp (-4 * (x ^ 2 + x₀ ^ 2 - 1) ^ 2)) =
        ∫ x : ℝ, Real.exp (-4 * (x ^ 2 - δ) ^ 2) by
        congr 1; funext x; rw [hx₀_sq]; congr 1; ring]
  have hmono := integral_mono
    (((hint2.const_mul 2).sub (integrable_fig1_zero.const_mul δ)).const_mul (4 * δ))
    ((integrable_fig1_shift δ).sub integrable_fig1_zero) fun x ↦ by
      simp only [Pi.sub_apply]
      have hmul : (4 * δ * (2 * x ^ 2 - δ)) * Real.exp (-4 * x ^ 4) ≤
          (Real.exp (4 * δ * (2 * x ^ 2 - δ)) - 1) * Real.exp (-4 * x ^ 4) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 * δ * (2 * x ^ 2 - δ))])
          (Real.exp_pos _).le
      have hexp : Real.exp (4 * δ * (2 * x ^ 2 - δ)) * Real.exp (-4 * x ^ 4) =
          Real.exp (-4 * (x ^ 2 - δ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      linarith
  simp only [Pi.sub_apply] at hmono
  rw [integral_const_mul, integral_sub (hint2.const_mul 2) (integrable_fig1_zero.const_mul δ),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_fig1_shift δ) integrable_fig1_zero] at hmono
  nlinarith

/-- Bimodality of the Figure 1 marginal ($R = 1, \alpha = 8$, i.e. $\lambda_1 = 8, \lambda_2 = 4$):
there exist symmetric global maximizers $\pm x_1$ with $x_1 \in (0, 1)$ strictly inside $\pm R$,
and $p(0) < p(x_1)$. -/
theorem marginal2D_fig1_bimodal :
    ∃ x₁ ∈ Ioo (0 : ℝ) 1,
      (∀ x : ℝ, marginal2D 8 4 x ≤ marginal2D 8 4 x₁) ∧
      marginal2D 8 4 (-x₁) = marginal2D 8 4 x₁ ∧
      marginal2D 8 4 0 < marginal2D 8 4 x₁ := by
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_marginal2D 8 (lam₂ := 4) (by norm_num)).continuousOn
  have hanti := marginal2D_strictAntiOn_Ici_mode (R := 1) (lam₁ := 8) (lam₂ := 4)
    zero_lt_one (by norm_num) (by norm_num)
  have hmax_nn : ∀ x : ℝ, 0 ≤ x → marginal2D 8 4 x ≤ marginal2D 8 4 x₁ := fun x hx ↦
    (le_total x 1).elim (fun h ↦ hx₁_max ⟨hx, h⟩)
      (fun h ↦ (hanti.antitoneOn le_rfl h h).trans (hx₁_max ⟨zero_le_one, le_rfl⟩))
  have h0_lt : marginal2D 8 4 0 < marginal2D 8 4 x₁ :=
    lt_of_lt_of_le marginal2D_fig1_lt_at_mode (hx₁_max ⟨zero_le_one, le_rfl⟩)
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := exists_fig1_lt_inside
  refine ⟨x₁, ⟨lt_of_le_of_ne hx₁_mem.1 (by rintro rfl; exact lt_irrefl _ h0_lt),
    lt_of_le_of_ne hx₁_mem.2 fun h1 ↦ by
      subst h1; linarith [show marginal2D 8 4 x₀ ≤ marginal2D 8 4 1 from
        hx₁_max ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩]⟩,
    fun x ↦ (le_total 0 x).elim (hmax_nn x)
      (fun hx ↦ by rw [← marginal2D_even]; exact hmax_nn (-x) (by linarith)),
    marginal2D_even 8 4 x₁, h0_lt⟩

/-- Joint non-vacuity witness for Figure 1 ($D = 2, R = 1, \alpha = 8$, i.e. $\lambda_1 = 8,
\lambda_2 = 4$): normalizable, unit integral, annular with radial mode $1$, and normalized bimodal
1D marginal with symmetric global peaks strictly inside $(-1, 1)$. -/
theorem fig1_joint_nonvacuity :
    annularDensityAlphaR 2 8 1 = annularDensity 2 8 4 ∧
      Integrable (annularDensityAlphaR 2 8 1) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), annularDensityAlphaR 2 8 1 x) = 1 ∧
      IsAnnularRadialProfile (radialProfile 8 4) ∧
      StrictMonoOn (radialProfile 8 4) (Icc 0 1) ∧
      StrictAntiOn (radialProfile 8 4) (Ici 1) ∧
      (∫ x₁ : ℝ, marginal2D 8 4 x₁) = 1 ∧
      ∃ x₁ ∈ Ioo (0 : ℝ) 1,
        (∀ x : ℝ, marginal2D 8 4 x ≤ marginal2D 8 4 x₁) ∧
        marginal2D 8 4 (-x₁) = marginal2D 8 4 x₁ ∧
        marginal2D 8 4 0 < marginal2D 8 4 x₁ := by
  have heq : annularDensityAlphaR 2 8 1 = annularDensity 2 8 4 :=
    funext fun x ↦ by rw [annularDensityAlphaR_def]; norm_num
  have hmode : √((8 : ℝ) / (2 * 4)) = 1 := by norm_num
  have hmono : StrictMonoOn (radialProfile 8 4) (Icc 0 1) := by
    simpa only [hmode] using
      strictMonoOn_radialProfile_Icc (lam₁ := 8) (lam₂ := 4) (by norm_num) (by norm_num)
  have hanti : StrictAntiOn (radialProfile 8 4) (Ici 1) := by
    simpa only [hmode] using
      strictAntiOn_radialProfile_Ici (lam₁ := 8) (lam₂ := 4) (by norm_num) (by norm_num)
  exact ⟨heq, heq ▸ integrable_annularDensity (by norm_num) (by norm_num) 8,
    heq ▸ integral_annularDensity_eq_one (by norm_num) (by norm_num) 8,
    isAnnularRadialProfile_radialProfile (by norm_num) (by norm_num),
    hmono, hanti, integral_marginal2D_eq_one 8 (by norm_num), marginal2D_fig1_bimodal⟩

end Papers.arxiv_2210_04221
