module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.AsymptoticIdentities
public import Papers.arxiv_2208_07996.ScalingTaylor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Asymptotic Moment Contractions, Cauchy–Schwarz Bounds, and Centered i.i.d. Identities

This module formalizes centered gradient-quadratic moment identities, contracted third-order
derivative and moment scalars, sharpened variance-subtracted Cauchy–Schwarz bounds, boundary
degeneracy vanishing identities when $\sigma_1 = 0$ or $\sigma_2 = 0$, and exact product
expectation identities for centered i.i.d. sums under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.centeredInnerQuadFormIntegral`,
  `Papers.arxiv_2208_07996.centeredInnerQuadFormIntegral_hessian_eq_sigma3`,
  `Papers.arxiv_2208_07996.centeredInnerQuadFormIntegral_scalingMatrixA_eq`,
  `Papers.arxiv_2208_07996.contractedThirdScalar`,
  `Papers.arxiv_2208_07996.contractedThirdScalar_thirdDerivTensor_eq_sigma4`,
  `Papers.arxiv_2208_07996.contractedThirdScalar_scalingTensorB_eq`:
  centered gradient-quadratic third-moment integrals, $\sigma_3 / \sigma'_3$ identities, and
  contracted rank-3 tensor scalars.
- `Papers.arxiv_2208_07996.sigma2_nonneg`,
  `Papers.arxiv_2208_07996.trace_moment2Matrix_scalingMatrixA`,
  `Papers.arxiv_2208_07996.abs_centered_inner_quadForm_integral_le_sub`,
  `Papers.arxiv_2208_07996.sigma_zero_of_sigma1_eq_zero`,
  `Papers.arxiv_2208_07996.sigma_zero_of_sigma2_eq_zero`:
  positivity, trace expansion, sharpened Cauchy–Schwarz bound, and boundary vanishing identities.
- `Papers.arxiv_2208_07996.integrable_sampleLaw_of_sum_norm_pow`,
  `Papers.arxiv_2208_07996.integral_sampleLaw_eval_fn`,
  `Papers.arxiv_2208_07996.integral_sampleLaw_eval_mul_ne`,
  `Papers.arxiv_2208_07996.sum_pair_sampleLaw_integral_eq`,
  `Papers.arxiv_2208_07996.integral_sampleAvg_coord_mul_sum_eval`:
  integrability criteria and exact marginal/pair-sum/sample-average product expectation formulas.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{sssec:cbar2_shift}`,
  `\label{eqn:J_est_J2}` (§6.2): `centeredInnerQuadFormIntegral`,
  `centeredInnerQuadFormIntegral_hessian_eq_sigma3`, `contractedThirdScalar`,
  `contractedThirdScalar_thirdDerivTensor_eq_sigma4`, `sigma2_nonneg`,
  `abs_centered_inner_quadForm_integral_le_sub`, `sigma_zero_of_sigma1_eq_zero`,
  `sigma_zero_of_sigma2_eq_zero`, `sum_pair_sampleLaw_integral_eq`,
  `integral_sampleAvg_coord_mul_sum_eval`.
- `\label{eqn:est_cbar2}`,
  `\label{eqn:cbar_Fdiff_term3}` (§7.2.5–§7.2.7): `centeredInnerQuadFormIntegral_scalingMatrixA_eq`,
  `contractedThirdScalar_scalingTensorB_eq`, `trace_moment2Matrix_scalingMatrixA`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Centered Third-Moment and Contracted Tensor Scalars -/

/-- Population expectation $\mathbb{E}_\mu[\langle \mathbf{g}, \mathbf{z} - \mathbf{x}^* \rangle
\|\mathbf{z} - \mathbf{x}^*\|_A^2]$ coupling a linear form and a quadratic form on the centered
variable $\mathbf{z} - \mathbf{x}^*$. -/
noncomputable def centeredInnerQuadFormIntegral {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ z, ⟪g, z - xStar μ⟫_ℝ * quadForm A (z - xStar μ) ∂μ

/-- Defining formula for `centeredInnerQuadFormIntegral`. -/
lemma centeredInnerQuadFormIntegral_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    centeredInnerQuadFormIntegral μ g A =
      ∫ z, ⟪g, z - xStar μ⟫_ℝ * quadForm A (z - xStar μ) ∂μ := by rfl

/-- Contracted scalar $\sum_{e,a,b,c} g^e (M_2)^{ec} T_{abc} (M_2)^{ab}$ pairing a vector
$\mathbf{g}$ and a rank-3 tensor $T$ through two copies of the second centered moment matrix
$M_2$. -/
noncomputable def contractedThirdScalar {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    (T : Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    g e * moment2Matrix μ e c * T a b c * moment2Matrix μ a b

/-- Defining formula for `contractedThirdScalar`. -/
lemma contractedThirdScalar_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    (T : Fin d → Fin d → Fin d → ℝ) :
    contractedThirdScalar μ g T =
      ∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        g e * moment2Matrix μ e c * T a b c * moment2Matrix μ a b := by rfl

private lemma sum4_swap_234 {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    (∑ e : α, ∑ a : α, ∑ b : α, ∑ c : α, f e a b c) =
      ∑ e : α, ∑ c : α, ∑ a : α, ∑ b : α, f e a b c := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (∑ a : α, ∑ b : α, ∑ c : α, f e a b c) = ∑ a : α, ∑ c : α, ∑ b : α, f e a b c from
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

/-- Under `HasBoundedFourthDeriv F`, contracting `thirdDerivTensor F (xStar μ)` with
`gradVec F (xStar μ)` via `contractedThirdScalar` yields `sigma4 F μ`. -/
theorem contractedThirdScalar_thirdDerivTensor_eq_sigma4 {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    contractedThirdScalar μ (gradVec F (xStar μ)) (thirdDerivTensor F (xStar μ)) =
      sigma4 F μ := by
  rw [contractedThirdScalar_def, sum4_swap_234, sigma4_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [thirdDerivTensor_symm_13 hF (xStar μ) c e b, thirdDerivTensor_symm_23 hF (xStar μ) b e c]

/-- Under `HasBoundedFourthDeriv F` and $F(\mathbf{x}^*) \ne 0$, contracting
`scalingTensorB F (xStar μ)` with `gradVec F (xStar μ)` via `contractedThirdScalar` expands to
$\sigma_4 + \frac{4 \sigma_{12}}{F(\mathbf{x}^*)} - \frac{2 \sigma_1^2}{F(\mathbf{x}^*)^2}$. -/
theorem contractedThirdScalar_scalingTensorB_eq {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hF_ne : F (xStar μ) ≠ 0) :
    contractedThirdScalar μ (gradVec F (xStar μ)) (scalingTensorB F (xStar μ)) =
      sigma4 F μ + 4 * sigma12 F μ / F (xStar μ) -
        2 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 := by
  let g := gradVec F (xStar μ)
  let H := hessianMatrix F (xStar μ)
  let M := moment2Matrix μ
  let Fx := F (xStar μ)
  have h12_a : (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      g e * M e c * (H a c * g b) * M a b) = sigma12 F μ := by
    rw [sum4_swap_234, sigma12_def]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hH := hessianMatrix_symm hF (xStar μ) a c; dsimp [g, H, M]; rw [hH]; ring
  have h12_b : (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      g e * M e c * (g a * H b c) * M a b) = sigma12 F μ := by
    rw [sum4_swap_234, sigma12_def]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hH := hessianMatrix_symm hF (xStar μ) b c
    have hM := moment2Matrix_symm μ a b; dsimp [g, H, M]; rw [hH, hM]; ring
  have h1_sq : (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      g e * M e c * (g a * g b * g c) * M a b) = (sigma1 F μ) ^ 2 := by
    rw [sum4_swap_234, sigma1_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by dsimp [g, M]; ring
  have hsplit : contractedThirdScalar μ g (scalingTensorB F (xStar μ)) =
      contractedThirdScalar μ g (thirdDerivTensor F (xStar μ)) +
        (2 * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            g e * M e c * (H a c * g b) * M a b) +
          2 * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            g e * M e c * (g a * H b c) * M a b)) / Fx -
        2 * (∑ e : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          g e * M e c * (g a * g b * g c) * M a b) / Fx ^ 2 := by
    rw [contractedThirdScalar_def, contractedThirdScalar_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp [g, H, M, Fx]; rw [scalingTensorB_apply]; field_simp [hF_ne]
  rw [hsplit, contractedThirdScalar_thirdDerivTensor_eq_sigma4 hF μ, h12_a, h12_b, h1_sq]
  dsimp [Fx]; ring

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

private lemma integrable_mu_of_le_norm_pow {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : Continuous ϕ) {C : ℝ}
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d), |ϕ z| ≤ C * ‖z - xStar μ‖ ^ k) :
    Integrable ϕ μ := by
  refine ((hμ.integrable_norm_sub_xStar_pow hk).const_mul C).mono' hϕ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]; exact hbound z

private lemma centeredInnerQuadFormIntegral_eq_sum3 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    centeredInnerQuadFormIntegral μ g A =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, g a * A b c * moment3Tensor μ a b c := by
  have hint3 : ∀ a b c : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z a - xStar μ a) * (z b - xStar μ b) * (z c - xStar μ c)) μ := fun a b c ↦ by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 3 ≤ 8) (by fun_prop) (C := 1) fun z ↦ ?_
    rw [one_mul, abs_mul, abs_mul]
    have hab := mul_le_mul (abs_coord_le_norm (z - xStar μ) a)
      (abs_coord_le_norm (z - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
    exact (mul_le_mul hab (abs_coord_le_norm (z - xStar μ) c)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ⟪g, z - xStar μ⟫_ℝ * quadForm A (z - xStar μ)) =
      fun z ↦ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (g a * A b c) * ((z a - xStar μ a) * (z b - xStar μ b) * (z c - xStar μ c)) := by
    funext z
    have hin : ⟪g, z - xStar μ⟫_ℝ = ∑ a : Fin d, g a * (z a - xStar μ a) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
    have hq : quadForm A (z - xStar μ) =
        ∑ b : Fin d, ∑ c : Fin d, A b c * ((z b - xStar μ b) * (z c - xStar μ c)) := by
      rw [quadForm_def]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [PiLp.sub_apply]; ring
    rw [hin, hq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [centeredInnerQuadFormIntegral_def, hrew,
    integral_finsetSum Finset.univ (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ (hint3 a b c).const_mul (g a * A b c))]
  simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      (hint3 _ b c).const_mul _),
    integral_finsetSum Finset.univ (fun c _ ↦ (hint3 _ _ c).const_mul _),
    integral_const_mul, ← moment3Tensor_apply]

/-- Under `HasFiniteMomentsUpTo8 μ`, the centered gradient-Hessian expectation
`centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (hessianMatrix F (xStar μ))` equals
`sigma3 F μ`. -/
theorem centeredInnerQuadFormIntegral_hessian_eq_sigma3 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (hessianMatrix F (xStar μ)) =
      sigma3 F μ := by
  rw [centeredInnerQuadFormIntegral_eq_sum3 μ hμ, sigma3_def]

/-- Under `HasFiniteMomentsUpTo8 μ`, the centered gradient-`scalingMatrixA` expectation
`centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (scalingMatrixA F (xStar μ))` expands to
$\sigma_3 + \frac{2 \sigma'_3}{F(\mathbf{x}^*)}$. -/
theorem centeredInnerQuadFormIntegral_scalingMatrixA_eq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (scalingMatrixA F (xStar μ)) =
      sigma3 F μ + 2 * sigma3Prime F μ / F (xStar μ) := by
  rw [centeredInnerQuadFormIntegral_eq_sum3 μ hμ, sigma3_def, sigma3Prime_def]
  simp_rw [scalingMatrixA_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-! ### Section 2: Positivity, Trace, Sharpened Cauchy–Schwarz, and Boundary Degeneracy -/

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν := hf.add hg

private lemma integrable_sub_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x - g x) ν := hf.sub hg

private lemma integrable_sub_xStar_mul {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a b : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z a - xStar μ a) * (z b - xStar μ b)) μ := by
  refine integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8) (by fun_prop) (C := 1) fun z ↦ ?_
  rw [one_mul, abs_mul, sq]
  exact mul_le_mul (abs_coord_le_norm (z - xStar μ) a) (abs_coord_le_norm (z - xStar μ) b)
    (abs_nonneg _) (norm_nonneg _)

private lemma integral_sub_xStar_coord {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a : Fin d) :
    ∫ z, (z a - xStar μ a) ∂μ = 0 := by
  have hint_a : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) μ :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hμ.integrable_id
  rw [integral_sub hint_a (integrable_const _), integral_const, probReal_univ, one_smul,
    ← xStar_apply μ hμ.integrable_id a, sub_self]

private lemma sq_le_of_forall_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := h (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at hq
      have h2ne : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [h2ne]; ring
      linarith
    rw [hb0, hc0]; norm_num
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hq := mul_nonneg (h (-b / c)) hc_pos.le
    have hsimp : (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
      field_simp [hc0]; ring
    linarith

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hUV : Integrable (fun z ↦ U z * V z) ν)
    (hU2 : Integrable (fun z ↦ (U z) ^ 2) ν) (hV2 : Integrable (fun z ↦ (V z) ^ 2) ν) :
    (∫ z, U z * V z ∂ν) ^ 2 ≤ (∫ z, (U z) ^ 2 ∂ν) * (∫ z, (V z) ^ 2 ∂ν) := by
  refine sq_le_of_forall_quad_nonneg (integral_nonneg fun z ↦ sq_nonneg (V z)) fun t ↦ ?_
  have h1 : Integrable (fun z ↦ 2 * t * (U z * V z)) ν := hUV.const_mul (2 * t)
  have h2 : Integrable (fun z ↦ t ^ 2 * (V z) ^ 2) ν := hV2.const_mul (t ^ 2)
  have h0 : 0 ≤ ∫ z, (U z + t * V z) ^ 2 ∂ν := integral_nonneg fun z ↦ sq_nonneg _
  have hexp : (fun z ↦ (U z + t * V z) ^ 2) =
      fun z ↦ ((U z) ^ 2 + 2 * t * (U z * V z)) + t ^ 2 * (V z) ^ 2 := by funext z; ring
  rw [hexp, integral_add (integrable_add_fn hU2 h1) h2, integral_add hU2 h1,
    integral_const_mul, integral_const_mul] at h0
  exact h0

private lemma integral_inner_sub_xStar_eq_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪g, z - xStar μ⟫_ℝ ∂μ = 0 := by
  have hint : ∀ a : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ g a * (z a - xStar μ a)) μ := fun a ↦ by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 1 ≤ 8) (by fun_prop) (C := |g a|) fun z ↦ ?_
    rw [abs_mul, pow_one]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (z - xStar μ) a) (abs_nonneg _)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z - xStar μ⟫_ℝ) =
      fun z ↦ ∑ a : Fin d, g a * (z a - xStar μ a) := by
    funext z; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [PiLp.sub_apply, mul_comm]
  rw [hrew, integral_finsetSum Finset.univ (fun a _ ↦ hint a)]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_const_mul, integral_sub_xStar_coord μ hμ a, mul_zero]

private lemma integral_inner_sub_xStar_sq_eq_quadForm {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪g, z - xStar μ⟫_ℝ ^ 2 ∂μ = quadForm (moment2Matrix μ) g := by
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z - xStar μ⟫_ℝ ^ 2) =
      fun z ↦ ∑ a : Fin d, ∑ b : Fin d,
        (g a * g b) * ((z a - xStar μ a) * (z b - xStar μ b)) := by
    funext z
    have hin : ⟪g, z - xStar μ⟫_ℝ = ∑ a : Fin d, g a * (z a - xStar μ a) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [PiLp.sub_apply, mul_comm]
    rw [hin, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    (integrable_sub_xStar_mul hμ a b).const_mul (g a * g b))]
  simp_rw [integral_finsetSum Finset.univ
      (fun b _ ↦ (integrable_sub_xStar_mul hμ _ b).const_mul _),
    integral_const_mul, ← moment2Matrix_apply, quadForm_def]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma integral_quadForm_sub_xStar_sq_eq_moment4 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ z, (quadForm A (z - xStar μ)) ^ 2 ∂μ =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        A a b * A c e * moment4Tensor μ a b c e := by
  have hint4 : ∀ a b c e : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z a - xStar μ a) * (z b - xStar μ b) *
          (z c - xStar μ c) * (z e - xStar μ e)) μ := fun a b c e ↦ by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 4 ≤ 8) (by fun_prop) (C := 1) fun z ↦ ?_
    rw [one_mul, abs_mul, abs_mul, abs_mul]
    have hab := mul_le_mul (abs_coord_le_norm (z - xStar μ) a)
      (abs_coord_le_norm (z - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
    have habc := mul_le_mul hab (abs_coord_le_norm (z - xStar μ) c) (abs_nonneg _) (by positivity)
    exact (mul_le_mul habc (abs_coord_le_norm (z - xStar μ) e)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ (quadForm A (z - xStar μ)) ^ 2) =
      fun z ↦ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (A a b * A c e) * ((z a - xStar μ a) * (z b - xStar μ b) *
          (z c - xStar μ c) * (z e - xStar μ e)) := by
    funext z; rw [quadForm_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by simp only [PiLp.sub_apply]; ring
  rw [hrew, integral_finsetSum Finset.univ (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum Finset.univ fun e _ ↦
      (hint4 a b c e).const_mul (A a b * A c e))]
  simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      integrable_finsetSum Finset.univ fun e _ ↦ (hint4 _ b c e).const_mul _),
    integral_finsetSum Finset.univ (fun c _ ↦ integrable_finsetSum Finset.univ fun e _ ↦
      (hint4 _ _ c e).const_mul _),
    integral_finsetSum Finset.univ (fun e _ ↦ (hint4 _ _ _ e).const_mul _),
    integral_const_mul, ← moment4Tensor_apply]

/-- Nonnegativity of $\sigma_2 = \mathrm{Tr}(M_2 \nabla^2 F(\mathbf{x}^*))$ for a probability
distribution $\mu$ satisfying `HasFiniteMomentsUpTo8` and $F$ satisfying
`IsConvexWithBoundedFourthDeriv`. -/
theorem sigma2_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsConvexWithBoundedFourthDeriv F) :
    0 ≤ sigma2 F μ := by
  rw [sigma2_eq_trace, ← integral_quadForm_sub_xStar_eq_trace μ hμ (hessianMatrix F (xStar μ))]
  exact integral_nonneg fun z ↦ quadForm_hessianMatrix_nonneg hF (xStar μ) (z - xStar μ)

/-- Trace expansion
$\mathrm{Tr}(M_2 A(\mathbf{x}^*)) = \sigma_2 + \frac{2 \sigma_1}{F(\mathbf{x}^*)}$
for the auxiliary scaling matrix $A(\mathbf{x}^*)$. -/
theorem trace_moment2Matrix_scalingMatrixA {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix.trace (moment2Matrix μ * scalingMatrixA F (xStar μ)) =
      sigma2 F μ + 2 * sigma1 F μ / F (xStar μ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, scalingMatrixA_apply,
    sigma2_def, sigma1_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [moment2Matrix_symm μ b a, mul_comm]
  · rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [moment2Matrix_symm μ a b]; ring

/-- Variance-subtracted Cauchy–Schwarz bound for `centeredInnerQuadFormIntegral`:
$\mathrm{Tr}(M_2 A)^2 \le \sum_{a,b,c,e} A_{ab} A_{ce} (M_4)^{abce}$ and
$|\mathbb{E}_\mu[\langle \mathbf{g}, \mathbf{z} - \mathbf{x}^* \rangle
\|\mathbf{z} - \mathbf{x}^*\|_A^2]| \le
\sqrt{\|\mathbf{g}\|_{M_2}^2 (\sum_{a,b,c,e} A_{ab} A_{ce} (M_4)^{abce} -
\mathrm{Tr}(M_2 A)^2)}$. -/
theorem abs_centered_inner_quadForm_integral_le_sub {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (g : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.trace (moment2Matrix μ * A)) ^ 2 ≤
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          A a b * A c e * moment4Tensor μ a b c e) ∧
      |centeredInnerQuadFormIntegral μ g A| ≤
        Real.sqrt (quadForm (moment2Matrix μ) g *
          ((∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            A a b * A c e * moment4Tensor μ a b c e) -
            (Matrix.trace (moment2Matrix μ * A)) ^ 2)) := by
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪g, z - xStar μ⟫_ℝ
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ quadForm A (z - xStar μ)
  let mV : ℝ := Matrix.trace (moment2Matrix μ * A)
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ V z - mV
  let S₄ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
    A a b * A c e * moment4Tensor μ a b c e
  have hU_cont : Continuous U := continuous_const.inner (continuous_id.sub continuous_const)
  have hV_cont : Continuous V := (continuous_quadForm A).comp (continuous_id.sub continuous_const)
  have hU_int : Integrable U μ := by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 1 ≤ 8) hU_cont (C := ‖g‖) fun z ↦ ?_
    rw [pow_one]; exact abs_real_inner_le_norm g (z - xStar μ)
  have hU2_int : Integrable (fun z ↦ (U z) ^ 2) μ := by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8) (hU_cont.pow 2)
      (C := ‖g‖ ^ 2) fun z ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g (z - xStar μ)) 2
  let CA : ℝ := ∑ a : Fin d, ∑ b : Fin d, |A a b|
  have hV_int : Integrable V μ :=
    integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8) hV_cont (C := CA) fun z ↦
      abs_quadForm_le_sum_abs_mul_norm_sq A (z - xStar μ)
  have hV2_int : Integrable (fun z ↦ (V z) ^ 2) μ := by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 4 ≤ 8) (hV_cont.pow 2)
      (C := CA ^ 2) fun z ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (abs_quadForm_le_sum_abs_mul_norm_sq A (z - xStar μ)) 2).trans_eq (by ring)
  have hUV_int : Integrable (fun z ↦ U z * V z) μ := by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 3 ≤ 8) (hU_cont.mul hV_cont)
      (C := ‖g‖ * CA) fun z ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm g (z - xStar μ))
      (abs_quadForm_le_sum_abs_mul_norm_sq A (z - xStar μ))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hV2_sub : Integrable (fun z ↦ (V z) ^ 2 - 2 * mV * V z) μ :=
    integrable_sub_fn hV2_int (hV_int.const_mul (2 * mV))
  have hUW_int : Integrable (fun z ↦ U z * W z) μ := by
    have heq : (fun z ↦ U z * W z) = fun z ↦ U z * V z - mV * U z := by funext z; dsimp [W]; ring
    rw [heq]; exact integrable_sub_fn hUV_int (hU_int.const_mul mV)
  have hW2_int : Integrable (fun z ↦ (W z) ^ 2) μ := by
    have heq : (fun z ↦ (W z) ^ 2) = fun z ↦ ((V z) ^ 2 - 2 * mV * V z) + mV ^ 2 := by
      funext z; dsimp [W]; ring
    rw [heq]; exact integrable_add_fn hV2_sub (integrable_const _)
  have hW2_eq : ∫ z, (W z) ^ 2 ∂μ = S₄ - mV ^ 2 := by
    have heq : (fun z ↦ (W z) ^ 2) = fun z ↦ ((V z) ^ 2 - 2 * mV * V z) + mV ^ 2 := by
      funext z; dsimp [W]; ring
    rw [heq, integral_add hV2_sub (integrable_const _),
      integral_sub hV2_int (hV_int.const_mul (2 * mV)), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_quadForm_sub_xStar_sq_eq_moment4 μ hμ A,
      integral_quadForm_sub_xStar_eq_trace μ hμ A]
    dsimp [S₄, mV]; ring
  have hW2_nonneg : 0 ≤ S₄ - mV ^ 2 := hW2_eq ▸ integral_nonneg fun z ↦ sq_nonneg (W z)
  have hUW_eq : centeredInnerQuadFormIntegral μ g A = ∫ z, U z * W z ∂μ := by
    have heq : (fun z ↦ U z * W z) = fun z ↦ U z * V z - mV * U z := by funext z; dsimp [W]; ring
    rw [heq, integral_sub hUV_int (hU_int.const_mul mV), integral_const_mul,
      integral_inner_sub_xStar_eq_zero μ hμ g, mul_zero, sub_zero,
      centeredInnerQuadFormIntegral_def]
  have hcs := sq_integral_mul_le hUW_int hU2_int hW2_int
  rw [← hUW_eq, integral_inner_sub_xStar_sq_eq_quadForm μ hμ g, hW2_eq] at hcs
  exact ⟨by linarith, (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hcs⟩

private lemma sum4_eq_zero_of_sum1_eq_zero {α : Type*} [Fintype α] {f₁ : α → α → ℝ}
    (hf₁ : ∀ b : α, ∑ a : α, f₁ a b = 0) (f₂ : α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ e : α, f₁ a b * f₂ b c e) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul, hf₁ b, zero_mul]

/-- Boundary vanishing when $\sigma_1 = 0$: if $\sigma_1 = 0$, then
$\langle \nabla F(\mathbf{x}^*), \mathbf{z} - \mathbf{x}^* \rangle = 0$ $\mu$-a.e. and
$M_2 \nabla F(\mathbf{x}^*) = 0$, and consequently $\sigma_3 = 0$, $\sigma_4 = 0$, $\sigma'_3 = 0$,
and $\sigma_{12} = 0$. -/
theorem sigma_zero_of_sigma1_eq_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : sigma1 F μ = 0) :
    sigma3 F μ = 0 ∧ sigma4 F μ = 0 ∧ sigma3Prime F μ = 0 ∧ sigma12 F μ = 0 := by
  let g := gradVec F (xStar μ)
  have hg_sq : ∫ z, ⟪g, z - xStar μ⟫_ℝ ^ 2 ∂μ = 0 := by
    rw [integral_inner_sub_xStar_sq_eq_quadForm μ hμ g, ← sigma1_eq_quadForm, h0]
  have hV2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z - xStar μ⟫_ℝ ^ 2) μ := by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8)
      ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2)
      (C := ‖g‖ ^ 2) fun z ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g (z - xStar μ)) 2
  have hg_ae : ∀ᵐ z ∂μ, ⟪g, z - xStar μ⟫_ℝ = 0 := by
    have hnn : 0 ≤ᵐ[μ] (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪g, z - xStar μ⟫_ℝ ^ 2) :=
      Filter.Eventually.of_forall fun z ↦ sq_nonneg _
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hV2_int).mp hg_sq] with z hz
    exact sq_eq_zero_iff.mp hz
  have hMg : ∀ b : Fin d, ∑ a : Fin d, g a * moment2Matrix μ a b = 0 := fun b ↦ by
    have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z b - xStar μ b) * ⟪g, z - xStar μ⟫_ℝ) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hg_ae] with z hz
      rw [hz, mul_zero]
    have hUV0 : ∫ z, (z b - xStar μ b) * ⟪g, z - xStar μ⟫_ℝ ∂μ = 0 := by
      rw [integral_congr_ae hae]; simp
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z b - xStar μ b) * ⟪g, z - xStar μ⟫_ℝ) =
        fun z ↦ ∑ a : Fin d, g a * ((z a - xStar μ a) * (z b - xStar μ b)) := by
      funext z; rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
    rw [hrew, integral_finsetSum Finset.univ
      (fun a _ ↦ (integrable_sub_xStar_mul hμ a b).const_mul (g a))] at hUV0
    simp_rw [integral_const_mul, ← moment2Matrix_apply] at hUV0
    exact hUV0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← centeredInnerQuadFormIntegral_hessian_eq_sigma3 μ hμ F,
      centeredInnerQuadFormIntegral_def]
    have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ⟪gradVec F (xStar μ), z - xStar μ⟫_ℝ *
          quadForm (hessianMatrix F (xStar μ)) (z - xStar μ)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hg_ae] with z hz
      have hz' : ⟪gradVec F (xStar μ), z - xStar μ⟫_ℝ = 0 := hz
      rw [hz', zero_mul]
    rw [integral_congr_ae hae]; simp
  · rw [sigma4_def]
    have hrew : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        g a * moment2Matrix μ a b * thirdDerivTensor F (xStar μ) b c e *
          moment2Matrix μ c e) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (g a * moment2Matrix μ a b) *
            (thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hrew]
    exact sum4_eq_zero_of_sum1_eq_zero hMg _
  · let G : Matrix (Fin d) (Fin d) ℝ := fun b c ↦ g b * g c
    have hsum : sigma3Prime F μ = centeredInnerQuadFormIntegral μ g G := by
      rw [sigma3Prime_def, centeredInnerQuadFormIntegral_eq_sum3 μ hμ g G]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [g, G]; ring
    have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ⟪g, z - xStar μ⟫_ℝ * quadForm G (z - xStar μ)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hg_ae] with z hz
      rw [hz, zero_mul]
    rw [hsum, centeredInnerQuadFormIntegral_def, integral_congr_ae hae]
    simp
  · rw [sigma12_def]
    have h1 := sum4_eq_zero_of_sum1_eq_zero hMg
      (fun b c e ↦ hessianMatrix F (xStar μ) b c * moment2Matrix μ c e * g e)
    simpa only [mul_assoc] using h1

private lemma sq_sum_mul_le_quadForm_mul_diag {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : ∀ a b : Fin d, H a b = H b a)
    (hH_nonneg : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ quadForm H u)
    (v : EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    (∑ b : Fin d, v b * H b c) ^ 2 ≤ quadForm H v * H c c := by
  let S : ℝ := ∑ b : Fin d, v b * H b c
  have hHc_eq : quadForm H (stdBasis c) = H c c := by simp [quadForm_def, stdBasis_apply]
  refine sq_le_of_forall_quad_nonneg (hHc_eq ▸ hH_nonneg (stdBasis c)) fun t ↦ ?_
  have h0 := hH_nonneg (v + t • stdBasis c)
  have h1 : quadForm H (v + t • stdBasis c) =
      quadForm H v +
        (∑ a : Fin d, ∑ b : Fin d, v a * H a b * (t • stdBasis c) b) +
        (∑ a : Fin d, ∑ b : Fin d, (t • stdBasis c) a * H a b * v b) +
        quadForm H (t • stdBasis c) := by
    simp only [quadForm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hc1 : (∑ a : Fin d, ∑ b : Fin d, v a * H a b * (t • stdBasis c) b) = t * S := by
    simp only [PiLp.smul_apply, smul_eq_mul, stdBasis_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hc2 : (∑ a : Fin d, ∑ b : Fin d, (t • stdBasis c) a * H a b * v b) = t * S := by
    rw [Finset.sum_comm]
    simp only [PiLp.smul_apply, smul_eq_mul, stdBasis_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hH_symm c b]; ring
  rw [h1, hc1, hc2, quadForm_smul, hHc_eq] at h0
  linarith

/-- Boundary vanishing when $\sigma_2 = 0$: for a probability distribution $\mu$ satisfying
`HasFiniteMomentsUpTo8` and $F$ satisfying `IsConvexWithBoundedFourthDeriv`, if $\sigma_2 = 0$,
then $\sigma_3 = 0$, $\sigma_4 = 0$, and $\sigma_{12} = 0$. -/
theorem sigma_zero_of_sigma2_eq_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsConvexWithBoundedFourthDeriv F) (h0 : sigma2 F μ = 0) :
    sigma3 F μ = 0 ∧ sigma4 F μ = 0 ∧ sigma12 F μ = 0 := by
  let H := hessianMatrix F (xStar μ)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ quadForm H (z - xStar μ)
  have hq_int : Integrable q μ :=
    integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8)
      ((continuous_quadForm H).comp (continuous_id.sub continuous_const))
      (C := ∑ a : Fin d, ∑ b : Fin d, |H a b|) fun z ↦
      abs_quadForm_le_sum_abs_mul_norm_sq H (z - xStar μ)
  have hq_nonneg : 0 ≤ᵐ[μ] q :=
    Filter.Eventually.of_forall fun z ↦ quadForm_hessianMatrix_nonneg hF (xStar μ) (z - xStar μ)
  have hq_mean : ∫ z, q z ∂μ = 0 := by
    rw [integral_quadForm_sub_xStar_eq_trace μ hμ H, ← sigma2_eq_trace, h0]
  have hq_ae : ∀ᵐ z ∂μ, q z = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hq_nonneg hq_int).mp hq_mean] with z hz
    exact hz
  have hσ3 : sigma3 F μ = 0 := by
    rw [← centeredInnerQuadFormIntegral_hessian_eq_sigma3 μ hμ F,
      centeredInnerQuadFormIntegral_def]
    have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ⟪gradVec F (xStar μ), z - xStar μ⟫_ℝ * q z) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hq_ae] with z hz
      rw [hz, mul_zero]
    change ∫ z, ⟪gradVec F (xStar μ), z - xStar μ⟫_ℝ * q z ∂μ = 0
    rw [integral_congr_ae hae]; simp
  have hT_zero : ∀ b : Fin d,
      ∑ c : Fin d, ∑ e : Fin d,
        thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e = 0 := fun b ↦ by
    have hae3 : (fun z : EuclideanSpace ℝ (Fin d) ↦
        thirdForm (thirdDerivTensor F (xStar μ)) (z - xStar μ) (z - xStar μ) (stdBasis b)) =ᵐ[μ]
        fun _ ↦ 0 := by
      filter_upwards [hq_ae] with z hz
      rw [thirdForm_thirdDerivTensor_eq_iteratedFDeriv]
      exact iteratedFDeriv_three_eq_zero_of_quadForm_hessianMatrix_eq_zero hF hz (stdBasis b)
    have hint_eq : ∫ z, thirdForm (thirdDerivTensor F (xStar μ))
        (z - xStar μ) (z - xStar μ) (stdBasis b) ∂μ = 0 := by rw [integral_congr_ae hae3]; simp
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        thirdForm (thirdDerivTensor F (xStar μ)) (z - xStar μ) (z - xStar μ) (stdBasis b)) =
        fun z ↦ ∑ c : Fin d, ∑ e : Fin d,
          thirdDerivTensor F (xStar μ) c e b * ((z c - xStar μ c) * (z e - xStar μ e)) := by
      funext z
      simp only [thirdForm_def, stdBasis_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.sub_apply]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hrew, integral_finsetSum Finset.univ (fun c _ ↦ integrable_finsetSum Finset.univ fun e _ ↦
      (integrable_sub_xStar_mul hμ c e).const_mul _)] at hint_eq
    simp_rw [integral_finsetSum Finset.univ
        (fun e _ ↦ (integrable_sub_xStar_mul hμ _ e).const_mul _),
      integral_const_mul, ← moment2Matrix_apply] at hint_eq
    rw [← hint_eq]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [thirdDerivTensor_symm_13 hF.hasBoundedFourthDeriv (xStar μ) b c e,
      thirdDerivTensor_symm_12 hF.hasBoundedFourthDeriv (xStar μ) e c b]
  have hσ4 : sigma4 F μ = 0 := by
    rw [sigma4_def]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hpull : (∑ c : Fin d, ∑ e : Fin d,
        gradVec F (xStar μ) a * moment2Matrix μ a b *
          thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e) =
        (gradVec F (xStar μ) a * moment2Matrix μ a b) *
          ∑ c : Fin d, ∑ e : Fin d,
            thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hpull, hT_zero b, mul_zero]
  have hMH_zero : ∀ a c : Fin d, ∑ b : Fin d, moment2Matrix μ a b * H b c = 0 := fun a c ↦ by
    have hae_H : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z a - xStar μ a) * ∑ b : Fin d, (z b - xStar μ b) * H b c) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hq_ae] with z hz
      have hsq := sq_sum_mul_le_quadForm_mul_diag
        (hessianMatrix_symm hF.hasBoundedFourthDeriv (xStar μ))
        (quadForm_hessianMatrix_nonneg hF (xStar μ)) (z - xStar μ) c
      have hsum0 : (∑ b : Fin d, (z b - xStar μ b) * H b c) = 0 := by
        have hsq0 : (∑ b : Fin d, (z - xStar μ) b * H b c) ^ 2 ≤ 0 := by
          calc (∑ b : Fin d, (z - xStar μ) b * H b c) ^ 2 ≤ q z * H c c := hsq
            _ = 0 := by rw [hz, zero_mul]
        simpa only [PiLp.sub_apply] using sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      rw [hsum0, mul_zero]
    have hint_eq : ∫ z, ((z a - xStar μ a) * ∑ b : Fin d, (z b - xStar μ b) * H b c) ∂μ = 0 := by
      rw [integral_congr_ae hae_H]; simp
    have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z a - xStar μ a) * ∑ b : Fin d, (z b - xStar μ b) * H b c) =
        fun z ↦ ∑ b : Fin d, ((z a - xStar μ a) * (z b - xStar μ b)) * H b c := by
      funext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, integral_finsetSum Finset.univ
      (fun b _ ↦ (integrable_sub_xStar_mul hμ a b).mul_const (H b c))] at hint_eq
    simp_rw [integral_mul_const, ← moment2Matrix_apply] at hint_eq
    exact hint_eq
  have hσ12 : sigma12 F μ = 0 := by
    rw [sigma12_def]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hpull : (∑ b : Fin d,
        gradVec F (xStar μ) a * moment2Matrix μ a b * H b c *
          moment2Matrix μ c e * gradVec F (xStar μ) e) =
        gradVec F (xStar μ) a * (∑ b : Fin d, moment2Matrix μ a b * H b c) *
          (moment2Matrix μ c e * gradVec F (xStar μ) e) := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpull, hMH_zero a c, mul_zero, zero_mul]
  exact ⟨hσ3, hσ4, hσ12⟩

/-! ### Section 3: Parametric Centered i.i.d. Moment and Integrability Identities -/

private lemma div_pow_le_div_rpow {C : ℝ} (hC : 0 ≤ C) {n k : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ≤ (k : ℝ)) : C / (n : ℝ) ^ k ≤ C / (n : ℝ) ^ p := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [← Real.rpow_natCast]
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hn_pos p)
    (Real.rpow_le_rpow_of_exponent_le hn1 hp)

private lemma norm_eval_sub_xStar_le_sum {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖x i - xStar μ‖ ≤ ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖ := by
  have hi := Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ i)
  linarith [norm_nonneg (xStar μ)]

/-- Integrability under `sampleLaw μ n` of continuous functions bounded by
$C (\|\mathbf{x}^*\| + \sum_r \|\mathbf{x}_r - \mathbf{x}^*\|)^k$ for $k \le 8$. -/
theorem integrable_sampleLaw_of_sum_norm_pow {d n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8)
    {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ) {C : ℝ}
    (hbound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ C * (‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖) ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  have hbase : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (‖xStar μ‖ + 1 * ∑ r : Fin n, ‖x r - xStar μ‖) ^ k) (sampleLaw μ n) := by
    refine integrable_of_le_const_add_sum_norm (hμ.integrable_norm_sub_xStar_pow hk)
      (by fun_prop) (norm_nonneg (xStar μ)) zero_le_one le_rfl fun x ↦ ?_
    rw [abs_of_nonneg (pow_nonneg (by positivity) k)]
  refine (hbase.const_mul C).mono' hΦ.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, one_mul]; exact hbound x

/-- Coordinate marginal expectation under `sampleLaw μ n`:
$\mathbb{E}[f(\mathbf{x}_i)] = \mathbb{E}_\mu[f(\mathbf{z})]$. -/
theorem integral_sampleLaw_eval_fn {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    ∫ x, f (x i) ∂sampleLaw μ n = ∫ z, f z ∂μ := by
  let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun r z ↦ if r = i then f z else 1
  have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∏ r : Fin n, F r (x r)) = f (x i) :=
    fun x ↦ by simp [F]
  rw [sampleLaw_def]; simp_rw [← hprod]; rw [integral_fintype_prod_eq_prod]
  have hrhs : ∀ r : Fin n, (∫ z, F r z ∂μ) = if r = i then ∫ z, f z ∂μ else 1 := fun r ↦ by
    by_cases hr : r = i <;> simp [F, hr]
  simp [hrhs]

/-- Factorized two-coordinate product expectation under `sampleLaw μ n` for distinct indices
$i \ne j$. -/
theorem integral_sampleLaw_eval_mul_ne {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, f (x i) * g (x j) ∂sampleLaw μ n = (∫ z, f z ∂μ) * (∫ z, g z ∂μ) := by
  classical
  let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r z ↦ if r = i then f z else if r = j then g z else 1
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∏ r : Fin n, F r (x r)) = f (x i) * g (x j) := fun x ↦ by
    rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [F, hr.1, hr.2]),
      Finset.prod_pair hij]
    simp [F, hij.symm]
  rw [sampleLaw_def]; simp_rw [← hprod]; rw [integral_fintype_prod_eq_prod,
    ← Finset.prod_subset hsub (fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [F, hr.1, hr.2]),
    Finset.prod_pair hij]
  simp [F, hij.symm]

private lemma integral_sampleLaw_triple_eq_zero_of_ne {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : ∫ z, f₁ z ∂μ = 0) (hf₂ : ∫ z, f₂ z ∂μ = 0)
    {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    ∫ x, f₁ (x i) * f₂ (x j) * f₃ (x k) ∂sampleLaw μ n = 0 := by
  classical
  by_cases hik : k = i
  · subst hik
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ f₁ (x k) * f₂ (x j) * f₃ (x k)) =
        fun x ↦ (f₁ (x k) * f₃ (x k)) * f₂ (x j) := by funext x; ring
    rw [hrew, integral_sampleLaw_eval_mul_ne μ (fun z ↦ f₁ z * f₃ z) f₂ hij, hf₂, mul_zero]
  · by_cases hjk : k = j
    · subst hjk
      have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ f₁ (x i) * f₂ (x k) * f₃ (x k)) =
          fun x ↦ f₁ (x i) * (f₂ (x k) * f₃ (x k)) := by funext x; ring
      rw [hrew, integral_sampleLaw_eval_mul_ne μ f₁ (fun z ↦ f₂ z * f₃ z) hij, hf₁, zero_mul]
    · let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun r z ↦ if r = i then f₁ z else if r = j then f₂ z else if r = k then f₃ z else 1
      have hsub : ({i, j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hi_not : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, Ne.symm hik]
      have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          (∏ r : Fin n, F r (x r)) = f₁ (x i) * f₂ (x j) * f₃ (x k) := fun x ↦ by
        rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [F, hr.1, hr.2.1, hr.2.2]),
          Finset.prod_insert hi_not, Finset.prod_pair (Ne.symm hjk)]
        simp only [F, ↓reduceIte, hij.symm, hik, hjk]; ring
      rw [sampleLaw_def]; simp_rw [← hprod]; rw [integral_fintype_prod_eq_prod,
        ← Finset.prod_subset hsub (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [F, hr.1, hr.2.1, hr.2.2]),
        Finset.prod_insert hi_not, Finset.prod_pair (Ne.symm hjk)]
      simp only [F, ↓reduceIte, hij.symm, hik, hjk, hf₁, zero_mul]

/-- Pair-sum product expectation identity under `sampleLaw μ n`:
$\sum_{i,j=1}^n \mathbb{E}[f(\mathbf{x}_i) g(\mathbf{x}_j)] =
n^2 (\mathbb{E} f)(\mathbb{E} g) + n (\mathbb{E}[fg] - (\mathbb{E} f)(\mathbb{E} g))$. -/
theorem sum_pair_sampleLaw_integral_eq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∫ x, f (x i) * g (x j) ∂sampleLaw μ n) =
      (n : ℝ) ^ 2 * ((∫ z, f z ∂μ) * (∫ z, g z ∂μ)) +
        (n : ℝ) * ((∫ z, f z * g z ∂μ) - (∫ z, f z ∂μ) * (∫ z, g z ∂μ)) := by
  classical
  let c : ℝ := (∫ z, f z ∂μ) * (∫ z, g z ∂μ)
  let d₀ : ℝ := ∫ z, f z * g z ∂μ
  have hterm : ∀ i j : Fin n,
      (∫ x, f (x i) * g (x j) ∂sampleLaw μ n) = c + if i = j then d₀ - c else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, add_sub_cancel]
      exact integral_sampleLaw_eval_fn μ (fun z ↦ f z * g z) i
    · simp only [hij, ↓reduceIte, add_zero]
      exact integral_sampleLaw_eval_mul_ne μ f g hij
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact product-of-centered-sample-average and empirical sum expectation identity under
`sampleLaw μ n`: for any $u, v \in \mathrm{Fin}\,d$ and quadratic-growth continuous function $f$,
$\mathbb{E}[(\bar{x}^u - x^{*u})(\bar{x}^v - x^{*v}) \sum_{j=1}^n f(\mathbf{x}_j)] =
(M_2)^{uv} \mathbb{E}_\mu[f] +
\frac{1}{n}(\mathbb{E}_\mu[(z^u - x^{*u})(z^v - x^{*v}) f(\mathbf{z})] -
(M_2)^{uv} \mathbb{E}_\mu[f])$. -/
theorem integral_sampleAvg_coord_mul_sum_eval {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (u v : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hf_le : ∀ z : EuclideanSpace ℝ (Fin d), |f z| ≤ Cf * ‖z - xStar μ‖ ^ 2) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) * ∑ j : Fin n, f (x j))
      (sampleLaw μ n) ∧
    ∫ x, (sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) *
        (∑ j : Fin n, f (x j)) ∂sampleLaw μ n =
      moment2Matrix μ u v * (∫ z, f z ∂μ) +
        (n : ℝ)⁻¹ * ((∫ z, (z u - xStar μ u) * (z v - xStar μ v) * f z ∂μ) -
          moment2Matrix μ u v * (∫ z, f z ∂μ)) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint_ikj : ∀ i k j : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (x i u - xStar μ u) * (x k v - xStar μ v) * f (x j)) (sampleLaw μ n) := fun i k j ↦ by
    refine integrable_sampleLaw_of_sum_norm_pow hμ (by omega : 4 ≤ 8)
      ((((EuclideanSpace.proj u).continuous.comp (continuous_apply i)).sub continuous_const).mul
        (((EuclideanSpace.proj v).continuous.comp (continuous_apply k)).sub continuous_const) |>.mul
        (hf_cont.comp (continuous_apply j))) (C := Cf) fun x ↦ ?_
    let S := ‖xStar μ‖ + ∑ r : Fin n, ‖x r - xStar μ‖
    have hS0 : 0 ≤ S := by positivity
    have hi : |x i u - xStar μ u| ≤ S :=
      (abs_coord_le_norm (x i - xStar μ) u).trans (norm_eval_sub_xStar_le_sum μ x i)
    have hk : |x k v - xStar μ v| ≤ S :=
      (abs_coord_le_norm (x k - xStar μ) v).trans (norm_eval_sub_xStar_le_sum μ x k)
    have hj : |f (x j)| ≤ Cf * S ^ 2 :=
      (hf_le (x j)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_sub_xStar_le_sum μ x j) 2) hCf)
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hi hk (abs_nonneg _) hS0) hj
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) * ∑ j : Fin n, f (x j)) =
      fun x ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        (x i u - xStar μ u) * (x k v - xStar μ v) * f (x j) := by
    funext x
    have hu : sampleAvg x u - xStar μ u = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i u - xStar μ u) := by
      rw [sampleAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    have hv : sampleAvg x v - xStar μ v = (n : ℝ)⁻¹ * ∑ k : Fin n, (x k v - xStar μ v) := by
      rw [sampleAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    rw [hu, hv]
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i u - xStar μ u)) *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, (x k v - xStar μ v)) * ∑ j : Fin n, f (x j)
        = ((n : ℝ) ^ 2)⁻¹ * ((∑ i : Fin n, (x i u - xStar μ u)) *
            (∑ k : Fin n, (x k v - xStar μ v)) * ∑ j : Fin n, f (x j)) := by
          rw [sq, mul_inv]; ring
      _ = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            (x i u - xStar μ u) * (x k v - xStar μ v) * f (x j) := by
          congr 1
          have hprod1 : (∑ i : Fin n, (x i u - xStar μ u)) *
              (∑ k : Fin n, (x k v - xStar μ v)) =
              ∑ i : Fin n, ∑ k : Fin n, (x i u - xStar μ u) * (x k v - xStar μ v) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          rw [hprod1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  have hint_total : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sampleAvg x u - xStar μ u) * (sampleAvg x v - xStar μ v) * ∑ j : Fin n, f (x j))
      (sampleLaw μ n) := by
    rw [hexp]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ikj i k j).const_mul _
  refine ⟨hint_total, ?_⟩
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ikj i k j)]
  simp_rw [integral_finsetSum Finset.univ
      (fun k _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ikj _ k j),
    integral_finsetSum Finset.univ (fun j _ ↦ hint_ikj _ _ j)]
  have hcollapse : ∀ i : Fin n,
      (∑ k : Fin n, ∑ j : Fin n,
        ∫ x, (x i u - xStar μ u) * (x k v - xStar μ v) * f (x j) ∂sampleLaw μ n) =
      ∑ j : Fin n, ∫ x, ((x i u - xStar μ u) * (x i v - xStar μ v)) * f (x j) ∂sampleLaw μ n :=
    fun i ↦ Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun j _ ↦
      integral_sampleLaw_triple_eq_zero_of_ne μ
        (integral_sub_xStar_coord μ hμ u) (integral_sub_xStar_coord μ hμ v) (Ne.symm hki) j)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  rw [Finset.sum_congr rfl (fun i _ ↦ hcollapse i),
    sum_pair_sampleLaw_integral_eq μ (fun z ↦ (z u - xStar μ u) * (z v - xStar μ v)) f,
    ← moment2Matrix_apply]
  field_simp [hn0]

end Papers.arxiv_2208_07996
