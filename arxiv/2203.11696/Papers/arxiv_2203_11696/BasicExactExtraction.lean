module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.BasicModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact Three-Point and Four-Point Extraction for the Basic Extremum Seeking Model

Exact algebraic three-point and four-point Richardson-type extraction schemes for the unknown
extremum $L$ and decay multiplier $\theta = e^{-\epsilon b T}$ on the first-order Bernoulli
extremum seeking trajectory from Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger,
*Accelerating Extremum Seeking Convergence by Richardson Extrapolation Methods*
(`arXiv:2203.11696v1`, Section III.A Eqs. (10)–(13), Section IV.A, Appendix C, and
Supplementary Section G), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_11696

/-- Homogeneous quadratic relation $(y_0 - y_1)y_2 + \theta(y_2 - y_1)y_0 = 0$ for
$y_n = \frac{\theta^n a}{c + \theta^n b}$ ($n = 0, 1, 2$). -/
theorem basic_quad_relation (θ a c b : ℝ)
    (h0 : c + b ≠ 0) (h1 : c + θ * b ≠ 0) (h2 : c + θ ^ 2 * b ≠ 0) :
    let y₀ : ℝ := a / (c + b)
    let y₁ : ℝ := θ * a / (c + θ * b)
    let y₂ : ℝ := θ ^ 2 * a / (c + θ ^ 2 * b)
    (y₀ - y₁) * y₂ + θ * (y₂ - y₁) * y₀ = 0 := by
  intro y₀ y₁ y₂; dsimp [y₀, y₁, y₂]; grind

/-- Exact factorization of the denominator $x_0 - (1 + \theta)x_1 + \theta x_2$ of `basicExtractL`
for $x_n = L + \frac{\theta^n a}{c + \theta^n b}$:
$x_0 - (1 + \theta)x_1 + \theta x_2 =
\frac{a c^2 (\theta - 1)^2 (\theta + 1)}{(c + b)(c + \theta b)(c + \theta^2 b)}$. -/
theorem basicExtractL_denom_eq (L θ a c b : ℝ)
    (h0 : c + b ≠ 0) (h1 : c + θ * b ≠ 0) (h2 : c + θ ^ 2 * b ≠ 0) :
    let x₀ : ℝ := L + a / (c + b)
    let x₁ : ℝ := L + θ * a / (c + θ * b)
    let x₂ : ℝ := L + θ ^ 2 * a / (c + θ ^ 2 * b)
    x₀ - (1 + θ) * x₁ + θ * x₂ =
      a * c ^ 2 * (θ - 1) ^ 2 * (θ + 1) / ((c + b) * (c + θ * b) * (c + θ ^ 2 * b)) := by
  intro x₀ x₁ x₂; dsimp [x₀, x₁, x₂]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h0 h1) h2)]; grind

/-- The denominator $x_0 - (1 + \theta)x_1 + \theta x_2$ of `basicExtractL` is non-zero whenever
$a \neq 0$, $c \neq 0$, $\theta \neq 1$, $\theta \neq -1$, and $c + \theta^n b \neq 0$
($n = 0, 1, 2$). -/
theorem basicExtractL_denom_ne_zero (L : ℝ) {θ a c b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hθ1 : θ ≠ 1) (hθ_neg1 : θ ≠ -1)
    (h0 : c + b ≠ 0) (h1 : c + θ * b ≠ 0) (h2 : c + θ ^ 2 * b ≠ 0) :
    let x₀ : ℝ := L + a / (c + b)
    let x₁ : ℝ := L + θ * a / (c + θ * b)
    let x₂ : ℝ := L + θ ^ 2 * a / (c + θ ^ 2 * b)
    x₀ - (1 + θ) * x₁ + θ * x₂ ≠ 0 := by
  intro x₀ x₁ x₂; dsimp [x₀, x₁, x₂]
  rw [basicExtractL_denom_eq L θ a c b h0 h1 h2]
  have hsub1 : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ1
  have hadd1 : θ + 1 ≠ 0 := fun h ↦ hθ_neg1 (by linarith)
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hc)) (pow_ne_zero 2 hsub1)) hadd1)
    (mul_ne_zero (mul_ne_zero h0 h1) h2)

/-- Exact three-point recovery of $L$ on the rational shift model
$x_n = L + \frac{\theta^n a}{c + \theta^n b}$ ($n = 0, 1, 2$). -/
theorem basicExtractL_model_exact (L : ℝ) {θ a c b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hθ1 : θ ≠ 1) (hθ_neg1 : θ ≠ -1)
    (h0 : c + b ≠ 0) (h1 : c + θ * b ≠ 0) (h2 : c + θ ^ 2 * b ≠ 0) :
    let x₀ : ℝ := L + a / (c + b)
    let x₁ : ℝ := L + θ * a / (c + θ * b)
    let x₂ : ℝ := L + θ ^ 2 * a / (c + θ ^ 2 * b)
    basicExtractL θ x₀ x₁ x₂ = L := by
  intro x₀ x₁ x₂
  have hden := basicExtractL_denom_ne_zero L ha hc hθ1 hθ_neg1 h0 h1 h2
  have hquad := basic_quad_relation θ a c b h0 h1 h2
  dsimp [x₀, x₁, x₂] at hden hquad ⊢
  rw [basicExtractL_def, div_eq_iff hden]; linarith

/-- Three-point extraction theorem on the first-order extremum seeking trajectory
`basicFirstOrderSol`: for any $t \in \mathbb{R}$ with $\omega \neq 0$, $\theta \neq 1$,
$\tilde{C} \neq 0$, and non-vanishing denominators at $t, t+T, t+2T$, the three-point extractor
recovers $L$ exactly, and agrees with the shifted extractor at $t+T, t+2T, t+3T$. -/
theorem basictheo_extractL_exact {ε b ω : ℝ} (L C t : ℝ)
    (hω : ω ≠ 0) (hθ1 : basicTheta ε b ω ≠ 1) (hC : basicTildeC ε b ω C ≠ 0)
    (hφ0 : basicDenom ε b ω C t ≠ 0)
    (hφ1 : basicDenom ε b ω C (t + 2 * Real.pi / ω) ≠ 0)
    (hφ2 : basicDenom ε b ω C (t + 2 * (2 * Real.pi / ω)) ≠ 0) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    let x : ℕ → ℝ := fun n ↦ basicFirstOrderSol ε b ω L C (t + (n : ℝ) * T)
    basicExtractL θ (x 0) (x 1) (x 2) = L ∧
      (basicDenom ε b ω C (t + 3 * (2 * Real.pi / ω)) ≠ 0 →
        basicExtractL θ (x 0) (x 1) (x 2) = basicExtractL θ (x 1) (x 2) (x 3)) := by
  intro T θ x
  have hθ_neg1 : θ ≠ -1 := by linarith [basicTheta_pos ε b ω]
  have hd0 : basicTildeC ε b ω C + basicScaledPart ε b ω C t ≠ 0 := by rwa [← basicDenom_decomp]
  have hd1 : basicTildeC ε b ω C + θ * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 1
    push_cast at h; simp only [one_mul, pow_one] at h; rwa [← h]
  have hd2 : basicTildeC ε b ω C + θ ^ 2 * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 2; push_cast at h; rwa [← h]
  have hx0 : x 0 = L + basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + basicScaledPart ε b ω C t) := by
    simpa [x, T] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 0
  have hx1 : x 1 = L + θ * basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + θ * basicScaledPart ε b ω C t) := by
    simpa [x, T, θ] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 1
  have hx2 : x 2 = L + θ ^ 2 * basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + θ ^ 2 * basicScaledPart ε b ω C t) := by
    simpa [x, T, θ] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 2
  have hex0 : basicExtractL θ (x 0) (x 1) (x 2) = L := by
    rw [hx0, hx1, hx2]
    exact basicExtractL_model_exact L (basicIntFactor_ne_zero ε b ω t) hC hθ1 hθ_neg1 hd0 hd1 hd2
  refine ⟨hex0, fun hφ3 ↦ ?_⟩
  have hd3 : basicTildeC ε b ω C + θ ^ 3 * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 3; push_cast at h; rwa [← h]
  have hx2' : x 2 = L + θ * (θ * basicIntFactor ε b ω t) /
      (basicTildeC ε b ω C + θ * (θ * basicScaledPart ε b ω C t)) := by rw [hx2]; ring_nf
  have hx3' : x 3 = L + θ ^ 2 * (θ * basicIntFactor ε b ω t) /
      (basicTildeC ε b ω C + θ ^ 2 * (θ * basicScaledPart ε b ω C t)) := by
    have h := basicFirstOrderSol_shift ε b ω L C t hω hθ1 3
    dsimp [x, T, θ] at h ⊢; rw [h]; ring_nf
  have hex1 : basicExtractL θ (x 1) (x 2) (x 3) = L := by
    rw [hx1, hx2', hx3']
    have ha1 := mul_ne_zero (basicTheta_ne_zero ε b ω) (basicIntFactor_ne_zero ε b ω t)
    have hd2' : basicTildeC ε b ω C + θ * (θ * basicScaledPart ε b ω C t) ≠ 0 := by
      convert hd2 using 1; ring
    have hd3' : basicTildeC ε b ω C + θ ^ 2 * (θ * basicScaledPart ε b ω C t) ≠ 0 := by
      convert hd3 using 1; ring
    exact basicExtractL_model_exact L ha1 hC hθ1 hθ_neg1 hd1 hd2' hd3'
  rw [hex0, hex1]

private theorem one_add_theta_add_sq_pos (θ : ℝ) : 0 < 1 + θ + θ ^ 2 := by
  nlinarith [sq_nonneg (θ + 1 / 2)]

/-- Cross-multiplied identity relating the equality of consecutive three-point extractors
$\hat{L}(\theta, x_0, x_1, x_2) = \hat{L}(\theta, x_1, x_2, x_3)$ to the quadratic equation for
$\theta$:
$\mathrm{num}_0 \cdot \mathrm{den}_1 - \mathrm{num}_1 \cdot \mathrm{den}_0 =
(x_1 - x_2)\left[(x_0 - x_1)(x_2 - x_3)(1 + \theta + \theta^2) -
\theta(x_1 - x_2)(x_0 - x_3)\right]$. -/
private theorem supp3_cross_mul_identity (θ x₀ x₁ x₂ x₃ : ℝ) :
    ((x₀ - x₁) * x₂ + θ * x₀ * (x₂ - x₁)) * (x₁ - (1 + θ) * x₂ + θ * x₃) -
      ((x₁ - x₂) * x₃ + θ * x₁ * (x₃ - x₂)) * (x₀ - (1 + θ) * x₁ + θ * x₂) =
    (x₁ - x₂) *
      ((x₀ - x₁) * (x₂ - x₃) * (1 + θ + θ ^ 2) - θ * (x₁ - x₂) * (x₀ - x₃)) := by ring

private theorem model_sub_mul (L a c b u v : ℝ) (hu : c + u * b ≠ 0) (hv : c + v * b ≠ 0) :
    (L + u * a / (c + u * b) - (L + v * a / (c + v * b))) * ((c + u * b) * (c + v * b)) =
      a * c * (u - v) := by
  calc (L + u * a / (c + u * b) - (L + v * a / (c + v * b))) * ((c + u * b) * (c + v * b))
    _ = (u * a / (c + u * b) * (c + u * b)) * (c + v * b) -
        (v * a / (c + v * b) * (c + v * b)) * (c + u * b) := by ring
    _ = u * a * (c + v * b) - v * a * (c + u * b) := by
        rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hv]
    _ = a * c * (u - v) := by ring

/-- On the rational shift model $x_n = L + \frac{\theta^n a}{c + \theta^n b}$ ($n = 0, 1, 2, 3$),
the four-point cross-ratio equals $g = \frac{\theta}{1 + \theta + \theta^2}$. -/
theorem basicRatioG_model_eq (L : ℝ) {θ a c b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hθ0 : θ ≠ 0) (hθ1 : θ ≠ 1)
    (h0 : c + b ≠ 0) (h1 : c + θ * b ≠ 0) (h2 : c + θ ^ 2 * b ≠ 0) (h3 : c + θ ^ 3 * b ≠ 0) :
    let x₀ : ℝ := L + a / (c + b)
    let x₁ : ℝ := L + θ * a / (c + θ * b)
    let x₂ : ℝ := L + θ ^ 2 * a / (c + θ ^ 2 * b)
    let x₃ : ℝ := L + θ ^ 3 * a / (c + θ ^ 3 * b)
    basicRatioG x₀ x₁ x₂ x₃ = θ / (1 + θ + θ ^ 2) := by
  intro x₀ x₁ x₂ x₃
  have hsub : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ1
  have hquad_pos : 1 + θ + θ ^ 2 ≠ 0 := (one_add_theta_add_sq_pos θ).ne'
  have h0' : c + 1 * b ≠ 0 := by simpa using h0
  have hd01 : (x₀ - x₁) * ((c + b) * (c + θ * b)) = -(a * c * (θ - 1)) := by
    have h := model_sub_mul L a c b 1 θ h0' h1; simp only [one_mul] at h
    dsimp [x₀, x₁]; rw [h]; ring
  have hd23 : (x₂ - x₃) * ((c + θ ^ 2 * b) * (c + θ ^ 3 * b)) = -(θ ^ 2 * a * c * (θ - 1)) := by
    have h := model_sub_mul L a c b (θ ^ 2) (θ ^ 3) h2 h3; dsimp [x₂, x₃]; rw [h]; ring
  have hd12 : (x₁ - x₂) * ((c + θ * b) * (c + θ ^ 2 * b)) = -(θ * a * c * (θ - 1)) := by
    have h := model_sub_mul L a c b θ (θ ^ 2) h1 h2; dsimp [x₁, x₂]; rw [h]; ring
  have hd03 : (x₀ - x₃) * ((c + b) * (c + θ ^ 3 * b)) =
      -(a * c * (θ - 1) * (1 + θ + θ ^ 2)) := by
    have h := model_sub_mul L a c b 1 (θ ^ 3) h0' h3; simp only [one_mul] at h
    dsimp [x₀, x₃]; rw [h]; ring
  have h12_ne : x₁ - x₂ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hd12
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hθ0 ha) hc) hsub (neg_eq_zero.mp hd12.symm)
  have h03_ne : x₀ - x₃ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hd03
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) hsub) hquad_pos (neg_eq_zero.mp hd03.symm)
  rw [basicRatioG_def, div_eq_div_iff (mul_ne_zero h12_ne h03_ne) hquad_pos]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) ?_
  calc (x₀ - x₁) * (x₂ - x₃) * (1 + θ + θ ^ 2) *
        ((c + b) * (c + θ * b) * (c + θ ^ 2 * b) * (c + θ ^ 3 * b))
    _ = ((x₀ - x₁) * ((c + b) * (c + θ * b))) *
        ((x₂ - x₃) * ((c + θ ^ 2 * b) * (c + θ ^ 3 * b))) * (1 + θ + θ ^ 2) := by ring
    _ = (-(a * c * (θ - 1))) * (-(θ ^ 2 * a * c * (θ - 1))) * (1 + θ + θ ^ 2) := by
        rw [hd01, hd23]
    _ = θ * (-(θ * a * c * (θ - 1))) * (-(a * c * (θ - 1) * (1 + θ + θ ^ 2))) := by ring
    _ = θ * ((x₁ - x₂) * ((c + θ * b) * (c + θ ^ 2 * b))) *
        ((x₀ - x₃) * ((c + b) * (c + θ ^ 3 * b))) := by rw [← hd12, ← hd03]
    _ = θ * ((x₁ - x₂) * (x₀ - x₃)) *
        ((c + b) * (c + θ * b) * (c + θ ^ 2 * b) * (c + θ ^ 3 * b)) := by ring

/-- For $g = \frac{\theta}{1 + \theta + \theta^2}$, $\theta$ satisfies the quadratic equation
$g\theta^2 + (g - 1)\theta + g = 0$. -/
theorem basicRatioG_quad_eq (θ : ℝ) :
    let g : ℝ := θ / (1 + θ + θ ^ 2);
    g * θ ^ 2 + (g - 1) * θ + g = 0 := by
  intro g; dsimp [g]; have hpos := (one_add_theta_add_sq_pos θ).ne'; field_simp; ring

/-- Exact square identity for the discriminant $-4g^2 + (g - 1)^2$ when
$g = \frac{\theta}{1 + \theta + \theta^2}$:
$-4g^2 + (g - 1)^2 = \left(\frac{1 - \theta^2}{1 + \theta + \theta^2}\right)^2$. -/
theorem basicRatioG_discriminant_eq (θ : ℝ) :
    let g : ℝ := θ / (1 + θ + θ ^ 2);
    -4 * g ^ 2 + (g - 1) ^ 2 = ((1 - θ ^ 2) / (1 + θ + θ ^ 2)) ^ 2 := by
  intro g; dsimp [g]; have hpos := (one_add_theta_add_sq_pos θ).ne'; field_simp; ring

/-- For any $\theta \in \mathbb{R}$, the cross-ratio $g = \frac{\theta}{1 + \theta + \theta^2}$
lies in $[-1, \frac{1}{3}]$, and when $\theta \in (0, 1)$, $g \in (0, \frac{1}{3})$ and
$-4g^2 + (g - 1)^2 > 0$. -/
theorem basicRatioG_bounds_of_theta_mem_Ioo (θ : ℝ) :
    let g : ℝ := θ / (1 + θ + θ ^ 2);
    (-1 ≤ g ∧ g ≤ 1 / 3) ∧
      (0 < θ → θ < 1 → 0 < g ∧ g < 1 / 3 ∧ 0 < -4 * g ^ 2 + (g - 1) ^ 2) := by
  intro g
  have hD : 0 < 1 + θ + θ ^ 2 := one_add_theta_add_sq_pos θ
  have hlow : -1 ≤ g := by dsimp [g]; rw [le_div_iff₀ hD]; nlinarith [sq_nonneg (θ + 1)]
  have hhigh : g ≤ 1 / 3 := by dsimp [g]; rw [div_le_iff₀ hD]; nlinarith [sq_nonneg (θ - 1)]
  refine ⟨⟨hlow, hhigh⟩, fun h0 h1 ↦ ?_⟩
  have hg_lt : g < 1 / 3 := by
    dsimp [g]; rw [div_lt_iff₀ hD]; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h1.ne)]
  have hdisc : 0 < -4 * g ^ 2 + (g - 1) ^ 2 := by
    rw [basicRatioG_discriminant_eq θ]; have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
    positivity
  exact ⟨div_pos h0 hD, hg_lt, hdisc⟩

/-- Sign-selection analysis for the quadratic equation $g\theta^2 + (g - 1)\theta + g = 0$:
for every $g \in (-1, 0) \cup (0, \frac{1}{3})$, both branches
$\theta_{\mp} = \frac{1-g}{2g} \mp \frac{1}{2g}\sqrt{-4g^2 + (g-1)^2}$ solve the quadratic
equation and satisfy $\theta_- \theta_+ = 1$, the `$+$` branch satisfies $|\theta_+| > 1$
($\theta_+ < -1$ when $g \in (-1, 0)$ and $\theta_+ > 1$ when $g \in (0, \frac{1}{3})$), and the
`$-$` branch `basicExtractTheta g` is the unique root in $(-1, 1)$ (lying in $(0, 1)$ when
$g \in (0, \frac{1}{3})$). -/
theorem basicExtractTheta_sign_analysis {g : ℝ}
    (hg : g ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) (1 / 3)) :
    let θ_minus : ℝ := basicExtractTheta g
    let θ_plus : ℝ := (1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)
    g * θ_minus ^ 2 + (g - 1) * θ_minus + g = 0 ∧
      g * θ_plus ^ 2 + (g - 1) * θ_plus + g = 0 ∧
      θ_minus * θ_plus = 1 ∧
      θ_minus ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (g ∈ Set.Ioo (-1 : ℝ) 0 → θ_plus < -1 ∧ θ_minus ∈ Set.Ioo (-1 : ℝ) 0) ∧
      (g ∈ Set.Ioo (0 : ℝ) (1 / 3) → 1 < θ_plus ∧ θ_minus ∈ Set.Ioo (0 : ℝ) 1) := by
  intro θ_minus θ_plus
  have hdisc_fact : -4 * g ^ 2 + (g - 1) ^ 2 = (1 - 3 * g) * (1 + g) := by ring
  have hdisc_pos : 0 < -4 * g ^ 2 + (g - 1) ^ 2 := by
    rw [hdisc_fact]
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact mul_pos (by linarith) (by linarith)
  have hg_ne : g ≠ 0 := by rcases hg with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [h2.ne, h1.ne']
  have hsqrt_pos : 0 < Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hsq_sqrt : Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) ^ 2 = -4 * g ^ 2 + (g - 1) ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hprod : θ_minus * θ_plus = 1 := by
    dsimp [θ_minus, θ_plus]; rw [basicExtractTheta_def]
    have halg :
        ((1 - g) / (2 * g) - 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) *
          ((1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) =
        ((1 - g) ^ 2 - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) ^ 2) / (2 * g) ^ 2 := by ring
    rw [halg, hsq_sqrt]; field_simp; ring
  have hsum : θ_minus + θ_plus = (1 - g) / g := by
    dsimp [θ_minus, θ_plus]; rw [basicExtractTheta_def]; field_simp; ring
  have h1 : g * (θ_minus + θ_plus) = 1 - g := by rw [hsum]; exact mul_div_cancel₀ (1 - g) hg_ne
  have h2 : g * (θ_minus * θ_plus) = g := by rw [hprod, mul_one]
  have hquad_minus : g * θ_minus ^ 2 + (g - 1) * θ_minus + g = 0 := by
    calc g * θ_minus ^ 2 + (g - 1) * θ_minus + g
      _ = θ_minus * (g * (θ_minus + θ_plus) + (g - 1)) - (g * (θ_minus * θ_plus) - g) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hquad_plus : g * θ_plus ^ 2 + (g - 1) * θ_plus + g = 0 := by
    calc g * θ_plus ^ 2 + (g - 1) * θ_plus + g
      _ = θ_plus * (g * (θ_minus + θ_plus) + (g - 1)) - (g * (θ_minus * θ_plus) - g) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hneg_case : g ∈ Set.Ioo (-1 : ℝ) 0 → θ_plus < -1 ∧ θ_minus ∈ Set.Ioo (-1 : ℝ) 0 := by
    rintro ⟨hg1, hg0⟩
    have h2g : 2 * g < 0 := by linarith
    have hterm1 : (1 - g) / (2 * g) < -1 := by rw [div_lt_iff_of_neg h2g]; linarith
    have hterm2 := mul_neg_of_neg_of_pos (one_div_neg.mpr h2g) hsqrt_pos
    have hplus_lt : θ_plus < -1 := by dsimp [θ_plus]; linarith
    have hplus_neg : θ_plus < 0 := by linarith
    have hminus_eq : θ_minus = 1 / θ_plus := eq_one_div_of_mul_eq_one_left hprod
    refine ⟨hplus_lt, ?_, by rw [hminus_eq]; exact one_div_neg.mpr hplus_neg⟩
    rw [hminus_eq, lt_div_iff_of_neg hplus_neg]; linarith
  have hpos_case : g ∈ Set.Ioo (0 : ℝ) (1 / 3) → 1 < θ_plus ∧ θ_minus ∈ Set.Ioo (0 : ℝ) 1 := by
    rintro ⟨hg0, hg3⟩
    have h2g : 0 < 2 * g := by linarith
    have hterm1 : 1 < (1 - g) / (2 * g) := by rw [one_lt_div h2g]; linarith
    have hterm2 := mul_pos (one_div_pos.mpr h2g) hsqrt_pos
    have hplus_gt : 1 < θ_plus := by dsimp [θ_plus]; linarith
    have hplus_pos : 0 < θ_plus := by linarith
    have hminus_eq : θ_minus = 1 / θ_plus := eq_one_div_of_mul_eq_one_left hprod
    refine ⟨hplus_gt, by rw [hminus_eq]; exact one_div_pos.mpr hplus_pos, ?_⟩
    rw [hminus_eq, div_lt_one hplus_pos]; exact hplus_gt
  have hminus_mem : θ_minus ∈ Set.Ioo (-1 : ℝ) 1 := by
    rcases hg with h | h
    · obtain ⟨_, h3, h4⟩ := hneg_case h; exact ⟨h3, by linarith⟩
    · obtain ⟨_, h3, h4⟩ := hpos_case h; exact ⟨by linarith, h4⟩
  exact ⟨hquad_minus, hquad_plus, hprod, hminus_mem, hneg_case, hpos_case⟩

/-- For any $\theta \in (-1, 1) \setminus \{0\}$, applying `basicExtractTheta` to
$g = \frac{\theta}{1 + \theta + \theta^2}$ recovers $\theta$ exactly. -/
theorem basicExtractTheta_of_ratio {θ : ℝ}
    (hθ_gt : -1 < θ) (hθ_lt : θ < 1) (hθ0 : θ ≠ 0) :
    basicExtractTheta (θ / (1 + θ + θ ^ 2)) = θ := by
  let D : ℝ := 1 + θ + θ ^ 2
  have hD_pos : 0 < D := one_add_theta_add_sq_pos θ
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have h1θ_nonneg : 0 ≤ (1 - θ ^ 2) / D := div_nonneg (by nlinarith) hD_pos.le
  have hsqrt : Real.sqrt (-4 * (θ / D) ^ 2 + (θ / D - 1) ^ 2) = (1 - θ ^ 2) / D := by
    rw [basicRatioG_discriminant_eq θ, Real.sqrt_sq h1θ_nonneg]
  rw [basicExtractTheta_def]
  change (1 - θ / D) / (2 * (θ / D)) -
      1 / (2 * (θ / D)) * Real.sqrt (-4 * (θ / D) ^ 2 + (θ / D - 1) ^ 2) = θ
  rw [hsqrt]; dsimp [D] at hD_ne ⊢; field_simp; ring

/-- Four-point extraction of $\theta$ and $L$ on the first-order extremum seeking trajectory
`basicFirstOrderSol`: whenever $\frac{\epsilon b}{\omega} > 0$ (so $\theta \in (0, 1)$),
$\omega \neq 0$, $\tilde{C} \neq 0$, and the denominators at $n = 0, 1, 2, 3$ are non-zero,
the four-point cross-ratio $g = \mathrm{basicRatioG}(x_0, x_1, x_2, x_3)$ satisfies
$g \in (0, \frac{1}{3})$, $\mathrm{basicExtractTheta}(g) = \theta$, and
$\mathrm{basicExtractL}(\mathrm{basicExtractTheta}(g), x_0, x_1, x_2) = L$. -/
theorem basictheo_extractTheta_exact {ε b ω : ℝ} (L C t : ℝ)
    (hω : ω ≠ 0) (hratio : 0 < ε * b / ω) (hC : basicTildeC ε b ω C ≠ 0)
    (hφ0 : basicDenom ε b ω C t ≠ 0)
    (hφ1 : basicDenom ε b ω C (t + 2 * Real.pi / ω) ≠ 0)
    (hφ2 : basicDenom ε b ω C (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hφ3 : basicDenom ε b ω C (t + 3 * (2 * Real.pi / ω)) ≠ 0) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    let x : ℕ → ℝ := fun n ↦ basicFirstOrderSol ε b ω L C (t + (n : ℝ) * T)
    let g : ℝ := basicRatioG (x 0) (x 1) (x 2) (x 3)
    g = θ / (1 + θ + θ ^ 2) ∧
      0 < g ∧ g < 1 / 3 ∧
      basicExtractTheta g = θ ∧
      basicExtractL (basicExtractTheta g) (x 0) (x 1) (x 2) = L := by
  intro T θ x g
  have hθ_pos : 0 < θ := basicTheta_pos ε b ω
  have hθ_lt : θ < 1 := basicTheta_lt_one hratio
  have hθ1 : θ ≠ 1 := hθ_lt.ne
  have hd0 : basicTildeC ε b ω C + basicScaledPart ε b ω C t ≠ 0 := by rwa [← basicDenom_decomp]
  have hd1 : basicTildeC ε b ω C + θ * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 1
    push_cast at h; simp only [one_mul, pow_one] at h; rwa [← h]
  have hd2 : basicTildeC ε b ω C + θ ^ 2 * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 2; push_cast at h; rwa [← h]
  have hd3 : basicTildeC ε b ω C + θ ^ 3 * basicScaledPart ε b ω C t ≠ 0 := by
    have h := basicDenom_add_nat_mul_period ε b hω hθ1 C t 3; push_cast at h; rwa [← h]
  have hx0 : x 0 = L + basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + basicScaledPart ε b ω C t) := by
    simpa [x, T] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 0
  have hx1 : x 1 = L + θ * basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + θ * basicScaledPart ε b ω C t) := by
    simpa [x, T, θ] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 1
  have hx2 : x 2 = L + θ ^ 2 * basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + θ ^ 2 * basicScaledPart ε b ω C t) := by
    simpa [x, T, θ] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 2
  have hx3 : x 3 = L + θ ^ 3 * basicIntFactor ε b ω t /
      (basicTildeC ε b ω C + θ ^ 3 * basicScaledPart ε b ω C t) := by
    simpa [x, T, θ] using basicFirstOrderSol_shift ε b ω L C t hω hθ1 3
  have hg_eq : g = θ / (1 + θ + θ ^ 2) := by
    dsimp [g]; rw [hx0, hx1, hx2, hx3]
    exact basicRatioG_model_eq L (basicIntFactor_ne_zero ε b ω t) hC hθ_pos.ne' hθ1 hd0 hd1 hd2 hd3
  obtain ⟨hg_pos, hg_lt, _⟩ := (basicRatioG_bounds_of_theta_mem_Ioo θ).2 hθ_pos hθ_lt
  rw [← hg_eq] at hg_pos hg_lt
  have hθ_rec : basicExtractTheta g = θ := by
    rw [hg_eq]; exact basicExtractTheta_of_ratio (by linarith) hθ_lt hθ_pos.ne'
  have hL_rec : basicExtractL (basicExtractTheta g) (x 0) (x 1) (x 2) = L := by
    rw [hθ_rec]; exact (basictheo_extractL_exact L C t hω hθ1 hC hφ0 hφ1 hφ2).1
  exact ⟨hg_eq, hg_pos, hg_lt, hθ_rec, hL_rec⟩

/-- Combined three-point and four-point extraction theorem on the first-order extremum seeking
model: for $T = \frac{2\pi}{\omega}$, $\theta = e^{-\epsilon b T} \in (0, 1)$, and
$x_n = x(t + nT)$ along `basicFirstOrderSol`, both the known-$\theta$ three-point formula and the
unknown-$\theta$ four-point formula recover $\theta$ and $L$ on the nose. -/
theorem basictheo {ε b ω : ℝ} (L C t : ℝ)
    (hω : ω ≠ 0) (hratio : 0 < ε * b / ω) (hC : basicTildeC ε b ω C ≠ 0)
    (hφ0 : basicDenom ε b ω C t ≠ 0)
    (hφ1 : basicDenom ε b ω C (t + 2 * Real.pi / ω) ≠ 0)
    (hφ2 : basicDenom ε b ω C (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hφ3 : basicDenom ε b ω C (t + 3 * (2 * Real.pi / ω)) ≠ 0) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    let x : ℕ → ℝ := fun n ↦ basicFirstOrderSol ε b ω L C (t + (n : ℝ) * T)
    let g : ℝ := basicRatioG (x 0) (x 1) (x 2) (x 3)
    basicExtractL θ (x 0) (x 1) (x 2) = L ∧
      basicExtractL θ (x 0) (x 1) (x 2) = basicExtractL θ (x 1) (x 2) (x 3) ∧
      basicExtractTheta g = θ ∧
      basicExtractL (basicExtractTheta g) (x 0) (x 1) (x 2) = L := by
  intro T θ x g
  have hθ1 : θ ≠ 1 := (basicTheta_lt_one hratio).ne
  have ⟨hL1, hL2⟩ := basictheo_extractL_exact L C t hω hθ1 hC hφ0 hφ1 hφ2
  have ⟨_, _, _, hθ_rec, hL_rec⟩ :=
    basictheo_extractTheta_exact L C t hω hratio hC hφ0 hφ1 hφ2 hφ3
  exact ⟨hL1, hL2 hφ3, hθ_rec, hL_rec⟩

/-- Concrete simulation-benchmark non-vacuity witness for the basic extremum seeking model
($\epsilon = \frac{1}{100}$, $b = 2$, $T = 3$, $\omega = \frac{2\pi}{3}$, $L = 0$, $C = 200$):
for every $t \ge 0$, `basicFirstOrderSol (1/100) 2 (2 * Real.pi / 3) 0 200` has strictly positive
denominators $\varphi(t) > 0$ and asymptotic constant $\tilde{C} > 0$, solves the first-order
Bernoulli ODE, and its four period samples at $t, t+3, t+6, t+9$ recover the exact decay factor
$\theta = e^{-6/100}$ and extremum $L = 0$. -/
theorem basictheo_simulation_witness :
    let ε : ℝ := 1 / 100
    let b : ℝ := 2
    let T : ℝ := 3
    let ω : ℝ := 2 * Real.pi / 3
    let L : ℝ := 0
    let C : ℝ := 200
    let θ : ℝ := basicTheta ε b ω
    let x : ℝ → ℝ := basicFirstOrderSol ε b ω L C
    θ = Real.exp (-6 / 100) ∧
      0 < basicTildeC ε b ω C ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < basicDenom ε b ω C t ∧
          x t ≠ 0 ∧
          deriv x t + ε * b * (1 - Real.cos (2 * ω * t)) * x t +
            b * x t ^ 2 * Real.sin (ω * t) = 0 ∧
          basicExtractTheta (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))) =
            θ ∧
          basicExtractL
            (basicExtractTheta (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
            (x t) (x (t + T)) (x (t + 2 * T)) = L) := by
  intro ε b T ω L C θ x
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hb : 0 < b := by dsimp [b]; norm_num
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hθ_eq : θ = Real.exp (-6 / 100) := by
    dsimp [θ, ε, b, ω]; rw [basicTheta_def]; congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hC_bound : 1 / ε * Real.exp (ε * b / (2 * ω)) < C := by
    have hexp_arg : ε * b / (2 * ω) < 1 / 2 := by
      dsimp [ε, b, ω]; rw [div_lt_iff₀ (by positivity)]; linarith [Real.two_le_pi]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 := by
        rw [← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hmul
    have hexp_lt : Real.exp (ε * b / (2 * ω)) < 2 :=
      (Real.exp_lt_exp.mpr hexp_arg).trans_le hexp_half
    dsimp [ε, C] at hexp_lt ⊢; linarith
  have htildeC_pos : 0 < basicTildeC ε b ω C := basicTildeC_pos_of_large_C hε hb hω hC_bound
  refine ⟨hθ_eq, htildeC_pos, fun t ht ↦ ?_⟩
  have hT_eq : 2 * Real.pi / ω = T := by
    dsimp [ω, T]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  have hφ0_pos : 0 < basicDenom ε b ω C t := basicDenom_pos_of_large_C hε hb hω hC_bound ht
  have hφ1_pos : 0 < basicDenom ε b ω C (t + 2 * Real.pi / ω) := by
    rw [hT_eq]; exact basicDenom_pos_of_large_C hε hb hω hC_bound (by dsimp [T]; linarith)
  have hφ2_pos : 0 < basicDenom ε b ω C (t + 2 * (2 * Real.pi / ω)) := by
    rw [hT_eq]; exact basicDenom_pos_of_large_C hε hb hω hC_bound (by dsimp [T]; linarith)
  have hφ3_pos : 0 < basicDenom ε b ω C (t + 3 * (2 * Real.pi / ω)) := by
    rw [hT_eq]; exact basicDenom_pos_of_large_C hε hb hω hC_bound (by dsimp [T]; linarith)
  have hbern := basicFirstOrderSol_solves_bernoulli ε b hω.ne' L C hφ0_pos.ne'
  dsimp [L] at hbern; simp only [sub_zero] at hbern
  have hratio : 0 < ε * b / ω := div_pos (mul_pos hε hb) hω
  obtain ⟨_, _, hθ_rec, hL_rec⟩ := basictheo L C t hω.ne' hratio htildeC_pos.ne'
    hφ0_pos.ne' hφ1_pos.ne' hφ2_pos.ne' hφ3_pos.ne'
  dsimp only at hθ_rec hL_rec
  have hx0 : basicFirstOrderSol ε b ω L C (t + (0 : ℕ) * (2 * Real.pi / ω)) = x t := by
    dsimp [x]; simp
  have hx1 : basicFirstOrderSol ε b ω L C (t + (1 : ℕ) * (2 * Real.pi / ω)) = x (t + T) := by
    dsimp [x]; rw [hT_eq]; simp
  have hx2 : basicFirstOrderSol ε b ω L C (t + (2 : ℕ) * (2 * Real.pi / ω)) = x (t + 2 * T) := by
    dsimp [x]; rw [hT_eq]
  have hx3 : basicFirstOrderSol ε b ω L C (t + (3 : ℕ) * (2 * Real.pi / ω)) = x (t + 3 * T) := by
    dsimp [x]; rw [hT_eq]
  rw [hx0, hx1, hx2, hx3] at hθ_rec hL_rec
  exact ⟨hφ0_pos, hbern.1, hbern.2, hθ_rec, hL_rec⟩

end Papers.arxiv_2203_11696
