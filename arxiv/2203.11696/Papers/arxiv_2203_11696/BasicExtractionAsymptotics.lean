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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_11696.BasicAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reciprocal Cross-Ratio Identities and $\mathcal{O}(\epsilon^4)$ Bounds for Extremum Seeking

This module establishes the exact algebraic reciprocal identities, the $\mathcal{O}(\epsilon^4)$
four-point cross-ratio approximation for Proposition III.1, and the
reusable pointwise three-point and four-point extraction error bounds of Metsch, Neuhauser,
Jouffroy, Laleg-Kirati, and Reger, *Accelerating Extremum Seeking Convergence by Richardson
Extrapolation Methods* (`arXiv:2203.11696v1`), on genuine solutions of the full noiseless
Riccati ODE (Eq. (7), ) across both non-crossing regimes $y_0 > 0$ and
$-\frac{\omega}{2b} < y_0 < 0$ (plus modular expansion-based entrypoints usable at the boundary
$y_0 = -\frac{\omega}{2b}$), under standard Lean axioms. The downstream
$\mathcal{O}(\epsilon^3)$ decay-multiplier extraction, $\mathcal{O}(\epsilon^2)$ limit
extraction, and Section IV.B noisy-loop Grönwall bounds are proved in
`Papers.arxiv_2203_11696.BasicNoisyExtraction`.

## Main declarations

- `Papers.arxiv_2203_11696.basicRatioG_inv_eq`,
  `Papers.arxiv_2203_11696.one_sub_three_mul_ratio_eq`,
  `Papers.arxiv_2203_11696.one_sub_three_mul_basicRatioG_inv_eq`, and
  `Papers.arxiv_2203_11696.basicExtractL_inv_sub_eq`: exact algebraic reciprocal formulas
  expressing the four-point cross-ratio $g$, the discriminant $1 - 3g$, and the three-point
  extraction error $\hat{L} - L$ in terms of forward differences of $z_k = (x_k - L)^{-1}$.
- `Papers.arxiv_2203_11696.basicTheta_small_eps_bounds`,
  `Papers.arxiv_2203_11696.basic_riccati_sample_estimates_of_expansion`, and
  `Papers.arxiv_2203_11696.basic_riccati_sample_estimates`: uniform small-$\epsilon$ sample
  and signed finite-difference estimates from a 5th-order reciprocal expansion and for
  solutions of `IsBasicRiccatiSolOn`.
- `Papers.arxiv_2203_11696.basictheo_riccati_ratio_sub_model_isBigO_of_estimates` and
  `Papers.arxiv_2203_11696.basictheo_riccati_ratio_sub_model_isBigO`:
  $\mathcal{O}(\epsilon^4)$ cross-ratio approximation $g - \theta / (1 + \theta + \theta^2)$ as
  $\epsilon \to 0^+$.
- `Papers.arxiv_2203_11696.extractTheta_sub_model_bound`,
  `Papers.arxiv_2203_11696.extractL_denom_pos_and_sub_bound`,
  `Papers.arxiv_2203_11696.small_quad_bound`, and
  `Papers.arxiv_2203_11696.extractTheta_pointwise_cube_bound`: reusable pointwise bounds for
  the four-point decay extractor $\hat{\theta}$ and three-point limit extractor $\hat{L}$.

## Source correspondence
- Section III.A, Proposition III.1 and Equations (7), (10)–(13).

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Exact Reciprocal Algebraic Identities -/

/-- Reciprocal cross-ratio identity: for $z_0, z_1, z_2, z_3 \neq 0$,
$g(L + z_0^{-1}, L + z_1^{-1}, L + z_2^{-1}, L + z_3^{-1}) =
\frac{(z_1 - z_0)(z_3 - z_2)}{(z_2 - z_1)(z_3 - z_0)}$. -/
theorem basicRatioG_inv_eq (L : ℝ) {z₀ z₁ z₂ z₃ : ℝ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    basicRatioG (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) (L + z₃⁻¹) =
      ((z₁ - z₀) * (z₃ - z₂)) / ((z₂ - z₁) * (z₃ - z₀)) := by
  rw [basicRatioG_def]
  by_cases h21 : z₂ - z₁ = 0
  · have h12 : L + z₁⁻¹ - (L + z₂⁻¹) = 0 := by
      have heq : z₁ = z₂ := by linarith
      rw [heq, sub_self]
    simp [h21, h12]
  by_cases h30 : z₃ - z₀ = 0
  · have h03 : L + z₀⁻¹ - (L + z₃⁻¹) = 0 := by
      have heq : z₀ = z₃ := by linarith
      rw [heq, sub_self]
    simp [h30, h03]
  have hden : (L + z₁⁻¹ - (L + z₂⁻¹)) * (L + z₀⁻¹ - (L + z₃⁻¹)) ≠ 0 := by
    have h12 : L + z₁⁻¹ - (L + z₂⁻¹) = (z₂ - z₁) / (z₁ * z₂) := by field_simp; ring
    have h03 : L + z₀⁻¹ - (L + z₃⁻¹) = (z₃ - z₀) / (z₀ * z₃) := by field_simp; ring
    rw [h12, h03]
    exact mul_ne_zero (div_ne_zero h21 (mul_ne_zero hz₁ hz₂))
      (div_ne_zero h30 (mul_ne_zero hz₀ hz₃))
  rw [div_eq_div_iff hden (mul_ne_zero h21 h30)]
  field_simp; ring

/-- Exact second-difference cancellation identity for $1 - 3g$:
$1 - 3 \frac{u_0 u_2}{u_1(u_0 + u_1 + u_2)} =
\frac{-2 u_1 (u_2 - 2 u_1 + u_0) + 3 (u_1 - u_0)(u_2 - u_1)}{u_1 (u_0 + u_1 + u_2)}$. -/
theorem one_sub_three_mul_ratio_eq {u₀ u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hsum : u₀ + u₁ + u₂ ≠ 0) :
    1 - 3 * ((u₀ * u₂) / (u₁ * (u₀ + u₁ + u₂))) =
      (-2 * u₁ * (u₂ - 2 * u₁ + u₀) + 3 * (u₁ - u₀) * (u₂ - u₁)) /
        (u₁ * (u₀ + u₁ + u₂)) := by
  have hden : u₁ * (u₀ + u₁ + u₂) ≠ 0 := mul_ne_zero hu₁ hsum
  field_simp; ring

/-- Reciprocal cross-ratio form of $1 - 3g$ in terms of scaled forward differences
$u_k = (z_{k+1} - z_k) / \epsilon$. -/
theorem one_sub_three_mul_basicRatioG_inv_eq (L : ℝ) {ε z₀ z₁ z₂ z₃ : ℝ}
    (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hu₁ : (z₂ - z₁) / ε ≠ 0)
    (hsum : (z₁ - z₀) / ε + (z₂ - z₁) / ε + (z₃ - z₂) / ε ≠ 0) :
    let u₀ : ℝ := (z₁ - z₀) / ε
    let u₁ : ℝ := (z₂ - z₁) / ε
    let u₂ : ℝ := (z₃ - z₂) / ε
    1 - 3 * basicRatioG (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) (L + z₃⁻¹) =
      (-2 * u₁ * (u₂ - 2 * u₁ + u₀) + 3 * (u₁ - u₀) * (u₂ - u₁)) /
        (u₁ * (u₀ + u₁ + u₂)) := by
  intro u₀ u₁ u₂
  have hg : basicRatioG (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) (L + z₃⁻¹) =
      (u₀ * u₂) / (u₁ * (u₀ + u₁ + u₂)) := by
    rw [basicRatioG_inv_eq L hz₀ hz₁ hz₂ hz₃]
    have h12 : z₂ - z₁ ≠ 0 := fun h ↦ hu₁ (by simp [h])
    have h30 : z₃ - z₀ ≠ 0 := fun h ↦ hsum (by
      have hz : (z₁ - z₀) / ε + (z₂ - z₁) / ε + (z₃ - z₂) / ε = (z₃ - z₀) / ε := by
        field_simp; ring
      rw [hz, h, zero_div])
    have hden : u₁ * (u₀ + u₁ + u₂) ≠ 0 := mul_ne_zero hu₁ hsum
    rw [div_eq_div_iff (mul_ne_zero h12 h30) hden]
    dsimp [u₀, u₁, u₂]; field_simp [hε]; ring
  rw [hg]; exact one_sub_three_mul_ratio_eq hu₁ hsum

/-- Exact reciprocal error identity for the three-point limit extractor:
for $z_0, z_1, z_2 \neq 0$, $d_0 = z_1 - z_0$, $d_1 = z_2 - z_1$, and nonzero denominator,
$\mathrm{basicExtractL}\ \hat{\theta}\ (L + z_0^{-1})\ (L + z_1^{-1})\ (L + z_2^{-1}) - L =
\frac{d_0 - \hat{\theta} d_1}{(d_0 + d_1) d_0 + z_0 (d_0 - \hat{\theta} d_1)}$. -/
theorem basicExtractL_inv_sub_eq (L θhat : ℝ) {z₀ z₁ z₂ : ℝ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hden : ((z₁ - z₀) + (z₂ - z₁)) * (z₁ - z₀) +
      z₀ * ((z₁ - z₀) - θhat * (z₂ - z₁)) ≠ 0) :
    let d₀ : ℝ := z₁ - z₀
    let d₁ : ℝ := z₂ - z₁
    basicExtractL θhat (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) - L =
      (d₀ - θhat * d₁) / ((d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁)) := by
  intro d₀ d₁
  have hD : (L + z₀⁻¹) - (1 + θhat) * (L + z₁⁻¹) + θhat * (L + z₂⁻¹) =
      ((d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁)) / (z₀ * z₁ * z₂) := by
    dsimp [d₀, d₁]; field_simp; ring
  have hD_ne : (L + z₀⁻¹) - (1 + θhat) * (L + z₁⁻¹) + θhat * (L + z₂⁻¹) ≠ 0 := by
    rw [hD]; exact div_ne_zero hden (mul_ne_zero (mul_ne_zero hz₀ hz₁) hz₂)
  rw [basicExtractL_def, div_sub' hD_ne, div_eq_div_iff hD_ne hden, hD]
  dsimp [d₀, d₁]; field_simp [hz₀, hz₁, hz₂]; ring

/-! ### Part 2: Small-$\epsilon$ Parameter Bounds, Cross-Ratio, and $\theta$ Extraction -/

/-- Elementary small-$\epsilon$ bounds for $\theta = e^{-\epsilon b T}$ when
$b T \epsilon \le \frac{1}{2}$. -/
theorem basicTheta_small_eps_bounds {ε b ω : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hω : 0 < ω) (hsmall : b * (2 * Real.pi / ω) * ε ≤ 1 / 2) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    1 / 2 ≤ θ ∧ θ < 1 ∧ 1 - θ ≤ b * T * ε ∧ b * T * ε / 2 ≤ 1 - θ ∧
      1 < θ⁻¹ ∧ θ⁻¹ ≤ 2 ∧ θ⁻¹ - 1 ≤ 2 * b * T * ε := by
  intro T θ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hθ_pos : 0 < θ := basicTheta_pos ε b ω
  have hθ_lt : θ < 1 := basicTheta_lt_one (div_pos (mul_pos hε hb) hω)
  have h_le : 1 - b * T * ε ≤ θ := by
    have h1 := Real.add_one_le_exp (-(b * T * ε))
    have heq : Real.exp (-(b * T * ε)) = θ := by
      dsimp [θ, T]; rw [basicTheta_def]; congr 1; ring
    linarith
  have h_half : 1 / 2 ≤ θ := by linarith
  have h_inv_ge : 1 + b * T * ε ≤ θ⁻¹ := by
    have h1 := Real.add_one_le_exp (b * T * ε)
    have heq : θ⁻¹ = Real.exp (b * T * ε) := by
      dsimp [θ, T]; rw [basicTheta_def, ← Real.exp_neg]; congr 1; ring
    linarith
  have h_inv_gt1 : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθ_pos, hθ_lt⟩
  have h_inv_le2 : θ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hθ_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_one_sub_lo : b * T * ε / 2 ≤ 1 - θ := by
    have hprod : θ * (1 + b * T * ε) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left h_inv_ge hθ_pos.le
      rwa [mul_inv_cancel₀ hθ_pos.ne'] at h
    have h1 : b * T * ε ≤ (1 - θ) * (1 + b * T * ε) := by nlinarith
    have h2 : (1 - θ) * (1 + b * T * ε) ≤ (1 - θ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hθ_lt.le)
    linarith
  have h_inv_sub : θ⁻¹ - 1 ≤ 2 * b * T * ε := by
    have heq : θ⁻¹ - 1 = (1 - θ) / θ := by field_simp [hθ_pos.ne']
    rw [heq, div_le_iff₀ hθ_pos]
    nlinarith
  exact ⟨h_half, hθ_lt, by linarith, h_one_sub_lo, h_inv_gt1, h_inv_le2, h_inv_sub⟩

private noncomputable def sup4 (s_loc : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  max |f (s_loc 0)| (max |f (s_loc 1)| (max |f (s_loc 2)| |f (s_loc 3)|))

private theorem sup4_nonneg (s_loc : ℕ → ℝ) (f : ℝ → ℝ) : 0 ≤ sup4 s_loc f :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private theorem sup4_le (s_loc : ℕ → ℝ) (f : ℝ → ℝ) {k : ℕ} (hk : k ≤ 3) :
    |f (s_loc k)| ≤ sup4 s_loc f := by
  dsimp [sup4]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

private theorem abs_zε_le_Mz {b ω c₀ ε CB C5 M0 M1 MB2 MW2 MW3 MW4 : ℝ}
    {s_loc : ℕ → ℝ} {zε : ℕ → ℝ}
    (hCB_nn : 0 ≤ CB) (hC5_nn : 0 ≤ C5) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (h0 : ∀ k ≤ 3, |basicZ0 b ω c₀ (s_loc k)| ≤ M0)
    (h1 : ∀ k ≤ 3, |basicZ1 b ω c₀ (s_loc k)| ≤ M1)
    (hb2 : ∀ k ≤ 3, |basicZB2 b ω c₀ (s_loc k)| ≤ MB2)
    (hw2 : ∀ k ≤ 3, |basicW2 b ω c₀ (s_loc k)| ≤ MW2)
    (hw3 : ∀ k ≤ 3, |basicW3 b ω c₀ (s_loc k)| ≤ MW3)
    (hw4 : ∀ k ≤ 3, |basicW4 b ω c₀ (s_loc k)| ≤ MW4)
    (hRB : ∀ k ≤ 3, |basicBernoulliZ ε b ω c₀ (s_loc k) -
      (basicZ0 b ω c₀ (s_loc k) + ε * basicZ1 b ω c₀ (s_loc k) +
        ε ^ 2 * basicZB2 b ω c₀ (s_loc k))| ≤ CB * ε ^ 3)
    (hR5 : ∀ k ≤ 3, |zε k - (basicBernoulliZ ε b ω c₀ (s_loc k) +
      ε ^ 2 * basicW2 b ω c₀ (s_loc k) + ε ^ 3 * basicW3 b ω c₀ (s_loc k) +
      ε ^ 4 * basicW4 b ω c₀ (s_loc k))| ≤ C5 * ε ^ 5)
    {k : ℕ} (hk : k ≤ 3) :
    |zε k| ≤ M0 + M1 + MB2 + CB + MW2 + MW3 + MW4 + C5 := by
  set zB := basicBernoulliZ ε b ω c₀ (s_loc k)
  set z0 := basicZ0 b ω c₀ (s_loc k)
  set z1 := basicZ1 b ω c₀ (s_loc k)
  set zB2 := basicZB2 b ω c₀ (s_loc k)
  set w2 := basicW2 b ω c₀ (s_loc k)
  set w3 := basicW3 b ω c₀ (s_loc k)
  set w4 := basicW4 b ω c₀ (s_loc k)
  set RB := zB - (z0 + ε * z1 + ε ^ 2 * zB2)
  set R5 := zε k - (zB + ε ^ 2 * w2 + ε ^ 3 * w3 + ε ^ 4 * w4)
  have hid : zε k = z0 + ε * z1 + ε ^ 2 * zB2 + RB +
      ε ^ 2 * w2 + ε ^ 3 * w3 + ε ^ 4 * w4 + R5 := by dsimp [RB, R5]; ring
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ M c : ℝ, |c| ≤ M → |ε ^ n * c| ≤ M := fun n hn M c hc ↦ by
    rw [abs_mul, abs_of_pos (pow_pos hε_pos n)]
    exact (mul_le_mul (pow_le_one₀ hε_pos.le hε_le_one) hc (abs_nonneg _) zero_le_one).trans
      (one_mul _).le
  have h1' : |ε * z1| ≤ M1 := by simpa using hpow 1 (by omega) M1 z1 (h1 k hk)
  have h2' := hpow 2 (by omega) MB2 zB2 (hb2 k hk)
  have hrb : |RB| ≤ CB :=
    (hRB k hk).trans (mul_le_of_le_one_right hCB_nn (pow_le_one₀ hε_pos.le hε_le_one))
  have hw2' := hpow 2 (by omega) MW2 w2 (hw2 k hk)
  have hw3' := hpow 3 (by omega) MW3 w3 (hw3 k hk)
  have hw4' := hpow 4 (by omega) MW4 w4 (hw4 k hk)
  have hr5 : |R5| ≤ C5 :=
    (hR5 k hk).trans (mul_le_of_le_one_right hC5_nn (pow_le_one₀ hε_pos.le hε_le_one))
  rw [hid]
  have t1 := (abs_add_le _ _).trans (add_le_add (h0 k hk) h1')
  have t2 := (abs_add_le _ _).trans (add_le_add t1 h2')
  have t3 := (abs_add_le _ _).trans (add_le_add t2 hrb)
  have t4 := (abs_add_le _ _).trans (add_le_add t3 hw2')
  have t5 := (abs_add_le _ _).trans (add_le_add t4 hw3')
  have t6 := (abs_add_le _ _).trans (add_le_add t5 hw4')
  exact (abs_add_le _ _).trans (add_le_add t6 hr5)

private theorem basic_riccati_pointwise_hd_step {b ω t c₀ ε C5 MW4 : ℝ}
    (hω : 0 < ω) (hC5_nn : 0 ≤ C5) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hw4_bd : ∀ k : ℕ, k ≤ 3 → |basicW4 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω))| ≤ MW4)
    {zε : ℕ → ℝ}
    (hR5_bd : ∀ k : ℕ, k ≤ 3 →
      |zε k - (basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 2 * basicW2 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 3 * basicW3 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 4 * basicW4 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)))| ≤ C5 * ε ^ 5) :
    let T : ℝ := 2 * Real.pi / ω
    let zB := fun k : ℕ ↦ basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)
    let u := fun k : ℕ ↦ (zε (k + 1) - zε k) / ε
    let v := fun k : ℕ ↦ (zB (k + 1) - zB k) / ε
    ∀ k ≤ 1, |(u (k + 1) - u k) - (v (k + 1) - v k)| ≤ (4 * MW4 + 4 * C5) * ε ^ 3 := by
  intro T zB u v k hk
  let s_loc := fun j : ℕ ↦ t + (j : ℝ) * T
  let w2 := fun j : ℕ ↦ basicW2 b ω c₀ (s_loc j)
  let w3 := fun j : ℕ ↦ basicW3 b ω c₀ (s_loc j)
  let w4 := fun j : ℕ ↦ basicW4 b ω c₀ (s_loc j)
  let R5 := fun j : ℕ ↦ zε j - (zB j + ε ^ 2 * w2 j + ε ^ 3 * w3 j + ε ^ 4 * w4 j)
  have hw4_le : ∀ j : ℕ, j ≤ 3 → |w4 j| ≤ MW4 := fun j hj ↦ hw4_bd j hj
  have hR5_le : ∀ j : ℕ, j ≤ 3 → |R5 j| ≤ C5 * ε ^ 5 := fun j hj ↦ hR5_bd j hj
  have hw2_per : ∀ j : ℕ, w2 (j + 1) - w2 j = 0 := fun j ↦ by
    have hs : s_loc (j + 1) = s_loc j + T := by dsimp [s_loc, T]; push_cast; ring
    dsimp [w2]; rw [hs]; dsimp [T]; rw [basicW2_add_period b hω.ne' c₀ (s_loc j), sub_self]
  have hw3_per : ∀ j : ℕ, w3 (j + 1) - w3 j = basicW3 b ω c₀ (t + T) - basicW3 b ω c₀ t :=
    fun j ↦ by dsimp [w3, s_loc, T]; exact basicW3_diff_add_nat_mul_period b hω.ne' c₀ t j
  have huv_diff : ∀ j : ℕ, u j - v j = ε ^ 2 * (basicW3 b ω c₀ (t + T) - basicW3 b ω c₀ t) +
      ε ^ 3 * (w4 (j + 1) - w4 j) + (R5 (j + 1) - R5 j) / ε := fun j ↦ by
    have hdz : (zε (j + 1) - zε j) - (zB (j + 1) - zB j) =
        ε ^ 2 * (w2 (j + 1) - w2 j) + ε ^ 3 * (w3 (j + 1) - w3 j) +
        ε ^ 4 * (w4 (j + 1) - w4 j) + (R5 (j + 1) - R5 j) := by dsimp [R5]; ring
    rw [hw2_per j, hw3_per j, mul_zero, zero_add] at hdz
    dsimp [u, v]; rw [← sub_div, hdz]; field_simp [hε_pos.ne']
  have heq : (u (k + 1) - u k) - (v (k + 1) - v k) =
      ε ^ 3 * ((w4 (k + 2) - w4 (k + 1)) - (w4 (k + 1) - w4 k)) +
        ((R5 (k + 2) - R5 (k + 1)) - (R5 (k + 1) - R5 k)) / ε := by
    have h_sub : (u (k + 1) - v (k + 1)) - (u k - v k) =
        ε ^ 3 * ((w4 (k + 2) - w4 (k + 1)) - (w4 (k + 1) - w4 k)) +
          ((R5 (k + 2) - R5 (k + 1)) - (R5 (k + 1) - R5 k)) / ε := by
      rw [huv_diff (k + 1), huv_diff k]; ring
    linarith only [h_sub]
  rw [heq]
  have hw4_sub : ∀ j ≤ 2, |w4 (j + 1) - w4 j| ≤ 2 * MW4 := fun j hj ↦
    (abs_sub _ _).trans (by linarith only [hw4_le (j + 1) (by omega), hw4_le j (by omega)])
  have hw4_b : |ε ^ 3 * ((w4 (k + 2) - w4 (k + 1)) - (w4 (k + 1) - w4 k))| ≤ 4 * MW4 * ε ^ 3 := by
    rw [abs_mul, abs_of_pos (pow_pos hε_pos 3)]
    have hsub : |(w4 (k + 2) - w4 (k + 1)) - (w4 (k + 1) - w4 k)| ≤ 4 * MW4 :=
      (abs_sub _ _).trans (by linarith only [hw4_sub (k + 1) (by omega), hw4_sub k (by omega)])
    exact (mul_le_mul_of_nonneg_left hsub (pow_pos hε_pos 3).le).trans_eq (by ring)
  have hr5_sub : ∀ j ≤ 2, |R5 (j + 1) - R5 j| ≤ 2 * C5 * ε ^ 5 := fun j hj ↦
    (abs_sub _ _).trans (by linarith only [hR5_le (j + 1) (by omega), hR5_le j (by omega)])
  have hr5_b : |((R5 (k + 2) - R5 (k + 1)) - (R5 (k + 1) - R5 k)) / ε| ≤ 4 * C5 * ε ^ 3 := by
    rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
    have hsub : |(R5 (k + 2) - R5 (k + 1)) - (R5 (k + 1) - R5 k)| ≤ 4 * C5 * ε ^ 5 :=
      (abs_sub _ _).trans (by linarith only [hr5_sub (k + 1) (by omega), hr5_sub k (by omega)])
    have hpow : ε ^ 5 ≤ ε ^ 4 := by nlinarith only [pow_pos hε_pos 4, hε_le_one]
    calc |(R5 (k + 2) - R5 (k + 1)) - (R5 (k + 1) - R5 k)| ≤ 4 * C5 * ε ^ 5 := hsub
      _ ≤ 4 * C5 * ε ^ 4 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hC5_nn)
      _ = 4 * C5 * ε ^ 3 * ε := by ring
  exact ((abs_add_le _ _).trans (add_le_add hw4_b hr5_b)).trans_eq (by ring)

private theorem basic_riccati_pointwise_h2_num {b ω t c₀ c₁ sgn ε C5 MW4 : ℝ}
    (hω : 0 < ω) (hc₁_abs_pos : 0 < |c₁|) (hsgn_abs : |sgn| = 1) (hC5_nn : 0 ≤ C5)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (h1θ_le : 1 - basicTheta ε b ω ≤ b * (2 * Real.pi / ω) * ε)
    (hθ_pos : 0 < basicTheta ε b ω) (hθ_lt : basicTheta ε b ω < 1)
    (hw4_bd : ∀ k : ℕ, k ≤ 3 → |basicW4 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω))| ≤ MW4)
    {zε : ℕ → ℝ}
    (hR5_bd : ∀ k : ℕ, k ≤ 3 →
      |zε k - (basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 2 * basicW2 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 3 * basicW3 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)) +
        ε ^ 4 * basicW4 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω)))| ≤ C5 * ε ^ 5)
    (hber_rel : basicBernoulliZ ε b ω c₀ (t + 2 * Real.pi / ω) - basicBernoulliZ ε b ω c₀ t -
      basicTheta ε b ω * (basicBernoulliZ ε b ω c₀ (t + 2 * (2 * Real.pi / ω)) -
        basicBernoulliZ ε b ω c₀ (t + 2 * Real.pi / ω)) = 0)
    (hu1_lo : |c₁| / 4 ≤ sgn * ((zε 2 - zε 1) / ε))
    (hu1_hi : sgn * ((zε 2 - zε 1) / ε) ≤ 7 * |c₁|) :
    let T : ℝ := 2 * Real.pi / ω
    let c₃ : ℝ := basicW3 b ω c₀ (t + T) - basicW3 b ω c₀ t
    let Cnum : ℝ := b * T * |c₃| + 4 * MW4 + 4 * C5
    |(((zε 3 - zε 2) / ε) - 2 * ((zε 2 - zε 1) / ε) + ((zε 1 - zε 0) / ε)) -
      (((basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε) -
        2 * ((basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε) +
        ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε))| ≤
      8 * C5 * ε ^ 4 ∧
    ∀ θhat : ℝ,
      |(zε 1 - zε 0) - θhat * (zε 2 - zε 1)| ≤
        Cnum * ε ^ 4 + |basicTheta ε b ω - θhat| * (7 * |c₁| * ε) := by
  intro T c₃ Cnum
  let s_loc := fun k : ℕ ↦ t + (k : ℝ) * T
  let w2 := fun k : ℕ ↦ basicW2 b ω c₀ (s_loc k)
  let w3 := fun k : ℕ ↦ basicW3 b ω c₀ (s_loc k)
  let w4 := fun k : ℕ ↦ basicW4 b ω c₀ (s_loc k)
  let zB := fun k : ℕ ↦ basicBernoulliZ ε b ω c₀ (s_loc k)
  let dz := fun k : ℕ ↦ zε (k + 1) - zε k
  let dzB := fun k : ℕ ↦ zB (k + 1) - zB k
  let u := fun k : ℕ ↦ dz k / ε
  let v := fun k : ℕ ↦ dzB k / ε
  let R5 := fun k : ℕ ↦ zε k - (zB k + ε ^ 2 * w2 k + ε ^ 3 * w3 k + ε ^ 4 * w4 k)
  have hw4_le : ∀ k : ℕ, k ≤ 3 → |w4 k| ≤ MW4 := fun k hk ↦ hw4_bd k hk
  have hR5_le : ∀ k : ℕ, k ≤ 3 → |R5 k| ≤ C5 * ε ^ 5 := fun k hk ↦ hR5_bd k hk
  have hs0 : s_loc 0 = t := by simp [s_loc]
  have hs1 : s_loc 1 = t + T := by simp [s_loc]
  have hs2 : s_loc 2 = t + 2 * T := by dsimp [s_loc]
  have hs3 : s_loc 3 = t + 3 * T := by dsimp [s_loc]
  have hw2_per : ∀ k : ℕ, w2 (k + 1) - w2 k = 0 := fun k ↦ by
    have hs : s_loc (k + 1) = s_loc k + T := by dsimp [s_loc, T]; push_cast; ring
    dsimp [w2]; rw [hs]; dsimp [T]; rw [basicW2_add_period b hω.ne' c₀ (s_loc k), sub_self]
  have hw3_per : ∀ k : ℕ, w3 (k + 1) - w3 k = c₃ := fun k ↦ by
    dsimp [w3, c₃, s_loc, T]; exact basicW3_diff_add_nat_mul_period b hω.ne' c₀ t k
  have huv_diff : ∀ k : ℕ, u k - v k =
      ε ^ 2 * c₃ + ε ^ 3 * (w4 (k + 1) - w4 k) + (R5 (k + 1) - R5 k) / ε := fun k ↦ by
    have hdz : dz k - dzB k = ε ^ 2 * (w2 (k + 1) - w2 k) + ε ^ 3 * (w3 (k + 1) - w3 k) +
        ε ^ 4 * (w4 (k + 1) - w4 k) + (R5 (k + 1) - R5 k) := by dsimp [dz, dzB, R5]; ring
    rw [hw2_per k, hw3_per k, mul_zero, zero_add] at hdz
    dsimp [u, v]; rw [← sub_div, hdz]; field_simp [hε_pos.ne']
  have h2_step : |(u 2 - 2 * u 1 + u 0) - (v 2 - 2 * v 1 + v 0)| ≤ 8 * C5 * ε ^ 4 := by
    have hw4_3 : (w4 3 - w4 2) - 2 * (w4 2 - w4 1) + (w4 1 - w4 0) = 0 := by
      dsimp [w4]; rw [hs3, hs2, hs1, hs0]; exact basicW4_third_diff b hω.ne' c₀ t
    have heq : (u 2 - 2 * u 1 + u 0) - (v 2 - 2 * v 1 + v 0) =
        ((R5 3 - R5 2) - 2 * (R5 2 - R5 1) + (R5 1 - R5 0)) / ε := by
      have hcomb : (u 2 - v 2) - 2 * (u 1 - v 1) + (u 0 - v 0) =
          ε ^ 3 * ((w4 3 - w4 2) - 2 * (w4 2 - w4 1) + (w4 1 - w4 0)) +
            ((R5 3 - R5 2) - 2 * (R5 2 - R5 1) + (R5 1 - R5 0)) / ε := by
        rw [huv_diff 2, huv_diff 1, huv_diff 0]; ring
      rw [hw4_3, mul_zero, zero_add] at hcomb
      linarith only [hcomb]
    rw [heq, abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
    have ha : |R5 3 - R5 2| ≤ 2 * C5 * ε ^ 5 :=
      (abs_sub _ _).trans (by linarith only [hR5_le 3 (by omega), hR5_le 2 (by omega)])
    have hb' : |2 * (R5 2 - R5 1)| ≤ 4 * C5 * ε ^ 5 := by
      rw [abs_mul, abs_two]
      have hsub : |R5 2 - R5 1| ≤ 2 * C5 * ε ^ 5 :=
        (abs_sub _ _).trans (by linarith only [hR5_le 2 (by omega), hR5_le 1 (by omega)])
      exact (mul_le_mul_of_nonneg_left hsub zero_le_two).trans_eq (by ring)
    have hc' : |R5 1 - R5 0| ≤ 2 * C5 * ε ^ 5 :=
      (abs_sub _ _).trans (by linarith only [hR5_le 1 (by omega), hR5_le 0 (by omega)])
    have htri : |(R5 3 - R5 2) - 2 * (R5 2 - R5 1) + (R5 1 - R5 0)| ≤ 8 * C5 * ε ^ 5 :=
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb')) hc')).trans_eq
        (by ring)
    exact htri.trans_eq (by ring)
  refine ⟨?_, fun θhat ↦ ?_⟩
  · simpa [u, v, dz, dzB, zB, hs3, hs2, hs1, hs0] using h2_step
  · have heq : dz 0 - θhat * dz 1 =
        (dzB 0 - basicTheta ε b ω * dzB 1) + ε ^ 3 * (1 - basicTheta ε b ω) * c₃ +
          ε ^ 4 * ((w4 1 - w4 0) - basicTheta ε b ω * (w4 2 - w4 1)) +
          ((R5 1 - R5 0) - basicTheta ε b ω * (R5 2 - R5 1)) +
          (basicTheta ε b ω - θhat) * (ε * u 1) := by
      have h1 : ε * u 1 = dz 1 := by dsimp [u]; field_simp [hε_pos.ne']
      have hd : ∀ k : ℕ, dz k = dzB k + ε ^ 3 * c₃ + ε ^ 4 * (w4 (k + 1) - w4 k) +
          (R5 (k + 1) - R5 k) := fun k ↦ by
        have hm := congrArg (· * ε) (huv_diff k)
        dsimp [u, v] at hm; field_simp [hε_pos.ne'] at hm; linarith only [hm]
      rw [h1, hd 0, hd 1]; ring
    have hdzB_rel : dzB 0 - basicTheta ε b ω * dzB 1 = 0 := by
      dsimp [dzB, zB]; rw [hs2, hs1, hs0]; exact hber_rel
    rw [heq, hdzB_rel, zero_add]
    have ht1 : |ε ^ 3 * (1 - basicTheta ε b ω) * c₃| ≤ b * T * |c₃| * ε ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 3),
        abs_of_nonneg (sub_nonneg.mpr hθ_lt.le)]
      calc ε ^ 3 * (1 - basicTheta ε b ω) * |c₃| ≤ ε ^ 3 * (b * T * ε) * |c₃| := by gcongr
        _ = b * T * |c₃| * ε ^ 4 := by ring
    have ht2 : |ε ^ 4 * ((w4 1 - w4 0) - basicTheta ε b ω * (w4 2 - w4 1))| ≤
        4 * MW4 * ε ^ 4 := by
      rw [abs_mul, abs_of_pos (pow_pos hε_pos 4)]
      have h10 : |w4 1 - w4 0| ≤ 2 * MW4 :=
        (abs_sub _ _).trans (by linarith only [hw4_le 1 (by omega), hw4_le 0 (by omega)])
      have h21 : |w4 2 - w4 1| ≤ 2 * MW4 :=
        (abs_sub _ _).trans (by linarith only [hw4_le 2 (by omega), hw4_le 1 (by omega)])
      have hθ21 : |basicTheta ε b ω * (w4 2 - w4 1)| ≤ 2 * MW4 := by
        rw [abs_mul, abs_of_pos hθ_pos]
        exact (mul_le_mul hθ_lt.le h21 (abs_nonneg _) zero_le_one).trans (one_mul _).le
      exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h10 hθ21))
        (pow_pos hε_pos 4).le).trans_eq (by ring)
    have ht3 : |(R5 1 - R5 0) - basicTheta ε b ω * (R5 2 - R5 1)| ≤ 4 * C5 * ε ^ 4 := by
      have h10 : |R5 1 - R5 0| ≤ 2 * C5 * ε ^ 5 :=
        (abs_sub _ _).trans (by linarith only [hR5_le 1 (by omega), hR5_le 0 (by omega)])
      have h21 : |R5 2 - R5 1| ≤ 2 * C5 * ε ^ 5 :=
        (abs_sub _ _).trans (by linarith only [hR5_le 2 (by omega), hR5_le 1 (by omega)])
      have hθ21 : |basicTheta ε b ω * (R5 2 - R5 1)| ≤ 2 * C5 * ε ^ 5 := by
        rw [abs_mul, abs_of_pos hθ_pos]
        exact (mul_le_mul hθ_lt.le h21 (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have hpow : ε ^ 5 ≤ ε ^ 4 := by nlinarith only [pow_pos hε_pos 4, hε_le_one]
      calc |(R5 1 - R5 0) - basicTheta ε b ω * (R5 2 - R5 1)| ≤ 4 * C5 * ε ^ 5 :=
            (abs_sub _ _).trans (by linarith only [h10, hθ21])
        _ ≤ 4 * C5 * ε ^ 4 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hC5_nn)
    have ht4 : |(basicTheta ε b ω - θhat) * (ε * u 1)| ≤
        |basicTheta ε b ω - θhat| * (7 * |c₁| * ε) := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos]
      have hu1_abs : |u 1| ≤ 7 * |c₁| := by
        have h1 : |sgn * u 1| ≤ 7 * |c₁| :=
          abs_le.mpr ⟨by linarith only [hc₁_abs_pos, hu1_lo], hu1_hi⟩
        rwa [abs_mul, hsgn_abs, one_mul] at h1
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hu1_abs hε_pos.le).trans_eq (by ring)) (abs_nonneg _)
    have htri1 := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    exact ((abs_add_le _ _).trans (add_le_add htri1 ht4)).trans_eq (by dsimp [Cnum]; ring)

/-- Uniform small-$\epsilon$ sample and signed finite-difference estimates derived from any
5th-order reciprocal perturbation expansion of $x_\epsilon(s) - L$ on $[0, t + 3T]$, assuming
only $c_0 + b/\omega \neq 0$. -/
theorem basic_riccati_sample_estimates_of_expansion {b L ω t : ℝ}
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t)
    (c₀ : ℝ) (hc₁_ne : c₀ + b / ω ≠ 0)
    {x : ℝ → ℝ → ℝ}
    (hexp :
      ∃ CB ≥ 0, ∃ C5 ≥ 0,
        ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (∀ s ∈ Set.Icc 0 (t + 3 * (2 * Real.pi / ω)), x ε s - L ≠ 0) ∧
          (∀ s ∈ Set.Icc 0 (t + 3 * (2 * Real.pi / ω)),
            |basicBernoulliZ ε b ω c₀ s -
              (basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s)| ≤
              CB * ε ^ 3) ∧
          (∀ s ∈ Set.Icc 0 (t + 3 * (2 * Real.pi / ω)),
            |(x ε s - L)⁻¹ -
              (basicBernoulliZ ε b ω c₀ s + ε ^ 2 * basicW2 b ω c₀ s +
                ε ^ 3 * basicW3 b ω c₀ s + ε ^ 4 * basicW4 b ω c₀ s)| ≤
              C5 * ε ^ 5)) :
    let T : ℝ := 2 * Real.pi / ω
    let c₁ : ℝ := b * T * (c₀ + b / ω)
    let sgn : ℝ := if 0 < c₁ then 1 else -1
    ∃ Mz ≥ 0, ∃ Cv0 ≥ 0, ∃ Cuv ≥ 0, ∃ Cd ≥ 0, ∃ C5 : ℝ, C5 ≥ 0 ∧ ∃ Cnum ≥ 0,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < ε ∧ ε ≤ 1 ∧ b * T * ε ≤ 1 / 2 ∧
        (∀ k : ℕ, k ≤ 3 → x ε (t + (k : ℝ) * T) - L ≠ 0 ∧
          |(x ε (t + (k : ℝ) * T) - L)⁻¹| ≤ Mz) ∧
        (|(basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε - c₁| ≤ Cv0 * ε ∧
          |c₁| / 2 ≤
            sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
          sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ≤
            3 * |c₁| / 2) ∧
        ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) -
            basicTheta ε b ω *
              (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) = 0 ∧
          (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε =
            (basicTheta ε b ω)⁻¹ *
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
          (basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε =
            (basicTheta ε b ω)⁻¹ ^ 2 *
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε)) ∧
        (∀ k : ℕ, k ≤ 2 →
          |((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ - (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε -
            (basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
              basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε| ≤ Cuv * ε ^ 2 ∧
          |c₁| / 4 ≤
            sgn *
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ∧
          sgn *
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ≤
            7 * |c₁|) ∧
        (∀ k : ℕ, k ≤ 1 →
          |((((x ε (t + ((k + 2 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹) / ε) -
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε)) -
            (((basicBernoulliZ ε b ω c₀ (t + ((k + 2 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T)) / ε) -
              ((basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε))| ≤ Cd * ε ^ 3) ∧
        |((((x ε (t + 3 * T) - L)⁻¹ - (x ε (t + 2 * T) - L)⁻¹) / ε) -
            2 * (((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹) / ε) +
            (((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) / ε)) -
          (((basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε) -
            2 * ((basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε) +
            ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε))| ≤
          8 * C5 * ε ^ 4 ∧
        (∀ θhat : ℝ,
          |((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) -
            θhat * ((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹)| ≤
            Cnum * ε ^ 4 + |basicTheta ε b ω - θhat| * (7 * |c₁| * ε)) := by
  intro T c₁ sgn
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hc₁_ne' : c₁ ≠ 0 := by
    dsimp [c₁]; exact mul_ne_zero (mul_ne_zero hb.ne' hT_pos.ne') hc₁_ne
  have hc₁_abs_pos : 0 < |c₁| := abs_pos.mpr hc₁_ne'
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_c₁ : sgn * c₁ = |c₁| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hc₁_ne')]
  obtain ⟨CB, hCB_nn, C5, hC5_nn, h_exp_all⟩ := hexp
  let Tmax : ℝ := t + 3 * T
  let s_loc : ℕ → ℝ := fun k ↦ t + (k : ℝ) * T
  have hs_mem : ∀ k : ℕ, k ≤ 3 → s_loc k ∈ Set.Icc 0 Tmax := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    dsimp [s_loc, Tmax]; exact ⟨by positivity, by nlinarith⟩
  let M0 := sup4 s_loc (basicZ0 b ω c₀)
  let M1 := sup4 s_loc (basicZ1 b ω c₀)
  let MB2 := sup4 s_loc (basicZB2 b ω c₀)
  let MW2 := sup4 s_loc (basicW2 b ω c₀)
  let MW3 := sup4 s_loc (basicW3 b ω c₀)
  let MW4 := sup4 s_loc (basicW4 b ω c₀)
  let Mz : ℝ := M0 + M1 + MB2 + CB + MW2 + MW3 + MW4 + C5
  let Cv0 : ℝ := 2 * MB2 + 2 * CB
  let c₃ : ℝ := basicW3 b ω c₀ (t + T) - basicW3 b ω c₀ t
  let Cuv : ℝ := |c₃| + 2 * MW4 + 2 * C5
  let Cd : ℝ := 4 * MW4 + 4 * C5
  let Cnum : ℝ := b * T * |c₃| + 4 * MW4 + 4 * C5
  have hMz_nn : 0 ≤ Mz := by
    have := sup4_nonneg s_loc (basicZ0 b ω c₀); have := sup4_nonneg s_loc (basicZ1 b ω c₀)
    have := sup4_nonneg s_loc (basicZB2 b ω c₀); have := sup4_nonneg s_loc (basicW2 b ω c₀)
    have := sup4_nonneg s_loc (basicW3 b ω c₀); have := sup4_nonneg s_loc (basicW4 b ω c₀)
    dsimp [Mz]; linarith
  have hCv0_nn : 0 ≤ Cv0 := by have := sup4_nonneg s_loc (basicZB2 b ω c₀); dsimp [Cv0]; linarith
  have hCuv_nn : 0 ≤ Cuv := by have := sup4_nonneg s_loc (basicW4 b ω c₀); dsimp [Cuv]; positivity
  have hCd_nn : 0 ≤ Cd := by have := sup4_nonneg s_loc (basicW4 b ω c₀); dsimp [Cd]; positivity
  have hCnum_nn : 0 ≤ Cnum := by
    have := sup4_nonneg s_loc (basicW4 b ω c₀); dsimp [Cnum]; positivity
  refine ⟨Mz, hMz_nn, Cv0, hCv0_nn, Cuv, hCuv_nn, Cd, hCd_nn, C5, hC5_nn, Cnum, hCnum_nn, ?_⟩
  let ε₁ : ℝ := min 1 (min (1 / (2 * (b * T)))
    (min (|c₁| / (2 * (Cv0 + 1))) (Real.sqrt (|c₁| / (4 * (Cuv + 1))))))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  filter_upwards [h_exp_all, Ioc_mem_nhdsGT hε₁_pos] with ε h_exp hε_ioc
  obtain ⟨hε_pos, hε_le_top⟩ := hε_ioc
  have hε_le_one : ε ≤ 1 := hε_le_top.trans (min_le_left _ _)
  have hε_bt : b * T * ε ≤ 1 / 2 := by
    have h := hε_le_top.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (b * T))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
  have hCv0_small : Cv0 * ε ≤ |c₁| / 2 := by
    have h := hε_le_top.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (Cv0 + 1))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; nlinarith
  have hCuv_small : Cuv * ε ^ 2 ≤ |c₁| / 4 := by
    have h := hε_le_top.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    have hsq : ε ^ 2 ≤ |c₁| / (4 * (Cuv + 1)) :=
      (pow_le_pow_left₀ hε_pos.le h 2).trans_eq (Real.sq_sqrt (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * (Cuv + 1))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; nlinarith [sq_nonneg ε]
  obtain ⟨h_ne, h_zB, h_zε⟩ := h_exp
  have hθ_bd := basicTheta_small_eps_bounds hε_pos hb hω hε_bt
  change 1 / 2 ≤ basicTheta ε b ω ∧ basicTheta ε b ω < 1 ∧
    1 - basicTheta ε b ω ≤ b * T * ε ∧ b * T * ε / 2 ≤ 1 - basicTheta ε b ω ∧
    1 < (basicTheta ε b ω)⁻¹ ∧ (basicTheta ε b ω)⁻¹ ≤ 2 ∧
    (basicTheta ε b ω)⁻¹ - 1 ≤ 2 * b * T * ε at hθ_bd
  obtain ⟨_, hθ_lt, h1θ_le, _, hθinv_gt1, hθinv_le2, _⟩ := hθ_bd
  have hθ_pos : 0 < basicTheta ε b ω := by linarith
  let z0 := fun k : ℕ ↦ basicZ0 b ω c₀ (s_loc k)
  let z1 := fun k : ℕ ↦ basicZ1 b ω c₀ (s_loc k)
  let zB2 := fun k : ℕ ↦ basicZB2 b ω c₀ (s_loc k)
  let w2 := fun k : ℕ ↦ basicW2 b ω c₀ (s_loc k)
  let w3 := fun k : ℕ ↦ basicW3 b ω c₀ (s_loc k)
  let w4 := fun k : ℕ ↦ basicW4 b ω c₀ (s_loc k)
  let zB := fun k : ℕ ↦ basicBernoulliZ ε b ω c₀ (s_loc k)
  let zε := fun k : ℕ ↦ (x ε (s_loc k) - L)⁻¹
  let dz := fun k : ℕ ↦ zε (k + 1) - zε k
  let dzB := fun k : ℕ ↦ zB (k + 1) - zB k
  let u := fun k : ℕ ↦ dz k / ε
  let v := fun k : ℕ ↦ dzB k / ε
  let RB := fun k : ℕ ↦ zB k - (z0 k + ε * z1 k + ε ^ 2 * zB2 k)
  let R5 := fun k : ℕ ↦ zε k - (zB k + ε ^ 2 * w2 k + ε ^ 3 * w3 k + ε ^ 4 * w4 k)
  have hRB_bd : ∀ k ≤ 3, |RB k| ≤ CB * ε ^ 3 := fun k hk ↦ h_zB (s_loc k) (hs_mem k hk)
  have hR5_bd : ∀ k ≤ 3, |R5 k| ≤ C5 * ε ^ 5 := fun k hk ↦ h_zε (s_loc k) (hs_mem k hk)
  have hzε_bd : ∀ k ≤ 3, x ε (s_loc k) - L ≠ 0 ∧ |zε k| ≤ Mz := fun k hk ↦
    ⟨h_ne (s_loc k) (hs_mem k hk),
      abs_zε_le_Mz hCB_nn hC5_nn hε_pos hε_le_one
        (fun j hj ↦ sup4_le s_loc (basicZ0 b ω c₀) hj)
        (fun j hj ↦ sup4_le s_loc (basicZ1 b ω c₀) hj)
        (fun j hj ↦ sup4_le s_loc (basicZB2 b ω c₀) hj)
        (fun j hj ↦ sup4_le s_loc (basicW2 b ω c₀) hj)
        (fun j hj ↦ sup4_le s_loc (basicW3 b ω c₀) hj)
        (fun j hj ↦ sup4_le s_loc (basicW4 b ω c₀) hj)
        hRB_bd hR5_bd hk⟩
  have hs0 : s_loc 0 = t := by simp [s_loc]
  have hs1 : s_loc 1 = t + T := by simp [s_loc]
  have hs2 : s_loc 2 = t + 2 * T := by dsimp [s_loc]
  have hs3 : s_loc 3 = t + 3 * T := by dsimp [s_loc]
  have hv0_bd : |v 0 - c₁| ≤ Cv0 * ε ∧ |c₁| / 2 ≤ sgn * v 0 ∧ sgn * v 0 ≤ 3 * |c₁| / 2 := by
    have hz0d : z0 1 - z0 0 = 0 := by
      dsimp [z0]; rw [hs1, hs0, basicZ0_add_period b hω.ne' c₀ t, sub_self]
    have hz1d : z1 1 - z1 0 = c₁ := by
      dsimp [z1, c₁, T]; rw [hs1, hs0]; exact basicZ1_add_period b hω.ne' c₀ t
    have hv0_eq : v 0 - c₁ = ε * (zB2 1 - zB2 0) + (RB 1 - RB 0) / ε := by
      have hdz : dzB 0 = (z0 1 - z0 0) + ε * (z1 1 - z1 0) + ε ^ 2 * (zB2 1 - zB2 0) +
          (RB 1 - RB 0) := by dsimp [dzB, RB]; ring
      rw [hz0d, hz1d, zero_add] at hdz
      dsimp [v]; rw [hdz]; field_simp [hε_pos.ne']; ring
    have h1 : |ε * (zB2 1 - zB2 0)| ≤ 2 * MB2 * ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      have hsub := (abs_sub _ _).trans (add_le_add
        (sup4_le s_loc (basicZB2 b ω c₀) (k := 1) (by omega))
        (sup4_le s_loc (basicZB2 b ω c₀) (k := 0) (by omega)))
      exact (mul_le_mul_of_nonneg_left hsub hε_pos.le).trans_eq (by ring)
    have h2 : |(RB 1 - RB 0) / ε| ≤ 2 * CB * ε := by
      rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
      have hsub := (abs_sub _ _).trans (add_le_add (hRB_bd 1 (by omega)) (hRB_bd 0 (by omega)))
      have hpow : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
      calc |RB 1 - RB 0| ≤ 2 * CB * ε ^ 3 := by linarith
        _ ≤ 2 * CB * ε ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 * CB * ε * ε := by ring
    have herr : |v 0 - c₁| ≤ Cv0 * ε := by
      rw [hv0_eq]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp [Cv0]; ring)
    have herr_sgn : abs (sgn * v 0 - |c₁|) ≤ Cv0 * ε := by
      have heq : sgn * v 0 - |c₁| = sgn * (v 0 - c₁) := by rw [mul_sub, hsgn_c₁]
      rwa [heq, abs_mul, hsgn_abs, one_mul]
    have habs := abs_le.mp herr_sgn
    exact ⟨herr, by linarith, by linarith⟩
  have hber_rel : dzB 0 - basicTheta ε b ω * dzB 1 = 0 ∧
      v 1 = (basicTheta ε b ω)⁻¹ * v 0 ∧ v 2 = (basicTheta ε b ω)⁻¹ ^ 2 * v 0 := by
    have hrel := basicBernoulliZ_diff_rel ε b hω.ne' hθ_lt.ne c₀ t
    have hd0 : dzB 0 = basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t := by
      dsimp [dzB, zB]; rw [hs1, hs0]
    have hd1 : dzB 1 = basicBernoulliZ ε b ω c₀ (t + 2 * T) -
        basicBernoulliZ ε b ω c₀ (t + T) := by dsimp [dzB, zB]; rw [hs2, hs1]
    have hd2 : dzB 2 = basicBernoulliZ ε b ω c₀ (t + 3 * T) -
        basicBernoulliZ ε b ω c₀ (t + 2 * T) := by dsimp [dzB, zB]; rw [hs3, hs2]
    dsimp only [T] at hrel; rw [← hd0, ← hd1, ← hd2] at hrel
    refine ⟨hrel.1, ?_, ?_⟩ <;> [rw [show v 1 = dzB 1 / ε from rfl, hrel.2.1];
      rw [show v 2 = dzB 2 / ε from rfl, hrel.2.2]] <;> ring
  have hw2_per : ∀ k : ℕ, w2 (k + 1) - w2 k = 0 := fun k ↦ by
    have hs : s_loc (k + 1) = s_loc k + 2 * Real.pi / ω := by dsimp [s_loc, T]; push_cast; ring
    dsimp [w2]; rw [hs, basicW2_add_period b hω.ne' c₀ (s_loc k), sub_self]
  have hw3_per : ∀ k : ℕ, w3 (k + 1) - w3 k = c₃ := fun k ↦ by
    dsimp [w3, c₃]; exact basicW3_diff_add_nat_mul_period b hω.ne' c₀ t k
  have huv_diff : ∀ k ≤ 2, u k - v k =
      ε ^ 2 * c₃ + ε ^ 3 * (w4 (k + 1) - w4 k) + (R5 (k + 1) - R5 k) / ε := fun k _ ↦ by
    have hdz : dz k - dzB k = ε ^ 2 * (w2 (k + 1) - w2 k) + ε ^ 3 * (w3 (k + 1) - w3 k) +
        ε ^ 4 * (w4 (k + 1) - w4 k) + (R5 (k + 1) - R5 k) := by dsimp [dz, dzB, R5]; ring
    rw [hw2_per k, hw3_per k, mul_zero, zero_add] at hdz
    dsimp [u, v]; rw [← sub_div, hdz]; field_simp [hε_pos.ne']
  have huv_bd : ∀ k ≤ 2, |u k - v k| ≤ Cuv * ε ^ 2 ∧
      |c₁| / 4 ≤ sgn * u k ∧ sgn * u k ≤ 7 * |c₁| := fun k hk ↦ by
    have herr' : |u k - v k| ≤ Cuv * ε ^ 2 := by
      rw [huv_diff k hk]
      have h1 : |ε ^ 2 * c₃| ≤ |c₃| * ε ^ 2 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), mul_comm]
      have h2 : |ε ^ 3 * (w4 (k + 1) - w4 k)| ≤ 2 * MW4 * ε ^ 2 := by
        rw [abs_mul, abs_of_pos (pow_pos hε_pos 3)]
        have hsub : |w4 (k + 1) - w4 k| ≤ 2 * MW4 := (abs_sub _ _).trans (by
          linarith only [sup4_le s_loc (basicW4 b ω c₀) (k := k + 1) (by omega),
            sup4_le s_loc (basicW4 b ω c₀) (k := k) (by omega)])
        have hpow : ε ^ 3 ≤ ε ^ 2 := by nlinarith only [sq_pos_of_pos hε_pos, hε_le_one]
        calc ε ^ 3 * |w4 (k + 1) - w4 k| ≤ ε ^ 3 * (2 * MW4) :=
              mul_le_mul_of_nonneg_left hsub (pow_pos hε_pos 3).le
          _ ≤ ε ^ 2 * (2 * MW4) :=
              mul_le_mul_of_nonneg_right hpow (mul_nonneg zero_le_two (sup4_nonneg _ _))
          _ = 2 * MW4 * ε ^ 2 := by ring
      have h3 : |(R5 (k + 1) - R5 k) / ε| ≤ 2 * C5 * ε ^ 2 := by
        rw [abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
        have hsub : |R5 (k + 1) - R5 k| ≤ 2 * C5 * ε ^ 5 :=
          (abs_sub _ _).trans (by linarith only [hR5_bd (k + 1) (by omega), hR5_bd k (by omega)])
        have hpow : ε ^ 5 ≤ ε ^ 3 := by
          nlinarith only [pow_pos hε_pos 3, pow_le_one₀ (n := 2) hε_pos.le hε_le_one]
        calc |R5 (k + 1) - R5 k| ≤ 2 * C5 * ε ^ 5 := hsub
          _ ≤ 2 * C5 * ε ^ 3 := mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hC5_nn)
          _ = 2 * C5 * ε ^ 2 * ε := by ring
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add h1 h2)) h3)).trans_eq (by dsimp [Cuv]; ring)
    have herr_sgn : abs (sgn * u k - sgn * v k) ≤ Cuv * ε ^ 2 := by
      have heq : sgn * u k - sgn * v k = sgn * (u k - v k) := by ring
      rwa [heq, abs_mul, hsgn_abs, one_mul]
    have habs := abs_le.mp herr_sgn
    have hsv0_lo : |c₁| / 2 ≤ sgn * v 0 := hv0_bd.2.1
    have hsv0_hi : sgn * v 0 ≤ 3 * |c₁| / 2 := hv0_bd.2.2
    have hsv1_eq : sgn * v 1 = (basicTheta ε b ω)⁻¹ * (sgn * v 0) := by rw [hber_rel.2.1]; ring
    have hsv2_eq : sgn * v 2 = (basicTheta ε b ω)⁻¹ ^ 2 * (sgn * v 0) := by rw [hber_rel.2.2]; ring
    have hsv_lo : |c₁| / 2 ≤ sgn * v k := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact hsv0_lo
      · rw [hsv1_eq]; nlinarith only [hc₁_abs_pos, hsv0_lo, hθinv_gt1]
      · rw [hsv2_eq]; nlinarith only [hc₁_abs_pos, hsv0_lo, one_le_pow₀ (n := 2) hθinv_gt1.le]
    have hsv_hi : sgn * v k ≤ 6 * |c₁| := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · linarith only [hc₁_abs_pos, hsv0_hi]
      · rw [hsv1_eq]; nlinarith only [hc₁_abs_pos, hsv0_hi, hsv0_lo, hθinv_gt1, hθinv_le2]
      · rw [hsv2_eq]; nlinarith only [hc₁_abs_pos, hsv0_hi, hsv0_lo,
          show (basicTheta ε b ω)⁻¹ ^ 2 ≤ 4 by nlinarith only [hθinv_gt1, hθinv_le2]]
    exact ⟨herr', by linarith only [habs.1, hsv_lo, hCuv_small],
      by linarith only [habs.2, hsv_hi, hCuv_small, hc₁_abs_pos]⟩
  have hw4_bd' : ∀ k : ℕ, k ≤ 3 → |basicW4 b ω c₀ (t + (k : ℝ) * (2 * Real.pi / ω))| ≤ MW4 :=
    fun k hk ↦ sup4_le s_loc (basicW4 b ω c₀) hk
  have hd_step := basic_riccati_pointwise_hd_step hω hC5_nn hε_pos hε_le_one hw4_bd' hR5_bd
  have hber_rel_t : basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t -
      basicTheta ε b ω * (basicBernoulliZ ε b ω c₀ (t + 2 * T) -
        basicBernoulliZ ε b ω c₀ (t + T)) = 0 := by
    dsimp [dzB, zB] at hber_rel; rw [hs2, hs1, hs0] at hber_rel; exact hber_rel.1
  have hu1_bd := huv_bd 1 (by omega)
  have hpt := basic_riccati_pointwise_h2_num hω hc₁_abs_pos hsgn_abs hC5_nn hε_pos hε_le_one
    h1θ_le hθ_pos hθ_lt hw4_bd' hR5_bd hber_rel_t hu1_bd.2.1 hu1_bd.2.2
  dsimp [v, dzB, zB] at hv0_bd hber_rel
  rw [hs3, hs2, hs1, hs0] at hber_rel; rw [hs1, hs0] at hv0_bd
  refine ⟨hε_pos, hε_le_one, hε_bt, hzε_bd, hv0_bd, hber_rel, huv_bd, hd_step, ?_, ?_⟩
  · convert hpt.1 using 4 <;> simp [zε, s_loc]
  · intro θhat; convert hpt.2 θhat using 2; simp [zε, s_loc]

private theorem inv_add_div_ne_zero_of_branch {b ω y₀ : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) :
    y₀⁻¹ ≠ 0 ∧ y₀⁻¹ + b / ω ≠ 0 := by
  rcases hy₀ with hy_pos | ⟨hy_lo, hy_neg⟩
  · have hc₀ : 0 < y₀⁻¹ := inv_pos.mpr hy_pos
    exact ⟨hc₀.ne', (add_pos hc₀ (div_pos hb hω)).ne'⟩
  · have hc₀ : y₀⁻¹ ≠ 0 := inv_ne_zero hy_neg.ne
    have hpos : 0 < -y₀ := neg_pos.mpr hy_neg
    have hlt : (ω / (2 * b))⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ hpos (by linarith)
    rw [inv_div, inv_neg] at hlt
    have hneg : y₀⁻¹ + b / ω < 0 := by
      have hbw : 0 < b / ω := div_pos hb hω
      have h2 : 2 * b / ω = 2 * (b / ω) := by ring
      linarith
    exact ⟨hc₀, hneg.ne⟩

/-- Uniform small-$\epsilon$ sample and signed finite-difference estimates for solutions of
`IsBasicRiccatiSolOn` across both non-crossing regimes $y_0 > 0$ and
$-\frac{\omega}{2b} < y_0 < 0$. -/
theorem basic_riccati_sample_estimates {b L ω y₀ t : ℝ}
    (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀) :
    let T : ℝ := 2 * Real.pi / ω
    let c₀ : ℝ := y₀⁻¹
    let c₁ : ℝ := b * T * (c₀ + b / ω)
    let sgn : ℝ := if 0 < c₁ then 1 else -1
    ∃ Mz ≥ 0, ∃ Cv0 ≥ 0, ∃ Cuv ≥ 0, ∃ Cd ≥ 0, ∃ C5 : ℝ, C5 ≥ 0 ∧ ∃ Cnum ≥ 0,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < ε ∧ ε ≤ 1 ∧ b * T * ε ≤ 1 / 2 ∧
        (∀ k : ℕ, k ≤ 3 → x ε (t + (k : ℝ) * T) - L ≠ 0 ∧
          |(x ε (t + (k : ℝ) * T) - L)⁻¹| ≤ Mz) ∧
        (|(basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε - c₁| ≤ Cv0 * ε ∧
          |c₁| / 2 ≤
            sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
          sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ≤
            3 * |c₁| / 2) ∧
        ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) -
            basicTheta ε b ω *
              (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) = 0 ∧
          (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε =
            (basicTheta ε b ω)⁻¹ *
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
          (basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε =
            (basicTheta ε b ω)⁻¹ ^ 2 *
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε)) ∧
        (∀ k : ℕ, k ≤ 2 →
          |((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ - (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε -
            (basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
              basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε| ≤ Cuv * ε ^ 2 ∧
          |c₁| / 4 ≤
            sgn *
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ∧
          sgn *
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ≤
            7 * |c₁|) ∧
        (∀ k : ℕ, k ≤ 1 →
          |((((x ε (t + ((k + 2 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹) / ε) -
              (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε)) -
            (((basicBernoulliZ ε b ω c₀ (t + ((k + 2 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T)) / ε) -
              ((basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε))| ≤ Cd * ε ^ 3) ∧
        |((((x ε (t + 3 * T) - L)⁻¹ - (x ε (t + 2 * T) - L)⁻¹) / ε) -
            2 * (((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹) / ε) +
            (((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) / ε)) -
          (((basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε) -
            2 * ((basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε) +
            ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε))| ≤
          8 * C5 * ε ^ 4 ∧
        (∀ θhat : ℝ,
          |((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) -
            θhat * ((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹)| ≤
            Cnum * ε ^ 4 + |basicTheta ε b ω - θhat| * (7 * |c₁| * ε)) := by
  have hTmax : 0 ≤ t + 3 * (2 * Real.pi / ω) := by positivity
  have hc₁_ne := (inv_add_div_ne_zero_of_branch hb hω hy₀).2
  obtain ⟨CB, hCB_nn, C5, hC5_nn, hexp⟩ := basic_riccati_inv_expansion hb hω hy₀ hTmax hx
  exact basic_riccati_sample_estimates_of_expansion hb hω ht y₀⁻¹ hc₁_ne
    ⟨CB, hCB_nn, C5, hC5_nn, hexp.mono (fun _ h ↦ ⟨fun s hs ↦ (h.1 s hs).1, h.2.1, h.2.2⟩)⟩

private theorem rational_diff_div_bound_of_le
    {g gB Nu Nv Du Dv CN CNv CD Dmin Dv_lo Dv_hi ε : ℝ}
    (h13g : 1 - 3 * g = Nu / Du) (h13gB : 1 - 3 * gB = Nv / Dv)
    (hDu_lo : Dmin ≤ Du) (hDv_lo : Dv_lo ≤ Dv) (hDv_hi : Dv ≤ Dv_hi)
    (hDmin_pos : 0 < Dmin) (hDv_lo_pos : 0 < Dv_lo) (hε_pos : 0 < ε)
    (hCN : 0 ≤ CN) (hCNv : 0 ≤ CNv) (hCD : 0 ≤ CD)
    (hNu_diff : |Nu - Nv| ≤ CN * ε ^ 4)
    (hNv_bd : |Nv| ≤ CNv * ε ^ 2)
    (hD_diff : |Dv - Du| ≤ CD * ε ^ 2) :
    ‖g - gB‖ ≤ ((CN * Dv_hi + CNv * CD) / (3 * Dmin * Dv_lo)) * ‖ε ^ 4‖ := by
  have hDu_pos : 0 < Du := lt_of_lt_of_le hDmin_pos hDu_lo
  have hDv_pos : 0 < Dv := lt_of_lt_of_le hDv_lo_pos hDv_lo
  have hDu_ne : Du ≠ 0 := hDu_pos.ne'
  have hDv_ne : Dv ≠ 0 := hDv_pos.ne'
  have hg_sub : g - gB = -((Nu - Nv) * Dv + Nv * (Dv - Du)) / (3 * Du * Dv) := by
    have h3 : g - gB = -(Nu / Du - Nv / Dv) / 3 := by linarith only [h13g, h13gB]
    have heq : Nu / Du - Nv / Dv = ((Nu - Nv) * Dv + Nv * (Dv - Du)) / (Du * Dv) := by
      field_simp; ring
    rw [h3, heq]; field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_pos.le 4), hg_sub,
    abs_div, abs_neg, abs_of_pos (show 0 < 3 * Du * Dv by positivity)]
  have hnum_le : |(Nu - Nv) * Dv + Nv * (Dv - Du)| ≤ (CN * Dv_hi + CNv * CD) * ε ^ 4 := by
    have ht1 : |(Nu - Nv) * Dv| ≤ CN * Dv_hi * ε ^ 4 := by
      rw [abs_mul, abs_of_pos hDv_pos]
      exact (mul_le_mul hNu_diff hDv_hi hDv_pos.le (by positivity)).trans_eq (by ring)
    have ht2 : |Nv * (Dv - Du)| ≤ CNv * CD * ε ^ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hNv_bd hD_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have hden_ge : 3 * Dmin * Dv_lo ≤ 3 * Du * Dv :=
    mul_le_mul (mul_le_mul_of_nonneg_left hDu_lo zero_le_three) hDv_lo hDv_lo_pos.le
      (by positivity)
  have hden_pos : 0 < 3 * Dmin * Dv_lo := by positivity
  have hDv_hi_nn : 0 ≤ Dv_hi := hDv_lo_pos.le.trans (hDv_lo.trans hDv_hi)
  have hrhs_nn : 0 ≤ (CN * Dv_hi + CNv * CD) * ε ^ 4 := by positivity
  exact ((div_le_div₀ hrhs_nn hnum_le hden_pos hden_ge)).trans_eq (by ring)

/-- $\mathcal{O}(\epsilon^4)$ approximation of the four-point cross-ratio $g$ around the
exact Bernoulli rational model $g_B = \frac{\theta}{1 + \theta + \theta^2}$ derived directly
from signed sample and finite-difference estimates whenever $c_0 + b/\omega \neq 0$. -/
theorem basictheo_riccati_ratio_sub_model_isBigO_of_estimates (b L ω c₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hc₁_ne : c₀ + b / ω ≠ 0)
    {x : ℝ → ℝ → ℝ}
    (hest :
      let T : ℝ := 2 * Real.pi / ω
      let c₁ : ℝ := b * T * (c₀ + b / ω)
      let sgn : ℝ := if 0 < c₁ then 1 else -1
      ∃ Mz ≥ 0, ∃ Cv0 ≥ 0, ∃ Cuv ≥ 0, ∃ Cd ≥ 0, ∃ C5 : ℝ, C5 ≥ 0 ∧ ∃ Cnum ≥ 0,
        ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < ε ∧ ε ≤ 1 ∧ b * T * ε ≤ 1 / 2 ∧
          (∀ k : ℕ, k ≤ 3 → x ε (t + (k : ℝ) * T) - L ≠ 0 ∧
            |(x ε (t + (k : ℝ) * T) - L)⁻¹| ≤ Mz) ∧
          (|(basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε - c₁| ≤ Cv0 * ε ∧
            |c₁| / 2 ≤
              sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
            sgn * ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ≤
              3 * |c₁| / 2) ∧
          ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) -
              basicTheta ε b ω *
                (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) = 0 ∧
            (basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε =
              (basicTheta ε b ω)⁻¹ *
                ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε) ∧
            (basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε =
              (basicTheta ε b ω)⁻¹ ^ 2 *
                ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε)) ∧
          (∀ k : ℕ, k ≤ 2 →
            |((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ - (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε -
              (basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε| ≤ Cuv * ε ^ 2 ∧
            |c₁| / 4 ≤
              sgn *
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ∧
            sgn *
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε) ≤
              7 * |c₁|) ∧
          (∀ k : ℕ, k ≤ 1 →
            |((((x ε (t + ((k + 2 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹) / ε) -
                (((x ε (t + ((k + 1 : ℕ) : ℝ) * T) - L)⁻¹ -
                  (x ε (t + (k : ℝ) * T) - L)⁻¹) / ε)) -
              (((basicBernoulliZ ε b ω c₀ (t + ((k + 2 : ℕ) : ℝ) * T) -
                  basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T)) / ε) -
                ((basicBernoulliZ ε b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) -
                  basicBernoulliZ ε b ω c₀ (t + (k : ℝ) * T)) / ε))| ≤ Cd * ε ^ 3) ∧
          |((((x ε (t + 3 * T) - L)⁻¹ - (x ε (t + 2 * T) - L)⁻¹) / ε) -
              2 * (((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹) / ε) +
              (((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) / ε)) -
            (((basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)) / ε) -
              2 * ((basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)) / ε) +
              ((basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t) / ε))| ≤
            8 * C5 * ε ^ 4 ∧
          (∀ θhat : ℝ,
            |((x ε (t + T) - L)⁻¹ - (x ε t - L)⁻¹) -
              θhat * ((x ε (t + 2 * T) - L)⁻¹ - (x ε (t + T) - L)⁻¹)| ≤
              Cnum * ε ^ 4 + |basicTheta ε b ω - θhat| * (7 * |c₁| * ε))) :
    let T : ℝ := 2 * Real.pi / ω
    (fun ε : ℝ ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T)) -
        basicTheta ε b ω / (1 + basicTheta ε b ω + basicTheta ε b ω ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 4) := by
  intro T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let c₁ : ℝ := b * T * (c₀ + b / ω)
  let sgn : ℝ := if 0 < c₁ then 1 else -1
  have hc₁_ne' : c₁ ≠ 0 := by
    dsimp [c₁]; exact mul_ne_zero (mul_ne_zero hb.ne' hT_pos.ne') hc₁_ne
  have hc₁_abs_pos : 0 < |c₁| := abs_pos.mpr hc₁_ne'
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  obtain ⟨Mz, _, Cv0, _, Cuv, hCuv_nn, Cd, hCd_nn, C5, hC5_nn, Cnum, _, hest_ev⟩ := hest
  let CN : ℝ := 14 * |c₁| * (8 * C5) + 2 * Cuv * (6 * (b * T) ^ 2 * |c₁|) +
    3 * Cd * (6 * b * T * |c₁| + Cd) + 3 * (3 * b * T * |c₁|) * Cd
  let CNv : ℝ := 12 * |c₁| * (6 * (b * T) ^ 2 * |c₁|) + 3 * (3 * b * T * |c₁|) * (6 * b * T * |c₁|)
  let CD : ℝ := 18 * |c₁| * Cuv + 21 * |c₁| * Cuv
  let Dmin : ℝ := 3 * c₁ ^ 2 / 16
  let Cg : ℝ := (CN * (108 * c₁ ^ 2) + CNv * CD) / (3 * Dmin * (3 * c₁ ^ 2 / 4))
  have hCN_nn : 0 ≤ CN := by dsimp [CN]; positivity
  have hCNv_nn : 0 ≤ CNv := by dsimp [CNv]; positivity
  have hCD_nn : 0 ≤ CD := by dsimp [CD]; positivity
  have hDmin_pos : 0 < Dmin := by dsimp [Dmin]; positivity
  refine Asymptotics.IsBigO.of_bound Cg ?_
  filter_upwards [hest_ev] with ε h_est
  obtain ⟨hε_pos, hε_le_one, hε_bt, hzε_bd, hv0_bd, hber_rel, huv_bd, hd_step, h2_step, _⟩ :=
    h_est
  have hθ_bd := basicTheta_small_eps_bounds hε_pos hb hω hε_bt
  let θ := basicTheta ε b ω
  let s := fun k : ℕ ↦ t + (k : ℝ) * T
  let zε := fun k : ℕ ↦ (x ε (s k) - L)⁻¹
  let zB := fun k : ℕ ↦ basicBernoulliZ ε b ω c₀ (s k)
  let dz := fun k : ℕ ↦ zε (k + 1) - zε k
  let dzB := fun k : ℕ ↦ zB (k + 1) - zB k
  let u := fun k : ℕ ↦ dz k / ε
  let v := fun k : ℕ ↦ dzB k / ε
  let su := fun k : ℕ ↦ sgn * u k
  let sv := fun k : ℕ ↦ sgn * v k
  change b * T * ε ≤ 1 / 2 at hε_bt
  change 1 / 2 ≤ θ ∧ θ < 1 ∧ 1 - θ ≤ b * T * ε ∧ b * T * ε / 2 ≤ 1 - θ ∧
    1 < θ⁻¹ ∧ θ⁻¹ ≤ 2 ∧ θ⁻¹ - 1 ≤ 2 * b * T * ε at hθ_bd
  obtain ⟨hθ_half, _, _, _, hθinv_gt1, hθinv_le2, hθinv_sub⟩ := hθ_bd
  have hz_ne : ∀ k ≤ 3, zε k ≠ 0 := fun k hk ↦ inv_ne_zero (hzε_bd k hk).1
  have hx_eq : ∀ k ≤ 3, x ε (s k) = L + (zε k)⁻¹ := fun k _ ↦ by
    dsimp [zε]; rw [inv_inv, add_sub_cancel]
  have hs0 : s 0 = t := by simp [s]
  have hs1 : s 1 = t + T := by simp [s]
  have hs2 : s 2 = t + 2 * T := by simp [s]
  have hs3 : s 3 = t + 3 * T := by simp [s]
  have hsu_pos : ∀ k ≤ 2, 0 < su k := fun k hk ↦ lt_of_lt_of_le (by positivity) (huv_bd k hk).2.1
  have hu_ne : ∀ k ≤ 2, u k ≠ 0 := fun k hk h ↦ (hsu_pos k hk).ne' (by simp [su, h])
  have hu_abs : ∀ k ≤ 2, |u k| ≤ 7 * |c₁| := fun k hk ↦ by
    have h1 : |su k| ≤ 7 * |c₁| :=
      abs_le.mpr ⟨by linarith only [hsu_pos k hk, hc₁_abs_pos], (huv_bd k hk).2.2⟩
    rwa [abs_mul, hsgn_abs, one_mul] at h1
  have hθ_pos : 0 < θ := by linarith only [hθ_half]
  have hsv0_lo : |c₁| / 2 ≤ sv 0 := by
    dsimp [sv, v, dzB, zB]; rw [hs1, hs0]; exact hv0_bd.2.1
  have hsv0_hi : sv 0 ≤ 3 * |c₁| / 2 := by
    dsimp [sv, v, dzB, zB]; rw [hs1, hs0]; exact hv0_bd.2.2
  have hsv1_eq : sv 1 = θ⁻¹ * sv 0 := by
    have h1 : v 1 = θ⁻¹ * v 0 := by
      dsimp [v, dzB, zB]; rw [hs2, hs1, hs0]; exact hber_rel.2.1
    dsimp [sv]; rw [h1]; ring
  have hsv2_eq : sv 2 = θ⁻¹ ^ 2 * sv 0 := by
    have h2 : v 2 = θ⁻¹ ^ 2 * v 0 := by
      dsimp [v, dzB, zB]; rw [hs3, hs2, hs1, hs0]; exact hber_rel.2.2
    dsimp [sv]; rw [h2]; ring
  have hsv0_pos : 0 < sv 0 := by linarith only [hc₁_abs_pos, hsv0_lo]
  have hsv_pos : ∀ k ≤ 2, 0 < sv k := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hsv0_pos
    · rw [hsv1_eq]; positivity
    · rw [hsv2_eq]; positivity
  have hv_ne : ∀ k ≤ 2, v k ≠ 0 := fun k hk h ↦ (hsv_pos k hk).ne' (by simp [sv, h])
  have hsv_hi : ∀ k ≤ 2, sv k ≤ 6 * |c₁| := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · linarith only [hc₁_abs_pos, hsv0_hi]
    · rw [hsv1_eq]; nlinarith only [hc₁_abs_pos, hsv0_hi, hsv0_pos, hθinv_gt1, hθinv_le2]
    · rw [hsv2_eq]
      have hsq : (θ⁻¹) ^ 2 ≤ 4 := by nlinarith only [hθinv_gt1, hθinv_le2]
      nlinarith only [hc₁_abs_pos, hsv0_hi, hsv0_pos, hsq]
  have hv_abs : ∀ k ≤ 2, |v k| ≤ 6 * |c₁| := fun k hk ↦ by
    have h1 : |sv k| ≤ 6 * |c₁| :=
      abs_le.mpr ⟨by linarith only [hsv_pos k hk, hc₁_abs_pos], hsv_hi k hk⟩
    rwa [abs_mul, hsgn_abs, one_mul] at h1
  have habs_sgn : ∀ a : ℝ, |a| = |sgn * a| := fun a ↦ by rw [abs_mul, hsgn_abs, one_mul]
  have hv10_bd : |v 1 - v 0| ≤ 3 * b * T * |c₁| * ε := by
    have heq : sgn * (v 1 - v 0) = (θ⁻¹ - 1) * sv 0 := by
      calc sgn * (v 1 - v 0) = sv 1 - sv 0 := by dsimp [sv]; ring
        _ = (θ⁻¹ - 1) * sv 0 := by rw [hsv1_eq]; ring
    rw [habs_sgn (v 1 - v 0), heq, abs_mul, abs_of_nonneg (by linarith only [hθinv_gt1]),
      abs_of_pos hsv0_pos]
    calc (θ⁻¹ - 1) * sv 0 ≤ (2 * b * T * ε) * (3 * |c₁| / 2) :=
          mul_le_mul hθinv_sub hsv0_hi hsv0_pos.le (by positivity)
      _ = 3 * b * T * |c₁| * ε := by ring
  have hv21_bd : |v 2 - v 1| ≤ 6 * b * T * |c₁| * ε := by
    have heq : sgn * (v 2 - v 1) = θ⁻¹ * (θ⁻¹ - 1) * sv 0 := by
      calc sgn * (v 2 - v 1) = sv 2 - sv 1 := by dsimp [sv]; ring
        _ = θ⁻¹ * (θ⁻¹ - 1) * sv 0 := by rw [hsv1_eq, hsv2_eq]; ring
    rw [habs_sgn (v 2 - v 1), heq, abs_mul, abs_mul,
      abs_of_pos (by linarith only [hθinv_gt1] : 0 < θ⁻¹),
      abs_of_nonneg (by linarith only [hθinv_gt1]), abs_of_pos hsv0_pos]
    have h1 : θ⁻¹ * (θ⁻¹ - 1) ≤ 2 * (2 * b * T * ε) :=
      mul_le_mul hθinv_le2 hθinv_sub (by linarith only [hθinv_gt1]) (by positivity)
    calc θ⁻¹ * (θ⁻¹ - 1) * sv 0 ≤ (2 * (2 * b * T * ε)) * (3 * |c₁| / 2) :=
          mul_le_mul h1 hsv0_hi hsv0_pos.le (by positivity)
      _ = 6 * b * T * |c₁| * ε := by ring
  have hv2_bd : |v 2 - 2 * v 1 + v 0| ≤ 6 * (b * T) ^ 2 * |c₁| * ε ^ 2 := by
    have heq : sgn * (v 2 - 2 * v 1 + v 0) = (θ⁻¹ - 1) ^ 2 * sv 0 := by
      calc sgn * (v 2 - 2 * v 1 + v 0) = sv 2 - 2 * sv 1 + sv 0 := by dsimp [sv]; ring
        _ = (θ⁻¹ - 1) ^ 2 * sv 0 := by rw [hsv1_eq, hsv2_eq]; ring
    rw [habs_sgn (v 2 - 2 * v 1 + v 0), heq, abs_mul, abs_sq, abs_of_pos hsv0_pos]
    have hsq : (θ⁻¹ - 1) ^ 2 ≤ (2 * b * T * ε) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hθinv_gt1]) hθinv_sub 2
    nlinarith only [hc₁_abs_pos, hsv0_hi, hsq]
  have hu21_bd : |u 2 - u 1| ≤ (6 * b * T * |c₁| + Cd) * ε := by
    rw [show u 2 - u 1 = (v 2 - v 1) + ((u 2 - u 1) - (v 2 - v 1)) by ring]
    have hpow : ε ^ 3 ≤ ε := by nlinarith only [hε_pos, hε_le_one, sq_nonneg ε]
    have h2' : |(u 2 - u 1) - (v 2 - v 1)| ≤ Cd * ε :=
      (hd_step 1 (by omega)).trans (mul_le_mul_of_nonneg_left hpow hCd_nn)
    exact ((abs_add_le _ _).trans (add_le_add hv21_bd h2')).trans_eq (by ring)
  let Nu : ℝ := -2 * u 1 * (u 2 - 2 * u 1 + u 0) + 3 * (u 1 - u 0) * (u 2 - u 1)
  let Nv : ℝ := -2 * v 1 * (v 2 - 2 * v 1 + v 0) + 3 * (v 1 - v 0) * (v 2 - v 1)
  let Du : ℝ := u 1 * (u 0 + u 1 + u 2)
  let Dv : ℝ := v 1 * (v 0 + v 1 + v 2)
  have hc1_sq : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
  have hDv_eq : Dv = sv 1 * (sv 0 + sv 1 + sv 2) := by
    have h1 : sv 1 * (sv 0 + sv 1 + sv 2) = sgn ^ 2 * Dv := by dsimp [Dv, sv]; ring
    rw [h1, hsgn_sq, one_mul]
  have hDu_lo : Dmin ≤ Du := by
    have hDu_eq : Du = su 1 * (su 0 + su 1 + su 2) := by
      have h1 : su 1 * (su 0 + su 1 + su 2) = sgn ^ 2 * Du := by dsimp [Du, su]; ring
      rw [h1, hsgn_sq, one_mul]
    have hsu0 : |c₁| / 4 ≤ su 0 := (huv_bd 0 (by omega)).2.1
    have hsu1 : |c₁| / 4 ≤ su 1 := (huv_bd 1 (by omega)).2.1
    have hsu2 : |c₁| / 4 ≤ su 2 := (huv_bd 2 (by omega)).2.1
    rw [hDu_eq]; dsimp [Dmin]; rw [← hc1_sq]
    nlinarith only [hc₁_abs_pos, hsu0, hsu1, hsu2]
  have hDv_lo : 3 * c₁ ^ 2 / 4 ≤ Dv := by
    have hsv1_lo : |c₁| / 2 ≤ sv 1 := by
      rw [hsv1_eq]; nlinarith only [hc₁_abs_pos, hsv0_lo, hθinv_gt1]
    have hsv2_lo : |c₁| / 2 ≤ sv 2 := by
      rw [hsv2_eq]; nlinarith only [hc₁_abs_pos, hsv0_lo, one_le_pow₀ (n := 2) hθinv_gt1.le]
    rw [hDv_eq, ← hc1_sq]; nlinarith only [hc₁_abs_pos, hsv0_lo, hsv1_lo, hsv2_lo]
  have hDv_hi : Dv ≤ 108 * c₁ ^ 2 := by
    have h0 := hsv_hi 0 (by omega); have h1 := hsv_hi 1 (by omega); have h2 := hsv_hi 2 (by omega)
    have h0p := hsv_pos 0 (by omega); have h1p := hsv_pos 1 (by omega)
    have h2p := hsv_pos 2 (by omega)
    rw [hDv_eq, ← hc1_sq]
    calc sv 1 * (sv 0 + sv 1 + sv 2) ≤ (6 * |c₁|) * (6 * |c₁| + 6 * |c₁| + 6 * |c₁|) := by gcongr
      _ = 108 * |c₁| ^ 2 := by ring
  have hNu_diff : |Nu - Nv| ≤ CN * ε ^ 4 := by
    have heq : Nu - Nv =
        -2 * u 1 * ((u 2 - 2 * u 1 + u 0) - (v 2 - 2 * v 1 + v 0)) -
          2 * (u 1 - v 1) * (v 2 - 2 * v 1 + v 0) +
          3 * ((u 1 - u 0) - (v 1 - v 0)) * (u 2 - u 1) +
          3 * (v 1 - v 0) * ((u 2 - u 1) - (v 2 - v 1)) := by dsimp [Nu, Nv]; ring
    rw [heq]
    have ha : |-2 * u 1 * ((u 2 - 2 * u 1 + u 0) - (v 2 - 2 * v 1 + v 0))| ≤
        14 * |c₁| * (8 * C5) * ε ^ 4 := by
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      have h2s : |(u 2 - 2 * u 1 + u 0) - (v 2 - 2 * v 1 + v 0)| ≤ 8 * C5 * ε ^ 4 := by
        dsimp [u, v, dz, dzB, zε, zB]; rw [hs3, hs2, hs1, hs0]; exact h2_step
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hu_abs 1 (by omega)) zero_le_two) h2s
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb' : |2 * (u 1 - v 1) * (v 2 - 2 * v 1 + v 0)| ≤
        2 * Cuv * (6 * (b * T) ^ 2 * |c₁|) * ε ^ 4 := by
      rw [abs_mul, abs_mul, abs_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (huv_bd 1 (by omega)).1 zero_le_two) hv2_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hc' : |3 * ((u 1 - u 0) - (v 1 - v 0)) * (u 2 - u 1)| ≤
        3 * Cd * (6 * b * T * |c₁| + Cd) * ε ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hd_step 0 (by omega)) zero_le_three) hu21_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hd' : |3 * (v 1 - v 0) * ((u 2 - u 1) - (v 2 - v 1))| ≤
        3 * (3 * b * T * |c₁|) * Cd * ε ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hv10_bd zero_le_three) (hd_step 1 (by omega))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht1 := (abs_sub _ _).trans (add_le_add ha hb')
    have ht2 := (abs_add_le _ _).trans (add_le_add ht1 hc')
    exact ((abs_add_le _ _).trans (add_le_add ht2 hd')).trans_eq (by dsimp [CN]; ring)
  have hNv_bd : |Nv| ≤ CNv * ε ^ 2 := by
    have ha : |-2 * v 1 * (v 2 - 2 * v 1 + v 0)| ≤
        12 * |c₁| * (6 * (b * T) ^ 2 * |c₁|) * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hv_abs 1 (by omega)) zero_le_two) hv2_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb' : |3 * (v 1 - v 0) * (v 2 - v 1)| ≤
        3 * (3 * b * T * |c₁|) * (6 * b * T * |c₁|) * ε ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hv10_bd zero_le_three) hv21_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    dsimp [Nv]
    exact ((abs_add_le _ _).trans (add_le_add ha hb')).trans_eq (by dsimp [CNv]; ring)
  have hD_diff : |Dv - Du| ≤ CD * ε ^ 2 := by
    have heq : Dv - Du = (v 1 - u 1) * (v 0 + v 1 + v 2) +
        u 1 * ((v 0 - u 0) + (v 1 - u 1) + (v 2 - u 2)) := by dsimp [Dv, Du]; ring
    rw [heq]
    have hsumv : |v 0 + v 1 + v 2| ≤ 18 * |c₁| := by
      have h0 := hv_abs 0 (by omega); have h1 := hv_abs 1 (by omega); have h2 := hv_abs 2 (by omega)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hvu : ∀ k ≤ 2, |v k - u k| ≤ Cuv * ε ^ 2 :=
      fun k hk ↦ (abs_sub_comm _ _).trans_le (huv_bd k hk).1
    have ha : |(v 1 - u 1) * (v 0 + v 1 + v 2)| ≤ 18 * |c₁| * Cuv * ε ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hvu 1 (by omega)) hsumv (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb' : |u 1 * ((v 0 - u 0) + (v 1 - u 1) + (v 2 - u 2))| ≤ 21 * |c₁| * Cuv * ε ^ 2 := by
      rw [abs_mul]
      have hsum : |(v 0 - u 0) + (v 1 - u 1) + (v 2 - u 2)| ≤ 3 * (Cuv * ε ^ 2) :=
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (hvu 0 (by omega)) (hvu 1 (by omega)))) (hvu 2 (by omega)))).trans_eq
          (by ring)
      exact (mul_le_mul (hu_abs 1 (by omega)) hsum (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ha hb')).trans_eq (by dsimp [CD]; ring)
  have h13g : 1 - 3 * basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T)) =
      Nu / Du := by
    rw [← hs3, ← hs2, ← hs1, ← hs0, hx_eq 0 (by omega), hx_eq 1 (by omega),
      hx_eq 2 (by omega), hx_eq 3 (by omega)]
    have hsum : u 0 + u 1 + u 2 ≠ 0 := fun h ↦ by
      have h0 := hsu_pos 0 (by omega); have h1 := hsu_pos 1 (by omega)
      have h2 := hsu_pos 2 (by omega)
      have heq : su 0 + su 1 + su 2 = sgn * (u 0 + u 1 + u 2) := by dsimp [su]; ring
      rw [h, mul_zero] at heq
      linarith only [h0, h1, h2, heq]
    exact one_sub_three_mul_basicRatioG_inv_eq L hε_pos.ne' (hz_ne 0 (by omega))
      (hz_ne 1 (by omega)) (hz_ne 2 (by omega)) (hz_ne 3 (by omega))
      (hu_ne 1 (by omega)) hsum
  have h13gB : 1 - 3 * (θ / (1 + θ + θ ^ 2)) = Nv / Dv := by
    have hsum_v : v 0 + v 1 + v 2 ≠ 0 := fun h ↦ by
      have h0 := hsv_pos 0 (by omega); have h1 := hsv_pos 1 (by omega)
      have h2 := hsv_pos 2 (by omega)
      have heq : sv 0 + sv 1 + sv 2 = sgn * (v 0 + v 1 + v 2) := by dsimp [sv]; ring
      rw [h, mul_zero] at heq
      linarith only [h0, h1, h2, heq]
    have hmod : θ / (1 + θ + θ ^ 2) = (v 0 * v 2) / (v 1 * (v 0 + v 1 + v 2)) := by
      have hv0_ne := hv_ne 0 (by omega)
      have hθ_ne0 : θ ≠ 0 := hθ_pos.ne'
      have hD1 : 1 + θ + θ ^ 2 ≠ 0 := by positivity
      have hv1_ne := hv_ne 1 (by omega)
      have hv1_eq : v 1 = θ⁻¹ * v 0 := by
        dsimp [v, dzB, zB]; rw [hs2, hs1, hs0]; exact hber_rel.2.1
      have hv2_eq : v 2 = θ⁻¹ ^ 2 * v 0 := by
        dsimp [v, dzB, zB]; rw [hs3, hs2, hs1, hs0]; exact hber_rel.2.2
      rw [hv1_eq, hv2_eq]
      field_simp; ring
    rw [hmod]
    exact one_sub_three_mul_ratio_eq (hv_ne 1 (by omega)) hsum_v
  exact rational_diff_div_bound_of_le h13g h13gB hDu_lo hDv_lo hDv_hi
    hDmin_pos (by positivity) hε_pos hCN_nn hCNv_nn hCD_nn hNu_diff hNv_bd hD_diff

/-- $\mathcal{O}(\epsilon^4)$ approximation of the four-point cross-ratio $g$ around the
exact Bernoulli rational model $g_B = \frac{\theta}{1 + \theta + \theta^2}$ for solutions of the
full noiseless Riccati ODE (7) across both non-crossing regimes $y_0 > 0$ and
$-\frac{\omega}{2b} < y_0 < 0$. -/
theorem basictheo_riccati_ratio_sub_model_isBigO (b L ω y₀ t : ℝ)
    (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L + y₀) :
    let T : ℝ := 2 * Real.pi / ω
    (fun ε : ℝ ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T)) -
        basicTheta ε b ω / (1 + basicTheta ε b ω + basicTheta ε b ω ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 4) := by
  have hc₁_ne := (inv_add_div_ne_zero_of_branch hb hω hy₀).2
  exact basictheo_riccati_ratio_sub_model_isBigO_of_estimates b L ω y₀⁻¹ t hb hω hc₁_ne
    (basic_riccati_sample_estimates hb hω hy₀ ht hx)

/-! ### Part 3: Pointwise Three-Point and Four-Point Extraction Error Bounds -/

/-- Pointwise bound on $|\hat{\theta}(g) - \theta|$ in terms of $|g - g_B|$ when
$\theta \in (0, 1)$, $g_B = \frac{\theta}{1 + \theta + \theta^2}$, and $g \in (0, \frac{1}{3})$. -/
theorem extractTheta_sub_model_bound {g gB θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hgB_eq : gB = θ / (1 + θ + θ ^ 2))
    (hg_pos : 0 < g) (hg_lt : g < 1 / 3) :
    |basicExtractTheta g - θ| ≤ 1 / (g * (1 - θ)) * (1 + θ + θ ^ 2) * |g - gB| := by
  set θhat := basicExtractTheta g
  set θplus := (1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)
  have hdisc_fact : -4 * g ^ 2 + (g - 1) ^ 2 = (1 - 3 * g) * (1 + g) := by ring
  have hdisc_pos : 0 < -4 * g ^ 2 + (g - 1) ^ 2 := by
    rw [hdisc_fact]; exact mul_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hsq_sqrt : Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) ^ 2 = -4 * g ^ 2 + (g - 1) ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hprod : θhat * θplus = 1 := by
    dsimp [θhat, θplus]; rw [basicExtractTheta_def]
    have halg :
        ((1 - g) / (2 * g) - 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) *
          ((1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) =
        ((1 - g) ^ 2 - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) ^ 2) / (2 * g) ^ 2 := by ring
    rw [halg, hsq_sqrt]; field_simp; ring
  have hsum : θhat + θplus = (1 - g) / g := by
    dsimp [θhat, θplus]; rw [basicExtractTheta_def]; field_simp; ring
  have h1s : g * (θhat + θplus) = 1 - g := by rw [hsum]; exact mul_div_cancel₀ (1 - g) hg_pos.ne'
  have h2s : g * (θhat * θplus) = g := by rw [hprod, mul_one]
  have hquad_g : g * θhat ^ 2 + (g - 1) * θhat + g = 0 := by
    calc g * θhat ^ 2 + (g - 1) * θhat + g
      _ = θhat * (g * (θhat + θplus) + (g - 1)) - (g * (θhat * θplus) - g) := by ring
      _ = 0 := by rw [h1s, h2s]; ring
  have hquad_θ : gB * θ ^ 2 + (gB - 1) * θ + gB = 0 := by
    rw [hgB_eq]; have hpos : 1 + θ + θ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hfact : (g * θhat ^ 2 + (g - 1) * θhat + g) - (gB * θ ^ 2 + (gB - 1) * θ + gB) =
      (g * (θhat + θ) + g - 1) * (θhat - θ) + (g - gB) * (θ ^ 2 + θ + 1) := by ring
  rw [hquad_g, hquad_θ, sub_zero] at hfact
  have hmul : (1 - g - g * (θhat + θ)) * (θhat - θ) = (g - gB) * (1 + θ + θ ^ 2) := by
    linarith
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hD_pos : 0 < 1 + θ + θ ^ 2 := by positivity
  have h2g_θhat : 2 * g * θhat = 1 - g - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by
    dsimp [θhat]; rw [basicExtractTheta_def]; field_simp
  have hcoeff_lo : g * (1 - θ) ≤ 1 - g - g * (θhat + θ) := by
    have h1 : 2 * (1 - g - g * (θhat + θ)) =
        (1 - 3 * g) + 2 * g * (1 - θ) + Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by
      calc 2 * (1 - g - g * (θhat + θ))
        _ = 2 - 2 * g - 2 * g * θhat - 2 * g * θ := by ring
        _ = 2 - 2 * g - (1 - g - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) - 2 * g * θ := by
            rw [h2g_θhat]
        _ = (1 - 3 * g) + 2 * g * (1 - θ) + Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by ring
    linarith [hsqrt_pos]
  have hcoeff_pos : 0 < g * (1 - θ) := by positivity
  have habs_eq : |1 - g - g * (θhat + θ)| * |θhat - θ| = |g - gB| * (1 + θ + θ ^ 2) := by
    rw [← abs_mul, hmul, abs_mul, abs_of_pos hD_pos]
  have hstep : g * (1 - θ) * |θhat - θ| ≤ |g - gB| * (1 + θ + θ ^ 2) := by
    rw [← habs_eq]
    exact mul_le_mul_of_nonneg_right (hcoeff_lo.trans (le_abs_self _)) (abs_nonneg _)
  have hdiv : |θhat - θ| ≤ |g - gB| * (1 + θ + θ ^ 2) / (g * (1 - θ)) :=
    (le_div_iff₀ hcoeff_pos).mpr (by linarith)
  exact hdiv.trans_eq (by ring)

/-- Signed non-vanishing denominator and pointwise error bound for three-point limit extraction
`basicExtractL` on reciprocal coordinates $z_k = (x_k - L)^{-1}$. -/
theorem extractL_denom_pos_and_sub_bound
    {L θhat z₀ z₁ z₂ c₁ Mz err ε : ℝ}
    (hc₁_ne : c₁ ≠ 0) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hε_pos : 0 < ε)
    (hz₀_ne : z₀ ≠ 0) (hz₁_ne : z₁ ≠ 0) (hz₂_ne : z₂ ≠ 0)
    (hz₀_bd : |z₀| ≤ Mz)
    (hu₀_lo : |c₁| / 4 ≤ sgn * ((z₁ - z₀) / ε))
    (hu₁_lo : |c₁| / 4 ≤ sgn * ((z₂ - z₁) / ε))
    (hnum : |(z₁ - z₀) - θhat * (z₂ - z₁)| ≤ err * ε ^ 2)
    (hquad_small : Mz * err ≤ c₁ ^ 2 / 16) :
    (L + z₀⁻¹) - (1 + θhat) * (L + z₁⁻¹) + θhat * (L + z₂⁻¹) ≠ 0 ∧
      |basicExtractL θhat (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) - L| ≤
        (16 / c₁ ^ 2) * err := by
  let d₀ : ℝ := z₁ - z₀
  let d₁ : ℝ := z₂ - z₁
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd₀_lo : (|c₁| / 4) * ε ≤ sgn * d₀ := by
    have h := mul_le_mul_of_nonneg_right hu₀_lo hε_pos.le
    have heq : sgn * (d₀ / ε) * ε = sgn * d₀ := by field_simp [hε_pos.ne']
    linarith
  have hd₁_lo : (|c₁| / 4) * ε ≤ sgn * d₁ := by
    have h := mul_le_mul_of_nonneg_right hu₁_lo hε_pos.le
    have heq : sgn * (d₁ / ε) * ε = sgn * d₁ := by field_simp [hε_pos.ne']
    linarith
  have hmain_lo : (c₁ ^ 2 / 8) * ε ^ 2 ≤ (d₀ + d₁) * d₀ := by
    have hsum : (|c₁| / 2) * ε ≤ sgn * (d₀ + d₁) := by linarith
    have hsum_nn : 0 ≤ (|c₁| / 2) * ε := by positivity
    have hd0_nn : 0 ≤ (|c₁| / 4) * ε := by positivity
    have hprod_eq : (sgn * (d₀ + d₁)) * (sgn * d₀) = (d₀ + d₁) * d₀ := by
      calc (sgn * (d₀ + d₁)) * (sgn * d₀) = sgn ^ 2 * ((d₀ + d₁) * d₀) := by ring
        _ = (d₀ + d₁) * d₀ := by rw [hsgn_sq, one_mul]
    have hc1_sq : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
    calc (c₁ ^ 2 / 8) * ε ^ 2 = (|c₁| ^ 2 / 8) * ε ^ 2 := by rw [hc1_sq]
      _ = ((|c₁| / 2) * ε) * ((|c₁| / 4) * ε) := by ring
      _ ≤ (sgn * (d₀ + d₁)) * (sgn * d₀) :=
          mul_le_mul hsum hd₀_lo hd0_nn (hsum_nn.trans hsum)
      _ = (d₀ + d₁) * d₀ := hprod_eq
  have hden_err : |z₀ * (d₀ - θhat * d₁)| ≤ (c₁ ^ 2 / 16) * ε ^ 2 := by
    rw [abs_mul]
    calc |z₀| * |d₀ - θhat * d₁|
      _ ≤ Mz * (err * ε ^ 2) :=
          mul_le_mul hz₀_bd hnum (abs_nonneg _) ((abs_nonneg z₀).trans hz₀_bd)
      _ = (Mz * err) * ε ^ 2 := by ring
      _ ≤ (c₁ ^ 2 / 16) * ε ^ 2 := mul_le_mul_of_nonneg_right hquad_small (sq_nonneg ε)
  have hden_lo : (c₁ ^ 2 / 16) * ε ^ 2 ≤ (d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁) := by
    have h1 := (abs_le.mp hden_err).1
    linarith
  have hden_pos : 0 < (d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁) := by
    have hc1_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne
    exact lt_of_lt_of_le (by positivity) hden_lo
  refine ⟨?_, ?_⟩
  · have hD : (L + z₀⁻¹) - (1 + θhat) * (L + z₁⁻¹) + θhat * (L + z₂⁻¹) =
        ((d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁)) / (z₀ * z₁ * z₂) := by
      dsimp [d₀, d₁]; field_simp; ring
    rw [hD]
    exact div_ne_zero hden_pos.ne' (mul_ne_zero (mul_ne_zero hz₀_ne hz₁_ne) hz₂_ne)
  · rw [basicExtractL_inv_sub_eq L θhat hz₀_ne hz₁_ne hz₂_ne hden_pos.ne']
    change |(d₀ - θhat * d₁) / ((d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁))| ≤ _
    rw [abs_div, abs_of_pos hden_pos]
    have hnum_nn : 0 ≤ err * ε ^ 2 := (abs_nonneg _).trans hnum
    have hden_min_pos : 0 < (c₁ ^ 2 / 16) * ε ^ 2 := by
      have hc1_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc₁_ne
      positivity
    calc |d₀ - θhat * d₁| / ((d₀ + d₁) * d₀ + z₀ * (d₀ - θhat * d₁))
      _ ≤ (err * ε ^ 2) / ((c₁ ^ 2 / 16) * ε ^ 2) :=
          div_le_div₀ hnum_nn hnum hden_min_pos hden_lo
      _ = (16 / c₁ ^ 2) * err := by field_simp [hε_pos.ne', hc₁_ne]

/-- Small-$\epsilon$ quadratic error suppression bound $M_z (A \epsilon^2) \le c_1^2 / 16$
for three-point denominator non-vanishing. -/
theorem small_quad_bound {Mz A B c₁ ε : ℝ} (hMz_nn : 0 ≤ Mz) (hA_nn : 0 ≤ A)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hAB : A ≤ B)
    (hε_top : ε ≤ c₁ ^ 2 / (16 * (Mz + 1) * (B + 1))) :
    Mz * (A * ε ^ 2) ≤ c₁ ^ 2 / 16 := by
  have hB_nn : 0 ≤ B := hA_nn.trans hAB
  have hmul := mul_le_mul_of_nonneg_left hε_top (by positivity : 0 ≤ 16 * (Mz + 1) * (B + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at hmul
  have hsq : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le_one hε_pos.le
      _ = ε := one_mul ε
  have hprod : A * ε ^ 2 ≤ (B + 1) * ε := mul_le_mul (by linarith) hsq (sq_nonneg ε) (by positivity)
  calc Mz * (A * ε ^ 2) ≤ (Mz + 1) * ((B + 1) * ε) :=
        mul_le_mul (by linarith) hprod (by positivity) (by positivity)
    _ = 16 * (Mz + 1) * (B + 1) * ε / 16 := by ring
    _ ≤ c₁ ^ 2 / 16 := by linarith

/-- Pointwise $\mathcal{O}(\epsilon^3)$ decay-multiplier bound
$|\hat{\theta}(g) - \theta| \le \frac{48 C_g'}{b T} \epsilon^3$ from a pointwise
$\mathcal{O}(\epsilon^4)$ cross-ratio approximation around $\frac{\theta}{1 + \theta +
  \theta^2}$. -/
theorem extractTheta_pointwise_cube_bound
    {b T ε g Cg' : ℝ}
    (hb : 0 < b) (hT_pos : 0 < T) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hCg'_nn : 0 ≤ Cg')
    (hε_1 : ε ≤ 1 / (24 * (Cg' + 1)))
    (hε_2 : ε ≤ (b * T) ^ 2 / (48 * (Cg' + 1)))
    (hθ_half : 1 / 2 ≤ basicTheta ε b (2 * Real.pi / T))
    (hθ_lt : basicTheta ε b (2 * Real.pi / T) < 1)
    (h1θ_ge : b * T * ε / 2 ≤ 1 - basicTheta ε b (2 * Real.pi / T))
    (hg_diff : |g - basicTheta ε b (2 * Real.pi / T) /
      (1 + basicTheta ε b (2 * Real.pi / T) + basicTheta ε b (2 * Real.pi / T) ^ 2)| ≤
      Cg' * ε ^ 4) :
    |basicExtractTheta g - basicTheta ε b (2 * Real.pi / T)| ≤ (48 * Cg' / (b * T)) * ε ^ 3 := by
  set θ := basicTheta ε b (2 * Real.pi / T)
  set gB := θ / (1 + θ + θ ^ 2)
  have hθ_pos : 0 < θ := by linarith
  have hgB_lo : 1 / 4 ≤ gB := by
    have hD_pos : 0 < 1 + θ + θ ^ 2 := by positivity
    have hD_le : 1 + θ + θ ^ 2 ≤ 3 := by nlinarith
    dsimp [gB]; rw [le_div_iff₀ hD_pos]; nlinarith
  have hgB_hi : 1 - 3 * gB = (1 - θ) ^ 2 / (1 + θ + θ ^ 2) := by
    dsimp [gB]; have hD : 1 + θ + θ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have h13gB_lo : (b * T * ε) ^ 2 / 12 ≤ 1 - 3 * gB := by
    rw [hgB_hi]
    have hD_pos : 0 < 1 + θ + θ ^ 2 := by positivity
    have hD_le : 1 + θ + θ ^ 2 ≤ 3 := by nlinarith
    have hnum : (b * T * ε) ^ 2 / 4 ≤ (1 - θ) ^ 2 := by
      have h1 : (b * T * ε / 2) ^ 2 ≤ (1 - θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1θ_ge 2
      linarith
    calc (b * T * ε) ^ 2 / 12 = ((b * T * ε) ^ 2 / 4) / 3 := by ring
      _ ≤ (1 - θ) ^ 2 / (1 + θ + θ ^ 2) :=
          div_le_div₀ (by positivity) hnum hD_pos hD_le
  have hg_lo : 1 / 8 ≤ g := by
    have hpow : ε ^ 4 ≤ ε := by
      have h3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_one
      calc ε ^ 4 = ε * ε ^ 3 := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 hε_pos.le
        _ = ε := mul_one ε
    have hmul : Cg' * ε ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_left hε_1 (by positivity : 0 ≤ 24 * (Cg' + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at h
      have h1 : Cg' * ε ≤ (Cg' + 1) * ε := by gcongr; linarith
      linarith
    have herr : Cg' * ε ^ 4 ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hpow hCg'_nn).trans hmul
    linarith [(abs_le.mp hg_diff).1]
  have hg_pos : 0 < g := by linarith
  have hg_lt : g < 1 / 3 := by
    have hmul : Cg' * ε ≤ (b * T) ^ 2 / 48 := by
      have h := mul_le_mul_of_nonneg_left hε_2 (by positivity : 0 ≤ 48 * (Cg' + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at h
      have h1 : Cg' * ε ≤ (Cg' + 1) * ε := by gcongr; linarith
      linarith
    have h4 : 3 * (Cg' * ε ^ 4) < (b * T * ε) ^ 2 / 12 := by
      have hpos_e3 : 0 < ε ^ 3 := pow_pos hε_pos 3
      have h1 : ε ^ 3 ≤ ε ^ 2 := by nlinarith only [sq_nonneg ε, hε_le_one]
      calc 3 * (Cg' * ε ^ 4) = 3 * (Cg' * ε) * ε ^ 3 := by ring
        _ ≤ 3 * ((b * T) ^ 2 / 48) * ε ^ 3 := by gcongr
        _ = (b * T) ^ 2 / 16 * ε ^ 3 := by ring
        _ < (b * T) ^ 2 / 12 * ε ^ 3 := by gcongr; norm_num
        _ ≤ (b * T) ^ 2 / 12 * ε ^ 2 := by gcongr
        _ = (b * T * ε) ^ 2 / 12 := by ring
    linarith [(abs_le.mp hg_diff).2]
  have hbd := extractTheta_sub_model_bound hθ_pos hθ_lt rfl hg_pos hg_lt
  have hD_le : 1 + θ + θ ^ 2 ≤ 3 := by nlinarith
  have hden_lo : (b * T * ε) / 16 ≤ g * (1 - θ) := by
    calc (b * T * ε) / 16 = (1 / 8) * (b * T * ε / 2) := by ring
      _ ≤ g * (1 - θ) := by gcongr
  have hden_pos : 0 < (b * T * ε) / 16 := by positivity
  have hinv_le : 1 / (g * (1 - θ)) ≤ 16 / (b * T * ε) := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one hden_pos hden_lo
    rwa [div_div_eq_mul_div, one_mul] at hdiv
  calc |basicExtractTheta g - θ|
    _ ≤ 1 / (g * (1 - θ)) * (1 + θ + θ ^ 2) * |g - gB| := hbd
    _ ≤ (16 / (b * T * ε)) * 3 * (Cg' * ε ^ 4) := by gcongr
    _ = (48 * Cg' / (b * T)) * ε ^ 3 := by
        field_simp [hε_pos.ne', hb.ne', hT_pos.ne']; ring

end Papers.arxiv_2203_11696
