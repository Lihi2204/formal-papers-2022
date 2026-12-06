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
public import Papers.arxiv_2203_11696.BasicZeroBoundary

/-!
# Equilibrium Boundary Case $y_0 = 0$: Extraction Asymptotics and Bounds

This module formalizes the $\mathcal{O}(\epsilon^2)$ extraction error asymptotics and
finite-$\epsilon$ limit extraction bounds at the equilibrium initial-condition boundary
$y_0 = 0$ for the noiseless basic quadratic extremum seeking Riccati ODE
`IsBasicRiccatiSolOn b L ε ω Tmax` (Eq. (7), ) in Proposition III.1 of Metsch, Neuhauser,
Jouffroy, Laleg-Kirati, and Reger
(`arXiv:2203.11696v1`), proved under standard Lean axioms, building on the existence and
perturbation expansion in `Papers.arxiv_2203_11696.BasicZeroBoundary`.

## Main declarations
- `Papers.arxiv_2203_11696.basictheo_riccati_zero_isBigO_eps_sq`: $\mathcal{O}(\epsilon^2)$
  extraction error asymptotics for known $\theta$, extracted $\hat{\theta}(g_\epsilon)$, and
  four-point extracted limit along any solution family with $x_\epsilon(0) = L$.
- `Papers.arxiv_2203_11696.basictheo_riccati_zero_exists_with_L_bounds`: finite-$\epsilon$
  existence, denominator non-vanishing, and $\le C_L \epsilon^2$ extraction error bounds.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Common Helpers -/

private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_sub_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

private theorem abs_add3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

private theorem abs_add4_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) : |a + b + c + d| ≤ A + B + C + D :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le ha hb hc) hd)

private theorem abs_pow_mul_le_pow {ε c M : ℝ} {k m : ℕ} (hkm : m ≤ k)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : |c| ≤ M) : |ε ^ k * c| ≤ M * ε ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [abs_mul, abs_pow, abs_of_nonneg hε0, pow_add]
  have h1 : ε ^ d * |c| ≤ M :=
    (mul_le_mul (pow_le_one₀ hε0 hε1) hc (abs_nonneg _) zero_le_one).trans (one_mul M).le
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hε0 m)).trans_eq' (by ring)

private theorem mul_le_of_le_div_succ {ε c A : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (h : ε ≤ A / (c + 1)) : c * ε ≤ A := by
  have h1 : ε * (c + 1) ≤ A := (le_div_iff₀ (by linarith only [hc])).mp h
  have h2 : c * ε ≤ ε * (c + 1) := by
    calc c * ε = ε * c := mul_comm c ε
      _ ≤ ε * (c + 1) := mul_le_mul_of_nonneg_left (by linarith only) hε
  exact h2.trans h1

/-! ### $\mathcal{O}(\epsilon^2)$ Extraction and Finite-$\epsilon$ Bounds for $y_0 = 0$ -/

private theorem abs_exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have hlo : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  have hsum4 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have hs := Real.sum_le_exp_of_nonneg hx 4
    have h0 : Nat.factorial 0 = 1 := Nat.factorial_zero
    have h1 : Nat.factorial 1 = 1 := Nat.factorial_one
    have h2 : Nat.factorial 2 = 2 := rfl
    have h3 : Nat.factorial 3 = 6 := rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3] at hs
    push_cast at hs
    simp only [zero_add, pow_zero, pow_one, div_one] at hs
    linarith only [hs]
  have hq_nonneg : 0 ≤ 1 - x + x ^ 2 / 2 := by
    have : 1 - x + x ^ 2 / 2 = (1 - x / 2) ^ 2 + x ^ 2 / 4 := by ring
    linarith only [this, sq_nonneg (1 - x / 2), sq_nonneg x]
  have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
    have hpoly : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
      have : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) - 1 =
          x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 := by ring
      have hp : 0 ≤ x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 := by positivity
      linarith only [this, hp]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hsum4 hq_nonneg)
  have hhi : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-x)).le
    rw [mul_one, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    exact h1
  rw [abs_le]
  exact ⟨by linarith only [hlo, sq_nonneg x], by linarith only [hhi]⟩

private theorem extractTheta_sub_model_bound_zero {g gB θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hgB_eq : gB = θ / (1 + θ + θ ^ 2))
    (hg_pos : 0 < g) (hg_lt : g < 1 / 3) :
    |basicExtractTheta g - θ| ≤ 1 / (g * (1 - θ)) * (1 + θ + θ ^ 2) * |g - gB| := by
  set θhat := basicExtractTheta g
  set θplus := (1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)
  have hdisc_pos : 0 < -4 * g ^ 2 + (g - 1) ^ 2 := by
    rw [show -4 * g ^ 2 + (g - 1) ^ 2 = (1 - 3 * g) * (1 + g) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hsq_sqrt := Real.sq_sqrt hdisc_pos.le
  have hprod : θhat * θplus = 1 := by
    dsimp [θhat, θplus]; rw [basicExtractTheta_def]
    have halg : ((1 - g) / (2 * g) - 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) *
        ((1 - g) / (2 * g) + 1 / (2 * g) * Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) =
        ((1 - g) ^ 2 - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) ^ 2) / (2 * g) ^ 2 := by ring
    rw [halg, hsq_sqrt]; field_simp; ring
  have h1s : g * (θhat + θplus) = 1 - g := by
    have : θhat + θplus = (1 - g) / g := by
      dsimp [θhat, θplus]; rw [basicExtractTheta_def]; field_simp; ring
    rw [this]; exact mul_div_cancel₀ _ hg_pos.ne'
  have hquad_g : g * θhat ^ 2 + (g - 1) * θhat + g = 0 := by
    calc g * θhat ^ 2 + (g - 1) * θhat + g
      _ = θhat * (g * (θhat + θplus) + (g - 1)) - (g * (θhat * θplus) - g) := by ring
      _ = 0 := by rw [h1s, hprod, mul_one]; ring
  have hquad_θ : gB * θ ^ 2 + (gB - 1) * θ + gB = 0 := by
    rw [hgB_eq]; have : 1 + θ + θ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hmul : (1 - g - g * (θhat + θ)) * (θhat - θ) = (g - gB) * (1 + θ + θ ^ 2) := by
    have hfact : (g * θhat ^ 2 + (g - 1) * θhat + g) - (gB * θ ^ 2 + (gB - 1) * θ + gB) =
        (g * (θhat + θ) + g - 1) * (θhat - θ) + (g - gB) * (θ ^ 2 + θ + 1) := by ring
    rw [hquad_g, hquad_θ, sub_zero] at hfact; linarith
  have h2g_θhat : 2 * g * θhat = 1 - g - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by
    dsimp [θhat]; rw [basicExtractTheta_def]; field_simp
  have hcoeff_lo : g * (1 - θ) ≤ 1 - g - g * (θhat + θ) := by
    have h1 : 2 * (1 - g - g * (θhat + θ)) =
        (1 - 3 * g) + 2 * g * (1 - θ) + Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by
      calc 2 * (1 - g - g * (θhat + θ)) = 2 - 2 * g - 2 * g * θhat - 2 * g * θ := by ring
        _ = 2 - 2 * g - (1 - g - Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2)) - 2 * g * θ := by
            rw [h2g_θhat]
        _ = (1 - 3 * g) + 2 * g * (1 - θ) + Real.sqrt (-4 * g ^ 2 + (g - 1) ^ 2) := by ring
    linarith [Real.sqrt_nonneg (-4 * g ^ 2 + (g - 1) ^ 2)]
  have habs_eq : |1 - g - g * (θhat + θ)| * |θhat - θ| = |g - gB| * (1 + θ + θ ^ 2) := by
    rw [← abs_mul, hmul, abs_mul, abs_of_pos (by positivity : 0 < 1 + θ + θ ^ 2)]
  have hdiv : |θhat - θ| ≤ |g - gB| * (1 + θ + θ ^ 2) / (g * (1 - θ)) :=
    (le_div_iff₀ (mul_pos hg_pos (sub_pos.mpr hθ_lt))).mpr (by
      linarith [mul_le_mul_of_nonneg_right (hcoeff_lo.trans (le_abs_self _)) (abs_nonneg (θhat -
        θ)),
        habs_eq])
  exact hdiv.trans_eq (by ring)

private theorem basicRatioG_zero_eq {L y₀ y₁ y₂ y₃ v₀ v₁ v₂ ε : ℝ}
    (hε : ε ≠ 0) (hd0 : y₁ - y₀ = ε ^ 3 * v₀) (hd1 : y₂ - y₁ = ε ^ 3 * v₁)
    (hd2 : y₃ - y₂ = ε ^ 3 * v₂) (hv1 : v₁ ≠ 0) (hsum : v₀ + v₁ + v₂ ≠ 0) :
    1 - 3 * basicRatioG (L + y₀) (L + y₁) (L + y₂) (L + y₃) =
      (-2 * v₁ * (v₂ - 2 * v₁ + v₀) + 3 * (v₁ - v₀) * (v₂ - v₁)) / (v₁ * (v₀ + v₁ + v₂)) := by
  rw [basicRatioG_def, show L + y₀ - (L + y₁) = -(ε ^ 3 * v₀) by linarith,
    show L + y₂ - (L + y₃) = -(ε ^ 3 * v₂) by linarith,
    show L + y₁ - (L + y₂) = -(ε ^ 3 * v₁) by linarith,
    show L + y₀ - (L + y₃) = -(ε ^ 3 * (v₀ + v₁ + v₂)) by linarith]
  have hden1 : -(ε ^ 3 * v₁) * -(ε ^ 3 * (v₀ + v₁ + v₂)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hε) hv1))
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hε) hsum))
  have hden2 : v₁ * (v₀ + v₁ + v₂) ≠ 0 := mul_ne_zero hv1 hsum
  field_simp; ring

private theorem basicTheta_zero_approx_bounds {ε b ω : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hω : 0 < ω) (hsmall : b * (2 * Real.pi / ω) * ε ≤ 1 / 2) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    let gB : ℝ := θ / (1 + θ + θ ^ 2)
    1 / 2 ≤ θ ∧ θ < 1 ∧ 1 - θ ≤ b * T * ε ∧ b * T * ε / 2 ≤ 1 - θ ∧
      |(1 - θ) - b * T * ε| ≤ (b * T) ^ 2 / 2 * ε ^ 2 ∧
      |(1 - 3 * gB) - (b * T * ε) ^ 2 / 3| ≤ 2 * (b * T) ^ 3 * ε ^ 3 := by
  intro T θ gB
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hθ_pos := basicTheta_pos ε b ω
  have hθ_eq : θ = Real.exp (-(b * T * ε)) := by dsimp [θ, T]; rw [basicTheta_def]; congr 1; ring
  have hθ_lt : θ < 1 := by
    rw [hθ_eq, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (mul_pos hb hT_pos) hε)
  have h_le : 1 - b * T * ε ≤ θ := by rw [hθ_eq]; linarith [Real.add_one_le_exp (-(b * T * ε))]
  have h_inv_ge : 1 + b * T * ε ≤ θ⁻¹ := by
    have heq : θ⁻¹ = Real.exp (b * T * ε) := by rw [hθ_eq, ← Real.exp_neg, neg_neg]
    linarith [Real.add_one_le_exp (b * T * ε)]
  have hbt_sm : b * T * ε ≤ 1 / 2 := hsmall
  have h_one_sub_lo : b * T * ε / 2 ≤ 1 - θ := by
    have hprod : θ * (1 + b * T * ε) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left h_inv_ge hθ_pos.le; rwa [mul_inv_cancel₀ hθ_pos.ne'] at h
    have hm := mul_le_mul_of_nonneg_left (by linarith only [hbt_sm] : 1 + b * T * ε ≤ 2)
      (sub_nonneg.mpr hθ_lt.le)
    have hexp : (1 - θ) * (1 + b * T * ε) = 1 + b * T * ε - θ * (1 + b * T * ε) := by ring
    linarith only [hprod, hm, hexp]
  have h_exp : |(1 - θ) - b * T * ε| ≤ (b * T) ^ 2 / 2 * ε ^ 2 := by
    have h := abs_exp_neg_sub_one_sub_le (by positivity : 0 ≤ b * T * ε)
    rw [← hθ_eq, abs_sub_comm] at h
    rw [show |(1 - θ) - b * T * ε| = |1 - b * T * ε - θ| from congrArg abs (by ring)]
    exact h.trans_eq (by ring)
  have h_gB : |(1 - 3 * gB) - (b * T * ε) ^ 2 / 3| ≤ 2 * (b * T) ^ 3 * ε ^ 3 := by
    let D : ℝ := 1 + θ + θ ^ 2
    have hD_lo : 1 ≤ D := by dsimp [D]; linarith only [hθ_pos, sq_nonneg θ]
    have hD_ne : D ≠ 0 := by linarith only [hD_lo]
    have h13 : 1 - 3 * gB = (1 - θ) ^ 2 / D := by
      dsimp [gB]; change 1 - 3 * (θ / D) = _; field_simp; ring
    have heq : (1 - 3 * gB) - (b * T * ε) ^ 2 / 3 =
        (3 * ((1 - θ) ^ 2 - (b * T * ε) ^ 2) - (b * T * ε) ^ 2 * (D - 3)) / (3 * D) := by
      rw [h13]; field_simp; ring
    have hsq : |(1 - θ) ^ 2 - (b * T * ε) ^ 2| ≤ (b * T) ^ 3 * ε ^ 3 := by
      rw [show (1 - θ) ^ 2 - (b * T * ε) ^ 2 = ((1 - θ) - b * T * ε) * ((1 - θ) + b * T * ε) by
        ring]
      have hbt_nn : 0 ≤ b * T * ε := by positivity
      have hsum : |(1 - θ) + b * T * ε| ≤ 2 * (b * T * ε) := by
        rw [abs_of_nonneg (by linarith only [hθ_lt, hbt_nn])]; linarith only [h_le]
      exact (abs_mul_le h_exp hsum).trans_eq (by ring)
    have hD3 : |D - 3| ≤ 3 * (b * T * ε) := by
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt.le
      rw [show D - 3 = -((1 - θ) * (θ + 2)) by dsimp [D]; ring, abs_neg, abs_mul,
        abs_of_nonneg h1θ, abs_of_pos (by linarith only [hθ_pos] : 0 < θ + 2)]
      exact (mul_le_mul (by linarith only [h_le] : 1 - θ ≤ b * T * ε)
        (by linarith only [hθ_lt] : θ + 2 ≤ 3) (by linarith only [hθ_pos])
        (by positivity)).trans_eq (by ring)
    have h3sq : |3 * ((1 - θ) ^ 2 - (b * T * ε) ^ 2)| ≤ 3 * ((b * T) ^ 3 * ε ^ 3) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hbtD : |(b * T * ε) ^ 2 * (D - 3)| ≤ (b * T * ε) ^ 2 * (3 * (b * T * ε)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left hD3 (sq_nonneg _)
    have hnum : |3 * ((1 - θ) ^ 2 - (b * T * ε) ^ 2) - (b * T * ε) ^ 2 * (D - 3)| ≤
        6 * (b * T) ^ 3 * ε ^ 3 :=
      (abs_sub_le_add h3sq hbtD).trans_eq (by ring)
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 3 * D)]
    exact (div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < 3)
      (by linarith only [hD_lo])).trans_eq (by ring)
  exact ⟨by linarith only [hbt_sm, h_le], hθ_lt, by linarith only [h_le],
    h_one_sub_lo, h_exp, h_gB⟩

private theorem zero_ratio_approx_bound
    {L b T ε C₂ C6 Cv Cd1 C1g Cg Kθ y₀ y₁ y₂ y₃ v₀ v₁ v₂ : ℝ}
    (hT : 0 < T) (hε_pos : 0 < ε) (hb : 0 < b) (hC₂ : 0 < C₂)
    (hC6 : 0 ≤ C6) (hCv : 0 ≤ Cv) (hCd1 : 0 ≤ Cd1) (hC1g_nn : 0 ≤ C1g)
    (hC1g_def : C1g = (3 * (3 * C₂ * (8 * C6) + 2 * Cv * (b * T) ^ 2 * C₂ +
      3 * Cd1 * (b * T * C₂ + Cd1) + 3 * (b * T * C₂) * Cd1) +
      (b * T) ^ 2 * (15 / 2 * C₂ * Cv)) / (9 * C₂ ^ 2 / 4))
    (hCg_def : Cg = (C1g + 2 * (b * T) ^ 3) / 3) (hKθ_def : Kθ = 36 * Cg / (b * T))
    (hbt : b * T * ε ≤ 1 / 2) (hC1g_sm : C1g * ε ≤ (b * T) ^ 2 / 6)
    (hd0 : y₁ - y₀ = ε ^ 3 * v₀) (hd1 : y₂ - y₁ = ε ^ 3 * v₁) (hd2 : y₃ - y₂ = ε ^ 3 * v₂)
    (hv0_lo : C₂ / 2 ≤ v₀) (hv0_hi : v₀ ≤ 3 * C₂ / 2) (hv1_lo : C₂ / 2 ≤ v₁) (hv1_hi : v₁ ≤
      3 * C₂ / 2)
    (hv2_lo : C₂ / 2 ≤ v₂) (hv2_hi : v₂ ≤ 3 * C₂ / 2)
    (hv1c : |v₁ - C₂| ≤ Cv * ε) (hv0c : |v₀ - C₂| ≤ Cv * ε) (hv2c : |v₂ - C₂| ≤ Cv * ε)
    (hv10 : |(v₁ - v₀) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2)
    (hv21 : |(v₂ - v₁) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2)
    (hv21_abs : |v₂ - v₁| ≤ (b * T * C₂ + Cd1) * ε)
    (hv2d : |(v₂ - 2 * v₁ + v₀) - (b * T) ^ 2 * C₂ * ε ^ 2| ≤ 8 * C6 * ε ^ 3)
    (hθ_approx : 1 / 2 ≤ basicTheta ε b (2 * Real.pi / T) ∧
      basicTheta ε b (2 * Real.pi / T) < 1 ∧
      b * T * ε / 2 ≤ 1 - basicTheta ε b (2 * Real.pi / T) ∧
      |(1 - 3 * (basicTheta ε b (2 * Real.pi / T) / (1 + basicTheta ε b (2 * Real.pi / T) +
        basicTheta ε b (2 * Real.pi / T) ^ 2))) - (b * T * ε) ^ 2 / 3| ≤ 2 * (b * T) ^ 3 * ε ^ 3) :
    |basicExtractTheta (basicRatioG (L + y₀) (L + y₁) (L + y₂) (L + y₃)) -
        basicTheta ε b (2 * Real.pi / T)| ≤ Kθ * ε ^ 2 := by
  set θ := basicTheta ε b (2 * Real.pi / T)
  set g := basicRatioG (L + y₀) (L + y₁) (L + y₂) (L + y₃)
  set gB := θ / (1 + θ + θ ^ 2)
  obtain ⟨hθ_half, hθ_lt, h1θ_lo, hgB_approx⟩ := hθ_approx
  have hv1_pos : 0 < v₁ := by linarith only [hC₂, hv1_lo]
  have hsum_pos : 0 < v₀ + v₁ + v₂ := by linarith only [hC₂, hv0_lo, hv1_lo, hv2_lo]
  have h13g_eq := basicRatioG_zero_eq (L := L) hε_pos.ne' hd0 hd1 hd2 hv1_pos.ne' hsum_pos.ne'
  let Nu : ℝ := -2 * v₁ * (v₂ - 2 * v₁ + v₀) + 3 * (v₁ - v₀) * (v₂ - v₁)
  let Du : ℝ := v₁ * (v₀ + v₁ + v₂)
  have hDu_lo : 3 * C₂ ^ 2 / 4 ≤ Du := by
    calc 3 * C₂ ^ 2 / 4 = (C₂ / 2) * (3 * C₂ / 2) := by ring
      _ ≤ v₁ * (v₀ + v₁ + v₂) :=
        mul_le_mul hv1_lo (by linarith only [hv0_lo, hv1_lo, hv2_lo])
          (by positivity) (by positivity)
  have hDu_pos : 0 < Du := lt_of_lt_of_le (by positivity) hDu_lo
  have hNu_bd : |Nu - (b * T) ^ 2 * C₂ ^ 2 * ε ^ 2| ≤ (3 * C₂ * (8 * C6) +
      2 * Cv * (b * T) ^ 2 * C₂ + 3 * Cd1 * (b * T * C₂ + Cd1) +
        3 * (b * T * C₂) * Cd1) * ε ^ 3 := by
    rw [show Nu - (b * T) ^ 2 * C₂ ^ 2 * ε ^ 2 =
      -2 * v₁ * ((v₂ - 2 * v₁ + v₀) - (b * T) ^ 2 * C₂ * ε ^ 2) -
        2 * (v₁ - C₂) * ((b * T) ^ 2 * C₂ * ε ^ 2) +
        3 * ((v₁ - v₀) + b * T * C₂ * ε) * (v₂ - v₁) -
        3 * (b * T * C₂ * ε) * ((v₂ - v₁) + b * T * C₂ * ε) by dsimp [Nu]; ring]
    have h2v1 : |-2 * v₁| ≤ 3 * C₂ := by
      rw [abs_mul, abs_neg, abs_two, abs_of_pos hv1_pos]; linarith only [hv1_hi]
    have h2vc : |2 * (v₁ - C₂)| ≤ 2 * (Cv * ε) := by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hv1c zero_le_two
    have h3v10 : |3 * ((v₁ - v₀) + b * T * C₂ * ε)| ≤ 3 * (Cd1 * ε ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hv10 (by positivity)
    have h3bt : |3 * (b * T * C₂ * ε)| ≤ 3 * (b * T * C₂ * ε) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3), abs_of_nonneg (by positivity)]
    have hbt_sq : |(b * T) ^ 2 * C₂ * ε ^ 2| ≤ (b * T) ^ 2 * C₂ * ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
    have ha : |-2 * v₁ * ((v₂ - 2 * v₁ + v₀) - (b * T) ^ 2 * C₂ * ε ^ 2)| ≤
      3 * C₂ * (8 * C6) * ε ^ 3 :=
      (abs_mul_le h2v1 hv2d).trans_eq (by ring)
    have hb' : |2 * (v₁ - C₂) * ((b * T) ^ 2 * C₂ * ε ^ 2)| ≤ 2 * Cv * (b * T) ^ 2 * C₂ * ε ^ 3 :=
      (abs_mul_le h2vc hbt_sq).trans_eq (by ring)
    have hc' : |3 * ((v₁ - v₀) + b * T * C₂ * ε) * (v₂ - v₁)| ≤
      3 * Cd1 * (b * T * C₂ + Cd1) * ε ^ 3 :=
      (abs_mul_le h3v10 hv21_abs).trans_eq (by ring)
    have hd' : |3 * (b * T * C₂ * ε) * ((v₂ - v₁) + b * T * C₂ * ε)| ≤
      3 * (b * T * C₂) * Cd1 * ε ^ 3 :=
      (abs_mul_le h3bt hv21).trans_eq (by ring)
    exact (abs_sub_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_sub_le_add ha hb') hc')) hd').trans_eq (by ring)
  have hDu_bd : |Du - 3 * C₂ ^ 2| ≤ (15 / 2 * C₂ * Cv) * ε := by
    rw [show Du - 3 * C₂ ^ 2 = (v₁ - C₂) * (v₀ + v₁ + v₂) +
      C₂ * ((v₀ - C₂) + (v₁ - C₂) + (v₂ - C₂)) by dsimp [Du]; ring]
    have hsum : |v₀ + v₁ + v₂| ≤ 9 * C₂ / 2 := by
      rw [abs_of_pos hsum_pos]; linarith only [hv0_hi, hv1_hi, hv2_hi]
    have ha : |(v₁ - C₂) * (v₀ + v₁ + v₂)| ≤ 9 / 2 * C₂ * Cv * ε :=
      (abs_mul_le hv1c hsum).trans_eq (by ring)
    have hC2_abs : |C₂| ≤ C₂ := by rw [abs_of_pos hC₂]
    have hb' : |C₂ * ((v₀ - C₂) + (v₁ - C₂) + (v₂ - C₂))| ≤ 3 * C₂ * Cv * ε :=
      (abs_mul_le hC2_abs (abs_add3_le hv0c hv1c hv2c)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ha hb')).trans_eq (by ring)
  have hg_approx1 : |(1 - 3 * g) - (b * T * ε) ^ 2 / 3| ≤ C1g * ε ^ 3 := by
    have heq : (1 - 3 * g) - (b * T * ε) ^ 2 / 3 =
        (3 * (Nu - (b * T) ^ 2 * C₂ ^ 2 * ε ^ 2) - (b * T * ε) ^ 2 * (Du - 3 * C₂ ^ 2)) /
          (3 * Du) := by
      rw [h13g_eq]; dsimp [Nu, Du]; field_simp [hv1_pos.ne', hsum_pos.ne']; ring
    have h3Nu : |3 * (Nu - (b * T) ^ 2 * C₂ ^ 2 * ε ^ 2)| ≤ 3 * ((3 * C₂ * (8 * C6) +
        2 * Cv * (b * T) ^ 2 * C₂ + 3 * Cd1 * (b * T * C₂ + Cd1) +
          3 * (b * T * C₂) * Cd1) * ε ^ 3) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hNu_bd (by positivity)
    have hbtDu : |(b * T * ε) ^ 2 * (Du - 3 * C₂ ^ 2)| ≤
      (b * T * ε) ^ 2 * ((15 / 2 * C₂ * Cv) * ε) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hDu_bd (sq_nonneg _)
    have hnum : |3 * (Nu - (b * T) ^ 2 * C₂ ^ 2 * ε ^ 2) - (b * T * ε) ^ 2 * (Du - 3 * C₂ ^ 2)| ≤
        (3 * (3 * C₂ * (8 * C6) + 2 * Cv * (b * T) ^ 2 * C₂ +
          3 * Cd1 * (b * T * C₂ + Cd1) + 3 * (b * T * C₂) * Cd1) +
          (b * T) ^ 2 * (15 / 2 * C₂ * Cv)) * ε ^ 3 :=
      (abs_sub_le_add h3Nu hbtDu).trans_eq (by ring)
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 3 * Du)]
    exact (div_le_div₀ (by positivity) hnum (by positivity : 0 < 9 * C₂ ^ 2 / 4)
      (by linarith only [hDu_lo])).trans_eq
      (by rw [hC1g_def]; exact (div_mul_eq_mul_div _ _ _).symm)
  have hg_sub_gB : |g - gB| ≤ Cg * ε ^ 3 := by
    have h3 : 3 * (g - gB) =
        ((1 - 3 * gB) - (b * T * ε) ^ 2 / 3) - ((1 - 3 * g) - (b * T * ε) ^ 2 / 3) := by ring
    have hbd : 3 * |g - gB| ≤ (C1g + 2 * (b * T) ^ 3) * ε ^ 3 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 3), ← abs_mul, h3]
      exact (abs_sub_le_add hgB_approx hg_approx1).trans_eq (by ring)
    rw [hCg_def]; linarith only [hbd]
  have h1g2 : C1g * ε ^ 3 ≤ (b * T * ε) ^ 2 / 6 :=
    (mul_le_mul_of_nonneg_right hC1g_sm (sq_nonneg ε)).trans_eq' (by ring) |>.trans_eq (by ring)
  have hbt_sq : (b * T * ε) ^ 2 ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hbt 2
  have hg_ab := abs_le.mp hg_approx1
  have hg_lo : 1 / 6 ≤ g := by linarith only [hg_ab.2, h1g2, hbt_sq]
  have hg_lt : g < 1 / 3 := by
    have hbt_pos : 0 < (b * T * ε) ^ 2 := by positivity
    linarith only [hg_ab.1, h1g2, hbt_pos]
  have hbd := extractTheta_sub_model_bound_zero (by linarith only [hθ_half]) hθ_lt rfl
    (by linarith only [hg_lo]) hg_lt
  have hden_lo : b * T * ε / 12 ≤ g * (1 - θ) :=
    (by ring : b * T * ε / 12 = (1 / 6) * (b * T * ε / 2)).trans_le
      (mul_le_mul hg_lo h1θ_lo (by positivity) (by positivity))
  have hinv : 1 / (g * (1 - θ)) ≤ 12 / (b * T * ε) := by
    have := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < b * T * ε / 12) hden_lo
    rwa [div_div_eq_mul_div, one_mul] at this
  have hD3 : 1 + θ + θ ^ 2 ≤ 3 := by
    have hθ2 : θ ^ 2 ≤ 1 := by
      rw [sq]; exact (mul_le_of_le_one_right (by linarith only [hθ_half]) hθ_lt.le).trans hθ_lt.le
    linarith only [hθ_lt, hθ2]
  have hCg_nn : 0 ≤ Cg := by rw [hCg_def]; positivity
  calc |basicExtractTheta g - θ| ≤ 1 / (g * (1 - θ)) * (1 + θ + θ ^ 2) * |g - gB| := hbd
    _ ≤ (12 / (b * T * ε)) * 3 * (Cg * ε ^ 3) :=
      mul_le_mul
        (mul_le_mul hinv hD3 (by linarith only [hθ_half, sq_nonneg θ]) (by positivity))
        hg_sub_gB (abs_nonneg _) (by positivity)
    _ = Kθ * ε ^ 2 := by rw [hKθ_def]; field_simp [hε_pos.ne', hb.ne', hT.ne']; ring

private theorem zero_extractL_bound
    {L b T ε C₂ My0 Cv Cd1 Kθ Cden C_L θ θhat y₀ y₁ y₂ v₀ v₁ : ℝ}
    (hT : 0 < T) (hε_pos : 0 < ε) (hb : 0 < b) (hC₂ : 0 < C₂)
    (hCden_def : Cden = Cd1 + (b * T) ^ 2 * C₂ + 3 / 4 * (b * T) ^ 2 * C₂ + b * T * Cv +
      3 / 2 * C₂ * Kθ)
    (hCL_def : C_L = My0 + 9 * C₂ / (2 * b * T))
    (hCden_sm : Cden * ε ≤ b * T * C₂)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (h1θ_hi : 1 - θ ≤ b * T * ε)
    (h_exp_sub : |(1 - θ) - b * T * ε| ≤ (b * T) ^ 2 / 2 * ε ^ 2)
    (hy0_bd : |y₀| ≤ My0 * ε ^ 2)
    (hd0 : y₁ - y₀ = ε ^ 3 * v₀) (hd1 : y₂ - y₁ = ε ^ 3 * v₁)
    (hv0_pos : 0 < v₀) (hv0_hi : v₀ ≤ 3 * C₂ / 2) (hv1_pos : 0 < v₁) (hv1_hi : v₁ ≤ 3 * C₂ / 2)
    (hv0c : |v₀ - C₂| ≤ Cv * ε) (hv10 : |(v₁ - v₀) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2)
    (hθhat : |θhat - θ| ≤ Kθ * ε ^ 2) :
    (L + y₀) - (1 + θhat) * (L + y₁) + θhat * (L + y₂) ≠ 0 ∧
      |basicExtractL θhat (L + y₀) (L + y₁) (L + y₂) - L| ≤ C_L * ε ^ 2 := by
  let d₀ := y₁ - y₀; let d₁ := y₂ - y₁
  have hden_err : |(θhat * d₁ - d₀) + 2 * b * T * C₂ * ε ^ 4| ≤ Cden * ε ^ 5 := by
    rw [show (θhat * d₁ - d₀) + 2 * b * T * C₂ * ε ^ 4 = ε ^ 3 *
      (θ * ((v₁ - v₀) + b * T * C₂ * ε) - b * T * C₂ * ε * (θ - 1) -
        ((1 - θ) - b * T * ε) * v₀ - b * T * ε * (v₀ - C₂) + (θhat - θ) * v₁) by
        dsimp [d₀, d₁]; rw [hd0, hd1]; ring, abs_mul, abs_of_pos (pow_pos hε_pos 3)]
    have hθ1 : |θ - 1| ≤ b * T * ε := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hθ_lt])]; exact h1θ_hi
    have hθa : |θ| ≤ 1 := by rw [abs_of_pos hθ_pos]; exact hθ_lt.le
    have hbtC : |b * T * C₂ * ε| ≤ b * T * C₂ * ε := by rw [abs_of_nonneg (by positivity)]
    have hv0a : |v₀| ≤ 3 * C₂ / 2 := by rw [abs_of_pos hv0_pos]; exact hv0_hi
    have hbt : |b * T * ε| ≤ b * T * ε := by rw [abs_of_nonneg (by positivity)]
    have hv1a : |v₁| ≤ 3 * C₂ / 2 := by rw [abs_of_pos hv1_pos]; exact hv1_hi
    have hsum : |θ * ((v₁ - v₀) + b * T * C₂ * ε) - b * T * C₂ * ε * (θ - 1) -
        ((1 - θ) - b * T * ε) * v₀ - b * T * ε * (v₀ - C₂) + (θhat - θ) * v₁| ≤
        Cden * ε ^ 2 :=
      ((abs_add_le _ _).trans (add_le_add
        (abs_sub_le_add (abs_sub_le_add (abs_sub_le_add (abs_mul_le hθa hv10) (abs_mul_le hbtC hθ1))
          (abs_mul_le h_exp_sub hv0a)) (abs_mul_le hbt hv0c))
        (abs_mul_le hθhat hv1a))).trans_eq (by rw [hCden_def]; ring)
    exact (mul_le_mul_of_nonneg_left hsum (pow_pos hε_pos 3).le).trans_eq (by ring)
  have hden_neg : θhat * d₁ - d₀ ≤ -(b * T * C₂) * ε ^ 4 := by
    have h1 := (abs_le.mp hden_err).2
    have h2 : Cden * ε ^ 5 ≤ b * T * C₂ * ε ^ 4 :=
      (mul_le_mul_of_nonneg_right hCden_sm (pow_nonneg hε_pos.le 4)).trans_eq' (by ring)
    linarith only [h1, h2]
  have hpos4 : 0 < b * T * C₂ * ε ^ 4 := by positivity
  have hden_ne : θhat * d₁ - d₀ ≠ 0 := by linarith only [hden_neg, hpos4]
  have hD : (L + y₀) - (1 + θhat) * (L + y₁) + θhat * (L + y₂) = θhat * d₁ - d₀ := by
    dsimp [d₀, d₁]; ring
  have hD_ne : (L + y₀) - (1 + θhat) * (L + y₁) + θhat * (L + y₂) ≠ 0 := by rw [hD]; exact hden_ne
  have hL_eq : basicExtractL θhat (L + y₀) (L + y₁) (L + y₂) - L =
      y₀ - d₀ * (d₀ + d₁) / (θhat * d₁ - d₀) := by
    rw [basicExtractL_def, hD]; field_simp [hden_ne]; ring
  refine ⟨hD_ne, ?_⟩
  rw [hL_eq]
  have hden_abs : b * T * C₂ * ε ^ 4 ≤ |θhat * d₁ - d₀| := by
    rw [abs_of_neg (by linarith only [hden_neg, hpos4])]; linarith only [hden_neg]
  have hd0_bd : |d₀| ≤ 3 / 2 * C₂ * ε ^ 3 := by
    dsimp [d₀]; rw [hd0, abs_mul, abs_of_pos (pow_pos hε_pos 3), abs_of_pos hv0_pos]
    exact (mul_le_mul_of_nonneg_left hv0_hi (pow_pos hε_pos 3).le).trans_eq (by ring)
  have hd1_bd : |d₁| ≤ 3 / 2 * C₂ * ε ^ 3 := by
    dsimp [d₁]; rw [hd1, abs_mul, abs_of_pos (pow_pos hε_pos 3), abs_of_pos hv1_pos]
    exact (mul_le_mul_of_nonneg_left hv1_hi (pow_pos hε_pos 3).le).trans_eq (by ring)
  have hfrac : |d₀ * (d₀ + d₁) / (θhat * d₁ - d₀)| ≤ 9 * C₂ / (2 * b * T) * ε ^ 2 := by
    rw [abs_div]
    have hsum : |d₀ + d₁| ≤ 3 * C₂ * ε ^ 3 :=
      (abs_add_le d₀ d₁).trans (by linarith only [hd0_bd, hd1_bd])
    have hnum := (abs_mul_le hd0_bd hsum).trans_eq (by ring :
      (3 / 2 * C₂ * ε ^ 3) * (3 * C₂ * ε ^ 3) = 9 / 2 * C₂ ^ 2 * ε ^ 6)
    calc |d₀ * (d₀ + d₁)| / |θhat * d₁ - d₀|
      _ ≤ (9 / 2 * C₂ ^ 2 * ε ^ 6) / (b * T * C₂ * ε ^ 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_abs
      _ = 9 * C₂ / (2 * b * T) * ε ^ 2 := by field_simp [hε_pos.ne', hb.ne', hT.ne', hC₂.ne']
  exact (abs_sub_le_add hy0_bd hfrac).trans_eq (by rw [hCL_def]; ring)

private theorem basictheo_riccati_zero_v_bounds
    {b L ω t T C6 C₂ Mdu3 Mdu4 My0 Cv Cd1 ε : ℝ} {x x_ex : ℝ → ℝ}
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t) (hT_def : T = 2 * Real.pi / ω) (hT_pos : 0 < T)
    (hC6_nn : 0 ≤ C6) (hC₂_def : C₂ = 2 * b ^ 2 * T / (3 * ω)) (hC₂_pos : 0 < C₂)
    (hdu3_le : ∀ k ≤ 2,
      |zeroU3 b ω (t + ((k + 1 : ℕ) : ℝ) * T) - zeroU3 b ω (t + (k : ℝ) * T)| ≤ Mdu3)
    (hdu4_le : ∀ k ≤ 2,
      |zeroU4 b ω (t + ((k + 1 : ℕ) : ℝ) * T) - zeroU4 b ω (t + (k : ℝ) * T)| ≤ Mdu4)
    (hMy0_def : My0 = |zeroU1 b ω t| + |zeroU2 b ω t| + |zeroU3 b ω t| + |zeroU4 b ω t| + C6)
    (hCv_def : Cv = Mdu3 + Mdu4 + 2 * C6)
    (hCd1_def : Cd1 = 2 * Mdu4 + 4 * C6)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hCv_sm : Cv * ε ≤ C₂ / 2)
    (h_rem_ex : ∀ s ∈ Set.Icc 0 (t + 3 * T), |x_ex s - L - zeroApprox ε b ω s| ≤ C6 * ε ^ 6)
    (heq_on : Set.EqOn x x_ex (Set.Icc 0 (t + 3 * T))) :
    let s : ℕ → ℝ := fun k ↦ t + (k : ℝ) * T
    let y : ℕ → ℝ := fun k ↦ x (s k) - L
    let d : ℕ → ℝ := fun k ↦ y (k + 1) - y k
    let v : ℕ → ℝ := fun k ↦ d k / ε ^ 3
    |y 0| ≤ My0 * ε ^ 2 ∧
      (∀ k ≤ 2, |v k - C₂| ≤ Cv * ε ∧ C₂ / 2 ≤ v k ∧ v k ≤ 3 * C₂ / 2) ∧
      (∀ k ≤ 1, |(v (k + 1) - v k) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2 ∧
        |v (k + 1) - v k| ≤ (b * T * C₂ + Cd1) * ε) ∧
      |(v 2 - 2 * v 1 + v 0) - (b * T) ^ 2 * C₂ * ε ^ 2| ≤ 8 * C6 * ε ^ 3 := by
  intro s y d v
  let R : ℕ → ℝ := fun k ↦ y k - zeroApprox ε b ω (s k)
  let du3 : ℕ → ℝ := fun k ↦ zeroU3 b ω (s (k + 1)) - zeroU3 b ω (s k)
  let du4 : ℕ → ℝ := fun k ↦ zeroU4 b ω (s (k + 1)) - zeroU4 b ω (s k)
  have hs_mem : ∀ k ≤ 3, s k ∈ Set.Icc 0 (t + 3 * T) := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hmul : (k : ℝ) * T ≤ 3 * T := mul_le_mul_of_nonneg_right hk' hT_pos.le
    dsimp [s]; exact ⟨by positivity, by linarith only [hmul]⟩
  have hR_bd : ∀ k ≤ 3, |R k| ≤ C6 * ε ^ 6 := fun k hk ↦ by
    have h := h_rem_ex (s k) (hs_mem k hk); rwa [← heq_on (hs_mem k hk)] at h
  have hy0_bd : |y 0| ≤ My0 * ε ^ 2 := by
    have hs0 : s 0 = t := by dsimp [s]; simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [show y 0 = ε ^ 2 * zeroU1 b ω t + ε ^ 3 * zeroU2 b ω t +
      ε ^ 4 * zeroU3 b ω t + ε ^ 5 * zeroU4 b ω t + R 0 by
      dsimp [R]; rw [hs0, zeroApprox_def]; ring]
    have hε4_le1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_one
    have hr0 : |R 0| ≤ C6 * ε ^ 2 := by
      calc |R 0| ≤ C6 * ε ^ 6 := hR_bd 0 (by omega)
        _ = (C6 * ε ^ 2) * ε ^ 4 := by ring
        _ ≤ (C6 * ε ^ 2) * 1 := mul_le_mul_of_nonneg_left hε4_le1 (by positivity)
        _ = C6 * ε ^ 2 := mul_one _
    exact ((abs_add_le _ _).trans (add_le_add (abs_add4_le
      (abs_pow_mul_le_pow (k := 2) (m := 2) le_rfl hε_pos.le hε_le_one (le_refl _))
      (abs_pow_mul_le_pow (k := 3) (m := 2) (by omega) hε_pos.le hε_le_one (le_refl _))
      (abs_pow_mul_le_pow (k := 4) (m := 2) (by omega) hε_pos.le hε_le_one (le_refl _))
      (abs_pow_mul_le_pow (k := 5) (m := 2) (by omega) hε_pos.le hε_le_one (le_refl _)))
      hr0)).trans_eq (by rw [hMy0_def]; ring)
  have hu1_per : ∀ k : ℕ, zeroU1 b ω (s (k + 1)) = zeroU1 b ω (s k) := fun k ↦ by
    rw [show s (k + 1) = s k + 2 * Real.pi / ω by dsimp [s]; rw [← hT_def]; push_cast; ring]
    exact zeroU1_add_period b hω.ne' (s k)
  have hu2_per : ∀ k : ℕ, zeroU2 b ω (s (k + 1)) - zeroU2 b ω (s k) = C₂ := fun k ↦ by
    rw [show s (k + 1) = s k + 2 * Real.pi / ω by dsimp [s]; rw [← hT_def]; push_cast; ring]
    rw [hC₂_def, hT_def]; exact zeroU2_add_period b hω.ne' (s k)
  have hv_eq : ∀ k : ℕ,
      v k = C₂ + ε * du3 k + ε ^ 2 * du4 k + (R (k + 1) - R k) / ε ^ 3 := fun k ↦ by
    have h1 := hu1_per k
    have h2 : zeroU2 b ω (s (k + 1)) = zeroU2 b ω (s k) + C₂ := by
      linarith only [hu2_per k]
    have hd_eq : d k = ε ^ 3 * C₂ + ε ^ 4 * du3 k + ε ^ 5 * du4 k + (R (k + 1) - R k) := by
      dsimp [d, R, du3, du4]; rw [zeroApprox_def, zeroApprox_def, h1, h2]; ring
    dsimp [v]; rw [hd_eq]; field_simp [hε_pos.ne']
  have hv_bd : ∀ k ≤ 2, |v k - C₂| ≤ Cv * ε ∧ C₂ / 2 ≤ v k ∧ v k ≤ 3 * C₂ / 2 := fun k hk ↦ by
    have ht3 : |(R (k + 1) - R k) / ε ^ 3| ≤ 2 * C6 * ε := by
      rw [abs_div, abs_of_pos (pow_pos hε_pos 3), div_le_iff₀ (pow_pos hε_pos 3)]
      have hsub := abs_sub_le_add (hR_bd (k + 1) (by omega)) (hR_bd k (by omega))
      have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le_one
      calc |R (k + 1) - R k| ≤ 2 * C6 * ε ^ 6 := by linarith only [hsub]
        _ = (2 * C6 * ε * ε ^ 3) * ε ^ 2 := by ring
        _ ≤ (2 * C6 * ε * ε ^ 3) * 1 := mul_le_mul_of_nonneg_left hε2_le1 (by positivity)
        _ = 2 * C6 * ε * ε ^ 3 := mul_one _
    have hd3' : |ε * du3 k| ≤ Mdu3 * ε := by
      simpa only [pow_one] using abs_pow_mul_le_pow (k := 1) (m := 1) le_rfl hε_pos.le
        hε_le_one (hdu3_le k hk)
    have hd4' : |ε ^ 2 * du4 k| ≤ Mdu4 * ε := by
      simpa only [pow_one] using abs_pow_mul_le_pow (k := 2) (m := 1) (by omega) hε_pos.le
        hε_le_one (hdu4_le k hk)
    have herr : |v k - C₂| ≤ Cv * ε := by
      rw [show v k - C₂ = ε * du3 k + ε ^ 2 * du4 k + (R (k + 1) - R k) / ε ^ 3 by
        rw [hv_eq k]; ring]
      exact (abs_add3_le hd3' hd4' ht3).trans_eq (by rw [hCv_def]; ring)
    have hab := abs_le.mp herr
    exact ⟨herr, by linarith only [hab.1, hCv_sm], by linarith only [hab.2, hCv_sm]⟩
  have hdu3_diff : ∀ k : ℕ, du3 (k + 1) - du3 k = -b * T * C₂ := fun k ↦ by
    have hsh1 : s (k + 1) = s k + T := by dsimp [s]; push_cast; ring
    have hsh2 : s (k + 2) = s k + 2 * T := by dsimp [s]; push_cast; ring
    dsimp [du3]; rw [hsh1, hsh2]
    have h := zeroU3_second_diff b hω.ne' (s k)
    dsimp only at h
    rw [← hT_def] at h
    rw [← hC₂_def] at h
    linarith only [h]
  have hv1_diff : ∀ k ≤ 1, |(v (k + 1) - v k) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2 ∧
      |v (k + 1) - v k| ≤ (b * T * C₂ + Cd1) * ε := fun k hk ↦ by
    have heq : (v (k + 1) - v k) + b * T * C₂ * ε = ε ^ 2 * (du4 (k + 1) - du4 k) +
        ((R (k + 2) - R (k + 1)) - (R (k + 1) - R k)) / ε ^ 3 := by
      rw [hv_eq (k + 1), hv_eq k, show du3 (k + 1) = du3 k - b * T * C₂ by
        linarith only [hdu3_diff k]]; ring
    have ht1 : |ε ^ 2 * (du4 (k + 1) - du4 k)| ≤ 2 * Mdu4 * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith only [hdu4_le (k + 1) (by omega), hdu4_le k (by omega)]))
        (sq_pos_of_pos hε_pos).le
    have ht2 : |((R (k + 2) - R (k + 1)) - (R (k + 1) - R k)) / ε ^ 3| ≤ 4 * C6 * ε ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hε_pos 3), div_le_iff₀ (pow_pos hε_pos 3)]
      have h1 := abs_sub_le_add (hR_bd (k + 2) (by omega)) (hR_bd (k + 1) (by omega))
      have h2 := abs_sub_le_add (hR_bd (k + 1) (by omega)) (hR_bd k (by omega))
      have hsub := abs_sub_le_add h1 h2
      calc _ ≤ 4 * C6 * ε ^ 6 := by linarith only [hsub]
        _ = (4 * C6 * ε ^ 2 * ε ^ 3) * ε := by ring
        _ ≤ (4 * C6 * ε ^ 2 * ε ^ 3) * 1 := mul_le_mul_of_nonneg_left hε_le_one (by positivity)
        _ = 4 * C6 * ε ^ 2 * ε ^ 3 := mul_one _
    have h1 : |(v (k + 1) - v k) + b * T * C₂ * ε| ≤ Cd1 * ε ^ 2 := by
      rw [heq]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [hCd1_def]; ring))
    have h2 : |v (k + 1) - v k| ≤ (b * T * C₂ + Cd1) * ε := by
      have htri := abs_add_le ((v (k + 1) - v k) + b * T * C₂ * ε) (-(b * T * C₂ * ε))
      rw [add_neg_cancel_right, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ b * T * C₂ * ε)] at htri
      have hpow : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε_pos.le hε_le_one
      have hMdu4_nn : 0 ≤ Mdu4 := (abs_nonneg _).trans (hdu4_le 0 (by omega))
      have hCd1_nn : 0 ≤ Cd1 := by rw [hCd1_def]; positivity
      calc |v (k + 1) - v k| ≤ Cd1 * ε ^ 2 + b * T * C₂ * ε := by linarith only [htri, h1]
        _ ≤ Cd1 * ε + b * T * C₂ * ε :=
          add_le_add (mul_le_mul_of_nonneg_left hpow hCd1_nn) le_rfl
        _ = (b * T * C₂ + Cd1) * ε := by ring
    exact ⟨h1, h2⟩
  have hv2_diff : |(v 2 - 2 * v 1 + v 0) - (b * T) ^ 2 * C₂ * ε ^ 2| ≤ 8 * C6 * ε ^ 3 := by
    have hdu3_2 : du3 2 = 2 * du3 1 - du3 0 := by linarith only [hdu3_diff 0, hdu3_diff 1]
    have hdu4_3 : du4 2 - 2 * du4 1 + du4 0 = (b * T) ^ 2 * C₂ := by
      have hsh1 : s 1 = s 0 + T := by
        dsimp [s]; simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
      have hsh2 : s 2 = s 0 + 2 * T := by dsimp [s]; push_cast; ring
      have hsh3 : s 3 = s 0 + 3 * T := by dsimp [s]; push_cast; ring
      dsimp [du4]; rw [hsh3, hsh2, hsh1]
      have h := zeroU4_third_diff b hω.ne' (s 0)
      dsimp only at h
      rw [← hT_def] at h
      rw [← hC₂_def] at h
      exact h
    have heq : (v 2 - 2 * v 1 + v 0) - (b * T) ^ 2 * C₂ * ε ^ 2 =
        ((R 3 - R 2) - 2 * (R 2 - R 1) + (R 1 - R 0)) / ε ^ 3 := by
      have hdu4_3' : du4 2 = 2 * du4 1 - du4 0 + (b * T) ^ 2 * C₂ := by linarith only [hdu4_3]
      rw [hv_eq 2, hv_eq 1, hv_eq 0, hdu3_2, hdu4_3']; ring
    rw [heq, abs_div, abs_of_pos (pow_pos hε_pos 3), div_le_iff₀ (pow_pos hε_pos 3)]
    have ha := abs_sub_le_add (hR_bd 3 (by omega)) (hR_bd 2 (by omega))
    have hb' : |2 * (R 2 - R 1)| ≤ 4 * C6 * ε ^ 6 := by
      rw [abs_mul, abs_two]
      linarith only [abs_sub_le_add (hR_bd 2 (by omega)) (hR_bd 1 (by omega))]
    have hc' := abs_sub_le_add (hR_bd 1 (by omega)) (hR_bd 0 (by omega))
    have htot := (abs_add_le ((R 3 - R 2) - 2 * (R 2 - R 1)) (R 1 - R 0)).trans
      (add_le_add (abs_sub_le_add ha hb') hc')
    linarith only [htot]
  exact ⟨hy0_bd, hv_bd, hv1_diff, hv2_diff⟩

private theorem basictheo_riccati_zero_pointwise_step
    {b L ω t T C6 C₂ Mdu3 Mdu4 My0 Cv Cd1 C1g Cg Kθ Cden C_L ε : ℝ} {x x_ex : ℝ → ℝ}
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t) (hT_def : T = 2 * Real.pi / ω) (hT_pos : 0 < T)
    (hC6_nn : 0 ≤ C6) (hC₂_def : C₂ = 2 * b ^ 2 * T / (3 * ω)) (hC₂_pos : 0 < C₂)
    (hCv_nn : 0 ≤ Cv) (hCd1_nn : 0 ≤ Cd1) (hC1g_nn : 0 ≤ C1g) (hKθ_nn : 0 ≤ Kθ)
    (hdu3_le : ∀ k ≤ 2,
      |zeroU3 b ω (t + ((k + 1 : ℕ) : ℝ) * T) - zeroU3 b ω (t + (k : ℝ) * T)| ≤ Mdu3)
    (hdu4_le : ∀ k ≤ 2,
      |zeroU4 b ω (t + ((k + 1 : ℕ) : ℝ) * T) - zeroU4 b ω (t + (k : ℝ) * T)| ≤ Mdu4)
    (hMy0_def : My0 = |zeroU1 b ω t| + |zeroU2 b ω t| + |zeroU3 b ω t| + |zeroU4 b ω t| + C6)
    (hCv_def : Cv = Mdu3 + Mdu4 + 2 * C6)
    (hCd1_def : Cd1 = 2 * Mdu4 + 4 * C6)
    (hC1g_def : C1g = (3 * (3 * C₂ * (8 * C6) + 2 * Cv * (b * T) ^ 2 * C₂ +
      3 * Cd1 * (b * T * C₂ + Cd1) + 3 * (b * T * C₂) * Cd1) +
      (b * T) ^ 2 * (15 / 2 * C₂ * Cv)) / (9 * C₂ ^ 2 / 4))
    (hCg_def : Cg = (C1g + 2 * (b * T) ^ 3) / 3)
    (hKθ_def : Kθ = 36 * Cg / (b * T))
    (hCden_def : Cden = Cd1 + (b * T) ^ 2 * C₂ + 3 / 4 * (b * T) ^ 2 * C₂ + b * T * Cv +
      3 / 2 * C₂ * Kθ)
    (hCL_def : C_L = My0 + 9 * C₂ / (2 * b * T))
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hε_bt : b * T * ε ≤ 1 / 2)
    (hCv_sm : Cv * ε ≤ C₂ / 2) (hC1g_sm : C1g * ε ≤ (b * T) ^ 2 / 6)
    (hCden_sm : Cden * ε ≤ b * T * C₂)
    (h_rem_ex : ∀ s ∈ Set.Icc 0 (t + 3 * T), |x_ex s - L - zeroApprox ε b ω s| ≤ C6 * ε ^ 6)
    (heq_on : Set.EqOn x x_ex (Set.Icc 0 (t + 3 * T))) :
    x t - (1 + basicTheta ε b ω) * x (t + T) + basicTheta ε b ω * x (t + 2 * T) ≠ 0 ∧
      |basicExtractL (basicTheta ε b ω) (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤ C_L * ε ^ 2 ∧
      |basicExtractTheta
        (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))) -
        basicTheta ε b ω| ≤ Kθ * ε ^ 2 ∧
      |basicExtractL
        (basicExtractTheta
          (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
        (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
  let s : ℕ → ℝ := fun k ↦ t + (k : ℝ) * T
  let y : ℕ → ℝ := fun k ↦ x (s k) - L
  let d : ℕ → ℝ := fun k ↦ y (k + 1) - y k
  let v : ℕ → ℝ := fun k ↦ d k / ε ^ 3
  obtain ⟨hy0_bd, hv_bd, hv1_diff, hv2_diff⟩ :=
    basictheo_riccati_zero_v_bounds hb hω ht hT_def hT_pos hC6_nn hC₂_def hC₂_pos
      hdu3_le hdu4_le hMy0_def hCv_def hCd1_def hε_pos hε_le_one hCv_sm h_rem_ex heq_on
  have hω_eq : 2 * Real.pi / T = ω := by rw [hT_def]; field_simp [hω.ne']
  obtain ⟨hθ_half, hθ_lt, h1θ_hi, h1θ_lo, h_exp_sub, hgB_approx⟩ :=
    basicTheta_zero_approx_bounds hε_pos hb hω (by rw [← hT_def]; exact hε_bt)
  rw [← hT_def] at h1θ_hi h1θ_lo h_exp_sub hgB_approx
  have hθ_pos : 0 < basicTheta ε b ω := by linarith only [hθ_half]
  have hs0 : s 0 = t := by dsimp [s]; simp only [Nat.cast_zero, zero_mul, add_zero]
  have hs1 : s 1 = t + T := by dsimp [s]; simp only [Nat.cast_one, one_mul]
  have hs2 : s 2 = t + 2 * T := by dsimp [s]
  have hs3 : s 3 = t + 3 * T := by dsimp [s]
  have hxs : ∀ k : ℕ, x (s k) = L + y k := fun k ↦ by dsimp [y]; ring
  have hd_eq : ∀ k : ℕ, y (k + 1) - y k = ε ^ 3 * v k := fun k ↦ by
    dsimp [v, d]; field_simp [hε_pos.ne']
  have hθ_err : |basicExtractTheta
      (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))) -
      basicTheta ε b ω| ≤ Kθ * ε ^ 2 := by
    rw [← hs3, ← hs2, ← hs1, ← hs0, hxs 0, hxs 1, hxs 2, hxs 3, ← hω_eq]
    exact zero_ratio_approx_bound hT_pos hε_pos hb hC₂_pos hC6_nn hCv_nn hCd1_nn hC1g_nn
      hC1g_def hCg_def hKθ_def hε_bt hC1g_sm (hd_eq 0) (hd_eq 1) (hd_eq 2)
      (hv_bd 0 (by omega)).2.1 (hv_bd 0 (by omega)).2.2
      (hv_bd 1 (by omega)).2.1 (hv_bd 1 (by omega)).2.2
      (hv_bd 2 (by omega)).2.1 (hv_bd 2 (by omega)).2.2
      (hv_bd 1 (by omega)).1 (hv_bd 0 (by omega)).1 (hv_bd 2 (by omega)).1
      (hv1_diff 0 (by omega)).1 (hv1_diff 1 (by omega)).1
      (hv1_diff 1 (by omega)).2 hv2_diff
      ⟨by rwa [hω_eq], by rwa [hω_eq], by rwa [hω_eq], by rwa [hω_eq]⟩
  have hv0_lo : C₂ / 2 ≤ v 0 := (hv_bd 0 (by omega)).2.1
  have hv1_lo : C₂ / 2 ≤ v 1 := (hv_bd 1 (by omega)).2.1
  have hv0_pos : 0 < v 0 := by linarith only [hC₂_pos, hv0_lo]
  have hv1_pos : 0 < v 1 := by linarith only [hC₂_pos, hv1_lo]
  have hL1 := zero_extractL_bound (L := L) hT_pos hε_pos hb hC₂_pos
    hCden_def hCL_def hCden_sm hθ_pos hθ_lt h1θ_hi h_exp_sub hy0_bd (hd_eq 0) (hd_eq 1)
    hv0_pos (hv_bd 0 (by omega)).2.2 hv1_pos (hv_bd 1 (by omega)).2.2
    (hv_bd 0 (by omega)).1 (hv1_diff 0 (by omega)).1 (θhat := basicTheta ε b ω)
    (by rw [sub_self, abs_zero]; positivity)
  have hL2 := zero_extractL_bound (L := L) hT_pos hε_pos hb hC₂_pos
    hCden_def hCL_def hCden_sm hθ_pos hθ_lt h1θ_hi h_exp_sub hy0_bd (hd_eq 0) (hd_eq 1)
    hv0_pos (hv_bd 0 (by omega)).2.2 hv1_pos (hv_bd 1 (by omega)).2.2
    (hv_bd 0 (by omega)).1 (hv1_diff 0 (by omega)).1
    (θhat := basicExtractTheta
      (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
    hθ_err
  have hx0' : L + y 0 = x t := by rw [← hxs 0, hs0]
  have hx1' : L + y (0 + 1) = x (t + T) := by rw [← hxs 1, hs1]
  have hx2' : L + y (1 + 1) = x (t + 2 * T) := by rw [← hxs 2, hs2]
  rw [hx0', hx1', hx2'] at hL1 hL2
  exact ⟨hL1.1, hL1.2, hθ_err, hL2.2⟩

private theorem basictheo_riccati_zero_pointwise_bounds (b L ω t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t) {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L) :
    let T : ℝ := 2 * Real.pi / ω
    ∃ C_L ≥ 0, ∃ K_θ ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      x ε t - (1 + basicTheta ε b ω) * x ε (t + T) + basicTheta ε b ω * x ε (t + 2 * T) ≠ 0 ∧
      |basicExtractL (basicTheta ε b ω) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤
        C_L * ε ^ 2 ∧
      |basicExtractTheta
        (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))) -
        basicTheta ε b ω| ≤ K_θ * ε ^ 2 ∧
      |basicExtractL
        (basicExtractTheta
          (basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))))
        (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
  intro T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ t + 3 * T := by positivity
  obtain ⟨C6, hC6_nn, hex_rem⟩ := basic_riccati_exists_unique_zero_with_rem L hb hω hTmax
  let C₂ : ℝ := 2 * b ^ 2 * T / (3 * ω)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  let du3 : ℕ → ℝ := fun k ↦ zeroU3 b ω (t + ((k + 1 : ℕ) : ℝ) * T) -
    zeroU3 b ω (t + (k : ℝ) * T)
  let du4 : ℕ → ℝ := fun k ↦ zeroU4 b ω (t + ((k + 1 : ℕ) : ℝ) * T) -
    zeroU4 b ω (t + (k : ℝ) * T)
  let Mdu3 : ℝ := max |du3 0| (max |du3 1| |du3 2|)
  let Mdu4 : ℝ := max |du4 0| (max |du4 1| |du4 2|)
  have hdu3_le : ∀ k ≤ 2, |du3 k| ≤ Mdu3 := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hdu4_le : ∀ k ≤ 2, |du4 k| ≤ Mdu4 := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hMdu3_nn : 0 ≤ Mdu3 := (abs_nonneg _).trans (hdu3_le 0 (by omega))
  have hMdu4_nn : 0 ≤ Mdu4 := (abs_nonneg _).trans (hdu4_le 0 (by omega))
  let My0 : ℝ := |zeroU1 b ω t| + |zeroU2 b ω t| + |zeroU3 b ω t| + |zeroU4 b ω t| + C6
  let Cv : ℝ := Mdu3 + Mdu4 + 2 * C6
  let Cd1 : ℝ := 2 * Mdu4 + 4 * C6
  let C1g : ℝ := (3 * (3 * C₂ * (8 * C6) + 2 * Cv * (b * T) ^ 2 * C₂ +
    3 * Cd1 * (b * T * C₂ + Cd1) + 3 * (b * T * C₂) * Cd1) +
    (b * T) ^ 2 * (15 / 2 * C₂ * Cv)) / (9 * C₂ ^ 2 / 4)
  let Cg : ℝ := (C1g + 2 * (b * T) ^ 3) / 3
  let Kθ : ℝ := 36 * Cg / (b * T)
  let Cden : ℝ := Cd1 + (b * T) ^ 2 * C₂ + 3 / 4 * (b * T) ^ 2 * C₂ + b * T * Cv + 3 / 2 * C₂ * Kθ
  let C_L : ℝ := My0 + 9 * C₂ / (2 * b * T)
  have hMy0_nn : 0 ≤ My0 := by positivity
  have hCv_nn : 0 ≤ Cv := by positivity
  have hCd1_nn : 0 ≤ Cd1 := by positivity
  have hC1g_nn : 0 ≤ C1g := by positivity
  have hCg_nn : 0 ≤ Cg := by positivity
  have hKθ_nn : 0 ≤ Kθ := by positivity
  have hCden_nn : 0 ≤ Cden := by positivity
  have hCL_nn : 0 ≤ C_L := by positivity
  refine ⟨C_L, hCL_nn, Kθ, hKθ_nn, ?_⟩
  have hε₁_pos : 0 < min 1 (min (1 / (2 * (b * T))) (min ((C₂ / 2) / (Cv + 1))
      (min (((b * T) ^ 2 / 6) / (C1g + 1)) (b * T * C₂ / (Cden + 1))))) :=
    lt_min zero_lt_one (lt_min (div_pos zero_lt_one (by positivity))
      (lt_min (div_pos (half_pos hC₂_pos) (by linarith only [hCv_nn]))
        (lt_min (div_pos (by positivity) (by linarith only [hC1g_nn]))
          (div_pos (by positivity) (by linarith only [hCden_nn])))))
  have hε_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioc 0 (min 1 (min (1 / (2 * (b * T))) (min ((C₂ / 2) / (Cv + 1))
        (min (((b * T) ^ 2 / 6) / (C1g + 1)) (b * T * C₂ / (Cden + 1)))))) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨_, hε₁_pos, fun ε hdist hpos ↦ ⟨hpos, ?_⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    exact hdist.le
  filter_upwards [hx, hex_rem, hε_ev] with ε h_x h_ex hε_top
  obtain ⟨hε_pos, hε_ub⟩ := hε_top
  have hε_le_one : ε ≤ 1 := hε_ub.trans (min_le_left _ _)
  obtain ⟨x_ex, _, _, h_rem_ex, h_uniq⟩ := h_ex
  have heq_on : Set.EqOn (x ε) x_ex (Set.Icc 0 (t + 3 * T)) := h_uniq (x ε) h_x.1 h_x.2
  have hε_bt : b * T * ε ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (hε_ub.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity : 0 ≤ 2 * (b * T))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith only [hmul]
  have hCv_sm : Cv * ε ≤ C₂ / 2 := mul_le_of_le_div_succ hε_pos.le hCv_nn
    (hε_ub.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hC1g_sm : C1g * ε ≤ (b * T) ^ 2 / 6 := mul_le_of_le_div_succ hε_pos.le hC1g_nn
    (hε_ub.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hCden_sm : Cden * ε ≤ b * T * C₂ := mul_le_of_le_div_succ hε_pos.le hCden_nn
    (hε_ub.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  exact basictheo_riccati_zero_pointwise_step hb hω ht rfl hT_pos hC6_nn rfl hC₂_pos
    hCv_nn hCd1_nn hC1g_nn hKθ_nn hdu3_le hdu4_le rfl rfl rfl rfl rfl rfl rfl rfl
    hε_pos hε_le_one hε_bt hCv_sm hC1g_sm hCden_sm h_rem_ex heq_on

/-- Proposition III.1 at the equilibrium boundary $y_0 = 0$: along any
family of solutions $x_\epsilon$ of `IsBasicRiccatiSolOn b L ε ω (t + 3 * T)` with
$x_\epsilon(0) = L$, all three extraction errors are $\mathcal{O}(\epsilon^2)$ as
$\epsilon \to 0^+$. -/
theorem basictheo_riccati_zero_isBigO_eps_sq (b L ω t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ → ℝ := fun ε ↦ basicTheta ε b ω
    let g : ℝ → ℝ := fun ε ↦
      basicRatioG (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) (x ε (t + 3 * T))
    (fun ε ↦ basicExtractL (θ ε) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ basicExtractTheta (g ε) - θ ε)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦
        basicExtractL (basicExtractTheta (g ε)) (x ε t) (x ε (t + T)) (x ε (t + 2 * T)) - L)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ 2) := by
  intro T θ g
  obtain ⟨C_L, _, K_θ, _, hev⟩ :=
    basictheo_riccati_zero_pointwise_bounds b L ω t hb hω ht hx
  refine ⟨Asymptotics.IsBigO.of_bound C_L ?_, Asymptotics.IsBigO.of_bound K_θ ?_,
    Asymptotics.IsBigO.of_bound C_L ?_⟩
  · filter_upwards [hev] with ε h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]; exact h.2.1
  · filter_upwards [hev] with ε h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]; exact h.2.2.1
  · filter_upwards [hev] with ε h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]; exact h.2.2.2

/-- Finite-$\epsilon$ existence, denominator non-vanishing, and $\mathcal{O}(\epsilon^2)$ limit
extraction bounds on $[0, t + 3T]$ at the equilibrium boundary $y_0 = 0$. -/
theorem basictheo_riccati_zero_exists_with_L_bounds (b L ω t : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    ∃ ε₀ > 0, ∃ C_L ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) x ∧ x 0 = L ∧
        x t - (1 + basicTheta ε b ω) * x (t + T) + basicTheta ε b ω * x (t + 2 * T) ≠ 0 ∧
        |basicExtractL (basicTheta ε b ω) (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤
          C_L * ε ^ 2 ∧
        |basicExtractL
          (basicExtractTheta
            (basicRatioG (x t) (x (t + T)) (x (t + 2 * T)) (x (t + 3 * T))))
          (x t) (x (t + T)) (x (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
  intro T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hex := basic_riccati_exists_unique_zero L hb hω (by positivity : 0 ≤ t + 3 * T)
  classical
  let x : ℝ → ℝ → ℝ := fun ε ↦
    if h : ∃ f : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L ∧
        (∀ f' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f' → f' 0 = L →
          Set.EqOn f' f (Set.Icc 0 (t + 3 * T)))
    then h.choose else fun _ ↦ L
  have hx_base : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω (t + 3 * (2 * Real.pi / ω)) (x ε) ∧ x ε 0 = L := by
    filter_upwards [hex] with ε hε
    have hx_eq : x ε = hε.choose := by dsimp [x]; split_ifs; rfl
    rw [hx_eq]; exact ⟨hε.choose_spec.1, hε.choose_spec.2.1⟩
  obtain ⟨C_L, hCL_nn, _, _, hev⟩ :=
    basictheo_riccati_zero_pointwise_bounds b L ω t hb hω ht hx_base
  have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ f : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω (t + 3 * T) f ∧ f 0 = L ∧
        f t - (1 + basicTheta ε b ω) * f (t + T) + basicTheta ε b ω * f (t + 2 * T) ≠ 0 ∧
        |basicExtractL (basicTheta ε b ω) (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤
          C_L * ε ^ 2 ∧
        |basicExtractL
          (basicExtractTheta
            (basicRatioG (f t) (f (t + T)) (f (t + 2 * T)) (f (t + 3 * T))))
          (f t) (f (t + T)) (f (t + 2 * T)) - L| ≤ C_L * ε ^ 2 := by
    filter_upwards [hx_base, hev] with ε hx_b h_b
    exact ⟨x ε, hx_b.1, hx_b.2, h_b.1, h_b.2.1, h_b.2.2.2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨ε₀, hε₀_pos, h_ball⟩ := h_ev
  refine ⟨ε₀, hε₀_pos, C_L, hCL_nn, fun ε hε ↦ ?_⟩
  exact h_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1

end Papers.arxiv_2203_11696
