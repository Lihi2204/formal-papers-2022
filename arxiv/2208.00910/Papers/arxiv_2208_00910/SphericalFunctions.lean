module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.RadialWalk

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Closed-Form Spherical Functions on Semi-Homogeneous Trees

Formalization of Section 10 of Casadio Tarabusi and Picardello (`arXiv:2208.00910v1`) under
standard Lean axioms:

1. **Step-2 order-4 difference equations (`Sec:spherical_functions_via_difference_equations`)**:
   `radialCoeff_two`, `radialCoeff_three`, `radialCoeff_order_four_recurrence`, uniqueness
   `eq_radialCoeff_of_order_four_recurrence`, and characteristic biquadratic roots
   `hitProdB / qmean` and `hitProdBTilde / qmean`.
2. **Closed-form spherical functions**
   (`theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`, Section 10):
   `spherKappa`, `spherKappaTilde`, `spherCoeffEven`, `spherCoeffOdd` and tilde counterparts,
   non-degenerate formulas (`radialCoeff_eq_nondegenerate`, `sphericalFunc_eq_nondegenerate`),
   `z`-parametrization (`semihomEigenvalueSq`), homogeneous reduction (`homSphericalCoeff`), and
   degenerate expansions at `γ = ±bandOuter` and `γ = ±bandInner` (true `genHitMinus` signs).

Source correspondence: `ArxiV-Semihomogeneous_spectra_2022-12-18.tex` (`arXiv:2208.00910v1`,
Section 10).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph

private lemma natPos_cast_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr hn.ne'

private lemma natSucc_cast_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma qmean_ne_zero_c {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'

private lemma qmean_sq_c (qPlus qMinus : ℕ) :
    (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * (qMinus : ℂ) := by
  exact_mod_cast qmean_sq qPlus qMinus

private lemma sqrt_div_eq_qmean_div {qPlus qMinus : ℕ} (hp : 0 < qPlus) :
    (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ) = (qmean qPlus qMinus : ℂ) / (qPlus : ℂ) := by
  have hreal : Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) * (qPlus : ℝ) = qmean qPlus qMinus := by
    have hsp : 0 < Real.sqrt (qPlus : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div, div_eq_iff hsp.ne', qmean_def,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    calc Real.sqrt (qMinus : ℝ) * (qPlus : ℝ)
        = Real.sqrt (qMinus : ℝ) * (Real.sqrt (qPlus : ℝ) * Real.sqrt (qPlus : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = Real.sqrt (qPlus : ℝ) * Real.sqrt (qMinus : ℝ) * Real.sqrt (qPlus : ℝ) := by ring
  exact (eq_div_iff (natPos_cast_ne_zero hp)).mpr (by exact_mod_cast hreal)

private lemma sqrt_div_swap_eq_qmean_div {qPlus qMinus : ℕ} (hm : 0 < qMinus) :
    (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) = (qmean qPlus qMinus : ℂ) / (qMinus : ℂ) := by
  simpa [qmean_swap] using sqrt_div_eq_qmean_div (qPlus := qMinus) (qMinus := qPlus) hm

/-! ### 1. Section 10 Step-2 Order-4 Difference Equations -/

section OrderFourDifferenceEquation

/-- Closed form for `radialCoeff qPlus qMinus γ 2`
(`eq:general_nonhomogeneous_recurrence_relation_of_step_2`). -/
theorem radialCoeff_two (qPlus qMinus : ℕ) (γ : ℂ) :
    radialCoeff qPlus qMinus γ 2 = (((qMinus : ℂ) + 1) * γ ^ 2 - 1) / (qMinus : ℂ) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, radialCoeff_add_two]
  dsimp only; rw [ite_eq_right (by decide : ¬ Even (0 + 1 : ℕ)), radialCoeff_one, radialCoeff_zero]
  ring

/-- Closed form for `radialCoeff qPlus qMinus γ 3` when `0 < qPlus` and `0 < qMinus`
(`eq:general_nonhomogeneous_recurrence_relation_of_step_2`). -/
theorem radialCoeff_three {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) (γ : ℂ) :
    radialCoeff qPlus qMinus γ 3 =
      ((((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (γ ^ 2 - 1)) /
        ((qPlus : ℂ) * (qMinus : ℂ)) + 1) * γ := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, radialCoeff_add_two, radialCoeff_two, radialCoeff_one]
  dsimp only; rw [ite_eq_left (by decide : Even (1 + 1 : ℕ))]
  field_simp [natPos_cast_ne_zero hp, natPos_cast_ne_zero hm]; ring

/-- Step-2 order-4 linear recurrence satisfied by `radialCoeff qPlus qMinus γ` for every `n : ℕ`
(`eq:general_nonhomogeneous_recurrence_relation_of_step_2`). -/
theorem radialCoeff_order_four_recurrence {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ : ℂ) (n : ℕ) :
    radialCoeff qPlus qMinus γ n -
        (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) *
          radialCoeff qPlus qMinus γ (n + 2) +
        (qPlus : ℂ) * (qMinus : ℂ) * radialCoeff qPlus qMinus γ (n + 4) = 0 := by
  have hp0 := natPos_cast_ne_zero hp; have hm0 := natPos_cast_ne_zero hm
  have h2 := radialCoeff_add_two qPlus qMinus γ n
  have h3 := radialCoeff_add_two qPlus qMinus γ (n + 1)
  have h4 := radialCoeff_add_two qPlus qMinus γ (n + 2)
  rw [gammaSqParam_def]; dsimp only at h2 h3 h4
  rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at h3
  rw [show n + 2 + 1 = n + 3 from rfl, show n + 2 + 2 = n + 4 from rfl] at h4
  rcases Nat.even_or_odd n with hn | hn
  · have hn1 : ¬ Even (n + 1) := by simp only [Nat.even_iff] at hn ⊢; omega
    have hn3 : ¬ Even (n + 3) := by simp only [Nat.even_iff] at hn ⊢; omega
    rw [ite_eq_right hn1] at h2; rw [ite_eq_left (hn.add even_two)] at h3
    rw [ite_eq_right hn3] at h4
    linear_combination (qPlus : ℂ) * (eq_div_iff hm0).mp h4 +
      ((qMinus : ℂ) + 1) * γ * (eq_div_iff hp0).mp h3 + (eq_div_iff hm0).mp h2
  · have hn2 : ¬ Even (n + 2) := Nat.not_even_iff_odd.mpr (hn.add_even even_two)
    have hn3 : Even (n + 3) := by simp only [Nat.odd_iff] at hn; simp only [Nat.even_iff]; omega
    rw [ite_eq_left hn.add_one] at h2; rw [ite_eq_right hn2] at h3; rw [ite_eq_left hn3] at h4
    linear_combination (qMinus : ℂ) * (eq_div_iff hp0).mp h4 +
      ((qPlus : ℂ) + 1) * γ * (eq_div_iff hm0).mp h3 + (eq_div_iff hp0).mp h2

/-- Uniqueness of solutions to the step-2 order-4 recurrence from the four initial values
`f 0, f 1, f 2, f 3` (`eq:general_nonhomogeneous_recurrence_relation_of_step_2`). -/
theorem eq_radialCoeff_of_order_four_recurrence {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} {f : ℕ → ℂ} (hf0 : f 0 = 1) (hf1 : f 1 = γ)
    (hf2 : f 2 = radialCoeff qPlus qMinus γ 2) (hf3 : f 3 = radialCoeff qPlus qMinus γ 3)
    (hrec : ∀ n : ℕ, f n -
      (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * f (n + 2) +
      (qPlus : ℂ) * (qMinus : ℂ) * f (n + 4) = 0)
    (n : ℕ) : f n = radialCoeff qPlus qMinus γ n := by
  have hqm0 := mul_ne_zero (natPos_cast_ne_zero hp) (natPos_cast_ne_zero hm)
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · simpa using hf0
    · simpa using hf1
    · exact hf2
    · exact hf3
    · have hf := hrec k; rw [ih k (by omega), ih (k + 2) (by omega)] at hf
      exact mul_left_cancel₀ hqm0
        (by linear_combination hf - radialCoeff_order_four_recurrence hp hm γ k)

private lemma hitProdBTilde_sq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) (γ : ℂ) :
    hitProdBTilde qPlus qMinus γ ^ 2 =
      ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
        (qmean qPlus qMinus : ℂ)) * hitProdBTilde qPlus qMinus γ - 1 := by
  have hmul := hitProdB_mul_tilde hp hm γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hsq := hitProdB_sq hp hm γ
  rw [(inv_eq_of_mul_eq_one_right hmul).symm]
  field_simp [hB0, qmean_ne_zero_c hp hm] at hsq ⊢; linear_combination hsq

private lemma quad_eval_of_hitProd_sq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ B : ℂ)
    (hBsq : B ^ 2 = ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
      (qmean qPlus qMinus : ℂ)) * B - 1) :
    1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) *
        (B / (qmean qPlus qMinus : ℂ)) +
      (qPlus : ℂ) * (qMinus : ℂ) * (B / (qmean qPlus qMinus : ℂ)) ^ 2 = 0 := by
  rw [← qmean_sq_c qPlus qMinus]; field_simp [qmean_ne_zero_c hp hm] at hBsq ⊢; rw [hBsq]; ring

/-- Characteristic biquadratic identity (`eq:quartic_equation_of_the_Z-transform`,
`eq:solutions_of_biquadratic_equations`) satisfied by `Z^2 = hitProdB / qmean`. -/
theorem biquad_eval_hitProdB_div_qmean {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ : ℂ) {Z : ℂ} (hZ : Z ^ 2 = hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) :
    1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * Z ^ 2 +
      (qPlus : ℂ) * (qMinus : ℂ) * Z ^ 4 = 0 := by
  rw [show Z ^ 4 = (Z ^ 2) ^ 2 by ring, hZ]
  exact quad_eval_of_hitProd_sq hp hm γ _ (hitProdB_sq hp hm γ)

/-- Characteristic biquadratic identity (`eq:quartic_equation_of_the_Z-transform`,
`eq:solutions_of_biquadratic_equations`) satisfied by `Z^2 = hitProdBTilde / qmean`. -/
theorem biquad_eval_hitProdBTilde_div_qmean {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ : ℂ) {Z : ℂ} (hZ : Z ^ 2 = hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) :
    1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * Z ^ 2 +
      (qPlus : ℂ) * (qMinus : ℂ) * Z ^ 4 = 0 := by
  rw [show Z ^ 4 = (Z ^ 2) ^ 2 by ring, hZ]
  exact quad_eval_of_hitProd_sq hp hm γ _ (hitProdBTilde_sq hp hm γ)

private lemma order_four_recurrence_of_quad {qPlus qMinus : ℕ} {γ W₁ W₂ : ℂ}
    (hW₁ : 1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * W₁ +
      (qPlus : ℂ) * (qMinus : ℂ) * W₁ ^ 2 = 0)
    (hW₂ : 1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * W₂ +
      (qPlus : ℂ) * (qMinus : ℂ) * W₂ ^ 2 = 0)
    (a_e b_e a_o b_o : ℂ) (n : ℕ) :
    let f := fun k ↦ (if Even k then a_e else a_o) * W₁ ^ (k / 2) +
      (if Even k then b_e else b_o) * W₂ ^ (k / 2)
    f n - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) * f (n + 2) +
      (qPlus : ℂ) * (qMinus : ℂ) * f (n + 4) = 0 := by
  dsimp only
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 4) / 2 = n / 2 + 2 by omega,
    pow_succ, pow_add _ (n / 2) 2]
  rcases Nat.even_or_odd n with hn | hn
  · simp only [ite_eq_left hn, ite_eq_left (hn.add even_two),
      ite_eq_left (hn.add (by decide : Even 4))]
    linear_combination a_e * W₁ ^ (n / 2) * hW₁ + b_e * W₂ ^ (n / 2) * hW₂
  · simp only [ite_eq_right (Nat.not_even_iff_odd.mpr hn),
      ite_eq_right (Nat.not_even_iff_odd.mpr (hn.add_even even_two)),
      ite_eq_right (Nat.not_even_iff_odd.mpr (hn.add_even (by decide : Even 4)))]
    linear_combination a_o * W₁ ^ (n / 2) * hW₁ + b_o * W₂ ^ (n / 2) * hW₂

end OrderFourDifferenceEquation

/-! ### 2. Closed-Form Non-Degenerate and Degenerate Spherical Functions -/

section ClosedFormSphericalFunctions

/-- Coefficient $\kappa(\gamma, \epsilon)$ in Theorem
`theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`
(`evenParity = true` corresponds to $\epsilon = +1$, `false` to $\epsilon = -1$). -/
noncomputable def spherKappa (qPlus qMinus : ℕ) (γ : ℂ) (evenParity : Bool) : ℂ :=
  let B := hitProdB qPlus qMinus γ
  let base := (1 / (((qPlus : ℂ) + 1) * (B ^ 2 - 1))) * (B - ((qmean qPlus qMinus : ℂ))⁻¹) *
    (B + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * (qPlus : ℂ)
  if evenParity then base else base * genHitMinus qPlus qMinus γ

theorem spherKappa_def (qPlus qMinus : ℕ) (γ : ℂ) (evenParity : Bool) :
    spherKappa qPlus qMinus γ evenParity =
      let B := hitProdB qPlus qMinus γ
      let base := (1 / (((qPlus : ℂ) + 1) * (B ^ 2 - 1))) * (B - ((qmean qPlus qMinus : ℂ))⁻¹) *
        (B + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * (qPlus : ℂ)
      if evenParity then base else base * genHitMinus qPlus qMinus γ := by rfl

/-- Odd-parity multiplicative relation $\kappa(\gamma, -1) = \kappa(\gamma, +1) F^-(\gamma)$. -/
theorem spherKappa_false_eq (qPlus qMinus : ℕ) (γ : ℂ) :
    spherKappa qPlus qMinus γ false =
      spherKappa qPlus qMinus γ true * genHitMinus qPlus qMinus γ := by simp [spherKappa_def]

/-- Alternative coefficient $\widetilde{\kappa}(\gamma, \epsilon)$ in Theorem
`theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`. -/
noncomputable def spherKappaTilde (qPlus qMinus : ℕ) (γ : ℂ) (evenParity : Bool) : ℂ :=
  let Bt := hitProdBTilde qPlus qMinus γ
  let base := (1 / (((qPlus : ℂ) + 1) * (Bt ^ 2 - 1))) * (Bt - ((qmean qPlus qMinus : ℂ))⁻¹) *
    (Bt + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * (qPlus : ℂ)
  if evenParity then base else base * genHitMinusTilde qPlus qMinus γ

theorem spherKappaTilde_def (qPlus qMinus : ℕ) (γ : ℂ) (evenParity : Bool) :
    spherKappaTilde qPlus qMinus γ evenParity =
      let Bt := hitProdBTilde qPlus qMinus γ
      let base := (1 / (((qPlus : ℂ) + 1) * (Bt ^ 2 - 1))) *
        (Bt - ((qmean qPlus qMinus : ℂ))⁻¹) *
        (Bt + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * (qPlus : ℂ)
      if evenParity then base else base * genHitMinusTilde qPlus qMinus γ := by rfl

/-- Odd-parity multiplicative relation
$\widetilde{\kappa}(\gamma, -1) = \widetilde{\kappa}(\gamma, +1) \widetilde{F}^-(\gamma)$. -/
theorem spherKappaTilde_false_eq (qPlus qMinus : ℕ) (γ : ℂ) :
    spherKappaTilde qPlus qMinus γ false =
      spherKappaTilde qPlus qMinus γ true * genHitMinusTilde qPlus qMinus γ := by
  simp [spherKappaTilde_def]

/-- Section 10 even coefficient $c_e$ (`Sec:spherical_functions_via_difference_equations`). -/
noncomputable def spherCoeffEven (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ -
    (qMinus : ℂ)) / ((qMinus : ℂ) * (hitProdB qPlus qMinus γ ^ 2 - 1))

theorem spherCoeffEven_def (qPlus qMinus : ℕ) (γ : ℂ) :
    spherCoeffEven qPlus qMinus γ =
      ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ -
        (qMinus : ℂ)) / ((qMinus : ℂ) * (hitProdB qPlus qMinus γ ^ 2 - 1)) := by rfl

/-- Section 10 tilde even coefficient $\widetilde{c}_e$. -/
noncomputable def spherCoeffEvenTilde (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ -
    (qMinus : ℂ)) / ((qMinus : ℂ) * (hitProdBTilde qPlus qMinus γ ^ 2 - 1))

theorem spherCoeffEvenTilde_def (qPlus qMinus : ℕ) (γ : ℂ) :
    spherCoeffEvenTilde qPlus qMinus γ =
      ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) *
          hitProdBTilde qPlus qMinus γ -
        (qMinus : ℂ)) / ((qMinus : ℂ) * (hitProdBTilde qPlus qMinus γ ^ 2 - 1)) := by rfl

/-- Section 10 odd coefficient $c_o$. -/
noncomputable def spherCoeffOdd (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (((gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) - 1) *
      hitProdB qPlus qMinus γ - (qmean qPlus qMinus : ℂ)) /
    ((qmean qPlus qMinus : ℂ) * (hitProdB qPlus qMinus γ ^ 2 - 1))) * γ

theorem spherCoeffOdd_def (qPlus qMinus : ℕ) (γ : ℂ) :
    spherCoeffOdd qPlus qMinus γ =
      (((gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) - 1) *
          hitProdB qPlus qMinus γ - (qmean qPlus qMinus : ℂ)) /
        ((qmean qPlus qMinus : ℂ) * (hitProdB qPlus qMinus γ ^ 2 - 1))) * γ := by rfl

/-- Section 10 tilde odd coefficient $\widetilde{c}_o$. -/
noncomputable def spherCoeffOddTilde (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (((gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) - 1) *
      hitProdBTilde qPlus qMinus γ - (qmean qPlus qMinus : ℂ)) /
    ((qmean qPlus qMinus : ℂ) * (hitProdBTilde qPlus qMinus γ ^ 2 - 1))) * γ

theorem spherCoeffOddTilde_def (qPlus qMinus : ℕ) (γ : ℂ) :
    spherCoeffOddTilde qPlus qMinus γ =
      (((gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) - 1) *
          hitProdBTilde qPlus qMinus γ - (qmean qPlus qMinus : ℂ)) /
        ((qmean qPlus qMinus : ℂ) * (hitProdBTilde qPlus qMinus γ ^ 2 - 1))) * γ := by rfl

private lemma hitProdBTilde_div_qmean_eq_minus {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ) =
      (((qMinus : ℂ) + 1) * γ * genHitMinusTilde qPlus qMinus γ - 1) / (qMinus : ℂ) := by
  have hqmsq := qmean_sq_c qPlus qMinus
  rw [hitProdBTilde_eq, genHitMinusTilde_def]
  field_simp [qmean_ne_zero_c hp hm, natPos_cast_ne_zero hp, natPos_cast_ne_zero hm,
    natSucc_cast_ne_zero qMinus, hγ]
  linear_combination
    -(gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) + cutRoot qPlus qMinus γ) * hqmsq

private lemma spherCoeffEven_eq_spherKappa_aux {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (γ B : ℂ)
    (hBsq : B ^ 2 = ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
      (qmean qPlus qMinus : ℂ)) * B - 1) :
    ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) * B - (qMinus : ℂ)) /
        ((qMinus : ℂ) * (B ^ 2 - 1)) =
      (1 / (((qPlus : ℂ) + 1) * (B ^ 2 - 1))) * (B - ((qmean qPlus qMinus : ℂ))⁻¹) *
        (B + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * (qPlus : ℂ) := by
  by_cases hB1 : B ^ 2 - 1 = 0
  · simp [hB1]
  rw [gammaSqParam_def] at hBsq; rw [sqrt_div_eq_qmean_div hp]
  field_simp [natPos_cast_ne_zero hp, natPos_cast_ne_zero hm, natSucc_cast_ne_zero qPlus,
    hB1, qmean_ne_zero_c hp hm] at hBsq ⊢
  linear_combination -((qmean qPlus qMinus : ℂ) ^ 2) * hBsq +
    (B ^ 2 * (qmean qPlus qMinus : ℂ) + (qmean qPlus qMinus : ℂ) - B) * qmean_sq_c qPlus qMinus

/-- Equality $c_e = \kappa(\gamma, +1)$ (Section 10). -/
theorem spherCoeffEven_eq_spherKappa {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ : ℂ) : spherCoeffEven qPlus qMinus γ = spherKappa qPlus qMinus γ true := by
  rw [spherCoeffEven_def, spherKappa_def]
  exact spherCoeffEven_eq_spherKappa_aux hp hm γ _ (hitProdB_sq hp hm γ)

/-- Equality $\widetilde{c}_e = \widetilde{\kappa}(\gamma, +1)$ (Section 10). -/
theorem spherCoeffEvenTilde_eq_spherKappaTilde {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (γ : ℂ) :
    spherCoeffEvenTilde qPlus qMinus γ = spherKappaTilde qPlus qMinus γ true := by
  rw [spherCoeffEvenTilde_def, spherKappaTilde_def]
  exact spherCoeffEven_eq_spherKappa_aux hp hm γ _ (hitProdBTilde_sq hp hm γ)

private lemma spherCoeffOdd_eq_spherCoeffEven_mul_aux {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (B Fminus : ℂ)
    (hBsq : B ^ 2 = ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
      (qmean qPlus qMinus : ℂ)) * B - 1)
    (hBF : B / (qmean qPlus qMinus : ℂ) = (((qMinus : ℂ) + 1) * γ * Fminus - 1) / (qMinus : ℂ)) :
    (((gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) - 1) * B -
        (qmean qPlus qMinus : ℂ)) / ((qmean qPlus qMinus : ℂ) * (B ^ 2 - 1))) * γ =
      ((((qMinus : ℂ) + 1) * γ ^ 2 - 1) * (qmean qPlus qMinus : ℂ) * B - (qMinus : ℂ)) /
        ((qMinus : ℂ) * (B ^ 2 - 1)) * Fminus := by
  by_cases hB1 : B ^ 2 - 1 = 0
  · simp [hB1]
  have hqm0 := qmean_ne_zero_c hp hm; have hm0 := natPos_cast_ne_zero hm
  have hm1 := natSucc_cast_ne_zero qMinus
  have hF : Fminus = ((qMinus : ℂ) * B + (qmean qPlus qMinus : ℂ)) /
      ((qmean qPlus qMinus : ℂ) * ((qMinus : ℂ) + 1) * γ) := by
    field_simp [hqm0, hm0, hm1, hγ] at hBF ⊢; linear_combination -hBF
  rw [gammaSqParam_def] at hBsq ⊢; rw [hF]
  field_simp [hqm0, hm0, hm1, hB1, hγ] at hBsq ⊢
  linear_combination -((qMinus : ℂ) * (((qMinus : ℂ) + 1) * γ ^ 2 - 1)) * hBsq -
    (B * (((qMinus : ℂ) + 1) * γ ^ 2 - 1)) * qmean_sq_c qPlus qMinus

/-- Equality $c_o = \kappa(\gamma, -1)$ for $\gamma \neq 0$ (Section 10). -/
theorem spherCoeffOdd_eq_spherKappa {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) : spherCoeffOdd qPlus qMinus γ = spherKappa qPlus qMinus γ false := by
  rw [spherKappa_false_eq, ← spherCoeffEven_eq_spherKappa hp hm, spherCoeffOdd_def,
    spherCoeffEven_def]
  exact spherCoeffOdd_eq_spherCoeffEven_mul_aux hp hm hγ _ _
    (hitProdB_sq hp hm γ) (hitProdB_div_qmean_eq_minus hp hm hγ)

/-- Equality $\widetilde{c}_o = \widetilde{\kappa}(\gamma, -1)$ for $\gamma \neq 0$
(Section 10). -/
theorem spherCoeffOddTilde_eq_spherKappaTilde {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    spherCoeffOddTilde qPlus qMinus γ = spherKappaTilde qPlus qMinus γ false := by
  rw [spherKappaTilde_false_eq, ← spherCoeffEvenTilde_eq_spherKappaTilde hp hm,
    spherCoeffOddTilde_def, spherCoeffEvenTilde_def]
  exact spherCoeffOdd_eq_spherCoeffEven_mul_aux hp hm hγ _ _
    (hitProdBTilde_sq hp hm γ) (hitProdBTilde_div_qmean_eq_minus hp hm hγ)

/-- Equivalence between `hitProdB qPlus qMinus γ ^ 2 ≠ 1` and `γ ∉ {±b, ±a}`. -/
theorem hitProdB_sq_ne_one_iff {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ} :
    hitProdB qPlus qMinus γ ^ 2 ≠ 1 ↔
      γ ≠ bandOuter qPlus qMinus ∧ γ ≠ -bandOuter qPlus qMinus ∧
        γ ≠ bandInner qPlus qMinus ∧ γ ≠ -bandInner qPlus qMinus := by
  rw [ne_eq, sq_eq_one_iff, hitProdB_eq_one_iff hp hm, hitProdB_eq_neg_one_iff hp hm]; tauto

/-- Section 10 non-degenerate formula for `radialCoeff` in terms of `spherCoeffEven` and
`spherCoeffOdd` (`eq:the_shape_of_the_nonhomogeneous_vertex_spherical_function`). -/
theorem radialCoeff_eq_coeff_nondegenerate {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      (if Even n then spherCoeffEven qPlus qMinus γ else spherCoeffOdd qPlus qMinus γ) *
          (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2) +
        (if Even n then spherCoeffEvenTilde qPlus qMinus γ
          else spherCoeffOddTilde qPlus qMinus γ) *
          (hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2) := by
  have hmul := hitProdB_mul_tilde hp hm γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hBt : hitProdBTilde qPlus qMinus γ = (hitProdB qPlus qMinus γ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right hmul).symm
  have hB_sq : hitProdB qPlus qMinus γ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hB
  have hqm0 := qmean_ne_zero_c hp hm; have hp0 := natPos_cast_ne_zero hp
  have hm0 := natPos_cast_ne_zero hm; have hqmsq := qmean_sq_c qPlus qMinus
  have hW₁ := quad_eval_of_hitProd_sq hp hm γ _ (hitProdB_sq hp hm γ)
  have hW₂ := quad_eval_of_hitProd_sq hp hm γ _ (hitProdBTilde_sq hp hm γ)
  have hΓ := gammaSqParam_def qPlus qMinus γ; symm
  refine eq_radialCoeff_of_order_four_recurrence hp hm ?_ ?_ ?_ ?_
    (fun k ↦ order_four_recurrence_of_quad hW₁ hW₂ _ _ _ _ k) n
  · simp only [ite_eq_left (by decide : Even (0 : ℕ)), Nat.zero_div, pow_zero, mul_one,
      spherCoeffEven_def, spherCoeffEvenTilde_def, hBt]; field_simp [hm0, hB0, hB_sq]; ring
  · simp only [Nat.not_even_one, ↓reduceIte, show (1 : ℕ) / 2 = 0 from rfl, pow_zero, mul_one,
      spherCoeffOdd_def, spherCoeffOddTilde_def, hBt]; field_simp [hqm0, hB0, hB_sq]; ring
  · rw [radialCoeff_two]
    simp only [ite_eq_left (by decide : Even (2 : ℕ)), show (2 : ℕ) / 2 = 1 from rfl, pow_one,
      spherCoeffEven_def, spherCoeffEvenTilde_def, hBt]; field_simp [hm0, hqm0, hB0, hB_sq]; ring
  · rw [radialCoeff_three hp hm]
    simp only [show ¬ Even (3 : ℕ) from by decide, ↓reduceIte, show (3 : ℕ) / 2 = 1 from rfl,
      pow_one, spherCoeffOdd_def, spherCoeffOddTilde_def, hBt]
    field_simp [hp0, hm0, hqm0, hB0, hB_sq]; rw [hΓ, hqmsq]; ring

/-- Non-degenerate closed form for `radialCoeff`
(`eq:semi-homogeneous_spherical_function_as_Poisson_transform-2`). -/
theorem radialCoeff_eq_nondegenerate {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      spherKappa qPlus qMinus γ (decide (Even n)) *
          (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2) +
        spherKappaTilde qPlus qMinus γ (decide (Even n)) *
          (hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2) := by
  rw [radialCoeff_eq_coeff_nondegenerate hp hm hB n]
  by_cases hn : Even n
  · simp [hn, spherCoeffEven_eq_spherKappa hp hm, spherCoeffEvenTilde_eq_spherKappaTilde hp hm]
  · simp [hn, spherCoeffOdd_eq_spherKappa hp hm hγ, spherCoeffOddTilde_eq_spherKappaTilde hp hm hγ]

/-- Non-degenerate closed form for `sphericalFunc h γ`
(`theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`,
`eq:semi-homogeneous_spherical_function_as_Poisson_transform-2`). -/
theorem sphericalFunc_eq_nondegenerate {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) (v : V) :
    sphericalFunc h γ v =
      spherKappa qPlus qMinus γ (decide (Even (G.dist o v))) *
          (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (G.dist o v / 2) +
        spherKappaTilde qPlus qMinus γ (decide (Even (G.dist o v))) *
          (hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (G.dist o v / 2) := by
  rw [sphericalFunc_def, radialCoeff_eq_nondegenerate hp hm hγ hB]

/-- Semi-homogeneous squared eigenvalue map
$\gamma(z)^2 = \frac{(q_+^z + q_-^{1-z})(q_-^z + q_+^{1-z})}{(q_+ + 1)(q_- + 1)}$
(`eq:the_semihomogeneous_eigenvalue_map_squared`). -/
noncomputable def semihomEigenvalueSq (qPlus qMinus : ℕ) (z : ℂ) : ℂ :=
  (((qPlus : ℂ) ^ z + (qMinus : ℂ) ^ (1 - z)) * ((qMinus : ℂ) ^ z + (qPlus : ℂ) ^ (1 - z))) /
    (((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1))

theorem semihomEigenvalueSq_def (qPlus qMinus : ℕ) (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus z =
      (((qPlus : ℂ) ^ z + (qMinus : ℂ) ^ (1 - z)) *
        ((qMinus : ℂ) ^ z + (qPlus : ℂ) ^ (1 - z))) /
        (((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1)) := by rfl

/-- Reflection symmetry $\gamma(1 - z)^2 = \gamma(z)^2$ (`eq:gamma(z)=gammma(1-z)`). -/
theorem semihomEigenvalueSq_one_sub (qPlus qMinus : ℕ) (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus (1 - z) = semihomEigenvalueSq qPlus qMinus z := by
  rw [semihomEigenvalueSq_def, semihomEigenvalueSq_def, sub_sub_cancel]; ring

private lemma qmean_cpow_two_mul {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (z : ℂ) : (qmean qPlus qMinus : ℂ) ^ (2 * z) = (qPlus : ℂ) ^ z * (qMinus : ℂ) ^ z := by
  have hqm_pos := qmean_pos hp hm
  have hp_pos : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  rw [Complex.cpow_def_of_ne_zero (qmean_ne_zero_c hp hm),
    Complex.cpow_def_of_ne_zero (natPos_cast_ne_zero hp),
    Complex.cpow_def_of_ne_zero (natPos_cast_ne_zero hm), ← Complex.exp_add]
  congr 1
  have hlog :
      2 * Real.log (qmean qPlus qMinus) = Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) := by
    rw [show (2 : ℝ) * Real.log (qmean qPlus qMinus) =
        ((2 : ℕ) : ℝ) * Real.log (qmean qPlus qMinus) by norm_num,
      ← Real.log_pow, qmean_sq, Real.log_mul hp_pos.ne' hm_pos.ne']
  have hlogc : 2 * Complex.log (qmean qPlus qMinus : ℂ) =
      Complex.log (qPlus : ℂ) + Complex.log (qMinus : ℂ) := by
    rw [← Complex.ofReal_log hqm_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log hm_pos.le]; exact_mod_cast hlog
  linear_combination z * hlogc

private lemma cpow_natCast_mul_c {a : ℂ} (ha : a ≠ 0) (m : ℕ) (w : ℂ) :
    a ^ ((m : ℂ) * w) = (a ^ w) ^ m := by
  rw [Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero ha,
    show Complex.log a * ((m : ℂ) * w) = (m : ℂ) * (Complex.log a * w) by ring,
    Complex.exp_nat_mul]

/-- Expansion of `gammaSqParam` in terms of `qmean ^ (2 * z)` when
`γ ^ 2 = semihomEigenvalueSq qPlus qMinus z`
(`eq:the_semihomogeneous_eigenvalue_map_squared`). -/
theorem gammaSqParam_eq_of_sq_eq_semihomEigenvalueSq {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    gammaSqParam qPlus qMinus γ =
      (qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
        (qPlus : ℂ) + (qMinus : ℂ) := by
  have hp_pow : (qPlus : ℂ) ^ z * (qPlus : ℂ) ^ (1 - z) = (qPlus : ℂ) := by
    rw [← Complex.cpow_add _ _ (natPos_cast_ne_zero hp), add_sub_cancel, Complex.cpow_one]
  have hm_pow : (qMinus : ℂ) ^ z * (qMinus : ℂ) ^ (1 - z) = (qMinus : ℂ) := by
    rw [← Complex.cpow_add _ _ (natPos_cast_ne_zero hm), add_sub_cancel, Complex.cpow_one]
  rw [gammaSqParam_def, hγz, semihomEigenvalueSq_def,
    mul_div_cancel₀ _ (mul_ne_zero (natSucc_cast_ne_zero qPlus) (natSucc_cast_ne_zero qMinus)),
    qmean_cpow_two_mul hp hm z, qmean_cpow_two_mul hp hm (1 - z)]
  linear_combination hp_pow + hm_pow

/-- Non-degenerate Section 10 `z`-parametrization of `radialCoeff`
(`eq:solution_of_recurrence_in_non-degenerate_case_in_terms_of_z`). -/
theorem radialCoeff_eq_of_sq_eq_semihomEigenvalueSq {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z)
    (hnd : (qmean qPlus qMinus : ℂ) ^ (2 * z) ≠ (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))
    (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      if Even n then
        (((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z))) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * z)) / ((qPlus : ℂ) + 1)) *
          (qmean qPlus qMinus : ℂ) ^ (-(n : ℂ) * z) +
        (((qmean qPlus qMinus : ℂ) ^ (2 * z) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z))) / ((qPlus : ℂ) + 1)) *
          (qmean qPlus qMinus : ℂ) ^ (-(n : ℂ) * (1 - z))
      else
        ((((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z))) *
          (qmean qPlus qMinus : ℂ) ^ (-((n - 1 : ℕ) : ℂ) * z) +
        (((qmean qPlus qMinus : ℂ) ^ (2 * z) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))) *
          (qmean qPlus qMinus : ℂ) ^ (-((n - 1 : ℕ) : ℂ) * (1 - z))) * γ := by
  have hqm0 := qmean_ne_zero_c hp hm; have hp0 := natPos_cast_ne_zero hp
  have hm0 := natPos_cast_ne_zero hm; have hp1 := natSucc_cast_ne_zero qPlus
  have hdiff : (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z) ≠ 0 :=
    sub_ne_zero.mpr hnd.symm
  have hdiff' :
      (qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) ≠ 0 :=
    sub_ne_zero.mpr hnd
  have hprod : (qmean qPlus qMinus : ℂ) ^ (2 * z) * (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) =
      (qPlus : ℂ) * (qMinus : ℂ) := by
    rw [← Complex.cpow_add _ _ hqm0, show 2 * z + 2 * (1 - z) = (2 : ℂ) by ring,
      Complex.cpow_two, qmean_sq_c]
  have hW₁_eq : (qmean qPlus qMinus : ℂ) ^ (-2 * z) =
      (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) / ((qPlus : ℂ) * (qMinus : ℂ)) := by
    rw [show -2 * z = -(2 * z) by ring, Complex.cpow_neg, eq_div_iff (mul_ne_zero hp0 hm0),
      ← hprod, ← mul_assoc, inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)), one_mul]
  have hW₂_eq : (qmean qPlus qMinus : ℂ) ^ (-2 * (1 - z)) =
      (qmean qPlus qMinus : ℂ) ^ (2 * z) / ((qPlus : ℂ) * (qMinus : ℂ)) := by
    rw [show -2 * (1 - z) = -(2 * (1 - z)) by ring, Complex.cpow_neg,
      eq_div_iff (mul_ne_zero hp0 hm0), ← hprod, mul_left_comm,
      inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)), mul_one]
  have hΓ := gammaSqParam_eq_of_sq_eq_semihomEigenvalueSq hp hm hγz
  have hW₁ : 1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) *
      (qmean qPlus qMinus : ℂ) ^ (-2 * z) +
      (qPlus : ℂ) * (qMinus : ℂ) * ((qmean qPlus qMinus : ℂ) ^ (-2 * z)) ^ 2 = 0 := by
    rw [hΓ, hW₁_eq]; field_simp [hp0, hm0]; linear_combination -hprod
  have hW₂ : 1 - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) *
      (qmean qPlus qMinus : ℂ) ^ (-2 * (1 - z)) +
      (qPlus : ℂ) * (qMinus : ℂ) * ((qmean qPlus qMinus : ℂ) ^ (-2 * (1 - z))) ^ 2 = 0 := by
    rw [hΓ, hW₂_eq]; field_simp [hp0, hm0]; linear_combination -hprod
  set c₁ := ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - 1) /
      ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z))
  set c₂ := ((qmean qPlus qMinus : ℂ) ^ (2 * z) - 1) /
      ((qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))
  set a_e := c₁ * (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * z)) / ((qPlus : ℂ) + 1))
  set b_e := c₂ * (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z))) / ((qPlus : ℂ) + 1))
  let g : ℕ → ℂ := fun k ↦
    (if Even k then a_e else c₁ * γ) * ((qmean qPlus qMinus : ℂ) ^ (-2 * z)) ^ (k / 2) +
    (if Even k then b_e else c₂ * γ) * ((qmean qPlus qMinus : ℂ) ^ (-2 * (1 - z))) ^ (k / 2)
  have hfg : radialCoeff qPlus qMinus γ n = g n := by
    symm
    refine eq_radialCoeff_of_order_four_recurrence hp hm ?_ ?_ ?_ ?_
      (fun k ↦ order_four_recurrence_of_quad hW₁ hW₂ a_e b_e (c₁ * γ) (c₂ * γ) k) n
    · simp only [ite_eq_left (by decide : Even (0 : ℕ)), Nat.zero_div, pow_zero, mul_one,
        a_e, b_e, c₁, c₂]; field_simp [hp1, hdiff, hdiff']; ring
    · simp only [Nat.not_even_one, ↓reduceIte, show (1 : ℕ) / 2 = 0 from rfl, pow_zero, mul_one,
        c₁, c₂]; field_simp [hdiff, hdiff']; ring
    · rw [radialCoeff_two]
      simp only [ite_eq_left (by decide : Even (2 : ℕ)), show (2 : ℕ) / 2 = 1 from rfl, pow_one,
        hW₁_eq, hW₂_eq, a_e, b_e, c₁, c₂]
      have hγ2 : ((qMinus : ℂ) + 1) * γ ^ 2 =
          ((qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
            (qPlus : ℂ) + (qMinus : ℂ)) / ((qPlus : ℂ) + 1) := by
        have hΓ' := gammaSqParam_def qPlus qMinus γ; rw [hΓ] at hΓ'
        exact eq_div_of_mul_eq hp1 (by linear_combination -hΓ')
      rw [hγ2]; field_simp [hp0, hm0, hp1, hdiff, hdiff']
      linear_combination -((qmean qPlus qMinus : ℂ) ^ (2 * z) -
        (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z))) ^ 2 * hprod
    · rw [radialCoeff_three hp hm]
      simp only [show ¬ Even (3 : ℕ) from by decide, ↓reduceIte, show (3 : ℕ) / 2 = 1 from rfl,
        pow_one, hW₁_eq, hW₂_eq, c₁, c₂]
      have hΓ' := gammaSqParam_def qPlus qMinus γ; rw [hΓ] at hΓ'
      have hγ3 : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (γ ^ 2 - 1) =
          (qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) +
            (qPlus : ℂ) + (qMinus : ℂ) - ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) := by
        linear_combination -hΓ'
      rw [hγ3]; field_simp [hp0, hm0, hdiff, hdiff']; ring
  rw [hfg]; dsimp only [g]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpar : Even (m + m) := ⟨m, rfl⟩
    simp only [hpar, ↓reduceIte, show (m + m) / 2 = m by omega, ← cpow_natCast_mul_c hqm0,
      show -((m + m : ℕ) : ℂ) * z = (m : ℂ) * (-2 * z) by push_cast; ring,
      show -((m + m : ℕ) : ℂ) * (1 - z) = (m : ℂ) * (-2 * (1 - z)) by push_cast; ring]
  · have hpar : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hpar, ↓reduceIte, show (2 * m + 1) / 2 = m by omega, ← cpow_natCast_mul_c hqm0,
      show -(((2 * m + 1 - 1 : ℕ) : ℂ)) * z = (m : ℂ) * (-2 * z) by
        rw [Nat.add_sub_cancel]; push_cast; ring,
      show -(((2 * m + 1 - 1 : ℕ) : ℂ)) * (1 - z) = (m : ℂ) * (-2 * (1 - z)) by
        rw [Nat.add_sub_cancel]; push_cast; ring]
    ring

/-- Non-degenerate Section 10 `z`-parametrization of `sphericalFunc`
(`eq:solution_of_recurrence_in_non-degenerate_case_in_terms_of_z`). -/
theorem sphericalFunc_eq_of_sq_eq_semihomEigenvalueSq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 0 < qPlus) (hm : 0 < qMinus) {γ z : ℂ}
    (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z)
    (hnd : (qmean qPlus qMinus : ℂ) ^ (2 * z) ≠ (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))
    (v : V) :
    sphericalFunc h γ v =
      if Even (G.dist o v) then
        (((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z))) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * z)) / ((qPlus : ℂ) + 1)) *
          (qmean qPlus qMinus : ℂ) ^ (-(G.dist o v : ℂ) * z) +
        (((qmean qPlus qMinus : ℂ) ^ (2 * z) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z))) / ((qPlus : ℂ) + 1)) *
          (qmean qPlus qMinus : ℂ) ^ (-(G.dist o v : ℂ) * (1 - z))
      else
        ((((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) - (qmean qPlus qMinus : ℂ) ^ (2 * z))) *
          (qmean qPlus qMinus : ℂ) ^ (-((G.dist o v - 1 : ℕ) : ℂ) * z) +
        (((qmean qPlus qMinus : ℂ) ^ (2 * z) - 1) /
            ((qmean qPlus qMinus : ℂ) ^ (2 * z) - (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)))) *
          (qmean qPlus qMinus : ℂ) ^ (-((G.dist o v - 1 : ℕ) : ℂ) * (1 - z))) * γ := by
  rw [sphericalFunc_def, radialCoeff_eq_of_sq_eq_semihomEigenvalueSq hp hm hγz hnd]

/-- Homogeneous spherical function coefficient
$c(z) = \frac{1}{q+1}\frac{q^{1-z}-q^{z-1}}{q^{-z}-q^{z-1}}$
(`eq:homogeneous_spherical_function`). -/
noncomputable def homSphericalCoeff (q : ℕ) (z : ℂ) : ℂ :=
  (1 / ((q : ℂ) + 1)) *
    (((q : ℂ) ^ (1 - z) - (q : ℂ) ^ (z - 1)) / ((q : ℂ) ^ (-z) - (q : ℂ) ^ (z - 1)))

theorem homSphericalCoeff_def (q : ℕ) (z : ℂ) :
    homSphericalCoeff q z =
      (1 / ((q : ℂ) + 1)) *
        (((q : ℂ) ^ (1 - z) - (q : ℂ) ^ (z - 1)) / ((q : ℂ) ^ (-z) - (q : ℂ) ^ (z - 1))) := by rfl

/-- Homogeneous reduction (`eq:homogeneous_spherical_function`) of `radialCoeff q q`. -/
theorem radialCoeff_diag_eq_hom {q : ℕ} (hq : 0 < q) {z : ℂ}
    (hne : (q : ℂ) ^ (-z) ≠ (q : ℂ) ^ (z - 1)) (n : ℕ) :
    radialCoeff q q (homEigenvalueMap q z) n =
      homSphericalCoeff q z * (q : ℂ) ^ (-(n : ℂ) * z) +
        homSphericalCoeff q (1 - z) * (q : ℂ) ^ (-(n : ℂ) * (1 - z)) := by
  have hq0 := natPos_cast_ne_zero hq; have hq1 := natSucc_cast_ne_zero q
  have hden1 : (q : ℂ) ^ (-z) - (q : ℂ) ^ (z - 1) ≠ 0 := sub_ne_zero.mpr hne
  have hq_1z : (q : ℂ) * (q : ℂ) ^ (-z) = (q : ℂ) ^ (1 - z) := by
    nth_rw 1 [← Complex.cpow_one (q : ℂ)]
    rw [← Complex.cpow_add _ _ hq0, show (1 : ℂ) + -z = 1 - z by ring]
  have hq_z : (q : ℂ) * (q : ℂ) ^ (z - 1) = (q : ℂ) ^ z := by
    nth_rw 1 [← Complex.cpow_one (q : ℂ)]; rw [← Complex.cpow_add _ _ hq0, add_sub_cancel]
  have hp1 : (q : ℂ) ^ z * (q : ℂ) ^ (-z) = 1 := by
    rw [← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero]
  have hp2 : (q : ℂ) ^ (1 - z) * (q : ℂ) ^ (z - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hq0, show (1 - z) + (z - 1) = 0 by ring, Complex.cpow_zero]
  let g : ℕ → ℂ := fun k ↦
    homSphericalCoeff q z * ((q : ℂ) ^ (-z)) ^ k +
      homSphericalCoeff q (1 - z) * ((q : ℂ) ^ (z - 1)) ^ k
  suffices h : ∀ m, radialCoeff q q (homEigenvalueMap q z) m = g m by
    rw [h n]; dsimp only [g]
    rw [← cpow_natCast_mul_c hq0 n (-z), ← cpow_natCast_mul_c hq0 n (z - 1),
      show (n : ℂ) * (-z) = -(n : ℂ) * z by ring,
      show (n : ℂ) * (z - 1) = -(n : ℂ) * (1 - z) by ring]
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
    rcases m with _ | _ | k
    · rw [radialCoeff_zero]
      simp only [g, pow_zero, mul_one, homSphericalCoeff_def, show -(1 - z) = z - 1 by ring,
        show 1 - (1 - z) = z by ring, show 1 - z - 1 = -z by ring,
        show (q : ℂ) ^ (z - 1) - (q : ℂ) ^ (-z) = -((q : ℂ) ^ (-z) - (q : ℂ) ^ (z - 1)) by ring]
      field_simp [hq1, hden1]; linear_combination hq_1z - hq_z
    · rw [radialCoeff_one, homEigenvalueMap_def]
      simp only [g, homSphericalCoeff_def, show -(1 - z) = z - 1 by ring,
        show 1 - (1 - z) = z by ring, show 1 - z - 1 = -z by ring,
        show (q : ℂ) ^ (z - 1) - (q : ℂ) ^ (-z) = -((q : ℂ) ^ (-z) - (q : ℂ) ^ (z - 1)) by ring]
      field_simp [hq1, hden1]; linear_combination hp1 - hp2
    · rw [radialCoeff_add_two, ih (k + 1) (by omega), ih k (by omega)]
      simp only [g, ite_self, homEigenvalueMap_def, pow_add _ k 2, pow_succ _ k]
      have hq_n2z : (q : ℂ) * ((q : ℂ) ^ (-z)) ^ 2 = (q : ℂ) ^ (1 - z) * (q : ℂ) ^ (-z) := by
        rw [sq, ← mul_assoc, hq_1z]
      have hq_2z1 : (q : ℂ) * ((q : ℂ) ^ (z - 1)) ^ 2 = (q : ℂ) ^ z * (q : ℂ) ^ (z - 1) := by
        rw [sq, ← mul_assoc, hq_z]
      field_simp [hq0, hq1]
      linear_combination -(homSphericalCoeff q z * ((q : ℂ) ^ (-z)) ^ k) * (hq_n2z - hp1) -
        (homSphericalCoeff q (1 - z) * ((q : ℂ) ^ (z - 1)) ^ k) * (hq_2z1 - hp2)

/-- Homogeneous reduction (`eq:homogeneous_spherical_function`) of `sphericalFunc h`. -/
theorem sphericalFunc_diag_eq_hom {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {q : ℕ} (h : G.IsSemiHomogeneousTree o q q) (hq : 0 < q) {z : ℂ}
    (hne : (q : ℂ) ^ (-z) ≠ (q : ℂ) ^ (z - 1)) (v : V) :
    sphericalFunc h (homEigenvalueMap q z) v =
      homSphericalCoeff q z * (q : ℂ) ^ (-(G.dist o v : ℂ) * z) +
        homSphericalCoeff q (1 - z) * (q : ℂ) ^ (-(G.dist o v : ℂ) * (1 - z)) := by
  rw [sphericalFunc_def, radialCoeff_diag_eq_hom hq hne]

private lemma radialCoeff_degenerate_aux {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ ε : ℂ) (hε : ε ^ 2 = 1)
    (hΓ : gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) =
      2 * ε * (qmean qPlus qMinus : ℂ)) (n : ℕ) :
    let W := ε / (qmean qPlus qMinus : ℂ)
    let c'_e := (1 / 2 : ℂ) * (-1 + ε * (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
      (((qMinus : ℂ) + 1) * γ ^ 2 - 1))
    let c_o := ((1 / 2 : ℂ) + ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    let c'_o := ((1 / 2 : ℂ) - ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    radialCoeff qPlus qMinus γ n =
      (if Even n then 1 + (n : ℂ) * c'_e else c_o + (n : ℂ) * c'_o) * W ^ (n / 2) := by
  dsimp only
  have hp0 := natPos_cast_ne_zero hp; have hm0 := natPos_cast_ne_zero hm
  have hqm0 := qmean_ne_zero_c hp hm; have hqmsq := qmean_sq_c qPlus qMinus
  have hsr := sqrt_div_swap_eq_qmean_div (qPlus := qPlus) hm
  have hΓ' := gammaSqParam_def qPlus qMinus γ; rw [hΓ'] at hΓ
  let W := ε / (qmean qPlus qMinus : ℂ)
  let c'_e := (1 / 2 : ℂ) * (-1 + ε * (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
    (((qMinus : ℂ) + 1) * γ ^ 2 - 1))
  let c_o := ((1 / 2 : ℂ) + ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
  let c'_o := ((1 / 2 : ℂ) - ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
  let f : ℕ → ℂ := fun j ↦
    (if Even j then 1 + (j : ℂ) * c'_e else c_o + (j : ℂ) * c'_o) * W ^ (j / 2)
  have hrec : ∀ k : ℕ, f k - (gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ)) *
      f (k + 2) + (qPlus : ℂ) * (qMinus : ℂ) * f (k + 4) = 0 := by
    intro k; dsimp only [f, W, c'_e, c_o, c'_o]
    rw [show (k + 2) / 2 = k / 2 + 1 by omega, show (k + 4) / 2 = k / 2 + 2 by omega,
      hΓ', hΓ, pow_succ _ (k / 2), pow_add _ (k / 2) 2]
    rcases Nat.even_or_odd k with hk | hk
    · simp only [ite_eq_left hk, ite_eq_left (hk.add even_two),
        ite_eq_left (hk.add (by decide : Even 4))]
      push_cast; field_simp [hqm0]; rw [hqmsq]
      rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;> rw [hε1] <;> ring
    · simp only [ite_eq_right (Nat.not_even_iff_odd.mpr hk),
        ite_eq_right (Nat.not_even_iff_odd.mpr (hk.add_even even_two)),
        ite_eq_right (Nat.not_even_iff_odd.mpr (hk.add_even (by decide : Even 4)))]
      push_cast; field_simp [hqm0]; rw [hqmsq]
      rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;> rw [hε1] <;> ring
  symm
  refine eq_radialCoeff_of_order_four_recurrence hp hm ?_ ?_ ?_ ?_ hrec n
  · simp [f]
  · simp only [f, Nat.not_even_one, ↓reduceIte, show (1 : ℕ) / 2 = 0 from rfl, pow_zero, mul_one,
      Nat.cast_one, one_mul, c_o, c'_o]; ring
  · rw [radialCoeff_two]
    simp only [f, ite_eq_left (by decide : Even (2 : ℕ)), show (2 : ℕ) / 2 = 1 from rfl,
      pow_one, Nat.cast_ofNat, W, c'_e]
    rw [hsr]; field_simp [hm0, hqm0]
    rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;> rw [hε1] <;> ring
  · rw [radialCoeff_three hp hm]
    simp only [f, show ¬ Even (3 : ℕ) from by decide, ↓reduceIte, show (3 : ℕ) / 2 = 1 from rfl,
      pow_one, Nat.cast_ofNat, W, c_o, c'_o]
    have hγ2 : (((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (γ ^ 2 - 1)) /
          ((qPlus : ℂ) * (qMinus : ℂ)) + 1 =
        (2 * ε * (qmean qPlus qMinus : ℂ) - 1) / ((qPlus : ℂ) * (qMinus : ℂ)) := by
      field_simp [hp0, hm0]; linear_combination hΓ
    rw [hγ2]; field_simp [hp0, hm0, hqm0]; rw [hqmsq]
    rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;> rw [hε1] <;> ring

/-- Section 10 degenerate form
(`eq:the_shape_of_the_nonhomogeneous_vertex_spherical_function,degenerate`)
when $\mathfrak{B}(\gamma) = +1$, i.e. $\gamma = \pm b$. -/
theorem radialCoeff_eq_degenerate_of_hitProdB_eq_one {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ = 1) (n : ℕ) :
    let c'_e := (1 / 2 : ℂ) * (-1 + (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
      (((qMinus : ℂ) + 1) * γ ^ 2 - 1))
    let c_o := ((1 / 2 : ℂ) + (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    let c'_o := ((1 / 2 : ℂ) - (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    radialCoeff qPlus qMinus γ n =
      (if Even n then 1 + (n : ℂ) * c'_e else c_o + (n : ℂ) * c'_o) *
        ((qmean qPlus qMinus : ℂ)⁻¹) ^ (n / 2) := by
  have hΓ : gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) =
      2 * 1 * (qmean qPlus qMinus : ℂ) := by
    have hsq := hitProdB_sq hp hm γ; rw [hB, one_pow, mul_one] at hsq
    field_simp [qmean_ne_zero_c hp hm] at hsq; linear_combination -hsq
  simpa using radialCoeff_degenerate_aux hp hm γ 1 (one_pow 2) hΓ n

/-- Section 10 degenerate form
(`eq:the_shape_of_the_nonhomogeneous_vertex_spherical_function,degenerate`)
when $\mathfrak{B}(\gamma) = -1$, i.e. $\gamma = \pm a$. -/
theorem radialCoeff_eq_degenerate_of_hitProdB_eq_neg_one {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ = -1) (n : ℕ) :
    let c'_e := (1 / 2 : ℂ) * (-1 - (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
      (((qMinus : ℂ) + 1) * γ ^ 2 - 1))
    let c_o := ((1 / 2 : ℂ) - (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    let c'_o := ((1 / 2 : ℂ) + (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ
    radialCoeff qPlus qMinus γ n =
      (if Even n then 1 + (n : ℂ) * c'_e else c_o + (n : ℂ) * c'_o) *
        (-((qmean qPlus qMinus : ℂ)⁻¹)) ^ (n / 2) := by
  have hΓ : gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) =
      2 * (-1) * (qmean qPlus qMinus : ℂ) := by
    have hsq := hitProdB_sq hp hm γ; rw [hB] at hsq
    field_simp [qmean_ne_zero_c hp hm] at hsq; linear_combination hsq
  simpa [sub_eq_add_neg, neg_div] using radialCoeff_degenerate_aux hp hm γ (-1) (by norm_num) hΓ n

/-- Explicit value of $F^-(-b)$ at the negative outer spectral endpoint. -/
theorem genHitMinus_neg_bandOuter {qPlus qMinus : ℕ} (hp : 0 < qPlus) :
    genHitMinus qPlus qMinus (-bandOuter qPlus qMinus) =
      -Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  rw [show (-(bandOuter qPlus qMinus : ℝ) : ℂ) = -(bandOuter qPlus qMinus : ℂ) by rfl,
    genHitMinus_neg, genHitMinus_bandOuter hp]

/-- Explicit value of $F^-(-a)$ at the negative inner spectral endpoint when $q_+ \neq q_-$
(using the true `genHitMinus` sign rather than the `-1` sign typo after
`eq:B(gamma)=-1:spherical_function`). -/
theorem genHitMinus_neg_bandInner {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hne : qPlus ≠ qMinus) :
    genHitMinus qPlus qMinus (-bandInner qPlus qMinus) =
      -(if qMinus < qPlus then (1 : ℂ) else -1) *
        Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  rw [show (-(bandInner qPlus qMinus : ℝ) : ℂ) = -(bandInner qPlus qMinus : ℂ) by rfl,
    genHitMinus_neg, genHitMinus_bandInner hp hne]; ring

private lemma deg_odd_factor_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ ε : ℂ} (hγ : γ ≠ 0) (hε : ε ^ 2 = 1) (hB : hitProdB qPlus qMinus γ = ε) :
    (((qPlus : ℂ) + ε * (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1)) *
        genHitMinus qPlus qMinus γ = γ := by
  have hqm0 := qmean_ne_zero_c hp hm; have hp1 := natSucc_cast_ne_zero qPlus
  have hprod := hitProdB_eq_qmean_mul_genHit hp hm hγ; rw [hB] at hprod
  have hq := genHitPlus_quadratic_eq hp hm hγ
  have hFpFm : genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ =
      ε / (qmean qPlus qMinus : ℂ) := by
    field_simp [hqm0] at hprod ⊢; linear_combination -hprod
  rw [mul_assoc, hFpFm] at hq
  have hFp_mul_Fm : (γ * genHitPlus qPlus qMinus γ) * genHitMinus qPlus qMinus γ =
      ((1 + (qPlus : ℂ) * (ε / (qmean qPlus qMinus : ℂ))) / ((qPlus : ℂ) + 1)) *
        genHitMinus qPlus qMinus γ := by rw [hq]
  rw [mul_assoc, hFpFm] at hFp_mul_Fm
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> field_simp [hqm0, hp1] at hFp_mul_Fm ⊢
  · linear_combination -hFp_mul_Fm
  · linear_combination hFp_mul_Fm

private lemma radialCoeff_eq_of_hitProdB_eq_sign {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ ε : ℂ} (hγ : γ ≠ 0) (hε : ε ^ 2 = 1)
    (hB : hitProdB qPlus qMinus γ = ε) (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      if Even n then
        (ε / (qmean qPlus qMinus : ℂ)) ^ (n / 2) *
          (1 + ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (ε - ((qmean qPlus qMinus : ℂ))⁻¹) *
            (ε + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ))
      else
        (ε / (qmean qPlus qMinus : ℂ)) ^ (n / 2) *
          (((qPlus : ℂ) + ε * (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1) +
            ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (ε - ((qmean qPlus qMinus : ℂ))⁻¹) *
              (ε + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ)) *
          genHitMinus qPlus qMinus γ := by
  have hp0 := natPos_cast_ne_zero hp; have hm0 := natPos_cast_ne_zero hm
  have hp1 := natSucc_cast_ne_zero qPlus; have hqm0 := qmean_ne_zero_c hp hm
  have hqmsq := qmean_sq_c qPlus qMinus; have hsr1 := sqrt_div_eq_qmean_div (qMinus := qMinus) hp
  have hsr2 := sqrt_div_swap_eq_qmean_div (qPlus := qPlus) hm
  have hε0 : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε
  have hΓ : gammaSqParam qPlus qMinus γ - (qPlus : ℂ) - (qMinus : ℂ) =
      2 * ε * (qmean qPlus qMinus : ℂ) := by
    have hsq := hitProdB_sq hp hm γ; rw [hB] at hsq
    have hsq' : ε ^ 2 * ε = (((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
          (qmean qPlus qMinus : ℂ)) * ε - 1) * ε := congrArg (· * ε) hsq
    rw [hε, one_mul] at hsq'; field_simp [hqm0] at hsq'
    linear_combination -(ε * hsq' +
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) * hε)
  have hγ2 : ((qMinus : ℂ) + 1) * γ ^ 2 - 1 =
      ((qMinus : ℂ) + 2 * ε * (qmean qPlus qMinus : ℂ) - 1) / ((qPlus : ℂ) + 1) := by
    have hΓ' := gammaSqParam_def qPlus qMinus γ; field_simp [hp1]; linear_combination hΓ - hΓ'
  have hodd := deg_odd_factor_eq hp hm hγ hε hB
  rw [radialCoeff_degenerate_aux hp hm γ ε hε hΓ n]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpar : Even (m + m) := ⟨m, rfl⟩
    rw [ite_eq_left hpar, ite_eq_left hpar, show (m + m) / 2 = m by omega]
    push_cast; rw [hγ2, hsr1, hsr2]; field_simp [hp0, hm0, hp1, hqm0, hε0]
    linear_combination (2 * (m : ℂ) * (2 * ε ^ 2 * (qmean qPlus qMinus : ℂ) - ε)) * hqmsq +
      (2 * (m : ℂ) * (qmean qPlus qMinus : ℂ) * (qPlus : ℂ) * (qMinus : ℂ)) * hε
  · have hpar : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [ite_eq_right hpar, ite_eq_right hpar, show (2 * m + 1) / 2 = m by omega]; push_cast
    have hlin : (((1 / 2 : ℂ) + ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ +
          (2 * (m : ℂ) + 1) * (((1 / 2 : ℂ) - ε * (2 * (qmean qPlus qMinus : ℂ))⁻¹) * γ)) =
        (1 + (m : ℂ) * (1 - ε * (qmean qPlus qMinus : ℂ)⁻¹)) * γ := by ring
    rw [hlin]; nth_rw 1 [← hodd]; rw [hsr1]; field_simp [hp0, hp1, hqm0, hε0]
    linear_combination
      -(m : ℂ) * (qmean qPlus qMinus : ℂ) * ((qPlus : ℂ) + 1) * genHitMinus qPlus qMinus γ * hε

/-- Theorem `theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`
degenerate formula for $\mathfrak{B}(\gamma) = 1$, i.e. $\gamma = \pm b$
(`eq:B(gamma)=+1:spherical_function`). -/
theorem radialCoeff_eq_of_hitProdB_eq_one {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hB : hitProdB qPlus qMinus γ = 1) (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      if Even n then
        ((qmean qPlus qMinus : ℂ)⁻¹) ^ (n / 2) *
          (1 + ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
            (1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ))
      else
        ((qmean qPlus qMinus : ℂ)⁻¹) ^ (n / 2) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1) +
            ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
              (1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ)) *
          genHitMinus qPlus qMinus γ := by
  have hγ_ne : γ ≠ 0 := by
    rcases (hitProdB_eq_one_iff hp hm).mp hB with rfl | rfl
    · exact Complex.ofReal_ne_zero.mpr (bandOuter_pos (Or.inl hp)).ne'
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (bandOuter_pos (Or.inl hp)).ne')
  simpa using radialCoeff_eq_of_hitProdB_eq_sign hp hm hγ_ne (one_pow 2) hB n

/-- Degenerate `sphericalFunc` formula at $\gamma = \pm b$ (`hitProdB = 1`). -/
theorem sphericalFunc_eq_of_hitProdB_eq_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ = 1) (v : V) :
    sphericalFunc h γ v =
      if Even (G.dist o v) then
        ((qmean qPlus qMinus : ℂ)⁻¹) ^ (G.dist o v / 2) *
          (1 + ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
            (1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((G.dist o v / 2 : ℕ) : ℂ))
      else
        ((qmean qPlus qMinus : ℂ)⁻¹) ^ (G.dist o v / 2) *
          (((qPlus : ℂ) + (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1) +
            ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
              (1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((G.dist o v / 2 : ℕ) : ℂ)) *
          genHitMinus qPlus qMinus γ := by
  rw [sphericalFunc_def, radialCoeff_eq_of_hitProdB_eq_one hp hm hB]

/-- Theorem `theo:computation_of_semi-homogeneous_spherical_functions_via_Poisson_kernel`
degenerate formula for $\mathfrak{B}(\gamma) = -1$ when $q_+ \neq q_-$, i.e. $\gamma = \pm a$
(`eq:B(gamma)=-1:spherical_function`, paired with the true `genHitMinus` sign). -/
theorem radialCoeff_eq_of_hitProdB_eq_neg_one {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (hne : qPlus ≠ qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ = -1)
    (n : ℕ) :
    radialCoeff qPlus qMinus γ n =
      if Even n then
        (-((qmean qPlus qMinus : ℂ)⁻¹)) ^ (n / 2) *
          (1 + ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (-1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
            (-1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ))
      else
        (-((qmean qPlus qMinus : ℂ)⁻¹)) ^ (n / 2) *
          (((qPlus : ℂ) - (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1) +
            ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (-1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
              (-1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((n / 2 : ℕ) : ℂ)) *
          genHitMinus qPlus qMinus γ := by
  have ha_pos : 0 < bandInner qPlus qMinus := (bandInner_pos_iff qPlus qMinus).mpr hne
  have hγ_ne : γ ≠ 0 := by
    rcases (hitProdB_eq_neg_one_iff hp hm).mp hB with rfl | rfl
    · exact Complex.ofReal_ne_zero.mpr ha_pos.ne'
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha_pos.ne')
  simpa [neg_div, sub_eq_add_neg] using
    radialCoeff_eq_of_hitProdB_eq_sign hp hm hγ_ne (by norm_num : (-1 : ℂ) ^ 2 = 1) hB n

/-- Degenerate `sphericalFunc` formula at $\gamma = \pm a$ (`hitProdB = -1`)
when $q_+ \neq q_-$. -/
theorem sphericalFunc_eq_of_hitProdB_eq_neg_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 0 < qPlus)
    (hm : 0 < qMinus) (hne : qPlus ≠ qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ = -1)
    (v : V) :
    sphericalFunc h γ v =
      if Even (G.dist o v) then
        (-((qmean qPlus qMinus : ℂ)⁻¹)) ^ (G.dist o v / 2) *
          (1 + ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (-1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
            (-1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((G.dist o v / 2 : ℕ) : ℂ))
      else
        (-((qmean qPlus qMinus : ℂ)⁻¹)) ^ (G.dist o v / 2) *
          (((qPlus : ℂ) - (qmean qPlus qMinus : ℂ)) / ((qPlus : ℂ) + 1) +
            ((qPlus : ℂ) / ((qPlus : ℂ) + 1)) * (-1 - ((qmean qPlus qMinus : ℂ))⁻¹) *
              (-1 + (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ)) * ((G.dist o v / 2 : ℕ) : ℂ)) *
          genHitMinus qPlus qMinus γ := by
  rw [sphericalFunc_def, radialCoeff_eq_of_hitProdB_eq_neg_one hp hm hne hB]

end ClosedFormSphericalFunctions

end Papers.arxiv_2208_00910
