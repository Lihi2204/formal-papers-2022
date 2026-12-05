module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.GeneratingAndPartialFractions
public import Papers.arxiv_2210_15485.Section5Examples

/-!
# Main Propositions and Special-Value Evaluations for the Double Chebyshev Series

Formalization of Propositions 5.2–5.3 and Example 5.5 from Section 5 of `arXiv:2210.15485v1`
(*A Double Chebyshev Series: Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer),
re-exporting `GeneratingAndPartialFractions` and `Section5Examples`.

## Main declarations

* `Papers.«arxiv-2210.15485».proposition_5_2_one_one` — Proposition 5.2 (`main.tex:372-376`),
  evaluating the double series at `(α, β) = (1, 1)` and `k = N + 1` (`N : ℕ`) as
  `1 + 1 / (N + 1) + exp(a π) (1 + (N + 1) - a π) E_{-N}(a π)`.
* `Papers.«arxiv-2210.15485».prodCosClosedForm_eq_chebyClosedForm` — branch-independent
  equivalence of `prodCosClosedForm a k α β` and `chebyClosedForm a k (cos α) (cos β)`.
* `Papers.«arxiv-2210.15485».proposition_5_3_prod_cos` & `proposition_5_3_prod_cos_tsum` —
  Proposition 5.3 (`eq:prod_cos`, `main.tex:381-411`) at `k = N + 1` (`N : ℕ`) without branch-cut
  assumptions.
* `Papers.«arxiv-2210.15485».example_5_5_golden_ratio` — Example 5.5 (`main.tex:435-448`),
  evaluating `chebyDoubleSeries a (N + 1) √5 (√5 / 2)` for all nonzero `a : ℂ`.
-/

public section

noncomputable section

open Complex Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### Proposition 5.2: Evaluation at `(α, β) = (1, 1)` -/

private lemma sum_range_succ_poly_identity (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (N + 2),
        (((N : ℂ) + 2 - (j : ℂ)) * z ^ j) / (j.factorial : ℂ)) -
      (((N : ℂ) + 2) * z ^ (N + 1)) / ((N + 1).factorial : ℂ) =
    ((N : ℂ) + 2 - z) * ∑ j ∈ Finset.range (N + 1), z ^ j / (j.factorial : ℂ) := by
  have hsplit :
      (∑ j ∈ Finset.range (N + 2),
          (((N : ℂ) + 2 - (j : ℂ)) * z ^ j) / (j.factorial : ℂ)) -
        (((N : ℂ) + 2) * z ^ (N + 1)) / ((N + 1).factorial : ℂ) =
      ((N : ℂ) + 2) * (∑ j ∈ Finset.range (N + 1), z ^ j / (j.factorial : ℂ)) -
        ∑ j ∈ Finset.range (N + 2), ((j : ℂ) * z ^ j) / (j.factorial : ℂ) := by
    rw [Finset.sum_range_succ (n := N + 1), Finset.mul_sum]
    have hsplit_inner :
        ∑ j ∈ Finset.range (N + 1),
          (((N : ℂ) + 2 - (j : ℂ)) * z ^ j) / (j.factorial : ℂ) =
        (∑ j ∈ Finset.range (N + 1), ((N : ℂ) + 2) * (z ^ j / (j.factorial : ℂ))) -
          ∑ j ∈ Finset.range (N + 1), ((j : ℂ) * z ^ j) / (j.factorial : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit_inner, Finset.sum_range_succ (n := N + 1)]
    ring
  rw [hsplit]
  have hshift :
      ∑ j ∈ Finset.range (N + 2), ((j : ℂ) * z ^ j) / (j.factorial : ℂ) =
        z * ∑ j ∈ Finset.range (N + 1), z ^ j / (j.factorial : ℂ) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [hfac, pow_succ']
    push_cast
    field_simp [hne]
  rw [hshift]
  ring

/-- Proposition 5.2 (`main.tex:372-376`): at `(α, β) = (1, 1)` and `k = N + 1` (`N : ℕ`),
`∑_{n,p ≥ 0} 1 / ((a π)^(n + p) (N + 1)_{1 - n - p}) =
1 + 1 / (N + 1) + exp(a π) (1 + (N + 1) - a π) E_{-N}(a π)`. -/
theorem proposition_5_2_one_one (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    chebyDoubleSeries a ((N : ℂ) + 1) 1 1 =
      1 + 1 / ((N : ℂ) + 1) +
        Complex.exp (a * (Real.pi : ℂ)) * (1 + ((N : ℂ) + 1) - a * (Real.pi : ℂ)) *
          Complex.expIntegralE (1 - ((N : ℂ) + 1)) (a * (Real.pi : ℂ)) := by
  set z : ℂ := a * (Real.pi : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hk0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hzpow : z ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hz
  rw [chebyDoubleSeries_nat_succ_eq_sum]
  have h_anti : ∀ m ∈ Finset.range (N + 2),
      (((N.factorial : ℂ) / ((N + 1 - m).factorial : ℂ)) / z ^ m) *
        (∑ p ∈ Finset.antidiagonal m, chebyshevDoubleProd 1 1 p.1 p.2) =
      ((N.factorial : ℂ) * ((m : ℂ) + 1)) /
        (((N + 1 - m).factorial : ℂ) * z ^ m) := by
    intro m _
    simp only [chebyshevDoubleProd_one_one, Finset.sum_const, Finset.Nat.card_antidiagonal,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl h_anti, ← Finset.sum_range_reflect]
  have hN2 : N + 2 - 1 = N + 1 := by omega
  simp only [hN2]
  have h_refl :
      ∑ j ∈ Finset.range (N + 2),
        ((N.factorial : ℂ) * (((N + 1 - j : ℕ) : ℂ) + 1)) /
          (((N + 1 - (N + 1 - j)).factorial : ℂ) * z ^ (N + 1 - j)) =
      ((N.factorial : ℂ) / z ^ (N + 1)) *
        ∑ j ∈ Finset.range (N + 2),
          (((N : ℂ) + 2 - (j : ℂ)) * z ^ j) / (j.factorial : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hle : j ≤ N + 1 := by omega
    have hsub1 : N + 1 - (N + 1 - j) = j := Nat.sub_sub_self hle
    have hcast : ((N + 1 - j : ℕ) : ℂ) + 1 = (N : ℂ) + 2 - (j : ℂ) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hpow_split : z ^ (N + 1) = z ^ (N + 1 - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hzm : z ^ (N + 1 - j) ≠ 0 := pow_ne_zero _ hz
    have hjfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hsub1, hcast, hpow_split]
    field_simp [hNfac, hzm, hjfac]
  rw [h_refl]
  rw [Complex.expIntegralE_apply,
    show (1 - ((N : ℂ) + 1)) - 1 = -((N : ℂ) + 1) by ring,
    show 1 - (1 - ((N : ℂ) + 1)) = (N : ℂ) + 1 by ring,
    Complex.incompleteGamma_nat_add_one N z]
  have hcpow : z ^ (-((N : ℂ) + 1)) = (z ^ (N + 1))⁻¹ := by
    rw [Complex.cpow_neg, ← Complex.cpow_natCast]
    push_cast
    rfl
  have hexp : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1k : 1 + ((N : ℂ) + 1) - z = (N : ℂ) + 2 - z := by ring
  rw [hcpow, h1k]
  have hrhs_rearr :
      1 + 1 / ((N : ℂ) + 1) +
        Complex.exp z * ((N : ℂ) + 2 - z) *
          ((z ^ (N + 1))⁻¹ * ((N.factorial : ℂ) * Complex.exp (-z) *
            ∑ j ∈ Finset.range (N + 1), z ^ j / (j.factorial : ℂ))) =
      1 + 1 / ((N : ℂ) + 1) +
        ((N.factorial : ℂ) / z ^ (N + 1)) * (Complex.exp z * Complex.exp (-z)) *
          (((N : ℂ) + 2 - z) * ∑ j ∈ Finset.range (N + 1), z ^ j / (j.factorial : ℂ)) := by
    ring
  rw [hrhs_rearr, hexp, mul_one, ← sum_range_succ_poly_identity N z]
  have hN1fac : ((N + 1).factorial : ℂ) = ((N : ℂ) + 1) * (N.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  rw [mul_sub]
  have htail :
      ((N.factorial : ℂ) / z ^ (N + 1)) *
        ((((N : ℂ) + 2) * z ^ (N + 1)) / ((N + 1).factorial : ℂ)) =
      1 + 1 / ((N : ℂ) + 1) := by
    rw [hN1fac]
    field_simp [hNfac, hzpow, hk0]
    ring
  rw [htail]
  ring

/-- Proposition 5.2 (`main.tex:374`) in explicit `tsum` form at `k = N + 1` (`N : ℕ`):
`∑' (n, p), 1 / ((a π)^(n + p) (N + 1)_{1 - n - p}) =
1 + 1 / (N + 1) + exp(a π) (1 + (N + 1) - a π) E_{-N}(a π)`. -/
theorem proposition_5_2_one_one_tsum (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (∑' p : ℕ × ℕ,
      1 / ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
        Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - ((p.1 + p.2 : ℕ) : ℤ)))) =
      1 + 1 / ((N : ℂ) + 1) +
        Complex.exp (a * (Real.pi : ℂ)) * (1 + ((N : ℂ) + 1) - a * (Real.pi : ℂ)) *
          Complex.expIntegralE (1 - ((N : ℂ) + 1)) (a * (Real.pi : ℂ)) := by
  have hsum :
      (∑' p : ℕ × ℕ,
        1 / ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - ((p.1 + p.2 : ℕ) : ℤ)))) =
      chebyDoubleSeries a ((N : ℂ) + 1) 1 1 := by
    rw [chebyDoubleSeries_def]
    refine tsum_congr fun p ↦ ?_
    rw [chebyDoubleSeriesTerm_def, chebyshevDoubleProd_one_one]
  rw [hsum, proposition_5_2_one_one N ha]

/-! ### Proposition 5.3: Trigonometric Product Closed Form (`eq:prod_cos`) -/

private def chebyClosedFormWithRoots (a k u v sa sb : ℂ) : ℂ :=
  let w1 : ℂ := u + Complex.I * sa
  let w2 : ℂ := u - Complex.I * sa
  let w3 : ℂ := v + Complex.I * sb
  let w4 : ℂ := v - Complex.I * sb
  let ap : ℂ := a * (Real.pi : ℂ)
  (1 / (4 * Complex.I * k * (k + 1) * ap ^ k * sa * (u - v) * sb)) *
    (Complex.exp (ap * w2) * sb * Complex.incompleteGamma (k + 2) (ap * w2) * w2 ^ (-k - 2)
      - Complex.exp (ap * w2) * (k + 1) * u * sb * Complex.incompleteGamma (k + 1) (ap * w2) *
          w2 ^ (-k - 1)
      - Complex.exp (ap * w2) * (k + 1) * v * sb * Complex.incompleteGamma (k + 1) (ap * w2) *
          w2 ^ (-k - 1)
      + Complex.exp (ap * w2) * k * (k + 1) * u * v * sb * Complex.incompleteGamma k (ap * w2) *
          w2 ^ (-k)
      - Complex.exp (ap * w1) * k * (k + 1) * u * w1 ^ (-k) * v * sb *
          Complex.incompleteGamma k (ap * w1)
      - Complex.exp (ap * w4) * k * (k + 1) * u * sa * v * w4 ^ (-k) *
          Complex.incompleteGamma k (ap * w4)
      + Complex.exp (ap * w3) * k * (k + 1) * u * sa * v * w3 ^ (-k) *
          Complex.incompleteGamma k (ap * w3)
      + Complex.exp (ap * w1) * (k + 1) * u * w1 ^ (-k - 1) * sb *
          Complex.incompleteGamma (k + 1) (ap * w1)
      + Complex.exp (ap * w1) * (k + 1) * w1 ^ (-k - 1) * v * sb *
          Complex.incompleteGamma (k + 1) (ap * w1)
      + Complex.exp (ap * w4) * (k + 1) * sa * v * w4 ^ (-k - 1) *
          Complex.incompleteGamma (k + 1) (ap * w4)
      + Complex.exp (ap * w4) * (k + 1) * u * sa * w4 ^ (-k - 1) *
          Complex.incompleteGamma (k + 1) (ap * w4)
      - Complex.exp (ap * w3) * (k + 1) * sa * v * w3 ^ (-k - 1) *
          Complex.incompleteGamma (k + 1) (ap * w3)
      - Complex.exp (ap * w3) * (k + 1) * u * sa * w3 ^ (-k - 1) *
          Complex.incompleteGamma (k + 1) (ap * w3)
      - Complex.exp (ap * w1) * w1 ^ (-k - 2) * sb * Complex.incompleteGamma (k + 2) (ap * w1)
      - Complex.exp (ap * w4) * sa * w4 ^ (-k - 2) * Complex.incompleteGamma (k + 2) (ap * w4)
      + Complex.exp (ap * w3) * sa * w3 ^ (-k - 2) * Complex.incompleteGamma (k + 2) (ap * w3))

private lemma chebyClosedForm_eq_withRoots (a k u v : ℂ) :
    chebyClosedForm a k u v =
      chebyClosedFormWithRoots a k u v
        ((1 - u ^ 2) ^ ((1 : ℂ) / 2)) ((1 - v ^ 2) ^ ((1 : ℂ) / 2)) := by
  rw [chebyClosedForm_def]
  rfl

private lemma chebyClosedFormWithRoots_neg_left (a k u v sa sb : ℂ) :
    chebyClosedFormWithRoots a k u v (-sa) sb = chebyClosedFormWithRoots a k u v sa sb := by
  dsimp only [chebyClosedFormWithRoots]
  have hw1 : u + Complex.I * -sa = u - Complex.I * sa := by ring
  have hw2 : u - Complex.I * -sa = u + Complex.I * sa := by ring
  have hden :
      (1 : ℂ) / (4 * Complex.I * k * (k + 1) * (a * (Real.pi : ℂ)) ^ k * (-sa) * (u - v) * sb) =
      -((1 : ℂ) /
        (4 * Complex.I * k * (k + 1) * (a * (Real.pi : ℂ)) ^ k * sa * (u - v) * sb)) := by
    rw [← div_neg]
    congr 1
    ring
  rw [hw1, hw2, hden]
  ring

private lemma chebyClosedFormWithRoots_neg_right (a k u v sa sb : ℂ) :
    chebyClosedFormWithRoots a k u v sa (-sb) = chebyClosedFormWithRoots a k u v sa sb := by
  dsimp only [chebyClosedFormWithRoots]
  have hw3 : v + Complex.I * -sb = v - Complex.I * sb := by ring
  have hw4 : v - Complex.I * -sb = v + Complex.I * sb := by ring
  have hden :
      (1 : ℂ) / (4 * Complex.I * k * (k + 1) * (a * (Real.pi : ℂ)) ^ k * sa * (u - v) * (-sb)) =
      -((1 : ℂ) /
        (4 * Complex.I * k * (k + 1) * (a * (Real.pi : ℂ)) ^ k * sa * (u - v) * sb)) := by
    rw [← div_neg]
    congr 1
    ring
  rw [hw3, hw4, hden]
  ring

private lemma cpow_half_sq_local (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma chebyClosedForm_cos_eq_withRoots (a k α β : ℂ) :
    chebyClosedForm a k (Complex.cos α) (Complex.cos β) =
      chebyClosedFormWithRoots a k (Complex.cos α) (Complex.cos β)
        (Complex.sin α) (Complex.sin β) := by
  rw [chebyClosedForm_eq_withRoots]
  set sa : ℂ := (1 - Complex.cos α ^ 2) ^ ((1 : ℂ) / 2)
  set sb : ℂ := (1 - Complex.cos β ^ 2) ^ ((1 : ℂ) / 2)
  have hsa_sq : sa ^ 2 = Complex.sin α ^ 2 := by
    linear_combination cpow_half_sq_local (1 - Complex.cos α ^ 2) - Complex.sin_sq_add_cos_sq α
  have hsb_sq : sb ^ 2 = Complex.sin β ^ 2 := by
    linear_combination cpow_half_sq_local (1 - Complex.cos β ^ 2) - Complex.sin_sq_add_cos_sq β
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsa_sq with hsa | hsa <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsb_sq with hsb | hsb <;>
    rw [hsa, hsb]
  · rw [chebyClosedFormWithRoots_neg_right]
  · rw [chebyClosedFormWithRoots_neg_left]
  · rw [chebyClosedFormWithRoots_neg_left, chebyClosedFormWithRoots_neg_right]

private lemma cos_add_I_sin_eq_exp (θ : ℂ) :
    Complex.cos θ + Complex.I * Complex.sin θ = Complex.exp (Complex.I * θ) := by
  rw [mul_comm Complex.I θ, Complex.exp_mul_I]
  ring

private lemma cos_sub_I_sin_eq_exp (θ : ℂ) :
    Complex.cos θ - Complex.I * Complex.sin θ = Complex.exp (-Complex.I * θ) := by
  have h : -Complex.I * θ = (-θ) * Complex.I := by ring
  rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_cpow_sub_one (z k : ℂ) :
    Complex.exp z ^ (-k - 1) = Complex.exp z ^ (-k) * Complex.exp (-z) := by
  rw [Complex.cpow_sub _ _ (Complex.exp_ne_zero z), Complex.cpow_one, div_eq_mul_inv,
    ← Complex.exp_neg]

private lemma exp_cpow_sub_two (z k : ℂ) :
    Complex.exp z ^ (-k - 2) = Complex.exp z ^ (-k) * Complex.exp (-2 * z) := by
  have hsub : -k - 2 = -k - (2 : ℂ) := by ring
  rw [hsub, Complex.cpow_sub _ _ (Complex.exp_ne_zero z), Complex.cpow_two, div_eq_mul_inv,
    ← inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Proposition 5.3 (`eq:prod_cos`, `main.tex:381-411`): equivalence of the 12-term trigonometric
closed form `prodCosClosedForm` and `chebyClosedForm` at `(cos α, cos β)`, independent of the
principal square-root branch of `(1 - cos^2 α)^(1/2)` and `(1 - cos^2 β)^(1/2)`. -/
theorem prodCosClosedForm_eq_chebyClosedForm {a k α β : ℂ}
    (ha : a ≠ 0) (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0)
    (hsinα : Complex.sin α ≠ 0) (hsinβ : Complex.sin β ≠ 0)
    (hcos : Complex.cos α ≠ Complex.cos β)
    (hβ_neg : (Complex.exp (Complex.I * β)) ^ (-k) = (Complex.exp (-Complex.I * β)) ^ k)
    (hβ_pos : (Complex.exp (-Complex.I * β)) ^ (-k) = (Complex.exp (Complex.I * β)) ^ k) :
    prodCosClosedForm a k α β = chebyClosedForm a k (Complex.cos α) (Complex.cos β) := by
  rw [chebyClosedForm_cos_eq_withRoots, prodCosClosedForm_def]
  dsimp only [chebyClosedFormWithRoots]
  rw [cos_add_I_sin_eq_exp α, cos_sub_I_sin_eq_exp α,
    cos_add_I_sin_eq_exp β, cos_sub_I_sin_eq_exp β]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hap : a * (Real.pi : ℂ) ≠ 0 := mul_ne_zero ha hpi
  have hapk : (a * (Real.pi : ℂ)) ^ k ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hap]
    exact Complex.exp_ne_zero _
  have hdiff : Complex.cos α - Complex.cos β ≠ 0 := sub_ne_zero.mpr hcos
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1k : 1 + k = k + 1 := add_comm 1 k
  have h2k : 2 + k = k + 2 := add_comm 2 k
  rw [h1k, h2k]
  have harg1 : a * Complex.exp (Complex.I * α) * (Real.pi : ℂ) =
      a * (Real.pi : ℂ) * Complex.exp (Complex.I * α) := by ring
  have harg2 : a * Complex.exp (-Complex.I * α) * (Real.pi : ℂ) =
      a * (Real.pi : ℂ) * Complex.exp (-Complex.I * α) := by ring
  have harg3 : a * Complex.exp (Complex.I * β) * (Real.pi : ℂ) =
      a * (Real.pi : ℂ) * Complex.exp (Complex.I * β) := by ring
  have harg4 : a * Complex.exp (-Complex.I * β) * (Real.pi : ℂ) =
      a * (Real.pi : ℂ) * Complex.exp (-Complex.I * β) := by ring
  rw [harg1, harg2, harg3, harg4]
  rw [Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * α)) (Complex.I * α),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * α)) (Complex.I * α),
    Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * β)) (Complex.I * β),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * β)) (Complex.I * β),
    Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * α)) (2 * Complex.I * α),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * α)) (2 * Complex.I * α),
    Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * β)) (2 * Complex.I * β),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * β)) (2 * Complex.I * β)]
  rw [exp_cpow_sub_one (Complex.I * α) k, exp_cpow_sub_one (-Complex.I * α) k,
    exp_cpow_sub_one (Complex.I * β) k, exp_cpow_sub_one (-Complex.I * β) k,
    exp_cpow_sub_two (Complex.I * α) k, exp_cpow_sub_two (-Complex.I * α) k,
    exp_cpow_sub_two (Complex.I * β) k, exp_cpow_sub_two (-Complex.I * β) k,
    hβ_neg, hβ_pos]
  have hneg_sign : ∀ θ : ℂ, -(-Complex.I * θ) = Complex.I * θ := fun θ ↦ by ring
  have hneg2_sign : ∀ θ : ℂ, -2 * (-Complex.I * θ) = 2 * Complex.I * θ := fun θ ↦ by ring
  have hpos2_sign : ∀ θ : ℂ, -2 * (Complex.I * θ) = -2 * Complex.I * θ := fun θ ↦ by ring
  have hdiv1 : ∀ z θ : ℂ, z / Complex.exp (Complex.I * θ) = z * Complex.exp (-Complex.I * θ) :=
    fun z θ ↦ by rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  have hdiv2 : ∀ z θ : ℂ,
      z / Complex.exp (2 * Complex.I * θ) = z * Complex.exp (-2 * Complex.I * θ) :=
    fun z θ ↦ by rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  simp only [hneg_sign, hneg2_sign, hpos2_sign, hdiv1, hdiv2]
  field_simp [hI, hk0, hk1, hapk, hsinα, hsinβ, hdiff]
  ring

private lemma cos_sq_ne_one_of_sin_ne_zero {θ : ℂ} (hsin : Complex.sin θ ≠ 0) :
    Complex.cos θ ^ 2 ≠ 1 := by
  intro hcos1
  apply hsin
  rw [← sq_eq_zero_iff]
  linear_combination Complex.sin_sq_add_cos_sq θ - hcos1

/-- Proposition 5.3 (`eq:prod_cos`, `main.tex:382-411`): at `k = N + 1` (`N : ℕ`),
`chebyDoubleSeries a (N + 1) (cos α) (cos β) = prodCosClosedForm a (N + 1) α β` with no branch-cut
hypotheses. -/
theorem proposition_5_3_prod_cos (N : ℕ) {a α β : ℂ}
    (ha : a ≠ 0) (hsinα : Complex.sin α ≠ 0) (hsinβ : Complex.sin β ≠ 0)
    (hcos : Complex.cos α ≠ Complex.cos β) :
    chebyDoubleSeries a ((N : ℂ) + 1) (Complex.cos α) (Complex.cos β) =
      prodCosClosedForm a ((N : ℂ) + 1) α β := by
  rw [theorem_5_1_chebyClosedForm N ha hcos
    (cos_sq_ne_one_of_sin_ne_zero hsinα) (cos_sq_ne_one_of_sin_ne_zero hsinβ)]
  have hk0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hk1 : ((N : ℂ) + 1) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
  have hcast : (N : ℂ) + 1 = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
  have hβ_neg :
      (Complex.exp (Complex.I * β)) ^ (-((N : ℂ) + 1)) =
        (Complex.exp (-Complex.I * β)) ^ ((N : ℂ) + 1) := by
    rw [hcast, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast, ← inv_pow,
      ← Complex.exp_neg]
    congr 2
    ring
  have hβ_pos :
      (Complex.exp (-Complex.I * β)) ^ (-((N : ℂ) + 1)) =
        (Complex.exp (Complex.I * β)) ^ ((N : ℂ) + 1) := by
    rw [hcast, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast, ← inv_pow,
      ← Complex.exp_neg]
    congr 2
    ring
  exact (prodCosClosedForm_eq_chebyClosedForm ha hk0 hk1 hsinα hsinβ hcos hβ_neg hβ_pos).symm

/-- Proposition 5.3 (`eq:prod_cos`, `main.tex:382-411`) in explicit `tsum` form at `k = N + 1`
(`N : ℕ`): `∑' (n, p), cos (n α) cos (p β) / ((a π)^(n + p) (N + 1)_{1 - n - p}) =
prodCosClosedForm a (N + 1) α β`. -/
theorem proposition_5_3_prod_cos_tsum (N : ℕ) {a α β : ℂ}
    (ha : a ≠ 0) (hsinα : Complex.sin α ≠ 0) (hsinβ : Complex.sin β ≠ 0)
    (hcos : Complex.cos α ≠ Complex.cos β) :
    (∑' p : ℕ × ℕ,
      (Complex.cos ((p.1 : ℂ) * α) * Complex.cos ((p.2 : ℂ) * β)) /
        ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - ((p.1 + p.2 : ℕ) : ℤ)))) =
      prodCosClosedForm a ((N : ℂ) + 1) α β := by
  have hsum :
      (∑' p : ℕ × ℕ,
        (Complex.cos ((p.1 : ℂ) * α) * Complex.cos ((p.2 : ℂ) * β)) /
          ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
            Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - ((p.1 + p.2 : ℕ) : ℤ)))) =
      chebyDoubleSeries a ((N : ℂ) + 1) (Complex.cos α) (Complex.cos β) := by
    rw [chebyDoubleSeries_def]
    refine tsum_congr fun p ↦ ?_
    rw [chebyDoubleSeriesTerm_def, chebyshevDoubleProd_cos]
  rw [hsum, proposition_5_3_prod_cos N ha hsinα hsinβ hcos]

/-! ### Example 5.5: The Golden Ratio -/

/-- Example 5.5 (`main.tex:437-448`, The Golden Ratio): exact double-series evaluation at
`α = √5`, `β = √5 / 2`, and `k = N + 1` (`N : ℕ`) for all nonzero `a : ℂ`. -/
theorem example_5_5_golden_ratio (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    chebyDoubleSeries a ((N : ℂ) + 1) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ) / 2) =
      1 / ((N : ℂ) + 1) + (1 / (4 * (Real.sqrt 5 : ℂ))) *
        ((4 + (Real.sqrt 5 : ℂ)) *
            Complex.exp ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
            Complex.expIntegralE (1 - ((N : ℂ) + 1))
              ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (-1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - ((N : ℂ) + 1))
                ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - ((N : ℂ) + 1))
                ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (-4 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - ((N : ℂ) + 1))
                ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))) := by
  have hsq5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)
  have hαβ : (Real.sqrt 5 : ℂ) ≠ (Real.sqrt 5 : ℂ) / 2 := by
    intro h
    apply hsq5
    linear_combination 2 * h
  rw [theorem_5_1_chebyClosedFormReduced N ha hαβ,
    example_5_5_golden_ratio_rhs_eq ha ((N : ℂ) + 1)]

/-- For `-π < β < π` and any `k : ℂ`, `(exp (I * β)) ^ (-k) = (exp (-I * β)) ^ k` and
`(exp (-I * β)) ^ (-k) = (exp (I * β)) ^ k` on the principal complex power branch. -/
theorem exp_mul_I_cpow_neg_of_mem_Ioo {β : ℝ} (hlo : -Real.pi < β) (hhi : β < Real.pi)
    (k : ℂ) :
    (Complex.exp (Complex.I * (β : ℂ))) ^ (-k) =
        (Complex.exp (-Complex.I * (β : ℂ))) ^ k ∧
      (Complex.exp (-Complex.I * (β : ℂ))) ^ (-k) =
        (Complex.exp (Complex.I * (β : ℂ))) ^ k := by
  have him1 : (Complex.I * (β : ℂ)).im = β := by simp [Complex.mul_im]
  have him2 : (-Complex.I * (β : ℂ)).im = -β := by simp [Complex.mul_im]
  have h1 : Complex.log (Complex.exp (Complex.I * (β : ℂ))) = Complex.I * (β : ℂ) :=
    Complex.log_exp (by linarith) (by linarith)
  have h2 : Complex.log (Complex.exp (-Complex.I * (β : ℂ))) = -Complex.I * (β : ℂ) :=
    Complex.log_exp (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), h1, h2]
    congr 1
    ring
  · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), h1, h2]
    congr 1
    ring

/-- Real-angle specialization of `prodCosClosedForm_eq_chebyClosedForm` for `-π < β < π` and
general `k : ℂ` (`k ≠ 0`, `k + 1 ≠ 0`), discharging the branch-cut hypotheses via
`exp_mul_I_cpow_neg_of_mem_Ioo`. -/
theorem prodCosClosedForm_eq_chebyClosedForm_of_real {a k : ℂ} {α β : ℝ} (ha : a ≠ 0)
    (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0) (hsinα : Real.sin α ≠ 0) (hsinβ : Real.sin β ≠ 0)
    (hcos : Real.cos α ≠ Real.cos β) (hlo : -Real.pi < β) (hhi : β < Real.pi) :
    prodCosClosedForm a k (α : ℂ) (β : ℂ) =
      chebyClosedForm a k (Complex.cos (α : ℂ)) (Complex.cos (β : ℂ)) := by
  have hsinαC : Complex.sin (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact_mod_cast hsinα
  have hsinβC : Complex.sin (β : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact_mod_cast hsinβ
  have hcosC : Complex.cos (α : ℂ) ≠ Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos]
    exact_mod_cast hcos
  obtain ⟨hβ_neg, hβ_pos⟩ := exp_mul_I_cpow_neg_of_mem_Ioo hlo hhi k
  exact prodCosClosedForm_eq_chebyClosedForm ha hk0 hk1 hsinαC hsinβC hcosC hβ_neg hβ_pos

/-- Non-vacuity witness for `prodCosClosedForm_eq_chebyClosedForm_of_real` at `a = 1`, `k = 1 / 2`,
`α = π / 2`, and `β = π / 4`. -/
theorem prodCosClosedForm_eq_chebyClosedForm_nonvacuous :
    prodCosClosedForm 1 (1 / 2 : ℂ) ((Real.pi / 2 : ℝ) : ℂ) ((Real.pi / 4 : ℝ) : ℂ) =
      chebyClosedForm 1 (1 / 2 : ℂ)
        (Complex.cos ((Real.pi / 2 : ℝ) : ℂ)) (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) := by
  refine prodCosClosedForm_eq_chebyClosedForm_of_real one_ne_zero (by norm_num) (by norm_num)
    (by norm_num [Real.sin_pi_div_two]) ?_ ?_
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · rw [Real.sin_pi_div_four]
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
  · rw [Real.cos_pi_div_two, Real.cos_pi_div_four]
    exact ne_of_lt (by positivity)

end Papers.arxiv_2210_15485

end

end
