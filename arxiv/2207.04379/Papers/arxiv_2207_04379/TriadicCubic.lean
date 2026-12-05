module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.TriadicCylinders

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Depressed Cubic Equations over $\mathbb{Q}_3$ ($p = 3$)

This module formalizes §2.3 Case $p = 3$ (Theorems 4 and 5: `\label{exstp3}` and
`\label{Nsolp3}`, lines 335–361 of `arXiv:2207.04379v1`) for $x^3 + a x = b$
($a, b \in \mathbb{Q}_3$, $a, b \neq 0$) under standard Lean axioms, giving the sharp repaired
classification across all valuation/congruence regimes and all four concrete counterexamples
`(6, 19)`, `(-1/3, -2/27)`, `(-1/3, 241/27)`, and `(-1/3, 29/27)` to printed `\cite{SM2015}`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §2.3, Theorem 4 (`\label{exstp3}`, lines 335–345): `exists_depressedCubic_three_iff`.
  - §2.3, Theorem 5 (`\label{Nsolp3}`, `\eqref{N2}`, lines 347–361): `natCard_depressedCubic_three`.

## Source formalization notes

- **§2.3 Theorems 4 and 5 (`\label{exstp3}` and `\label{Nsolp3}`, lines 335–361 of
  `arXiv:2207.04379v1`)**: in $|a|_3^3 < |b|_3^2, 3 \mid \mathrm{ord}_3 b, |a/3|_3^3 = |b|_3^2$,
  $(a^*, b^*) \in \mathbb{Z}_3^*[1 \mid 1, 1] \cup \mathbb{Z}_3^*[1 \mid 2, 1] \cup \Delta$ is
  neither sufficient nor necessary and need not yield $N_2 = 1$:
  `(6, 19) ∈ Δ₂₁` has `0` roots, `(-1/3, -2/27) ∈ Δ₁₁` has `2` roots, `(-1/3, 241/27) ∈ Δ₁₁` has
  `3` roots, and `(-1/3, 29/27) ∉ Δ` (with `u_a ∉ ℤ₃*[1]`) has `1` root.
-/

public section

namespace Papers.arxiv_2207_04379

section Helpers

private lemma padicInt_norm_three : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [← PadicInt.norm_coe, show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl, norm_three_val]

private lemma norm_padicInt_add_of_lt_one {u v : ℤ_[3]} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
    ‖u + v‖ = 1 := by
  have hadd := norm_add_eq_max_of_ne
    (show ‖(u : ℚ_[3])‖ ≠ ‖(v : ℚ_[3])‖ by rw [PadicInt.norm_coe, PadicInt.norm_coe]; linarith)
  rwa [← PadicInt.coe_add, PadicInt.norm_coe, PadicInt.norm_coe, PadicInt.norm_coe, hu,
    max_eq_left hv.le] at hadd

private lemma norm_padicInt_lt_one_iff_three_dvd (z : ℤ_[3]) : ‖z‖ < 1 ↔ (3 : ℤ_[3]) ∣ z := by
  rw [PadicInt.norm_lt_one_iff_dvd]; norm_num

private lemma norm_padicInt_le_inv_pow_iff {n : ℕ} (z : ℤ_[3]) :
    ‖z‖ ≤ ((3 : ℝ)⁻¹) ^ n ↔ (3 : ℤ_[3]) ^ n ∣ z := by
  have h3n : ‖(3 : ℤ_[3]) ^ n‖ = ((3 : ℝ)⁻¹) ^ n := by rw [norm_pow, padicInt_norm_three]
  refine ⟨fun h ↦ PadicInt.dvd_of_norm_le (h3n ▸ h), fun ⟨k, hk⟩ ↦ ?_⟩
  rw [hk, norm_mul, h3n]; exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one k)

private lemma norm_padicInt_le_inv_nine_iff_dvd (z : ℤ_[3]) :
    ‖z‖ ≤ (9 : ℝ)⁻¹ ↔ (9 : ℤ_[3]) ∣ z := by
  simpa [show ((3 : ℝ)⁻¹) ^ 2 = (9 : ℝ)⁻¹ by norm_num,
    show (3 : ℤ_[3]) ^ 2 = 9 by norm_num] using norm_padicInt_le_inv_pow_iff (n := 2) z

private lemma norm_padicInt_le_inv_twentySeven_iff_dvd (z : ℤ_[3]) :
    ‖z‖ ≤ (27 : ℝ)⁻¹ ↔ (27 : ℤ_[3]) ∣ z := by
  simpa [show ((3 : ℝ)⁻¹) ^ 3 = (27 : ℝ)⁻¹ by norm_num,
    show (3 : ℤ_[3]) ^ 3 = 27 by norm_num] using norm_padicInt_le_inv_pow_iff (n := 3) z

private lemma three_dvd_cube_sub_self (z : ℤ_[3]) : (3 : ℤ_[3]) ∣ z ^ 3 - z := by
  rcases padicInt_mod_three_cases z with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨9 * k ^ 3 - k, by rw [show z = 3 * k by linear_combination hk]; ring⟩
  · exact ⟨9 * k ^ 3 + 9 * k ^ 2 + 2 * k, by rw [eq_add_of_sub_eq' hk]; ring⟩
  · exact ⟨9 * k ^ 3 + 18 * k ^ 2 + 11 * k + 2, by rw [eq_add_of_sub_eq' hk]; ring⟩

private lemma canonicalDigit_zero_eq_one_or_two {x : ℚ_[3]} (hx : x ≠ 0) :
    canonicalDigit x 0 = 1 ∨ canonicalDigit x 0 = 2 := by
  have hlt := canonicalDigit_lt x 0; have hne := canonicalDigit_zero_ne_zero hx; omega

private lemma canonicalDigit_zero_eq_one_iff_dvd {x : ℚ_[3]} :
    canonicalDigit x 0 = 1 ↔ (3 : ℤ_[3]) ∣ unitPart x - 1 := by
  rw [canonicalDigit_def, ← three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 1 < 3)]; norm_num

private lemma canonicalDigit_zero_eq_two_iff_dvd {x : ℚ_[3]} :
    canonicalDigit x 0 = 2 ↔ (3 : ℤ_[3]) ∣ unitPart x - 2 := by
  rw [canonicalDigit_def, ← three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 2 < 3)]; norm_num

private lemma canonicalDigit_zero_eq_two_iff_dvd_add_one {x : ℚ_[3]} :
    canonicalDigit x 0 = 2 ↔ (3 : ℤ_[3]) ∣ unitPart x + 1 := by
  rw [canonicalDigit_zero_eq_two_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by linear_combination hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k - 1, by linear_combination hk⟩⟩

private lemma unitPart_three_zpow_mul {m : ℤ} {u : ℤ_[3]} (hu : IsUnit u) :
    unitPart ((3 : ℚ_[3]) ^ m * (u : ℚ_[3])) = u := by
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num,
    unitPart_zpow_mul (PadicInt.coe_ne_zero.mpr hu.ne_zero), unitPart_coe_of_isUnit hu]

private lemma valuation_div {x y : ℚ_[3]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hy), Padic.valuation_inv, sub_eq_add_neg]

private lemma valuation_three_zpow (k : ℤ) : ((3 : ℚ_[3]) ^ k).valuation = k := by
  have h := Padic.valuation_p_zpow_mul (p := 3) k (one_ne_zero : (1 : ℚ_[3]) ≠ 0)
  rw [mul_one, Padic.valuation_one, add_zero] at h; exact_mod_cast h

private lemma valuation_three_zpow_mul {m : ℤ} {u : ℤ_[3]} (hu : IsUnit u) :
    ((3 : ℚ_[3]) ^ m * (u : ℚ_[3])).valuation = m := by
  have hu0 : (u : ℚ_[3]) ≠ 0 := PadicInt.coe_ne_zero.mpr hu.ne_zero
  have hv0 : (u : ℚ_[3]).valuation = 0 := valuation_eq_zero_of_norm_eq_one hu0
    (by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.mp hu)
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.valuation_p_zpow_mul m hu0,
    hv0, add_zero]

private lemma valuation_add_eq_left_of_lt {x y : ℚ_[3]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.valuation < y.valuation) : (x + y).valuation = x.valuation := by
  have hlt : ‖y‖ < ‖x‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)]; omega
  have hxy : x + y ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
    exact norm_ne_zero_iff.mpr hx
  have hv := (norm_three_eq_zpow_iff hxy (k := -x.valuation)).mp (by
    rw [norm_add_eq_max_of_ne hlt.ne', max_eq_left hlt.le,
      Padic.norm_eq_zpow_neg_valuation hx, show ((3 : ℕ) : ℝ) = 3 by norm_num]); omega

private lemma norm_pow_three_zpow {x : ℚ_[3]} (hx : x ≠ 0) (n : ℕ) :
    ‖x‖ ^ n = (3 : ℝ) ^ (-(n : ℤ) * x.valuation) := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show ((3 : ℕ) : ℝ) = 3 by norm_num,
    ← zpow_natCast ((3 : ℝ) ^ (-x.valuation)) n, ← zpow_mul]; congr 1; ring

private lemma norm_sq_lt_cube_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖b‖ ^ 2 < ‖a‖ ^ 3 ↔ 3 * a.valuation < 2 * b.valuation := by
  rw [norm_pow_three_zpow ha 3, norm_pow_three_zpow hb 2, zpow_lt_zpow_iff_right₀ (by norm_num)]
  omega

private lemma norm_cube_eq_sq_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ^ 3 = ‖b‖ ^ 2 ↔ 3 * a.valuation = 2 * b.valuation := by
  rw [norm_pow_three_zpow ha 3, norm_pow_three_zpow hb 2,
    zpow_right_inj₀ (by norm_num) (by norm_num)]; omega

private lemma norm_cube_lt_sq_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ^ 3 < ‖b‖ ^ 2 ↔ 2 * b.valuation < 3 * a.valuation := by
  rw [norm_pow_three_zpow ha 3, norm_pow_three_zpow hb 2, zpow_lt_zpow_iff_right₀ (by norm_num)]
  omega

private lemma norm_div_three_cube_eq_sq_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ↔ 3 * (a.valuation - 1) = 2 * b.valuation := by
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  rw [norm_cube_eq_sq_iff (div_ne_zero ha h3) hb, valuation_div ha h3, valuation_three]

private lemma norm_div_three_cube_lt_sq_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a / 3‖ ^ 3 < ‖b‖ ^ 2 ↔ 2 * b.valuation < 3 * (a.valuation - 1) := by
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  rw [norm_cube_lt_sq_iff (div_ne_zero ha h3) hb, valuation_div ha h3, valuation_three]

private lemma ne_zero_of_cubic {a b x : ℚ_[3]} (hb : b ≠ 0) (hx : x ^ 3 + a * x = b) : x ≠ 0 := by
  rintro rfl; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hx; exact hb hx.symm

private lemma finite_depressedCubic_set (a : ℚ_[3]) {b : ℚ_[3]} (hb : b ≠ 0) :
    {x : ℚ_[3] | x ^ 3 + a * x = b}.Finite := by
  let P : Polynomial ℚ_[3] := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X - Polynomial.C b
  have hP : P ≠ 0 := fun h ↦ hb (by simpa [P] using congrArg (Polynomial.eval 0) h)
  exact (P.rootSet_finite ℚ_[3]).subset fun x hx ↦
    (Polynomial.mem_rootSet_of_ne hP).mpr (by simpa [P, sub_eq_zero] using hx)

private noncomputable def depressedCubicScaleEquiv (a b : ℚ_[3]) (k : ℤ) :
    {x : ℚ_[3] | x ^ 3 + a * x = b} ≃
      {y : ℚ_[3] | y ^ 3 + (a / (3 : ℚ_[3]) ^ (2 * k)) * y = b / (3 : ℚ_[3]) ^ (3 * k)} :=
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have h1 : ((3 : ℚ_[3]) ^ k) ^ 3 = (3 : ℚ_[3]) ^ (3 * k) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
  have h2 : (3 : ℚ_[3]) ^ (2 * k) * (3 : ℚ_[3]) ^ k = (3 : ℚ_[3]) ^ (3 * k) := by
    rw [← zpow_add₀ h3]; congr 1; omega
  { toFun := fun ⟨x0, hx⟩ ↦ ⟨x0 / (3 : ℚ_[3]) ^ k, by
      change (x0 / (3 : ℚ_[3]) ^ k) ^ 3 + a / (3 : ℚ_[3]) ^ (2 * k) * (x0 / (3 : ℚ_[3]) ^ k) =
        b / (3 : ℚ_[3]) ^ (3 * k)
      rw [div_pow, h1, div_mul_div_comm, h2, ← add_div, hx]⟩
    invFun := fun ⟨y0, hy⟩ ↦ ⟨(3 : ℚ_[3]) ^ k * y0, by
      have hy' : y0 ^ 3 + a / (3 : ℚ_[3]) ^ (2 * k) * y0 = b / (3 : ℚ_[3]) ^ (3 * k) := hy
      have hmul : a * ((3 : ℚ_[3]) ^ k * y0) =
          (3 : ℚ_[3]) ^ (3 * k) * (a / (3 : ℚ_[3]) ^ (2 * k) * y0) := by
        rw [← h2]; field_simp [zpow_ne_zero (2 * k) h3]
      change ((3 : ℚ_[3]) ^ k * y0) ^ 3 + a * ((3 : ℚ_[3]) ^ k * y0) = b
      rw [mul_pow, h1, hmul, ← mul_add, hy', mul_div_cancel₀ _ (zpow_ne_zero (3 * k) h3)]⟩
    left_inv x := Subtype.ext (mul_div_cancel₀ x.1 (zpow_ne_zero k h3))
    right_inv y := Subtype.ext (mul_div_cancel_left₀ y.1 (zpow_ne_zero k h3)) }

private noncomputable def depressedCubicScaleIntEquiv {a b : ℚ_[3]} {k : ℤ} {c u : ℤ_[3]}
    (hc : a / (3 : ℚ_[3]) ^ (2 * k) = (c : ℚ_[3]))
    (hu_eq : b / (3 : ℚ_[3]) ^ (3 * k) = (u : ℚ_[3])) (hu : IsUnit u) :
    {x : ℚ_[3] | x ^ 3 + a * x = b} ≃ {y : ℤ_[3] | y ^ 3 + c * y = u} :=
  (depressedCubicScaleEquiv a b k).trans
    { toFun := fun ⟨y, hy⟩ ↦
        have hy_q : y ^ 3 + (c : ℚ_[3]) * y = (u : ℚ_[3]) := by rwa [← hc, ← hu_eq]
        have hy_le : ‖y‖ ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hy_lt : ‖(c : ℚ_[3]) * y‖ < ‖y ^ 3‖ := by
            rw [norm_mul, norm_pow]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (PadicInt.norm_coe c ▸ PadicInt.norm_le_one c)).trans_lt
              (lt_self_pow₀ hgt (by omega))
          have hn := congrArg Norm.norm hy_q
          rw [norm_add_eq_max_of_ne hy_lt.ne', max_eq_left hy_lt.le, PadicInt.norm_coe,
            PadicInt.isUnit_iff.mp hu, norm_pow] at hn
          linarith [one_lt_pow₀ hgt three_ne_zero]
        ⟨Padic.lift y hy_le, PadicInt.ext <| by
          rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_lift]; exact hy_q⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(y : ℚ_[3]), by
        rw [hc, hu_eq]; have hcoe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hy
        rwa [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul] at hcoe⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by dsimp only; exact PadicInt.coe_lift _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (PadicInt.coe_eta _) }

private noncomputable def cubicPoly (c u : ℤ_[3]) : Polynomial ℤ_[3] :=
  Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X - Polynomial.C u

private lemma cubicPoly_aeval (c u z : ℤ_[3]) : (cubicPoly c u).aeval z = z ^ 3 + c * z - u := by
  simp [cubicPoly]

private lemma cubicPoly_deriv_aeval (c u z : ℤ_[3]) :
    (cubicPoly c u).derivative.aeval z = 3 * z ^ 2 + c := by
  dsimp only [cubicPoly]; rw [Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X, Polynomial.derivative_C]
  simp [Nat.cast_ofNat]

private lemma hensels_depressed_cubic_unique {c u y₀ : ℤ_[3]}
    (hP_lt : ‖y₀ ^ 3 + c * y₀ - u‖ < ‖3 * y₀ ^ 2 + c‖ ^ 2)
    (hnear : ∀ y : ℤ_[3], y ^ 3 + c * y = u → ‖y - y₀‖ < ‖3 * y₀ ^ 2 + c‖) :
    Nat.card {y : ℤ_[3] | y ^ 3 + c * y = u} = 1 := by
  classical
  have hlt : ‖(cubicPoly c u).aeval y₀‖ < ‖(cubicPoly c u).derivative.aeval y₀‖ ^ 2 := by
    rwa [cubicPoly_aeval, cubicPoly_deriv_aeval]
  obtain ⟨y₁, hy₁_root, -, -, hy₁_uniq⟩ := hensels_lemma hlt
  have hset : {y : ℤ_[3] | y ^ 3 + c * y = u} = {y₁} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ hy₁_uniq y (by rw [cubicPoly_aeval, hy, sub_self])
      (cubicPoly_deriv_aeval c u y₀ ▸ hnear y hy),
      fun h0 ↦ by rw [h0, ← sub_eq_zero, ← cubicPoly_aeval, hy₁_root]⟩
  rw [hset, Nat.card_unique]

private lemma hensels_unique_root_three_deriv {c u y₀ : ℤ_[3]}
    (hPd : ‖3 * y₀ ^ 2 + c‖ = (3 : ℝ)⁻¹) (hP0 : (27 : ℤ_[3]) ∣ y₀ ^ 3 + c * y₀ - u)
    (hnear : ∀ y : ℤ_[3], y ^ 3 + c * y = u → (9 : ℤ_[3]) ∣ y - y₀) :
    Nat.card {y : ℤ_[3] | y ^ 3 + c * y = u} = 1 := by
  refine hensels_depressed_cubic_unique (y₀ := y₀) ?_ (fun y hy ↦ ?_)
  · rw [hPd]; exact lt_of_le_of_lt ((norm_padicInt_le_inv_twentySeven_iff_dvd _).mpr hP0)
      (by norm_num)
  · rw [hPd]; exact lt_of_le_of_lt ((norm_padicInt_le_inv_nine_iff_dvd _).mpr (hnear y hy))
      (by norm_num)

private lemma hensels_unit_cubic_root (c r d : ℤ_[3]) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h0 : (3 : ℤ_[3]) ∣ d ^ 3 + c * d - r) :
    ∃ z : ℤ_[3], IsUnit z ∧ z ^ 3 + c * z = r ∧ (3 : ℤ_[3]) ∣ z - d ∧
      ∀ w : ℤ_[3], w ^ 3 + c * w = r → (3 : ℤ_[3]) ∣ w - d → w = z := by
  have hPd : ‖(cubicPoly c r).derivative.aeval d‖ = 1 := by
    rw [cubicPoly_deriv_aeval, add_comm]
    exact norm_padicInt_add_of_lt_one hc ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨d ^ 2, rfl⟩)
  obtain ⟨z, hz_root, hz_near, -, hz_uniq⟩ := hensels_lemma (show
    ‖(cubicPoly c r).aeval d‖ < ‖(cubicPoly c r).derivative.aeval d‖ ^ 2 by
      rw [cubicPoly_aeval, hPd, one_pow, norm_padicInt_lt_one_iff_three_dvd]; exact h0)
  have hz_mod : (3 : ℤ_[3]) ∣ z - d := by rwa [hPd, norm_padicInt_lt_one_iff_three_dvd] at hz_near
  have hz_u : IsUnit z := PadicInt.isUnit_iff.mpr <| by
    rw [show z = d + (z - d) by ring]
    exact norm_padicInt_add_of_lt_one hd ((norm_padicInt_lt_one_iff_three_dvd _).mpr hz_mod)
  refine ⟨z, hz_u, sub_eq_zero.mp (by rwa [← cubicPoly_aeval]), hz_mod, fun w hw hwd ↦
    hz_uniq w (by rw [cubicPoly_aeval, hw, sub_self]) ?_⟩
  rwa [hPd, norm_padicInt_lt_one_iff_three_dvd]

private lemma three_dvd_sub_of_cubic_three_mul (M : ℤ_[3]) {u d y : ℤ_[3]}
    (hy : y ^ 3 + 3 * M * y = u) (hud : (3 : ℤ_[3]) ∣ u - d) : (3 : ℤ_[3]) ∣ y - d := by
  obtain ⟨q₁, hq₁⟩ := three_dvd_cube_sub_self y; obtain ⟨q₂, hq₂⟩ := hud
  exact ⟨q₂ - q₁ - M * y, by linear_combination hq₂ - hq₁ + hy⟩

private lemma dvd_nine_sub_of_cubic_three_mul (M u d w₀ : ℤ_[3])
    (hud : (3 : ℤ_[3]) ∣ u - d)
    (ht : ∀ t : ℤ_[3], (d + 3 * t) ^ 3 + 3 * M * (d + 3 * t) = u → (3 : ℤ_[3]) ∣ t - w₀)
    {y : ℤ_[3]} (hy : y ^ 3 + 3 * M * y = u) : (9 : ℤ_[3]) ∣ y - (d + 3 * w₀) := by
  obtain ⟨t, hyt⟩ := three_dvd_sub_of_cubic_three_mul M hy hud
  obtain ⟨s, hs⟩ := ht t (by rw [← eq_add_of_sub_eq' hyt]; exact hy)
  exact ⟨s, by linear_combination hyt + 3 * hs⟩

end Helpers

section CriticalReduction

/-- For every $\alpha \in \mathbb{Z}_3$, $3 c^2 + 2 c + \alpha = 0$ has a unique root
$c \in \mathbb{Z}_3$. -/
theorem existsUnique_critical_root_triadic (α : ℤ_[3]) :
    ∃! c : ℤ_[3], 3 * c ^ 2 + 2 * c + α = 0 := by
  let P : Polynomial ℤ_[3] :=
    Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C α
  have hPeval (c : ℤ_[3]) : P.aeval c = 3 * c ^ 2 + 2 * c + α := by simp [P]
  have hPderiv (c : ℤ_[3]) : P.derivative.aeval c = 2 + 3 * (2 * c) := by
    dsimp only [P]; rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X, Polynomial.derivative_C]
    simp [Nat.cast_ofNat]; ring
  have h2_norm : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hderiv_norm : ‖P.derivative.aeval α‖ = 1 := by
    rw [hPderiv]; exact norm_padicInt_add_of_lt_one h2_norm
      ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨2 * α, rfl⟩)
  obtain ⟨c₀, hc₀_root, -, -, hc₀_uniq⟩ := hensels_lemma (show
    ‖P.aeval α‖ < ‖P.derivative.aeval α‖ ^ 2 by
      rw [hderiv_norm, one_pow, hPeval, norm_padicInt_lt_one_iff_three_dvd]
      exact ⟨α ^ 2 + α, by ring⟩)
  refine ⟨c₀, by dsimp only; rwa [← hPeval], fun c hc ↦ hc₀_uniq c (by rwa [hPeval]) ?_⟩
  rw [hderiv_norm, norm_padicInt_lt_one_iff_three_dvd]
  exact (PadicInt.isUnit_two (by decide : 3 ≠ 2)).dvd_mul_left.mp
    ⟨-(c ^ 2 + α), by linear_combination hc⟩

/-- The unique root $c \in \mathbb{Z}_3$ of $3 c^2 + 2 c + \alpha = 0$. -/
noncomputable def triadicCriticalParam (α : ℤ_[3]) : ℤ_[3] :=
  Classical.choose (existsUnique_critical_root_triadic α).exists

/-- Defining equation $3 c^2 + 2 c + \alpha = 0$ for `triadicCriticalParam α`. -/
theorem triadicCriticalParam_spec (α : ℤ_[3]) :
    3 * (triadicCriticalParam α) ^ 2 + 2 * triadicCriticalParam α + α = 0 :=
  Classical.choose_spec (existsUnique_critical_root_triadic α).exists

/-- Uniqueness characterization of `triadicCriticalParam`. -/
theorem triadicCriticalParam_eq_of_eq {α c : ℤ_[3]} (h : 3 * c ^ 2 + 2 * c + α = 0) :
    c = triadicCriticalParam α :=
  (existsUnique_critical_root_triadic α).unique h (triadicCriticalParam_spec α)

/-- Subcritical congruence condition for $x^3 + a x = b$ when $|a/3|_3^3 = |b|_3^2$:
$u_a \in \mathbb{Z}_3^*[2]$ and $27 \mid (s u_b - 3 u_a - 1)$ in $\mathbb{Z}_3$, where
$s = 1$ if $(u_b)_0 = 1$ and $s = -1$ if $(u_b)_0 = 2$. -/
def triadicSubcriticalCongruent (a b : ℚ_[3]) : Prop :=
  unitPart a ∈ triadicUnitCylinder [2] ∧
    ‖(if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
        3 * (unitPart a : ℚ_[3]) - 1‖ ≤ (27 : ℝ)⁻¹

/-- Definitional unfolding of `triadicSubcriticalCongruent`. -/
theorem triadicSubcriticalCongruent_def (a b : ℚ_[3]) :
    triadicSubcriticalCongruent a b ↔
      unitPart a ∈ triadicUnitCylinder [2] ∧
        ‖(if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
            3 * (unitPart a : ℚ_[3]) - 1‖ ≤ (27 : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem triadicSubcriticalCongruent_iff {a b : ℚ_[3]} :
    triadicSubcriticalCongruent a b ↔
      unitPart a ∈ triadicUnitCylinder [2] ∧
        ‖(if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
            3 * (unitPart a : ℚ_[3]) - 1‖ ≤ (27 : ℝ)⁻¹ := by rfl

/-- Reduced cubic RHS $R(a, b) = (K - c^3 - c^2 - \alpha c) / (3 c + 1)^3$ in
$|a/3|_3^3 = |b|_3^2$, $u_a \in \mathbb{Z}_3^*[2]$. -/
noncomputable def triadicSubcriticalReducedRHS (a b : ℚ_[3]) : ℚ_[3] :=
  @dite ℚ_[3] (‖((unitPart a : ℚ_[3]) + 1) / 3‖ ≤ 1) (Classical.propDecidable _)
    (fun hα ↦
      let α := Padic.lift (((unitPart a : ℚ_[3]) + 1) / 3) hα; let c := triadicCriticalParam α
      let K := ((if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
        3 * (unitPart a : ℚ_[3]) - 1) / 27
      (K - (c : ℚ_[3]) ^ 3 - (c : ℚ_[3]) ^ 2 - (α : ℚ_[3]) * (c : ℚ_[3])) /
        (3 * (c : ℚ_[3]) + 1) ^ 3)
    (fun _ ↦ 0)

/-- Definitional unfolding of `triadicSubcriticalReducedRHS`. -/
theorem triadicSubcriticalReducedRHS_def (a b : ℚ_[3]) :
    triadicSubcriticalReducedRHS a b =
      @dite ℚ_[3] (‖((unitPart a : ℚ_[3]) + 1) / 3‖ ≤ 1) (Classical.propDecidable _)
        (fun hα ↦
          let α := Padic.lift (((unitPart a : ℚ_[3]) + 1) / 3) hα; let c := triadicCriticalParam α
          let K := ((if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
            3 * (unitPart a : ℚ_[3]) - 1) / 27
          (K - (c : ℚ_[3]) ^ 3 - (c : ℚ_[3]) ^ 2 - (α : ℚ_[3]) * (c : ℚ_[3])) /
            (3 * (c : ℚ_[3]) + 1) ^ 3)
        (fun _ ↦ 0) := by rfl

/-- Explicit evaluation of `triadicSubcriticalReducedRHS a b` given explicit $\alpha, c$. -/
theorem triadicSubcriticalReducedRHS_eq {a b : ℚ_[3]} {α c : ℤ_[3]}
    (hα : (α : ℚ_[3]) = ((unitPart a : ℚ_[3]) + 1) / 3) (hc : 3 * c ^ 2 + 2 * c + α = 0) :
    triadicSubcriticalReducedRHS a b =
      (((if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
          3 * (unitPart a : ℚ_[3]) - 1) / 27 -
        (c : ℚ_[3]) ^ 3 - (c : ℚ_[3]) ^ 2 - (α : ℚ_[3]) * (c : ℚ_[3])) /
        (3 * (c : ℚ_[3]) + 1) ^ 3 := by
  have hle : ‖((unitPart a : ℚ_[3]) + 1) / 3‖ ≤ 1 := by
    rw [← hα, PadicInt.norm_coe]; exact PadicInt.norm_le_one α
  have hα_eq : Padic.lift (((unitPart a : ℚ_[3]) + 1) / 3) hle = α :=
    PadicInt.ext ((PadicInt.coe_lift hle).trans hα.symm)
  rw [triadicSubcriticalReducedRHS_def, dite_eq_left hle]; dsimp only
  rw [hα_eq, (triadicCriticalParam_eq_of_eq hc).symm]

end CriticalReduction

section Regimes

private lemma regime1_partA_val {a b x : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : 3 * a.valuation < 2 * b.valuation) (hx : x ^ 3 + a * x = b)
    (hvne : 2 * x.valuation ≠ a.valuation) : x.valuation = b.valuation - a.valuation := by
  have hx0 := ne_zero_of_cubic hb hx
  have hlt_x : a.valuation < 2 * x.valuation := by
    by_contra hle; push Not at hle
    have hlt2 := lt_of_le_of_ne hle hvne
    have hbv := valuation_add_eq_left_of_lt (pow_ne_zero 3 hx0) (mul_ne_zero ha hx0)
      (by rw [Padic.valuation_pow, Padic.valuation_mul ha hx0]; omega)
    rw [hx, Padic.valuation_pow] at hbv; omega
  have hbv := valuation_add_eq_left_of_lt (mul_ne_zero ha hx0) (pow_ne_zero 3 hx0)
    (by rw [Padic.valuation_mul ha hx0, Padic.valuation_pow]; omega)
  rw [add_comm, hx, Padic.valuation_mul ha hx0] at hbv; omega

private lemma regime1_partA_card {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖b‖ ^ 2 < ‖a‖ ^ 3) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation ≠ a.valuation} = 1 := by
  classical
  have hval := (norm_sq_lt_cube_iff ha hb).mp h; set c₃ : ℚ_[3] := b ^ 2 / a ^ 3
  have hc₃_lt1 : ‖c₃‖ < 1 := by
    rw [norm_div, norm_pow, norm_pow]; exact (div_lt_one (pow_pos (norm_pos_iff.mpr ha) 3)).mpr h
  let c₃_int : ℤ_[3] := Padic.lift c₃ hc₃_lt1.le
  set P : Polynomial ℤ_[3] := Polynomial.C c₃_int * Polynomial.X ^ 3 + Polynomial.X - 1
  have hPeval (z : ℤ_[3]) : P.aeval z = c₃_int * z ^ 3 + z - 1 := by simp [P]
  have hPderiv : P.derivative.aeval (1 : ℤ_[3]) = 1 + 3 * c₃_int := by
    dsimp only [P]; rw [Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_X, Polynomial.derivative_one]
    simp [Nat.cast_ofNat]; ring
  have hPd_norm : ‖P.derivative.aeval (1 : ℤ_[3])‖ = 1 := by
    rw [hPderiv]; exact norm_padicInt_add_of_lt_one norm_one
      ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨c₃_int, rfl⟩)
  obtain ⟨y₁, hy₁_root, hy₁_near, -, hy₁_uniq⟩ := hensels_lemma (show
    ‖P.aeval (1 : ℤ_[3])‖ < ‖P.derivative.aeval (1 : ℤ_[3])‖ ^ 2 by
      rw [hPeval, hPd_norm, one_pow]; simp only [one_pow, mul_one, add_sub_cancel_right]
      rwa [← PadicInt.norm_coe, PadicInt.coe_lift])
  have hy₁_norm : ‖(y₁ : ℚ_[3])‖ = 1 := by
    rw [PadicInt.norm_coe, show y₁ = 1 + (y₁ - 1) by ring]
    exact norm_padicInt_add_of_lt_one norm_one (hPd_norm ▸ hy₁_near)
  have hy₁_0 : (y₁ : ℚ_[3]) ≠ 0 := by rw [← norm_ne_zero_iff, hy₁_norm]; exact one_ne_zero
  have hy₁_val : (y₁ : ℚ_[3]).valuation = 0 := valuation_eq_zero_of_norm_eq_one hy₁_0 hy₁_norm
  have hy₁_q : c₃ * (y₁ : ℚ_[3]) ^ 3 + (y₁ : ℚ_[3]) - 1 = 0 := by
    have hr := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hy₁_root
    rwa [hPeval, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_one, PadicInt.coe_lift, PadicInt.coe_zero] at hr
  have hset : {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation ≠ a.valuation} =
      {b / a * (y₁ : ℚ_[3])} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hvne⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · have hx0 := ne_zero_of_cubic hb hx; have hxv := regime1_partA_val ha hb hval hx hvne
      have hy_le : ‖a * x / b‖ ≤ 1 := by
        rw [norm_div, norm_mul, Padic.norm_eq_zpow_neg_valuation ha,
          Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation hb,
          hxv, show ((3 : ℕ) : ℝ) = 3 by norm_num, ← zpow_add₀ (by norm_num),
          div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        rw [show -a.valuation + -(b.valuation - a.valuation) + - -b.valuation = 0 by ring,
          _root_.zpow_zero]
      have halg : c₃ * (a * x / b) ^ 3 + a * x / b - 1 = 0 := mul_left_cancel₀ hb <| by
        have hid : b * (c₃ * (a * x / b) ^ 3 + a * x / b - 1) = x ^ 3 + a * x - b := by
          dsimp only [c₃]; field_simp [ha, hb]
        rw [hid, hx, sub_self, mul_zero]
      have hy_eq : Padic.lift (a * x / b) hy_le = y₁ := by
        refine hy₁_uniq _ (PadicInt.ext ?_) ?_
        · rw [hPeval, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
            PadicInt.coe_one, PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_zero, halg]
        · rw [hPd_norm, ← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_one,
            PadicInt.coe_lift, show a * x / b - 1 = -(c₃ * (a * x / b) ^ 3) by
              linear_combination halg, norm_neg, norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) hy_le)).trans_lt hc₃_lt1
      have hy1_q : (y₁ : ℚ_[3]) = a * x / b := by rw [← hy_eq, PadicInt.coe_lift]
      rw [hy1_q]; field_simp
    · rw [h0]; refine ⟨?_, ?_⟩
      · have hcalc : b * (c₃ * (y₁ : ℚ_[3]) ^ 3 + (y₁ : ℚ_[3]) - 1) + b =
            (b / a * (y₁ : ℚ_[3])) ^ 3 + a * (b / a * (y₁ : ℚ_[3])) := by
          dsimp only [c₃]; field_simp [ha]; ring
        rw [← hcalc, hy₁_q, mul_zero, zero_add]
      · rw [Padic.valuation_mul (div_ne_zero hb ha) hy₁_0, valuation_div hb ha, hy₁_val, add_zero]
        omega
  rw [hset, Nat.card_unique]

private lemma regime1_partB_card {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖b‖ ^ 2 < ‖a‖ ^ 3) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation = a.valuation} =
      @ite ℕ (Even a.valuation ∧ canonicalDigit a 0 = 2) (Classical.propDecidable _) 2 0 := by
  classical
  have hval := (norm_sq_lt_cube_iff ha hb).mp h
  by_cases hev : Even a.valuation
  · obtain ⟨k, hk'⟩ := hev; have hk : a.valuation = 2 * k := by omega
    set r : ℚ_[3] := b / (3 : ℚ_[3]) ^ (3 * k); have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
    have h3k_ne : (3 : ℚ_[3]) ^ (3 * k) ≠ 0 := zpow_ne_zero (3 * k) h3
    have hr_lt1 : ‖r‖ < 1 := (norm_three_lt_zpow_iff (div_ne_zero hb h3k_ne) (k := 0)).mpr <| by
      rw [valuation_div hb h3k_ne, valuation_three_zpow]
      simpa using (by omega : 0 < b.valuation - 3 * k)
    let r_int : ℤ_[3] := Padic.lift r hr_lt1.le
    have hr_dvd : (3 : ℤ_[3]) ∣ r_int := (norm_padicInt_lt_one_iff_three_dvd r_int).mp
      (by rw [← PadicInt.norm_coe, PadicInt.coe_lift]; exact hr_lt1)
    have ha_eq : a / (3 : ℚ_[3]) ^ (2 * k) = (unitPart a : ℚ_[3]) := by
      have hfac := eq_zpow_valuation_mul_unitPart a; have h3n : ((3 : ℕ) : ℚ_[3]) = 3 := by norm_num
      rw [h3n, hk] at hfac; rw [div_eq_iff (zpow_ne_zero (2 * k) h3), mul_comm]; exact hfac
    have hequiv : {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation = a.valuation} ≃
        {z : ℤ_[3] | IsUnit z ∧ z ^ 3 + unitPart a * z = r_int} :=
      { toFun := fun ⟨x, hx, hxv⟩ ↦
          have hx0 := ne_zero_of_cubic hb hx
          have hz_n : ‖x / (3 : ℚ_[3]) ^ k‖ = 1 :=
            (norm_three_eq_zpow_iff (div_ne_zero hx0 (zpow_ne_zero k h3)) (k := 0)).mpr <| by
              rw [valuation_div hx0 (zpow_ne_zero k h3), valuation_three_zpow]
              simpa using (by omega)
          ⟨Padic.lift (x / (3 : ℚ_[3]) ^ k) hz_n.le,
            PadicInt.isUnit_iff.mpr (by rw [← PadicInt.norm_coe, PadicInt.coe_lift]; exact hz_n),
            PadicInt.ext <| by
              rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_lift,
                PadicInt.coe_lift, ← ha_eq]; exact ((depressedCubicScaleEquiv a b k) ⟨x, hx⟩).2⟩
        invFun := fun ⟨z, hz_u, hz_eq⟩ ↦ ⟨(3 : ℚ_[3]) ^ k * (z : ℚ_[3]), by
          have hz_q : (z : ℚ_[3]) ^ 3 + a / (3 : ℚ_[3]) ^ (2 * k) * (z : ℚ_[3]) = r := by
            have hcoe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hz_eq
            rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_lift] at hcoe
            rwa [ha_eq]
          exact ((depressedCubicScaleEquiv a b k).symm ⟨(z : ℚ_[3]), hz_q⟩).2,
          by rw [valuation_three_zpow_mul hz_u, hk]⟩
        left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext <| by
          dsimp only; rw [PadicInt.coe_lift, mul_div_cancel₀ x (zpow_ne_zero k h3)]
        right_inv := fun ⟨z, _, _⟩ ↦ Subtype.ext <| PadicInt.ext <| by
          dsimp only; rw [PadicInt.coe_lift, mul_div_cancel_left₀ (z : ℚ_[3]) (zpow_ne_zero k h3)] }
    rw [Nat.card_congr hequiv]
    by_cases hd2 : canonicalDigit a 0 = 2
    · rw [ite_eq_left ⟨⟨k, by omega⟩, hd2⟩]
      obtain ⟨q₁, hq₁⟩ := canonicalDigit_zero_eq_two_iff_dvd_add_one.mp hd2
      obtain ⟨q₂, hq₂⟩ := hr_dvd
      have h2_n : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
      obtain ⟨z₁, hz₁_u, hz₁_eq, hz₁_mod, hz₁_uniq⟩ := hensels_unit_cubic_root (unitPart a) r_int
        1 (norm_unitPart_of_ne_zero ha) norm_one ⟨q₁ - q₂, by linear_combination hq₁ - hq₂⟩
      obtain ⟨z₂, hz₂_u, hz₂_eq, hz₂_mod, hz₂_uniq⟩ := hensels_unit_cubic_root (unitPart a) r_int
        2 (norm_unitPart_of_ne_zero ha) h2_n ⟨2 + 2 * q₁ - q₂, by linear_combination 2 * hq₁ - hq₂⟩
      have hz_ne : z₁ ≠ z₂ := fun heq ↦ not_three_dvd_one <| by
        subst heq; obtain ⟨m₁, hm₁⟩ := hz₁_mod; obtain ⟨m₂, hm₂⟩ := hz₂_mod
        exact ⟨m₁ - m₂, by linear_combination hm₁ - hm₂⟩
      have hset : {z : ℤ_[3] | IsUnit z ∧ z ^ 3 + unitPart a * z = r_int} =
          (({z₁, z₂} : Finset ℤ_[3]) : Set ℤ_[3]) := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hzu, hzeq⟩ ↦ ?_, ?_⟩
        · rcases padicInt_mod_three_cases z with h0 | h1 | h2
          · exact absurd (PadicInt.isUnit_iff.mp hzu)
              ((norm_padicInt_lt_one_iff_three_dvd _).mpr h0).ne
          · exact Or.inl (hz₁_uniq z hzeq h1)
          · exact Or.inr (hz₂_uniq z hzeq h2)
        · rintro (rfl | rfl) <;> [exact ⟨hz₁_u, hz₁_eq⟩; exact ⟨hz₂_u, hz₂_eq⟩]
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hz_ne]
    · rw [ite_eq_right (fun h0 ↦ hd2 h0.2)]
      have hd1 : canonicalDigit a 0 = 1 := (canonicalDigit_zero_eq_one_or_two ha).resolve_right hd2
      obtain ⟨q₁, hq₁⟩ := canonicalDigit_zero_eq_one_iff_dvd.mp hd1; obtain ⟨q₂, hq₂⟩ := hr_dvd
      refine @Nat.card_of_isEmpty _ ⟨fun ⟨z, hzu, hzeq⟩ ↦ ?_⟩
      change z ^ 3 + unitPart a * z = r_int at hzeq
      have hdvd_sq : (3 : ℤ_[3]) ∣ z ^ 2 + 1 :=
        hzu.dvd_mul_left.mp ⟨q₂ - q₁ * z, by linear_combination hzeq + hq₂ - z * hq₁⟩
      rcases padicInt_mod_three_cases z with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · obtain ⟨m, hm⟩ := (show z = 3 * q by linear_combination hq) ▸ hdvd_sq
        exact not_three_dvd_one ⟨m - 3 * q ^ 2, by linear_combination hm⟩
      · obtain ⟨m, hm⟩ := eq_add_of_sub_eq' hq ▸ hdvd_sq
        exact not_three_dvd_two ⟨m - (2 * q + 3 * q ^ 2), by linear_combination hm⟩
      · obtain ⟨m, hm⟩ := eq_add_of_sub_eq' hq ▸ hdvd_sq
        exact not_three_dvd_two ⟨m - (1 + 4 * q + 3 * q ^ 2), by linear_combination hm⟩
  · rw [ite_eq_right (fun h0 ↦ hev h0.1)]
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨x, _, hxv⟩ ↦ hev ⟨x.valuation, by omega⟩⟩

/-- **Regime I** ($|b|_3^2 < |a|_3^3$): $x^3 + a x = b$ has $3$ roots if $2 \mid v_3(a)$ and
$a_0 = 2$, and $1$ root otherwise. -/
theorem natCard_depressedCubic_three_of_norm_sq_lt_cube {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖b‖ ^ 2 < ‖a‖ ^ 3) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ (Even a.valuation ∧ canonicalDigit a 0 = 2) (Classical.propDecidable _) 3 1 := by
  classical
  have hequiv : {x : ℚ_[3] | x ^ 3 + a * x = b} ≃
      {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation ≠ a.valuation} ⊕
        {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation = a.valuation} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hv : 2 * x.valuation = a.valuation then Sum.inr ⟨x, hx, hv⟩ else Sum.inl ⟨x, hx, hv⟩
      invFun := fun o ↦ match o with | Sum.inl ⟨x, hx, _⟩ => ⟨x, hx⟩ | Sum.inr ⟨x, hx, _⟩ => ⟨x, hx⟩
      left_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun o ↦ match o with
        | Sum.inl ⟨_, _, hv⟩ => by dsimp only; rw [dite_eq_right hv]
        | Sum.inr ⟨_, _, hv⟩ => by dsimp only; rw [dite_eq_left hv] }
  have : Finite {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation ≠ a.valuation} :=
    ((finite_depressedCubic_set a hb).subset (Set.sep_subset _ _)).to_subtype
  have : Finite {x : ℚ_[3] | x ^ 3 + a * x = b ∧ 2 * x.valuation = a.valuation} :=
    ((finite_depressedCubic_set a hb).subset (Set.sep_subset _ _)).to_subtype
  rw [Nat.card_congr hequiv, Nat.card_sum, regime1_partA_card ha hb h, regime1_partB_card ha hb h]
  split_ifs <;> rfl

/-- **Regime II** ($|a|_3^3 = |b|_3^2$): $x^3 + a x = b$ has $1$ root if $a_0 = 1$, and $0$ if
$a_0 = 2$. -/
theorem natCard_depressedCubic_three_of_norm_cube_eq_sq {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ ^ 3 = ‖b‖ ^ 2) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ (canonicalDigit a 0 = 1) (Classical.propDecidable _) 1 0 := by
  classical
  have hval := (norm_cube_eq_sq_iff ha hb).mp h; set k : ℤ := b.valuation - a.valuation
  have hak : a.valuation = 2 * k := by dsimp only [k]; omega
  have hbk : b.valuation = 3 * k := by dsimp only [k]; omega
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num;
  have h3n : ((3 : ℕ) : ℚ_[3]) = 3 := by norm_num
  have ha_eq : a / (3 : ℚ_[3]) ^ (2 * k) = (unitPart a : ℚ_[3]) := by
    have hfac := eq_zpow_valuation_mul_unitPart a
    rw [h3n, hak] at hfac; rw [div_eq_iff (zpow_ne_zero (2 * k) h3), mul_comm]; exact hfac
  have hb_eq : b / (3 : ℚ_[3]) ^ (3 * k) = (unitPart b : ℚ_[3]) := by
    have hfac := eq_zpow_valuation_mul_unitPart b
    rw [h3n, hbk] at hfac; rw [div_eq_iff (zpow_ne_zero (3 * k) h3), mul_comm]; exact hfac
  rw [Nat.card_congr (depressedCubicScaleIntEquiv ha_eq hb_eq (isUnit_unitPart_of_ne_zero hb))]
  by_cases hd1 : canonicalDigit a 0 = 1
  · rw [ite_eq_left hd1]
    have ha_dvd : (3 : ℤ_[3]) ∣ unitPart a - 1 := canonicalDigit_zero_eq_one_iff_dvd.mp hd1
    have hPd : ‖3 * (-unitPart b) ^ 2 + unitPart a‖ = 1 := by
      rw [add_comm]; exact norm_padicInt_add_of_lt_one (norm_unitPart_of_ne_zero ha)
        ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨(-unitPart b) ^ 2, rfl⟩)
    refine hensels_depressed_cubic_unique (y₀ := -unitPart b) ?_ ?_
    · rw [hPd, one_pow, norm_padicInt_lt_one_iff_three_dvd]
      obtain ⟨q₁, hq₁⟩ := three_dvd_cube_sub_self (unitPart b); obtain ⟨q₂, hq₂⟩ := ha_dvd
      exact ⟨-q₁ - q₂ * unitPart b - unitPart b, by linear_combination -hq₁ - unitPart b * hq₂⟩
    · intro y hy; rw [hPd, norm_padicInt_lt_one_iff_three_dvd]
      obtain ⟨q₁, hq₁⟩ := three_dvd_cube_sub_self y; obtain ⟨q₂, hq₂⟩ := ha_dvd
      exact ⟨y + q₁ + q₂ * y, by linear_combination -hy + hq₁ + y * hq₂⟩
  · rw [ite_eq_right hd1]
    have hd2 : canonicalDigit a 0 = 2 := (canonicalDigit_zero_eq_one_or_two ha).resolve_left hd1
    have ha_dvd := canonicalDigit_zero_eq_two_iff_dvd_add_one.mp hd2
    refine @Nat.card_of_isEmpty _ ⟨fun ⟨y, hy⟩ ↦ ?_⟩
    change y ^ 3 + unitPart a * y = unitPart b at hy
    obtain ⟨q₁, hq₁⟩ := three_dvd_cube_sub_self y; obtain ⟨q₂, hq₂⟩ := ha_dvd
    have hlt : ‖unitPart b‖ < 1 := (norm_padicInt_lt_one_iff_three_dvd _).mpr
      ⟨q₁ + q₂ * y, by linear_combination -hy + hq₁ + y * hq₂⟩
    exact absurd (PadicInt.isUnit_iff.mp (isUnit_unitPart_of_ne_zero hb)) hlt.ne

private lemma valuation_eq_of_norm_cube_lt_sq {a b x : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ ^ 3 < ‖b‖ ^ 2) (hx : x ^ 3 + a * x = b) :
    b.valuation = 3 * x.valuation ∧ 2 * x.valuation < a.valuation := by
  have hx0 := ne_zero_of_cubic hb hx; have hval := (norm_cube_lt_sq_iff ha hb).mp h
  have hlt : 2 * x.valuation < a.valuation := by
    by_contra hle; push Not at hle
    have hnonarch := (Padic.nonarchimedean (x ^ 3) (a * x)).trans_eq' (congrArg Norm.norm hx)
    rw [Padic.norm_eq_zpow_neg_valuation hb,
      Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 hx0),
      Padic.norm_eq_zpow_neg_valuation (mul_ne_zero ha hx0), Padic.valuation_pow,
      Padic.valuation_mul ha hx0, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hnonarch
    rcases le_max_iff.mp hnonarch with h1 | h2
    · have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h1; omega
    · have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h2; omega
  have hbv := valuation_add_eq_left_of_lt (pow_ne_zero 3 hx0) (mul_ne_zero ha hx0)
    (by rw [Padic.valuation_pow, Padic.valuation_mul ha hx0]; omega)
  rw [hx, Padic.valuation_pow] at hbv; exact ⟨hbv, hlt⟩

/-- **Regime III ($3 \nmid v_3(b)$)**: when $|a|_3^3 < |b|_3^2$ and $3 \nmid v_3(b)$,
$x^3 + a x = b$ has no solution in $\mathbb{Q}_3$. -/
theorem natCard_depressedCubic_three_of_norm_cube_lt_sq_of_not_dvd {a b : ℚ_[3]} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ‖a‖ ^ 3 < ‖b‖ ^ 2) (hndiv : ¬ (3 : ℤ) ∣ b.valuation) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦
    hndiv ⟨x.valuation, (valuation_eq_of_norm_cube_lt_sq ha hb h hx).1⟩⟩

private lemma scale_three_cube_eq_unitPart {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ ^ 3 < ‖b‖ ^ 2) {k : ℤ} (hbk : b.valuation = 3 * k) :
    let m : ℕ := (a.valuation - 2 * k).toNat
    1 ≤ m ∧ a.valuation = 2 * k + m ∧
      Nonempty ({x : ℚ_[3] | x ^ 3 + a * x = b} ≃
        {y : ℤ_[3] | y ^ 3 + 3 ^ m * unitPart a * y = unitPart b}) := by
  have hval := (norm_cube_lt_sq_iff ha hb).mp h
  have hm_pos : 1 ≤ (a.valuation - 2 * k).toNat := by omega
  have ham : a.valuation = 2 * k + ((a.valuation - 2 * k).toNat : ℤ) := by omega
  set m : ℕ := (a.valuation - 2 * k).toNat
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have h3n : ((3 : ℕ) : ℚ_[3]) = 3 := by norm_num
  have ha_eq : a / (3 : ℚ_[3]) ^ (2 * k) = ((3 ^ m * unitPart a : ℤ_[3]) : ℚ_[3]) := by
    have hfac := eq_zpow_valuation_mul_unitPart a; rw [h3n, ham, zpow_add₀ h3, zpow_natCast] at hfac
    rw [div_eq_iff (zpow_ne_zero (2 * k) h3), PadicInt.coe_mul, PadicInt.coe_pow,
      show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl]; linear_combination hfac
  have hb_eq : b / (3 : ℚ_[3]) ^ (3 * k) = (unitPart b : ℚ_[3]) := by
    have hfac := eq_zpow_valuation_mul_unitPart b
    rw [h3n, hbk] at hfac; rw [div_eq_iff (zpow_ne_zero (3 * k) h3), mul_comm]; exact hfac
  exact ⟨hm_pos, ham, ⟨depressedCubicScaleIntEquiv ha_eq hb_eq (isUnit_unitPart_of_ne_zero hb)⟩⟩

/-- **Regime III.ii** ($|a/3|_3^3 < |b|_3^2$): $x^3 + a x = b$ has $1$ root if $3 \mid v_3(b)$ and
$u_b \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$, and $0$ otherwise. -/
theorem natCard_depressedCubic_three_of_div_three_cube_lt_sq {a b : ℚ_[3]} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ‖a / 3‖ ^ 3 < ‖b‖ ^ 2) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ ((3 : ℤ) ∣ b.valuation ∧
          unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
        (Classical.propDecidable _) 1 0 := by
  classical
  have hlt_a3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := by
    have hnorm3 : ‖a‖ < ‖a / 3‖ := by
      rw [norm_div, norm_three_val, div_inv_eq_mul]; linarith [norm_pos_iff.mpr ha]
    exact (pow_lt_pow_left₀ hnorm3 (norm_nonneg _) three_ne_zero).trans h
  by_cases hdiv : (3 : ℤ) ∣ b.valuation
  · obtain ⟨k, hk⟩ := hdiv; have hvb : b.valuation = 3 * k := by omega
    have hlt_val := (norm_div_three_cube_lt_sq_iff ha hb).mp h
    obtain ⟨_, ham, ⟨hequiv⟩⟩ := scale_three_cube_eq_unitPart ha hb hlt_a3 hvb
    set m : ℕ := (a.valuation - 2 * k).toNat; have hm2 : 2 ≤ m := by dsimp only [m]; omega
    have h9_m : (3 : ℤ_[3]) ^ m = 9 * 3 ^ (m - 2) := by
      rw [show (9 : ℤ_[3]) = 3 ^ 2 by norm_num, ← pow_add, show 2 + (m - 2) = m by omega]
    have h3_m : (3 : ℤ_[3]) ^ m = 3 * 3 ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hub_u : IsUnit (unitPart b) := isUnit_unitPart_of_ne_zero hb
    have hroot_cyl : ∀ y : ℤ_[3], y ^ 3 + 3 ^ m * unitPart a * y = unitPart b →
        unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2] := by
      intro y hy
      rcases padicInt_mod_three_cases y with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [show y = 3 * t by linear_combination ht, h9_m] at hy
        exact absurd (PadicInt.isUnit_iff.mp hub_u) ((norm_padicInt_lt_one_iff_three_dvd _).mpr
          ⟨9 * t ^ 3 + 9 * 3 ^ (m - 2) * unitPart a * t, by linear_combination -hy⟩).ne
      · left; rw [mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)]
        rw [eq_add_of_sub_eq' ht, h9_m] at hy
        exact ⟨t + 3 * t ^ 2 + 3 * t ^ 3 + 3 ^ (m - 2) * unitPart a * (1 + 3 * t),
          by linear_combination -hy⟩
      · right; rw [mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)]
        rw [eq_add_of_sub_eq' ht, h9_m] at hy
        exact ⟨4 * t + 6 * t ^ 2 + 3 * t ^ 3 + 3 ^ (m - 2) * unitPart a * (2 + 3 * t),
          by linear_combination -hy⟩
    rw [Nat.card_congr hequiv]
    by_cases hcyl : unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]
    · rw [ite_eq_left ⟨⟨k, by omega⟩, hcyl⟩]
      have hPd : ∀ z : ℤ_[3], ‖z‖ = 1 →
          ‖3 * z ^ 2 + 3 ^ m * unitPart a‖ = (3 : ℝ)⁻¹ := fun z hz ↦ by
        rw [show 3 * z ^ 2 + 3 ^ m * unitPart a = 3 * (z ^ 2 + 3 ^ (m - 1) * unitPart a) by
          rw [h3_m]; ring, norm_mul, padicInt_norm_three,
          norm_padicInt_add_of_lt_one (by rw [norm_pow, hz, one_pow])
            ((norm_padicInt_lt_one_iff_three_dvd _).mpr
              (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)), mul_one]
      rcases hcyl with h10 | h22
      · obtain ⟨q, hq⟩ := (mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)).mp h10
        norm_num at hq; set w₀ : ℤ_[3] := q - 3 ^ (m - 2) * unitPart a
        refine hensels_unique_root_three_deriv (y₀ := 1 + 3 * w₀)
          (hPd _ (norm_padicInt_add_of_lt_one norm_one
            ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨w₀, rfl⟩)))
          ⟨w₀ ^ 2 + w₀ ^ 3 + 3 ^ (m - 2) * unitPart a * w₀, by
            rw [h9_m]; dsimp only [w₀]; linear_combination -hq⟩
          (fun y hy ↦ dvd_nine_sub_of_cubic_three_mul (3 ^ (m - 1) * unitPart a) (unitPart b) 1 w₀
            ⟨3 * q, by linear_combination hq⟩ (fun t ht ↦
              ⟨-(t ^ 2 + t ^ 3 + 3 ^ (m - 2) * unitPart a * t),
                mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) <| by
                  rw [← mul_assoc, ← h3_m, h9_m] at ht; dsimp only [w₀]
                  linear_combination ht + hq⟩)
            (by rw [← mul_assoc, ← h3_m]; exact hy))
      · obtain ⟨q, hq⟩ := (mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)).mp h22
        norm_num at hq; set w₀ : ℤ_[3] := q - 2 * 3 ^ (m - 2) * unitPart a
        refine hensels_unique_root_three_deriv (y₀ := 2 + 3 * w₀)
          (hPd _ (norm_padicInt_add_of_lt_one
            (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
            ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨w₀, rfl⟩)))
          ⟨w₀ + 2 * w₀ ^ 2 + w₀ ^ 3 + 3 ^ (m - 2) * unitPart a * w₀, by
            rw [h9_m]; dsimp only [w₀]; linear_combination -hq⟩
          (fun y hy ↦ dvd_nine_sub_of_cubic_three_mul (3 ^ (m - 1) * unitPart a) (unitPart b) 2 w₀
            ⟨2 + 3 * q, by linear_combination hq⟩ (fun t ht ↦
              ⟨-(t + 2 * t ^ 2 + t ^ 3 + 3 ^ (m - 2) * unitPart a * t),
                mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) <| by
                  rw [← mul_assoc, ← h3_m, h9_m] at ht; dsimp only [w₀]
                  linear_combination ht + hq⟩)
            (by rw [← mul_assoc, ← h3_m]; exact hy))
    · rw [ite_eq_right (fun h0 ↦ hcyl h0.2)]
      exact @Nat.card_of_isEmpty _ ⟨fun ⟨y, hy⟩ ↦ hcyl (hroot_cyl y hy)⟩
  · rw [ite_eq_right (fun h0 ↦ hdiv h0.1)]
    exact natCard_depressedCubic_three_of_norm_cube_lt_sq_of_not_dvd ha hb hlt_a3 hdiv

/-- **Regime III.i ($a_0 = 1$)**: when $|a/3|_3^3 = |b|_3^2$ and $a_0 = 1$, $x^3 + a x = b$ has
$1$ root if $u_b \in \mathbb{Z}_3^*[1, 1] \cup \mathbb{Z}_3^*[2, 1]$, and $0$ otherwise. -/
theorem natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_one {a b : ℚ_[3]} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ‖a / 3‖ ^ 3 = ‖b‖ ^ 2) (hd : canonicalDigit a 0 = 1) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 1] ∪ triadicUnitCylinder [2, 1])
        (Classical.propDecidable _) 1 0 := by
  classical
  have heq_val := (norm_div_three_cube_eq_sq_iff ha hb).mp h
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ b.valuation := ⟨(a.valuation - 1) / 2, by omega⟩
  have hvb : b.valuation = 3 * k := by omega
  have hlt_a3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := (norm_cube_lt_sq_iff ha hb).mpr (by omega)
  obtain ⟨_, ham, ⟨hequiv⟩⟩ := scale_three_cube_eq_unitPart ha hb hlt_a3 hvb
  have hm1 : (a.valuation - 2 * k).toNat = 1 := by omega
  rw [hm1, pow_one] at hequiv
  obtain ⟨α, hα⟩ := canonicalDigit_zero_eq_one_iff_dvd.mp hd
  have hua : unitPart a = 1 + 3 * α := eq_add_of_sub_eq' hα
  have hub_u : IsUnit (unitPart b) := isUnit_unitPart_of_ne_zero hb
  have hroot_cyl : ∀ y : ℤ_[3], y ^ 3 + 3 * unitPart a * y = unitPart b →
      unitPart b ∈ triadicUnitCylinder [1, 1] ∪ triadicUnitCylinder [2, 1] := by
    intro y hy
    rcases padicInt_mod_three_cases y with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show y = 3 * t by linear_combination ht] at hy
      exact absurd (PadicInt.isUnit_iff.mp hub_u) ((norm_padicInt_lt_one_iff_three_dvd _).mpr
        ⟨9 * t ^ 3 + 3 * unitPart a * t, by linear_combination -hy⟩).ne
    · left; rw [mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)]
      rw [eq_add_of_sub_eq' ht, hua] at hy
      exact ⟨2 * t + 3 * t ^ 2 + 3 * t ^ 3 + α + 3 * α * t, by linear_combination -hy⟩
    · right; rw [mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)]
      rw [eq_add_of_sub_eq' ht, hua] at hy
      exact ⟨1 + 5 * t + 6 * t ^ 2 + 3 * t ^ 3 + 2 * α + 3 * α * t, by linear_combination -hy⟩
  rw [Nat.card_congr hequiv]
  by_cases hcyl : unitPart b ∈ triadicUnitCylinder [1, 1] ∪ triadicUnitCylinder [2, 1]
  · rw [ite_eq_left hcyl]
    have h2_n : ‖(2 : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
    have hPd : ∀ y₀ : ℤ_[3], ‖y₀‖ = 1 → ‖3 * y₀ ^ 2 + 3 * unitPart a‖ = (3 : ℝ)⁻¹ := fun y₀ hy₀ ↦ by
      have hsq : (3 : ℤ_[3]) ∣ y₀ ^ 2 - 1 := by
        rcases padicInt_mod_three_cases y₀ with h0 | ⟨t, ht⟩ | ⟨t, ht⟩
        · exfalso; linarith [(norm_padicInt_lt_one_iff_three_dvd _).mpr h0]
        · exact ⟨2 * t + 3 * t ^ 2, by rw [eq_add_of_sub_eq' ht]; ring⟩
        · exact ⟨1 + 4 * t + 3 * t ^ 2, by rw [eq_add_of_sub_eq' ht]; ring⟩
      obtain ⟨s, hs⟩ := hsq
      have hsum : y₀ ^ 2 + unitPart a = 2 + 3 * (s + α) := by rw [hua]; linear_combination hs
      rw [show 3 * y₀ ^ 2 + 3 * unitPart a = 3 * (y₀ ^ 2 + unitPart a) by ring, norm_mul,
        padicInt_norm_three, hsum, norm_padicInt_add_of_lt_one h2_n
          ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨s + α, rfl⟩), mul_one]
    rcases hcyl with h11 | h21
    · obtain ⟨q, hq⟩ := (mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)).mp h11
      norm_num at hq; set w₀ : ℤ_[3] := α - q
      refine hensels_unique_root_three_deriv (y₀ := 1 + 3 * w₀) (hPd _ (norm_padicInt_add_of_lt_one
        norm_one ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨w₀, rfl⟩)))
        ⟨w₀ + w₀ ^ 2 + w₀ ^ 3 + α * w₀, by rw [hua]; dsimp only [w₀]; linear_combination -hq⟩
        (fun y hy ↦ dvd_nine_sub_of_cubic_three_mul (unitPart a) (unitPart b) 1 w₀
          ⟨1 + 3 * q, by linear_combination hq⟩ (fun t ht ↦
            (PadicInt.isUnit_two (by decide : 3 ≠ 2)).dvd_mul_left.mp
              ⟨q - α - t ^ 2 - t ^ 3 - α * t, mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) <|
                by rw [hua] at ht; dsimp only [w₀]; linear_combination ht + hq⟩) hy)
    · obtain ⟨q, hq⟩ := (mem_triadicUnitCylinder_two_iff hub_u (by decide) (by decide)).mp h21
      norm_num at hq; set w₀ : ℤ_[3] := 2 * α + 1 - q
      refine hensels_unique_root_three_deriv (y₀ := 2 + 3 * w₀) (hPd _ (norm_padicInt_add_of_lt_one
        h2_n ((norm_padicInt_lt_one_iff_three_dvd _).mpr ⟨w₀, rfl⟩)))
        ⟨4 * α + 2 - 2 * q + 2 * w₀ ^ 2 + w₀ ^ 3 + α * w₀, by
          rw [hua]; dsimp only [w₀]; linear_combination -hq⟩
        (fun y hy ↦ dvd_nine_sub_of_cubic_three_mul (unitPart a) (unitPart b) 2 w₀
          ⟨1 + 3 * q, by linear_combination hq⟩ (fun t ht ↦
            (PadicInt.isUnit_two (by decide : 3 ≠ 2)).dvd_mul_left.mp
              ⟨4 * t + 4 * t ^ 2 + 2 * t ^ 3 + 2 * α * t,
                mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) <| by
                  rw [hua] at ht; dsimp only [w₀]; linear_combination -2 * ht - 2 * hq⟩) hy)
  · rw [ite_eq_right hcyl]; exact @Nat.card_of_isEmpty _ ⟨fun ⟨y, hy⟩ ↦ hcyl (hroot_cyl y hy)⟩

/-- **Regime III.i ($a_0 = 2$)**: when $|a/3|_3^3 = |b|_3^2$ and $a_0 = 2$, the root count is
`triadicCubicIntegralCard (triadicSubcriticalReducedRHS a b)` if `triadicSubcriticalCongruent a b`,
and $0$ otherwise. -/
theorem natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_two {a b : ℚ_[3]} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ‖a / 3‖ ^ 3 = ‖b‖ ^ 2) (hd : canonicalDigit a 0 = 2) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ (triadicSubcriticalCongruent a b) (Classical.propDecidable _)
        (triadicCubicIntegralCard (triadicSubcriticalReducedRHS a b)) 0 := by
  classical
  have heq_val := (norm_div_three_cube_eq_sq_iff ha hb).mp h
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ b.valuation := ⟨(a.valuation - 1) / 2, by omega⟩
  have hvb : b.valuation = 3 * k := by omega
  have hlt_a3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := (norm_cube_lt_sq_iff ha hb).mpr (by omega)
  obtain ⟨_, ham, ⟨hequiv⟩⟩ := scale_three_cube_eq_unitPart ha hb hlt_a3 hvb
  have hm1 : (a.valuation - 2 * k).toNat = 1 := by omega
  rw [hm1, pow_one] at hequiv
  obtain ⟨α, hα⟩ := canonicalDigit_zero_eq_two_iff_dvd_add_one.mp hd
  have hua : unitPart a = -1 + 3 * α := by linear_combination hα
  have hcyl_a : unitPart a ∈ triadicUnitCylinder [2] :=
    (mem_triadicUnitCylinder_one_iff (isUnit_unitPart_of_ne_zero ha) (by decide : 2 < 3)).mpr
      (canonicalDigit_zero_eq_two_iff_dvd.mp hd)
  set sZ : ℤ_[3] := if canonicalDigit b 0 = 1 then 1 else -1
  have hsZ_sq : sZ ^ 2 = 1 := by dsimp only [sZ]; split_ifs <;> ring
  have hsZ_coe : (sZ : ℚ_[3]) = if canonicalDigit b 0 = 1 then 1 else -1 := by
    dsimp only [sZ]; split_ifs <;> simp
  have hsZ_dvd_ub : (3 : ℤ_[3]) ∣ unitPart b - sZ := by
    rcases canonicalDigit_zero_eq_one_or_two hb with hb1 | hb2
    · rw [show sZ = 1 from ite_eq_left hb1]; exact canonicalDigit_zero_eq_one_iff_dvd.mp hb1
    · rw [show sZ = -1 from ite_eq_right (by omega)]
      obtain ⟨q, hq⟩ := canonicalDigit_zero_eq_two_iff_dvd.mp hb2
      exact ⟨q + 1, by linear_combination hq⟩
  have hroot_sub_sZ : ∀ y : ℤ_[3], y ^ 3 + 3 * unitPart a * y = unitPart b →
      (3 : ℤ_[3]) ∣ sZ * y - 1 := by
    intro y hy; obtain ⟨q₀, hq₀⟩ := three_dvd_cube_sub_self y
    obtain ⟨q₂, hq₂⟩ := hsZ_dvd_ub
    exact ⟨sZ * (-q₀ - unitPart a * y + q₂), by
      linear_combination congrArg (sZ * ·) (by linear_combination hy - hq₀ + hq₂ :
        y - sZ = 3 * (-q₀ - unitPart a * y + q₂)) - sub_eq_zero.mpr hsZ_sq.symm⟩
  have hsub_alg : ∀ w : ℤ_[3],
      (sZ * (1 + 3 * w)) ^ 3 + 3 * unitPart a * (sZ * (1 + 3 * w)) = unitPart b ↔
        27 * (w ^ 3 + w ^ 2 + α * w) = sZ * unitPart b - 3 * unitPart a - 1 := by
    intro w; have hs4 : sZ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsZ_sq, one_pow]
    have hmul : sZ * ((sZ * (1 + 3 * w)) ^ 3 + 3 * unitPart a * (sZ * (1 + 3 * w)) - unitPart b) =
        27 * (w ^ 3 + w ^ 2 + α * w) - (sZ * unitPart b - 3 * unitPart a - 1) := by
      calc sZ * ((sZ * (1 + 3 * w)) ^ 3 + 3 * unitPart a * (sZ * (1 + 3 * w)) - unitPart b)
          = sZ ^ 4 * (1 + 3 * w) ^ 3 + 3 * unitPart a * sZ ^ 2 * (1 + 3 * w) -
              sZ * unitPart b := by ring
        _ = 27 * (w ^ 3 + w ^ 2 + α * w) - (sZ * unitPart b - 3 * unitPart a - 1) := by
              rw [hs4, hsZ_sq, hua]; ring
    have hs_u : IsUnit sZ := IsUnit.of_mul_eq_one _ (by rw [← sq, hsZ_sq])
    refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ sub_eq_zero.mp ?_⟩
    · have := congrArg (sZ * ·) (sub_eq_zero.mpr h); rwa [mul_zero, hmul] at this
    · exact (mul_eq_zero.mp (by rw [hmul, h, sub_self])).resolve_left hs_u.ne_zero
  rw [Nat.card_congr hequiv]
  by_cases hcong : triadicSubcriticalCongruent a b
  · rw [ite_eq_left hcong]
    obtain ⟨K, hK⟩ : (27 : ℤ_[3]) ∣ sZ * unitPart b - 3 * unitPart a - 1 := by
      rw [← norm_padicInt_le_inv_twentySeven_iff_dvd, ← PadicInt.norm_coe, PadicInt.coe_sub,
        PadicInt.coe_sub, PadicInt.coe_mul, hsZ_coe, PadicInt.coe_one]; exact hcong.2
    have hK_q : (K : ℚ_[3]) =
        ((if canonicalDigit b 0 = 1 then (1 : ℚ_[3]) else -1) * (unitPart b : ℚ_[3]) -
          3 * (unitPart a : ℚ_[3]) - 1) / 27 := by
      have hcoe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hK
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_one, hsZ_coe,
        show ((27 : ℤ_[3]) : ℚ_[3]) = 27 from rfl, show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl] at hcoe
      exact ((div_eq_iff (by norm_num : (27 : ℚ_[3]) ≠ 0)).mpr (by linear_combination hcoe)).symm
    set c : ℤ_[3] := triadicCriticalParam α
    have hc_spec : 3 * c ^ 2 + 2 * c + α = 0 := triadicCriticalParam_spec α
    have hu_unit : IsUnit (3 * c + 1) := by
      rw [add_comm]; exact PadicInt.isUnit_one_add_of_dvd ⟨c, rfl⟩
    obtain ⟨u_inv, hu_inv⟩ := hu_unit.exists_left_inv
    have hu_inv' : (3 * c + 1) * u_inv = 1 := mul_comm u_inv _ ▸ hu_inv
    set R : ℤ_[3] := u_inv ^ 3 * (K - c ^ 3 - c ^ 2 - α * c)
    have hα_q : (α : ℚ_[3]) = ((unitPart a : ℚ_[3]) + 1) / 3 := by
      have hcoe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hα
      simp only [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul,
        show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from rfl] at hcoe
      exact ((div_eq_iff (by norm_num : (3 : ℚ_[3]) ≠ 0)).mpr (by linear_combination hcoe)).symm
    have hR_q : (R : ℚ_[3]) = triadicSubcriticalReducedRHS a b := by
      rw [triadicSubcriticalReducedRHS_eq hα_q hc_spec, ← hK_q]
      dsimp only [R]; rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_sub,
        PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_mul]
      have hu_inv_q : (u_inv : ℚ_[3]) * (3 * (c : ℚ_[3]) + 1) = 1 := by
        have := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hu_inv
        rwa [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one] at this
      rw [eq_div_iff (pow_ne_zero 3 fun h0 ↦ one_ne_zero (by rw [← hu_inv_q, h0, mul_zero]))]
      have hcube : ((u_inv : ℚ_[3]) * (3 * (c : ℚ_[3]) + 1)) ^ 3 = 1 := by rw [hu_inv_q, one_pow]
      linear_combination ((K : ℚ_[3]) - (c : ℚ_[3]) ^ 3 - (c : ℚ_[3]) ^ 2 -
        (α : ℚ_[3]) * (c : ℚ_[3])) * hcube
    have hR_clear : (3 * c + 1) ^ 3 * R = K - c ^ 3 - c ^ 2 - α * c := by
      dsimp only [R]; rw [← mul_assoc, ← mul_pow, hu_inv', one_pow, one_mul]
    have hshift (w t : ℤ_[3]) (hwt : w = c + (3 * c + 1) * t) :
        w ^ 3 + w ^ 2 + α * w = K ↔ t ^ 2 * (t + 1) = R := by
      have hid : w ^ 3 + w ^ 2 + α * w - K = (3 * c + 1) ^ 3 * (t ^ 2 * (t + 1) - R) := by
        rw [hwt, mul_sub, hR_clear]; linear_combination (3 * c + 1) * t * hc_spec
      refine ⟨fun hw ↦ sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (hu_unit.pow 3).ne_zero),
        fun ht ↦ sub_eq_zero.mp ?_⟩
      · rw [← hid, hw, sub_self]
      · rw [hid, ht, sub_self, mul_zero]
    have hchoose (y : ℤ_[3]) (hy : y ^ 3 + 3 * unitPart a * y = unitPart b) :
        y = sZ * (1 + 3 * Classical.choose (hroot_sub_sZ y hy)) := by
      have := congrArg (sZ * ·) (eq_add_of_sub_eq' (Classical.choose_spec (hroot_sub_sZ y hy)))
      rwa [← mul_assoc, ← sq, hsZ_sq, one_mul] at this
    let e1 : {y : ℤ_[3] | y ^ 3 + 3 * unitPart a * y = unitPart b} ≃
        {w : ℤ_[3] | w ^ 3 + w ^ 2 + α * w = K} :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨Classical.choose (hroot_sub_sZ y hy),
          mul_left_cancel₀ (by norm_num : (27 : ℤ_[3]) ≠ 0)
            (((hsub_alg (Classical.choose (hroot_sub_sZ y hy))).mp
              (by rw [← hchoose y hy]; exact hy)).trans hK)⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨sZ * (1 + 3 * w),
          (hsub_alg w).mpr ((congrArg (27 * ·) hw).trans hK.symm)⟩
        left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by dsimp only; exact (hchoose y hy).symm)
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <|
          mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) <| by
            dsimp only; rw [← Classical.choose_spec
              (hroot_sub_sZ _ ((hsub_alg w).mpr ((congrArg (27 * ·) hw).trans hK.symm)))]
            calc sZ * (sZ * (1 + 3 * w)) - 1 = sZ ^ 2 * (1 + 3 * w) - 1 := by ring
              _ = 3 * w := by rw [hsZ_sq]; ring }
    let e2 : {w : ℤ_[3] | w ^ 3 + w ^ 2 + α * w = K} ≃ {t : ℤ_[3] | t ^ 2 * (t + 1) = R} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨u_inv * (w - c),
          (hshift w _ (by rw [← mul_assoc, hu_inv', one_mul]; ring)).mp hw⟩
        invFun := fun ⟨t, ht⟩ ↦ ⟨c + (3 * c + 1) * t, (hshift _ t rfl).mpr ht⟩
        left_inv := fun ⟨_, _⟩ ↦
          Subtype.ext (by dsimp only; rw [← mul_assoc, hu_inv', one_mul]; ring)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext
          (by dsimp only; rw [add_sub_cancel_left, ← mul_assoc, hu_inv, one_mul]) }
    rw [Nat.card_congr (e1.trans e2), natCard_sq_mul_add_one_eq, hR_q]
  · rw [ite_eq_right hcong]
    refine @Nat.card_of_isEmpty _ ⟨fun ⟨y, hy⟩ ↦ hcong ⟨hcyl_a, ?_⟩⟩
    obtain ⟨w, hw⟩ := hroot_sub_sZ y hy
    have hy_eq : y = sZ * (1 + 3 * w) := by
      have := congrArg (sZ * ·) (eq_add_of_sub_eq' hw)
      rwa [← mul_assoc, ← sq, hsZ_sq, one_mul] at this
    have hle := (norm_padicInt_le_inv_twentySeven_iff_dvd _).mpr
      ⟨w ^ 3 + w ^ 2 + α * w, ((hsub_alg w).mp (hy_eq ▸ hy)).symm⟩
    rwa [← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_sub, PadicInt.coe_mul, hsZ_coe,
      PadicInt.coe_one] at hle

end Regimes

section MainTheorems

/-- Exact number of roots $x \in \mathbb{Q}_3$ of the depressed cubic $x^3 + a x = b$
($a, b \neq 0$) across all $3$-adic valuation, cylinder, and congruence regimes. -/
theorem natCard_depressedCubic_three {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} =
      @ite ℕ (‖b‖ ^ 2 < ‖a‖ ^ 3) (Classical.propDecidable _)
        (@ite ℕ (Even a.valuation ∧ canonicalDigit a 0 = 2)
          (Classical.propDecidable _) 3 1)
        (@ite ℕ (‖a‖ ^ 3 = ‖b‖ ^ 2) (Classical.propDecidable _)
          (@ite ℕ (canonicalDigit a 0 = 1) (Classical.propDecidable _) 1 0)
          (@ite ℕ ((3 : ℤ) ∣ b.valuation) (Classical.propDecidable _)
            (@ite ℕ (‖a / 3‖ ^ 3 = ‖b‖ ^ 2) (Classical.propDecidable _)
              (@ite ℕ (canonicalDigit a 0 = 1) (Classical.propDecidable _)
                (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 1] ∪
                    triadicUnitCylinder [2, 1]) (Classical.propDecidable _) 1 0)
                (@ite ℕ (triadicSubcriticalCongruent a b) (Classical.propDecidable _)
                  (triadicCubicIntegralCard (triadicSubcriticalReducedRHS a b)) 0))
              (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 0] ∪
                  triadicUnitCylinder [2, 2]) (Classical.propDecidable _) 1 0))
            0)) := by
  classical
  by_cases h1 : ‖b‖ ^ 2 < ‖a‖ ^ 3
  · rw [ite_eq_left h1]; exact natCard_depressedCubic_three_of_norm_sq_lt_cube ha hb h1
  · rw [ite_eq_right h1]
    by_cases h2 : ‖a‖ ^ 3 = ‖b‖ ^ 2
    · rw [ite_eq_left h2]; exact natCard_depressedCubic_three_of_norm_cube_eq_sq ha hb h2
    · rw [ite_eq_right h2]; have h3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
      by_cases hdiv : (3 : ℤ) ∣ b.valuation
      · rw [ite_eq_left hdiv]
        by_cases heq3 : ‖a / 3‖ ^ 3 = ‖b‖ ^ 2
        · rw [ite_eq_left heq3]
          by_cases hd1 : canonicalDigit a 0 = 1
          · rw [ite_eq_left hd1]
            exact natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_one ha hb heq3 hd1
          · rw [ite_eq_right hd1]
            exact natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_two ha hb heq3
              ((canonicalDigit_zero_eq_one_or_two ha).resolve_left hd1)
        · rw [ite_eq_right heq3]; have hval3 := (norm_cube_lt_sq_iff ha hb).mp h3
          obtain ⟨k, hk⟩ := hdiv
          have hlt3 : ‖a / 3‖ ^ 3 < ‖b‖ ^ 2 := (norm_div_three_cube_lt_sq_iff ha hb).mpr <| by
            have hne3 : 3 * (a.valuation - 1) ≠ 2 * b.valuation :=
              fun he ↦ heq3 ((norm_div_three_cube_eq_sq_iff ha hb).mpr he)
            omega
          rw [natCard_depressedCubic_three_of_div_three_cube_lt_sq ha hb hlt3]
          by_cases hcyl : unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]
          · rw [ite_eq_left ⟨⟨k, hk⟩, hcyl⟩, ite_eq_left hcyl]
          · rw [ite_eq_right (fun h0 ↦ hcyl h0.2), ite_eq_right hcyl]
      · rw [ite_eq_right hdiv]
        exact natCard_depressedCubic_three_of_norm_cube_lt_sq_of_not_dvd ha hb h3 hdiv

/-- Unconditional necessary and sufficient criterion for solvability of the depressed cubic
$x^3 + a x = b$ ($a, b \neq 0$) in $\mathbb{Q}_3$. -/
theorem exists_depressedCubic_three_iff {a b : ℚ_[3]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x : ℚ_[3], x ^ 3 + a * x = b) ↔
      ‖b‖ ^ 2 < ‖a‖ ^ 3 ∨
        (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ canonicalDigit a 0 = 1) ∨
        (‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧
          ((‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ∧
              ((canonicalDigit a 0 = 1 ∧
                  unitPart b ∈ triadicUnitCylinder [1, 1] ∪ triadicUnitCylinder [2, 1]) ∨
               (canonicalDigit a 0 = 2 ∧ triadicSubcriticalCongruent a b ∧
                  triadicCubicIntegralSolvable (triadicSubcriticalReducedRHS a b)))) ∨
           (‖a / 3‖ ^ 3 < ‖b‖ ^ 2 ∧
              unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]))) := by
  classical
  have hfin : Finite {x : ℚ_[3] | x ^ 3 + a * x = b} := (finite_depressedCubic_set a hb).to_subtype
  have hne : (∃ x : ℚ_[3], x ^ 3 + a * x = b) ↔ Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} ≠ 0 :=
    ⟨fun ⟨x, hx⟩ h0 ↦ Nat.pos_iff_ne_zero.mp (Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, hfin⟩) h0,
     fun h0 ↦ by by_contra hemp; exact h0 (@Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hemp ⟨x, hx⟩⟩)⟩
  rw [hne, natCard_depressedCubic_three ha hb]
  split_ifs with h1 _ h2 hd1 hdiv heq3 hd1' hc1 hcong hc2
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨h2, hd1⟩), fun _ ↦ one_ne_zero⟩
  · refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
    rintro (h | ⟨-, h⟩ | ⟨h, -⟩) <;>
      [exact absurd h h1; exact absurd h hd1; exact absurd h (by linarith)]
  · have h3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    exact ⟨fun _ ↦ Or.inr (Or.inr ⟨h3, hdiv, Or.inl ⟨heq3, Or.inl ⟨hd1', hc1⟩⟩⟩),
      fun _ ↦ one_ne_zero⟩
  · refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨-, -, ⟨-, ⟨-, hc⟩ | ⟨hd2, -⟩⟩ | ⟨hlt, -⟩⟩) <;>
      [exact absurd h h1; exact absurd h h2; exact absurd hc hc1;
       exact absurd (hd1'.symm.trans hd2) (by decide); exact absurd hlt (by linarith)]
  · have h3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    have hd2 : canonicalDigit a 0 = 2 := (canonicalDigit_zero_eq_one_or_two ha).resolve_left hd1'
    rw [triadicCubicIntegralCard_ne_zero_iff]
    refine ⟨fun hs ↦ Or.inr (Or.inr ⟨h3, hdiv, Or.inl ⟨heq3, Or.inr ⟨hd2, hcong, hs⟩⟩⟩), ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨-, -, ⟨-, ⟨hd', -⟩ | ⟨-, -, hs⟩⟩ | ⟨hlt, -⟩⟩) <;>
      [exact absurd h h1; exact absurd h h2; exact absurd hd' hd1'; exact hs;
       exact absurd hlt (by linarith)]
  · refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨-, -, ⟨-, ⟨hd', -⟩ | ⟨-, hc', -⟩⟩ | ⟨hlt, -⟩⟩) <;>
      [exact absurd h h1; exact absurd h h2; exact absurd hd' hd1'; exact absurd hc' hcong;
       exact absurd hlt (by linarith)]
  · have h3 : ‖a‖ ^ 3 < ‖b‖ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    have hval3 := (norm_cube_lt_sq_iff ha hb).mp h3; obtain ⟨k, hk⟩ := hdiv
    have hlt_d3 : ‖a / 3‖ ^ 3 < ‖b‖ ^ 2 := (norm_div_three_cube_lt_sq_iff ha hb).mpr <| by
      have hne3 : 3 * (a.valuation - 1) ≠ 2 * b.valuation :=
        fun he ↦ heq3 ((norm_div_three_cube_eq_sq_iff ha hb).mpr he)
      omega
    exact ⟨fun _ ↦ Or.inr (Or.inr ⟨h3, ⟨k, hk⟩, Or.inr ⟨hlt_d3, hc2⟩⟩), fun _ ↦ one_ne_zero⟩
  · refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨-, -, ⟨heq, -⟩ | ⟨-, hc'⟩⟩) <;>
      [exact absurd h h1; exact absurd h h2; exact absurd heq heq3; exact absurd hc' hc2]
  · refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
    rintro (h | ⟨h, -⟩ | ⟨-, hdv, -⟩) <;>
      [exact absurd h h1; exact absurd h h2; exact absurd hdv hdiv]

end MainTheorems

section Counterexamples

private lemma counterexample_vals {a b : ℚ_[3]} (m n : ℤ) {ua ub : ℤ_[3]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hua : IsUnit ua) (hub : IsUnit ub)
    (hfa : a = (3 : ℚ_[3]) ^ m * (ua : ℚ_[3])) (hfb : b = (3 : ℚ_[3]) ^ n * (ub : ℚ_[3]))
    (hdiv : (3 : ℤ) ∣ n) (hm : 3 * (m - 1) = 2 * n) :
    unitPart a = ua ∧ unitPart b = ub ∧ ‖a‖ ^ 3 < ‖b‖ ^ 2 ∧
      (3 : ℤ) ∣ b.valuation ∧ ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 := by
  have hva : a.valuation = m := hfa ▸ valuation_three_zpow_mul hua
  have hvb : b.valuation = n := hfb ▸ valuation_three_zpow_mul hub
  exact ⟨hfa ▸ unitPart_three_zpow_mul hua, hfb ▸ unitPart_three_zpow_mul hub,
    (norm_cube_lt_sq_iff ha hb).mpr (by omega), hvb ▸ hdiv,
    (norm_div_three_cube_eq_sq_iff ha hb).mpr (by omega)⟩

private lemma mem_triadicDelta11_two_two {a b : ℤ_[3]}
    (ha : a ∈ triadicUnitCylinder [2, 2, 2]) (hb : b ∈ triadicUnitCylinder [1, 2, 2, 2]) :
    (a, b) ∈ triadicDelta11 := by
  rw [triadicDelta11_def, Set.mem_iUnion]
  exact ⟨2, Set.mem_iUnion.mpr ⟨by decide, Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr
    ⟨by decide, Set.mem_prod.mpr ⟨ha, hb⟩⟩⟩⟩⟩

private lemma neg_one_third_props :
    let a : ℚ_[3] := -1 / 3
    a ≠ 0 ∧ unitPart a = -1 ∧ canonicalDigit a 0 = 2 ∧
      unitPart a ∈ triadicUnitCylinder [2, 2, 2] := by
  set a : ℚ_[3] := -1 / 3; have hum1 : IsUnit (-1 : ℤ_[3]) := isUnit_one.neg
  have hupa : unitPart a = -1 := by
    rw [show a = (3 : ℚ_[3]) ^ (-1 : ℤ) * ((-1 : ℤ_[3]) : ℚ_[3]) by
      dsimp only [a]; rw [PadicInt.coe_neg, PadicInt.coe_one]; norm_num,
      unitPart_three_zpow_mul hum1]
  exact ⟨by norm_num, hupa, by rw [canonicalDigit_def, hupa, PadicInt.neg_one_digit],
    hupa ▸ (mem_triadicUnitCylinder_three_iff hum1 (by decide) (by decide) (by decide)).mpr
      ⟨-1, by norm_num⟩⟩

/-- **Counterexample 1**: $(a, b) = (6, 19) \in \Delta_{21} \subseteq \Delta$ fails
`triadicSubcriticalCongruent 6 19` and has $0$ roots in $\mathbb{Q}_3$. -/
theorem depressedCubic_three_six_nineteen_counterexample :
    let a : ℚ_[3] := 6; let b : ℚ_[3] := 19
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ∧
      (unitPart a, unitPart b) ∈ triadicDelta21 ∧ (unitPart a, unitPart b) ∈ triadicDelta ∧
      ¬ triadicSubcriticalCongruent a b ∧
      {x : ℚ_[3] | x ^ 3 + a * x = b} = ∅ ∧ Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 0 := by
  classical
  set a : ℚ_[3] := 6; set b : ℚ_[3] := 19; have ha : a ≠ 0 := by norm_num
  have hb : b ≠ 0 := by norm_num
  have hu2 : IsUnit ((2 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  have hu19 : IsUnit ((19 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨hupa, hupb, hlt, hdvd, heq3⟩ := counterexample_vals 1 0 ha hb hu2 hu19
    (by dsimp only [a]; rw [PadicInt.coe_natCast]; norm_num)
    (by dsimp only [b]; rw [PadicInt.coe_natCast]; norm_num) ⟨0, rfl⟩ (by norm_num)
  have hdelta21 : (unitPart a, unitPart b) ∈ triadicDelta21 := by
    rw [triadicDelta21_def, Set.mem_iUnion]
    refine ⟨0, Set.mem_iUnion.mpr ⟨by decide, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr
      ⟨by decide, ?_⟩⟩⟩⟩
    rw [hupa, hupb, Set.mem_prod, mem_triadicUnitCylinder_iff, mem_triadicUnitCylinder_iff]
    exact ⟨⟨hu2, fun k ↦ by fin_cases k <;> rw [natCast_digit_three] <;> decide⟩,
      ⟨hu19, fun k ↦ by fin_cases k <;> rw [natCast_digit_three] <;> decide⟩⟩
  have hdig_b : canonicalDigit b 0 = 1 := by
    rw [canonicalDigit_def, hupb, natCast_digit_three]; decide
  have hncong : ¬ triadicSubcriticalCongruent a b := by
    intro ⟨_, hnorm⟩; rw [hdig_b, ite_eq_left rfl, hupa, hupb] at hnorm
    have h12 : (1 : ℚ_[3]) * (((19 : ℕ) : ℤ_[3]) : ℚ_[3]) -
        3 * (((2 : ℕ) : ℤ_[3]) : ℚ_[3]) - 1 = ((12 : ℤ_[3]) : ℚ_[3]) := by
      simp only [PadicInt.coe_natCast, show ((12 : ℤ_[3]) : ℚ_[3]) = 12 from rfl]; norm_num
    rw [h12, PadicInt.norm_coe, norm_padicInt_le_inv_twentySeven_iff_dvd] at hnorm
    obtain ⟨q, hq⟩ := hnorm
    have h4 : (4 : ℤ_[3]) = 9 * q :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) (by linear_combination hq)
    exact not_three_dvd_one ⟨3 * q - 1, by linear_combination h4⟩
  have hda : canonicalDigit a 0 = 2 := by rw [canonicalDigit_def, hupa, natCast_digit_three]; decide
  have hcard : Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 0 := by
    rw [natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_two ha hb heq3 hda,
      ite_eq_right hncong]
  have hemp : {x : ℚ_[3] | x ^ 3 + a * x = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    by have : 0 < Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, (finite_depressedCubic_set a hb).to_subtype⟩; omega
  exact ⟨ha, hb, hlt, hdvd, heq3, hdelta21,
    mem_triadicDelta_iff.mpr (Or.inr (mem_triadicDelta2_iff.mpr (Or.inl hdelta21))),
    hncong, hemp, hcard⟩

/-- **Counterexample 2**: $(a, b) = (-1/3, -2/27) \in \Delta_{11} \subseteq \Delta$ has $2$
distinct roots $1/3, -2/3 \in \mathbb{Q}_3$. -/
theorem depressedCubic_three_neg_one_third_neg_two_twentySeventh_counterexample :
    let a : ℚ_[3] := -1 / 3; let b : ℚ_[3] := -2 / 27
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ∧
      (unitPart a, unitPart b) ∈ triadicDelta11 ∧ (unitPart a, unitPart b) ∈ triadicDelta ∧
      (1 / 3 : ℚ_[3]) ^ 3 + a * (1 / 3) = b ∧ (-2 / 3 : ℚ_[3]) ^ 3 + a * (-2 / 3) = b ∧
      (1 / 3 : ℚ_[3]) ≠ (-2 / 3 : ℚ_[3]) ∧ Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 2 := by
  classical
  set a : ℚ_[3] := -1 / 3; set b : ℚ_[3] := -2 / 27
  obtain ⟨ha, -, -, ha_cyl⟩ := neg_one_third_props
  have hb : b ≠ 0 := by norm_num;
  have hum1 : IsUnit (-1 : ℤ_[3]) := isUnit_one.neg
  have hum2 : IsUnit (-((2 : ℕ) : ℤ_[3])) := (PadicInt.isUnit_natCast_of_coprime (by decide)).neg
  obtain ⟨_, hupb, hlt, hdvd, heq3⟩ := counterexample_vals (-1) (-3) ha hb hum1 hum2
    (by rw [PadicInt.coe_neg, PadicInt.coe_one]; norm_num)
    (by dsimp only [b]; rw [PadicInt.coe_neg, PadicInt.coe_natCast]; norm_num)
    ⟨-1, rfl⟩ (by norm_num)
  have hdelta11 : (unitPart a, unitPart b) ∈ triadicDelta11 := mem_triadicDelta11_two_two ha_cyl
    (hupb ▸ (mem_triadicUnitCylinder_four_iff hum2 (by decide) (by decide) (by decide)
      (by decide)).mpr ⟨-1, by norm_num⟩)
  have hset : {x : ℚ_[3] | x ^ 3 + a * x = b} =
      (({1 / 3, -2 / 3} : Finset ℚ_[3]) : Set ℚ_[3]) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac : x ^ 3 + a * x - b = (x - 1 / 3) ^ 2 * (x + 2 / 3) := by dsimp only [a, b]; ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, sq_eq_zero_iff]
    exact ⟨fun h ↦ h.imp (fun h1 ↦ by linear_combination h1) (fun h2 ↦ by linear_combination h2),
      fun h ↦ h.imp (fun h1 ↦ by linear_combination h1) (fun h2 ↦ by linear_combination h2)⟩
  have hcard : Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 2 := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair (by norm_num)]
  exact ⟨ha, hb, hlt, hdvd, heq3, hdelta11,
    mem_triadicDelta_iff.mpr (Or.inl (mem_triadicDelta1_iff.mpr (Or.inl hdelta11))),
    by dsimp only [a, b]; norm_num, by dsimp only [a, b]; norm_num, by norm_num, hcard⟩

/-- **Counterexample 3**: $(a, b) = (-1/3, 241/27) \in \Delta_{11} \subseteq \Delta$ reduces to
$t^2(t + 1) = 9$ and has $3$ roots in $\mathbb{Q}_3$. -/
theorem depressedCubic_three_neg_one_third_twoFortyOne_twentySeventh_counterexample :
    let a : ℚ_[3] := -1 / 3; let b : ℚ_[3] := 241 / 27
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ∧
      (unitPart a, unitPart b) ∈ triadicDelta11 ∧ (unitPart a, unitPart b) ∈ triadicDelta ∧
      Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 3 := by
  classical
  set a : ℚ_[3] := -1 / 3; set b : ℚ_[3] := 241 / 27
  obtain ⟨ha, hupa, hda, ha_cyl⟩ := neg_one_third_props
  have hb : b ≠ 0 := by norm_num;
  have hum1 : IsUnit (-1 : ℤ_[3]) := isUnit_one.neg
  have hu241 : IsUnit ((241 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨_, hupb, hlt, hdvd, heq3⟩ := counterexample_vals (-1) (-3) ha hb hum1 hu241
    (by rw [PadicInt.coe_neg, PadicInt.coe_one]; norm_num)
    (by dsimp only [b]; rw [PadicInt.coe_natCast]; norm_num) ⟨-1, rfl⟩ (by norm_num)
  have hdelta11 : (unitPart a, unitPart b) ∈ triadicDelta11 := mem_triadicDelta11_two_two ha_cyl
    (hupb ▸ (mem_triadicUnitCylinder_four_iff hu241 (by decide) (by decide) (by decide)
      (by decide)).mpr ⟨2, by norm_num⟩)
  have hdb : canonicalDigit b 0 = 1 := by rw [canonicalDigit_def, hupb, natCast_digit_three]; decide
  have hcong : triadicSubcriticalCongruent a b := by
    refine ⟨hupa ▸ (mem_triadicUnitCylinder_one_iff hum1 (by decide : 2 < 3)).mpr ⟨-1, by norm_num⟩,
      ?_⟩
    rw [hdb, ite_eq_left rfl, hupa, hupb]
    have h243 : (1 : ℚ_[3]) * (((241 : ℕ) : ℤ_[3]) : ℚ_[3]) - 3 * ((-1 : ℤ_[3]) : ℚ_[3]) - 1 =
        (((27 : ℤ_[3]) * (9 : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) := by
      simp only [PadicInt.coe_natCast, PadicInt.coe_neg, PadicInt.coe_one, PadicInt.coe_mul,
        show ((27 : ℤ_[3]) : ℚ_[3]) = 27 from rfl,
        show ((9 : ℤ_[3]) : ℚ_[3]) = 9 from rfl]; norm_num
    rw [h243, PadicInt.norm_coe, norm_padicInt_le_inv_twentySeven_iff_dvd]; exact ⟨9, rfl⟩
  have hR : triadicSubcriticalReducedRHS a b = 9 := by
    rw [triadicSubcriticalReducedRHS_eq (α := 0) (c := 0)
        (by rw [hupa, PadicInt.coe_neg, PadicInt.coe_one]; norm_num) (by norm_num),
      hdb, ite_eq_left rfl, hupa, hupb, PadicInt.coe_natCast, PadicInt.coe_neg, PadicInt.coe_one]
    norm_num
  have hu1 : IsUnit ((1 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  have h9_eq : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ (2 : ℤ) * (((1 : ℕ) : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_natCast]; norm_num
  have hcard : Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 3 := by
    rw [natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_two ha hb heq3 hda,
      ite_eq_left hcong, hR, triadicCubicIntegralCard_def,
      ite_eq_right (by norm_num : (9 : ℚ_[3]) ≠ 0),
      ite_eq_right (by rw [h9_eq, valuation_three_zpow_mul hu1]; decide),
      ite_eq_left ⟨by rw [h9_eq, valuation_three_zpow_mul hu1]; exact ⟨1, rfl⟩,
        by rw [h9_eq, canonicalDigit_def, unitPart_three_zpow_mul hu1, natCast_digit_three]
           decide⟩]
  exact ⟨ha, hb, hlt, hdvd, heq3, hdelta11,
    mem_triadicDelta_iff.mpr (Or.inl (mem_triadicDelta1_iff.mpr (Or.inl hdelta11))), hcard⟩

/-- **Counterexample 4**: $(a, b) = (-1/3, 29/27)$ has $u_a \notin \mathbb{Z}_3^*[1]$ and
$(u_a, u_b) \notin \Delta$, yet has $1$ root in $\mathbb{Q}_3$. -/
theorem depressedCubic_three_neg_one_third_twentyNine_twentySeventh_counterexample :
    let a : ℚ_[3] := -1 / 3; let b : ℚ_[3] := 29 / 27
    a ≠ 0 ∧ b ≠ 0 ∧ ‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ ‖a / 3‖ ^ 3 = ‖b‖ ^ 2 ∧
      unitPart a ∉ triadicUnitCylinder [1] ∧ (unitPart a, unitPart b) ∉ triadicDelta ∧
      (∃ x : ℚ_[3], x ^ 3 + a * x = b) ∧ Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 1 := by
  classical
  set a : ℚ_[3] := -1 / 3; set b : ℚ_[3] := 29 / 27
  obtain ⟨ha, hupa, hda, -⟩ := neg_one_third_props
  have hb : b ≠ 0 := by norm_num;
  have hum1 : IsUnit (-1 : ℤ_[3]) := isUnit_one.neg
  have hu29 : IsUnit ((29 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨_, hupb, hlt, hdvd, heq3⟩ := counterexample_vals (-1) (-3) ha hb hum1 hu29
    (by rw [PadicInt.coe_neg, PadicInt.coe_one]; norm_num)
    (by dsimp only [b]; rw [PadicInt.coe_natCast]; norm_num) ⟨-1, rfl⟩ (by norm_num)
  have hnot_u1 : unitPart a ∉ triadicUnitCylinder [1] := by
    rw [mem_triadicUnitCylinder_iff]; intro ⟨_, h1⟩
    have h0 := h1 ⟨0, by decide⟩; rw [hupa, PadicInt.neg_one_digit] at h0; revert h0; decide
  have h29_d0 : ((29 : ℕ) : ℤ_[3]).digit 0 = 2 := by rw [natCast_digit_three]; decide
  have h29_d2 : ((29 : ℕ) : ℤ_[3]).digit 2 = 0 := by rw [natCast_digit_three]; decide
  have hnot_delta : (unitPart a, unitPart b) ∉ triadicDelta := by
    rw [mem_triadicDelta_iff, mem_triadicDelta1_iff, mem_triadicDelta2_iff,
      triadicDelta11_def, triadicDelta12_def, triadicDelta13_def,
      triadicDelta21_def, triadicDelta22_def, triadicDelta23_def]
    simp only [Set.mem_iUnion, Set.mem_prod, mem_triadicUnitCylinder_iff, Finset.mem_range]
    rintro ((⟨i, hi, j, hj, -, hbd⟩ | ⟨i, hi, j, hj, -, hbd⟩ | ⟨i, hi, j, hj, -, hbd⟩) |
      (⟨i, hi, j, hj, -, hbd⟩ | ⟨i, hi, j, hj, had, -⟩ | ⟨i, hi, j, hj, had, hbd⟩))
    · have h0 := hbd.2 ⟨0, Nat.zero_lt_succ _⟩; rw [hupb, h29_d0] at h0; simp at h0
    · have h0 := hbd.2 ⟨0, Nat.zero_lt_succ _⟩; rw [hupb, h29_d0] at h0; simp at h0
    · have h0 := hbd.2 ⟨0, Nat.zero_lt_succ _⟩; rw [hupb, h29_d0] at h0; simp at h0
    · have h0 := hbd.2 ⟨0, Nat.zero_lt_succ _⟩; rw [hupb, h29_d0] at h0; simp at h0
    · have h1 := had.2 ⟨1, by simp⟩; rw [hupa, PadicInt.neg_one_digit] at h1; simp at h1
    · have ha1 := had.2 ⟨1, by simp⟩; have hb2 := hbd.2 ⟨2, by simp⟩
      rw [hupa, PadicInt.neg_one_digit] at ha1; rw [hupb, h29_d2] at hb2; simp at ha1 hb2; omega
  have hdb : canonicalDigit b 0 = 2 := by rw [canonicalDigit_def, hupb, h29_d0]
  have hcong : triadicSubcriticalCongruent a b := by
    refine ⟨hupa ▸ (mem_triadicUnitCylinder_one_iff hum1 (by decide : 2 < 3)).mpr ⟨-1, by norm_num⟩,
      ?_⟩
    rw [hdb, ite_eq_right (by decide), hupa, hupb]
    have hm27 : (-1 : ℚ_[3]) * (((29 : ℕ) : ℤ_[3]) : ℚ_[3]) - 3 * ((-1 : ℤ_[3]) : ℚ_[3]) - 1 =
        ((-27 : ℤ_[3]) : ℚ_[3]) := by
      simp only [PadicInt.coe_natCast, PadicInt.coe_neg, PadicInt.coe_one,
        show ((-27 : ℤ_[3]) : ℚ_[3]) = -27 from rfl]; norm_num
    rw [hm27, PadicInt.norm_coe, norm_padicInt_le_inv_twentySeven_iff_dvd]; exact ⟨-1, by norm_num⟩
  have hR : triadicSubcriticalReducedRHS a b = -1 := by
    rw [triadicSubcriticalReducedRHS_eq (α := 0) (c := 0)
        (by rw [hupa, PadicInt.coe_neg, PadicInt.coe_one]; norm_num) (by norm_num),
      hdb, ite_eq_right (by decide), hupa, hupb, PadicInt.coe_natCast, PadicInt.coe_neg,
      PadicInt.coe_one]
    norm_num
  have hm1_eq : (-1 : ℚ_[3]) = (3 : ℚ_[3]) ^ (0 : ℤ) * ((-1 : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_neg, PadicInt.coe_one]; norm_num
  have hcard : Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 1 := by
    rw [natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_two ha hb heq3 hda,
      ite_eq_left hcong, hR, triadicCubicIntegralCard_def,
      ite_eq_right (by norm_num : (-1 : ℚ_[3]) ≠ 0),
      ite_eq_left (by rw [hm1_eq, valuation_three_zpow_mul hum1]),
      ite_eq_right (by
        rw [hm1_eq, canonicalDigit_def, unitPart_three_zpow_mul hum1, PadicInt.neg_one_digit]
        decide)]
  have hex : ∃ x : ℚ_[3], x ^ 3 + a * x = b := by
    by_contra hemp
    have h0 : Nat.card {x : ℚ_[3] | x ^ 3 + a * x = b} = 0 :=
      @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hemp ⟨x, hx⟩⟩; omega
  exact ⟨ha, hb, hlt, hdvd, heq3, hnot_u1, hnot_delta, hex, hcard⟩

end Counterexamples

end Papers.arxiv_2207_04379
