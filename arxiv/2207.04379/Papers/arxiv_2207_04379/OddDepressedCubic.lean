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

public import Papers.arxiv_2207_04379.OddCubicFiniteField

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Depressed Cubic Equations over $\mathbb{Q}_p$ for Odd Primes $p \ge 5$

This module formalizes §2.3 (Case $p > 3$, Theorems 1–2) of `arXiv:2207.04379v1` on the
solvability and exact root counts in $\mathbb{Q}_p$ ($p \ge 5$) of the depressed cubic
$x^3 + a x = b$ ($a, b \neq 0$), together with the degenerate cases ($a = 0$ or $b = 0$) and
the resulting general cubic solvability criterion `exists_cubic_odd_iff`.

## Main declarations

- `Papers.arxiv_2207_04379.norm_cube_lt_sq_iff_valuation`,
  `Papers.arxiv_2207_04379.norm_cube_eq_sq_iff_valuation`,
  `Papers.arxiv_2207_04379.norm_sq_lt_cube_iff_valuation`,
  `Papers.arxiv_2207_04379.finite_depressedCubic_set`.
- `Papers.arxiv_2207_04379.natCard_depressedCubic_odd` (Theorem 2).
- `Papers.arxiv_2207_04379.exists_depressedCubic_odd_iff` (Theorem 1).
- `Papers.arxiv_2207_04379.exists_depressedCubic_deg_iff`,
  `Papers.arxiv_2207_04379.exists_cubic_odd_iff`.
- `Papers.arxiv_2207_04379.natCard_depressedCubic_five_neg_two_div_twentySeven_witness`,
  `Papers.arxiv_2207_04379.depressedCubic_five_neg_one_third_three_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §2.3, lines 209–215: `exists_depressedCubic_deg_iff` and `exists_cubic_odd_iff` (general
    cubic solvability over $\mathbb{Q}_p$ via Tschirnhaus reduction to depressed form).
  - §2.3, Theorem 1 (`\label{cubeq}`, lines 226–232): `exists_depressedCubic_odd_iff`.
  - §2.3, Theorem 2 (`\label{Nsol}`, `\eqref{N}`, lines 235–254): `natCard_depressedCubic_odd`.

## Source formalization notes

- In §2.3 (line 224), the modulo-$p$ discriminant formula appears as $D_0 = -4 a_0^3 - 27 b_0^3$,
  whereas the classical depressed-cubic discriminant over $\mathbb{Z}/p\mathbb{Z}$ is
  $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \pmod p$ (`cubicUnitDiscMod`), witnessed directly for
  Theorems 1–2 over $\mathbb{Q}_5$ at $(a, b) = (-1/3, 3)$ by
  `depressedCubic_five_neg_one_third_three_counterexample`.
- In Theorem 2 (`\eqref{N}`, line 241), the degenerate discriminant locus
  $|a|_p^3 = |b|_p^2, D = 0$ is listed with root count $3$, whereas a depressed cubic with
  $D = 0$ and $b \neq 0$ has one double root and one simple root ($2$ distinct roots in
  $\mathbb{Q}_p$), witnessed over $\mathbb{Q}_5$ at $a = -1/3, b = -2/27$ by
  `natCard_depressedCubic_five_neg_two_div_twentySeven_witness`.
-/

public section

namespace Papers.arxiv_2207_04379

/-! ### Theorems 1 and 2: solvability and root counts for $x^3 + a x = b$ ($p \ge 5$) -/

section DepressedCubicOdd

/-- For nonzero $a, b \in \mathbb{Q}_p$, $|a|_p^3 < |b|_p^2$ holds if and only if
$2 v_p(b) < 3 v_p(a)$. -/
theorem norm_cube_lt_sq_iff_valuation {p : ℕ} [hp : Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ^ 3 < ‖b‖ ^ 2 ↔ 2 * b.valuation < 3 * a.valuation := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right₀ hp1]
  omega

/-- For nonzero $a, b \in \mathbb{Q}_p$, $|a|_p^3 = |b|_p^2$ holds if and only if
$3 v_p(a) = 2 v_p(b)$. -/
theorem norm_cube_eq_sq_iff_valuation {p : ℕ} [hp : Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ^ 3 = ‖b‖ ^ 2 ↔ 3 * a.valuation = 2 * b.valuation := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ hp0 hp1]
  omega

/-- For nonzero $a, b \in \mathbb{Q}_p$, $|b|_p^2 < |a|_p^3$ holds if and only if
$3 v_p(a) < 2 v_p(b)$. -/
theorem norm_sq_lt_cube_iff_valuation {p : ℕ} [hp : Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖b‖ ^ 2 < ‖a‖ ^ 3 ↔ 3 * a.valuation < 2 * b.valuation := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb, ← zpow_natCast,
    ← zpow_mul, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right₀ hp1]
  omega

private lemma natCard_depressedCubic_of_norm_sq_lt_cube {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : ‖b‖ ^ 2 < ‖a‖ ^ 3) :
    Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      @ite ℕ (Even a.valuation ∧ legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1)
        (Classical.propDecidable _) 3 1 := by
  obtain ⟨hp2, -, -, h3z, h2q, -, h2u, h3u⟩ := prime_five_le_props hp5
  have hval_lt : 3 * a.valuation < 2 * b.valuation :=
    (norm_sq_lt_cube_iff_valuation ha hb).mp hlt
  have hc_pos : 0 < (b ^ 2 / a ^ 3).valuation := by
    rw [valuation_div_eq (pow_ne_zero 2 hb) (pow_ne_zero 3 ha), Padic.valuation_pow b 2,
      Padic.valuation_pow a 3]
    omega
  have hc_norm : ‖b ^ 2 / a ^ 3‖ < 1 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    rw [Padic.norm_eq_zpow_neg_valuation (div_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 3 ha)),
      ← _root_.zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1]
    omega
  let c : ℤ_[p] := ⟨b ^ 2 / a ^ 3, hc_norm.le⟩
  set F : Polynomial ℤ_[p] := Polynomial.C c * Polynomial.X ^ 3 + Polynomial.X - 1
  have hF_eval (z : ℤ_[p]) : F.aeval z = c * z ^ 3 + z - 1 := by simp [F]
  have hF_deriv (z : ℤ_[p]) : F.derivative.aeval z = 3 * c * z ^ 2 + 1 := by
    simp [F]; ring
  have hc_lt1 : ‖c‖ < 1 := hc_norm
  have h3c_lt1 : ‖3 * c‖ < 1 := by
    rw [norm_mul]
    calc ‖(3 : ℤ_[p])‖ * ‖c‖ ≤ 1 * ‖c‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one 3) (norm_nonneg _)
      _ = ‖c‖ := one_mul _
      _ < 1 := hc_lt1
  have h3c_coe_lt1 : ‖((3 * c : ℤ_[p]) : ℚ_[p])‖ < 1 := h3c_lt1
  have hderiv_norm : ‖F.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [hF_deriv, one_pow, mul_one]
    change ‖((3 * c + 1 : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [PadicInt.coe_add, PadicInt.coe_one, add_comm,
      Padic.add_eq_max_of_ne (by rw [norm_one]; exact h3c_coe_lt1.ne'), norm_one,
      max_eq_left h3c_coe_lt1.le]
  have hlt_hensel : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hderiv_norm, one_pow, hF_eval, one_pow, mul_one, add_sub_cancel_right]
    exact hc_lt1
  obtain ⟨y₁, hy₁_eval, hy₁_dist, -⟩ := hensels_lemma hlt_hensel
  have hy₁_unit : IsUnit y₁ := by
    rw [PadicInt.isUnit_iff]
    have hlt_dist : ‖y₁ - 1‖ < 1 := by rwa [hderiv_norm] at hy₁_dist
    have hcoe_norm : ‖((y₁ : ℚ_[p]) - 1)‖ < 1 := by
      change ‖((y₁ - 1 : ℤ_[p]) : ℚ_[p])‖ < 1 at hlt_dist
      rwa [PadicInt.coe_sub, PadicInt.coe_one] at hlt_dist
    have h1_plus : (y₁ : ℚ_[p]) = 1 + ((y₁ : ℚ_[p]) - 1) := by ring
    change ‖(y₁ : ℚ_[p])‖ = 1
    rw [h1_plus, Padic.add_eq_max_of_ne (by rw [norm_one]; exact hcoe_norm.ne'), norm_one,
      max_eq_left hcoe_norm.le]
  have hy₁_qp : (b ^ 2 / a ^ 3) * (y₁ : ℚ_[p]) ^ 3 + (y₁ : ℚ_[p]) - 1 = 0 := by
    rw [hF_eval] at hy₁_eval
    have hcoe := congrArg PadicInt.Coe.ringHom hy₁_eval
    rw [map_sub, map_add, map_mul, map_pow, map_one, map_zero] at hcoe
    change (c : ℚ_[p]) * (y₁ : ℚ_[p]) ^ 3 + (y₁ : ℚ_[p]) - 1 = 0 at hcoe
    have hc_coe : (c : ℚ_[p]) = b ^ 2 / a ^ 3 := rfl
    rwa [hc_coe] at hcoe
  set x₁ : ℚ_[p] := (b / a) * (y₁ : ℚ_[p])
  have hx₁ : x₁ ^ 3 + a * x₁ = b := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ha)
    have hmul := congrArg (a ^ 2 * b * ·) hy₁_qp
    dsimp only [x₁]; field_simp at hmul ⊢; linear_combination hmul
  have hx₁_norm : ‖x₁‖ = ‖b / a‖ := by
    have hy₁_norm : ‖(y₁ : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hy₁_unit
    rw [norm_mul, hy₁_norm, mul_one]
  have h3_norm : ‖(3 : ℚ_[p])‖ = 1 := by
    rw [show ‖(3 : ℚ_[p])‖ = ‖(3 : ℤ_[p])‖ from rfl]; exact PadicInt.isUnit_iff.mp h3u
  have h4_norm : ‖(4 : ℚ_[p])‖ = 1 := by
    rw [show (4 : ℚ_[p]) = (2 : ℚ_[p]) ^ 2 by ring, norm_pow,
      show ‖(2 : ℚ_[p])‖ = ‖(2 : ℤ_[p])‖ from rfl, PadicInt.isUnit_iff.mp h2u, one_pow]
  have hdisc_ne : -4 * a ^ 3 - 27 * b ^ 2 ≠ 0 := by
    have hlt' : ‖27 * b ^ 2‖ < ‖-4 * a ^ 3‖ := by
      have h27_norm : ‖(27 : ℚ_[p])‖ = 1 := by
        rw [show (27 : ℚ_[p]) = (3 : ℚ_[p]) ^ 3 by ring, norm_pow, h3_norm, one_pow]
      rw [norm_mul, norm_mul, norm_neg, h4_norm, h27_norm, one_mul, one_mul, norm_pow, norm_pow]
      exact hlt
    intro h0
    have hnorm0 : ‖-4 * a ^ 3 - 27 * b ^ 2‖ = 0 := by rw [h0, norm_zero]
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rw [norm_neg]; exact hlt'.ne')] at hnorm0
    have hpos : 0 < max ‖-4 * a ^ 3‖ ‖-(27 * b ^ 2)‖ :=
      lt_max_of_lt_left (norm_pos_iff.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)))
    linarith
  have hratio_lt : ‖3 * x₁ ^ 2 / (4 * a)‖ < 1 := by
    rw [norm_div, norm_mul, norm_pow, hx₁_norm, norm_div, h3_norm, one_mul, norm_mul, h4_norm,
      one_mul, div_pow, div_div, show ‖a‖ ^ 2 * ‖a‖ = ‖a‖ ^ 3 by ring]
    exact (div_lt_one (by positivity)).mpr hlt
  let w₀ : ℤ_[p] := ⟨1 + 3 * x₁ ^ 2 / (4 * a),
    (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hratio_lt.le)⟩
  have hw₀_mod : PadicInt.toZMod w₀ = 1 := by
    have hdvd : (p : ℤ_[p]) ∣ w₀ - 1 := (PadicInt.norm_lt_one_iff_dvd _).mp (by
      have hcoe : ((w₀ - 1 : ℤ_[p]) : ℚ_[p]) = 3 * x₁ ^ 2 / (4 * a) := by
        rw [PadicInt.coe_sub, PadicInt.coe_one]
        change (1 + 3 * x₁ ^ 2 / (4 * a)) - 1 = _
        ring
      rwa [show ‖w₀ - 1‖ = ‖((w₀ - 1 : ℤ_[p]) : ℚ_[p])‖ from rfl, hcoe])
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hw₀_unit : IsUnit w₀ := by
    by_contra hnu
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd w₀).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu)
    rw [hw₀_mod] at h0; exact one_ne_zero h0
  have hw₀_sq : ∃ s : ℚ_[p], s ^ 2 = (w₀ : ℚ_[p]) := by
    refine (exists_sq_eq_iff (PadicInt.coe_ne_zero.mpr hw₀_unit.ne_zero)).mpr ?_
    rw [PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit hw₀_unit, Nat.cast_zero]
    refine ⟨Even.zero, fun _ ↦ ?_, fun h ↦ absurd h hp2⟩
    rw [natCast_canonicalDigit_zero, unitPart_coe_of_isUnit hw₀_unit, hw₀_mod]
    exact IsSquare.one
  have hsq_iff : (∃ w : ℚ_[p], w ^ 2 = -3 * x₁ ^ 2 - 4 * a) ↔
      Even a.valuation ∧ legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1 := by
    obtain ⟨s, hs⟩ := hw₀_sq
    have hs0 : s ≠ 0 :=
      fun h0 ↦ PadicInt.coe_ne_zero.mpr hw₀_unit.ne_zero (by rw [← hs, h0]; ring)
    have hΔ_eq : -3 * x₁ ^ 2 - 4 * a = (-a) * (2 * s) ^ 2 := by
      have hw₀_coe : (w₀ : ℚ_[p]) = 1 + 3 * x₁ ^ 2 / (4 * a) := rfl
      have h4a : (4 : ℚ_[p]) * a ≠ 0 := mul_ne_zero (by norm_num) ha
      calc -3 * x₁ ^ 2 - 4 * a = (-4 * a) * (1 + 3 * x₁ ^ 2 / (4 * a)) := by field_simp; ring
        _ = (-a) * (2 * s) ^ 2 := by rw [← hw₀_coe, ← hs]; ring
    have hsq_neg_a : (∃ w : ℚ_[p], w ^ 2 = -3 * x₁ ^ 2 - 4 * a) ↔ ∃ u : ℚ_[p], u ^ 2 = -a := by
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨w / (2 * s), ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u * (2 * s), ?_⟩⟩
      · rw [div_pow, hw, hΔ_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (mul_ne_zero h2q hs0))]
      · rw [mul_pow, hu, hΔ_eq]
    rw [hsq_neg_a, exists_sq_eq_iff_legendreSym hp2 (neg_ne_zero.mpr ha), valuation_neg_eq,
      legendreSym_neg_canonicalDigit]
  rw [natCard_depressedCubic_field_of_disc_ne_zero h2q hdisc_ne hx₁]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hsq_iff.mp h1) h2
  · exact absurd (hsq_iff.mpr h2) h1
  · rfl

private lemma natCard_depressedCubic_of_norm_cube_lt_sq {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : ‖a‖ ^ 3 < ‖b‖ ^ 2) :
    Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      @ite ℕ ((3 : ℤ) ∣ b.valuation ∧ p % 3 = 1 ∧
          (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / 3) = 1) (Classical.propDecidable _) 3
        (@ite ℕ ((3 : ℤ) ∣ b.valuation ∧ p % 3 = 2) (Classical.propDecidable _) 1 0) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval_lt : 2 * b.valuation < 3 * a.valuation :=
    (norm_cube_lt_sq_iff_valuation ha hb).mp hlt
  by_cases h3b : (3 : ℤ) ∣ b.valuation
  · obtain ⟨m, hm⟩ := h3b
    let ca : ℚ_[p] := (p : ℚ_[p]) ^ (-2 * m) * a
    have hca_ne : ca ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp0) ha
    have hca_val : 0 < ca.valuation := by
      dsimp only [ca]; rw [Padic.valuation_p_zpow_mul _ ha]; omega
    have hca_norm : ‖ca‖ < 1 := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      rw [Padic.norm_eq_zpow_neg_valuation hca_ne, ← _root_.zpow_zero (p : ℝ),
        zpow_lt_zpow_iff_right₀ hp1]; omega
    let caInt : ℤ_[p] := ⟨ca, hca_norm.le⟩
    have hca_mod : PadicInt.toZMod caInt = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd caInt).mpr ((PadicInt.norm_lt_one_iff_dvd caInt).mp hca_norm)
    let e : {y : ℚ_[p] // y ^ 3 + (caInt : ℚ_[p]) * y + ((-unitPart b : ℤ_[p]) : ℚ_[p]) = 0} ≃
        {x : ℚ_[p] // x ^ 3 + a * x = b} :=
      { toFun := fun ⟨y0, hy0⟩ ↦ ⟨(p : ℚ_[p]) ^ m * y0, by
          have hy' : y0 ^ 3 + (caInt : ℚ_[p]) * y0 - (unitPart b : ℚ_[p]) = 0 := by
            rw [PadicInt.coe_neg, ← sub_eq_add_neg] at hy0
            exact hy0
          have hy := congrArg ((p : ℚ_[p]) ^ (3 * m) * ·) hy'
          have hb_eq : (p : ℚ_[p]) ^ (3 * m) * (unitPart b : ℚ_[p]) = b := by
            rw [← hm, ← eq_zpow_valuation_mul_unitPart]
          have hp_3m : ((p : ℚ_[p]) ^ m) ^ 3 = (p : ℚ_[p]) ^ (3 * m) := by
            rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm, Nat.cast_ofNat]
          have hp_m : (p : ℚ_[p]) ^ (3 * m) * ((caInt : ℚ_[p]) * y0) =
              a * ((p : ℚ_[p]) ^ m * y0) := by
            have hca_coe : (caInt : ℚ_[p]) = (p : ℚ_[p]) ^ (-2 * m) * a := rfl
            rw [hca_coe]
            calc (p : ℚ_[p]) ^ (3 * m) * ((p : ℚ_[p]) ^ (-2 * m) * a * y0)
                = ((p : ℚ_[p]) ^ (3 * m) * (p : ℚ_[p]) ^ (-2 * m)) * (a * y0) := by ring
              _ = (p : ℚ_[p]) ^ m * (a * y0) := by
                    rw [← zpow_add₀ hp0, show 3 * m + -2 * m = m by omega]
              _ = a * ((p : ℚ_[p]) ^ m * y0) := by ring
          rw [mul_sub, mul_add, mul_zero, hb_eq, hp_m, sub_eq_zero] at hy
          rw [mul_pow, hp_3m]
          exact hy⟩
        invFun := fun ⟨x0, hx0⟩ ↦ ⟨(p : ℚ_[p]) ^ (-m) * x0, by
          have hb_eq : (p : ℚ_[p]) ^ (-3 * m) * b = (unitPart b : ℚ_[p]) := by
            conv_lhs => rw [eq_zpow_valuation_mul_unitPart b, hm]
            rw [← mul_assoc, ← zpow_add₀ hp0, show -3 * m + 3 * m = 0 by omega,
              _root_.zpow_zero, one_mul]
          have hp_neg3m : ((p : ℚ_[p]) ^ (-m)) ^ 3 = (p : ℚ_[p]) ^ (-3 * m) := by
            rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm]; congr 1; omega
          have hp_negm : (caInt : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * x0) =
              (p : ℚ_[p]) ^ (-3 * m) * (a * x0) := by
            have hca_coe : (caInt : ℚ_[p]) = (p : ℚ_[p]) ^ (-2 * m) * a := rfl
            rw [hca_coe]
            calc ((p : ℚ_[p]) ^ (-2 * m) * a) * ((p : ℚ_[p]) ^ (-m) * x0)
                = ((p : ℚ_[p]) ^ (-2 * m) * (p : ℚ_[p]) ^ (-m)) * (a * x0) := by ring
              _ = (p : ℚ_[p]) ^ (-3 * m) * (a * x0) := by
                    rw [← zpow_add₀ hp0, show -2 * m + -m = -3 * m by omega]
          calc ((p : ℚ_[p]) ^ (-m) * x0) ^ 3 + (caInt : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * x0) +
                ((-unitPart b : ℤ_[p]) : ℚ_[p])
              = (p : ℚ_[p]) ^ (-3 * m) * (x0 ^ 3 + a * x0) - (unitPart b : ℚ_[p]) := by
                  rw [mul_pow, hp_neg3m, hp_negm, PadicInt.coe_neg, ← mul_add, ← sub_eq_add_neg]
            _ = (p : ℚ_[p]) ^ (-3 * m) * b - (unitPart b : ℚ_[p]) := by rw [hx0]
            _ = 0 := by rw [hb_eq, sub_self]⟩
        left_inv := fun ⟨y0, _⟩ ↦ Subtype.ext <| by
          dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, _root_.zpow_zero, one_mul]
        right_inv := fun ⟨x0, _⟩ ↦ Subtype.ext <| by
          dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, _root_.zpow_zero, one_mul] }
    have h3z := (prime_five_le_props hp5).2.2.2.1
    have hb₀_ne : (canonicalDigit b 0 : ZMod p) ≠ 0 := by
      rw [natCast_canonicalDigit_zero]
      exact fun h0 ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0)
        (isUnit_unitPart_of_ne_zero hb)
    have hsimple : ∀ r : ZMod p,
        r ^ 3 + PadicInt.toZMod caInt * r + PadicInt.toZMod (-unitPart b) = 0 →
        3 * r ^ 2 + PadicInt.toZMod caInt ≠ 0 := by
      intro r hr h0
      rw [hca_mod, map_neg, ← natCast_canonicalDigit_zero, zero_mul, add_zero] at hr
      rw [hca_mod, add_zero] at h0
      have hr0 : r = 0 :=
        (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp h0).resolve_left h3z)
      rw [hr0] at hr; norm_num at hr; exact hb₀_ne hr
    have hset_eq :
        {r : ZMod p | r ^ 3 + PadicInt.toZMod caInt * r + PadicInt.toZMod (-unitPart b) = 0} =
          {r : ZMod p | r ^ 3 = (canonicalDigit b 0 : ZMod p)} := by
      ext r; simp only [Set.mem_ofPred_eq, hca_mod, map_neg, ← natCast_canonicalDigit_zero,
        zero_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero]
    have hcard : Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
        Nat.card {y : ℚ_[p] | y ^ 3 + (caInt : ℚ_[p]) * y + ((-unitPart b : ℤ_[p]) : ℚ_[p]) = 0} :=
      (Nat.card_congr e).symm
    have hdiv3 : (3 : ℤ) ∣ b.valuation := ⟨m, hm⟩
    rw [hcard, natCard_unit_cubic_eq_zmod caInt (-unitPart b)
      (isUnit_unitPart_of_ne_zero hb).neg hsimple, hset_eq, natCard_zmod_cube_eq hp5 hb₀_ne]
    split_ifs <;> first | rfl | (exfalso; simp_all)
  · have hempty : IsEmpty {x : ℚ_[p] | x ^ 3 + a * x = b} := by
      refine ⟨fun ⟨x, hx⟩ ↦ h3b ?_⟩
      have hx0 : x ≠ 0 := fun h0 ↦ hb (by rw [← hx, h0]; ring)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hne_norm : ‖x ^ 3‖ ≠ ‖a * x‖ := by
        intro heq
        rw [norm_pow, norm_mul] at heq
        have hx_sq : ‖x‖ ^ 2 = ‖a‖ := mul_right_cancel₀ hx_pos.ne' (by linear_combination heq)
        have hb_le : ‖b‖ ≤ ‖a‖ * ‖x‖ := by
          rw [← hx]; refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by rw [norm_mul]))
          rw [norm_pow, show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ by ring, hx_sq]
        have hb_sq : ‖b‖ ^ 2 ≤ ‖a‖ ^ 3 := by
          calc ‖b‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := by gcongr
            _ = ‖a‖ ^ 3 := by rw [mul_pow, hx_sq]; ring
        linarith
      have hmax : ‖x ^ 3‖ = ‖b‖ := by
        have h1 := norm_add_eq_max_of_ne hne_norm; rw [hx] at h1
        have hle : ‖a * x‖ ≤ ‖x ^ 3‖ := by
          by_contra hgt; push Not at hgt
          rw [max_eq_right hgt.le] at h1
          rw [norm_pow, norm_mul] at hgt
          have hx_sq : ‖x‖ ^ 2 < ‖a‖ :=
            lt_of_mul_lt_mul_right (by linear_combination hgt : ‖x‖ ^ 2 * ‖x‖ < ‖a‖ * ‖x‖)
              hx_pos.le
          have hb_sq : ‖b‖ ^ 2 < ‖a‖ ^ 3 := by
            calc ‖b‖ ^ 2 = ‖a * x‖ ^ 2 := by rw [← h1]
              _ = ‖a‖ ^ 2 * ‖x‖ ^ 2 := by rw [norm_mul, mul_pow]
              _ < ‖a‖ ^ 2 * ‖a‖ := mul_lt_mul_of_pos_left hx_sq (by positivity)
              _ = ‖a‖ ^ 3 := by ring
          linarith
        rw [max_eq_left hle] at h1
        exact h1.symm
      have hp0' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have hp1' : (p : ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
      rw [norm_pow, Padic.norm_eq_zpow_neg_valuation hx0, Padic.norm_eq_zpow_neg_valuation hb,
        ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ hp0' hp1'] at hmax
      exact ⟨x.valuation, by omega⟩
    rw [Nat.card_of_isEmpty]
    split_ifs with h1 h2
    · exact absurd h1.1 h3b
    · exact absurd h2.1 h3b
    · rfl

private lemma ite_eq_of_iff {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {a₁ a₂ b₁ b₂ : ℕ} (h : P ↔ Q) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    @ite ℕ P dP a₁ b₁ = @ite ℕ Q dQ a₂ b₂ := by
  by_cases hP : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hP),
      ite_eq_left_of_eq_true _ _ (eq_true (h.mp hP)), ha]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hP),
      ite_eq_right_of_eq_false _ _ (eq_false (mt h.mpr hP)), hb]

private lemma natCard_depressedCubic_of_norm_cube_eq_sq {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (heq : ‖a‖ ^ 3 = ‖b‖ ^ 2) :
    Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      @ite ℕ ((0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
          Even (cubicUnitDisc a b).valuation ∧
          legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1) ∨
        (‖cubicUnitDisc a b‖ = 1 ∧
          cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
            (canonicalDigit b 0 : ZMod p) (p - 2) = 0)) (Classical.propDecidable _) 3
        (@ite ℕ (cubicUnitDisc a b = 0) (Classical.propDecidable _) 2
          (@ite ℕ ((0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
              (¬ Even (cubicUnitDisc a b).valuation ∨
                legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) ≠ 1)) ∨
            (cubicUnitDiscMod a b *
              (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠ 0 ∧
             cubicUnitDiscMod a b *
              (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠
                9 * (canonicalDigit a 0 : ZMod p) ^ 2)) (Classical.propDecidable _) 1 0)) := by
  obtain ⟨hp2, -, -, h3z, h2q, h3q, -, -⟩ := prime_five_le_props hp5
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval_eq : 3 * a.valuation = 2 * b.valuation :=
    (norm_cube_eq_sq_iff_valuation ha hb).mp heq
  set m : ℤ := b.valuation - a.valuation
  have h2m : 2 * m = a.valuation := by omega
  have h3m : 3 * m = b.valuation := by omega
  set ua : ℤ_[p] := unitPart a; set ub : ℤ_[p] := unitPart b
  have hua : IsUnit ua := isUnit_unitPart_of_ne_zero ha
  have hub : IsUnit ub := isUnit_unitPart_of_ne_zero hb
  have hua_qp : (ua : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hua.ne_zero
  have hub_qp : (ub : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hub.ne_zero
  let e : {y : ℚ_[p] // y ^ 3 + (ua : ℚ_[p]) * y = (ub : ℚ_[p])} ≃
      {x : ℚ_[p] // x ^ 3 + a * x = b} :=
    { toFun := fun ⟨y0, hy0⟩ ↦ ⟨(p : ℚ_[p]) ^ m * y0, by
        have hy := congrArg ((p : ℚ_[p]) ^ (3 * m) * ·) hy0
        have hb_eq : (p : ℚ_[p]) ^ (3 * m) * (ub : ℚ_[p]) = b := by
          rw [h3m, ← eq_zpow_valuation_mul_unitPart]
        have hp_3m : ((p : ℚ_[p]) ^ m) ^ 3 = (p : ℚ_[p]) ^ (3 * m) := by
          rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm, Nat.cast_ofNat]
        have hp_m : (p : ℚ_[p]) ^ (3 * m) * ((ua : ℚ_[p]) * y0) =
            a * ((p : ℚ_[p]) ^ m * y0) := by
          have ha_eq : (p : ℚ_[p]) ^ (2 * m) * (ua : ℚ_[p]) = a := by
            rw [h2m, ← eq_zpow_valuation_mul_unitPart]
          calc (p : ℚ_[p]) ^ (3 * m) * ((ua : ℚ_[p]) * y0)
              = ((p : ℚ_[p]) ^ (2 * m) * (p : ℚ_[p]) ^ m) * ((ua : ℚ_[p]) * y0) := by
                  rw [← zpow_add₀ hp0, show 2 * m + m = 3 * m by omega]
            _ = ((p : ℚ_[p]) ^ (2 * m) * (ua : ℚ_[p])) * ((p : ℚ_[p]) ^ m * y0) := by ring
            _ = a * ((p : ℚ_[p]) ^ m * y0) := by rw [ha_eq]
        rw [mul_add, hp_m, hb_eq] at hy
        rw [mul_pow, hp_3m]
        exact hy⟩
      invFun := fun ⟨x0, hx0⟩ ↦ ⟨(p : ℚ_[p]) ^ (-m) * x0, by
        have hb_eq : (p : ℚ_[p]) ^ (-3 * m) * b = (ub : ℚ_[p]) := by
          conv_lhs => rw [eq_zpow_valuation_mul_unitPart b, ← h3m]
          rw [← mul_assoc, ← zpow_add₀ hp0, show -3 * m + 3 * m = 0 by omega,
            _root_.zpow_zero, one_mul]
        have hp_neg3m : ((p : ℚ_[p]) ^ (-m)) ^ 3 = (p : ℚ_[p]) ^ (-3 * m) := by
          rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm]; congr 1; omega
        have hp_negm : (ua : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * x0) =
            (p : ℚ_[p]) ^ (-3 * m) * (a * x0) := by
          have ha_eq : a = (p : ℚ_[p]) ^ (2 * m) * (ua : ℚ_[p]) := by
            rw [h2m]; exact eq_zpow_valuation_mul_unitPart a
          calc (ua : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * x0)
              = (p : ℚ_[p]) ^ (-m) * ((ua : ℚ_[p]) * x0) := by ring
            _ = ((p : ℚ_[p]) ^ (-3 * m) * (p : ℚ_[p]) ^ (2 * m)) * ((ua : ℚ_[p]) * x0) := by
                  rw [← zpow_add₀ hp0, show -3 * m + 2 * m = -m by omega]
            _ = (p : ℚ_[p]) ^ (-3 * m) * (((p : ℚ_[p]) ^ (2 * m) * (ua : ℚ_[p])) * x0) := by ring
            _ = (p : ℚ_[p]) ^ (-3 * m) * (a * x0) := by rw [← ha_eq]
        calc ((p : ℚ_[p]) ^ (-m) * x0) ^ 3 + (ua : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * x0)
            = (p : ℚ_[p]) ^ (-3 * m) * (x0 ^ 3 + a * x0) := by
                rw [mul_pow, hp_neg3m, hp_negm, mul_add]
          _ = (p : ℚ_[p]) ^ (-3 * m) * b := by rw [hx0]
          _ = (ub : ℚ_[p]) := hb_eq⟩
      left_inv := fun ⟨y0, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, _root_.zpow_zero, one_mul]
      right_inv := fun ⟨x0, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, _root_.zpow_zero, one_mul] }
  have hcard : Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      Nat.card {y : ℚ_[p] | y ^ 3 + (ua : ℚ_[p]) * y = (ub : ℚ_[p])} :=
    (Nat.card_congr e).symm
  rw [hcard]
  set D := cubicUnitDisc a b
  have hD_eq : D = -4 * (ua : ℚ_[p]) ^ 3 - 27 * (ub : ℚ_[p]) ^ 2 :=
    cubicUnitDisc_eq_unitPart ha hb
  by_cases hD0 : D = 0
  · set y₀ : ℚ_[p] := -3 * (ub : ℚ_[p]) / (ua : ℚ_[p])
    have hD0' : -4 * (ua : ℚ_[p]) ^ 3 - 27 * (ub : ℚ_[p]) ^ 2 = 0 := hD_eq.symm.trans hD0
    have hy₀ : y₀ ^ 3 + (ua : ℚ_[p]) * y₀ = (ub : ℚ_[p]) := by
      dsimp only [y₀]; field_simp
      linear_combination hD0'
    have hΔ0 : -3 * y₀ ^ 2 - 4 * (ua : ℚ_[p]) = 0 := by
      dsimp only [y₀]; field_simp
      linear_combination hD0'
    have hnot3 : ¬ ((0 < ‖D‖ ∧ ‖D‖ < 1 ∧ Even D.valuation ∧
          legendreSym p (canonicalDigit D 0 : ℤ) = 1) ∨
        (‖D‖ = 1 ∧ cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
          (canonicalDigit b 0 : ZMod p) (p - 2) = 0)) := by
      rintro (⟨hpos, -⟩ | ⟨h1, -⟩) <;>
        [rw [hD0, norm_zero] at hpos; rw [hD0, norm_zero] at h1] <;> norm_num at *
    rw [natCard_depressedCubic_field_of_disc_eq_zero h2q h3q hub_qp hy₀ hΔ0,
      ite_eq_right_of_eq_false _ _ (eq_false hnot3), ite_eq_left_of_eq_true _ _ (eq_true hD0)]
  · have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
    have hD_le : ‖D‖ ≤ 1 := norm_cubicUnitDisc_le_one ha hb
    set a₀ : ZMod p := (canonicalDigit a 0 : ZMod p)
    set b₀ : ZMod p := (canonicalDigit b 0 : ZMod p)
    have ha₀ : a₀ ≠ 0 := by
      dsimp only [a₀]; rw [natCast_canonicalDigit_zero]
      exact fun h ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h) hua
    have hb₀ : b₀ ≠ 0 := by
      dsimp only [b₀]; rw [natCast_canonicalDigit_zero]
      exact fun h ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h) hub
    by_cases hD_lt1 : ‖D‖ < 1
    · have hdisc_mod : -4 * a₀ ^ 3 - 27 * b₀ ^ 2 = 0 := by
        have h := (norm_cubicUnitDisc_lt_one_iff ha hb).mp hD_lt1
        rwa [cubicUnitDiscMod_def] at h
      set s₀ : ZMod p := -3 * b₀ / a₀
      have hs₀_root : s₀ ^ 3 + PadicInt.toZMod ua * s₀ + PadicInt.toZMod (-ub) = 0 := by
        rw [map_neg, ← natCast_canonicalDigit_zero, ← natCast_canonicalDigit_zero]
        change s₀ ^ 3 + a₀ * s₀ + -b₀ = 0
        dsimp only [s₀]; field_simp
        linear_combination b₀ * hdisc_mod
      have hs₀_deriv : 3 * s₀ ^ 2 + PadicInt.toZMod ua ≠ 0 := by
        rw [← natCast_canonicalDigit_zero]
        change 3 * s₀ ^ 2 + a₀ ≠ 0
        intro h0
        dsimp only [s₀] at h0; field_simp at h0
        have h3a3 : 3 * a₀ ^ 3 = 0 := by linear_combination -h0 - hdisc_mod
        have ha3_0 : a₀ ^ 3 = 0 := (mul_eq_zero.mp h3a3).resolve_left h3z
        exact ha₀ ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ha3_0)
      obtain ⟨y₀, ⟨hy₀_eq, hy₀_mod⟩, -⟩ :=
        hensels_simple_root_unit ua (-ub) s₀ hs₀_root hs₀_deriv
      have hy₀_qp : (y₀ : ℚ_[p]) ^ 3 + (ua : ℚ_[p]) * (y₀ : ℚ_[p]) = (ub : ℚ_[p]) := by
        have h := congrArg PadicInt.Coe.ringHom hy₀_eq
        rw [map_add, map_add, map_pow, map_mul, map_neg, map_zero] at h
        change (y₀ : ℚ_[p]) ^ 3 + (ua : ℚ_[p]) * (y₀ : ℚ_[p]) + (-(ub : ℚ_[p])) = 0 at h
        linear_combination h
      have hderiv_unit : IsUnit (3 * y₀ ^ 2 + ua) := by
        by_contra hnu
        have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu)
        rw [map_add, map_mul, map_ofNat, map_pow, hy₀_mod] at h0; exact hs₀_deriv h0
      have hderiv_ne : 3 * (y₀ : ℚ_[p]) ^ 2 + (ua : ℚ_[p]) ≠ 0 :=
        PadicInt.coe_ne_zero.mpr hderiv_unit.ne_zero
      have hD_factor : D = (-3 * (y₀ : ℚ_[p]) ^ 2 - 4 * (ua : ℚ_[p])) *
          (3 * (y₀ : ℚ_[p]) ^ 2 + (ua : ℚ_[p])) ^ 2 := by
        rw [hD_eq, ← hy₀_qp, depressedCubic_disc_factor]
      have hsq_iff : (∃ w : ℚ_[p], w ^ 2 = -3 * (y₀ : ℚ_[p]) ^ 2 - 4 * (ua : ℚ_[p])) ↔
          Even D.valuation ∧ legendreSym p (canonicalDigit D 0 : ℤ) = 1 := by
        rw [← exists_sq_eq_iff_legendreSym hp2 hD0]
        refine ⟨fun ⟨w, hw⟩ ↦ ⟨w * (3 * (y₀ : ℚ_[p]) ^ 2 + (ua : ℚ_[p])), ?_⟩,
          fun ⟨w, hw⟩ ↦ ⟨w / (3 * (y₀ : ℚ_[p]) ^ 2 + (ua : ℚ_[p])), ?_⟩⟩
        · rw [mul_pow, hw, hD_factor]
        · rw [div_pow, hw, hD_factor, mul_div_cancel_right₀ _ (pow_ne_zero 2 hderiv_ne)]
      rw [natCard_depressedCubic_field_of_disc_ne_zero h2q (hD_eq ▸ hD0) hy₀_qp]
      by_cases hsq : ∃ w : ℚ_[p], w ^ 2 = -3 * (y₀ : ℚ_[p]) ^ 2 - 4 * (ua : ℚ_[p])
      · obtain ⟨hev, hleg⟩ := hsq_iff.mp hsq
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsq),
          ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨hD_pos, hD_lt1, hev, hleg⟩))]
      · have hnot : ¬ (Even D.valuation ∧ legendreSym p (canonicalDigit D 0 : ℤ) = 1) :=
          mt hsq_iff.mpr hsq
        have hnot3 : ¬ ((0 < ‖D‖ ∧ ‖D‖ < 1 ∧ Even D.valuation ∧
              legendreSym p (canonicalDigit D 0 : ℤ) = 1) ∨
            (‖D‖ = 1 ∧ cubicRecurrenceSeq a₀ b₀ (p - 2) = 0)) := by
          rintro (⟨-, -, hev, hleg⟩ | ⟨h1, -⟩)
          · exact hnot ⟨hev, hleg⟩
          · linarith
        rw [ite_eq_right_of_eq_false _ _ (eq_false hsq),
          ite_eq_right_of_eq_false _ _ (eq_false hnot3),
          ite_eq_right_of_eq_false _ _ (eq_false hD0),
          ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨hD_pos, hD_lt1, not_and_or.mp hnot⟩))]
    · have hD_eq1 : ‖D‖ = 1 := le_antisymm hD_le (not_lt.mp hD_lt1)
      have hDmod_ne' : cubicUnitDiscMod a b ≠ 0 := (norm_cubicUnitDisc_eq_one_iff ha hb).mp hD_eq1
      have hDmod_ne : -4 * a₀ ^ 3 - 27 * b₀ ^ 2 ≠ 0 := by
        rwa [cubicUnitDiscMod_def] at hDmod_ne'
      have hsimple : ∀ r : ZMod p,
          r ^ 3 + PadicInt.toZMod ua * r + PadicInt.toZMod (-ub) = 0 →
          3 * r ^ 2 + PadicInt.toZMod ua ≠ 0 := by
        intro r hr h0
        rw [map_neg, ← natCast_canonicalDigit_zero, ← natCast_canonicalDigit_zero] at hr
        rw [← natCast_canonicalDigit_zero] at h0
        have hr_eq : r ^ 3 + a₀ * r = b₀ := by dsimp only [a₀, b₀]; linear_combination hr
        have hfac := depressedCubic_disc_factor a₀ r
        rw [hr_eq, show 3 * r ^ 2 + a₀ = 0 from h0] at hfac
        exact hDmod_ne' (by simpa [cubicUnitDiscMod_def, a₀, b₀] using hfac)
      have h1 : {y : ℚ_[p] | y ^ 3 + (ua : ℚ_[p]) * y = (ub : ℚ_[p])} =
          {y : ℚ_[p] | y ^ 3 + (ua : ℚ_[p]) * y + ((-ub : ℤ_[p]) : ℚ_[p]) = 0} := by
        ext y; simp only [Set.mem_ofPred_eq, PadicInt.coe_neg, ← sub_eq_add_neg, sub_eq_zero]
      have h2 : {r : ZMod p | r ^ 3 + PadicInt.toZMod ua * r + PadicInt.toZMod (-ub) = 0} =
          {r : ZMod p | r ^ 3 + a₀ * r - b₀ = 0} := by
        ext r; simp only [Set.mem_ofPred_eq, ua, ub, a₀, b₀, map_neg,
          ← natCast_canonicalDigit_zero, ← sub_eq_add_neg, sub_eq_zero]
      rw [h1, natCard_unit_cubic_eq_zmod ua (-ub) hub.neg hsimple, h2]
      obtain ⟨hc3, hc1, hc0⟩ := zmod_cubic_roots_classification hp5 ha₀ hb₀ hDmod_ne
      by_cases hu0 : cubicRecurrenceSeq a₀ b₀ (p - 2) = 0
      · rw [hc3.mpr hu0, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨hD_eq1, hu0⟩))]
      · have hprod_ne0 : cubicUnitDiscMod a b *
            (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 0 :=
          mul_ne_zero hDmod_ne' (pow_ne_zero 2 hu0)
        have hnot3 : ¬ ((0 < ‖D‖ ∧ ‖D‖ < 1 ∧ Even D.valuation ∧
              legendreSym p (canonicalDigit D 0 : ℤ) = 1) ∨
            (‖D‖ = 1 ∧ cubicRecurrenceSeq a₀ b₀ (p - 2) = 0)) := by
          rintro (⟨-, hlt, -⟩ | ⟨-, h⟩) <;> [linarith; exact hu0 h]
        by_cases h9eq : cubicUnitDiscMod a b *
            (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 = 9 * a₀ ^ 2
        · have h9eq' : (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) *
              (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 = 9 * a₀ ^ 2 := by
            rwa [cubicUnitDiscMod_def] at h9eq
          have hnot1 : ¬ ((0 < ‖D‖ ∧ ‖D‖ < 1 ∧
                (¬ Even D.valuation ∨ legendreSym p (canonicalDigit D 0 : ℤ) ≠ 1)) ∨
              (cubicUnitDiscMod a b * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 0 ∧
               cubicUnitDiscMod a b * (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 9 * a₀ ^ 2)) := by
            rintro (⟨-, hlt, -⟩ | ⟨-, h⟩) <;> [linarith; exact h h9eq]
          rw [hc0.mpr h9eq', ite_eq_right_of_eq_false _ _ (eq_false hnot3),
            ite_eq_right_of_eq_false _ _ (eq_false hD0),
            ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
        · have h9ne' : (-4 * a₀ ^ 3 - 27 * b₀ ^ 2) *
              (cubicRecurrenceSeq a₀ b₀ (p - 2)) ^ 2 ≠ 9 * a₀ ^ 2 := by
            rwa [cubicUnitDiscMod_def] at h9eq
          rw [hc1.mpr ⟨hu0, h9ne'⟩, ite_eq_right_of_eq_false _ _ (eq_false hnot3),
            ite_eq_right_of_eq_false _ _ (eq_false hD0),
            ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨hprod_ne0, h9eq⟩))]

/-- Exact number of solutions in $\mathbb{Q}_p$ of the depressed cubic $x^3 + a x = b$ ($a, b
\neq 0$) for any prime $p \ge 5$, across all valuation and discriminant regimes (including the
$2$-root degenerate discriminant locus $|a|_p^3 = |b|_p^2$ with $D = 0$). -/
theorem natCard_depressedCubic_odd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      @ite ℕ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 1 ∧
            (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
         (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
            Even (cubicUnitDisc a b).valuation ∧
            legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1) ∨
         (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ ‖cubicUnitDisc a b‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2) = 0) ∨
         (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧ Even a.valuation ∧
            legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1)) (Classical.propDecidable _) 3
        (@ite ℕ (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ cubicUnitDisc a b = 0) (Classical.propDecidable _) 2
          (@ite ℕ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 2) ∨
             (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
                (¬ Even (cubicUnitDisc a b).valuation ∨
                  legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) ≠ 1)) ∨
             (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧
                cubicUnitDiscMod a b *
                  (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                    (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠ 0 ∧
                cubicUnitDiscMod a b *
                  (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                    (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠
                  9 * (canonicalDigit a 0 : ZMod p) ^ 2) ∨
             (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧
                (¬ Even a.valuation ∨ legendreSym p (-(canonicalDigit a 0 : ℤ)) ≠ 1)))
            (Classical.propDecidable _) 1 0)) := by
  rcases lt_trichotomy (‖a‖ ^ 3) (‖b‖ ^ 2) with hlt | heq | hgt
  · rw [natCard_depressedCubic_of_norm_cube_lt_sq hp5 ha hb hlt]
    have hne : ¬ ‖a‖ ^ 3 = ‖b‖ ^ 2 := hlt.ne
    have hngt : ¬ ‖b‖ ^ 2 < ‖a‖ ^ 3 := not_lt.mpr hlt.le
    refine ite_eq_of_iff (by simp [hlt, hne, hngt]) rfl ?_
    rw [ite_eq_right_of_eq_false (c := ‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ cubicUnitDisc a b = 0) _ _
      (eq_false fun h ↦ hne h.1)]
    exact ite_eq_of_iff (by simp [hlt, hne, hngt]) rfl rfl
  · rw [natCard_depressedCubic_of_norm_cube_eq_sq hp5 ha hb heq]
    refine ite_eq_of_iff (by simp [heq]) rfl ?_
    refine ite_eq_of_iff (by simp [heq]) rfl ?_
    exact ite_eq_of_iff (by simp [heq]) rfl rfl
  · rw [natCard_depressedCubic_of_norm_sq_lt_cube hp5 ha hb hgt]
    have hne : ¬ ‖a‖ ^ 3 = ‖b‖ ^ 2 := hgt.ne'
    have hnlt : ¬ ‖a‖ ^ 3 < ‖b‖ ^ 2 := not_lt.mpr hgt.le
    by_cases hq : Even a.valuation ∧ legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hgt, hq⟩))))]
    · have hnot3 : ¬ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 1 ∧
            (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
          (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
            Even (cubicUnitDisc a b).valuation ∧
            legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1) ∨
          (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ ‖cubicUnitDisc a b‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2) = 0) ∨
          (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧ Even a.valuation ∧
            legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1)) := by
        simp [hnlt, hne, hgt, hq]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq),
        ite_eq_right_of_eq_false _ _ (eq_false hnot3),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne h.1),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hgt, not_and_or.mp hq⟩))))]

/-- Over any field $K$, the solution set of $x^3 + a x = b$ ($b \neq 0$) is finite. -/
theorem finite_depressedCubic_set {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    {x : K | x ^ 3 + a * x = b}.Finite := by
  classical
  let f : Polynomial K := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X - Polynomial.C b
  have hf0 : f ≠ 0 := fun h ↦ hb <| by
    have hc0 := congrArg (fun P : Polynomial K ↦ P.coeff 0) h
    simpa [f] using hc0
  refine (f.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf0]
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, f]
  rw [sub_eq_zero]
  exact hx

/-- Solvability criterion for the depressed cubic $x^3 + a x = b$ ($a, b \neq 0$) over
$\mathbb{Q}_p$ for any prime $p \ge 5$. -/
theorem exists_depressedCubic_odd_iff {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x : ℚ_[p], x ^ 3 + a * x = b) ↔
      (‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧
        (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / Nat.gcd 3 (p - 1)) = 1) ∨
      (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧
        cubicUnitDiscMod a b *
          (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
            (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠
            9 * (canonicalDigit a 0 : ZMod p) ^ 2) ∨
      (‖b‖ ^ 2 < ‖a‖ ^ 3) := by
  have hfin := finite_depressedCubic_set (a := a) hb
  have hex_iff_pos : (∃ x : ℚ_[p], x ^ 3 + a * x = b) ↔
      0 < Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} := by
    rw [Nat.card_pos_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, hfin.to_subtype⟩, fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx⟩⟩
  rw [hex_iff_pos, natCard_depressedCubic_odd hp5 ha hb]
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := fun hdvd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp hdvd; omega
    omega
  have hb₀_ne : (canonicalDigit b 0 : ZMod p) ≠ 0 := by
    rw [natCast_canonicalDigit_zero]
    exact fun h ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h)
      (isUnit_unitPart_of_ne_zero hb)
  have ha₀_ne : (canonicalDigit a 0 : ZMod p) ≠ 0 := by
    rw [natCast_canonicalDigit_zero]
    exact fun h ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h)
      (isUnit_unitPart_of_ne_zero ha)
  have h3z := (prime_five_le_props hp5).2.2.2.1
  have h9a0_ne : 9 * (canonicalDigit a 0 : ZMod p) ^ 2 ≠ 0 := by
    rw [show (9 : ZMod p) = 3 ^ 2 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h3z) (pow_ne_zero 2 ha₀_ne)
  split_ifs with h1 h2 h3
  · simp only [Nat.zero_lt_succ, true_iff]
    rcases h1 with ⟨hlt, h3b, hp1, hbpow⟩ | ⟨heq, -, hlt1, -⟩ | ⟨heq, -, hu0⟩ | ⟨hgt, -⟩
    · rw [Nat.gcd_eq_left (by omega)]; exact Or.inl ⟨hlt, h3b, hbpow⟩
    · refine Or.inr (Or.inl ⟨heq, ?_⟩)
      rw [(norm_cubicUnitDisc_lt_one_iff ha hb).mp hlt1, zero_mul]; exact Ne.symm h9a0_ne
    · refine Or.inr (Or.inl ⟨heq, ?_⟩)
      rw [hu0, zero_pow two_ne_zero, mul_zero]; exact Ne.symm h9a0_ne
    · exact Or.inr (Or.inr hgt)
  · simp only [Nat.zero_lt_succ, true_iff]
    refine Or.inr (Or.inl ⟨h2.1, ?_⟩)
    have hlt1 : ‖cubicUnitDisc a b‖ < 1 := by rw [h2.2, norm_zero]; exact zero_lt_one
    rw [(norm_cubicUnitDisc_lt_one_iff ha hb).mp hlt1, zero_mul]; exact Ne.symm h9a0_ne
  · simp only [Nat.zero_lt_succ, true_iff]
    rcases h3 with ⟨hlt, h3b, hp2'⟩ | ⟨heq, -, hlt1, -⟩ | ⟨heq, -, hneq⟩ | ⟨hgt, -⟩
    · have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      rw [hcop.gcd_eq_one, Nat.div_one]
      exact Or.inl ⟨hlt, h3b, ZMod.pow_card_sub_one_eq_one hb₀_ne⟩
    · refine Or.inr (Or.inl ⟨heq, ?_⟩)
      rw [(norm_cubicUnitDisc_lt_one_iff ha hb).mp hlt1, zero_mul]; exact Ne.symm h9a0_ne
    · exact Or.inr (Or.inl ⟨heq, hneq⟩)
    · exact Or.inr (Or.inr hgt)
  · simp only [lt_irrefl, false_iff]
    rintro (⟨hlt, h3b, hpow⟩ | ⟨heq, hneq⟩ | hgt)
    · rcases hmod3 with hp1 | hp2'
      · rw [Nat.gcd_eq_left (by omega)] at hpow
        exact h1 (Or.inl ⟨hlt, h3b, hp1, hpow⟩)
      · exact h3 (Or.inl ⟨hlt, h3b, hp2'⟩)
    · by_cases hD0 : cubicUnitDisc a b = 0
      · exact h2 ⟨heq, hD0⟩
      · have hD_pos : 0 < ‖cubicUnitDisc a b‖ := norm_pos_iff.mpr hD0
        by_cases hD_lt1 : ‖cubicUnitDisc a b‖ < 1
        · by_cases hquad : Even (cubicUnitDisc a b).valuation ∧
              legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1
          · exact h1 (Or.inr (Or.inl ⟨heq, hD_pos, hD_lt1, hquad.1, hquad.2⟩))
          · exact h3 (Or.inr (Or.inl ⟨heq, hD_pos, hD_lt1, not_and_or.mp hquad⟩))
        · have hD_eq1 : ‖cubicUnitDisc a b‖ = 1 :=
            le_antisymm (norm_cubicUnitDisc_le_one ha hb) (not_lt.mp hD_lt1)
          by_cases hu0 : cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2) = 0
          · exact h1 (Or.inr (Or.inr (Or.inl ⟨heq, hD_eq1, hu0⟩)))
          · exact h3 (Or.inr (Or.inr (Or.inl ⟨heq,
              mul_ne_zero ((norm_cubicUnitDisc_eq_one_iff ha hb).mp hD_eq1)
                (pow_ne_zero 2 hu0), hneq⟩)))
    · by_cases hquad : Even a.valuation ∧ legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1
      · exact h1 (Or.inr (Or.inr (Or.inr ⟨hgt, hquad.1, hquad.2⟩)))
      · exact h3 (Or.inr (Or.inr (Or.inr ⟨hgt, not_and_or.mp hquad⟩)))

/-- Solvability criterion for the degenerate depressed cubic $x^3 + a x = b$ ($a = 0$ or
$b = 0$) over $\mathbb{Q}_p$ for any prime $p \ge 5$. When $b = 0$, $x = 0$ is always a root;
when $a = 0$ and $b \neq 0$, $x^3 = b$ has a root iff $3 \mid v_p(b)$ and
$b_0^{(p - 1) / \gcd(3, p - 1)} = 1$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_depressedCubic_deg_iff {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ_[p]} (hdeg : a = 0 ∨ b = 0) :
    (∃ x : ℚ_[p], x ^ 3 + a * x = b) ↔
      b = 0 ∨ (a = 0 ∧ b ≠ 0 ∧ (3 : ℤ) ∣ b.valuation ∧
        (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / Nat.gcd 3 (p - 1)) = 1) := by
  by_cases hb : b = 0
  · subst hb
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by ring⟩⟩
  · have ha : a = 0 := hdeg.resolve_right hb
    subst ha
    simp only [zero_mul, add_zero, hb, false_or, true_and, ne_eq, not_false_eq_true]
    by_cases h3b : (3 : ℤ) ∣ b.valuation
    · obtain ⟨m, hm⟩ := h3b
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      let e :
          {y : ℚ_[p] // y ^ 3 + ((0 : ℤ_[p]) : ℚ_[p]) * y +
            ((-unitPart b : ℤ_[p]) : ℚ_[p]) = 0} ≃
          {x : ℚ_[p] // x ^ 3 = b} :=
        { toFun := fun ⟨y0, hy0⟩ ↦ ⟨(p : ℚ_[p]) ^ m * y0, by
            have hy' : y0 ^ 3 = (unitPart b : ℚ_[p]) := by
              rw [PadicInt.coe_zero, zero_mul, add_zero, PadicInt.coe_neg, ← sub_eq_add_neg,
                sub_eq_zero] at hy0
              exact hy0
            have hp_3m : ((p : ℚ_[p]) ^ m) ^ 3 = (p : ℚ_[p]) ^ (3 * m) := by
              rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm, Nat.cast_ofNat]
            rw [mul_pow, hp_3m, hy', ← hm, ← eq_zpow_valuation_mul_unitPart]⟩
          invFun := fun ⟨x0, hx0⟩ ↦ ⟨(p : ℚ_[p]) ^ (-m) * x0, by
            have hb_eq : (p : ℚ_[p]) ^ (-3 * m) * b = (unitPart b : ℚ_[p]) := by
              conv_lhs => rw [eq_zpow_valuation_mul_unitPart b, hm]
              rw [← mul_assoc, ← zpow_add₀ hp0, show -3 * m + 3 * m = 0 by omega,
                _root_.zpow_zero, one_mul]
            have hp_neg3m : ((p : ℚ_[p]) ^ (-m)) ^ 3 = (p : ℚ_[p]) ^ (-3 * m) := by
              rw [← zpow_natCast _ 3, ← zpow_mul, mul_comm]; congr 1; omega
            rw [PadicInt.coe_zero, zero_mul, add_zero, mul_pow, hp_neg3m, hx0, hb_eq,
              PadicInt.coe_neg, add_neg_cancel]⟩
          left_inv := fun ⟨y0, _⟩ ↦ Subtype.ext <| by
            dsimp only; rw [← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, _root_.zpow_zero, one_mul]
          right_inv := fun ⟨x0, _⟩ ↦ Subtype.ext <| by
            dsimp only
            rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, _root_.zpow_zero, one_mul] }
      have hfin : {x : ℚ_[p] | x ^ 3 = b}.Finite := by
        simpa only [zero_mul, add_zero] using finite_depressedCubic_set (a := (0 : ℚ_[p])) hb
      have hex_iff_pos : (∃ x : ℚ_[p], x ^ 3 = b) ↔ 0 < Nat.card {x : ℚ_[p] | x ^ 3 = b} := by
        rw [Nat.card_pos_iff]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, hfin.to_subtype⟩, fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx⟩⟩
      have h3z := (prime_five_le_props hp5).2.2.2.1
      have hb₀_ne : (canonicalDigit b 0 : ZMod p) ≠ 0 := by
        rw [natCast_canonicalDigit_zero]
        exact fun h0 ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0)
          (isUnit_unitPart_of_ne_zero hb)
      have hsimple : ∀ r : ZMod p,
          r ^ 3 + PadicInt.toZMod (0 : ℤ_[p]) * r + PadicInt.toZMod (-unitPart b) = 0 →
          3 * r ^ 2 + PadicInt.toZMod (0 : ℤ_[p]) ≠ 0 := by
        intro r hr h0
        rw [map_zero, map_neg, ← natCast_canonicalDigit_zero, zero_mul, add_zero] at hr
        rw [map_zero, add_zero] at h0
        have hr0 : r = 0 :=
          (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp h0).resolve_left h3z)
        rw [hr0] at hr; norm_num at hr; exact hb₀_ne hr
      have hset_eq :
          {r : ZMod p | r ^ 3 + PadicInt.toZMod (0 : ℤ_[p]) * r +
            PadicInt.toZMod (-unitPart b) = 0} =
            {r : ZMod p | r ^ 3 = (canonicalDigit b 0 : ZMod p)} := by
        ext r; simp only [Set.mem_ofPred_eq, map_zero, map_neg, ← natCast_canonicalDigit_zero,
          zero_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero]
      have hcard : Nat.card {x : ℚ_[p] | x ^ 3 = b} =
          Nat.card {y : ℚ_[p] | y ^ 3 + ((0 : ℤ_[p]) : ℚ_[p]) * y +
            ((-unitPart b : ℤ_[p]) : ℚ_[p]) = 0} :=
        (Nat.card_congr e).symm
      have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have hndvd : ¬ 3 ∣ p := fun hdvd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp hdvd; omega
        omega
      have hdiv3 : (3 : ℤ) ∣ b.valuation := ⟨m, hm⟩
      rw [hex_iff_pos, hcard, natCard_unit_cubic_eq_zmod 0 (-unitPart b)
        (isUnit_unitPart_of_ne_zero hb).neg hsimple, hset_eq, natCard_zmod_cube_eq hp5 hb₀_ne]
      simp only [hdiv3, true_and]
      split_ifs with h1 h2
      · simp only [Nat.zero_lt_succ, true_iff]
        rw [Nat.gcd_eq_left (by omega)]
        exact h1.2
      · simp only [Nat.zero_lt_succ, true_iff]
        have hcop : Nat.Coprime 3 (p - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
        rw [hcop.gcd_eq_one, Nat.div_one]
        exact ZMod.pow_card_sub_one_eq_one hb₀_ne
      · simp only [lt_irrefl, false_iff]
        intro hpow
        rcases hmod3 with hp1 | hp2
        · rw [Nat.gcd_eq_left (by omega)] at hpow
          exact h1 ⟨hp1, hpow⟩
        · exact h2 hp2
    · refine ⟨fun ⟨x, hx⟩ ↦ absurd ?_ h3b, fun h ↦ absurd h.1 h3b⟩
      refine ⟨x.valuation, ?_⟩
      rw [← hx, Padic.valuation_pow]
      norm_num

/-- Solvability criterion over $\mathbb{Q}_p$ ($p \ge 5$) for an arbitrary cubic equation
$c_3 y^3 + c_2 y^2 + c_1 y + c_0 = 0$ ($c_3 \neq 0$), combining the Tschirnhaus reduction
`exists_cubic_padic_iff_depressedCubic` with both the non-degenerate criterion
`exists_depressedCubic_odd_iff` and the degenerate criterion `exists_depressedCubic_deg_iff`. -/
theorem exists_cubic_odd_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {c₃ : ℚ_[p]} (hc₃ : c₃ ≠ 0) (c₂ c₁ c₀ : ℚ_[p]) :
    let a : ℚ_[p] := (3 * c₃ * c₁ - c₂ ^ 2) / (3 * c₃ ^ 2)
    let b : ℚ_[p] := (9 * c₃ * c₂ * c₁ - 2 * c₂ ^ 3 - 27 * c₃ ^ 2 * c₀) / (27 * c₃ ^ 3)
    (∃ y : ℚ_[p], c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0) ↔
      b = 0 ∨
        (‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧
          (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / Nat.gcd 3 (p - 1)) = 1) ∨
        (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧
          cubicUnitDiscMod a b *
            (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠
            9 * (canonicalDigit a 0 : ZMod p) ^ 2) ∨
        (‖b‖ ^ 2 < ‖a‖ ^ 3) := by
  intro a b
  rw [exists_cubic_padic_iff_depressedCubic hc₃ c₂ c₁ c₀]
  change (∃ x : ℚ_[p], x ^ 3 + a * x = b) ↔ _
  by_cases ha : a = 0
  · rw [exists_depressedCubic_deg_iff hp5 (Or.inl ha)]
    by_cases hb : b = 0
    · simp [hb]
    · have hbnorm : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
      simp only [ha, hb, norm_zero, zero_pow (by decide : 3 ≠ 0), hbnorm, hbnorm.ne,
        not_lt_of_gt hbnorm, false_or, true_and, ne_eq, not_false_eq_true, false_and, or_false]
  · by_cases hb : b = 0
    · rw [exists_depressedCubic_deg_iff hp5 (Or.inr hb)]
      simp [hb]
    · rw [exists_depressedCubic_odd_iff hp5 ha hb]
      simp [hb]

private lemma padic_five_rat_unit_props {n d : ℤ} (hn : ¬ (5 : ℤ) ∣ n) (hd : ¬ (5 : ℤ) ∣ d) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ((n : ℚ_[5]) / (d : ℚ_[5])) ≠ 0 ∧
      ‖(n : ℚ_[5]) / (d : ℚ_[5])‖ = 1 ∧
      ((n : ℚ_[5]) / (d : ℚ_[5])).valuation = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnu : IsUnit (n : ℤ_[5]) := PadicInt.isUnit_intCast_iff.mpr hn
  have hdu : IsUnit (d : ℤ_[5]) := PadicInt.isUnit_intCast_iff.mpr hd
  have hn0 : (n : ℚ_[5]) ≠ 0 := PadicInt.coe_ne_zero.mpr hnu.ne_zero
  have hd0 : (d : ℚ_[5]) ≠ 0 := PadicInt.coe_ne_zero.mpr hdu.ne_zero
  have hne : (n : ℚ_[5]) / (d : ℚ_[5]) ≠ 0 := div_ne_zero hn0 hd0
  have hnorm : ‖(n : ℚ_[5]) / (d : ℚ_[5])‖ = 1 := by
    rw [norm_div, show ‖(n : ℚ_[5])‖ = ‖(n : ℤ_[5])‖ from rfl,
      show ‖(d : ℚ_[5])‖ = ‖(d : ℤ_[5])‖ from rfl,
      PadicInt.isUnit_iff.mp hnu, PadicInt.isUnit_iff.mp hdu, div_one]
  have hval : ((n : ℚ_[5]) / (d : ℚ_[5])).valuation = 0 := by
    rw [Padic.norm_eq_zpow_neg_valuation hne, ← _root_.zpow_zero ((5 : ℕ) : ℝ),
      zpow_right_inj₀ (by norm_num) (by norm_num)] at hnorm
    omega
  exact ⟨hne, hnorm, hval⟩

/-- Concrete witness at $p = 5$ for $x^3 - x / 3 = -2 / 27$ over $\mathbb{Q}_5$:
$|{-1/3}|_5^3 = |{-2/27}|_5^2 = 1$ and $D = 0$, while the solution set in $\mathbb{Q}_5$ has
cardinality $2$ (one double root $x = 1/3$ and one simple root $x = -2/3$). -/
theorem natCard_depressedCubic_five_neg_two_div_twentySeven_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ‖(-1 / 3 : ℚ_[5])‖ ^ 3 = 1 ∧
      ‖(-2 / 27 : ℚ_[5])‖ ^ 2 = 1 ∧
      cubicUnitDisc (-1 / 3 : ℚ_[5]) (-2 / 27) = 0 ∧
      Nat.card {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = -2 / 27} = 2 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨ha_ne, ha_norm, ha_val⟩ :=
    padic_five_rat_unit_props (n := -1) (d := 3) (by decide) (by decide)
  obtain ⟨hb_ne, hb_norm, hb_val⟩ :=
    padic_five_rat_unit_props (n := -2) (d := 27) (by decide) (by decide)
  have ha_eq : (-1 / 3 : ℚ_[5]) = ((-1 : ℤ) : ℚ_[5]) / ((3 : ℤ) : ℚ_[5]) := by norm_num
  have hb_eq : (-2 / 27 : ℚ_[5]) = ((-2 : ℤ) : ℚ_[5]) / ((27 : ℤ) : ℚ_[5]) := by norm_num
  rw [← ha_eq] at ha_ne ha_norm ha_val
  rw [← hb_eq] at hb_ne hb_norm hb_val
  have hD0 : cubicUnitDisc (-1 / 3 : ℚ_[5]) (-2 / 27) = 0 := by
    rw [cubicUnitDisc_def, ha_val, hb_val, neg_zero, _root_.zpow_zero, mul_one, mul_one]
    norm_num
  refine ⟨by rw [ha_norm, one_pow], by rw [hb_norm, one_pow], hD0, ?_⟩
  rw [natCard_depressedCubic_odd (le_refl 5) ha_ne hb_ne]
  simp [ha_norm, hb_norm, hD0]

/-- Concrete Theorem 1 & Theorem 2 counterexample at $p = 5$ for $x^3 - x / 3 = 3$ over
$\mathbb{Q}_5$: here $a = -1/3$, $b = 3$, $|a|_5^3 = |b|_5^2 = 1$, $a_0 = b_0 = 3$, and
$u_3 = b_0 = 3$. The printed formula $-4 a_0^3 - 27 b_0^3$ gives
$(-4 a_0^3 - 27 b_0^3) u_3^2 \neq 9 a_0^2 \pmod 5$, whereas the corrected modulo-$5$
discriminant $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \equiv 4 \pmod 5$ satisfies
$\bar{D}_0 u_3^2 = 9 a_0^2$, so $x^3 + a x = b$ has $0$ solutions in $\mathbb{Q}_5$. -/
theorem depressedCubic_five_neg_one_third_three_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let a : ℚ_[5] := -1 / 3
    let b : ℚ_[5] := 3
    let a₀ : ZMod 5 := (canonicalDigit a 0 : ZMod 5)
    let b₀ : ZMod 5 := (canonicalDigit b 0 : ZMod 5)
    ‖a‖ ^ 3 = 1 ∧ ‖b‖ ^ 2 = 1 ∧
      (-4 * a₀ ^ 3 - 27 * b₀ ^ 3) * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 ≠ 9 * a₀ ^ 2 ∧
      cubicUnitDiscMod a b * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 = 9 * a₀ ^ 2 ∧
      {x : ℚ_[5] | x ^ 3 + a * x = b} = ∅ ∧
      Nat.card {x : ℚ_[5] | x ^ 3 + a * x = b} = 0 := by
  have h3_ne0 : (3 : ZMod 5) ≠ 0 := by decide
  have h4_ne0 : (4 : ZMod 5) ≠ 0 := by decide
  have hneg1_eq : (-1 : ZMod 5) = 3 * 3 := by decide
  have hDmod_val : (-4 * (3 : ZMod 5) ^ 3 - 27 * 3 ^ 2 : ZMod 5) = 4 := by decide
  have h9_val : (4 : ZMod 5) * 3 ^ 2 = 9 * 3 ^ 2 := by decide
  have hprinted_val :
      ((-4 * (3 : ZMod 5) ^ 3 - 27 * 3 ^ 3) * 3 ^ 2 : ZMod 5) ≠ 9 * 3 ^ 2 := by
    decide
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨ha_ne, ha_norm, ha_val⟩ :=
    padic_five_rat_unit_props (n := -1) (d := 3) (by decide) (by decide)
  obtain ⟨hb_ne, hb_norm, -⟩ :=
    padic_five_rat_unit_props (n := 3) (d := 1) (by decide) (by decide)
  have ha_eq : (-1 / 3 : ℚ_[5]) = ((-1 : ℤ) : ℚ_[5]) / ((3 : ℤ) : ℚ_[5]) := by norm_num
  have hb_eq : (3 : ℚ_[5]) = ((3 : ℤ) : ℚ_[5]) / ((1 : ℤ) : ℚ_[5]) := by norm_num
  rw [← ha_eq] at ha_ne ha_norm ha_val
  rw [← hb_eq] at hb_ne hb_norm
  have h3u : IsUnit (3 : ℤ_[5]) := (prime_five_le_props (le_refl 5)).2.2.2.2.2.2.2
  have hb₀_val : (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) = 3 := by
    rw [natCast_canonicalDigit_zero, show (3 : ℚ_[5]) = ((3 : ℤ_[5]) : ℚ_[5]) by norm_cast,
      unitPart_coe_of_isUnit h3u, map_ofNat]
  have ha₀_val : (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5) = 3 := by
    have hua_coe : (unitPart (-1 / 3 : ℚ_[5]) : ℚ_[5]) = -1 / 3 := by
      rw [coe_unitPart_of_ne_zero ha_ne, ha_val, neg_zero, _root_.zpow_zero, mul_one]
    have hua_mul : (3 : ℤ_[5]) * unitPart (-1 / 3 : ℚ_[5]) = -1 := by
      apply PadicInt.ext
      rw [PadicInt.coe_mul, show ((3 : ℤ_[5]) : ℚ_[5]) = 3 by norm_cast, hua_coe,
        PadicInt.coe_neg, PadicInt.coe_one]
      norm_num
    have hmod := congrArg (PadicInt.toZMod (p := 5)) hua_mul
    rw [map_mul, map_ofNat, map_neg, map_one, ← natCast_canonicalDigit_zero] at hmod
    exact mul_left_cancel₀ h3_ne0 (hmod.trans hneg1_eq)
  have hDmod_eq : cubicUnitDiscMod (-1 / 3 : ℚ_[5]) 3 = 4 := by
    rw [cubicUnitDiscMod_def, ha₀_val, hb₀_val]
    exact hDmod_val
  have hD_eq1 : ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ = 1 := by
    rw [norm_cubicUnitDisc_eq_one_iff ha_ne hb_ne, hDmod_eq]
    exact h4_ne0
  have hD_ne0 : cubicUnitDisc (-1 / 3 : ℚ_[5]) 3 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hD_eq1
    norm_num at hD_eq1
  have h9eq :
      cubicUnitDiscMod (-1 / 3 : ℚ_[5]) 3 *
          (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
            (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) 3) ^ 2 =
        9 * (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5) ^ 2 := by
    rw [hDmod_eq, cubicRecurrenceSeq_three, ha₀_val, hb₀_val]
    exact h9_val
  have hcard0 : Nat.card {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = 3} = 0 := by
    have hnot3 : ¬ ((‖(-1 / 3 : ℚ_[5])‖ ^ 3 < ‖(3 : ℚ_[5])‖ ^ 2 ∧
          (3 : ℤ) ∣ (3 : ℚ_[5]).valuation ∧ 5 % 3 = 1 ∧
          (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) ^ ((5 - 1) / 3) = 1) ∨
        (‖(-1 / 3 : ℚ_[5])‖ ^ 3 = ‖(3 : ℚ_[5])‖ ^ 2 ∧
          0 < ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ ∧
          ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ < 1 ∧
          Even (cubicUnitDisc (-1 / 3 : ℚ_[5]) 3).valuation ∧
          legendreSym 5 (canonicalDigit (cubicUnitDisc (-1 / 3 : ℚ_[5]) 3) 0 : ℤ) = 1) ∨
        (‖(-1 / 3 : ℚ_[5])‖ ^ 3 = ‖(3 : ℚ_[5])‖ ^ 2 ∧
          ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ = 1 ∧
          cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
            (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) (5 - 2) = 0) ∨
        (‖(3 : ℚ_[5])‖ ^ 2 < ‖(-1 / 3 : ℚ_[5])‖ ^ 3 ∧
          Even (-1 / 3 : ℚ_[5]).valuation ∧
          legendreSym 5 (-(canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ℤ)) = 1)) := by
      rw [ha_norm, hb_norm, hD_eq1, show (5 - 2 : ℕ) = 3 by rfl, cubicRecurrenceSeq_three,
        hb₀_val]
      rintro (⟨hlt, -⟩ | ⟨-, -, hlt, -⟩ | ⟨-, -, h0⟩ | ⟨hlt, -⟩)
      · norm_num at hlt
      · norm_num at hlt
      · exact h3_ne0 h0
      · norm_num at hlt
    have hnot2 : ¬ (‖(-1 / 3 : ℚ_[5])‖ ^ 3 = ‖(3 : ℚ_[5])‖ ^ 2 ∧
        cubicUnitDisc (-1 / 3 : ℚ_[5]) 3 = 0) :=
      fun h ↦ hD_ne0 h.2
    have hnot1 : ¬ ((‖(-1 / 3 : ℚ_[5])‖ ^ 3 < ‖(3 : ℚ_[5])‖ ^ 2 ∧
          (3 : ℤ) ∣ (3 : ℚ_[5]).valuation ∧ 5 % 3 = 2) ∨
        (‖(-1 / 3 : ℚ_[5])‖ ^ 3 = ‖(3 : ℚ_[5])‖ ^ 2 ∧
          0 < ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ ∧
          ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) 3‖ < 1 ∧
          (¬ Even (cubicUnitDisc (-1 / 3 : ℚ_[5]) 3).valuation ∨
            legendreSym 5 (canonicalDigit (cubicUnitDisc (-1 / 3 : ℚ_[5]) 3) 0 : ℤ) ≠ 1)) ∨
        (‖(-1 / 3 : ℚ_[5])‖ ^ 3 = ‖(3 : ℚ_[5])‖ ^ 2 ∧
          cubicUnitDiscMod (-1 / 3 : ℚ_[5]) 3 *
            (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
              (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) (5 - 2)) ^ 2 ≠ 0 ∧
          cubicUnitDiscMod (-1 / 3 : ℚ_[5]) 3 *
            (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
              (canonicalDigit (3 : ℚ_[5]) 0 : ZMod 5) (5 - 2)) ^ 2 ≠
            9 * (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5) ^ 2) ∨
        (‖(3 : ℚ_[5])‖ ^ 2 < ‖(-1 / 3 : ℚ_[5])‖ ^ 3 ∧
          (¬ Even (-1 / 3 : ℚ_[5]).valuation ∨
            legendreSym 5 (-(canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ℤ)) ≠ 1))) := by
      rw [ha_norm, hb_norm, hD_eq1, show (5 - 2 : ℕ) = 3 by rfl, h9eq]
      rintro (⟨hlt, -⟩ | ⟨-, -, hlt, -⟩ | ⟨-, -, hne⟩ | ⟨hlt, -⟩)
      · norm_num at hlt
      · norm_num at hlt
      · exact hne rfl
      · norm_num at hlt
    rw [natCard_depressedCubic_odd (le_refl 5) ha_ne hb_ne,
      ite_eq_right_of_eq_false _ _ (eq_false hnot3),
      ite_eq_right_of_eq_false _ _ (eq_false hnot2),
      ite_eq_right_of_eq_false _ _ (eq_false hnot1)]
  have hempty : {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = 3} = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    have hfin : Finite {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = 3} :=
      (finite_depressedCubic_set (a := (-1 / 3 : ℚ_[5])) hb_ne).to_subtype
    rintro ⟨x, hx⟩
    have hpos := Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, hfin⟩
    omega
  refine ⟨by rw [ha_norm, one_pow], by rw [hb_norm, one_pow], ?_, h9eq, hempty, hcard0⟩
  rw [cubicRecurrenceSeq_three, ha₀_val, hb₀_val]
  exact hprinted_val

end DepressedCubicOdd

end Papers.arxiv_2207_04379
