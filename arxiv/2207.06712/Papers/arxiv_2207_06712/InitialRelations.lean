module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_06712.ZParamAlgebra

import Mathlib.Tactic.Ring

/-!
# Modular Equation, Initial Relation $L_1$, and Appendix Identities for $U(x^n)$

Formal proofs of the modular equation satisfied by $x$, the explicit degree-$18$ polynomial
expression for $L_1$, the explicit degree-$(20 + 4n)$ polynomial formulas for $U(x^n)$
($0 \le n \le 3$) from the Appendix, and the $2$-adic divisibility bounds on their coefficients.

## Main declarations

- `Papers.arxiv_2207_06712.modX_thm`: modular equation
  $x^4 + \sum_{j=0}^3 a_j(4\tau) x^j = 0$.
- `Papers.arxiv_2207_06712.l1Coeffs`, `Papers.arxiv_2207_06712.LSeries_one_eq`,
  `Papers.arxiv_2207_06712.two_pow_dvd_l1Coeffs`: polynomial representation of $L_1$ and its
  $2$-adic valuation bounds.
- `Papers.arxiv_2207_06712.u0Coeffs`, `Papers.arxiv_2207_06712.u1Coeffs`,
  `Papers.arxiv_2207_06712.u2Coeffs`, `Papers.arxiv_2207_06712.u3Coeffs`,
  `Papers.arxiv_2207_06712.UOp_one_eq`, `Papers.arxiv_2207_06712.UOp_xSeries_eq`,
  `Papers.arxiv_2207_06712.UOp_xSeries_sq_eq`, `Papers.arxiv_2207_06712.UOp_xSeries_cube_eq`,
  `Papers.arxiv_2207_06712.UOp_xSeries_pow_base`:
  explicit polynomial representations of $U(1), U(x), U(x^2), U(x^3)$ and their $2$-adic bounds.
- `Papers.arxiv_2207_06712.evalIntList_eq_sum`: conversion from `evalIntList` to finite power
  sums.

## Source correspondence

- `main.tex` (arXiv:2207.06712v2):
  - Eq. `\label{L1inx}` (`LSeries_one_eq`, `two_pow_dvd_l1Coeffs`)
  - Theorem 2.2 (`\label{modeqntheorem}`, `\label{modX}`: `modX_thm`)
  - Appendix `\label{relationapu1}`–`\label{relationapux3}` (`UOp_one_eq`,
    `UOp_xSeries_eq`, `UOp_xSeries_sq_eq`, `UOp_xSeries_cube_eq`, `UOp_xSeries_pow_base`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries

/-! ### 1. Modular Equation for the Hauptmodul $x$ -/

private lemma isUnit_one_sub_two_z : IsUnit (1 - 2 * zSeries) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_sub_two_z]
  exact isUnit_one

private lemma isUnit_one_add_two_z : IsUnit (1 + 2 * zSeries) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_add_two_z]
  exact isUnit_one

private lemma constantCoeff_expand_four_zSeries :
    PowerSeries.constantCoeff (PowerSeries.expand 4 (NeZero.ne 4) zSeries) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 4 * 0 by norm_num,
    PowerSeries.coeff_expand_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_zSeries]

private lemma isUnit_one_sub_two_z4 :
    IsUnit (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_ofNat,
    constantCoeff_expand_four_zSeries]
  simp

private lemma modX_alg {R : Type*} [CommRing R] (x x4 z z4 : R)
    (hx : x * (1 - 2 * z) ^ 2 = z) (hx4 : x4 * (1 - 2 * z4) ^ 2 = z4)
    (hz4 : z ^ 4 * (1 + 2 * z4) ^ 4 = z4 * (1 + 4 * z4 ^ 2)) :
    (1 - 2 * z) ^ 8 * (1 - 2 * z4) ^ 8 *
        (x ^ 4 + (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4)) *
          (1 + 16 * x + 80 * x ^ 2 + 128 * x ^ 3)) = 0 := by
  have h16_sq : (1 + 2 * z4) ^ 8 * (1 - 16 * z ^ 4) ^ 2 = (1 - 2 * z4) ^ 8 := by
    have h1 : (1 + 2 * z4) ^ 4 * (1 - 16 * z ^ 4) = (1 - 2 * z4) ^ 4 := by
      calc (1 + 2 * z4) ^ 4 * (1 - 16 * z ^ 4)
          = (1 + 2 * z4) ^ 4 - 16 * (z ^ 4 * (1 + 2 * z4) ^ 4) := by ring
        _ = (1 + 2 * z4) ^ 4 - 16 * (z4 * (1 + 4 * z4 ^ 2)) := by rw [hz4]
        _ = (1 - 2 * z4) ^ 4 := by ring
    calc (1 + 2 * z4) ^ 8 * (1 - 16 * z ^ 4) ^ 2
        = ((1 + 2 * z4) ^ 4 * (1 - 16 * z ^ 4)) ^ 2 := by ring
      _ = ((1 - 2 * z4) ^ 4) ^ 2 := by rw [h1]
      _ = (1 - 2 * z4) ^ 8 := by ring
  have hsum_x : (1 - 2 * z) ^ 8 * (1 + 16 * x + 80 * x ^ 2 + 128 * x ^ 3) =
      (1 - 16 * z ^ 4) ^ 2 := by
    calc (1 - 2 * z) ^ 8 * (1 + 16 * x + 80 * x ^ 2 + 128 * x ^ 3)
        = (1 - 2 * z) ^ 8 + 16 * (x * (1 - 2 * z) ^ 2) * (1 - 2 * z) ^ 6 +
            80 * (x * (1 - 2 * z) ^ 2) ^ 2 * (1 - 2 * z) ^ 4 +
            128 * (x * (1 - 2 * z) ^ 2) ^ 3 * (1 - 2 * z) ^ 2 := by ring
      _ = (1 - 2 * z) ^ 8 + 16 * z * (1 - 2 * z) ^ 6 +
            80 * z ^ 2 * (1 - 2 * z) ^ 4 + 128 * z ^ 3 * (1 - 2 * z) ^ 2 := by rw [hx]
      _ = (1 - 16 * z ^ 4) ^ 2 := by ring
  have ha0 : (1 - 2 * z4) ^ 8 * (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4)) =
      -(z ^ 4 * (1 + 2 * z4) ^ 8) := by
    have hpoly : (1 - 2 * z4) ^ 8 * (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4)) =
        -(z4 * (1 + 4 * z4 ^ 2) * (1 + 2 * z4) ^ 4) := by
      calc (1 - 2 * z4) ^ 8 * (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4))
          = -((x4 * (1 - 2 * z4) ^ 2) * (1 - 2 * z4) ^ 6 +
              20 * (x4 * (1 - 2 * z4) ^ 2) ^ 2 * (1 - 2 * z4) ^ 4 +
              128 * (x4 * (1 - 2 * z4) ^ 2) ^ 3 * (1 - 2 * z4) ^ 2 +
              256 * (x4 * (1 - 2 * z4) ^ 2) ^ 4) := by ring
        _ = -(z4 * (1 - 2 * z4) ^ 6 + 20 * z4 ^ 2 * (1 - 2 * z4) ^ 4 +
              128 * z4 ^ 3 * (1 - 2 * z4) ^ 2 + 256 * z4 ^ 4) := by rw [hx4]
        _ = -(z4 * (1 + 4 * z4 ^ 2) * (1 + 2 * z4) ^ 4) := by ring
    rw [hpoly, ← hz4]
    ring
  calc (1 - 2 * z) ^ 8 * (1 - 2 * z4) ^ 8 *
        (x ^ 4 + (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4)) *
          (1 + 16 * x + 80 * x ^ 2 + 128 * x ^ 3))
      = (x * (1 - 2 * z) ^ 2) ^ 4 * (1 - 2 * z4) ^ 8 +
          ((1 - 2 * z4) ^ 8 * (-(x4 + 20 * x4 ^ 2 + 128 * x4 ^ 3 + 256 * x4 ^ 4))) *
            ((1 - 2 * z) ^ 8 * (1 + 16 * x + 80 * x ^ 2 + 128 * x ^ 3)) := by ring
    _ = z ^ 4 * (1 - 2 * z4) ^ 8 +
          (-(z ^ 4 * (1 + 2 * z4) ^ 8)) * (1 - 16 * z ^ 4) ^ 2 := by rw [hx, ha0, hsum_x]
    _ = z ^ 4 * ((1 - 2 * z4) ^ 8 - (1 + 2 * z4) ^ 8 * (1 - 16 * z ^ 4) ^ 2) := by ring
    _ = 0 := by rw [h16_sq, sub_self, mul_zero]

/-- Modular equation $x^4 + \sum_{j=0}^3 a_j(4\tau) x^j = 0$ satisfied by the Hauptmodul $x$. -/
theorem modX_thm :
    xSeries ^ 4 +
      ∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ) = 0 := by
  have hx4 : PowerSeries.expand 4 (NeZero.ne 4) xSeries *
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 2 =
      PowerSeries.expand 4 (NeZero.ne 4) zSeries := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) xSeries_mul_one_sub_two_z_sq
    simpa [map_mul, map_pow, map_sub, map_one, map_ofNat] using h
  have hy_rel : ySeries * (1 + 2 * zSeries) ^ 4 = zSeries * (1 + 4 * zSeries ^ 2) := by
    have hinv : (1 + 2 * zSeries) ^ 4 * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    calc ySeries * (1 + 2 * zSeries) ^ 4
        = zSeries * (1 + 4 * zSeries ^ 2) *
            ((1 + 2 * zSeries) ^ 4 * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1) := by
          rw [ySeries_def]; ring
      _ = zSeries * (1 + 4 * zSeries ^ 2) := by rw [hinv, mul_one]
  have hz4_rel : zSeries ^ 4 * (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 4 =
      PowerSeries.expand 4 (NeZero.ne 4) zSeries *
        (1 + 4 * PowerSeries.expand 4 (NeZero.ne 4) zSeries ^ 2) := by
    have h := congrArg (PowerSeries.expand 4 (NeZero.ne 4)) hy_rel
    rw [map_mul, ← zSeries_pow_four_eq_expand_four_ySeries] at h
    simpa [map_mul, map_pow, map_add, map_one, map_ofNat] using h
  have ha0_eq : PowerSeries.expand 4 (NeZero.ne 4) (aSeries 0) =
      -(PowerSeries.expand 4 (NeZero.ne 4) xSeries +
        20 * PowerSeries.expand 4 (NeZero.ne 4) xSeries ^ 2 +
        128 * PowerSeries.expand 4 (NeZero.ne 4) xSeries ^ 3 +
        256 * PowerSeries.expand 4 (NeZero.ne 4) xSeries ^ 4) := by
    rw [aSeries_def]
    simp only [map_neg, map_add, map_pow, nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
  have ha_sum : ∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ) =
      PowerSeries.expand 4 (NeZero.ne 4) (aSeries 0) *
        (1 + 16 * xSeries + 80 * xSeries ^ 2 + 128 * xSeries ^ 3) := by
    rw [Fin.sum_univ_four]
    have h1 : aSeries 1 = 16 • aSeries 0 := by simp only [aSeries_def]
    have h2 : aSeries 2 = 80 • aSeries 0 := by simp only [aSeries_def]
    have h3 : aSeries 3 = 128 • aSeries 0 := by simp only [aSeries_def]
    rw [h1, h2, h3, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, Nat.one_mod, pow_one,
      Nat.reduceMod, Nat.cast_ofNat]
    ring
  have hkey : ((1 - 2 * zSeries) ^ 8 *
        (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 8) *
      (xSeries ^ 4 +
        ∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ)) =
      ((1 - 2 * zSeries) ^ 8 *
        (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 8) * 0 := by
    rw [ha_sum, ha0_eq, mul_zero]
    exact modX_alg xSeries (PowerSeries.expand 4 (NeZero.ne 4) xSeries) zSeries
      (PowerSeries.expand 4 (NeZero.ne 4) zSeries) xSeries_mul_one_sub_two_z_sq hx4 hz4_rel
  exact ((isUnit_one_sub_two_z.pow 8).mul (isUnit_one_sub_two_z4.pow 8)).mul_left_cancel hkey

/-! ### 2. Homogenizing Evaluators and List-to-Sum Conversion -/

private def listPowFuel : ℕ → List ℤ → ℕ → List ℤ
  | 0, p, n => listPow p n
  | fuel + 1, p, n =>
    if n = 0 then [1]
    else if n = 1 then p
    else
      let q := listPowFuel fuel p (n / 2)
      let qq := listMul q q
      if n % 2 = 0 then qq else listMul p qq

@[simp]
private lemma evalIntList_listPowFuel (fuel : ℕ) (p : List ℤ) (n : ℕ) (s : PowerSeries ℤ) :
    evalIntList (listPowFuel fuel p n) s = evalIntList p s ^ n := by
  induction fuel generalizing n with
  | zero => simp [listPowFuel]
  | succ fuel ih =>
    simp only [listPowFuel]
    split_ifs with h0 h1 hev
    · subst h0; simp
    · subst h1; simp
    · rw [evalIntList_listMul, ih, ← pow_add, show n / 2 + n / 2 = n by omega]
    · rw [evalIntList_listMul, evalIntList_listMul, ih, ← pow_add, ← pow_succ',
        show n / 2 + n / 2 + 1 = n by omega]

private def homogPoly (a b : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, [] => []
  | 0, c :: _ => [c]
  | _ + 1, [] => []
  | K + 1, c :: cs =>
    let rest := listMul a (homogPoly a b K cs)
    if c = 0 then rest else listAdd (listScale c (listPowFuel 7 b (K + 1))) rest

private lemma homogPoly_spec (a b : List ℤ) {A B s : PowerSeries ℤ}
    (hA : evalIntList a zSeries = A) (hB : evalIntList b zSeries = B) (hs : s * B = A) :
    ∀ (K : ℕ) (cs : List ℤ), cs.length ≤ K + 1 →
      evalIntList (homogPoly a b K cs) zSeries = B ^ K * evalIntList cs s := by
  intro K
  induction K with
  | zero =>
    intro cs hcs
    rcases cs with _ | ⟨c, cs⟩
    · simp [homogPoly]
    · have hnil : cs = [] := by
        simp only [List.length_cons] at hcs
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [homogPoly]
  | succ K ih =>
    intro cs hcs
    rcases cs with _ | ⟨c, cs⟩
    · simp [homogPoly]
    · have hlen : cs.length ≤ K + 1 := by simp only [List.length_cons] at hcs; omega
      have ih1 := ih cs hlen
      simp only [homogPoly]
      split_ifs with hc0
      · simp only [hc0, evalIntList_listMul, hA, ih1, evalIntList_cons, map_zero, zero_add]
        calc A * (B ^ K * evalIntList cs s)
            = (s * B) * (B ^ K * evalIntList cs s) := by rw [hs]
          _ = B ^ (K + 1) * (s * evalIntList cs s) := by rw [pow_succ']; ring
      · simp only [evalIntList_listAdd, evalIntList_listScale, evalIntList_listPowFuel,
          evalIntList_listMul, hA, hB, ih1, evalIntList_cons]
        calc PowerSeries.C c * B ^ (K + 1) + A * (B ^ K * evalIntList cs s)
            = PowerSeries.C c * B ^ (K + 1) + (s * B) * (B ^ K * evalIntList cs s) := by rw [hs]
          _ = B ^ (K + 1) * (PowerSeries.C c + s * evalIntList cs s) := by
              rw [pow_succ']; ring

private lemma evalIntList_append (p q : List ℤ) (s : PowerSeries ℤ) :
    evalIntList (p ++ q) s = evalIntList p s + s ^ p.length * evalIntList q s := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.cons_append, evalIntList_cons, ih, List.length_cons, pow_succ']
    ring

private def homogSplit (a b : List ℤ) (M K₂ : ℕ) (cs : List ℤ) : List ℤ :=
  listAdd (listMul (listPowFuel 7 b K₂) (homogPoly a b M (cs.take M)))
    (listMul (listPowFuel 7 a M) (homogPoly a b K₂ (cs.drop M)))

private lemma homogX_split_eval (M K₂ : ℕ) (cs : List ℤ) (hcs : cs.length ≤ M + K₂ + 1) :
    evalIntList (homogSplit [0, 1] [1, -4, 4] M K₂ cs) zSeries =
      (1 - 2 * zSeries) ^ (2 * (M + K₂)) * evalIntList cs xSeries := by
  have hA : evalIntList [0, 1] zSeries = zSeries := by
    simp [evalIntList_cons, evalIntList_nil]
  have hB : evalIntList [1, -4, 4] zSeries = (1 - 2 * zSeries) ^ 2 := by
    simp only [evalIntList_cons, evalIntList_nil, map_one, map_neg, map_ofNat, mul_zero, add_zero]
    change (1 : PowerSeries ℤ) + zSeries * (-4 + zSeries * 4) = (1 - 2 * zSeries) ^ 2
    ring
  have hlo : (cs.take M).length ≤ M + 1 := by simp
  have hhi : (cs.drop M).length ≤ K₂ + 1 := by simp; omega
  have h1 := homogPoly_spec [0, 1] [1, -4, 4] hA hB xSeries_mul_one_sub_two_z_sq M (cs.take M) hlo
  have h2 := homogPoly_spec [0, 1] [1, -4, 4] hA hB xSeries_mul_one_sub_two_z_sq K₂ (cs.drop M) hhi
  have hx := xSeries_mul_one_sub_two_z_sq
  have hcat : evalIntList cs xSeries =
      evalIntList (cs.take M) xSeries +
        xSeries ^ (cs.take M).length * evalIntList (cs.drop M) xSeries := by
    conv_lhs => rw [← List.take_append_drop M cs, evalIntList_append]
  rw [homogSplit, evalIntList_listAdd, evalIntList_listMul, evalIntList_listMul,
    evalIntList_listPowFuel, evalIntList_listPowFuel, hA, hB, h1, h2, hcat]
  have hpow_z : (1 - 2 * zSeries) ^ (2 * K₂) * (1 - 2 * zSeries) ^ (2 * M) =
      (1 - 2 * zSeries) ^ (2 * (M + K₂)) := by
    rw [← pow_add, show 2 * K₂ + 2 * M = 2 * (M + K₂) by omega]
  by_cases hM : M ≤ cs.length
  · have hlen : (cs.take M).length = M := List.length_take_of_le hM
    rw [hlen]
    calc ((1 - 2 * zSeries) ^ 2) ^ K₂ *
          (((1 - 2 * zSeries) ^ 2) ^ M * evalIntList (cs.take M) xSeries) +
        zSeries ^ M * (((1 - 2 * zSeries) ^ 2) ^ K₂ * evalIntList (cs.drop M) xSeries)
        = ((1 - 2 * zSeries) ^ (2 * K₂) * (1 - 2 * zSeries) ^ (2 * M)) *
              evalIntList (cs.take M) xSeries +
            (1 - 2 * zSeries) ^ (2 * K₂) * (xSeries * (1 - 2 * zSeries) ^ 2) ^ M *
              evalIntList (cs.drop M) xSeries := by
          rw [hx, ← pow_mul, ← pow_mul]; ring
      _ = (1 - 2 * zSeries) ^ (2 * (M + K₂)) * evalIntList (cs.take M) xSeries +
            ((1 - 2 * zSeries) ^ (2 * K₂) * (1 - 2 * zSeries) ^ (2 * M)) *
              xSeries ^ M * evalIntList (cs.drop M) xSeries := by
          rw [hpow_z, mul_pow, ← pow_mul]; ring
      _ = (1 - 2 * zSeries) ^ (2 * (M + K₂)) *
            (evalIntList (cs.take M) xSeries + xSeries ^ M * evalIntList (cs.drop M) xSeries) := by
          rw [hpow_z]; ring
  · have hdrop : cs.drop M = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hdrop, evalIntList_nil, mul_zero, add_zero]
    rw [← pow_mul, ← pow_mul, ← mul_assoc, hpow_z]

private lemma homogX_eval (K : ℕ) (cs : List ℤ) (hcs : cs.length ≤ K + 1) :
    evalIntList (homogPoly [0, 1] [1, -4, 4] K cs) zSeries =
      (1 - 2 * zSeries) ^ (2 * K) * evalIntList cs xSeries := by
  have hA : evalIntList [0, 1] zSeries = zSeries := by
    simp [evalIntList_cons, evalIntList_nil]
  have hB : evalIntList [1, -4, 4] zSeries = (1 - 2 * zSeries) ^ 2 := by
    simp only [evalIntList_cons, evalIntList_nil, map_one, map_neg, map_ofNat, mul_zero, add_zero]
    change (1 : PowerSeries ℤ) + zSeries * (-4 + zSeries * 4) = (1 - 2 * zSeries) ^ 2
    ring
  have h := homogPoly_spec [0, 1] [1, -4, 4] hA hB xSeries_mul_one_sub_two_z_sq K cs hcs
  simpa [pow_mul] using h

private lemma homogY_eval (K : ℕ) (q : List ℤ) (hq : q.length ≤ K + 1) :
    evalIntList (homogPoly [0, 1, 0, 4] [1, 8, 24, 32, 16] K q) zSeries =
      (1 + 2 * zSeries) ^ (4 * K) * evalIntList q ySeries := by
  have hA : evalIntList [0, 1, 0, 4] zSeries = zSeries * (1 + 4 * zSeries ^ 2) := by
    simp only [evalIntList_cons, evalIntList_nil, map_zero, map_one, map_ofNat, mul_zero, add_zero,
      zero_add]
    ring
  have hB : evalIntList [1, 8, 24, 32, 16] zSeries = (1 + 2 * zSeries) ^ 4 := by
    simp only [evalIntList_cons, evalIntList_nil, map_one, map_ofNat, mul_zero, add_zero]
    ring
  have hy : ySeries * (1 + 2 * zSeries) ^ 4 = zSeries * (1 + 4 * zSeries ^ 2) := by
    have hinv : (1 + 2 * zSeries) ^ 4 * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    calc ySeries * (1 + 2 * zSeries) ^ 4
        = zSeries * (1 + 4 * zSeries ^ 2) *
            ((1 + 2 * zSeries) ^ 4 * PowerSeries.invOfUnit ((1 + 2 * zSeries) ^ 4) 1) := by
          rw [ySeries_def]; ring
      _ = zSeries * (1 + 4 * zSeries ^ 2) := by rw [hinv, mul_one]
  have h := homogPoly_spec [0, 1, 0, 4] [1, 8, 24, 32, 16] hA hB hy K q hq
  simpa [pow_mul] using h

private lemma u4_eq_evalIntList_of_rel_split (T : PowerSeries ℤ) (K : ℕ) (p cs : List ℤ)
    (hcs : cs.length ≤ K + K + 1) (hq : (everyFourth p).length ≤ K + 1)
    (hT : T * (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        (1 - 16 * zSeries ^ 4) ^ (K + 3) =
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 * evalIntList p zSeries)
    (htrim : listTrim (homogSplit [0, 1] [1, -4, 4] K K cs) =
      listTrim (homogPoly [0, 1, 0, 4] [1, 8, 24, 32, 16] K (everyFourth p))) :
    U4Op T = evalIntList cs xSeries := by
  have hU4 := congrArg U4Op hT
  have hlhs_exp : (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
      (1 - 16 * zSeries ^ 4) ^ (K + 3) =
      PowerSeries.expand 4 (NeZero.ne 4)
        ((1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3)) := by
    rw [one_sub_sixteen_z_pow_four_eq_expand_four]
    simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat]
  have hrhs_exp : (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 =
      PowerSeries.expand 4 (NeZero.ne 4) ((1 - 2 * zSeries) ^ 12) := by
    simp only [map_pow, map_sub, map_one, map_mul, map_ofNat]
  rw [mul_assoc T, hlhs_exp, mul_comm T, U4Op_expand_four_mul, hrhs_exp, U4Op_expand_four_mul,
    U4Op_evalIntList_zSeries] at hU4
  have hmul : (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T) =
      (1 - 2 * zSeries) ^ 12 *
        (evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K)) := by
    have h16 := one_add_two_z_pow_four_mul_one_sub_sixteen_y
    calc (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T)
        = (1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3) * U4Op T *
            (1 + 2 * zSeries) ^ (4 * K) := by
          calc (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T)
              = ((1 - 2 * zSeries) ^ 4) ^ (K + 3) * U4Op T := by
                rw [← pow_mul]; ring
            _ = ((1 + 2 * zSeries) ^ 4 * (1 - 16 * ySeries)) ^ (K + 3) * U4Op T := by rw [h16]
            _ = (1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3) * U4Op T *
                  (1 + 2 * zSeries) ^ (4 * K) := by
                rw [mul_pow, ← pow_mul]; ring
      _ = (1 - 2 * zSeries) ^ 12 *
            (evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K)) := by
          rw [hU4]; ring
  have hcancel12 : (1 - 2 * zSeries) ^ (4 * K) * U4Op T =
      evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K) :=
    (isUnit_one_sub_two_z.pow 12).mul_left_cancel hmul
  rw [mul_comm (evalIntList (everyFourth p) ySeries), ← homogY_eval K (everyFourth p) hq]
    at hcancel12
  have hpoly : evalIntList (homogSplit [0, 1] [1, -4, 4] K K cs) zSeries =
      evalIntList (homogPoly [0, 1, 0, 4] [1, 8, 24, 32, 16] K (everyFourth p)) zSeries :=
    evalIntList_eq_of_listTrim_eq htrim zSeries
  have hcancel4K : (1 - 2 * zSeries) ^ (4 * K) * U4Op T =
      (1 - 2 * zSeries) ^ (4 * K) * evalIntList cs xSeries := by
    rw [hcancel12, ← hpoly, homogX_split_eval K K cs hcs, show 2 * (K + K) = 4 * K by omega]
  exact (isUnit_one_sub_two_z.pow (4 * K)).mul_left_cancel hcancel4K

private lemma u4_eq_evalIntList_of_rel (T : PowerSeries ℤ) (K : ℕ) (p cs : List ℤ)
    (hcs : cs.length ≤ 2 * K + 1) (hq : (everyFourth p).length ≤ K + 1)
    (hT : T * (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        (1 - 16 * zSeries ^ 4) ^ (K + 3) =
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 * evalIntList p zSeries)
    (htrim : listTrim (homogPoly [0, 1] [1, -4, 4] (2 * K) cs) =
      listTrim (homogPoly [0, 1, 0, 4] [1, 8, 24, 32, 16] K (everyFourth p))) :
    U4Op T = evalIntList cs xSeries := by
  have hU4 := congrArg U4Op hT
  have hlhs_exp : (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
      (1 - 16 * zSeries ^ 4) ^ (K + 3) =
      PowerSeries.expand 4 (NeZero.ne 4)
        ((1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3)) := by
    rw [one_sub_sixteen_z_pow_four_eq_expand_four]
    simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat]
  have hrhs_exp : (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 =
      PowerSeries.expand 4 (NeZero.ne 4) ((1 - 2 * zSeries) ^ 12) := by
    simp only [map_pow, map_sub, map_one, map_mul, map_ofNat]
  rw [mul_assoc T, hlhs_exp, mul_comm T, U4Op_expand_four_mul, hrhs_exp, U4Op_expand_four_mul,
    U4Op_evalIntList_zSeries] at hU4
  have hmul : (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T) =
      (1 - 2 * zSeries) ^ 12 *
        (evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K)) := by
    have h16 := one_add_two_z_pow_four_mul_one_sub_sixteen_y
    calc (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T)
        = (1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3) * U4Op T *
            (1 + 2 * zSeries) ^ (4 * K) := by
          calc (1 - 2 * zSeries) ^ 12 * ((1 - 2 * zSeries) ^ (4 * K) * U4Op T)
              = ((1 - 2 * zSeries) ^ 4) ^ (K + 3) * U4Op T := by
                rw [← pow_mul]; ring
            _ = ((1 + 2 * zSeries) ^ 4 * (1 - 16 * ySeries)) ^ (K + 3) * U4Op T := by rw [h16]
            _ = (1 + 2 * zSeries) ^ 12 * (1 - 16 * ySeries) ^ (K + 3) * U4Op T *
                  (1 + 2 * zSeries) ^ (4 * K) := by
                rw [mul_pow, ← pow_mul]; ring
      _ = (1 - 2 * zSeries) ^ 12 *
            (evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K)) := by
          rw [hU4]; ring
  have hcancel12 : (1 - 2 * zSeries) ^ (4 * K) * U4Op T =
      evalIntList (everyFourth p) ySeries * (1 + 2 * zSeries) ^ (4 * K) :=
    (isUnit_one_sub_two_z.pow 12).mul_left_cancel hmul
  rw [mul_comm (evalIntList (everyFourth p) ySeries), ← homogY_eval K (everyFourth p) hq]
    at hcancel12
  have hpoly : evalIntList (homogPoly [0, 1] [1, -4, 4] (2 * K) cs) zSeries =
      evalIntList (homogPoly [0, 1, 0, 4] [1, 8, 24, 32, 16] K (everyFourth p)) zSeries :=
    evalIntList_eq_of_listTrim_eq htrim zSeries
  have hcancel4K : (1 - 2 * zSeries) ^ (4 * K) * U4Op T =
      (1 - 2 * zSeries) ^ (4 * K) * evalIntList cs xSeries := by
    rw [hcancel12, ← hpoly, homogX_eval (2 * K) cs hcs, show 2 * (2 * K) = 4 * K by omega]
  exact (isUnit_one_sub_two_z.pow (4 * K)).mul_left_cancel hcancel4K

/-- Evaluates `evalIntList cs s` as an explicit finite sum over `Finset.range cs.length`. -/
theorem evalIntList_eq_sum (cs : List ℤ) (s : PowerSeries ℤ) :
    evalIntList cs s = ∑ i ∈ Finset.range cs.length, (cs.getD i 0) • s ^ i := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [evalIntList_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, zsmul_eq_mul,
      pow_succ', eq_intCast]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-! ### 3. Explicit Expression and Valuation Bounds for $L_1$ -/

/-- Exact coefficients of $L_1$ in powers of $x$, indexed by exponent of $x$. -/
@[expose] def l1Coeffs : List ℤ :=
  [0, 2376, 2769184, 753360896, 87754260480, 5608324988928, 224018944753664, 6042206699782144,
   115546340691279872, 1616547968486211584, 16870983657286795264, 132703559201308278784,
   788474037948865576960, 3517455424164433231872, 11593058074386073911296,
   27374968205384974598144, 43792570430986475536384, 42501298345826806923264,
   18889465931478580854784]

/-- Explicit defining list for `Papers.arxiv_2207_06712.l1Coeffs`. -/
theorem l1Coeffs_def :
    l1Coeffs =
      [0, 2376, 2769184, 753360896, 87754260480, 5608324988928, 224018944753664,
       6042206699782144, 115546340691279872, 1616547968486211584, 16870983657286795264,
       132703559201308278784, 788474037948865576960, 3517455424164433231872,
       11593058074386073911296, 27374968205384974598144, 43792570430986475536384,
       42501298345826806923264, 18889465931478580854784] := rfl

/-- Exact degree-$18$ polynomial expansion of $L_1$ in $x$. -/
theorem LSeries_one_eq : LSeries 1 = evalIntList l1Coeffs xSeries := by
  have hlam : lambdaSeq 1 = 3 := by decide
  have hdissect : PowerSeries.X * PowerSeries.dissect (4 ^ 1) 3 (diamondSeries 7) =
      U4Op (PowerSeries.X * diamondSeries 7) := by
    ext n
    rcases n with _ | m
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, coeff_U4Op, pow_one, PowerSeries.coeff_dissect,
        show 4 * (m + 1) = (4 * m + 3) + 1 by omega, PowerSeries.coeff_succ_X_mul]
  have hL1 : LSeries 1 = U4Op (PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
      (PowerSeries.X * diamondSeries 7)) := by
    rw [LSeries_def, hlam, hdissect, U4Op_expand_four_mul]
  rw [hL1]
  let p : List ℤ := listMul [0, 1] (listMul (listPowFuel 7 [1, 2] 11) (listPowFuel 7 [1, 0, 4] 12))
  have hp : evalIntList p zSeries =
      zSeries * (1 + 2 * zSeries) ^ 11 * (1 + 4 * zSeries ^ 2) ^ 12 := by
    simp only [p, evalIntList_listMul, evalIntList_listPowFuel, evalIntList_cons, evalIntList_nil,
      map_zero, map_one, map_ofNat, mul_zero, add_zero, zero_add]
    ring
  have hrel : (PowerSeries.expand 4 (NeZero.ne 4) prefactorLSeries *
        (PowerSeries.X * diamondSeries 7)) *
        (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        (1 - 16 * zSeries ^ 4) ^ (9 + 3) =
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 * evalIntList p zSeries := by
    rw [hp, show (9 + 3 : ℕ) = 12 by rfl, prefactorLSeries_four_mul_q_diamondSeries_seven]
    ring
  exact u4_eq_evalIntList_of_rel _ 9 p l1Coeffs (by decide) (by decide) hrel (by decide)

/-- Every coefficient of $L_1$ in $x$ is divisible by $2^{\lfloor (8r-5)/4 \rfloor + 3}$. -/
theorem two_pow_dvd_l1Coeffs :
    ∀ r ∈ Finset.Icc 1 18, (2 : ℤ) ^ ((8 * r - 5) / 4 + 3) ∣ l1Coeffs.getD r 0 := by
  decide

/-! ### 4. Initial Relations for $U(x^n)$ ($0 \le n \le 3$) -/

/-- Exact coefficients of $U(1)$ as a polynomial in $x$. -/
@[expose] def u0Coeffs : List ℤ :=
  [0, 3640, 6231264, 2312134656, 355521773568, 29519893757952, 1521646554841088,
   52926661334663168, 1310564837327110144, 23942486575294709760, 330518389127517306880,
   3501373210632581545984, 28712526880139873615872, 182757766232154618986496,
   899971247072045128744960, 3393979548633672982724608, 9614627478658155397775360,
   19791437929706683090599936, 27937520112656821084225536, 24178516392292583494123520,
   9671406556917033397649408]

/-- Exact coefficients of $U(x)$ as a polynomial in $x$. -/
@[expose] def u1Coeffs : List ℤ :=
  [0, 480, 2451840, 1830703104, 495729844224, 68082221187072, 5619929991610368,
   308140965409849344, 11967581531943206912, 343933610805310783488, 7541976859963962687488,
   128987018531625607626752, 1747438683785531255422976, 18952626245617873030479872,
   165656328233775543590322176, 1170336319370329141589049344, 6679520161261089361353506816,
   30665365006400143347928793088, 112261430099308616694754181120, 322997173707177779010471985152,
   713935978476697717639431061504, 1169389109609952342176585220096,
   1336356272408568006753604599808, 950737950171172051122527404032,
   316912650057057350374175801344]

/-- Exact coefficients of $U(x^2)$ as a polynomial in $x$. -/
@[expose] def u2Coeffs : List ℤ :=
  [0, 34, 649128, 999188736, 469960929792, 103575916707840, 13142823130628096,
   1080778710061154304, 62098461599056527360, 2623660269082228293632, 84519653872764356395008,
   2131706476697046604578816, 42929493546501248057868288, 700513558478561481590833152,
   9363134200724858517753692160, 103309973951373480156995780608, 945835294599965780764891545600,
   7205353092856347021622577725440, 45697911126683724742728645345280,
   240861503115473072724796124430336, 1050474963615392708649645823229952,
   3763121389405690915490299019001856, 10948761369113220895121045440167936,
   25446382394087648551788055652990976, 46096489899968019766506944412516352,
   62687857482486400362814966912253952, 60177909294034506147851494565609472,
   36346078009743793399713474304540672, 10384593717069655257060992658440192]

/-- Exact coefficients of $U(x^3)$ as a polynomial in $x$. -/
@[expose] def u3Coeffs : List ℤ :=
  [0, 1, 116980, 391517568, 321019983616, 111973236121600, 21337425505910784,
   2553730125959004160, 209453764990082220032, 12484823733419307433984, 563791642924407796531200,
   19886310763248535807721472, 560619149820617402792017920, 12855690027118794791259734016,
   243068700423103102488194056192, 3829262655422818366954045177856,
   50666601737998691101231183560704, 566395672142771163690357451915264,
   5371596722455695258972289849360384, 43327315880729074970221060479254528,
   297518918103841878357244746758356992, 1738237469614080574950618042390806528,
   8621442084428477791752217394715557888, 36154467486544013569919867333480808448,
   127391720725152650083511609060455612416, 373776737506583531887366397457143431168,
   901751212782819217578862421446940950528, 1757278352654097795186046912413084680192,
   2696281874184257965081458786319057551360, 3134485767560304742791290024023587553280,
   2593988433774263325971779478137092440064, 1361129467683753853853498429727072845824,
   340282366920938463463374607431768211456]

private def uNumPoly (n : ℕ) : List ℤ :=
  listMul (listPowFuel 7 [0, 1] (n + 1)) (listPowFuel 7 [1, 2, 4, 8] (13 + 2 * n))

private lemma evalIntList_uNumPoly (n : ℕ) :
    evalIntList (uNumPoly n) zSeries =
      zSeries ^ (n + 1) * (1 + 2 * zSeries) ^ (13 + 2 * n) *
        (1 + 4 * zSeries ^ 2) ^ (13 + 2 * n) := by
  have h1 : evalIntList [0, 1] zSeries = zSeries := by
    simp [evalIntList_cons, evalIntList_nil]
  have h2 : evalIntList [1, 2, 4, 8] zSeries = (1 + 2 * zSeries) * (1 + 4 * zSeries ^ 2) := by
    simp only [evalIntList_cons, evalIntList_nil, map_one, map_ofNat, mul_zero, add_zero]
    change (1 : PowerSeries ℤ) + zSeries * (2 + zSeries * (4 + zSeries * 8)) =
      (1 + 2 * zSeries) * (1 + 4 * zSeries ^ 2)
    ring
  rw [uNumPoly, evalIntList_listMul, evalIntList_listPowFuel, evalIntList_listPowFuel, h1, h2,
    mul_pow, mul_assoc]

private lemma ASeries_mul_xSeries_pow_alg {R : Type*} [CommRing R]
    (A x z z4 : R) (k n : ℕ)
    (hA : A * (1 - 2 * z) ^ k * (1 + 2 * z4) ^ 12 = z * (1 - 2 * z4) ^ 12)
    (hx : x * (1 - 2 * z) ^ 2 = z) :
    (A * x ^ n) * (1 + 2 * z4) ^ 12 *
        ((1 - 2 * z) * (1 + 2 * z) * (1 + 4 * z ^ 2)) ^ (k + 2 * n) =
      (1 - 2 * z4) ^ 12 *
        (z ^ (n + 1) * (1 + 2 * z) ^ (k + 2 * n) * (1 + 4 * z ^ 2) ^ (k + 2 * n)) := by
  have hlhs1 : ((1 - 2 * z) * (1 + 2 * z) * (1 + 4 * z ^ 2)) ^ (k + 2 * n) =
      (1 - 2 * z) ^ k * ((1 - 2 * z) ^ 2) ^ n *
        (1 + 2 * z) ^ (k + 2 * n) * (1 + 4 * z ^ 2) ^ (k + 2 * n) := by
    rw [mul_pow, mul_pow, pow_add (1 - 2 * z) k (2 * n), pow_mul (1 - 2 * z) 2 n]
  have hlhs2 : (x * (1 - 2 * z) ^ 2) ^ n = x ^ n * ((1 - 2 * z) ^ 2) ^ n := mul_pow _ _ _
  calc (A * x ^ n) * (1 + 2 * z4) ^ 12 *
        ((1 - 2 * z) * (1 + 2 * z) * (1 + 4 * z ^ 2)) ^ (k + 2 * n)
      = (A * (1 - 2 * z) ^ k * (1 + 2 * z4) ^ 12) *
          (x ^ n * ((1 - 2 * z) ^ 2) ^ n) *
          (1 + 2 * z) ^ (k + 2 * n) * (1 + 4 * z ^ 2) ^ (k + 2 * n) := by
        rw [hlhs1]; ring
    _ = (z * (1 - 2 * z4) ^ 12) * z ^ n *
          (1 + 2 * z) ^ (k + 2 * n) * (1 + 4 * z ^ 2) ^ (k + 2 * n) := by
        rw [← hlhs2, hA, hx]
    _ = (1 - 2 * z4) ^ 12 *
          (z ^ (n + 1) * (1 + 2 * z) ^ (k + 2 * n) * (1 + 4 * z ^ 2) ^ (k + 2 * n)) := by
        rw [pow_succ']; ring

private lemma ASeries_mul_xSeries_pow_rel (n : ℕ) :
    (ASeries * xSeries ^ n) *
        (1 + 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        (1 - 16 * zSeries ^ 4) ^ (13 + 2 * n) =
      (1 - 2 * PowerSeries.expand 4 (NeZero.ne 4) zSeries) ^ 12 *
        evalIntList (uNumPoly n) zSeries := by
  rw [evalIntList_uNumPoly, ← one_sub_two_z_mul_one_add_two_z_mul_one_add_four_z_sq]
  exact ASeries_mul_xSeries_pow_alg ASeries xSeries zSeries
    (PowerSeries.expand 4 (NeZero.ne 4) zSeries) 13 n ASeries_mul_eq_zSeries
    xSeries_mul_one_sub_two_z_sq

/-- Explicit polynomial formula for $U(1)$ in powers of $x$. -/
theorem UOp_one_eq : UOp 1 = evalIntList u0Coeffs xSeries := by
  rw [UOp_def, mul_one]
  simpa using u4_eq_evalIntList_of_rel (ASeries * xSeries ^ 0) 10 (uNumPoly 0) u0Coeffs
    (by decide) (by decide) (ASeries_mul_xSeries_pow_rel 0) (by decide)

/-- Explicit polynomial formula for $U(x)$ in powers of $x$. -/
theorem UOp_xSeries_eq : UOp xSeries = evalIntList u1Coeffs xSeries := by
  rw [UOp_def]
  simpa using u4_eq_evalIntList_of_rel (ASeries * xSeries ^ 1) 12 (uNumPoly 1) u1Coeffs
    (by decide) (by decide) (ASeries_mul_xSeries_pow_rel 1) (by decide)

/-- Explicit polynomial formula for $U(x^2)$ in powers of $x$. -/
theorem UOp_xSeries_sq_eq : UOp (xSeries ^ 2) = evalIntList u2Coeffs xSeries := by
  rw [UOp_def]
  exact u4_eq_evalIntList_of_rel (ASeries * xSeries ^ 2) 14 (uNumPoly 2) u2Coeffs
    (by decide) (by decide) (ASeries_mul_xSeries_pow_rel 2) (by decide)

/-- Explicit polynomial formula for $U(x^3)$ in powers of $x$. -/
theorem UOp_xSeries_cube_eq : UOp (xSeries ^ 3) = evalIntList u3Coeffs xSeries := by
  rw [UOp_def]
  exact u4_eq_evalIntList_of_rel_split (ASeries * xSeries ^ 3) 16 (uNumPoly 3) u3Coeffs
    (by decide) (by decide) (ASeries_mul_xSeries_pow_rel 3) (by decide)

/-- Base $2$-adic valuation bounds for $U(x^n)$ ($0 \le n \le 3$). -/
theorem UOp_xSeries_pow_base :
    (∀ r ∈ Finset.Icc 1 20, (2 : ℤ) ^ ((4 * r - 1) / 2) ∣ u0Coeffs.getD r 0) ∧
      (∀ r ∈ Finset.Icc 1 24, (2 : ℤ) ^ ((8 * r - 5) / 4 + 3) ∣ u1Coeffs.getD r 0) ∧
      (∀ r ∈ Finset.Icc 1 28, (2 : ℤ) ^ ((8 * r - 5) / 4 + 1) ∣ u2Coeffs.getD r 0) ∧
      (∀ r ∈ Finset.Icc 1 32, (2 : ℤ) ^ ((4 * r - 4) / 2) ∣ u3Coeffs.getD r 0) := by
  decide

end Papers.arxiv_2207_06712
