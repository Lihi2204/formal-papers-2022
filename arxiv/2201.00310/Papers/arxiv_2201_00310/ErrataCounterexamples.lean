module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2201_00310.Curve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Proof-Step Discrepancies in `arXiv:2201.00310v1`

This module formalizes compiling genuine-carrier counterexamples on `familyCurveRat`,
`familyCurveMod`, and `ℤ` for four proof-step discrepancies in `arXiv:2201.00310v1` under
standard Lean axioms:

* `erratum_l3_mod12_counterexample`: Lemma `\ref{l3}` (`main.tex:298-306`), showing that
  `(m, p, q) = (66, 5, 7)` with `k₁ = 1, k = 1` satisfies all standing hypotheses of Theorem
  `\ref{thm1}` and both `\eqref{qq} ≡ 0 (mod 12)` and `12 ∣ (2 + 64 * k₁)^4`, yet
  `¬ 12 ∣ (2 + 64 * k₁)` and `2 * k₁ % 6 ≠ 5`.
* `erratum_l5_even_x_mod4_counterexample`: Lemma `\ref{l5}` (`main.tex:434`), showing that
  at `(m, p, q) = (2, 3, 5)` and `A_2 = (0, 15)` on `familyCurveRat 2 3 5`, `x = 0` is even
  and the cleared-denominator form of `\eqref{eq21}` satisfies `LHS ≡ RHS (mod 4)`, yet
  `m = 2 ≢ 0 (mod 4)`.
* `erratum_l7_six_mul_x_formula_counterexample`, `erratum_l7_equ_counterexample_mod_thirteen`,
  `erratum_l7_eq4_mod4_counterexample`, `erratum_l7_odd_x_y_even_noninvertible_mod_eight`, and
  `erratum_l7_odd_x_y_even_witness`: Lemma `\ref{l7}` (`main.tex:450, 464-483, 513-526`),
  disproving the `(x'' - x)^2` denominator in `x(6 • P)`, evaluating `\eqref{equ}` on the
  order-7 point `(0, 2)` of `familyCurveMod 2 3 5 13` (giving `7 ≠ 0` vs `0 = 0` after the
  `4 * x' * y'^2` correction), checking `\eqref{eq4}` mod 4 at `(0, 15)` for `(2, 3, 5)`, and
  proving `16 ∣ 4 * y^2` when `x` is odd and `m % 4 = 2` (with concrete curve witness
  `(7, 54)` on `familyCurveRat 2 3 17`).
* `erratum_le1_doubling_identity_counterexample`: Lemma `\ref{le1}` (`main.tex:643`), showing
  at `(m, p, q) = (66, 7, 23)` and `B = (6, 1)` on `familyCurveRat 66 7 23` (where
  `x(2 • B) = 4511364 ∈ ℤ`) that the displayed RHS in `main.tex:643` fails while the exact
  identity `(x^2 + m^2)^2 = 4 * (x' * (x^3 - m^2 * x + (p * q)^2) + 2 * (p * q)^2 * x)` holds.

## Source correspondence

* Lemma `\ref{l3}` (`main.tex:298-306`): `erratum_l3_mod12_counterexample`.
* Lemma `\ref{l5}` (`main.tex:434`): `erratum_l5_even_x_mod4_counterexample`.
* Lemma `\ref{l7}` (`main.tex:450, 464-483, 513-526`):
  `erratum_l7_six_mul_x_formula_counterexample`, `erratum_l7_equ_counterexample_mod_thirteen`,
  `erratum_l7_eq4_mod4_counterexample`, `erratum_l7_odd_x_y_even_noninvertible_mod_eight`,
  `erratum_l7_odd_x_y_even_witness`.
* Lemma `\ref{le1}` (`main.tex:643`): `erratum_le1_doubling_identity_counterexample`.
-/

public section

namespace Papers.arxiv_2201_00310

section LemmaL3

/-- Counterexample showing that for `(m, p, q) = (66, 5, 7)` with `k₁ = 1` and `k = 1`, all
standing parameters satisfy the hypotheses and both `(2 + 64 * k₁)^4 + 96 * k^2 * (2 + 64 * k₁)^2
- 768 * k^4 - 48 * p^2 * q^2 * k` and `(2 + 64 * k₁)^4` are divisible by `12`, yet `12` does not
divide `2 + 64 * k₁` and `2 * k₁ % 6 ≠ 5`. -/
theorem erratum_l3_mod12_counterexample :
    0 < (66 : ℤ) ∧ ¬ (4 : ℤ) ∣ 66 ∧ (66 : ℤ) % 64 = 2 ∧
      Nat.Prime 5 ∧ Nat.Prime 7 ∧ (5 : ℕ) ≠ 7 ∧ ¬ (5 : ℤ) ∣ 66 ∧ ¬ (7 : ℤ) ∣ 66 ∧
      (familyCurveRat 66 5 7).IsElliptic ∧ (2 + 64 * (1 : ℤ) = 66) ∧
      (12 : ℤ) ∣ (2 + 64 * (1 : ℤ)) ^ 4 + 96 * (1 : ℤ) ^ 2 * (2 + 64 * (1 : ℤ)) ^ 2 -
        768 * (1 : ℤ) ^ 4 - 48 * 5 ^ 2 * 7 ^ 2 * (1 : ℤ) ∧
      (12 : ℤ) ∣ (2 + 64 * (1 : ℤ)) ^ 4 ∧
      ¬ (12 : ℤ) ∣ (2 + 64 * (1 : ℤ)) ∧ (2 * (1 : ℤ)) % 6 ≠ 5 := by
  refine ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide,
    by decide, by decide, isElliptic_familyCurveRat_of_prime 66 (by decide) (by decide),
    by norm_num, ⟨1611112, by norm_num⟩, ⟨1581228, by norm_num⟩, by decide, by norm_num⟩

end LemmaL3

section LemmaL5

/-- Counterexample showing that for `(m, p, q) = (2, 3, 5)` and `P = pointA 2 3 5 ... = (0, 15)`
on `familyCurveRat 2 3 5`, all standing hypotheses hold, `x = 0` is even, and the
cleared-denominator 5-torsion equation satisfies `LHS ≡ RHS [ZMOD 4]`, yet `¬ (4 : ℤ) ∣ 2`. -/
theorem erratum_l5_even_x_mod4_counterexample :
    let m : ℤ := 2
    let p : ℕ := 3
    let q : ℕ := 5
    let x : ℤ := 0
    let y : ℤ := 15
    let P := pointA m p q (by decide) (by decide)
    let N : ℤ := x ^ 4 + m ^ 4 + 2 * m ^ 2 * x ^ 2 - 8 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * x
    let lhs : ℤ :=
      N ^ 4 + 256 * m ^ 4 * y ^ 8 + 32 * m ^ 2 * y ^ 4 * N ^ 2 -
        512 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * y ^ 6 * N
    let rhsCleared : ℤ :=
      16 * x * y ^ 2 *
        (-8 * y ^ 4 - (3 * x ^ 2 - m ^ 2) * (N - 4 * x * y ^ 2)) ^ 2
    0 < m ∧ ¬ (4 : ℤ) ∣ m ∧ m % 64 = 2 ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ (p : ℤ) ∣ m ∧ ¬ (q : ℤ) ∣ m ∧
      (familyCurveRat m p q).IsElliptic ∧ P.xCoord = (x : ℚ) ∧ P.yCoord = (y : ℚ) ∧
      (familyCurveRat m p q).toAffine.Nonsingular (x : ℚ) (y : ℚ) ∧ (2 : ℤ) ∣ x ∧
      (rhsCleared : ℚ) =
        256 * (x : ℚ) * (y : ℚ) ^ 6 *
          (-2 * (y : ℚ) ^ 2 - (3 * (x : ℚ) ^ 2 - (m : ℚ) ^ 2) *
            ((N : ℚ) / (4 * (y : ℚ) ^ 2) - (x : ℚ))) ^ 2 ∧
      (4 : ℤ) ∣ lhs - rhsCleared ∧ ¬ (4 : ℤ) ∣ m ∧ m % 4 ≠ 0 := by
  intro m p q x y P N lhs rhsCleared
  refine ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide,
    by decide, by decide, isElliptic_familyCurveRat_of_prime m (by decide) (by decide),
    ?_, ?_, ?_, by decide, ?_, ?_, by decide, by norm_num⟩
  · simp only [P, pointA_def, WeierstrassCurve.Affine.Point.xCoord_some, x]
    norm_num
  · simp only [P, pointA_def, WeierstrassCurve.Affine.Point.yCoord_some, y]
    norm_num
  · exact (nonsingular_familyCurveRat_iff (by decide) (by decide) 0 15).mpr (by norm_num)
  · norm_num [x, y, m, p, q, N, rhsCleared]
  · dsimp [lhs, rhsCleared, N, m, p, q, x, y]
    decide

end LemmaL5

section LemmaL7

/-- Counterexample for the `x`-coordinate of `6 • P`: for `P = pointA 2 3 5 ... = (0, 15)` on
`familyCurveRat 2 3 5`, writing `2 • P = .some x' y'` and `4 • P = .some x'' y''` (with
`x' ≠ x''` and `x'' ≠ 0`), `(6 • P).xCoord` differs from `(y'' - y')^2 / (x'' - 0)^2 - x' - x''`,
whereas it equals `(y'' - y')^2 / (x'' - x')^2 - x' - x''`. -/
theorem erratum_l7_six_mul_x_formula_counterexample :
    let P := pointA 2 3 5 (by decide) (by decide)
    ∃ (x' y' : ℚ) (h2 : (familyCurveRat 2 3 5).toAffine.Nonsingular x' y')
      (x'' y'' : ℚ) (h4 : (familyCurveRat 2 3 5).toAffine.Nonsingular x'' y''),
      2 • P = .some x' y' h2 ∧ 4 • P = .some x'' y'' h4 ∧
      x' ≠ x'' ∧ x'' ≠ 0 ∧ 6 • P ≠ 0 ∧
      (6 • P).xCoord ≠ (y'' - y') ^ 2 / (x'' - 0) ^ 2 - x' - x'' ∧
      (6 • P).xCoord = (y'' - y') ^ 2 / (x'' - x') ^ 2 - x' - x'' := by
  intro P
  let x' : ℚ := 4 / 225
  let y' : ℚ := -50617 / 3375
  have h2ns : (familyCurveRat 2 3 5).toAffine.Nonsingular x' y' := by
    rw [nonsingular_familyCurveRat_iff (by decide) (by decide)]
    norm_num [x', y']
  have h2eq : 2 • P = .some x' y' h2ns := by
    dsimp [P]
    rw [pointA_def, two_nsmul_eq_some_iff]
    refine ⟨by norm_num [y'], by norm_num [x'], by norm_num [x', y']⟩
  have h4ne : 4 • P ≠ 0 := by
    rw [show (4 : ℕ) • P = 2 • (2 • P) by rw [← mul_nsmul], h2eq]
    intro h0; rw [two_nsmul_some_eq_zero_iff] at h0; norm_num [y'] at h0
  obtain ⟨x'', y'', h4ns, h4eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero h4ne
  have h22 : 2 • (.some x' y' h2ns : (familyCurveRat 2 3 5).toAffine.Point) =
      .some x'' y'' h4ns := by
    rw [← h2eq, ← h4eq, ← mul_nsmul]
  obtain ⟨_, hx''_eq, hy''_eq⟩ := two_nsmul_some_coords h22
  have hx'_pos : (0 : ℚ) < x' := by norm_num [x']
  have hx''_neg : x'' < 0 := by rw [hx''_eq]; norm_num [x', y']
  have hne_x : x' ≠ x'' := ne_of_gt (lt_trans hx''_neg hx'_pos)
  have hx''_ne : x'' ≠ 0 := ne_of_lt hx''_neg
  have h6eq : 6 • P = .some x' y' h2ns + .some x'' y'' h4ns := by
    rw [show (6 : ℕ) • P = 2 • P + 4 • P by rw [← add_nsmul], h2eq, h4eq]
  have h6_ne : 6 • P ≠ 0 := by
    rw [h6eq, WeierstrassCurve.Affine.Point.add_of_X_ne hne_x]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have h6_x : (6 • P).xCoord = (y'' - y') ^ 2 / (x'' - x') ^ 2 - x' - x'' := by
    rw [h6eq, WeierstrassCurve.Affine.Point.add_of_X_ne hne_x,
      WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_X_ne hne_x]
    simp only [familyCurveRat_a₁, familyCurveRat_a₂]
    have hsub : x' - x'' ≠ 0 := sub_ne_zero.mpr hne_x
    have hsub' : x'' - x' ≠ 0 := sub_ne_zero.mpr hne_x.symm
    field_simp [hsub, hsub']; ring
  have hy'_neg : y' < 0 := by norm_num [y']
  have hy''_pos : 0 < y'' := by
    rw [hy''_eq]
    have h1 : (0 : ℚ) < -y' := by norm_num [y']
    have h2 : (3 * x' ^ 2 - (2 : ℚ) ^ 2) / (2 * y') > 0 := by norm_num [x', y']
    have h3 : x'' - x' < 0 := sub_neg.mpr (lt_trans hx''_neg hx'_pos)
    nlinarith
  have hy_ne : y'' - y' ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans hy'_neg hy''_pos))
  have hsq_ne : (x'' - x') ^ 2 ≠ (x'' - 0) ^ 2 := by
    intro hsq
    have hdiff : ((x'' - x') - (x'' - 0)) * ((x'' - x') + (x'' - 0)) = 0 := by
      linear_combination hsq
    have hf1 : (x'' - x') - (x'' - 0) ≠ 0 := by
      rw [show (x'' - x') - (x'' - 0) = -x' by ring]
      exact neg_ne_zero.mpr (ne_of_gt hx'_pos)
    have hf2 : (x'' - x') + (x'' - 0) ≠ 0 := by
      rw [show (x'' - x') + (x'' - 0) = 2 * x'' - x' by ring]
      linarith
    exact absurd (mul_eq_zero.mp hdiff) (not_or.mpr ⟨hf1, hf2⟩)
  have h6_ne_wrong : (6 • P).xCoord ≠ (y'' - y') ^ 2 / (x'' - 0) ^ 2 - x' - x'' := by
    rw [h6_x]
    intro heq
    have hdiv : (y'' - y') ^ 2 / (x'' - x') ^ 2 = (y'' - y') ^ 2 / (x'' - 0) ^ 2 := by
      linear_combination heq
    have hdx : (x'' - x') ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne_x.symm)
    have hd0 : (x'' - 0) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hx''_ne])
    field_simp [hdx, hd0] at hdiv
    exact hsq_ne hdiv.symm
  exact ⟨x', y', h2ns, x'', y'', h4ns, h2eq, h4eq, hne_x, hx''_ne, h6_ne, h6_ne_wrong, h6_x⟩

/-- Counterexample on `familyCurveMod 2 3 5 13`: the order-7 point `P = (0, 2)` satisfies the
7-torsion polynomial relation only after replacing `4 * x * y'^2` by `4 * x' * y'^2`; with
`4 * x * y'^2`, the polynomial evaluates to `7 ≠ 0` in `ZMod 13`. -/
theorem erratum_l7_equ_counterexample_mod_thirteen :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let m : ZMod 13 := 2
    let p : ZMod 13 := 3
    let q : ZMod 13 := 5
    let x : ZMod 13 := 0
    let y : ZMod 13 := 2
    (familyCurveMod 2 3 5 13).IsElliptic ∧
      ∃ (hP : (familyCurveMod 2 3 5 13).toAffine.Nonsingular x y),
        let P : (familyCurveMod 2 3 5 13).toAffine.Point := .some x y hP
        P ≠ 0 ∧ 7 • P = 0 ∧
        ∃ (x' y' : ZMod 13) (h2 : (familyCurveMod 2 3 5 13).toAffine.Nonsingular x' y')
          (x'' y'' : ZMod 13) (h4 : (familyCurveMod 2 3 5 13).toAffine.Nonsingular x'' y''),
          2 • P = .some x' y' h2 ∧ 4 • P = .some x'' y'' h4 ∧
          let N : ZMod 13 := x ^ 4 + m ^ 4 + 2 * m ^ 2 * x ^ 2 - 8 * p ^ 2 * q ^ 2 * x
          let M : ZMod 13 := x' ^ 4 + m ^ 4 + 2 * m ^ 2 * x' ^ 2 - 8 * p ^ 2 * q ^ 2 * x'
          let D : ZMod 13 := M - 4 * x * y' ^ 2
          let D' : ZMod 13 := M - 4 * x' * y' ^ 2
          let lhsPaper : ZMod 13 :=
            16 * y ^ 2 * y' ^ 4 * (4 * y' ^ 2 + (3 * x' ^ 2 - m ^ 2) * (x'' - x')) ^ 2 -
              D ^ 2 * (y' ^ 2 * N + y ^ 2 * M)
          let rhsPaper : ZMod 13 := 4 * x * y ^ 2 * y' ^ 2 * D ^ 2
          let lhsRepaired : ZMod 13 :=
            16 * y ^ 2 * y' ^ 4 * (4 * y' ^ 2 + (3 * x' ^ 2 - m ^ 2) * (x'' - x')) ^ 2 -
              D' ^ 2 * (y' ^ 2 * N + y ^ 2 * M)
          let rhsRepaired : ZMod 13 := 4 * x * y ^ 2 * y' ^ 2 * D' ^ 2
          lhsPaper = 7 ∧ rhsPaper = 0 ∧ lhsPaper ≠ rhsPaper ∧
            lhsRepaired = 0 ∧ rhsRepaired = 0 ∧ lhsRepaired = rhsRepaired := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hΔ : (familyCurveMod 2 3 5 13).Δ ≠ 0 := by rw [familyCurveMod_Δ]; decide
  have hEll : (familyCurveMod 2 3 5 13).IsElliptic :=
    (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hP : (familyCurveMod 2 3 5 13).toAffine.Nonsingular (0 : ZMod 13) 2 := by
    rw [nonsingular_familyCurveMod_iff_of_Δ_ne_zero hΔ]; decide
  let P : (familyCurveMod 2 3 5 13).toAffine.Point := .some 0 2 hP
  have h2ns : (familyCurveMod 2 3 5 13).toAffine.Nonsingular (1 : ZMod 13) 12 := by
    rw [nonsingular_familyCurveMod_iff_of_Δ_ne_zero hΔ]; decide
  have h4ns : (familyCurveMod 2 3 5 13).toAffine.Nonsingular (8 : ZMod 13) 4 := by
    rw [nonsingular_familyCurveMod_iff_of_Δ_ne_zero hΔ]; decide
  have hnegY : ∀ a b : ZMod 13, (familyCurveMod 2 3 5 13).toAffine.negY a b = -b := fun _ _ ↦ by
    simp only [WeierstrassCurve.Affine.negY, familyCurveMod_a₁, familyCurveMod_a₃, zero_mul,
      sub_zero]
  have haddX : ∀ a₁ a₂ s : ZMod 13,
      (familyCurveMod 2 3 5 13).toAffine.addX a₁ a₂ s = s ^ 2 - a₁ - a₂ := fun _ _ _ ↦ by
    simp only [WeierstrassCurve.Affine.addX, familyCurveMod_a₁, familyCurveMod_a₂]; ring
  have haddY : ∀ a₁ a₂ b₁ s : ZMod 13,
      (familyCurveMod 2 3 5 13).toAffine.addY a₁ a₂ b₁ s =
        -(s * (s ^ 2 - a₁ - a₂ - a₁) + b₁) := fun _ _ _ _ ↦ by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hnegY,
      WeierstrassCurve.Affine.addX, familyCurveMod_a₁, familyCurveMod_a₂]
    ring
  have h2P : 2 • P = .some (1 : ZMod 13) 12 h2ns := by
    have hny : (2 : ZMod 13) ≠ (familyCurveMod 2 3 5 13).toAffine.negY 0 2 := by
      rw [hnegY]; decide
    have hslope : (familyCurveMod 2 3 5 13).toAffine.slope 0 0 (2 : ZMod 13) 2 = 12 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny, hnegY]
      simp only [familyCurveMod_a₁, familyCurveMod_a₂, familyCurveMod_a₄]
      rw [div_eq_iff (by decide)]; decide
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hny,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [haddX, hslope]; decide, by rw [haddY, hslope]; decide⟩
  have h4P : 4 • P = .some (8 : ZMod 13) 4 h4ns := by
    have hny : (12 : ZMod 13) ≠ (familyCurveMod 2 3 5 13).toAffine.negY 1 12 := by
      rw [hnegY]; decide
    have hslope : (familyCurveMod 2 3 5 13).toAffine.slope 1 1 (12 : ZMod 13) 12 = 7 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny, hnegY]
      simp only [familyCurveMod_a₁, familyCurveMod_a₂, familyCurveMod_a₄]
      rw [div_eq_iff (by decide)]; decide
    rw [show (4 : ℕ) • P = 2 • (2 • P) by rw [← mul_nsmul], h2P, two_nsmul,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hny,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [haddX, hslope]; decide, by rw [haddY, hslope]; decide⟩
  have h6P : 6 • P = -P := by
    have hxne : (1 : ZMod 13) ≠ 8 := by decide
    have hslope : (familyCurveMod 2 3 5 13).toAffine.slope (1 : ZMod 13) 8 12 4 = 10 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, div_eq_iff (by decide)]; decide
    rw [show (6 : ℕ) • P = 2 • P + 4 • P by rw [← add_nsmul], h2P, h4P,
      WeierstrassCurve.Affine.Point.add_of_X_ne hxne, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by rw [haddX, hslope]; decide, by rw [haddY, hslope, hnegY]; decide⟩
  have h7P : 7 • P = 0 := by
    rw [show (7 : ℕ) • P = 6 • P + P by rw [succ_nsmul], h6P, neg_add_cancel]
  refine ⟨hEll, hP, WeierstrassCurve.Affine.Point.some_ne_zero _, h7P,
    1, 12, h2ns, 8, 4, h4ns, h2P, h4P, ?_⟩
  decide

private lemma dvd_num_and_odd_den_of_rat_eq {q : ℚ} {a : ℤ} {b : ℕ}
    (hb_odd : b % 2 = 1) (hq : q = ((4 * a : ℤ) : ℚ) / ((b : ℕ) : ℚ)) :
    (4 : ℤ) ∣ q.num ∧ ¬ 2 ∣ q.den := by
  have hb_ne : b ≠ 0 := by omega
  have hbQ : ((b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((4 * a * (q.den : ℤ) : ℤ) : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = ((4 * a : ℤ) : ℚ) / ((b : ℕ) : ℚ) :=
      (Rat.num_div_den q).trans hq
    field_simp [hbQ, hdenQ] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hZ : q.num * (b : ℤ) = 4 * a * (q.den : ℤ) := Int.cast_injective hcast
  have hdvd_nat : q.den ∣ q.num.natAbs * b := by
    have h1 : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨4 * a, by linarith⟩
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h1
  have hdvd_b : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hden_odd : ¬ 2 ∣ q.den := fun h2 ↦ by
    have h2b : 2 ∣ b := h2.trans hdvd_b
    omega
  have h4_dvd : (4 : ℤ) ∣ q.num * (b : ℤ) := ⟨a * (q.den : ℤ), by linarith⟩
  have hnum_dvd : (4 : ℤ) ∣ q.num := by
    have hmod : (q.num * (b : ℤ)) % 4 = 0 := Int.emod_eq_zero_of_dvd h4_dvd
    have hbm : (b : ℤ) % 4 = 1 ∨ (b : ℤ) % 4 = 3 := by omega
    have hprod : (q.num % 4 * ((b : ℤ) % 4)) % 4 = 0 := by
      simpa [Int.mul_emod] using hmod
    rcases hbm with hb | hb <;> rw [hb] at hprod <;> omega
  exact ⟨hnum_dvd, hden_odd⟩

/-- Counterexample showing that at `(m, p, q) = (2, 3, 5)` and `P = pointA 2 3 5 ... = (0, 15)`
(`x` even), `-(x'^4 + m^4 + 2 m^2 x'^2)^2 * (y'^2 (x^4 + m^4 + 2 m^2 x^2) + y^2 (x'^4 + m^4 +
2 m^2 x'^2))` is divisible by `4` both in `ℤ_{(2)}` at `2 • P = (x', y')` and in `ℤ` for any
integer `(x'₀, y'₀)` with `2 ∣ x'₀`, yet `¬ (4 : ℤ) ∣ 2`. -/
theorem erratum_l7_eq4_mod4_counterexample :
    let m : ℤ := 2
    let p : ℕ := 3
    let q : ℕ := 5
    let x : ℤ := 0
    let y : ℤ := 15
    let P := pointA m p q (by decide) (by decide)
    0 < m ∧ ¬ (4 : ℤ) ∣ m ∧ m % 64 = 2 ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ (p : ℤ) ∣ m ∧ ¬ (q : ℤ) ∣ m ∧
      (familyCurveRat m p q).IsElliptic ∧
      P.xCoord = (x : ℚ) ∧ P.yCoord = (y : ℚ) ∧ (2 : ℤ) ∣ x ∧
      (∃ (x' y' : ℚ) (h2 : (familyCurveRat m p q).toAffine.Nonsingular x' y'),
        2 • P = .some x' y' h2 ∧
        let eq4Q : ℚ :=
          -(x' ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x' ^ 2) ^ 2 *
            (y' ^ 2 * ((x : ℚ) ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * (x : ℚ) ^ 2) +
              (y : ℚ) ^ 2 * (x' ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x' ^ 2))
        (4 : ℤ) ∣ eq4Q.num ∧ ¬ 2 ∣ eq4Q.den) ∧
      (∀ x'₀ y'₀ : ℤ, (2 : ℤ) ∣ x'₀ →
        (4 : ℤ) ∣ -(x'₀ ^ 4 + m ^ 4 + 2 * m ^ 2 * x'₀ ^ 2) ^ 2 *
          (y'₀ ^ 2 * (x ^ 4 + m ^ 4 + 2 * m ^ 2 * x ^ 2) +
            y ^ 2 * (x'₀ ^ 4 + m ^ 4 + 2 * m ^ 2 * x'₀ ^ 2))) ∧
      ¬ (4 : ℤ) ∣ m ∧ m % 4 ≠ 0 := by
  intro m p q x y P
  refine ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide,
    by decide, by decide, isElliptic_familyCurveRat_of_prime m (by decide) (by decide),
    ?_, ?_, by decide, ?_, ?_, by decide, by norm_num⟩
  · simp only [P, pointA_def, WeierstrassCurve.Affine.Point.xCoord_some, x]; norm_num
  · simp only [P, pointA_def, WeierstrassCurve.Affine.Point.yCoord_some, y]; norm_num
  · let x' : ℚ := 4 / 225
    let y' : ℚ := -50617 / 3375
    have h2ns : (familyCurveRat m p q).toAffine.Nonsingular x' y' := by
      rw [nonsingular_familyCurveRat_iff (by decide) (by decide)]
      norm_num [m, p, q, x', y']
    have h2eq : 2 • P = .some x' y' h2ns := by
      dsimp [P]
      rw [pointA_def, two_nsmul_eq_some_iff]
      refine ⟨by norm_num [y'], by norm_num [m, p, q, x'], by norm_num [m, x', y']⟩
    refine ⟨x', y', h2ns, h2eq, ?_⟩
    let A : ℤ := 16 + 225 ^ 4 + 8 * 225 ^ 2
    let num4 : ℤ := -(1024 * A ^ 2 * (50617 ^ 2 * 225 ^ 4 + 225 * 3375 ^ 2 * A))
    have hrat :
        -(x' ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x' ^ 2) ^ 2 *
          (y' ^ 2 * ((x : ℚ) ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * (x : ℚ) ^ 2) +
            (y : ℚ) ^ 2 * (x' ^ 4 + (m : ℚ) ^ 4 + 2 * (m : ℚ) ^ 2 * x' ^ 2)) =
          ((4 * num4 : ℤ) : ℚ) / (((3375 ^ 2 * 225 ^ 12 : ℕ) : ℕ) : ℚ) := by
      dsimp [num4, A, x', y', m, x, y]
      ring
    exact dvd_num_and_odd_den_of_rat_eq (by decide) hrat
  · intro x'₀ y'₀ ⟨k, hk⟩
    subst hk
    refine ⟨-(k ^ 4 + 1 + 2 * k ^ 2) ^ 2 *
      (1024 * (y'₀ ^ 2 + 225 * (k ^ 4 + 1 + 2 * k ^ 2))), ?_⟩
    dsimp [m, x, y]
    ring

/-- For any integers `x, y, m` and odd primes `p, q` with `m % 4 = 2`, if `x` is odd and
`y^2 = x^3 - m^2 x + (p * q)^2`, then `y` is even and `16 ∣ 4 * y^2`, so `4 * y^2` is zero and
non-invertible modulo `8`. -/
theorem erratum_l7_odd_x_y_even_noninvertible_mod_eight
    {x y m : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hm4 : m % 4 = 2) (hx : ¬ (2 : ℤ) ∣ x)
    (hcur : y ^ 2 = x ^ 3 - m ^ 2 * x + ((p : ℤ) * (q : ℤ)) ^ 2) :
    (2 : ℤ) ∣ y ∧ (16 : ℤ) ∣ 4 * y ^ 2 ∧
      ((4 * y ^ 2 : ℤ) : ZMod 8) = 0 ∧ ¬ IsUnit ((4 * y ^ 2 : ℤ) : ZMod 8) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  let a : ℤ := x / 2
  let b : ℤ := m / 2
  let u : ℤ := (p : ℤ) / 2
  let v : ℤ := (q : ℤ) / 2
  have hx_eq : x = 2 * a + 1 := by omega
  have hm_eq : m = 2 * b := by omega
  have hp_eq : (p : ℤ) = 2 * u + 1 := by omega
  have hq_eq : (q : ℤ) = 2 * v + 1 := by omega
  have hy_sq_even : y ^ 2 % 2 = 0 := by
    have hpar : y ^ 2 =
        2 * (4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 2 * b ^ 2 * (2 * a + 1) +
          2 * (u + v + 2 * u * v) ^ 2 + 2 * (u + v + 2 * u * v) + 1) := by
      rw [hcur, hx_eq, hm_eq, hp_eq, hq_eq]
      ring
    omega
  have hy_even : (2 : ℤ) ∣ y := by
    let y₀ : ℤ := y / 2
    rcases Int.emod_two_eq_zero_or_one y with h0 | h1
    · exact ⟨y₀, by omega⟩
    · have hy1 : y = 2 * y₀ + 1 := by omega
      have hsq : y ^ 2 = 4 * (y₀ ^ 2 + y₀) + 1 := by rw [hy1]; ring
      omega
  obtain ⟨k, rfl⟩ := hy_even
  have hdvd16 : (16 : ℤ) ∣ 4 * (2 * k) ^ 2 := ⟨k ^ 2, by ring⟩
  have hmod8 : ((4 * (2 * k) ^ 2 : ℤ) : ZMod 8) = 0 := by
    rw [show 4 * (2 * k) ^ 2 = 8 * (2 * k ^ 2) by ring]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul]
  have hnot_unit : ¬ IsUnit ((4 * (2 * k) ^ 2 : ℤ) : ZMod 8) := by
    have _ : Nontrivial (ZMod 8) := ⟨0, 1, by decide⟩
    rw [hmod8]
    exact not_isUnit_zero
  exact ⟨⟨k, rfl⟩, hdvd16, hmod8, hnot_unit⟩

/-- Concrete curve witness for `erratum_l7_odd_x_y_even_noninvertible_mod_eight`: `(7, 54)` is a
nonsingular rational point on `familyCurveRat 2 3 17` satisfying all standing hypotheses, with odd
`x = 7` and even `y = 54`, so `4 * 54^2 = 16 * 729` vanishes modulo `8`. -/
theorem erratum_l7_odd_x_y_even_witness :
    0 < (2 : ℤ) ∧ ¬ (4 : ℤ) ∣ 2 ∧ (2 : ℤ) % 64 = 2 ∧
      Nat.Prime 3 ∧ Nat.Prime 17 ∧ (3 : ℕ) ≠ 17 ∧ ¬ (3 : ℤ) ∣ 2 ∧ ¬ (17 : ℤ) ∣ 2 ∧
      (familyCurveRat 2 3 17).IsElliptic ∧
      (familyCurveRat 2 3 17).toAffine.Nonsingular (7 : ℚ) 54 ∧
      ¬ (2 : ℤ) ∣ 7 ∧ (2 : ℤ) ∣ 54 ∧ (16 : ℤ) ∣ 4 * (54 : ℤ) ^ 2 ∧
      ((4 * (54 : ℤ) ^ 2 : ℤ) : ZMod 8) = 0 ∧
      ¬ IsUnit ((4 * (54 : ℤ) ^ 2 : ℤ) : ZMod 8) := by
  have hns : (familyCurveRat 2 3 17).toAffine.Nonsingular (7 : ℚ) 54 :=
    (nonsingular_familyCurveRat_iff (by decide) (by decide) 7 54).mpr (by norm_num)
  have hres := erratum_l7_odd_x_y_even_noninvertible_mod_eight
    (x := 7) (y := 54) (m := 2) (p := 3) (q := 17)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num)
  exact ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide,
    by decide, by decide, isElliptic_familyCurveRat_of_prime 2 (by decide) (by decide),
    hns, by decide, hres⟩

end LemmaL7

section LemmaLe1

/-- Counterexample showing that for `(m, p, q) = (66, 7, 23)` and `B = (6, 1)` on
`familyCurveRat 66 7 23`, all standing hypotheses hold and `(2 • B).xCoord = 4511364 ∈ ℤ`, yet
`4 * (x' * x^3 - m^2 * x + 25 * p^2 + 50 * p^2 * x)` differs from `(6^2 + 66^2)^2`, while the
exact doubling identity `(x^2 + m^2)^2 = 4 * (x' * (x^3 - m^2 * x + (p * q)^2) + 2 * (p * q)^2 *
x)` holds. -/
theorem erratum_le1_doubling_identity_counterexample :
    let m : ℤ := 66
    let p : ℕ := 7
    let q : ℕ := 23
    let x : ℤ := 6
    let y : ℤ := 1
    let x' : ℤ := 4511364
    0 < m ∧ ¬ (4 : ℤ) ∣ m ∧ m % 64 = 2 ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ (p : ℤ) ∣ m ∧ ¬ (q : ℤ) ∣ m ∧
      (familyCurveRat m p q).IsElliptic ∧
      ∃ (hB : (familyCurveRat m p q).toAffine.Nonsingular (x : ℚ) (y : ℚ)),
        let B : (familyCurveRat m p q).toAffine.Point := .some (x : ℚ) (y : ℚ) hB
        2 • B ≠ 0 ∧ (2 • B).xCoord = (x' : ℚ) ∧
        (x ^ 2 + m ^ 2) ^ 2 ≠
          4 * (x' * x ^ 3 - m ^ 2 * x + 25 * (p : ℤ) ^ 2 +
            50 * (p : ℤ) ^ 2 * x) ∧
        (x ^ 2 + m ^ 2) ^ 2 =
          4 * (x' * (x ^ 3 - m ^ 2 * x + ((p : ℤ) * (q : ℤ)) ^ 2) +
            2 * ((p : ℤ) * (q : ℤ)) ^ 2 * x) := by
  intro m p q x y x'
  refine ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide,
    by decide, by decide, isElliptic_familyCurveRat_of_prime m (by decide) (by decide), ?_⟩
  have hB : (familyCurveRat m p q).toAffine.Nonsingular (x : ℚ) (y : ℚ) := by
    rw [nonsingular_familyCurveRat_iff (by decide) (by decide)]; norm_num [m, p, q, x, y]
  have h2_ne : 2 • (.some (x : ℚ) (y : ℚ) hB : (familyCurveRat m p q).toAffine.Point) ≠ 0 := by
    intro h0; rw [two_nsmul_some_eq_zero_iff] at h0; norm_num [y] at h0
  obtain ⟨x₂, y₂, h2ns, h2eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero h2_ne
  have hx₂ : x₂ = (x' : ℚ) := by
    rw [(two_nsmul_some_coords h2eq).2.1]; norm_num [m, p, q, x, y, x']
  refine ⟨hB, h2_ne, ?_, by norm_num [m, p, x, x'], by norm_num [m, p, q, x, x']⟩
  rw [h2eq, WeierstrassCurve.Affine.Point.xCoord_some, hx₂]

end LemmaLe1

end Papers.arxiv_2201_00310
