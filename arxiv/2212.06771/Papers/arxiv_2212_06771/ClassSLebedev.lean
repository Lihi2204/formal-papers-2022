module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky
public import PaperLib.Analysis.Prestarlike.Basic
public import Papers.arxiv_2212_06771.Defs

/-!
# Odd Lift, Grunsky Inequality, and Lebedev Identities for the Class $\mathcal{S}$

Section 3 Grunsky-coefficient machinery of `arXiv:2212.06771v1` for $f \in \mathcal{S}$
(`Complex.IsSchlicht`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`oddSchlichtLift` (`\eqref{eq-25}`) and its API, odd Grunsky inequalities
(`grunsky_odd_lift_ineq` `\eqref{eq-26}`, `odd_grunsky_sum_four_le_one` `\eqref{eq-27}`), all
six Lebedev identities (`lebedev_a2_eq`, `lebedev_a3_eq`, `lebedev_rel_one`, `lebedev_rel_two`,
`lebedev_a4_eq`, `lebedev_a5_eq`, `\eqref{eq-28}`), reduced formulas `lebedev_a4_eq_reduced` and
`lebedev_a5_eq_reduced`, and `secondHankelDet_three_eq_of_isSchlicht` (`\eqref{eq-q}`).

## Source correspondence (`main.tex`, `arXiv:2212.06771v1`)

* Section 3 (`\label{eq-25}`–`\label{eq-27}`): `oddSchlichtLift` through
  `odd_grunsky_sum_four_le_one`.
* Section 3: `lebedev_a2_eq` through
  `secondHankelDet_three_eq_of_isSchlicht`.

## Formalization notes

* At `main.tex:378`, the authors note that Lebedev's monograph prints $5\omega_{15}^2$ in place of
  $5\omega_{13}^2$ in the fourth identity of `\eqref{eq-28}`; `lebedev_a5_eq` formalizes the
  identity stated in `arXiv:2212.06771v1` with $5\omega_{13}^2$.
-/

public section

namespace Papers.arxiv_2212_06771

/-! ### Odd lift `\eqref{eq-25}` and odd Grunsky bounds `\eqref{eq-26}`–`\eqref{eq-27}` -/

/-- Canonical odd square-root lift $\tilde{f}_2(z) = \sqrt{f(z^2)} \in \mathcal{S}$. -/
noncomputable abbrev oddSchlichtLift (f : ℂ → ℂ) (_hf : Complex.IsSchlicht f) : ℂ → ℂ :=
  Complex.oddSqrtLift f

/-- `oddSchlichtLift f hf` belongs to $\mathcal{S}$ (`Complex.IsSchlicht`). -/
theorem isSchlicht_oddSchlichtLift {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.IsSchlicht (oddSchlichtLift f hf) :=
  hf.isSchlicht_oddSqrtLift

/-- `oddSchlichtLift f hf` is odd on `Metric.ball (0 : ℂ) 1`. -/
theorem oddSchlichtLift_neg {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    oddSchlichtLift f hf (-z) = -oddSchlichtLift f hf z :=
  hf.oddSqrtLift_neg hz

/-- Defining square relation `oddSchlichtLift f hf z ^ 2 = f (z ^ 2)` on the unit disc. -/
theorem oddSchlichtLift_sq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    oddSchlichtLift f hf z ^ 2 = f (z ^ 2) :=
  hf.oddSqrtLift_sq hz

/-- `oddSchlichtLift f hf` vanishes at `0`. -/
theorem oddSchlichtLift_zero {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    oddSchlichtLift f hf 0 = 0 :=
  hf.isSchlicht_oddSqrtLift.map_zero

/-- `oddSchlichtLift f hf` has derivative `1` at `0`. -/
theorem oddSchlichtLift_deriv_zero {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    deriv (oddSchlichtLift f hf) 0 = 1 :=
  hf.isSchlicht_oddSqrtLift.deriv_zero

/-- Uniqueness of the normalized holomorphic square-root lift on `Metric.ball (0 : ℂ) 1`. -/
theorem oddSchlichtLift_unique {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {h' : ℂ → ℂ}
    (hh'd : DifferentiableOn ℂ h' (Metric.ball 0 1)) (hdh'0 : deriv h' 0 = 1)
    (hh'sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h' z ^ 2 = f (z ^ 2)) :
    Set.EqOn h' (oddSchlichtLift f hf) (Metric.ball 0 1) :=
  hf.oddSqrtLift_eq_of_sq hh'd hdh'0 hh'sq

/-- Every even Taylor coefficient $c_{2k}$ of `oddSchlichtLift f hf` at `0` vanishes. -/
theorem oddSchlichtLift_odd_coeff_even {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (k : ℕ) :
    Complex.taylorCoeffZero (oddSchlichtLift f hf) (2 * k) = 0 :=
  Complex.taylorCoeffZero_even_eq_zero_of_odd
    hf.isSchlicht_oddSqrtLift.differentiableOn (fun _ hz ↦ hf.oddSqrtLift_neg hz) k

/-- Vanishing of Grunsky coefficients $\omega_{p,q}$ of `oddSchlichtLift f hf` for odd $p + q$. -/
theorem grunskyCoeff_odd_add_eq_zero {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {p q : ℕ} (hpq : Odd (p + q)) :
    Complex.grunskyCoeff (oddSchlichtLift f hf) p q = 0 :=
  Complex.grunskyCoeff_eq_zero_of_odd_add
    hf.isSchlicht_oddSqrtLift (fun _ hz ↦ hf.oddSqrtLift_neg hz) hpq

/-- Odd Grunsky inequality `\eqref{eq-26}` for `oddSchlichtLift f hf`. -/
theorem grunsky_odd_lift_ineq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {x : ℕ → ℂ}
    (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ))) :
    (∀ q : ℕ, Summable (fun p : ℕ ↦
      Complex.grunskyCoeff (oddSchlichtLift f hf) (2 * p + 1) (2 * q + 1) * x (2 * p + 1))) ∧
    Summable (fun q : ℕ ↦ ((2 * q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ,
      Complex.grunskyCoeff (oddSchlichtLift f hf) (2 * p + 1) (2 * q + 1) * x (2 * p + 1)‖ ^ 2) ∧
    (∑' q : ℕ, ((2 * q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ,
      Complex.grunskyCoeff (oddSchlichtLift f hf) (2 * p + 1) (2 * q + 1) * x (2 * p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) :=
  ⟨Complex.summable_odd_grunsky_row_mul_of_isSchlicht hf.isSchlicht_oddSqrtLift hx,
   Complex.summable_odd_grunsky_ineq_of_isSchlicht hf.isSchlicht_oddSqrtLift hx,
   Complex.tsum_odd_grunsky_ineq_le_of_isSchlicht hf.isSchlicht_oddSqrtLift hx⟩

/-- Four-term odd Grunsky inequality `\eqref{eq-27}`. -/
theorem odd_grunsky_sum_four_le_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.grunskyCoeff (oddSchlichtLift f hf) 1 1‖ ^ 2 +
      3 * ‖Complex.grunskyCoeff (oddSchlichtLift f hf) 1 3‖ ^ 2 +
      5 * ‖Complex.grunskyCoeff (oddSchlichtLift f hf) 1 5‖ ^ 2 +
      7 * ‖Complex.grunskyCoeff (oddSchlichtLift f hf) 1 7‖ ^ 2 ≤ 1 :=
  Complex.odd_grunsky_col1_le_one hf.isSchlicht_oddSqrtLift

/-! ### Lebedev identities `\eqref{eq-28}` and master identity `\eqref{eq-q}` -/

/-- Lebedev's first identity `\eqref{eq-28}`: $a_2 = 2 \omega_{11}$. -/
theorem lebedev_a2_eq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero f 2 = 2 * Complex.grunskyCoeff (oddSchlichtLift f hf) 1 1 :=
  Complex.taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf

/-- Lebedev's second identity `\eqref{eq-28}`: $a_3 = 2 \omega_{13} + 3 \omega_{11}^2$. -/
theorem lebedev_a3_eq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero f 3 = 2 * Complex.grunskyCoeff (oddSchlichtLift f hf) 1 3 +
      3 * Complex.grunskyCoeff (oddSchlichtLift f hf) 1 1 ^ 2 :=
  Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf

/-- Lebedev's fifth identity `\eqref{eq-28}` for $\omega_{33}$. -/
theorem lebedev_rel_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    3 * ω 1 5 - 3 * ω 1 1 * ω 1 3 + ω 1 1 ^ 3 - 3 * ω 3 3 = 0 :=
  Complex.grunsky_oddSqrtLift_rel_three_three hf

/-- Lebedev's sixth identity `\eqref{eq-28}` for $\omega_{35}$. -/
theorem lebedev_rel_two {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    ω 1 7 - ω 3 5 - ω 1 1 * ω 3 3 - ω 1 3 ^ 2 + (1 / 3 : ℂ) * ω 1 1 ^ 4 = 0 :=
  Complex.grunsky_oddSqrtLift_rel_three_five hf

/-- Lebedev's third identity `\eqref{eq-28}` for $a_4$. -/
theorem lebedev_a4_eq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    Complex.taylorCoeffZero f 4 = 2 * ω 3 3 + 8 * ω 1 1 * ω 1 3 + (10 / 3 : ℂ) * ω 1 1 ^ 3 :=
  Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf

/-- Lebedev's fourth identity `\eqref{eq-28}` for $a_5$ (with $5 \omega_{13}^2$). -/
theorem lebedev_a5_eq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    Complex.taylorCoeffZero f 5 = 2 * ω 3 5 + 8 * ω 1 1 * ω 3 3 + 5 * ω 1 3 ^ 2 +
      18 * ω 1 1 ^ 2 * ω 1 3 + (7 / 3 : ℂ) * ω 1 1 ^ 4 :=
  Complex.taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf

/-- Reduced expression for $a_4$: $2\omega_{15} + 6\omega_{11}\omega_{13} + 4\omega_{11}^3$. -/
theorem lebedev_a4_eq_reduced {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    Complex.taylorCoeffZero f 4 = 2 * ω 1 5 + 6 * ω 1 1 * ω 1 3 + 4 * ω 1 1 ^ 3 := by
  dsimp only
  rw [Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf,
    Complex.grunskyCoeff_three_three_oddSqrtLift hf]
  ring

/-- Reduced expression for $a_5$ eliminating $\omega_{33}$ and $\omega_{35}$. -/
theorem lebedev_a5_eq_reduced {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    Complex.taylorCoeffZero f 5 = 2 * ω 1 7 + 6 * ω 1 1 * ω 1 5 + 12 * ω 1 1 ^ 2 * ω 1 3 +
      3 * ω 1 3 ^ 2 + 5 * ω 1 1 ^ 4 := by
  dsimp only
  rw [Complex.taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf,
    Complex.grunskyCoeff_three_five_oddSqrtLift hf,
    Complex.grunskyCoeff_three_three_oddSqrtLift hf]
  ring

/-- Master Grunsky identity `\eqref{eq-q}` for $H_2(3)(f)$ of $f \in \mathcal{S}$. -/
theorem secondHankelDet_three_eq_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
    secondHankelDet f 3 =
      2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6 - 4 * ω 1 5 ^ 2 := by
  intro ω
  rw [secondHankelDet_three, Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf,
    lebedev_a4_eq_reduced hf, lebedev_a5_eq_reduced hf]
  ring

end Papers.arxiv_2212_06771
