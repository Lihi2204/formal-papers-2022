module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, "Matrix Based Adaptive Short
   Block Cipher", arXiv:2212.12300, https://arxiv.org/abs/2212.12300. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_12300.InitialEncoding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depressed Cubic Remarks, Cardano Decoding, and Worked Example (`arXiv:2212.12300`, Sections 7–8)

This module formalizes Sections 7 and 8 (`main.tex:156-234`) of Awnon Bhowmik,
*Matrix Based Adaptive Short Block Cipher* (`arXiv:2212.12300`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **General-to-depressed cubic reduction** (`main.tex:157-161`): `depressed_cubic_reduction` and
  `depressed_cubic_reduction_eq_zero_iff`.
* **Discriminant and non-singularity** (`main.tex:161-170`): connection to Mathlib's `Cubic.discr`,
  the algebraic simplification `encodingCubic_singularity_expr`, unconditional integer
  non-singularity `encodingCubic_discr_ne_zero_int`, the exact real singularity locus
  `t = ±√3 / 27` (`encodingCubic_singularity_iff_real`), and the negative-root witness
  `encodingCubic_neg_singularity_counterexample` documenting the omitted `±` sign in `main.tex:167`.
* **Derivative and strict monotonicity** (`main.tex:224-233`): `hasDerivAt_encodingCubicEval`,
  `deriv_encodingCubicEval_pos_iff`, `strictMonoOn_encodingCubicEval_Ioi`,
  `strictMonoOn_encodingCubicEval_posInt`, and uniqueness of positive integer and real roots.
* **Exact Cardano closed-form decoder** (`main.tex:183-210`): `cardano_substitution_identity`,
  resolvent quadratic roots `cardanoSPlus` and `cardanoSMinus`, `cardanoRoot`, and exact inversion
  `cardanoDecodeReal_encodePair_of_prime`.
* **Worked example** (`main.tex:172-223`): `'A'` (`x = 65`), prime `y = 13`, `n = 78`, `t = 79079`,
  `6t = 474474`, verified for both `decodePairNat` and `cardanoDecodeReal`.
-/

public section

namespace Papers.arxiv_2212_12300

/-! ### Section 7: Depressed Cubic Reduction and Discriminant (`main.tex:156-170`) -/

/-- Substitution `x = u - b / (3a)` converts `a x³ + b x² + c x + d` into `a (u³ + m u + q)`
(`main.tex:157-161`). -/
theorem depressed_cubic_reduction {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) {a : F} (ha : a ≠ 0)
    (b c d u : F) :
    let m : F := (3 * a * c - b ^ 2) / (3 * a ^ 2)
    let q : F := (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) / (27 * a ^ 3)
    a * (u - b / (3 * a)) ^ 3 + b * (u - b / (3 * a)) ^ 2 + c * (u - b / (3 * a)) + d =
      a * (u ^ 3 + m * u + q) := by
  intro m q
  dsimp only [m, q]
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * (3 * 3) := by norm_num
    rw [this]
    exact mul_ne_zero h3 (mul_ne_zero h3 h3)
  field_simp [h3, h27, ha]
  ring

/-- Equivalence of roots under the depressed-cubic substitution `x = u - b / (3a)`
(`main.tex:157-161`). -/
theorem depressed_cubic_reduction_eq_zero_iff {F : Type*} [Field F] (h3 : (3 : F) ≠ 0)
    {a : F} (ha : a ≠ 0) (b c d u : F) :
    let m : F := (3 * a * c - b ^ 2) / (3 * a ^ 2)
    let q : F := (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) / (27 * a ^ 3)
    a * (u - b / (3 * a)) ^ 3 + b * (u - b / (3 * a)) ^ 2 + c * (u - b / (3 * a)) + d = 0 ↔
      u ^ 3 + m * u + q = 0 := by
  intro m q
  rw [depressed_cubic_reduction h3 ha b c d u]
  exact mul_eq_zero_iff_left ha

/-- A depressed cubic polynomial `x³ + m x + q` as a Mathlib `Cubic R` (`main.tex:160`). -/
def depressedCubic {R : Type*} [Zero R] [One R] (m q : R) : Cubic R :=
  ⟨1, 0, m, q⟩

/-- The discriminant of the depressed cubic `x³ + m x + q` equals `-(27 q² + 4 m³)`
(`main.tex:161`). -/
theorem depressedCubic_discr {R : Type*} [CommRing R] (m q : R) :
    (depressedCubic m q).discr = -(27 * q ^ 2 + 4 * m ^ 3) := by
  unfold depressedCubic Cubic.discr
  ring

/-- Non-singularity of `x³ + m x + q` is equivalent to `27 q² + 4 m³ ≠ 0` (`main.tex:161`). -/
theorem depressedCubic_discr_ne_zero_iff {R : Type*} [CommRing R] (m q : R) :
    (depressedCubic m q).discr ≠ 0 ↔ 27 * q ^ 2 + 4 * m ^ 3 ≠ 0 := by
  rw [depressedCubic_discr, neg_ne_zero]

/-- The encoding depressed cubic `n³ - n - 6t` as a Mathlib `Cubic R` (`main.tex:161`). -/
def encodingCubic {R : Type*} [CommRing R] (t : R) : Cubic R :=
  depressedCubic (-1) (-6 * t)

/-- Algebraic simplification `27 (-6t)² + 4 (-1)³ = 4 (243 t² - 1)` (`main.tex:164-166`). -/
theorem encodingCubic_singularity_expr {R : Type*} [CommRing R] (t : R) :
    27 * (-6 * t) ^ 2 + 4 * (-1 : R) ^ 3 = 4 * (243 * t ^ 2 - 1) := by
  ring

/-- Discriminant formula `(encodingCubic t).discr = -(4 * (243 t² - 1))` (`main.tex:164-166`). -/
theorem encodingCubic_discr {R : Type*} [CommRing R] (t : R) :
    (encodingCubic t).discr = -(4 * (243 * t ^ 2 - 1)) := by
  unfold encodingCubic
  rw [depressedCubic_discr, encodingCubic_singularity_expr]

/-- For every integer `t ∈ ℤ`, the singularity quantity `27 (-6t)² + 4 (-1)³` is nonzero
(`main.tex:164-170`). -/
theorem encodingCubic_non_singular_int (t : ℤ) :
    27 * (-6 * t) ^ 2 + 4 * (-1 : ℤ) ^ 3 ≠ 0 := by
  rw [encodingCubic_singularity_expr]
  intro h
  have h243 : 243 * t ^ 2 = 1 := by omega
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num at h243
  · have hsq : 1 ≤ t ^ 2 := by nlinarith
    nlinarith

/-- For every integer `t ∈ ℤ`, the encoding depressed cubic `n³ - n - 6t` has nonzero
discriminant (`main.tex:161-170`). -/
theorem encodingCubic_discr_ne_zero_int (t : ℤ) : (encodingCubic t).discr ≠ 0 := by
  rw [encodingCubic_discr, neg_ne_zero, ← encodingCubic_singularity_expr]
  exact encodingCubic_non_singular_int t

/-- Exact real singularity characterization (`main.tex:164-167`): over `ℝ`,
`27 (-6t)² + 4 (-1)³ = 0` holds iff `t = √3 / 27` or `t = -√3 / 27`. -/
theorem encodingCubic_singularity_iff_real (t : ℝ) :
    27 * (-6 * t) ^ 2 + 4 * (-1 : ℝ) ^ 3 = 0 ↔
      t = Real.sqrt 3 / 27 ∨ t = -(Real.sqrt 3 / 27) := by
  rw [encodingCubic_singularity_expr]
  have hsq : (Real.sqrt 3 / 27) ^ 2 = 1 / 243 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hiff : 4 * (243 * t ^ 2 - 1) = 0 ↔ t ^ 2 = (Real.sqrt 3 / 27) ^ 2 := by
    rw [hsq]
    constructor <;> intro h <;> linarith
  rw [hiff, sq_eq_sq_iff_eq_or_eq_neg]

/-- Negative-root witness documenting that `main.tex:167` (`t ≠ √3 / 27`) omits the negative
singularity `-√3 / 27` over `ℝ` (see `README.md` `## Formalization Notes`). -/
theorem encodingCubic_neg_singularity_counterexample :
    let t : ℝ := -(Real.sqrt 3 / 27)
    t ≠ Real.sqrt 3 / 27 ∧ 243 * t ^ 2 - 1 = 0 := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Real.sqrt 3 / 27 := by positivity
    linarith
  · have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ring_nf
    linarith

/-! ### Section 8: Derivative, Strict Monotonicity, and Root Uniqueness (`main.tex:224-233`) -/

/-- The real depressed cubic function `f_t(x) = x³ - x - 6t` (`main.tex:225, 233`). -/
def encodingCubicEval (t r : ℝ) : ℝ :=
  r ^ 3 - r - 6 * t

/-- Derivative of `f_t(x) = x³ - x - 6t` is `f_t'(x) = 3x² - 1` (`main.tex:225-227`). -/
theorem hasDerivAt_encodingCubicEval (t r : ℝ) :
    HasDerivAt (encodingCubicEval t) (3 * r ^ 2 - 1) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
  exact (h1.sub h2).sub_const (6 * t)

/-- Explicit formula `deriv (encodingCubicEval t) r = 3 * r ^ 2 - 1` (`main.tex:226-227`). -/
theorem deriv_encodingCubicEval (t r : ℝ) :
    deriv (encodingCubicEval t) r = 3 * r ^ 2 - 1 :=
  (hasDerivAt_encodingCubicEval t r).deriv

/-- Derivative positivity region `3x² - 1 > 0 ↔ x < -1/√3 ∨ x > 1/√3` (`main.tex:228-231`). -/
theorem deriv_encodingCubicEval_pos_iff (r : ℝ) :
    0 < 3 * r ^ 2 - 1 ↔ r < -(1 / Real.sqrt 3) ∨ 1 / Real.sqrt 3 < r := by
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have habs : r ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by nlinarith
    rw [hsq] at habs
    linarith
  · intro h
    rcases h with hlt | hgt
    · have : (1 / Real.sqrt 3) ^ 2 < r ^ 2 := by nlinarith
      rw [hsq] at this
      linarith
    · have : (1 / Real.sqrt 3) ^ 2 < r ^ 2 := by nlinarith
      rw [hsq] at this
      linarith

/-- Strict monotonicity of `f_t(x) = x³ - x - 6t` on `[1/√3, ∞)` (`main.tex:233`). -/
theorem strictMonoOn_encodingCubicEval_Ici (t : ℝ) :
    StrictMonoOn (encodingCubicEval t) (Set.Ici (1 / Real.sqrt 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · exact (fun x _ ↦ (hasDerivAt_encodingCubicEval t x).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ici] at hx
    rw [deriv_encodingCubicEval, deriv_encodingCubicEval_pos_iff]
    exact Or.inr hx

/-- Strict monotonicity of `f_t(x) = x³ - x - 6t` on `(1/√3, ∞)` (`main.tex:233`). -/
theorem strictMonoOn_encodingCubicEval_Ioi (t : ℝ) :
    StrictMonoOn (encodingCubicEval t) (Set.Ioi (1 / Real.sqrt 3)) :=
  (strictMonoOn_encodingCubicEval_Ici t).mono Set.Ioi_subset_Ici_self

/-- Strict monotonicity of `f_t(n) = n³ - n - 6t` on `ℤ⁺` (`main.tex:233`). -/
theorem strictMonoOn_encodingCubicEval_posInt (t : ℤ) :
    StrictMonoOn (fun n : ℤ ↦ n ^ 3 - n - 6 * t) {n : ℤ | 0 < n} := by
  intro a ha b hb hab
  have ha1 : (1 : ℤ) ≤ a := ha
  have hdiff :
      (b ^ 3 - b - 6 * t) - (a ^ 3 - a - 6 * t) =
        (b - a) * (b ^ 2 + b * a + a ^ 2 - 1) := by ring
  have hpos : 0 < (b - a) * (b ^ 2 + b * a + a ^ 2 - 1) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- Auxiliary bound `1 / √3 < 1`. -/
private lemma one_div_sqrt_three_lt_one : 1 / Real.sqrt 3 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  exact (div_lt_one (by positivity)).mpr h1

/-- For `t ≥ 1`, `encodingCubicEval t r < 0` for every `r ≤ 1`. -/
theorem encodingCubicEval_lt_zero_of_le_one {t r : ℝ} (ht : 1 ≤ t) (hr : r ≤ 1) :
    encodingCubicEval t r < 0 := by
  unfold encodingCubicEval
  by_cases hneg : r ≤ -1
  · have hcube : r ^ 3 - r ≤ 0 := by
      have hfac : r ^ 3 - r = r * (r ^ 2 - 1) := by ring
      have hsq : 0 ≤ r ^ 2 - 1 := by nlinarith
      nlinarith
    linarith
  · push Not at hneg
    have hsq : r ^ 2 ≤ 1 := by nlinarith
    have hcube : r ^ 3 ≤ 1 := by nlinarith
    linarith

/-- Uniqueness of the real root of `r³ - r - 6t = 0` whenever `1 ≤ t`. -/
theorem unique_real_root_of_one_le {t r₁ r₂ : ℝ} (ht : 1 ≤ t)
    (hr₁ : encodingCubicEval t r₁ = 0) (hr₂ : encodingCubicEval t r₂ = 0) : r₁ = r₂ := by
  have hgt₁ : 1 < r₁ := by
    by_contra hle
    push Not at hle
    linarith [encodingCubicEval_lt_zero_of_le_one ht hle]
  have hgt₂ : 1 < r₂ := by
    by_contra hle
    push Not at hle
    linarith [encodingCubicEval_lt_zero_of_le_one ht hle]
  have h13 : 1 / Real.sqrt 3 < 1 := one_div_sqrt_three_lt_one
  exact (strictMonoOn_encodingCubicEval_Ioi t).injOn
    (by change 1 / Real.sqrt 3 < r₁; linarith)
    (by change 1 / Real.sqrt 3 < r₂; linarith)
    (by rw [hr₁, hr₂])

/-- The encoded pair `(x, y)` gives a root `r = x + y` of `encodingCubicEval (encodePair x y)`. -/
theorem encodingCubicEval_encodePair (x y : ℕ) :
    encodingCubicEval (encodePair x y : ℝ) ((x + y : ℕ) : ℝ) = 0 := by
  unfold encodingCubicEval
  have hle : x + y ≤ (x + y) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (x + y)
  have hnat := six_mul_encodePair x y
  have hreal : (6 : ℝ) * (encodePair x y : ℝ) = ((x + y : ℕ) : ℝ) ^ 3 - ((x + y : ℕ) : ℝ) := by
    have hcast : ((6 * encodePair x y : ℕ) : ℝ) = (((x + y) ^ 3 - (x + y) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_pow] at hcast
    exact hcast
  linarith

/-- Uniqueness of the real root for encoded pairs with `2 ≤ x + y` (hence whenever `y` is prime):
the only real solution of `r³ - r - 6t = 0` is `r = x + y`. -/
theorem unique_real_root_of_encodePair {x y : ℕ} (h : 2 ≤ x + y) {r : ℝ}
    (hr : encodingCubicEval (encodePair x y : ℝ) r = 0) :
    r = ((x + y : ℕ) : ℝ) := by
  have ht : (1 : ℝ) ≤ (encodePair x y : ℝ) := by
    exact_mod_cast encodePair_pos_of_two_le h
  exact unique_real_root_of_one_le ht hr (encodingCubicEval_encodePair x y)

/-- Uniqueness of the positive integer root of `r³ - r - 6t = 0` for `1 ≤ x + y`
(`main.tex:152, 218, 233`). -/
theorem unique_pos_int_root_of_encodePair {x y : ℕ} (h : 1 ≤ x + y) {r : ℤ} (hr_pos : 0 < r)
    (hr : r ^ 3 - r - 6 * (encodePair x y : ℤ) = 0) :
    r = ((x + y : ℕ) : ℤ) := by
  have hroot : ((x + y : ℕ) : ℤ) ^ 3 - ((x + y : ℕ) : ℤ) - 6 * (encodePair x y : ℤ) = 0 := by
    have hle : x + y ≤ (x + y) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (x + y)
    have hnat := six_mul_encodePair x y
    have hint : ((6 * encodePair x y : ℕ) : ℤ) = (((x + y) ^ 3 - (x + y) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_pow] at hint
    linarith
  have hxy_pos : (0 : ℤ) < ((x + y : ℕ) : ℤ) := by omega
  exact (strictMonoOn_encodingCubicEval_posInt (encodePair x y : ℤ)).injOn hr_pos hxy_pos
    (by rw [hr, hroot])

/-! ### Section 8: Exact Cardano Closed-Form Decoding (`main.tex:183-210`) -/

/-- Cardano's substitution identity (`main.tex:183-189`): setting `n = α + β` gives
`n³ - 3αβ n - (α³ + β³) = 0`. -/
theorem cardano_substitution_identity {R : Type*} [CommRing R] (α β : R) :
    (α + β) ^ 3 - 3 * (α * β) * (α + β) - (α ^ 3 + β ^ 3) = 0 := by
  ring

/-- Upper root `s₊ = 3t + √(9t² - 1/27)` of the Cardano resolvent quadratic
`s² - 6t s + 1/27 = 0` (`main.tex:204-207`). -/
noncomputable def cardanoSPlus (t : ℝ) : ℝ :=
  3 * t + Real.sqrt (9 * t ^ 2 - 1 / 27)

/-- Lower root `s₋ = 3t - √(9t² - 1/27)` of the Cardano resolvent quadratic
`s² - 6t s + 1/27 = 0` (`main.tex:204-207`). -/
noncomputable def cardanoSMinus (t : ℝ) : ℝ :=
  3 * t - Real.sqrt (9 * t ^ 2 - 1 / 27)

/-- Exact Cardano real root `s₊^(1/3) + s₋^(1/3)` of `n³ - n - 6t = 0` (`main.tex:209`). -/
noncomputable def cardanoRoot (t : ℝ) : ℝ :=
  (cardanoSPlus t) ^ (1 / 3 : ℝ) + (cardanoSMinus t) ^ (1 / 3 : ℝ)

/-- Exact real Cardano decoder `cardanoRoot t - y` (`main.tex:152-153, 209`). -/
noncomputable def cardanoDecodeReal (t : ℝ) (y : ℕ) : ℝ :=
  cardanoRoot t - (y : ℝ)

/-- Sum of resolvent roots: `s₊ + s₋ = 6t` (`main.tex:199, 205`). -/
theorem cardanoSPlus_add_cardanoSMinus (t : ℝ) :
    cardanoSPlus t + cardanoSMinus t = 6 * t := by
  unfold cardanoSPlus cardanoSMinus
  ring

/-- Product of resolvent roots: `s₊ · s₋ = 1/27` (`main.tex:195, 205-206`). -/
theorem cardanoSPlus_mul_cardanoSMinus {t : ℝ} (ht : 1 / 27 ≤ 9 * t ^ 2) :
    cardanoSPlus t * cardanoSMinus t = 1 / 27 := by
  unfold cardanoSPlus cardanoSMinus
  have hsq : (Real.sqrt (9 * t ^ 2 - 1 / 27)) ^ 2 = 9 * t ^ 2 - 1 / 27 :=
    Real.sq_sqrt (by linarith)
  nlinarith

/-- `cardanoSPlus t` satisfies the resolvent quadratic `s² - 6t s + 1/27 = 0`
(`main.tex:205-207`). -/
theorem cardanoSPlus_resolvent {t : ℝ} (ht : 1 / 27 ≤ 9 * t ^ 2) :
    (cardanoSPlus t) ^ 2 - 6 * t * cardanoSPlus t + 1 / 27 = 0 := by
  have hsum := cardanoSPlus_add_cardanoSMinus t
  have hmul := cardanoSPlus_mul_cardanoSMinus ht
  calc
    (cardanoSPlus t) ^ 2 - 6 * t * cardanoSPlus t + 1 / 27
      = (cardanoSPlus t) ^ 2 - (cardanoSPlus t + cardanoSMinus t) * cardanoSPlus t +
          cardanoSPlus t * cardanoSMinus t := by rw [hsum, hmul]
    _ = 0 := by ring

/-- `cardanoSMinus t` satisfies the resolvent quadratic `s² - 6t s + 1/27 = 0`
(`main.tex:205-207`). -/
theorem cardanoSMinus_resolvent {t : ℝ} (ht : 1 / 27 ≤ 9 * t ^ 2) :
    (cardanoSMinus t) ^ 2 - 6 * t * cardanoSMinus t + 1 / 27 = 0 := by
  have hsum := cardanoSPlus_add_cardanoSMinus t
  have hmul := cardanoSPlus_mul_cardanoSMinus ht
  calc
    (cardanoSMinus t) ^ 2 - 6 * t * cardanoSMinus t + 1 / 27
      = (cardanoSMinus t) ^ 2 - (cardanoSPlus t + cardanoSMinus t) * cardanoSMinus t +
          cardanoSPlus t * cardanoSMinus t := by rw [hsum, hmul]
    _ = 0 := by ring

/-- Positivity of `cardanoSPlus t` for `t > 0`. -/
theorem cardanoSPlus_pos {t : ℝ} (ht0 : 0 < t) : 0 < cardanoSPlus t := by
  unfold cardanoSPlus
  have hnn : 0 ≤ Real.sqrt (9 * t ^ 2 - 1 / 27) := Real.sqrt_nonneg _
  linarith

/-- Positivity of `cardanoSMinus t` for `t > 0` with `1 / 27 ≤ 9 * t ^ 2`. -/
theorem cardanoSMinus_pos {t : ℝ} (ht0 : 0 < t) (ht : 1 / 27 ≤ 9 * t ^ 2) :
    0 < cardanoSMinus t := by
  have hprod := cardanoSPlus_mul_cardanoSMinus ht
  have hp := cardanoSPlus_pos ht0
  nlinarith

/-- Exact verification that `cardanoRoot t` solves `r³ - r - 6t = 0` (`main.tex:183-209`). -/
theorem encodingCubicEval_cardanoRoot {t : ℝ} (ht0 : 0 < t) (ht : 1 / 27 ≤ 9 * t ^ 2) :
    encodingCubicEval t (cardanoRoot t) = 0 := by
  have hp_pos : 0 < cardanoSPlus t := cardanoSPlus_pos ht0
  have hm_pos : 0 < cardanoSMinus t := cardanoSMinus_pos ht0 ht
  set α : ℝ := (cardanoSPlus t) ^ (1 / 3 : ℝ)
  set β : ℝ := (cardanoSMinus t) ^ (1 / 3 : ℝ)
  have hα3 : α ^ 3 = cardanoSPlus t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    norm_num
  have hβ3 : β ^ 3 = cardanoSMinus t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
    norm_num
  have hαβ : α * β = 1 / 3 := by
    rw [← Real.mul_rpow (le_of_lt hp_pos) (le_of_lt hm_pos),
      cardanoSPlus_mul_cardanoSMinus ht]
    have h27 : (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h27, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  have hid := cardano_substitution_identity α β
  rw [hα3, hβ3, hαβ, cardanoSPlus_add_cardanoSMinus] at hid
  unfold encodingCubicEval cardanoRoot
  dsimp only [α, β] at hid
  linarith

/-- Exact Cardano root recovery for all encoded pairs with `2 ≤ x + y`:
`cardanoRoot (encodePair x y) = x + y` (`main.tex:183-209`). -/
theorem cardanoRoot_encodePair {x y : ℕ} (h : 2 ≤ x + y) :
    cardanoRoot (encodePair x y : ℝ) = ((x + y : ℕ) : ℝ) := by
  have ht1 : (1 : ℝ) ≤ (encodePair x y : ℝ) := by
    exact_mod_cast encodePair_pos_of_two_le h
  have ht0 : (0 : ℝ) < (encodePair x y : ℝ) := by linarith
  have ht9 : (1 / 27 : ℝ) ≤ 9 * (encodePair x y : ℝ) ^ 2 := by nlinarith
  exact unique_real_root_of_encodePair h (encodingCubicEval_cardanoRoot ht0 ht9)

/-- Exact Cardano round-trip decoding for all `x, y : ℕ` with `2 ≤ x + y`
(`main.tex:150-154, 183-210`). -/
theorem cardanoDecodeReal_encodePair {x y : ℕ} (h : 2 ≤ x + y) :
    cardanoDecodeReal (encodePair x y : ℝ) y = (x : ℝ) := by
  unfold cardanoDecodeReal
  rw [cardanoRoot_encodePair h]
  push_cast
  ring

/-- Exact Cardano round-trip decoding whenever `y` is prime (`main.tex:143-154, 183-210`). -/
theorem cardanoDecodeReal_encodePair_of_prime (x : ℕ) {y : ℕ} (hy : y.Prime) :
    cardanoDecodeReal (encodePair x y : ℝ) y = (x : ℝ) :=
  cardanoDecodeReal_encodePair (by have := hy.two_le; omega)

/-! ### Section 8: Worked Example for `'A'` (`x = 65`) and Prime `y = 13` (`main.tex:172-223`) -/

/-- Worked example encoding (`main.tex:173-176`): `encodePair 65 13 = 79079`. -/
theorem example_encode_65_13 : encodePair 65 13 = 79079 := by
  have h := six_mul_encodePair 65 13
  omega

/-- Worked example cubic constant (`main.tex:180-181`): `6 * 79079 = 474474` and
`78³ - 78 - 474474 = 0`. -/
theorem example_cubic_78 : 6 * 79079 = 474474 ∧ (78 : ℤ) ^ 3 - 78 - 474474 = 0 := by
  norm_num

/-- Worked example natural-number decoding (`main.tex:218-222`): `decodePairNat 79079 13 = 65`. -/
theorem example_decodePairNat_79079_13 : decodePairNat 79079 13 = 65 := by
  rw [← example_encode_65_13]
  exact decodePairNat_encodePair (by norm_num)

/-- Worked example exact Cardano root (`main.tex:209`): `cardanoRoot 79079 = 78`. -/
theorem example_cardanoRoot_79079 : cardanoRoot (79079 : ℝ) = 78 := by
  have henc : (encodePair 65 13 : ℝ) = (79079 : ℝ) := by
    exact_mod_cast example_encode_65_13
  rw [← henc, cardanoRoot_encodePair (by norm_num)]
  norm_num

/-- Worked example exact Cardano decoding (`main.tex:209, 221-222`):
`cardanoDecodeReal 79079 13 = 65`. -/
theorem example_cardanoDecodeReal_79079_13 : cardanoDecodeReal (79079 : ℝ) 13 = 65 := by
  unfold cardanoDecodeReal
  rw [example_cardanoRoot_79079]
  norm_num

end Papers.arxiv_2212_12300
