module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2201_00980.GrassmannianCounterexampleDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Derivative Bounds and Second-Order Taylor Remainders for the Theorem 3.8 Counterexample

Global harmonic bounds for `ceG` and its derivatives up to order 3, Weierstrass angle identities
for `ceHalfPhi`, Euclidean norm bounds for the curves `ceU`, `cePsi` and their first two
`u`-derivatives, and rigorous second-order centered-form Taylor remainder bounds for `ceA` and
`ceDetS` used by `GrassmannianCounterexampleBnb`. Proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_00980

/-! ### Derivatives and harmonic bounds for `ceG` -/

private def ceG''' (φ : ℝ) : ℝ :=
  (440 / 500 : ℝ) * Real.sin (2 * φ)
    + (64 / 500 : ℝ) * Real.sin (4 * φ) - (704 / 500 : ℝ) * Real.cos (4 * φ)
    - (864 / 500 : ℝ) * Real.sin (6 * φ) + (864 / 500 : ℝ) * Real.cos (6 * φ)
    - (1024 / 500 : ℝ) * Real.sin (8 * φ) + (512 / 500 : ℝ) * Real.cos (8 * φ)
    - (1000 / 500 : ℝ) * Real.sin (10 * φ) - (1000 / 500 : ℝ) * Real.cos (10 * φ)

private lemma hasDerivAt_cos_mul (k φ : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (k * x)) (-k * Real.sin (k * φ)) φ := by
  have h := (Real.hasDerivAt_cos (k * φ)).comp φ ((hasDerivAt_id φ).const_mul k)
  convert h using 1; · funext x; rfl
  · ring

private lemma hasDerivAt_sin_mul (k φ : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (k * x)) (k * Real.cos (k * φ)) φ := by
  have h := (Real.hasDerivAt_sin (k * φ)).comp φ ((hasDerivAt_id φ).const_mul k)
  convert h using 1; · funext x; rfl
  · ring

private lemma hasDerivAt_ceG (φ : ℝ) : HasDerivAt ceG (ceG' φ) φ := by
  have hfn : ceG = fun x ↦
      1 + (55 / 500 : ℝ) * Real.cos (2 * x)
        + (1 / 500 : ℝ) * Real.cos (4 * x) + (11 / 500 : ℝ) * Real.sin (4 * x)
        - (4 / 500 : ℝ) * Real.cos (6 * x) - (4 / 500 : ℝ) * Real.sin (6 * x)
        - (2 / 500 : ℝ) * Real.cos (8 * x) - (1 / 500 : ℝ) * Real.sin (8 * x)
        - (1 / 500 : ℝ) * Real.cos (10 * x) + (1 / 500 : ℝ) * Real.sin (10 * x) :=
    funext ceG_def
  rw [hfn, ceG'_def]
  have hd := (((((((((hasDerivAt_const φ (1 : ℝ)).add
    ((hasDerivAt_cos_mul 2 φ).const_mul (55 / 500))).add
    ((hasDerivAt_cos_mul 4 φ).const_mul (1 / 500))).add
    ((hasDerivAt_sin_mul 4 φ).const_mul (11 / 500))).sub
    ((hasDerivAt_cos_mul 6 φ).const_mul (4 / 500))).sub
    ((hasDerivAt_sin_mul 6 φ).const_mul (4 / 500))).sub
    ((hasDerivAt_cos_mul 8 φ).const_mul (2 / 500))).sub
    ((hasDerivAt_sin_mul 8 φ).const_mul (1 / 500))).sub
    ((hasDerivAt_cos_mul 10 φ).const_mul (1 / 500))).add
    ((hasDerivAt_sin_mul 10 φ).const_mul (1 / 500))
  convert hd using 1; ring

private lemma hasDerivAt_ceG' (φ : ℝ) : HasDerivAt ceG' (ceG'' φ) φ := by
  have hfn : ceG' = fun x ↦
      -(110 / 500 : ℝ) * Real.sin (2 * x)
        - (4 / 500 : ℝ) * Real.sin (4 * x) + (44 / 500 : ℝ) * Real.cos (4 * x)
        + (24 / 500 : ℝ) * Real.sin (6 * x) - (24 / 500 : ℝ) * Real.cos (6 * x)
        + (16 / 500 : ℝ) * Real.sin (8 * x) - (8 / 500 : ℝ) * Real.cos (8 * x)
        + (10 / 500 : ℝ) * Real.sin (10 * x) + (10 / 500 : ℝ) * Real.cos (10 * x) :=
    funext ceG'_def
  rw [hfn, ceG''_def]
  have hd := (((((((((hasDerivAt_sin_mul 2 φ).const_mul (-(110 / 500))).sub
    ((hasDerivAt_sin_mul 4 φ).const_mul (4 / 500))).add
    ((hasDerivAt_cos_mul 4 φ).const_mul (44 / 500))).add
    ((hasDerivAt_sin_mul 6 φ).const_mul (24 / 500))).sub
    ((hasDerivAt_cos_mul 6 φ).const_mul (24 / 500))).add
    ((hasDerivAt_sin_mul 8 φ).const_mul (16 / 500))).sub
    ((hasDerivAt_cos_mul 8 φ).const_mul (8 / 500))).add
    ((hasDerivAt_sin_mul 10 φ).const_mul (10 / 500))).add
    ((hasDerivAt_cos_mul 10 φ).const_mul (10 / 500))
  convert hd using 1; ring

private lemma hasDerivAt_ceG'' (φ : ℝ) : HasDerivAt ceG'' (ceG''' φ) φ := by
  have hfn : ceG'' = fun x ↦
      -(220 / 500 : ℝ) * Real.cos (2 * x)
        - (16 / 500 : ℝ) * Real.cos (4 * x) - (176 / 500 : ℝ) * Real.sin (4 * x)
        + (144 / 500 : ℝ) * Real.cos (6 * x) + (144 / 500 : ℝ) * Real.sin (6 * x)
        + (128 / 500 : ℝ) * Real.cos (8 * x) + (64 / 500 : ℝ) * Real.sin (8 * x)
        + (100 / 500 : ℝ) * Real.cos (10 * x) - (100 / 500 : ℝ) * Real.sin (10 * x) :=
    funext ceG''_def
  rw [hfn, ceG''']
  have hd := (((((((((hasDerivAt_cos_mul 2 φ).const_mul (-(220 / 500))).sub
    ((hasDerivAt_cos_mul 4 φ).const_mul (16 / 500))).sub
    ((hasDerivAt_sin_mul 4 φ).const_mul (176 / 500))).add
    ((hasDerivAt_cos_mul 6 φ).const_mul (144 / 500))).add
    ((hasDerivAt_sin_mul 6 φ).const_mul (144 / 500))).add
    ((hasDerivAt_cos_mul 8 φ).const_mul (128 / 500))).add
    ((hasDerivAt_sin_mul 8 φ).const_mul (64 / 500))).add
    ((hasDerivAt_cos_mul 10 φ).const_mul (100 / 500))).sub
    ((hasDerivAt_sin_mul 10 φ).const_mul (100 / 500))
  convert hd using 1; ring

private lemma abs_linComb_cos_sin_le {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2)
    (x : ℝ) : |a * Real.cos x + b * Real.sin x| ≤ c := by
  have hsq : (a * Real.cos x + b * Real.sin x) ^ 2 ≤ c ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (a * Real.sin x - b * Real.cos x)]
  rw [abs_le]
  constructor <;> nlinarith

/-- Uniform two-sided bound `21/25 ≤ ceG φ ≤ 29/25`. -/
theorem ceG_bounds (φ : ℝ) : (21 : ℝ) / 25 ≤ ceG φ ∧ ceG φ ≤ 29 / 25 := by
  rw [ceG_def]
  have hc2 := abs_le.mp (Real.abs_cos_le_one (2 * φ))
  have hc4 := abs_le.mp (Real.abs_cos_le_one (4 * φ))
  have hs4 := abs_le.mp (Real.abs_sin_le_one (4 * φ))
  have hc6 := abs_le.mp (Real.abs_cos_le_one (6 * φ))
  have hs6 := abs_le.mp (Real.abs_sin_le_one (6 * φ))
  have hc8 := abs_le.mp (Real.abs_cos_le_one (8 * φ))
  have hs8 := abs_le.mp (Real.abs_sin_le_one (8 * φ))
  have hc10 := abs_le.mp (Real.abs_cos_le_one (10 * φ))
  have hs10 := abs_le.mp (Real.abs_sin_le_one (10 * φ))
  constructor <;> linarith

/-- Nonvanishing of `ceG`. -/
theorem ceG_ne_zero (φ : ℝ) : ceG φ ≠ 0 := by linarith [(ceG_bounds φ).1]

/-- Uniform bound `|ceG' φ| ≤ 9/20`. -/
theorem abs_ceG'_le (φ : ℝ) : |ceG' φ| ≤ 9 / 20 := by
  rw [ceG'_def]
  have h2 := abs_le.mp (Real.abs_sin_le_one (2 * φ))
  have h4 := abs_le.mp (abs_linComb_cos_sin_le (a := 44) (b := -4) (c := 45)
    (by norm_num) (by norm_num) (4 * φ))
  have h6 := abs_le.mp (abs_linComb_cos_sin_le (a := -24) (b := 24) (c := 34)
    (by norm_num) (by norm_num) (6 * φ))
  have h8 := abs_le.mp (abs_linComb_cos_sin_le (a := -8) (b := 16) (c := 18)
    (by norm_num) (by norm_num) (8 * φ))
  have h10 := abs_le.mp (abs_linComb_cos_sin_le (a := 10) (b := 10) (c := 15)
    (by norm_num) (by norm_num) (10 * φ))
  rw [abs_le]; constructor <;> linarith

/-- Uniform bound `|ceG φ + ceG'' φ| ≤ 133/50`. -/
theorem abs_ceG_add_ceG''_le (φ : ℝ) : |ceG φ + ceG'' φ| ≤ 133 / 50 := by
  rw [ceG_def, ceG''_def]
  have h2 := abs_le.mp (Real.abs_cos_le_one (2 * φ))
  have h4 := abs_le.mp (abs_linComb_cos_sin_le (a := -15) (b := -165) (c := 166)
    (by norm_num) (by norm_num) (4 * φ))
  have h6 := abs_le.mp (abs_linComb_cos_sin_le (a := 140) (b := 140) (c := 198)
    (by norm_num) (by norm_num) (6 * φ))
  have h8 := abs_le.mp (abs_linComb_cos_sin_le (a := 126) (b := 63) (c := 141)
    (by norm_num) (by norm_num) (8 * φ))
  have h10 := abs_le.mp (abs_linComb_cos_sin_le (a := 99) (b := -99) (c := 141)
    (by norm_num) (by norm_num) (10 * φ))
  rw [abs_le]; constructor <;> linarith

private lemma abs_ceG'_add_ceG'''_le (φ : ℝ) : |ceG' φ + ceG''' φ| ≤ 189 / 20 := by
  rw [ceG'_def, ceG''']
  have h2 := abs_le.mp (Real.abs_sin_le_one (2 * φ))
  have h4 := abs_le.mp (abs_linComb_cos_sin_le (a := -660) (b := 60) (c := 663)
    (by norm_num) (by norm_num) (4 * φ))
  have h6 := abs_le.mp (abs_linComb_cos_sin_le (a := 840) (b := -840) (c := 1188)
    (by norm_num) (by norm_num) (6 * φ))
  have h8 := abs_le.mp (abs_linComb_cos_sin_le (a := 504) (b := -1008) (c := 1127)
    (by norm_num) (by norm_num) (8 * φ))
  have h10 := abs_le.mp (abs_linComb_cos_sin_le (a := -990) (b := -990) (c := 1401)
    (by norm_num) (by norm_num) (10 * φ))
  rw [abs_le]; constructor <;> linarith

/-! ### Weierstrass identities and derivatives of `ceHalfPhi` -/

private lemma cos_two_mul_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  field_simp; ring

private lemma sin_two_mul_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
    Real.mul_self_sqrt hpos.le
  calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
      = 2 * t / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
    _ = 2 * t / (1 + t ^ 2) := by rw [hsq]

/-- Rational Weierstrass formula for `cos (ceHalfPhi h u)`. -/
theorem cos_ceHalfPhi (h : Bool) (u : ℝ) :
    let t := if h then 1 - u else u
    Real.cos (ceHalfPhi h u) =
      if h then -((1 - t ^ 2) / (1 + t ^ 2)) else (1 - t ^ 2) / (1 + t ^ 2) := by
  cases h <;> simp [cos_two_mul_arctan, Real.cos_pi_sub]

/-- Rational Weierstrass formula for `sin (ceHalfPhi h u)`. -/
theorem sin_ceHalfPhi (h : Bool) (u : ℝ) :
    let t := if h then 1 - u else u
    Real.sin (ceHalfPhi h u) = 2 * t / (1 + t ^ 2) := by
  cases h <;> simp [sin_two_mul_arctan, Real.sin_pi_sub]

/-- Derivative `d/du (ceHalfPhi h u)`. -/
def ceHalfPhi' (h : Bool) (u : ℝ) : ℝ :=
  2 / (1 + (if h then 1 - u else u) ^ 2)

/-- Unfolding lemma for `ceHalfPhi'`. -/
theorem ceHalfPhi'_def (h : Bool) (u : ℝ) :
    ceHalfPhi' h u = 2 / (1 + (if h then 1 - u else u) ^ 2) := by rfl

private def ceHalfPhi'' (h : Bool) (u : ℝ) : ℝ :=
  let t := if h then 1 - u else u
  (if h then 4 * t else -(4 * t)) / (1 + t ^ 2) ^ 2

private lemma hasDerivAt_ceHalfPhi (h : Bool) (u : ℝ) :
    HasDerivAt (ceHalfPhi h) (ceHalfPhi' h u) u := by
  cases h with
  | false =>
    have hfn : ceHalfPhi false = fun x ↦ 2 * Real.arctan x := funext ceHalfPhi_false
    rw [hfn, ceHalfPhi']
    have hd := (Real.hasDerivAt_arctan u).const_mul 2
    convert hd using 1; simp; ring
  | true =>
    have hfn : ceHalfPhi true = fun x ↦ Real.pi - 2 * Real.arctan (1 - x) :=
      funext ceHalfPhi_true
    rw [hfn, ceHalfPhi']
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      convert this using 1; · funext x; rfl
      · ring
    have h2 := (Real.hasDerivAt_arctan (1 - u)).comp u h1
    have hd := (hasDerivAt_const u Real.pi).sub (h2.const_mul 2)
    convert hd using 1
    · funext x; rfl
    · simp; ring

private lemma hasDerivAt_ceHalfPhi' (h : Bool) (u : ℝ) :
    HasDerivAt (ceHalfPhi' h) (ceHalfPhi'' h u) u := by
  cases h with
  | false =>
    have hfn : ceHalfPhi' false = fun x : ℝ ↦ 2 / (1 + x ^ 2) := by
      funext x; simp [ceHalfPhi']
    rw [hfn]
    have hden : 1 + u ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
      have := (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)
      convert this using 1; · funext x; rfl
      · simp
    have hd := (hasDerivAt_const u (2 : ℝ)).div h1 hden
    convert hd using 1; unfold ceHalfPhi''; simp; ring
  | true =>
    have hfn : ceHalfPhi' true = fun x : ℝ ↦ 2 / (1 + (1 - x) ^ 2) := by
      funext x; simp [ceHalfPhi']
    rw [hfn]
    have hden : 1 + (1 - u) ^ 2 ≠ 0 := by positivity
    have h0 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      convert this using 1; · funext x; rfl
      · ring
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (1 - x) ^ 2) (-(2 * (1 - u))) u := by
      have := (hasDerivAt_const u (1 : ℝ)).add (h0.pow 2)
      convert this using 1; simp
    have hd := (hasDerivAt_const u (2 : ℝ)).div h1 hden
    convert hd using 1; unfold ceHalfPhi''; simp; ring

/-- Uniform bounds `0 < ceHalfPhi' h u ≤ 2`. -/
theorem ceHalfPhi'_bounds (h : Bool) (u : ℝ) :
    0 < ceHalfPhi' h u ∧ ceHalfPhi' h u ≤ 2 := by
  unfold ceHalfPhi'
  have h1 : (1 : ℝ) ≤ 1 + (if h then 1 - u else u) ^ 2 := by
    nlinarith [sq_nonneg (if h then 1 - u else u)]
  exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩

private lemma abs_ceHalfPhi''_le (h : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |ceHalfPhi'' h u| ≤ 4 / 3 := by
  set t : ℝ := if h then 1 - u else u
  have ht0 : 0 ≤ t := by cases h <;> simp [t] <;> linarith [hu.1, hu.2]
  have hden : (0 : ℝ) < (1 + t ^ 2) ^ 2 := by positivity
  have hkey : 3 * t ≤ (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (t ^ 2 - 1 / 2), sq_nonneg (t - 1 / 2)]
  have hEq : |ceHalfPhi'' h u| = 4 * t / (1 + t ^ 2) ^ 2 := by
    unfold ceHalfPhi''
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_div, abs_neg, t]
      rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ 4 * u),
        abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2)]
    · simp only [↓reduceIte, abs_div, t]
      rw [abs_of_nonneg (by linarith [hu.2] : 0 ≤ 4 * (1 - u)),
        abs_of_pos (by positivity : 0 < (1 + (1 - u) ^ 2) ^ 2)]
  rw [hEq, div_le_iff₀ hden]; linarith

/-! ### 1D curve components, derivatives and Euclidean norm bounds -/

/-- First coordinate of `ceU (ceHalfPhi h u)`. -/
def ceU1u (h : Bool) (u : ℝ) : ℝ := (ceU (ceHalfPhi h u)).1

/-- Second coordinate of `ceU (ceHalfPhi h u)`. -/
def ceU2u (h : Bool) (u : ℝ) : ℝ := (ceU (ceHalfPhi h u)).2

/-- First coordinate of `cePsi (ceHalfPhi h u)`. -/
def ceP1u (h : Bool) (u : ℝ) : ℝ := (cePsi (ceHalfPhi h u)).1

/-- Second coordinate of `cePsi (ceHalfPhi h u)`. -/
def ceP2u (h : Bool) (u : ℝ) : ℝ := (cePsi (ceHalfPhi h u)).2

/-- First `u`-derivative of `ceU1u h`. -/
def ceDU1u (h : Bool) (u : ℝ) : ℝ :=
  ((-ceG' (ceHalfPhi h u) * Real.cos (ceHalfPhi h u) -
    ceG (ceHalfPhi h u) * Real.sin (ceHalfPhi h u)) / ceG (ceHalfPhi h u) ^ 2) * ceHalfPhi' h u

/-- First `u`-derivative of `ceU2u h`. -/
def ceDU2u (h : Bool) (u : ℝ) : ℝ :=
  ((ceG (ceHalfPhi h u) * Real.cos (ceHalfPhi h u) -
    ceG' (ceHalfPhi h u) * Real.sin (ceHalfPhi h u)) / ceG (ceHalfPhi h u) ^ 2) * ceHalfPhi' h u

/-- First `u`-derivative of `ceP1u h`. -/
def ceDP1u (h : Bool) (u : ℝ) : ℝ :=
  (-(ceG (ceHalfPhi h u) + ceG'' (ceHalfPhi h u)) * Real.sin (ceHalfPhi h u)) * ceHalfPhi' h u

/-- First `u`-derivative of `ceP2u h`. -/
def ceDP2u (h : Bool) (u : ℝ) : ℝ :=
  ((ceG (ceHalfPhi h u) + ceG'' (ceHalfPhi h u)) * Real.cos (ceHalfPhi h u)) * ceHalfPhi' h u

/-- Unfolding equations for the 1D curve components and their `u`-derivatives. -/
theorem ceU1u_eq (h : Bool) (u : ℝ) :
    ceU1u h u = Real.cos (ceHalfPhi h u) / ceG (ceHalfPhi h u) := by
  simp [ceU1u]
/-- Unfolding equation for `ceU2u`. -/
theorem ceU2u_eq (h : Bool) (u : ℝ) :
    ceU2u h u = Real.sin (ceHalfPhi h u) / ceG (ceHalfPhi h u) := by
  simp [ceU2u]
/-- Unfolding equation for `ceP1u`. -/
theorem ceP1u_eq (h : Bool) (u : ℝ) :
    ceP1u h u = ceG (ceHalfPhi h u) * Real.cos (ceHalfPhi h u) -
      ceG' (ceHalfPhi h u) * Real.sin (ceHalfPhi h u) := by
  simp [ceP1u]
/-- Unfolding equation for `ceP2u`. -/
theorem ceP2u_eq (h : Bool) (u : ℝ) :
    ceP2u h u = ceG (ceHalfPhi h u) * Real.sin (ceHalfPhi h u) +
      ceG' (ceHalfPhi h u) * Real.cos (ceHalfPhi h u) := by
  simp [ceP2u]
/-- Unfolding equation for `ceDU1u`. -/
theorem ceDU1u_eq (h : Bool) (u : ℝ) :
    ceDU1u h u = -(ceG' (ceHalfPhi h u) * ceU1u h u + Real.sin (ceHalfPhi h u)) *
      (ceHalfPhi' h u * (1 / ceG (ceHalfPhi h u))) := by
  unfold ceDU1u ceU1u; simp only [ceU_fst]; field_simp [ceG_ne_zero (ceHalfPhi h u)]; ring
/-- Unfolding equation for `ceDU2u`. -/
theorem ceDU2u_eq (h : Bool) (u : ℝ) :
    ceDU2u h u = (Real.cos (ceHalfPhi h u) - ceG' (ceHalfPhi h u) * ceU2u h u) *
      (ceHalfPhi' h u * (1 / ceG (ceHalfPhi h u))) := by
  unfold ceDU2u ceU2u; simp only [ceU_snd]; field_simp [ceG_ne_zero (ceHalfPhi h u)]
/-- Unfolding equation for `ceDP1u`. -/
theorem ceDP1u_eq (h : Bool) (u : ℝ) :
    ceDP1u h u = -((ceG (ceHalfPhi h u) + ceG'' (ceHalfPhi h u)) *
      Real.sin (ceHalfPhi h u)) * ceHalfPhi' h u := by
  unfold ceDP1u; ring
/-- Unfolding equation for `ceDP2u`. -/
theorem ceDP2u_eq (h : Bool) (u : ℝ) :
    ceDP2u h u = ((ceG (ceHalfPhi h u) + ceG'' (ceHalfPhi h u)) *
      Real.cos (ceHalfPhi h u)) * ceHalfPhi' h u := by rfl

private def dU1phi (φ : ℝ) : ℝ := (-ceG' φ * Real.cos φ - ceG φ * Real.sin φ) / ceG φ ^ 2
private def dU2phi (φ : ℝ) : ℝ := (ceG φ * Real.cos φ - ceG' φ * Real.sin φ) / ceG φ ^ 2
private def ddU1phi (φ : ℝ) : ℝ :=
  ((2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)) * Real.cos φ +
    2 * ceG φ * ceG' φ * Real.sin φ) / ceG φ ^ 3
private def ddU2phi (φ : ℝ) : ℝ :=
  ((2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)) * Real.sin φ -
    2 * ceG φ * ceG' φ * Real.cos φ) / ceG φ ^ 3
private def dP1phi (φ : ℝ) : ℝ := -(ceG φ + ceG'' φ) * Real.sin φ
private def dP2phi (φ : ℝ) : ℝ := (ceG φ + ceG'' φ) * Real.cos φ
private def ddP1phi (φ : ℝ) : ℝ :=
  -(ceG' φ + ceG''' φ) * Real.sin φ - (ceG φ + ceG'' φ) * Real.cos φ
private def ddP2phi (φ : ℝ) : ℝ :=
  (ceG' φ + ceG''' φ) * Real.cos φ - (ceG φ + ceG'' φ) * Real.sin φ

private def ceDDU1u (h : Bool) (u : ℝ) : ℝ :=
  ddU1phi (ceHalfPhi h u) * ceHalfPhi' h u ^ 2 + dU1phi (ceHalfPhi h u) * ceHalfPhi'' h u
private def ceDDU2u (h : Bool) (u : ℝ) : ℝ :=
  ddU2phi (ceHalfPhi h u) * ceHalfPhi' h u ^ 2 + dU2phi (ceHalfPhi h u) * ceHalfPhi'' h u
private def ceDDP1u (h : Bool) (u : ℝ) : ℝ :=
  ddP1phi (ceHalfPhi h u) * ceHalfPhi' h u ^ 2 + dP1phi (ceHalfPhi h u) * ceHalfPhi'' h u
private def ceDDP2u (h : Bool) (u : ℝ) : ℝ :=
  ddP2phi (ceHalfPhi h u) * ceHalfPhi' h u ^ 2 + dP2phi (ceHalfPhi h u) * ceHalfPhi'' h u

private lemma hasDerivAt_dU1phi (φ : ℝ) : HasDerivAt dU1phi (ddU1phi φ) φ := by
  have hG := hasDerivAt_ceG φ; have hG' := hasDerivAt_ceG' φ
  have hd := ((hG'.neg.mul (Real.hasDerivAt_cos φ)).sub (hG.mul (Real.hasDerivAt_sin φ))).div
    (hG.pow 2) (pow_ne_zero 2 (ceG_ne_zero φ))
  convert hd using 1
  · funext x; simp [dU1phi]
  · unfold ddU1phi; simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]
    field_simp [ceG_ne_zero φ]; ring

private lemma hasDerivAt_dU2phi (φ : ℝ) : HasDerivAt dU2phi (ddU2phi φ) φ := by
  have hG := hasDerivAt_ceG φ; have hG' := hasDerivAt_ceG' φ
  have hd := ((hG.mul (Real.hasDerivAt_cos φ)).sub (hG'.mul (Real.hasDerivAt_sin φ))).div
    (hG.pow 2) (pow_ne_zero 2 (ceG_ne_zero φ))
  convert hd using 1
  · funext x; simp [dU2phi]
  · unfold ddU2phi; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [ceG_ne_zero φ]; ring

private lemma hasDerivAt_dP1phi (φ : ℝ) : HasDerivAt dP1phi (ddP1phi φ) φ := by
  have hd := ((hasDerivAt_ceG φ).add (hasDerivAt_ceG'' φ)).neg.mul (Real.hasDerivAt_sin φ)
  convert hd using 1
  · funext x; simp [dP1phi]
  · unfold ddP1phi; simp only [Pi.neg_apply, Pi.add_apply]; ring

private lemma hasDerivAt_dP2phi (φ : ℝ) : HasDerivAt dP2phi (ddP2phi φ) φ := by
  have hd := ((hasDerivAt_ceG φ).add (hasDerivAt_ceG'' φ)).mul (Real.hasDerivAt_cos φ)
  convert hd using 1
  · funext x; simp [dP2phi]
  · unfold ddP2phi; simp only [Pi.add_apply]; ring

private lemma hasDerivAt_ceU1u (h : Bool) (u : ℝ) : HasDerivAt (ceU1u h) (ceDU1u h u) u := by
  set φ := ceHalfPhi h u
  have h1 : HasDerivAt (fun x ↦ Real.cos x / ceG x) (dU1phi φ) φ := by
    have hd := (Real.hasDerivAt_cos φ).div (hasDerivAt_ceG φ) (ceG_ne_zero φ)
    convert hd using 1; unfold dU1phi; ring
  have hd := h1.comp u (hasDerivAt_ceHalfPhi h u)
  convert hd using 1
  · funext x; simp [ceU1u]
  · unfold ceDU1u dU1phi; rfl

private lemma hasDerivAt_ceU2u (h : Bool) (u : ℝ) : HasDerivAt (ceU2u h) (ceDU2u h u) u := by
  set φ := ceHalfPhi h u
  have h1 : HasDerivAt (fun x ↦ Real.sin x / ceG x) (dU2phi φ) φ := by
    have hd := (Real.hasDerivAt_sin φ).div (hasDerivAt_ceG φ) (ceG_ne_zero φ)
    convert hd using 1; unfold dU2phi; ring
  have hd := h1.comp u (hasDerivAt_ceHalfPhi h u)
  convert hd using 1
  · funext x; simp [ceU2u]
  · unfold ceDU2u dU2phi; rfl

private lemma hasDerivAt_ceP1u (h : Bool) (u : ℝ) : HasDerivAt (ceP1u h) (ceDP1u h u) u := by
  set φ := ceHalfPhi h u
  have h1 : HasDerivAt (fun x ↦ ceG x * Real.cos x - ceG' x * Real.sin x) (dP1phi φ) φ := by
    have hd := ((hasDerivAt_ceG φ).mul (Real.hasDerivAt_cos φ)).sub
      ((hasDerivAt_ceG' φ).mul (Real.hasDerivAt_sin φ))
    convert hd using 1; unfold dP1phi; ring
  have hd := h1.comp u (hasDerivAt_ceHalfPhi h u)
  convert hd using 1
  · funext x; simp [ceP1u]
  · unfold ceDP1u dP1phi; rfl

private lemma hasDerivAt_ceP2u (h : Bool) (u : ℝ) : HasDerivAt (ceP2u h) (ceDP2u h u) u := by
  set φ := ceHalfPhi h u
  have h1 : HasDerivAt (fun x ↦ ceG x * Real.sin x + ceG' x * Real.cos x) (dP2phi φ) φ := by
    have hd := ((hasDerivAt_ceG φ).mul (Real.hasDerivAt_sin φ)).add
      ((hasDerivAt_ceG' φ).mul (Real.hasDerivAt_cos φ))
    convert hd using 1; unfold dP2phi; ring
  have hd := h1.comp u (hasDerivAt_ceHalfPhi h u)
  convert hd using 1
  · funext x; simp [ceP2u]
  · unfold ceDP2u dP2phi; rfl

private lemma hasDerivAt_ceDU1u (h : Bool) (u : ℝ) : HasDerivAt (ceDU1u h) (ceDDU1u h u) u := by
  have hd := ((hasDerivAt_dU1phi _).comp u (hasDerivAt_ceHalfPhi h u)).mul
    (hasDerivAt_ceHalfPhi' h u)
  convert hd using 1
  · funext x; simp [ceDU1u, dU1phi]
  · unfold ceDDU1u; simp only [Function.comp_apply]; ring

private lemma hasDerivAt_ceDU2u (h : Bool) (u : ℝ) : HasDerivAt (ceDU2u h) (ceDDU2u h u) u := by
  have hd := ((hasDerivAt_dU2phi _).comp u (hasDerivAt_ceHalfPhi h u)).mul
    (hasDerivAt_ceHalfPhi' h u)
  convert hd using 1
  · funext x; simp [ceDU2u, dU2phi]
  · unfold ceDDU2u; simp only [Function.comp_apply]; ring

private lemma hasDerivAt_ceDP1u (h : Bool) (u : ℝ) : HasDerivAt (ceDP1u h) (ceDDP1u h u) u := by
  have hd := ((hasDerivAt_dP1phi _).comp u (hasDerivAt_ceHalfPhi h u)).mul
    (hasDerivAt_ceHalfPhi' h u)
  convert hd using 1
  · funext x; simp [ceDP1u, dP1phi]
  · unfold ceDDP1u; simp only [Function.comp_apply]; ring

private lemma hasDerivAt_ceDP2u (h : Bool) (u : ℝ) : HasDerivAt (ceDP2u h) (ceDDP2u h u) u := by
  have hd := ((hasDerivAt_dP2phi _).comp u (hasDerivAt_ceHalfPhi h u)).mul
    (hasDerivAt_ceHalfPhi' h u)
  convert hd using 1
  · funext x; simp [ceDP2u, dP2phi]
  · unfold ceDDP2u; simp only [Function.comp_apply]; ring

private lemma abs_dot2_le {a1 a2 b1 b2 ma mb : ℝ} (hma : 0 ≤ ma) (hmb : 0 ≤ mb)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ ma ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ mb ^ 2) :
    |a1 * b1 + a2 * b2| ≤ ma * mb := by
  have hsq : (a1 * b1 + a2 * b2) ^ 2 ≤ (ma * mb) ^ 2 := by
    have hid : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 =
        (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
    have hmul : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ ma ^ 2 * mb ^ 2 :=
      mul_le_mul ha hb (by positivity) (by positivity)
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hma hmb]

private lemma sq_norm_add_le {v1 v2 w1 w2 mv mw : ℝ} (hmv : 0 ≤ mv) (hmw : 0 ≤ mw)
    (hv : v1 ^ 2 + v2 ^ 2 ≤ mv ^ 2) (hw : w1 ^ 2 + w2 ^ 2 ≤ mw ^ 2) :
    (v1 + w1) ^ 2 + (v2 + w2) ^ 2 ≤ (mv + mw) ^ 2 := by
  have hdot := (abs_le.mp (abs_dot2_le hmv hmw hv hw)).2
  nlinarith

/-- Euclidean squared-norm bound for `cePsi`. -/
theorem norm_sq_cePu (h : Bool) (u : ℝ) :
    ceP1u h u ^ 2 + ceP2u h u ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hG := ceG_bounds φ; have hG' := abs_le.mp (abs_ceG'_le φ)
  have hid : ceP1u h u ^ 2 + ceP2u h u ^ 2 =
      (ceG φ ^ 2 + ceG' φ ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
    simp only [ceP1u, ceP2u, cePsi_fst, cePsi_snd, φ]; ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one]; nlinarith

/-- Euclidean squared-norm bound for `d/du cePsi`. -/
theorem norm_sq_ceDPu (h : Bool) (u : ℝ) :
    ceDP1u h u ^ 2 + ceDP2u h u ^ 2 ≤ (27 / 5 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hgg := abs_ceG_add_ceG''_le φ
  have hp1 := ceHalfPhi'_bounds h u
  have hid : ceDP1u h u ^ 2 + ceDP2u h u ^ 2 =
      ((ceG φ + ceG'' φ) * ceHalfPhi' h u) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
    simp only [ceDP1u, ceDP2u, φ]; ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one]
  have hprod : |(ceG φ + ceG'' φ) * ceHalfPhi' h u| ≤ 27 / 5 := by
    rw [abs_mul, abs_of_pos hp1.1]
    exact (mul_le_mul hgg hp1.2 hp1.1.le (by norm_num)).trans (by norm_num)
  have := abs_le.mp hprod; nlinarith

private lemma norm_sq_ceDDPu (h : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ceDDP1u h u ^ 2 + ceDDP2u h u ^ 2 ≤ (43 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hgg := abs_le.mp (abs_ceG_add_ceG''_le φ)
  have h13 := abs_le.mp (abs_ceG'_add_ceG'''_le φ)
  have hp1 := ceHalfPhi'_bounds h u
  have hv : (ddP1phi φ * ceHalfPhi' h u ^ 2) ^ 2 + (ddP2phi φ * ceHalfPhi' h u ^ 2) ^ 2 ≤
      (394 / 10 : ℝ) ^ 2 := by
    have hid : (ddP1phi φ * ceHalfPhi' h u ^ 2) ^ 2 + (ddP2phi φ * ceHalfPhi' h u ^ 2) ^ 2 =
        ((ceG' φ + ceG''' φ) ^ 2 + (ceG φ + ceG'' φ) ^ 2) *
          (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (ceHalfPhi' h u ^ 2) ^ 2 := by
      unfold ddP1phi ddP2phi; ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
    have hsum : (ceG' φ + ceG''' φ) ^ 2 + (ceG φ + ceG'' φ) ^ 2 ≤ (197 / 20 : ℝ) ^ 2 := by nlinarith
    have hp2 : ceHalfPhi' h u ^ 2 ≤ 4 := by nlinarith
    have hp4 : (ceHalfPhi' h u ^ 2) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (ceHalfPhi' h u)]
    nlinarith [sq_nonneg (ceHalfPhi' h u ^ 2)]
  have hw : (dP1phi φ * ceHalfPhi'' h u) ^ 2 + (dP2phi φ * ceHalfPhi'' h u) ^ 2 ≤
      (36 / 10 : ℝ) ^ 2 := by
    have hid : (dP1phi φ * ceHalfPhi'' h u) ^ 2 + (dP2phi φ * ceHalfPhi'' h u) ^ 2 =
        ((ceG φ + ceG'' φ) * ceHalfPhi'' h u) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
      unfold dP1phi dP2phi; ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
    have hmul : |(ceG φ + ceG'' φ) * ceHalfPhi'' h u| ≤ 36 / 10 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_ceG_add_ceG''_le φ) (abs_ceHalfPhi''_le h hu)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have := abs_le.mp hmul; nlinarith
  exact (sq_norm_add_le (by norm_num) (by norm_num) hv hw).trans (by norm_num)

/-- Euclidean squared-norm bound for `ceU`. -/
theorem norm_sq_ceUu (h : Bool) (u : ℝ) :
    ceU1u h u ^ 2 + ceU2u h u ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hG := ceG_bounds φ
  have hGpos : (0 : ℝ) < ceG φ := by linarith
  have hid : ceU1u h u ^ 2 + ceU2u h u ^ 2 =
      (Real.sin φ ^ 2 + Real.cos φ ^ 2) / ceG φ ^ 2 := by
    simp only [ceU1u, ceU2u, ceU_fst, ceU_snd, φ]; ring
  rw [hid, Real.sin_sq_add_cos_sq, div_le_iff₀ (by positivity)]
  nlinarith

private lemma norm_sq_dUphi (φ : ℝ) :
    dU1phi φ ^ 2 + dU2phi φ ^ 2 ≤ (18 / 10 : ℝ) ^ 2 := by
  have hG := ceG_bounds φ
  have hGpos : (0 : ℝ) < ceG φ := by linarith
  have hG' := abs_le.mp (abs_ceG'_le φ)
  have hid : dU1phi φ ^ 2 + dU2phi φ ^ 2 =
      (ceG φ ^ 2 + ceG' φ ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) / ceG φ ^ 4 := by
    unfold dU1phi dU2phi; ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one, div_le_iff₀ (by positivity)]
  have hG2 : (21 / 25 : ℝ) ^ 2 ≤ ceG φ ^ 2 := by nlinarith
  have hG4 : (21 / 25 : ℝ) ^ 4 ≤ ceG φ ^ 4 := by nlinarith
  nlinarith

/-- Euclidean squared-norm bound for `d/du ceU`. -/
theorem norm_sq_ceDUu (h : Bool) (u : ℝ) :
    ceDU1u h u ^ 2 + ceDU2u h u ^ 2 ≤ (18 / 5 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hp1 := ceHalfPhi'_bounds h u
  have hd := norm_sq_dUphi φ
  have hid : ceDU1u h u ^ 2 + ceDU2u h u ^ 2 =
      (dU1phi φ ^ 2 + dU2phi φ ^ 2) * ceHalfPhi' h u ^ 2 := by
    simp only [ceDU1u, ceDU2u, dU1phi, dU2phi, φ]; ring
  rw [hid]
  have hp2 : ceHalfPhi' h u ^ 2 ≤ 4 := by nlinarith
  nlinarith

private lemma norm_sq_ceDDUu (h : Bool) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ceDDU1u h u ^ 2 + ceDDU2u h u ^ 2 ≤ (27 : ℝ) ^ 2 := by
  set φ := ceHalfPhi h u
  have hG := ceG_bounds φ
  have hGpos : (0 : ℝ) < ceG φ := by linarith
  have hG' := abs_le.mp (abs_ceG'_le φ)
  have hp1 := ceHalfPhi'_bounds h u
  have hp2 := abs_le.mp (abs_ceHalfPhi''_le h hu)
  have hdd : ddU1phi φ ^ 2 + ddU2phi φ ^ 2 ≤ (121 / 20 : ℝ) ^ 2 := by
    have hid : ddU1phi φ ^ 2 + ddU2phi φ ^ 2 =
        ((2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)) ^ 2 / ceG φ ^ 6 +
         (2 * ceG' φ) ^ 2 / ceG φ ^ 4) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
      unfold ddU1phi ddU2phi
      field_simp [ceG_ne_zero φ]; ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
    have hrad : |2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)| ≤
        2 * (9 / 20 : ℝ) ^ 2 + (29 / 25) * (133 / 50) := by
      have h1 : |ceG φ * (ceG φ + ceG'' φ)| ≤ (29 / 25) * (133 / 50) := by
        rw [abs_mul, abs_of_pos hGpos]
        exact mul_le_mul hG.2 (abs_ceG_add_ceG''_le φ) (abs_nonneg _) (by norm_num)
      have h2 : |2 * ceG' φ ^ 2| ≤ 2 * (9 / 20 : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      exact (abs_sub _ _).trans (add_le_add h2 h1)
    have hG2 : (21 / 25 : ℝ) ^ 2 ≤ ceG φ ^ 2 := by nlinarith
    have hG3 : (21 / 25 : ℝ) ^ 3 ≤ ceG φ ^ 3 := by nlinarith
    have hG4 : (21 / 25 : ℝ) ^ 4 ≤ ceG φ ^ 4 := by nlinarith
    have hG6 : (21 / 25 : ℝ) ^ 6 ≤ ceG φ ^ 6 := by nlinarith
    have hrad' := abs_le.mp hrad
    have hrad2 : (2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)) ^ 2 ≤
        (2 * (9 / 20 : ℝ) ^ 2 + (29 / 25) * (133 / 50)) ^ 2 := by nlinarith
    have htan2 : (2 * ceG' φ) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith
    have hr_div : (2 * ceG' φ ^ 2 - ceG φ * (ceG φ + ceG'' φ)) ^ 2 / ceG φ ^ 6 ≤
        (2 * (9 / 20 : ℝ) ^ 2 + (29 / 25) * (133 / 50)) ^ 2 / (21 / 25 : ℝ) ^ 6 := by
      exact (div_le_div_of_nonneg_right hrad2 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hG6)
    have ht_div : (2 * ceG' φ) ^ 2 / ceG φ ^ 4 ≤ (9 / 10 : ℝ) ^ 2 / (21 / 25 : ℝ) ^ 4 := by
      exact (div_le_div_of_nonneg_right htan2 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hG4)
    linarith
  have hv : (ddU1phi φ * ceHalfPhi' h u ^ 2) ^ 2 + (ddU2phi φ * ceHalfPhi' h u ^ 2) ^ 2 ≤
      (242 / 10 : ℝ) ^ 2 := by
    have hid : (ddU1phi φ * ceHalfPhi' h u ^ 2) ^ 2 + (ddU2phi φ * ceHalfPhi' h u ^ 2) ^ 2 =
        (ddU1phi φ ^ 2 + ddU2phi φ ^ 2) * (ceHalfPhi' h u ^ 2) ^ 2 := by ring
    rw [hid]
    have hp2' : ceHalfPhi' h u ^ 2 ≤ 4 := by nlinarith
    have hp4 : (ceHalfPhi' h u ^ 2) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (ceHalfPhi' h u)]
    nlinarith [sq_nonneg (ceHalfPhi' h u ^ 2)]
  have hw : (dU1phi φ * ceHalfPhi'' h u) ^ 2 + (dU2phi φ * ceHalfPhi'' h u) ^ 2 ≤
      (25 / 10 : ℝ) ^ 2 := by
    have hid : (dU1phi φ * ceHalfPhi'' h u) ^ 2 + (dU2phi φ * ceHalfPhi'' h u) ^ 2 =
        (dU1phi φ ^ 2 + dU2phi φ ^ 2) * ceHalfPhi'' h u ^ 2 := by ring
    rw [hid]
    have hp2sq : ceHalfPhi'' h u ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_sq_dUphi φ]
  exact (sq_norm_add_le (by norm_num) (by norm_num) hv hw).trans (by norm_num)

/-! ### Second-order Taylor remainder bounds for `ceA` and `ceDetS` -/

private lemma taylor_rem_bound {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ M) :
    |f 1 - f 0 - f' 0| ≤ M / 2 := by
  have hupper : ∀ {g g' g'' : ℝ → ℝ},
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ M) →
      g 1 - g 0 - g' 0 ≤ M / 2 := by
    intro g g' g'' hg hg' hg''
    let p : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0 - (M / 2) * t ^ 2
    let p' : ℝ → ℝ := fun t ↦ g' t - g' 0 - M * t
    have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' t) t := by
      intro t ht
      have h1 := ((hg t ht).sub (hasDerivAt_const t (g 0))).sub
        ((hasDerivAt_id t).mul_const (g' 0))
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (M / 2)
      convert h1.sub h2 using 1
      · funext s; simp only [p, Pi.sub_apply, Pi.pow_apply, id_eq]
      · simp only [p', id_eq]; norm_num; ring
    have hp' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p' (g'' t - M) t := by
      intro t ht
      have h1 := (hg' t ht).sub (hasDerivAt_const t (g' 0))
      have h2 := (hasDerivAt_id t).const_mul M
      convert h1.sub h2 using 1
      · funext s; simp only [p', Pi.sub_apply, id_eq]
      · ring
    have hp'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, p' t ≤ 0 := by
      intro t ht
      have hanti : AntitoneOn p' (Set.Icc 0 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
          (fun x hx ↦ (hp' x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hp' x (interior_subset hx)).hasDerivWithinAt)
          (fun x hx ↦ by linarith [hg'' x (interior_subset hx)])
      have hle := hanti ⟨le_rfl, zero_le_one⟩ ht ht.1
      simpa [p'] using hle
    have hp_anti : AntitoneOn p (Set.Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hp x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ hp'_nonpos x (interior_subset hx))
    have h1 := hp_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [p] at h1; linarith
  rw [abs_le]
  constructor
  · have hneg := hupper (g := fun t ↦ -f t) (g' := fun t ↦ -f' t) (g'' := fun t ↦ -f'' t)
      (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ (hf' t ht).neg)
      (fun t ht ↦ by linarith [(abs_le.mp (hM t ht)).1])
    linarith
  · exact hupper hf hf' (fun t ht ↦ (abs_le.mp (hM t ht)).2)

/-- Gram pairing in Weierstrass coordinates. -/
def ceAu (hi hj : Bool) (ui uj : ℝ) : ℝ := ceA (ceHalfPhi hi ui) (ceHalfPhi hj uj)

/-- First partial derivative of `ceAu` in its first argument. -/
def ceDA1u (hi hj : Bool) (ui uj : ℝ) : ℝ :=
  ceDP1u hi ui * ceU1u hj uj + ceDP2u hi ui * ceU2u hj uj

/-- First partial derivative of `ceAu` in its second argument. -/
def ceDA2u (hi hj : Bool) (ui uj : ℝ) : ℝ :=
  ceP1u hi ui * ceDU1u hj uj + ceP2u hi ui * ceDU2u hj uj

/-- Unfolding lemma for `ceAu`. -/
theorem ceAu_eq (hi hj : Bool) (ui uj : ℝ) :
    ceAu hi hj ui uj = ceP1u hi ui * ceU1u hj uj + ceP2u hi ui * ceU2u hj uj := by
  rw [ceAu, ceA_def]; rfl

/-- Unfolding lemma for `ceDA1u`. -/
theorem ceDA1u_eq (hi hj : Bool) (ui uj : ℝ) :
    ceDA1u hi hj ui uj = ceDP1u hi ui * ceU1u hj uj + ceDP2u hi ui * ceU2u hj uj := by rfl

/-- Unfolding lemma for `ceDA2u`. -/
theorem ceDA2u_eq (hi hj : Bool) (ui uj : ℝ) :
    ceDA2u hi hj ui uj = ceP1u hi ui * ceDU1u hj uj + ceP2u hi ui * ceDU2u hj uj := by rfl

/-- Uniform bound `|ceAu| ≤ 3/2`. -/
theorem abs_ceAu_le (hi hj : Bool) (ui uj : ℝ) : |ceAu hi hj ui uj| ≤ 3 / 2 := by
  rw [ceAu_eq]
  exact (abs_dot2_le (by norm_num) (by norm_num) (norm_sq_cePu hi ui) (norm_sq_ceUu hj uj)).trans
    (by norm_num)

/-- Uniform bound `|ceDA1u| ≤ 13/2`. -/
theorem abs_ceDA1u_le (hi hj : Bool) (ui uj : ℝ) : |ceDA1u hi hj ui uj| ≤ 13 / 2 :=
  (abs_dot2_le (by norm_num) (by norm_num) (norm_sq_ceDPu hi ui) (norm_sq_ceUu hj uj)).trans
    (by norm_num)

/-- Uniform bound `|ceDA2u| ≤ 9/2`. -/
theorem abs_ceDA2u_le (hi hj : Bool) (ui uj : ℝ) : |ceDA2u hi hj ui uj| ≤ 9 / 2 :=
  (abs_dot2_le (by norm_num) (by norm_num) (norm_sq_cePu hi ui) (norm_sq_ceDUu hj uj)).trans
    (by norm_num)

private lemma ceAu_seg_derivs (hi hj : Bool) {mi mj ui uj ri rj : ℝ}
    (hmi : mi ∈ Set.Icc (0 : ℝ) 1) (hmj : mj ∈ Set.Icc (0 : ℝ) 1)
    (hui : ui ∈ Set.Icc (0 : ℝ) 1) (huj : uj ∈ Set.Icc (0 : ℝ) 1)
    (hri : |ui - mi| ≤ ri) (hrj : |uj - mj| ≤ rj) :
    let δi := ui - mi
    let δj := uj - mj
    let f : ℝ → ℝ := fun t ↦ ceAu hi hj (mi + t * δi) (mj + t * δj)
    let f' : ℝ → ℝ := fun t ↦
      ceDA1u hi hj (mi + t * δi) (mj + t * δj) * δi +
      ceDA2u hi hj (mi + t * δi) (mj + t * δj) * δj
    ∃ f'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ (13 / 2) * ri + (9 / 2) * rj) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ 52 * ri ^ 2 + 40 * ri * rj + 34 * rj ^ 2) := by
  intro δi δj f f'
  let xi : ℝ → ℝ := fun t ↦ mi + t * δi
  let xj : ℝ → ℝ := fun t ↦ mj + t * δj
  let f'' : ℝ → ℝ := fun t ↦
    (ceDDP1u hi (xi t) * ceU1u hj (xj t) + ceDDP2u hi (xi t) * ceU2u hj (xj t)) * δi ^ 2 +
    2 * (ceDP1u hi (xi t) * ceDU1u hj (xj t) + ceDP2u hi (xi t) * ceDU2u hj (xj t)) * (δi * δj) +
    (ceP1u hi (xi t) * ceDDU1u hj (xj t) + ceP2u hi (xi t) * ceDDU2u hj (xj t)) * δj ^ 2
  have hxi : ∀ t, HasDerivAt xi δi t := fun t ↦ by
    have := (hasDerivAt_const t mi).add ((hasDerivAt_id t).mul_const δi)
    convert this using 1; · funext s; simp only [xi, Pi.add_apply, id_eq]
    · ring
  have hxj : ∀ t, HasDerivAt xj δj t := fun t ↦ by
    have := (hasDerivAt_const t mj).add ((hasDerivAt_id t).mul_const δj)
    convert this using 1; · funext s; simp only [xj, Pi.add_apply, id_eq]
    · ring
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t _
    have h1 := ((hasDerivAt_ceP1u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceU1u hj (xj t)).comp t (hxj t))
    have h2 := ((hasDerivAt_ceP2u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceU2u hj (xj t)).comp t (hxj t))
    convert h1.add h2 using 1
    · funext s; simp only [f, ceAu_eq, xi, xj]; rfl
    · simp only [f', ceDA1u, ceDA2u, Function.comp_apply, xi, xj]; ring
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := by
    intro t _
    have h1 := ((((hasDerivAt_ceDP1u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceU1u hj (xj t)).comp t (hxj t))).add
      (((hasDerivAt_ceDP2u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceU2u hj (xj t)).comp t (hxj t)))).mul_const δi
    have h2 := ((((hasDerivAt_ceP1u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceDU1u hj (xj t)).comp t (hxj t))).add
      (((hasDerivAt_ceP2u hi (xi t)).comp t (hxi t)).mul
      ((hasDerivAt_ceDU2u hj (xj t)).comp t (hxj t)))).mul_const δj
    convert h1.add h2 using 1
    · funext s; simp only [f', ceDA1u, ceDA2u, xi, xj]; rfl
    · simp only [f'', Function.comp_apply, xi, xj]; ring
  have hf'_b : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ (13 / 2) * ri + (9 / 2) * rj := by
    intro t _
    have h1 : |ceDA1u hi hj (xi t) (xj t) * δi| ≤ (13 / 2) * ri := by
      rw [abs_mul]; exact mul_le_mul (abs_ceDA1u_le _ _ _ _) hri (abs_nonneg _) (by norm_num)
    have h2 : |ceDA2u hi hj (xi t) (xj t) * δj| ≤ (9 / 2) * rj := by
      rw [abs_mul]; exact mul_le_mul (abs_ceDA2u_le _ _ _ _) hrj (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hf''_b : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ 52 * ri ^ 2 + 40 * ri * rj + 34 * rj ^ 2 := by
    intro t ht
    have hxi_in : xi t ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> simp only [xi, δi] <;> nlinarith [ht.1, ht.2, hmi.1, hmi.2, hui.1, hui.2]
    have hxj_in : xj t ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> simp only [xj, δj] <;> nlinarith [ht.1, ht.2, hmj.1, hmj.2, huj.1, huj.2]
    have hri0 : 0 ≤ ri := (abs_nonneg _).trans hri
    have hrj0 : 0 ≤ rj := (abs_nonneg _).trans hrj
    have hdi2 : |δi ^ 2| ≤ ri ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg δi]
    have hdj2 : |δj ^ 2| ≤ rj ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg δj]
    have hdij : |δi * δj| ≤ ri * rj := by
      rw [abs_mul]; exact mul_le_mul hri hrj (abs_nonneg _) hri0
    have t1 : |(ceDDP1u hi (xi t) * ceU1u hj (xj t) + ceDDP2u hi (xi t) * ceU2u hj (xj t)) *
        δi ^ 2| ≤ 52 * ri ^ 2 := by
      rw [abs_mul]
      have hd := (abs_dot2_le (by norm_num) (by norm_num)
        (norm_sq_ceDDPu hi hxi_in) (norm_sq_ceUu hj (xj t))).trans
        (by norm_num : (43 : ℝ) * (6 / 5) ≤ 52)
      exact mul_le_mul hd hdi2 (abs_nonneg _) (by norm_num)
    have t2 : |2 * (ceDP1u hi (xi t) * ceDU1u hj (xj t) + ceDP2u hi (xi t) * ceDU2u hj (xj t)) *
        (δi * δj)| ≤ 40 * ri * rj := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hd := (abs_dot2_le (by norm_num) (by norm_num)
        (norm_sq_ceDPu hi (xi t)) (norm_sq_ceDUu hj (xj t))).trans
        (by norm_num : (27 / 5 : ℝ) * (18 / 5) ≤ 20)
      have := mul_le_mul (by linarith : 2 * |ceDP1u hi (xi t) * ceDU1u hj (xj t) +
        ceDP2u hi (xi t) * ceDU2u hj (xj t)| ≤ 40) hdij (abs_nonneg _) (by norm_num)
      linarith
    have t3 : |(ceP1u hi (xi t) * ceDDU1u hj (xj t) + ceP2u hi (xi t) * ceDDU2u hj (xj t)) *
        δj ^ 2| ≤ 34 * rj ^ 2 := by
      rw [abs_mul]
      have hd := (abs_dot2_le (by norm_num) (by norm_num)
        (norm_sq_cePu hi (xi t)) (norm_sq_ceDDUu hj hxj_in)).trans
        (by norm_num : (5 / 4 : ℝ) * 27 ≤ 34)
      exact mul_le_mul hd hdj2 (abs_nonneg _) (by norm_num)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  exact ⟨f'', hf, hf', hf'_b, hf''_b⟩

/-- Centered-form 1st-order Taylor bound for `ceAu`. -/
theorem ceAu_taylor_bound (hi hj : Bool) {mi mj ui uj ri rj : ℝ}
    (hmi : mi ∈ Set.Icc (0 : ℝ) 1) (hmj : mj ∈ Set.Icc (0 : ℝ) 1)
    (hui : ui ∈ Set.Icc (0 : ℝ) 1) (huj : uj ∈ Set.Icc (0 : ℝ) 1)
    (hri : |ui - mi| ≤ ri) (hrj : |uj - mj| ≤ rj) :
    |ceAu hi hj ui uj - ceAu hi hj mi mj| ≤
      |ceDA1u hi hj mi mj| * ri + |ceDA2u hi hj mi mj| * rj +
      (26 * ri ^ 2 + 20 * ri * rj + 17 * rj ^ 2) := by
  obtain ⟨f'', hf, hf', _, hf''_b⟩ := ceAu_seg_derivs hi hj hmi hmj hui huj hri hrj
  have ht := taylor_rem_bound hf hf' hf''_b
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at ht
  have h1 : |ceDA1u hi hj mi mj * (ui - mi)| ≤ |ceDA1u hi hj mi mj| * ri := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hri (abs_nonneg _)
  have h2 : |ceDA2u hi hj mi mj * (uj - mj)| ≤ |ceDA2u hi hj mi mj| * rj := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrj (abs_nonneg _)
  have hsplit : ceAu hi hj ui uj - ceAu hi hj mi mj =
      (ceAu hi hj ui uj - ceAu hi hj mi mj -
        (ceDA1u hi hj mi mj * (ui - mi) + ceDA2u hi hj mi mj * (uj - mj))) +
      (ceDA1u hi hj mi mj * (ui - mi) + ceDA2u hi hj mi mj * (uj - mj)) := by ring
  rw [hsplit]
  have := (abs_add_le _ _).trans (add_le_add ht ((abs_add_le _ _).trans (add_le_add h1 h2)))
  linarith

private lemma cePairProd_taylor_bound (hi hj : Bool) {mi mj ui uj ri rj : ℝ}
    (hmi : mi ∈ Set.Icc (0 : ℝ) 1) (hmj : mj ∈ Set.Icc (0 : ℝ) 1)
    (hui : ui ∈ Set.Icc (0 : ℝ) 1) (huj : uj ∈ Set.Icc (0 : ℝ) 1)
    (hri : |ui - mi| ≤ ri) (hrj : |uj - mj| ≤ rj) :
    let d1 := ceDA1u hi hj mi mj * ceAu hj hi mj mi + ceAu hi hj mi mj * ceDA2u hj hi mj mi
    let d2 := ceDA2u hi hj mi mj * ceAu hj hi mj mi + ceAu hi hj mi mj * ceDA1u hj hi mj mi
    |ceAu hi hj ui uj * ceAu hj hi uj ui - ceAu hi hj mi mj * ceAu hj hi mj mi -
      (d1 * (ui - mi) + d2 * (uj - mj))| ≤
      94 * (ri ^ 2 + rj ^ 2) + 123 * (ri * rj) := by
  intro d1 d2
  obtain ⟨f1'', hf1, hf1', hf1'_b, hf1''_b⟩ := ceAu_seg_derivs hi hj hmi hmj hui huj hri hrj
  obtain ⟨f2'', hf2, hf2', hf2'_b, hf2''_b⟩ := ceAu_seg_derivs hj hi hmj hmi huj hui hrj hri
  set δi := ui - mi; set δj := uj - mj
  let f1 : ℝ → ℝ := fun t ↦ ceAu hi hj (mi + t * δi) (mj + t * δj)
  let f2 : ℝ → ℝ := fun t ↦ ceAu hj hi (mj + t * δj) (mi + t * δi)
  let f1' : ℝ → ℝ := fun t ↦
    ceDA1u hi hj (mi + t * δi) (mj + t * δj) * δi + ceDA2u hi hj (mi + t * δi) (mj + t * δj) * δj
  let f2' : ℝ → ℝ := fun t ↦
    ceDA1u hj hi (mj + t * δj) (mi + t * δi) * δj + ceDA2u hj hi (mj + t * δj) (mi + t * δi) * δi
  let g : ℝ → ℝ := fun t ↦ f1 t * f2 t
  let g' : ℝ → ℝ := fun t ↦ f1' t * f2 t + f1 t * f2' t
  let g'' : ℝ → ℝ := fun t ↦ f1'' t * f2 t + 2 * (f1' t * f2' t) + f1 t * f2'' t
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ (hf1 t ht).mul (hf2 t ht)
  have hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hd := ((hf1' t ht).mul (hf2 t ht)).add ((hf1 t ht).mul (hf2' t ht))
    convert hd using 1; simp only [g'']; ring
  have hri0 : 0 ≤ ri := (abs_nonneg _).trans hri
  have hrj0 : 0 ≤ rj := (abs_nonneg _).trans hrj
  have hg''_b : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |g'' t| ≤ 188 * (ri ^ 2 + rj ^ 2) + 246 * (ri * rj) := by
    intro t ht
    have ha1 := abs_ceAu_le hi hj (mi + t * δi) (mj + t * δj)
    have ha2 := abs_ceAu_le hj hi (mj + t * δj) (mi + t * δi)
    have t1 : |f1'' t * f2 t| ≤ (3 / 2) * (52 * ri ^ 2 + 40 * ri * rj + 34 * rj ^ 2) := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul ha2 (hf1''_b t ht) (abs_nonneg _) (by norm_num)
    have t3 : |f1 t * f2'' t| ≤ (3 / 2) * (52 * rj ^ 2 + 40 * rj * ri + 34 * ri ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul ha1 (hf2''_b t ht) (abs_nonneg _) (by norm_num)
    have t2 : |2 * (f1' t * f2' t)| ≤
        2 * (((13 / 2) * ri + (9 / 2) * rj) * ((13 / 2) * rj + (9 / 2) * ri)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul (hf1'_b t ht) (hf2'_b t ht) (abs_nonneg _)
        (by linarith : (0 : ℝ) ≤ (13 / 2) * ri + (9 / 2) * rj)
      linarith
    have htri : |g'' t| ≤ |f1'' t * f2 t| + |2 * (f1' t * f2' t)| + |f1 t * f2'' t| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hbound : (3 / 2) * (52 * ri ^ 2 + 40 * ri * rj + 34 * rj ^ 2) +
        2 * (((13 / 2) * ri + (9 / 2) * rj) * ((13 / 2) * rj + (9 / 2) * ri)) +
        (3 / 2) * (52 * rj ^ 2 + 40 * rj * ri + 34 * ri ^ 2) ≤
        188 * (ri ^ 2 + rj ^ 2) + 246 * (ri * rj) := by
      nlinarith [sq_nonneg ri, sq_nonneg rj, mul_nonneg hri0 hrj0]
    exact htri.trans (by linarith)
  have ht := taylor_rem_bound hg hg' hg''_b
  have heq : g 1 - g 0 - g' 0 =
      ceAu hi hj ui uj * ceAu hj hi uj ui - ceAu hi hj mi mj * ceAu hj hi mj mi -
        (d1 * (ui - mi) + d2 * (uj - mj)) := by
    simp only [g, g', f1, f2, f1', f2', d1, d2, δi, δj, zero_mul, one_mul, add_zero,
      add_sub_cancel]; ring
  rw [heq] at ht; linarith

/-- Centered-form 1st-order Taylor lower bound for `ceDetS`. -/
theorem ceDetS_taylor_bound {h0 h1 h2 : Bool}
    {m0 m1 m2 u0 u1 u2 r0 r1 r2 : ℝ}
    (hm0 : m0 ∈ Set.Icc (0 : ℝ) 1) (hm1 : m1 ∈ Set.Icc (0 : ℝ) 1) (hm2 : m2 ∈ Set.Icc (0 : ℝ) 1)
    (hu0 : u0 ∈ Set.Icc (0 : ℝ) 1) (hu1 : u1 ∈ Set.Icc (0 : ℝ) 1) (hu2 : u2 ∈ Set.Icc (0 : ℝ) 1)
    (hr0 : |u0 - m0| ≤ r0) (hr1 : |u1 - m1| ≤ r1) (hr2 : |u2 - m2| ≤ r2) :
    let detM := 3 - (ceAu h0 h1 m0 m1 * ceAu h1 h0 m1 m0 +
      ceAu h0 h2 m0 m2 * ceAu h2 h0 m2 m0 + ceAu h1 h2 m1 m2 * ceAu h2 h1 m2 m1)
    let dd0 := -((ceDA1u h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h1 m0 m1 * ceDA2u h1 h0 m1 m0) +
      (ceDA1u h0 h2 m0 m2 * ceAu h2 h0 m2 m0 + ceAu h0 h2 m0 m2 * ceDA2u h2 h0 m2 m0))
    let dd1 := -((ceDA1u h1 h0 m1 m0 * ceAu h0 h1 m0 m1 + ceAu h1 h0 m1 m0 * ceDA2u h0 h1 m0 m1) +
      (ceDA1u h1 h2 m1 m2 * ceAu h2 h1 m2 m1 + ceAu h1 h2 m1 m2 * ceDA2u h2 h1 m2 m1))
    let dd2 := -((ceDA1u h2 h0 m2 m0 * ceAu h0 h2 m0 m2 + ceAu h2 h0 m2 m0 * ceDA2u h0 h2 m0 m2) +
      (ceDA1u h2 h1 m2 m1 * ceAu h1 h2 m1 m2 + ceAu h2 h1 m2 m1 * ceDA2u h1 h2 m1 m2))
    let detU := 3 - (ceAu h0 h1 u0 u1 * ceAu h1 h0 u1 u0 +
      ceAu h0 h2 u0 u2 * ceAu h2 h0 u2 u0 + ceAu h1 h2 u1 u2 * ceAu h2 h1 u2 u1)
    detM - (|dd0| * r0 + |dd1| * r1 + |dd2| * r2) -
      (188 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) + 123 * (r0 * r1 + r0 * r2 + r1 * r2)) ≤ detU := by
  intro detM dd0 dd1 dd2 detU
  have h01' := (abs_le.mp (cePairProd_taylor_bound h0 h1 hm0 hm1 hu0 hu1 hr0 hr1)).2
  have h02' := (abs_le.mp (cePairProd_taylor_bound h0 h2 hm0 hm2 hu0 hu2 hr0 hr2)).2
  have h12' := (abs_le.mp (cePairProd_taylor_bound h1 h2 hm1 hm2 hu1 hu2 hr1 hr2)).2
  have hl0 : -(dd0 * (u0 - m0)) ≤ |dd0| * r0 := by
    have := (abs_le.mp (show |dd0 * (u0 - m0)| ≤ |dd0| * r0 by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr0 (abs_nonneg _))).1
    linarith
  have hl1 : -(dd1 * (u1 - m1)) ≤ |dd1| * r1 := by
    have := (abs_le.mp (show |dd1 * (u1 - m1)| ≤ |dd1| * r1 by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))).1
    linarith
  have hl2 : -(dd2 * (u2 - m2)) ≤ |dd2| * r2 := by
    have := (abs_le.mp (show |dd2 * (u2 - m2)| ≤ |dd2| * r2 by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))).1
    linarith
  have hsum : detM - detU - (-(dd0 * (u0 - m0)) - dd1 * (u1 - m1) - dd2 * (u2 - m2)) =
      (ceAu h0 h1 u0 u1 * ceAu h1 h0 u1 u0 - ceAu h0 h1 m0 m1 * ceAu h1 h0 m1 m0 -
        ((ceDA1u h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h1 m0 m1 * ceDA2u h1 h0 m1 m0) *
          (u0 - m0) +
         (ceDA2u h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h1 m0 m1 * ceDA1u h1 h0 m1 m0) *
          (u1 - m1))) +
      (ceAu h0 h2 u0 u2 * ceAu h2 h0 u2 u0 - ceAu h0 h2 m0 m2 * ceAu h2 h0 m2 m0 -
        ((ceDA1u h0 h2 m0 m2 * ceAu h2 h0 m2 m0 + ceAu h0 h2 m0 m2 * ceDA2u h2 h0 m2 m0) *
          (u0 - m0) +
         (ceDA2u h0 h2 m0 m2 * ceAu h2 h0 m2 m0 + ceAu h0 h2 m0 m2 * ceDA1u h2 h0 m2 m0) *
          (u2 - m2))) +
      (ceAu h1 h2 u1 u2 * ceAu h2 h1 u2 u1 - ceAu h1 h2 m1 m2 * ceAu h2 h1 m2 m1 -
        ((ceDA1u h1 h2 m1 m2 * ceAu h2 h1 m2 m1 + ceAu h1 h2 m1 m2 * ceDA2u h2 h1 m2 m1) *
          (u1 - m1) +
         (ceDA2u h1 h2 m1 m2 * ceAu h2 h1 m2 m1 + ceAu h1 h2 m1 m2 * ceDA1u h2 h1 m2 m1) *
          (u2 - m2))) := by
    simp only [detM, detU, dd0, dd1, dd2]; ring
  linarith

end Papers.arxiv_2201_00980
