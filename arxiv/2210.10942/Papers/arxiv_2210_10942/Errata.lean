module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2210.10942v2`

This module formalizes explicit counterexamples on canonical real carriers (`ContDiffOn`,
`iteratedDerivWithin`, `intervalIntegral`, `Polynomial.legendre`, and `sSup`) for the false
literal statements in F. M. S. Lima's lecture notes on Legendre polynomials, together with
non-vacuity witnesses for the repaired statements.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open MeasureTheory
open scoped Interval

private lemma contDiff_quartic (a b c d e : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ ↦ a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e) :=
  ((((contDiff_const.mul (contDiff_id.pow 4)).add
    (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 2))).add
    (contDiff_const.mul contDiff_id)).add contDiff_const

private lemma deriv_quartic (a b c d e : ℝ) :
    deriv (fun x : ℝ ↦ a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e) =
      fun x : ℝ ↦ (4 * a) * x ^ 3 + (3 * b) * x ^ 2 + (2 * c) * x + d := by
  ext x
  have h := (((((hasDerivAt_pow 4 x).const_mul a).fun_add
    ((hasDerivAt_pow 3 x).const_mul b)).fun_add
    ((hasDerivAt_pow 2 x).const_mul c)).fun_add
    ((hasDerivAt_id' x).const_mul d)).fun_add (hasDerivAt_const x e)
  rw [h.deriv]
  simp only [Nat.cast_ofNat]
  ring

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hf : ContDiff ℝ k f) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin k f (Set.Icc 0 1) x = iteratedDeriv k f x :=
  iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hf.contDiffAt hx

private lemma integral_cubic_unit (a b c d : ℝ) :
    (∫ x in (0 : ℝ)..1, a * x ^ 3 + b * x ^ 2 + c * x + d) =
      a / 4 + b / 3 + c / 2 + d := by
  have hc3 : IntervalIntegrable (fun x : ℝ ↦ a * x ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun x : ℝ ↦ b * x ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hc1 : IntervalIntegrable (fun x : ℝ ↦ c * x) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hcd : IntervalIntegrable (fun _ : ℝ ↦ d) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_add (hc3.add hc2 |>.add hc1) hcd]
  rw [intervalIntegral.integral_add (hc3.add hc2) hc1]
  rw [intervalIntegral.integral_add hc3 hc2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  have hp3 : (∫ x in (0 : ℝ)..1, x ^ 3) = 1 / 4 := by
    rw [integral_pow]; norm_num
  have hp2 : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
    rw [integral_pow]; norm_num
  have hp1 : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
    have h := integral_pow (n := 1) (a := (0 : ℝ)) (b := 1)
    simp only [pow_one] at h
    linarith
  rw [hp3, hp2, hp1]
  simp only [smul_eq_mul]
  ring

/-- Counterexample on `[0, 1]` at derivative order `1` to the literal iterated
integration-by-parts claim that requires boundary vanishing only for `1 ≤ k < n`. Taking
`f x = x` and `g x = 1` makes that boundary condition vacuously true while the integrals
evaluate to `1` and `0`. -/
theorem theorem7_literal_n1_counterexample :
    let f : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun _ ↦ 1
    ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧
    ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
    (∀ k : ℕ, 1 ≤ k → k < 1 →
      g 1 * iteratedDerivWithin k f (Set.Icc 0 1) 1 -
        g 0 * iteratedDerivWithin k f (Set.Icc 0 1) 0 = 0) ∧
    (∫ x in (0 : ℝ)..1, iteratedDerivWithin 1 f (Set.Icc 0 1) x * g x) ≠
      (-1 : ℝ) ^ 1 * ∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 1 g (Set.Icc 0 1) x := by
  intro f g
  have hf_cd : ContDiff ℝ 1 f := contDiff_id
  have hg_cd : ContDiff ℝ 1 g := contDiff_const
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 f (Set.Icc 0 1) x = 1 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hf_cd hx, iteratedDeriv_one]
    exact hasDerivAt_id' x |>.deriv
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 g (Set.Icc 0 1) x = 0 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hg_cd hx, iteratedDeriv_one]
    exact (hasDerivAt_const x (1 : ℝ)).deriv
  refine ⟨hf_cd.contDiffOn, hg_cd.contDiffOn, fun k hk1 hk2 ↦ ?_, ?_⟩
  · omega
  · have hu : [[(0 : ℝ), 1]] = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hlhs : (∫ x in (0 : ℝ)..1, iteratedDerivWithin 1 f (Set.Icc 0 1) x * g x) = 1 := by
      have hcongr : Set.EqOn (fun x ↦ iteratedDerivWithin 1 f (Set.Icc 0 1) x * g x)
          (fun _ ↦ (1 : ℝ)) [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        simp [hf_deriv x hx, g]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      norm_num
    have hrhs : (∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 1 g (Set.Icc 0 1) x) = 0 := by
      have hcongr : Set.EqOn (fun x ↦ f x * iteratedDerivWithin 1 g (Set.Icc 0 1) x)
          (fun _ ↦ (0 : ℝ)) [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        simp [hg_deriv x hx]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Universal negation of the literal iterated integration-by-parts claim requiring boundary
vanishing only for `1 ≤ k < n`. -/
theorem not_theorem7_literal :
    ¬ (∀ (n : ℕ) (a b : ℝ), a < b → ∀ f g : ℝ → ℝ,
      ContDiffOn ℝ n f (Set.Icc a b) →
      ContDiffOn ℝ n g (Set.Icc a b) →
      (∀ k : ℕ, 1 ≤ k → k < n →
        g b * iteratedDerivWithin k f (Set.Icc a b) b -
          g a * iteratedDerivWithin k f (Set.Icc a b) a = 0) →
      (∫ x in a..b, iteratedDerivWithin n f (Set.Icc a b) x * g x) =
        (-1 : ℝ) ^ n * ∫ x in a..b, f x * iteratedDerivWithin n g (Set.Icc a b) x) := by
  intro h
  rcases theorem7_literal_n1_counterexample with ⟨hf, hg, hbd, hne⟩
  exact hne (h 1 0 1 zero_lt_one (fun x ↦ x) (fun _ ↦ 1) hf hg hbd)

/-- Counterexample on `[0, 1]` at derivative order `2` showing that extending the
undifferentiated-`g` boundary condition to `0 ≤ k < n` is still insufficient for iterated
integration by parts when `g'` is nonzero. -/
theorem theorem7_extended_n2_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 3 : ℝ) * x ^ 2 - (4 / 3 : ℝ) * x + 2
    let g : ℝ → ℝ := fun x ↦ x + 1
    ContDiffOn ℝ 2 f (Set.Icc 0 1) ∧
    ContDiffOn ℝ 2 g (Set.Icc 0 1) ∧
    (∀ k : ℕ, k < 2 →
      g 1 * iteratedDerivWithin k f (Set.Icc 0 1) 1 -
        g 0 * iteratedDerivWithin k f (Set.Icc 0 1) 0 = 0) ∧
    (∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x) ≠
      (-1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x := by
  intro f g
  have hf_eq : f = fun x : ℝ ↦ 0 * x ^ 4 + 0 * x ^ 3 + (1 / 3 : ℝ) * x ^ 2 + (-4 / 3 : ℝ) * x +
      2 := by
    ext x; ring
  have hg_eq : g = fun x : ℝ ↦ 0 * x ^ 4 + 0 * x ^ 3 + 0 * x ^ 2 + (1 : ℝ) * x + 1 := by
    ext x; ring
  have hf_cd2 : ContDiff ℝ 2 f := by
    rw [hf_eq]; exact contDiff_quartic 0 0 (1 / 3) (-4 / 3) 2 2
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd2.of_le (by norm_num)
  have hg_cd2 : ContDiff ℝ 2 g := by
    rw [hg_eq]; exact contDiff_quartic 0 0 0 1 1 2
  have hf_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 f (Set.Icc 0 1) x = (2 / 3 : ℝ) * x - 4 / 3 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hf_cd1 hx, iteratedDeriv_one, hf_eq,
      deriv_quartic]
    ring
  have hf_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 f (Set.Icc 0 1) x = 2 / 3 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hf_cd2 hx, iteratedDeriv_succ,
      iteratedDeriv_one, hf_eq, deriv_quartic]
    have hd : deriv (fun y : ℝ ↦ (4 * 0) * y ^ 3 + (3 * 0) * y ^ 2 +
        (2 * (1 / 3 : ℝ)) * y + (-4 / 3 : ℝ)) =
        deriv (fun y : ℝ ↦ 0 * y ^ 4 + 0 * y ^ 3 + 0 * y ^ 2 + (2 / 3 : ℝ) * y +
          (-4 / 3 : ℝ)) := by
      congr 1; ext y; ring
    rw [hd, deriv_quartic]
    ring
  have hg_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 g (Set.Icc 0 1) x = 0 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hg_cd2 hx, iteratedDeriv_succ,
      iteratedDeriv_one, hg_eq, deriv_quartic]
    have hd : deriv (fun y : ℝ ↦ (4 * 0) * y ^ 3 + (3 * 0) * y ^ 2 +
        (2 * 0) * y + (1 : ℝ)) =
        deriv (fun y : ℝ ↦ 0 * y ^ 4 + 0 * y ^ 3 + 0 * y ^ 2 + (0 : ℝ) * y + 1) := by
      congr 1; ext y; ring
    rw [hd, deriv_quartic]
    ring
  refine ⟨hf_cd2.contDiffOn, hg_cd2.contDiffOn, fun k hk ↦ ?_, ?_⟩
  · have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [iteratedDerivWithin_zero, f, g]
      norm_num
    · rw [hf_d1 1 h1mem, hf_d1 0 h0mem]
      simp only [g]
      norm_num
  · have hu : [[(0 : ℝ), 1]] = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hlhs : (∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x) = 1 := by
      have hcongr : Set.EqOn (fun x ↦ iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x)
          (fun x ↦ (0 : ℝ) * x ^ 3 + 0 * x ^ 2 + (2 / 3 : ℝ) * x + (2 / 3 : ℝ))
          [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        dsimp only
        rw [hf_d2 x hx]
        simp only [g]
        ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic_unit]
      norm_num
    have hrhs : (∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x) = 0 := by
      have hcongr : Set.EqOn (fun x ↦ f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x)
          (fun _ ↦ (0 : ℝ)) [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        simp [hg_d2 x hx]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Universal negation of the extended boundary claim with `0 ≤ k < n` and undifferentiated `g`. -/
theorem not_theorem7_extended :
    ¬ (∀ (n : ℕ) (a b : ℝ), a < b → ∀ f g : ℝ → ℝ,
      ContDiffOn ℝ n f (Set.Icc a b) →
      ContDiffOn ℝ n g (Set.Icc a b) →
      (∀ k : ℕ, k < n →
        g b * iteratedDerivWithin k f (Set.Icc a b) b -
          g a * iteratedDerivWithin k f (Set.Icc a b) a = 0) →
      (∫ x in a..b, iteratedDerivWithin n f (Set.Icc a b) x * g x) =
        (-1 : ℝ) ^ n * ∫ x in a..b, f x * iteratedDerivWithin n g (Set.Icc a b) x) := by
  intro h
  rcases theorem7_extended_n2_counterexample with ⟨hf, hg, hbd, hne⟩
  exact hne (h 2 0 1 zero_lt_one (fun x ↦ (1 / 3 : ℝ) * x ^ 2 - (4 / 3 : ℝ) * x + 2)
    (fun x ↦ x + 1) hf hg hbd)

/-- Any sequence satisfying the degree-two downward Frobenius step at `n = 2` with `c 2 = 1`
has `c 0 = -1 / 3`, contradicting the literal formula with `2 ^ n` in the denominator (which
yields `-1 / 6`). -/
theorem inv_recurrence_frobenius_forces_ne (c : ℕ → ℝ)
    (hrec : (2 : ℝ) * (2 * 2 - 1) * c 0 = -(2 : ℝ) * (2 - 1) * c 2)
    (hc2 : c 2 = 1) :
    c 0 = -1 / 3 ∧
    (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 2 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 = -1 / 6 ∧
    c 0 ≠ (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 2 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 := by
  have hc0 : c 0 = -1 / 3 := by linarith
  have hrhs : (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 2 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 =
      -1 / 6 := by
    rw [hc2]
    norm_num [Nat.factorial]
  refine ⟨hc0, hrhs, ?_⟩
  rw [hc0, hrhs]
  norm_num

/-- Explicit Frobenius coefficient sequence for `λ = 2 * (2 + 1)` and `c 2 = 1` showing that
the downward formula with `2 ^ n` in the denominator fails at `n = 2`, `k = 1`, whereas the
repaired prefactor `2 ^ k` matches `c 0 = -1 / 3`. -/
theorem inv_recurrence_literal_counterexample :
    ∃ c : ℕ → ℝ,
      (∀ m : ℕ, ((m : ℝ) + 1) * (m + 2) * c (m + 2) =
        -(((2 : ℝ) * (2 + 1) - (m : ℝ) * (m + 1)) * c m)) ∧
      (2 : ℝ) * (2 * 2 - 1) * c 0 = -(2 : ℝ) * (2 - 1) * c 2 ∧
      c 2 = 1 ∧
      c 0 = -1 / 3 ∧
      (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 2 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 = -1 / 6 ∧
      c 0 ≠ (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 2 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 ∧
      c 0 = (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 := by
  let c : ℕ → ℝ := fun m ↦ if m = 0 then -1 / 3 else if m = 2 then 1 else 0
  have hfull : ∀ m : ℕ, ((m : ℝ) + 1) * (m + 2) * c (m + 2) =
      -(((2 : ℝ) * (2 + 1) - (m : ℝ) * (m + 1)) * c m) := by
    intro m
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm
    · norm_num [c]
    · norm_num [c]
    · norm_num [c]
    · have h1 : m ≠ 0 := by omega
      have h2 : m ≠ 2 := by omega
      simp [c, h1, h2]
  have hstep : (2 : ℝ) * (2 * 2 - 1) * c 0 = -(2 : ℝ) * (2 - 1) * c 2 := by norm_num [c]
  have hc2 : c 2 = 1 := by norm_num [c]
  obtain ⟨hc0, hrhs, hne⟩ := inv_recurrence_frobenius_forces_ne c hstep hc2
  have hrep : c 0 = (-1 : ℝ) ^ 1 / ((2 : ℝ) ^ 1 * (Nat.factorial 1 : ℝ)) * (2 / 3 : ℝ) * c 2 := by
    rw [hc0, hc2]
    norm_num [Nat.factorial]
  exact ⟨c, hfull, hstep, hc2, hc0, hrhs, hne, hrep⟩

/-- Counterexample at `n = 1` and `x = 1 / 2` to the literal three-term recurrence display
missing the linear factor `x` on the middle term `P_n(x)`. -/
theorem bonnet_recurrence_literal_counterexample :
    (Polynomial.legendre 2).eval (1 / 2 : ℝ) ≠
      (2 * (1 : ℝ) + 1) / (1 + 1) * (Polynomial.legendre 1).eval (1 / 2) -
        (1 : ℝ) / (1 + 1) * (Polynomial.legendre 0).eval (1 / 2) := by
  rw [Polynomial.legendre_two, Polynomial.legendre_one, Polynomial.legendre_zero]
  norm_num

/-- Verification that restoring the factor `x` on `P_n(x)` makes Bonnet's three-term
recurrence hold at `n = 1` and `x = 1 / 2`. -/
theorem bonnet_recurrence_repaired_n1 :
    (Polynomial.legendre 2).eval (1 / 2 : ℝ) =
      (2 * (1 : ℝ) + 1) / (1 + 1) * (1 / 2 : ℝ) * (Polynomial.legendre 1).eval (1 / 2) -
        (1 : ℝ) / (1 + 1) * (Polynomial.legendre 0).eval (1 / 2) := by
  rw [Polynomial.legendre_two, Polynomial.legendre_one, Polynomial.legendre_zero]
  norm_num

/-- Counterexample at `n = 1` with `g x = x` and sign-changing `h x = x - 1 / 2` on `[0, 1]`
showing that `|∫_0^1 g^n h| ≤ M^n |∫_0^1 h|` fails when `|·|` is placed outside rather than
inside the right-hand integral. -/
theorem beukers_bound_signed_counterexample :
    let g : ℝ → ℝ := fun x ↦ x
    let h : ℝ → ℝ := fun x ↦ x - 1 / 2
    let M : ℝ := sSup (g '' Set.Icc 0 1)
    ContinuousOn g (Set.Icc 0 1) ∧
    ContinuousOn h (Set.Icc 0 1) ∧
    IsGreatest (g '' Set.Icc 0 1) M ∧
    M = 1 ∧
    |∫ x in (0 : ℝ)..1, g x ^ 1 * h x| = 1 / 12 ∧
    M ^ 1 * |∫ x in (0 : ℝ)..1, h x| = 0 ∧
    ¬ (|∫ x in (0 : ℝ)..1, g x ^ 1 * h x| ≤ M ^ 1 * |∫ x in (0 : ℝ)..1, h x|) := by
  intro g h M
  have h1mem : (1 : ℝ) ∈ g '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hbdd : ∀ y ∈ g '' Set.Icc (0 : ℝ) 1, y ≤ 1 := by
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  have hM : M = 1 :=
    le_antisymm (csSup_le ⟨1, h1mem⟩ hbdd) (le_csSup ⟨1, hbdd⟩ h1mem)
  have hgreat : IsGreatest (g '' Set.Icc (0 : ℝ) 1) M := by
    rw [hM]
    exact ⟨h1mem, hbdd⟩
  have hu : [[(0 : ℝ), 1]] = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hlhs_int : (∫ x in (0 : ℝ)..1, g x ^ 1 * h x) = 1 / 12 := by
    have hcongr : Set.EqOn (fun x ↦ g x ^ 1 * h x)
        (fun x ↦ (0 : ℝ) * x ^ 3 + 1 * x ^ 2 + (-1 / 2 : ℝ) * x + 0) [[(0 : ℝ), 1]] := by
      intro x _
      simp only [g, h]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic_unit]
    norm_num
  have hrhs_int : (∫ x in (0 : ℝ)..1, h x) = 0 := by
    have hcongr : Set.EqOn h
        (fun x ↦ (0 : ℝ) * x ^ 3 + 0 * x ^ 2 + (1 : ℝ) * x + (-1 / 2 : ℝ)) [[(0 : ℝ), 1]] := by
      intro x _
      simp only [h]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic_unit]
    norm_num
  have hlhs : |∫ x in (0 : ℝ)..1, g x ^ 1 * h x| = 1 / 12 := by
    rw [hlhs_int]
    norm_num
  have hrhs : M ^ 1 * |∫ x in (0 : ℝ)..1, h x| = 0 := by
    rw [hM, hrhs_int]
    norm_num
  refine ⟨continuousOn_id, continuousOn_id.sub continuousOn_const, hgreat, hM, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Non-vacuity witness for the repaired order-`2` integration-by-parts boundary condition on
`[0, 1]` using `f x = x ^ 2 * (1 - x) ^ 2` and `g x = x + 1` (so `g'` is nonzero and the
`j = 1` boundary term actively requires `f 1 = f 0 = 0`). -/
theorem repaired_ibp_n2_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
    let g : ℝ → ℝ := fun x ↦ x + 1
    ContDiffOn ℝ 2 f (Set.Icc 0 1) ∧
    ContDiffOn ℝ 2 g (Set.Icc 0 1) ∧
    f (1 / 2) ≠ 0 ∧
    iteratedDerivWithin 1 g (Set.Icc 0 1) 0 ≠ 0 ∧
    (∀ j < 2,
      iteratedDerivWithin j g (Set.Icc 0 1) 1 *
        iteratedDerivWithin (1 - j) f (Set.Icc 0 1) 1 -
      iteratedDerivWithin j g (Set.Icc 0 1) 0 *
        iteratedDerivWithin (1 - j) f (Set.Icc 0 1) 0 = 0) ∧
    (∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x) =
      (-1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x := by
  intro f g
  have hf_eq : f = fun x : ℝ ↦ (1 : ℝ) * x ^ 4 + (-2 : ℝ) * x ^ 3 + (1 : ℝ) * x ^ 2 + 0 * x +
      0 := by
    ext x; ring
  have hg_eq : g = fun x : ℝ ↦ 0 * x ^ 4 + 0 * x ^ 3 + 0 * x ^ 2 + (1 : ℝ) * x + 1 := by
    ext x; ring
  have hf_cd2 : ContDiff ℝ 2 f := by
    rw [hf_eq]; exact contDiff_quartic 1 (-2) 1 0 0 2
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd2.of_le (by norm_num)
  have hg_cd2 : ContDiff ℝ 2 g := by
    rw [hg_eq]; exact contDiff_quartic 0 0 0 1 1 2
  have hg_cd1 : ContDiff ℝ 1 g := hg_cd2.of_le (by norm_num)
  have hf_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 f (Set.Icc 0 1) x = 4 * x ^ 3 - 6 * x ^ 2 + 2 * x := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hf_cd1 hx, iteratedDeriv_one,
      hf_eq, deriv_quartic]
    ring
  have hf_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 f (Set.Icc 0 1) x = 12 * x ^ 2 - 12 * x + 2 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hf_cd2 hx, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_zero, hf_eq, deriv_quartic]
    have hd : deriv (fun y : ℝ ↦ (4 * (1 : ℝ)) * y ^ 3 + (3 * (-2 : ℝ)) * y ^ 2 +
        (2 * (1 : ℝ)) * y + 0) =
        deriv (fun y : ℝ ↦ 0 * y ^ 4 + (4 : ℝ) * y ^ 3 + (-6 : ℝ) * y ^ 2 + (2 : ℝ) * y +
          0) := by
      congr 1; ext y; ring
    rw [hd, deriv_quartic]
    ring
  have hg_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 g (Set.Icc 0 1) x = 1 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hg_cd1 hx, iteratedDeriv_one,
      hg_eq, deriv_quartic]
    ring
  have hg_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 g (Set.Icc 0 1) x = 0 := by
    intro x hx
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hg_cd2 hx, iteratedDeriv_succ,
      iteratedDeriv_one, hg_eq, deriv_quartic]
    have hd : deriv (fun y : ℝ ↦ (4 * 0) * y ^ 3 + (3 * 0) * y ^ 2 +
        (2 * 0) * y + (1 : ℝ)) =
        deriv (fun y : ℝ ↦ 0 * y ^ 4 + 0 * y ^ 3 + 0 * y ^ 2 + (0 : ℝ) * y + 1) := by
      congr 1; ext y; ring
    rw [hd, deriv_quartic]
    ring
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hf_cd2.contDiffOn, hg_cd2.contDiffOn, ?_, ?_, ?_, ?_⟩
  · simp only [f]; norm_num
  · rw [hg_d1 0 h0mem]; norm_num
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [Nat.sub_zero, iteratedDerivWithin_zero]
      rw [hf_d1 1 h1mem, hf_d1 0 h0mem]
      norm_num
    · simp only [Nat.sub_self, iteratedDerivWithin_zero]
      rw [hg_d1 1 h1mem, hg_d1 0 h0mem]
      simp only [f]
      norm_num
  · have hu : [[(0 : ℝ), 1]] = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hlhs : (∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x) = 0 := by
      have hcongr : Set.EqOn (fun x ↦ iteratedDerivWithin 2 f (Set.Icc 0 1) x * g x)
          (fun x ↦ (12 : ℝ) * x ^ 3 + 0 * x ^ 2 + (-10 : ℝ) * x + 2) [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        dsimp only
        rw [hf_d2 x hx]
        simp only [g]
        ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic_unit]
      norm_num
    have hrhs : (∫ x in (0 : ℝ)..1, f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x) = 0 := by
      have hcongr : Set.EqOn (fun x ↦ f x * iteratedDerivWithin 2 g (Set.Icc 0 1) x)
          (fun _ ↦ (0 : ℝ)) [[(0 : ℝ), 1]] := by
        intro x hx
        rw [hu] at hx
        simp [hg_d2 x hx]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Counterexample at `λ = 2` and `r = 1` to the radial Cauchy ODE exponential substitution
display: `S ρ = exp ((-1 - √3) * ρ)` solves `S'' + 2 * S' - 2 * S = 0`, whereas the radial
function `R r = r ^ (-1 - √3)` fails `r * (r * R)'' - 2 * R = 0` (leaving residual `1 + √3`),
while the true exponent `(-1 - √(1 + 4 * 2)) / 2 = -2` solves `r * (r * R_true)'' - 2 * R_true = 0`
for all `r > 0`. -/
theorem radial_cauchy_ode_literal_counterexample :
    let R_lit : ℝ → ℝ := fun r ↦ r ^ (-1 - Real.sqrt 3)
    let S_lit : ℝ → ℝ := fun ρ ↦ Real.exp ((-1 - Real.sqrt 3) * ρ)
    let R_true : ℝ → ℝ := fun r ↦ r ^ ((-1 - Real.sqrt (1 + 4 * 2)) / 2)
    iteratedDeriv 2 S_lit 0 + 2 * deriv S_lit 0 - 2 * S_lit 0 = 0 ∧
    iteratedDeriv 2 S_lit 0 + deriv S_lit 0 - 2 * S_lit 0 = 1 + Real.sqrt 3 ∧
    (1 : ℝ) * iteratedDeriv 2 (fun s ↦ s * R_lit s) 1 - 2 * R_lit 1 ≠ 0 ∧
    (∀ r : ℝ, 0 < r →
      r * iteratedDeriv 2 (fun s ↦ s * R_true s) r - 2 * R_true r = 0) := by
  intro R_lit S_lit R_true
  set c : ℝ := -1 - Real.sqrt 3
  have hc2 : c ^ 2 + 2 * c - 2 = 0 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 3)]
  have hc1 : c ^ 2 + c - 2 = 1 + Real.sqrt 3 := by
    nlinarith [hc2]
  have hd_S : ∀ ρ : ℝ, deriv S_lit ρ = c * S_lit ρ := by
    intro ρ
    have h : HasDerivAt S_lit (c * Real.exp (c * ρ)) ρ := by
      have h1 := ((hasDerivAt_id' ρ).const_mul c).exp
      simpa [S_lit, mul_comm] using h1
    simpa [S_lit] using h.deriv
  have hd2_S : iteratedDeriv 2 S_lit 0 = c ^ 2 * S_lit 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv S_lit = fun ρ ↦ c * S_lit ρ := funext hd_S
    rw [hfn, deriv_const_mul _ (((hasDerivAt_id' 0).const_mul c).exp.differentiableAt),
      hd_S 0]
    ring
  have hS0 : S_lit 0 = 1 := by simp [S_lit]
  have hS_lit_ode : iteratedDeriv 2 S_lit 0 + 2 * deriv S_lit 0 - 2 * S_lit 0 = 0 := by
    rw [hd2_S, hd_S 0, hS0]
    nlinarith [hc2]
  have hS_true_res :
      iteratedDeriv 2 S_lit 0 + deriv S_lit 0 - 2 * S_lit 0 = 1 + Real.sqrt 3 := by
    rw [hd2_S, hd_S 0, hS0]
    nlinarith [hc1]
  have hmul_Rlit : ∀ᶠ s in nhds (1 : ℝ),
      s * R_lit s = s ^ (1 + c) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    simp only [R_lit, c]
    calc s * s ^ (-1 - Real.sqrt 3)
        = s ^ (1 : ℝ) * s ^ (-1 - Real.sqrt 3) := by rw [Real.rpow_one]
      _ = s ^ (1 + (-1 - Real.sqrt 3)) := (Real.rpow_add hs 1 _).symm
  have hpow_d1 : ∀ (α r : ℝ), 0 < r →
      deriv (fun s : ℝ ↦ s ^ α) r = α * r ^ (α - 1) := by
    intro α r hr
    exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).deriv
  have hpow_d2 : ∀ (α r : ℝ), 0 < r →
      iteratedDeriv 2 (fun s : ℝ ↦ s ^ α) r = α * (α - 1) * r ^ (α - 2) := by
    intro α r hr
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun s : ℝ ↦ s ^ α) =ᶠ[nhds r] fun s : ℝ ↦ α * s ^ (α - 1) := by
      filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < r)] with s hs
      exact hpow_d1 α s hs
    rw [hev.deriv_eq, deriv_const_mul _
      (Real.differentiableAt_rpow_const_of_ne _ hr.ne'), hpow_d1 (α - 1) r hr]
    ring
  have hRlit_res : (1 : ℝ) * iteratedDeriv 2 (fun s ↦ s * R_lit s) 1 - 2 * R_lit 1 ≠ 0 := by
    have hderiv_eq : iteratedDeriv 2 (fun s ↦ s * R_lit s) 1 =
        iteratedDeriv 2 (fun s : ℝ ↦ s ^ (1 + c)) 1 :=
      Filter.EventuallyEq.iteratedDeriv_eq 2 hmul_Rlit
    rw [hderiv_eq, hpow_d2 (1 + c) 1 one_pos]
    simp only [R_lit, Real.one_rpow, mul_one, one_mul, c]
    have hval : (1 + (-1 - Real.sqrt 3)) * (1 + (-1 - Real.sqrt 3) - 1) - 2 =
        1 + Real.sqrt 3 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hval]
    have hpos : 0 < 1 + Real.sqrt 3 := by positivity
    exact hpos.ne'
  have hRtrue_ode : ∀ r : ℝ, 0 < r →
      r * iteratedDeriv 2 (fun s ↦ s * R_true s) r - 2 * R_true r = 0 := by
    intro r hr
    have hexp : (-1 - Real.sqrt (1 + 4 * 2)) / 2 = (-2 : ℝ) := by
      have h9 : Real.sqrt (1 + 4 * 2 : ℝ) = 3 := by
        rw [show (1 + 4 * 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      norm_num
    have hmul_Rtrue : ∀ᶠ s in nhds r, s * R_true s = s ^ (-1 : ℝ) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      simp only [R_true, hexp]
      calc s * s ^ (-2 : ℝ)
          = s ^ (1 : ℝ) * s ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hs 1 (-2)).symm
        _ = s ^ (-1 : ℝ) := by norm_num
    have hderiv_eq : iteratedDeriv 2 (fun s ↦ s * R_true s) r =
        iteratedDeriv 2 (fun s : ℝ ↦ s ^ (-1 : ℝ)) r :=
      Filter.EventuallyEq.iteratedDeriv_eq 2 hmul_Rtrue
    rw [hderiv_eq, hpow_d2 (-1) r hr]
    simp only [R_true, hexp]
    have hcombine : r * ((-1 : ℝ) * (-1 - 1) * r ^ (-1 - 2 : ℝ)) = 2 * r ^ (-2 : ℝ) := by
      have hpow : r * r ^ (-1 - 2 : ℝ) = r ^ (-2 : ℝ) := by
        calc r * r ^ (-1 - 2 : ℝ) = r ^ (1 : ℝ) * r ^ (-3 : ℝ) := by norm_num
        _ = r ^ ((1 : ℝ) + (-3 : ℝ)) := (Real.rpow_add hr 1 (-3)).symm
        _ = r ^ (-2 : ℝ) := by norm_num
      calc r * ((-1 : ℝ) * (-1 - 1) * r ^ (-1 - 2 : ℝ))
          = 2 * (r * r ^ (-1 - 2 : ℝ)) := by ring
        _ = 2 * r ^ (-2 : ℝ) := by rw [hpow]
    rw [hcombine, sub_self]
  exact ⟨hS_lit_ode, hS_true_res, hRlit_res, hRtrue_ode⟩

end Papers.arxiv_2210_10942
