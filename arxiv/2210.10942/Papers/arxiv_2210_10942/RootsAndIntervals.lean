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

public import Papers.arxiv_2210_10942.LegendreFrobenius
public import Papers.arxiv_2210_10942.LegendreOrthogonality

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Roots of Legendre Polynomials, Quadrature, and Arbitrary Intervals

This module formalizes the real-root structure of classical Legendre polynomials
`Polynomial.legendre` in `(-1, 1)` via iterated Rolle's theorem on Rodrigues' formula, root
uniqueness, origin symmetry, vanishing at zero for odd degrees, interlacing of consecutive
Legendre polynomial roots, Christoffel–Darboux and Gauss–Legendre quadrature exactness on
`[-1, 1]`, shifted Legendre polynomials `shiftedLegendreOn` on arbitrary intervals `[a, b]` with
orthonormality and affine change-of-interval quadrature, and general and sharp repaired iterated
integration by parts on `[a, b]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open MeasureTheory
open scoped BigOperators Interval Nat Polynomial Topology

/-!
## Rolle's Theorem and Roots of Classical Legendre Polynomials in `(-1, 1)`
-/

private lemma eval_iterate_derivative_X_sub_C_pow_mul (a : ℝ) {n k : ℕ} (hk : k < n)
    (q : ℝ[X]) :
    (Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ n * q)).eval a = 0 := by
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Polynomial.iterate_derivative_X_sub_pow, zero_pow (by omega : n - (k - j) ≠ 0)]

private lemma eval_iterate_derivative_sq_sub_one_pow_endpoints {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval 1 = 0 ∧
      (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (-1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ n * (Polynomial.X + 1) ^ n by
      rw [← mul_pow]; congr 1; simp; ring]
    exact eval_iterate_derivative_X_sub_C_pow_mul 1 hk _
  · rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ n * (Polynomial.X - 1) ^ n by
      rw [← mul_pow]; congr 1; simp; ring]
    exact eval_iterate_derivative_X_sub_C_pow_mul (-1) hk _

private lemma exists_strictMono_roots_iterate_deriv_sq_sub_one_pow {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)).eval (r i) = 0 := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    have hkn : k < n := hk
    obtain ⟨r, hr_mono, hr_mem, hr_root⟩ := ih hkn.le
    let f : ℝ[X] := Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n)
    let a : Fin (k + 2) → ℝ := fun j ↦
      if h0 : j.val = 0 then -1
      else if hlast : j.val = k + 1 then 1
      else r ⟨j.val - 1, by omega⟩
    have ha_mono : StrictMono a := fun i j hij ↦ by
      have hij' : i.val < j.val := hij
      dsimp only [a]
      split_ifs <;> try omega
      · norm_num
      · exact (hr_mem _).1
      · exact (hr_mem _).2
      · exact hr_mono (by simpa [Fin.lt_def] using (by omega : i.val - 1 < j.val - 1))
    have ha_root : ∀ j : Fin (k + 2), f.eval (a j) = 0 := fun j ↦ by
      dsimp only [a]; split_ifs
      · exact (eval_iterate_derivative_sq_sub_one_pow_endpoints hkn).2
      · exact (eval_iterate_derivative_sq_sub_one_pow_endpoints hkn).1
      · exact hr_root _
    have ha_mem : ∀ j : Fin (k + 2), a j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
      dsimp only [a]; split_ifs
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact Set.Ioo_subset_Icc_self (hr_mem _)
    have hstep : ∀ i : Fin (k + 1), ∃ c ∈ Set.Ioo (a i.castSucc) (a i.succ),
        (Polynomial.derivative f).eval c = 0 := fun i ↦
      exists_hasDerivAt_eq_zero (ha_mono i.castSucc_lt_succ) f.continuous.continuousOn
        (by rw [ha_root, ha_root]) (fun x _ ↦ f.hasDerivAt x)
    choose c hc_mem hc_root using hstep
    refine ⟨c, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hle : i.succ ≤ j.castSucc := by simpa [Fin.le_def] using Nat.succ_le_of_lt hij
      exact (hc_mem i).2.trans_le ((ha_mono.monotone hle).trans (hc_mem j).1.le)
    · exact ⟨(ha_mem i.castSucc).1.trans_lt (hc_mem i).1,
        (hc_mem i).2.trans_le (ha_mem i.succ).2⟩
    · simpa [f, Function.iterate_succ_apply'] using hc_root i

/-- Every classical Legendre polynomial of degree `n ≥ 1` has `n` strictly increasing real roots
in the open interval `(-1, 1)`, obtained by repeated application of Rolle's theorem to Rodrigues'
representation. -/
theorem exists_strictMono_roots_legendre {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, (Polynomial.legendre n).eval (r i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, hr_mono, hr_mem, hr_root⟩ :=
    exists_strictMono_roots_iterate_deriv_sq_sub_one_pow (n := m + 1) (m + 1) le_rfl
  refine ⟨r, hr_mono, hr_mem, fun i ↦ ?_⟩
  rw [legendre_eq_rodrigues (m + 1), Polynomial.eval_mul, hr_root i, mul_zero]

/-- Any `n`-tuple of strictly increasing real roots of `Polynomial.legendre n` enumerates the full
multiset `roots` of `Polynomial.legendre n`. -/
theorem legendre_roots_eq_image_val {n : ℕ} {r : Fin n → ℝ} (hr_mono : StrictMono r)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) :
    (Polynomial.legendre n).roots = (Finset.image r Finset.univ).val := by
  refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (fun x hx ↦ ?_) ?_
    (Polynomial.legendre_ne_zero n)
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hr_root i
  · rw [Polynomial.natDegree_legendre, Finset.card_image_of_injective _ hr_mono.injective,
      Finset.card_fin]

/-- Equivalence characterizing all real roots of `Polynomial.legendre n` via any strictly
monotone `n`-tuple of roots `r`. -/
theorem legendre_eval_eq_zero_iff_mem_range {n : ℕ} {r : Fin n → ℝ} (hr_mono : StrictMono r)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) (x : ℝ) :
    (Polynomial.legendre n).eval x = 0 ↔ ∃ i : Fin n, r i = x := by
  rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots (Polynomial.legendre_ne_zero n),
    legendre_roots_eq_image_val hr_mono hr_root]
  simp

private lemma eq_of_strictMono_roots_legendre {n : ℕ} {r r' : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0)
    (hr'_mono : StrictMono r') (hr'_root : ∀ i, (Polynomial.legendre n).eval (r' i) = 0) :
    r = r' := by
  let S : Finset ℝ := Finset.image r Finset.univ
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hS'_eq : Finset.image r' Finset.univ = S := by
    rw [← Finset.val_inj, ← legendre_roots_eq_image_val hr'_mono hr'_root,
      ← legendre_roots_eq_image_val hr_mono hr_root]
  exact (Finset.orderEmbOfFin_unique hS_card
    (fun i ↦ Finset.mem_image_of_mem r (Finset.mem_univ i)) hr_mono).trans
    (Finset.orderEmbOfFin_unique hS_card
      (fun i ↦ hS'_eq ▸ Finset.mem_image_of_mem r' (Finset.mem_univ i)) hr'_mono).symm

/-- Uniqueness of the strictly increasing `n`-tuple of roots of `Polynomial.legendre n` in
`(-1, 1)`. -/
theorem existsUnique_strictMono_roots_legendre {n : ℕ} (hn : 1 ≤ n) :
    ∃! r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, (Polynomial.legendre n).eval (r i) = 0 := by
  obtain ⟨r, hr_mono, hr_mem, hr_root⟩ := exists_strictMono_roots_legendre hn
  exact ⟨r, ⟨hr_mono, hr_mem, hr_root⟩, fun r' ⟨hr'_mono, _, hr'_root⟩ ↦
    eq_of_strictMono_roots_legendre hr'_mono hr'_root hr_mono hr_root⟩

/-- Root symmetry of `Polynomial.legendre n` under negation `x ↦ -x`. -/
theorem legendre_eval_neg_eq_zero_iff (n : ℕ) (x : ℝ) :
    (Polynomial.legendre n).eval (-x) = 0 ↔ (Polynomial.legendre n).eval x = 0 := by
  rw [legendre_eval_neg, mul_eq_zero, or_iff_right (pow_ne_zero n (by norm_num))]

/-- Symmetry of the strictly increasing root tuple of `Polynomial.legendre n`:
`r i = -r ⟨n - 1 - i, ...⟩`. -/
theorem legendre_root_symm {n : ℕ} {r : Fin n → ℝ} (hr_mono : StrictMono r)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) (i : Fin n) :
    r i = -r ⟨n - 1 - i.val, by omega⟩ := by
  let r' : Fin n → ℝ := fun j ↦ -r ⟨n - 1 - j.val, by omega⟩
  have hr'_mono : StrictMono r' := fun a b hab ↦
    neg_lt_neg (hr_mono (by simpa [Fin.lt_def] using
      (by have ha := a.isLt; have hb := b.isLt; have h : a.val < b.val := hab; omega :
        n - 1 - b.val < n - 1 - a.val)))
  exact congr_fun (eq_of_strictMono_roots_legendre hr_mono hr_root hr'_mono
    fun j ↦ (legendre_eval_neg_eq_zero_iff n _).mpr (hr_root _)) i

/-- Zero is a root of `Polynomial.legendre n` if and only if `n` is odd. -/
theorem legendre_eval_zero_eq_zero_iff_odd (n : ℕ) :
    (Polynomial.legendre n).eval 0 = 0 ↔ Odd n := by
  constructor
  · intro h0
    by_contra hnot
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    rw [← two_mul, legendre_two_mul_eval_zero] at h0
    exact absurd h0 (div_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) (by positivity))
  · rintro ⟨m, rfl⟩
    exact legendre_two_mul_add_one_eval_zero m

/-- Zero appears among the roots of `Polynomial.legendre n` if and only if `n` is odd. -/
theorem exists_legendre_root_eq_zero_iff_odd {n : ℕ} {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) :
    (∃ i : Fin n, r i = 0) ↔ Odd n := by
  rw [← legendre_eval_eq_zero_iff_mem_range hr_mono hr_root 0,
    legendre_eval_zero_eq_zero_iff_odd]

/-!
## Derivative Identities, Absence of Common Roots, and Interlacing
-/

private lemma rodrigues_mul_legendre (n : ℕ) :
    Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
      Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.legendre n := by
  rw [legendre_eq_rodrigues n, ← mul_assoc, ← Polynomial.C_mul,
    mul_one_div_cancel (by positivity), map_one, one_mul]

/-- Raising derivative identity for classical Legendre polynomials:
`P'_{n + 1} = X * P'_n + (n + 1) * P_n`. -/
theorem derivative_legendre_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.legendre (n + 1)) =
      Polynomial.X * Polynomial.derivative (Polynomial.legendre n) +
        Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre n := by
  let F : ℕ → ℝ[X] := fun m ↦ (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ m
  have hF1 : Polynomial.derivative (F (n + 1)) =
      Polynomial.C (2 * ((n : ℝ) + 1)) * (F n * Polynomial.X) := by
    apply Polynomial.funext; intro x
    simp only [F, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    push_cast; ring
  have hdiff := congr_arg (Polynomial.derivative^[n + 1]) hF1
  have hLHS : Polynomial.derivative^[n + 1] (Polynomial.derivative (F (n + 1))) =
      Polynomial.C ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ)) *
        Polynomial.derivative (Polynomial.legendre (n + 1)) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      rodrigues_mul_legendre (n + 1), Polynomial.derivative_C_mul]
  have hFn0 : Polynomial.derivative^[n] (F n) =
      Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.legendre n := rodrigues_mul_legendre n
  have hFn1 : Polynomial.derivative^[n + 1] (F n) =
      Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.derivative (Polynomial.legendre n) := by
    rw [Function.iterate_succ_apply', rodrigues_mul_legendre n, Polynomial.derivative_C_mul]
  have hRHS : Polynomial.derivative^[n + 1]
        (Polynomial.C (2 * ((n : ℝ) + 1)) * (F n * Polynomial.X)) =
      Polynomial.C ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ)) *
        (Polynomial.X * Polynomial.derivative (Polynomial.legendre n) +
          Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre n) := by
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_mul_X,
      Nat.add_sub_cancel, hFn1, hFn0, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    have hc : Polynomial.C ((2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ)) =
        Polynomial.C (2 * ((n : ℝ) + 1)) * Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) := by
      rw [← Polynomial.C_mul, pow_succ, Nat.factorial_succ]; push_cast; ring_nf
    rw [hc]; push_cast; ring
  rw [hLHS, hRHS] at hdiff
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (by positivity)) hdiff

/-- Lowering derivative identity for classical Legendre polynomials (`1 ≤ n`):
`P'_{n - 1} = X * P'_n - n * P_n`. -/
theorem derivative_legendre_pred {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (Polynomial.legendre (n - 1)) =
      Polynomial.X * Polynomial.derivative (Polynomial.legendre n) -
        Polynomial.C (n : ℝ) * Polynomial.legendre n := by
  have hd := congr_arg Polynomial.derivative (bonnet_recurrence_of_one_le hn)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, derivative_legendre_succ n] at hd
  have h1 : Polynomial.C ((n : ℝ) + 1) * Polynomial.C ((n : ℝ) + 1) =
      Polynomial.C (2 * (n : ℝ) + 1) + Polynomial.C (n : ℝ) * Polynomial.C (n : ℝ) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]; congr 1; ring
  have h2 : Polynomial.C (2 * (n : ℝ) + 1) =
      Polynomial.C ((n : ℝ) + 1) + Polynomial.C (n : ℝ) := by
    rw [← Polynomial.C_add]; congr 1; ring
  refine mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (by positivity : (n : ℝ) ≠ 0)) ?_
  linear_combination hd - Polynomial.legendre n * h1 +
    Polynomial.X * Polynomial.derivative (Polynomial.legendre n) * h2

/-- Derivative recurrence for classical Legendre polynomials (`1 ≤ n`):
`(1 - X ^ 2) * P'_n = n * P_{n - 1} - n * X * P_n`. -/
theorem one_sub_sq_mul_derivative_legendre {n : ℕ} (hn : 1 ≤ n) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.C (n : ℝ) * Polynomial.legendre (n - 1) -
        Polynomial.C (n : ℝ) * Polynomial.X * Polynomial.legendre n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := derivative_legendre_succ m
  have h2 := derivative_legendre_pred (by omega : 1 ≤ m + 1)
  rw [show m + 1 - 1 = m by omega, Nat.cast_add, Nat.cast_one] at h2 ⊢
  linear_combination h1 + Polynomial.X * h2

/-- Consecutive classical Legendre polynomials `P_n` and `P_{n + 1}` have no common real root. -/
theorem legendre_not_both_eval_zero (n : ℕ) (x : ℝ) :
    ¬((Polynomial.legendre n).eval x = 0 ∧ (Polynomial.legendre (n + 1)).eval x = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨h1, h2⟩
    have hb := bonnet_recurrence_eval (by omega : 1 ≤ n + 1) x
    rw [h1, h2, mul_zero, zero_sub, show n + 1 - 1 = n by omega] at hb
    push_cast at hb
    have h0 := (mul_eq_zero.mp (neg_eq_zero.mp hb.symm)).resolve_left
      (by positivity : ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1) ≠ 0)
    exact ih ⟨h0, h1⟩

/-- Every real root of `Polynomial.legendre n` (`1 ≤ n`) is simple: `P'_n(x) ≠ 0`. -/
theorem derivative_legendre_eval_ne_zero_of_eval_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hroot : (Polynomial.legendre n).eval x = 0) :
    (Polynomial.derivative (Polynomial.legendre n)).eval x ≠ 0 := by
  intro hd0
  have hid := congr_arg (Polynomial.eval x) (one_sub_sq_mul_derivative_legendre hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hd0, mul_zero, hroot, sub_zero] at hid
  have hp0 : (Polynomial.legendre (n - 1)).eval x = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left (by positivity)
  exact legendre_not_both_eval_zero (n - 1) x ⟨hp0, by rwa [Nat.sub_add_cancel hn]⟩

private lemma deriv_mul_neg_of_Ioo_ne_zero_pos {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfa : f a = 0) (hfb : f b = 0)
    (hIoo : ∀ x ∈ Set.Ioo a b, f x ≠ 0) (hf'b : f' b ≠ 0) (hf'a_pos : 0 < f' a) :
    f' a * f' b < 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Set.Ioo a b ∧ 0 < slope f a x :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hab)
      ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf a)).2.eventually (Ioi_mem_nhds hf'a_pos))
  obtain ⟨x₀, hx₀_mem, hx₀_slope⟩ := hev.exists
  have hx₀_pos : 0 < f x₀ := by
    rw [slope_def_field, hfa, sub_zero] at hx₀_slope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx₀_mem.1)).mp hx₀_slope
  have hpos_all : ∀ x ∈ Set.Ioo a b, 0 < f x := fun x hx ↦ by
    by_contra hle
    have hx_neg : f x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hIoo x hx)
    rcases le_total x₀ x with hxx | hxx
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Ioo' hxx hcont.continuousOn ⟨hx_neg, hx₀_pos⟩
      exact hIoo c ⟨hx₀_mem.1.trans hc_mem.1, hc_mem.2.trans hx.2⟩ hc0
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Ioo hxx hcont.continuousOn ⟨hx_neg, hx₀_pos⟩
      exact hIoo c ⟨hx.1.trans hc_mem.1, hc_mem.2.trans hx₀_mem.2⟩ hc0
  have hle_b : f' b ≤ 0 := by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hf b)).1 ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_def_field, hfb, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos_all x hx).le (sub_nonpos.mpr hx.2.le)
  exact mul_neg_of_pos_of_neg hf'a_pos (lt_of_le_of_ne hle_b hf'b)

private lemma deriv_mul_neg_of_Ioo_ne_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfa : f a = 0) (hfb : f b = 0)
    (hIoo : ∀ x ∈ Set.Ioo a b, f x ≠ 0) (hf'a : f' a ≠ 0) (hf'b : f' b ≠ 0) :
    f' a * f' b < 0 := by
  rcases lt_or_gt_of_ne hf'a with hneg | hpos
  · simpa only [neg_mul_neg] using deriv_mul_neg_of_Ioo_ne_zero_pos hab
      (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) (fun x ↦ (hf x).neg) (by simp [hfa])
      (by simp [hfb]) (fun x hx ↦ neg_ne_zero.mpr (hIoo x hx)) (neg_ne_zero.mpr hf'b)
      (neg_pos.mpr hneg)
  · exact deriv_mul_neg_of_Ioo_ne_zero_pos hab hf hfa hfb hIoo hf'b hpos

/-- Interlacing of consecutive classical Legendre polynomial roots (`1 ≤ n`): between any two
consecutive roots of `P_{n + 1}` lies a unique root of `P_n`, and all roots strictly alternate
inside `(-1, 1)`. -/
theorem legendre_roots_interlacing {n : ℕ} (hn : 1 ≤ n)
    {r : Fin n → ℝ} (hr_mono : StrictMono r)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0)
    {r' : Fin (n + 1) → ℝ} (hr'_mono : StrictMono r') (hr'_mem : ∀ j, r' j ∈ Set.Ioo (-1 : ℝ) 1)
    (hr'_root : ∀ j, (Polynomial.legendre (n + 1)).eval (r' j) = 0) :
    (-1 < r' ⟨0, Nat.succ_pos n⟩ ∧ r' ⟨0, Nat.succ_pos n⟩ < r ⟨0, hn⟩) ∧
      (r ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ < r' ⟨n, Nat.lt_succ_self n⟩ ∧
        r' ⟨n, Nat.lt_succ_self n⟩ < 1) ∧
      ∀ i : Fin n, r' i.castSucc < r i ∧ r i < r' i.succ := by
  have hbetween : ∀ i : Fin n, ∃ c ∈ Set.Ioo (r' i.castSucc) (r' i.succ),
      (Polynomial.legendre n).eval c = 0 := fun i ↦ by
    have hno : ∀ x ∈ Set.Ioo (r' i.castSucc) (r' i.succ),
        (Polynomial.legendre (n + 1)).eval x ≠ 0 := fun x hx hzx ↦ by
      rw [legendre_eval_eq_zero_iff_mem_range hr'_mono hr'_root] at hzx
      rcases hzx with ⟨j, rfl⟩
      have h1 : i.val < j.val := by simpa [Fin.lt_def] using hr'_mono.lt_iff_lt.mp hx.1
      have h2 : j.val < i.val + 1 := by simpa [Fin.lt_def] using hr'_mono.lt_iff_lt.mp hx.2
      omega
    have hd_neg := deriv_mul_neg_of_Ioo_ne_zero (hr'_mono i.castSucc_lt_succ)
      (fun x ↦ (Polynomial.legendre (n + 1)).hasDerivAt x) (hr'_root i.castSucc)
      (hr'_root i.succ) hno
      (derivative_legendre_eval_ne_zero_of_eval_eq_zero (Nat.succ_pos n) (hr'_root i.castSucc))
      (derivative_legendre_eval_ne_zero_of_eval_eq_zero (Nat.succ_pos n) (hr'_root i.succ))
    have hval : ∀ j : Fin (n + 1),
        (1 - (r' j) ^ 2) * (Polynomial.derivative (Polynomial.legendre (n + 1))).eval (r' j) =
          ((n : ℝ) + 1) * (Polynomial.legendre n).eval (r' j) := fun j ↦ by
      have hid := congr_arg (Polynomial.eval (r' j))
        (one_sub_sq_mul_derivative_legendre (Nat.succ_pos n))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hr'_root j, mul_zero,
        sub_zero] at hid
      push_cast at hid ⊢; exact hid
    have ha1 : 0 < 1 - (r' i.castSucc) ^ 2 := by
      nlinarith [(hr'_mem i.castSucc).1, (hr'_mem i.castSucc).2]
    have hb1 : 0 < 1 - (r' i.succ) ^ 2 := by
      nlinarith [(hr'_mem i.succ).1, (hr'_mem i.succ).2]
    have hprod : ((n : ℝ) + 1) ^ 2 * ((Polynomial.legendre n).eval (r' i.castSucc) *
        (Polynomial.legendre n).eval (r' i.succ)) < 0 := by
      rw [show ((n : ℝ) + 1) ^ 2 * ((Polynomial.legendre n).eval (r' i.castSucc) *
            (Polynomial.legendre n).eval (r' i.succ)) =
          (((n : ℝ) + 1) * (Polynomial.legendre n).eval (r' i.castSucc)) *
            (((n : ℝ) + 1) * (Polynomial.legendre n).eval (r' i.succ)) by ring,
        ← hval i.castSucc, ← hval i.succ]
      nlinarith [mul_pos ha1 hb1]
    have hp_neg : (Polynomial.legendre n).eval (r' i.castSucc) *
        (Polynomial.legendre n).eval (r' i.succ) < 0 := by
      by_contra hge
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ 2 * ((Polynomial.legendre n).eval (r' i.castSucc) *
          (Polynomial.legendre n).eval (r' i.succ)) := mul_nonneg (sq_nonneg _) (not_lt.mp hge)
      linarith
    rcases mul_neg_iff.mp hp_neg with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact intermediate_value_Ioo' (hr'_mono i.castSucc_lt_succ).le
        (Polynomial.legendre n).continuous.continuousOn ⟨hq, hp⟩
    · exact intermediate_value_Ioo (hr'_mono i.castSucc_lt_succ).le
        (Polynomial.legendre n).continuous.continuousOn ⟨hp, hq⟩
  choose c hc_mem hc_root using hbetween
  have hc_mono : StrictMono c := fun i j hij ↦
    (hc_mem i).2.trans_le ((hr'_mono.monotone (show i.succ ≤ j.castSucc from by
      simpa [Fin.le_def] using Nat.succ_le_of_lt hij)).trans (hc_mem j).1.le)
  have hinter : ∀ i : Fin n, r' i.castSucc < r i ∧ r i < r' i.succ := fun i ↦
    (eq_of_strictMono_roots_legendre hc_mono hc_root hr_mono hr_root) ▸ hc_mem i
  have hlast : r' (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).succ =
      r' ⟨n, Nat.lt_succ_self n⟩ := congr_arg r' (Fin.ext (Nat.sub_add_cancel hn))
  exact ⟨⟨(hr'_mem ⟨0, Nat.succ_pos n⟩).1, (hinter ⟨0, hn⟩).1⟩,
    ⟨hlast ▸ (hinter ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).2,
      (hr'_mem ⟨n, Nat.lt_succ_self n⟩).2⟩, hinter⟩

/-!
## Christoffel–Darboux Identity and Gauss–Legendre Quadrature Exactness
-/

/-- Christoffel–Darboux summation identity for classical Legendre polynomials:
`∑ k < n, (2k + 1) * (x - y) * P_k(x) * P_k(y) =`
`n * (P_n(x) * P_{n-1}(y) - P_{n-1}(x) * P_n(y))`. -/
theorem christoffel_darboux_legendre (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range n,
        (2 * (k : ℝ) + 1) * (x - y) *
          (Polynomial.legendre k).eval x * (Polynomial.legendre k).eval y =
      (n : ℝ) * ((Polynomial.legendre n).eval x * (Polynomial.legendre (n - 1)).eval y -
        (Polynomial.legendre (n - 1)).eval x * (Polynomial.legendre n).eval y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | m
    · simp
    · have hrecx := congr_arg (Polynomial.eval x) (bonnet_recurrence m)
      have hrecy := congr_arg (Polynomial.eval y) (bonnet_recurrence m)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hrecx hrecy
      rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by rfl]
      push_cast
      linear_combination (Polynomial.legendre (m + 1)).eval x * hrecy -
        (Polynomial.legendre (m + 1)).eval y * hrecx

/-- Positivity of the Gauss–Legendre quadrature weight denominator `(1 - r_i^2) * P'_n(r_i)^2`. -/
theorem gaussLegendre_weight_denom_pos {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr_mem : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) (i : Fin n) :
    0 < (1 - (r i) ^ 2) * ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) ^ 2 :=
  mul_pos (by nlinarith [(hr_mem i).1, (hr_mem i).2])
    (sq_pos_of_ne_zero (derivative_legendre_eval_ne_zero_of_eval_eq_zero hn (hr_root i)))

/-- Nonvanishing of the Gauss–Legendre quadrature weight denominator
`(1 - r_i^2) * P'_n(r_i)^2`. -/
theorem gaussLegendre_weight_denom_ne_zero {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr_mem : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) (i : Fin n) :
    (1 - (r i) ^ 2) * ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) ^ 2 ≠ 0 :=
  (gaussLegendre_weight_denom_pos hn hr_mem hr_root i).ne'

private lemma legendre_eq_leadingCoeff_mul_nodal {n : ℕ} {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) :
    Polynomial.legendre n =
      Polynomial.C (Polynomial.legendre n).leadingCoeff * Lagrange.nodal Finset.univ r := by
  let c : ℝ := (Polynomial.legendre n).leadingCoeff
  let N : ℝ[X] := Lagrange.nodal Finset.univ r
  let Q : ℝ[X] := Polynomial.legendre n - Polynomial.C c * N
  have hN_monic : N.Monic := Lagrange.nodal_monic
  have hN_deg : N.natDegree = n := by simp [N]
  have hNc : N.coeff n = 1 := hN_deg ▸ hN_monic.coeff_natDegree
  have hQ_coeff : Q.coeff n = 0 := by
    simp only [Q, c, N, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.leadingCoeff]
    rw [Polynomial.natDegree_legendre]
    change (Polynomial.legendre n).coeff n - (Polynomial.legendre n).coeff n * N.coeff n = 0
    rw [hNc, mul_one, sub_self]
  refine sub_eq_zero.mp (by_contra fun hQ_ne ↦ ?_)
  have hQ_le : Q.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans (by
    simp only [Polynomial.natDegree_legendre, sup_le_iff, le_refl, true_and]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hN_deg.le)
  have hQ_lt : Q.natDegree < n := lt_of_le_of_ne hQ_le fun heq ↦
    Polynomial.leadingCoeff_ne_zero.mpr hQ_ne (by rw [Polynomial.leadingCoeff, heq, hQ_coeff])
  have hsub : Finset.image r Finset.univ ⊆ Q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [hr_root i, Lagrange.eval_nodal_at_node (Finset.mem_univ i)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin] at hcard
  have hcard2 := hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
  omega

private lemma legendre_eq_deriv_mul_X_sub_mul_basis {n : ℕ} {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0)
    (i : Fin n) :
    Polynomial.legendre n =
      Polynomial.C ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) *
        (Polynomial.X - Polynomial.C (r i)) * Lagrange.basis Finset.univ r i := by
  have hP := legendre_eq_leadingCoeff_mul_nodal hr_mono hr_root
  have hd : (Polynomial.derivative (Polynomial.legendre n)).eval (r i) =
      (Polynomial.legendre n).leadingCoeff *
        (Polynomial.derivative (Lagrange.nodal Finset.univ r)).eval (r i) := by
    conv_lhs => rw [hP]
    simp
  have hbasis := Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i) (v := r)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)] at hbasis
  have hev_ne : (Polynomial.derivative (Lagrange.nodal Finset.univ r)).eval (r i) ≠ 0 := by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
    exact Lagrange.eval_nodal_not_at_node
      fun j hj h ↦ (Finset.mem_erase.mp hj).1 (hr_mono.injective h).symm
  have hinv : Polynomial.C ((Polynomial.derivative (Lagrange.nodal Finset.univ r)).eval (r i)) *
      Polynomial.C ((Polynomial.derivative (Lagrange.nodal Finset.univ r)).eval (r i))⁻¹ = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hev_ne, map_one]
  conv_lhs => rw [hP, Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)]
  rw [hd, hbasis, Polynomial.C_mul]
  linear_combination -Polynomial.C (Polynomial.legendre n).leadingCoeff *
    (Polynomial.X - Polynomial.C (r i)) * Lagrange.nodal (Finset.univ.erase i) r * hinv

private lemma integral_lagrange_basis_eq_weight {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0) (i : Fin n) :
    ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ r i).eval x =
      2 / ((1 - (r i) ^ 2) *
        ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) ^ 2) := by
  let d : ℝ := (Polynomial.derivative (Polynomial.legendre n)).eval (r i)
  let W : ℝ := (1 - (r i) ^ 2) * d ^ 2
  let P : ℝ[X] := ∑ k ∈ Finset.range n,
    Polynomial.C ((2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval (r i)) * Polynomial.legendre k
  let Q : ℝ[X] := Polynomial.C W * Lagrange.basis Finset.univ r i
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.infinite_range_of_injective (f := fun m : ℕ ↦ r i + (m : ℝ) + 1) fun a b hab ↦
        Nat.cast_injective (show (a : ℝ) = b by dsimp only at hab; linarith)).mono ?_)
    rintro x ⟨m, rfl⟩
    have hne : (r i + (m : ℝ) + 1) - r i ≠ 0 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    refine mul_left_cancel₀ hne ?_
    have hcd := christoffel_darboux_legendre n (r i + (m : ℝ) + 1) (r i)
    rw [hr_root i, mul_zero, sub_zero] at hcd
    have hderiv := congr_arg (Polynomial.eval (r i)) (one_sub_sq_mul_derivative_legendre hn)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hr_root i, mul_zero, sub_zero] at hderiv
    have hbas := congr_arg (Polynomial.eval (r i + (m : ℝ) + 1))
      (legendre_eq_deriv_mul_X_sub_mul_basis hr_mono hr_root i)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X] at hbas
    have hP_eval : (r i + (m : ℝ) + 1 - r i) * P.eval (r i + (m : ℝ) + 1) =
        ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) * (r i + (m : ℝ) + 1 - r i) *
          (Polynomial.legendre k).eval (r i + (m : ℝ) + 1) *
          (Polynomial.legendre k).eval (r i) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      (r i + (m : ℝ) + 1 - r i) * P.eval (r i + (m : ℝ) + 1)
        = (Polynomial.legendre n).eval (r i + (m : ℝ) + 1) *
            ((n : ℝ) * (Polynomial.legendre (n - 1)).eval (r i)) := by rw [hP_eval, hcd]; ring
      _ = (d * ((r i + (m : ℝ) + 1) - r i) *
              (Lagrange.basis Finset.univ r i).eval (r i + (m : ℝ) + 1)) *
            ((1 - (r i) ^ 2) * d) := by rw [← hbas, ← hderiv]
      _ = (r i + (m : ℝ) + 1 - r i) * Q.eval (r i + (m : ℝ) + 1) := by
            simp only [Q, W, d, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have hint := congr_arg (fun q : ℝ[X] ↦ ∫ x in (-1 : ℝ)..1, q.eval x) hPQ
  have hlhs : ∫ x in (-1 : ℝ)..1, P.eval x = 2 := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [intervalIntegral.integral_finsetSum, Finset.sum_eq_single 0]
    · simp; norm_num
    · intro k _ hk0
      rw [intervalIntegral.integral_const_mul,
        integral_legendre_eq_zero (Nat.pos_of_ne_zero hk0), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr hn) h0
    · intro k _
      exact (continuous_const.mul (Polynomial.legendre k).continuous).intervalIntegrable _ _
  rw [hlhs] at hint
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C,
    intervalIntegral.integral_const_mul] at hint
  exact (eq_div_iff_mul_eq (gaussLegendre_weight_denom_ne_zero hn hr_mem hr_root i)).mpr
    (by linarith)

/-- Gauss–Legendre `n`-point quadrature (`1 ≤ n`) is exact for every real polynomial `p` of degree
at most `2 * n - 1`, using the roots of `Polynomial.legendre n` as nodes and weights
`2 / ((1 - r_i^2) * P'_n(r_i)^2)`. -/
theorem gaussLegendre_quadrature_exact {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2 * n - 1) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ i : Fin n,
        (2 / ((1 - (r i) ^ 2) *
          ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) ^ 2)) *
          p.eval (r i) := by
  let q : ℝ[X] := p / Polynomial.legendre n
  let s : ℝ[X] := p % Polynomial.legendre n
  have hdiv : Polynomial.legendre n * q + s = p :=
    EuclideanDomain.div_add_mod p (Polynomial.legendre n)
  have hs_deg : s.degree < (Polynomial.legendre n).degree :=
    Polynomial.degree_mod_lt p (Polynomial.legendre_ne_zero n)
  have hq_deg : q.natDegree < n := by
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · rw [hq0, Polynomial.natDegree_zero]; exact hn
    · have hlt : s.degree < (Polynomial.legendre n * q).degree := by
        refine hs_deg.trans_le ?_
        rw [Polynomial.degree_mul, Polynomial.degree_legendre,
          Polynomial.degree_eq_natDegree hq_ne]
        exact_mod_cast Nat.le_add_right n q.natDegree
      have hp_deg : p.natDegree = n + q.natDegree := by
        rw [← hdiv, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
          Polynomial.natDegree_mul (Polynomial.legendre_ne_zero n) hq_ne,
          Polynomial.natDegree_legendre]
      omega
  have hp_int : ∫ x in (-1 : ℝ)..1, p.eval x = ∫ x in (-1 : ℝ)..1, s.eval x := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ q.eval x * (Polynomial.legendre n).eval x)
        volume (-1) 1 :=
      (q.continuous.mul (Polynomial.legendre n).continuous).intervalIntegrable _ _
    simp_rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul,
      mul_comm ((Polynomial.legendre n).eval _)]
    rw [intervalIntegral.integral_add hi1 (s.continuous.intervalIntegrable _ _),
      integral_poly_mul_legendre_eq_zero hq_deg, zero_add]
  have hs_eq : s = Lagrange.interpolate Finset.univ r (fun i ↦ p.eval (r i)) :=
    Lagrange.eq_interpolate_of_eval_eq (fun i ↦ p.eval (r i))
      (Set.injOn_of_injective hr_mono.injective)
      (by simpa [Polynomial.degree_legendre] using hs_deg)
      fun i _ ↦ by simpa [hr_root i] using congr_arg (Polynomial.eval (r i)) hdiv
  rw [hp_int, hs_eq]
  simp_rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_lagrange_basis_eq_weight hn hr_mono hr_mem hr_root i, mul_comm]
  · intro i _
    exact (continuous_const.mul
      (Lagrange.basis Finset.univ r i).continuous).intervalIntegrable _ _

/-!
## Shifted Legendre Polynomials on Arbitrary Intervals `[a, b]` and Integration by Parts
-/

/-- Shifted classical Legendre polynomial `P_n((2x - a - b) / (b - a))` adapted to `[a, b]`. -/
@[expose] noncomputable def shiftedLegendreOn (a b : ℝ) (n : ℕ) : ℝ[X] :=
  (Polynomial.legendre n).comp
    (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a)))

/-- Definitional unfolding of `shiftedLegendreOn`. -/
theorem shiftedLegendreOn_def (a b : ℝ) (n : ℕ) :
    shiftedLegendreOn a b n =
      (Polynomial.legendre n).comp
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))) := rfl

/-- Pointwise evaluation of `shiftedLegendreOn a b n` at `x : ℝ`. -/
@[simp] theorem shiftedLegendreOn_eval (a b : ℝ) (n : ℕ) (x : ℝ) :
    (shiftedLegendreOn a b n).eval x =
      (Polynomial.legendre n).eval ((2 * x - a - b) / (b - a)) := by
  rw [shiftedLegendreOn_def, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1; ring

/-- Affine change of variables from `[a, b]` to `[-1, 1]` via
`x = ((b - a) / 2) * t + (a + b) / 2`. -/
theorem integral_eq_half_sub_mul_integral_neg_one_one (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x in a..b, f x =
      ((b - a) / 2) * ∫ t in (-1 : ℝ)..1, f (((b - a) / 2) * t + (a + b) / 2) := by
  have h := intervalIntegral.mul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) (f := f)
    ((b - a) / 2) ((a + b) / 2)
  rw [show (b - a) / 2 * (-1 : ℝ) + (a + b) / 2 = a by ring,
    show (b - a) / 2 * (1 : ℝ) + (a + b) / 2 = b by ring] at h
  exact h.symm

/-- Orthonormality relation for `shiftedLegendreOn a b` on `[a, b]` (`a < b`). -/
theorem integral_shiftedLegendreOn_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x in a..b, (shiftedLegendreOn a b m).eval x * (shiftedLegendreOn a b n).eval x =
      if m = n then (b - a) / (2 * (n : ℝ) + 1) else 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [integral_eq_half_sub_mul_integral_neg_one_one a b]
  simp_rw [shiftedLegendreOn_eval,
    show ∀ t : ℝ, (2 * (((b - a) / 2) * t + (a + b) / 2) - a - b) / (b - a) = t from fun t ↦ by
      field_simp [hba]; ring,
    integral_legendre_mul]
  split_ifs with hmn
  · subst hmn; ring
  · simp

/-- Gauss–Legendre `n`-point quadrature transported to `[a, b]` is exact for every polynomial `p`
of degree at most `2 * n - 1`. -/
theorem gaussLegendre_quadrature_Icc (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1)
    (hr_root : ∀ i, (Polynomial.legendre n).eval (r i) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2 * n - 1) :
    ∫ x in a..b, p.eval x =
      ((b - a) / 2) *
        ∑ i : Fin n,
          (2 / ((1 - (r i) ^ 2) *
            ((Polynomial.derivative (Polynomial.legendre n)).eval (r i)) ^ 2)) *
            p.eval (((b - a) / 2) * r i + (a + b) / 2) := by
  let L : ℝ[X] := Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)
  let q : ℝ[X] := p.comp L
  have hq_deg : q.natDegree ≤ 2 * n - 1 :=
    (Polynomial.natDegree_comp_le).trans (by
      have hL : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by
        simp only [Polynomial.natDegree_C, zero_le, sup_of_le_left]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      exact (Nat.mul_le_mul_left p.natDegree hL).trans (by simpa using hp))
  have hchg := integral_eq_half_sub_mul_integral_neg_one_one a b (fun x ↦ p.eval x)
  have hq_eval : ∀ t : ℝ, p.eval (((b - a) / 2) * t + (a + b) / 2) = q.eval t :=
    fun t ↦ by simp [q, L]
  simp_rw [hq_eval] at hchg ⊢
  rw [hchg, gaussLegendre_quadrature_exact hn hr_mono hr_mem hr_root q hq_deg]

/-- General iterated integration by parts on `[a, b]` (`a < b`) for `ContDiffOn ℝ n` functions
`f` and `g`, recording the explicit alternating boundary sum. -/
theorem integral_iteratedDerivWithin_mul_eq_boundary_sum {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ {f g : ℝ → ℝ}, ContDiffOn ℝ n f (Set.Icc a b) → ContDiffOn ℝ n g (Set.Icc a b) →
      ∫ x in a..b, iteratedDerivWithin n f (Set.Icc a b) x * g x =
        (-1 : ℝ) ^ n * (∫ x in a..b, f x * iteratedDerivWithin n g (Set.Icc a b) x) +
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j *
            (iteratedDerivWithin j g (Set.Icc a b) b *
                iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) b -
              iteratedDerivWithin j g (Set.Icc a b) a *
                iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) a) := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have huicc : [[a, b]] = Set.Icc a b := Set.uIcc_of_le hab.le
  induction n with
  | zero => intro f g _ _; simp
  | succ n ih =>
    intro f g hf hg
    have hf_n : ContDiffOn ℝ n f (Set.Icc a b) := hf.of_le (by norm_cast; omega)
    have hg'_cd : ContDiffOn ℝ n (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
      hg.derivWithin hud (by norm_cast)
    have hg_diff := hg.differentiableOn (by norm_cast)
    have hf_diff : DifferentiableOn ℝ (iteratedDerivWithin n f (Set.Icc a b)) (Set.Icc a b) :=
      hf.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hud
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := g) (v := iteratedDerivWithin n f (Set.Icc a b))
      (u' := derivWithin g (Set.Icc a b)) (v' := iteratedDerivWithin (n + 1) f (Set.Icc a b))
      (fun x hx ↦ (hg_diff x (huicc ▸ hx)).hasDerivWithinAt.mono huicc.subset)
      (fun x hx ↦ by
        rw [iteratedDerivWithin_succ]
        exact (hf_diff x (huicc ▸ hx)).hasDerivWithinAt.mono huicc.subset)
      ((hg.continuousOn_derivWithin hud (by norm_cast; omega)).intervalIntegrable_of_Icc hab.le)
      ((hf.continuousOn_iteratedDerivWithin le_rfl hud).intervalIntegrable_of_Icc hab.le)
    simp_rw [mul_comm (iteratedDerivWithin (n + 1) f (Set.Icc a b) _) (g _)]
    rw [hibp]
    simp_rw [mul_comm (derivWithin g (Set.Icc a b) _) (iteratedDerivWithin n f (Set.Icc a b) _)]
    rw [ih hf_n hg'_cd]
    simp_rw [← iteratedDerivWithin_succ']
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, iteratedDerivWithin_zero, Nat.sub_zero, Nat.add_sub_cancel,
      pow_succ' (-1 : ℝ), mul_assoc, ← Finset.mul_sum]
    simp only [Nat.sub_add_eq, Nat.sub_right_comm]
    ring

/-- Sharp repaired iterated integration by parts on `[a, b]` (`a < b`) under vanishing of each
conjugate boundary bracket `[g^{(j)} f^{(n - 1 - j)}]_a^b = 0` for `0 ≤ j < n`. -/
theorem integral_iteratedDerivWithin_mul_eq_of_boundary_eq_zero {a b : ℝ} (hab : a < b) (n : ℕ)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Set.Icc a b)) (hg : ContDiffOn ℝ n g (Set.Icc a b))
    (hbd : ∀ j < n,
      iteratedDerivWithin j g (Set.Icc a b) b *
          iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) b -
        iteratedDerivWithin j g (Set.Icc a b) a *
          iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) a = 0) :
    ∫ x in a..b, iteratedDerivWithin n f (Set.Icc a b) x * g x =
      (-1 : ℝ) ^ n * ∫ x in a..b, f x * iteratedDerivWithin n g (Set.Icc a b) x := by
  rw [integral_iteratedDerivWithin_mul_eq_boundary_sum hab n hf hg,
    Finset.sum_eq_zero (fun j hj ↦ by rw [hbd j (Finset.mem_range.mp hj), mul_zero]), add_zero]

/-- Sharp necessary-and-sufficient alternating boundary sum condition for iterated integration by
parts on `[a, b]` (`a < b`). -/
theorem integral_iteratedDerivWithin_mul_eq_iff {a b : ℝ} (hab : a < b) (n : ℕ)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Set.Icc a b)) (hg : ContDiffOn ℝ n g (Set.Icc a b)) :
    ∫ x in a..b, iteratedDerivWithin n f (Set.Icc a b) x * g x =
        (-1 : ℝ) ^ n * ∫ x in a..b, f x * iteratedDerivWithin n g (Set.Icc a b) x ↔
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j *
        (iteratedDerivWithin j g (Set.Icc a b) b *
            iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) b -
          iteratedDerivWithin j g (Set.Icc a b) a *
            iteratedDerivWithin (n - 1 - j) f (Set.Icc a b) a) = 0 := by
  rw [integral_iteratedDerivWithin_mul_eq_boundary_sum hab n hf hg]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2210_10942
