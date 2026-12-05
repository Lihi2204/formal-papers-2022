module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Bancal, Pavel Sekatski, "Simple
   Buehler-optimal confidence intervals on the average success probability of independent
   Bernoulli trials", arXiv:2212.12558v1, https://arxiv.org/abs/2212.12558v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12558.Defs

import PaperLib.Probability.Distributions.BinomialMedian
import TauCeti.Probability.Distributions.Binomial.Tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Six-Region Lower Bound `\alpha^\dagger(d, n) \ge 1/4`

Proof that `\alpha^\dagger(d, n) \ge 1/4` for all integers `1 \le d \le n - 1` (`n \ge 2`), and
consequently `\alpha^*(k, n) \ge 1/4` for all `2 \le k \le n`, established under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2212.12558».log_one_add_ge_of_mem_Ioc`,
  `Papers.«arxiv-2212.12558».log_one_add_le_two_mul_div_of_mem_Ioc`,
  `Papers.«arxiv-2212.12558».log_one_add_le_three_mul_div_of_mem_Ioc`: Topsøe logarithmic
  bounds on `(-1, 0]`.
- `Papers.«arxiv-2212.12558».alphaDag_sub_one_eq`,
  `Papers.«arxiv-2212.12558».alphaDag_sub_two_eq`, `Papers.«arxiv-2212.12558».alphaDag_one_eq`,
  `Papers.«arxiv-2212.12558».alphaDag_two_eq`: closed-form evaluations and `1 / 4 ≤` bounds on
  the four boundary rays.
- `Papers.«arxiv-2212.12558».one_fourth_le_alphaDag`: the full lower bound `1 / 4 ≤ alphaDag d n`
  across all six parameter regions.
- `Papers.«arxiv-2212.12558».one_fourth_le_alphaStar`: the corresponding bound
  `1 / 4 ≤ alphaStar k n` for `2 ≤ k ≤ n`.

## Source correspondence

From `main.tex` (`arXiv:2212.12558`), proof of
`\label{simpleBound}` (six-region verification of `\alpha^\dagger \ge 1/4`):
- Boundary rays `d = n - 1`, `d = n - 2`, `d = 1`, `d = 2` via Topsøe's logarithmic bounds.
- Finite table `6 \le n \le 15`, `3 \le d \le n - 3` via exact binomial tail sums.
- Asymptotic interior `n \ge 16`, `3 \le d \le n - 3` via Lord's integer-mean binomial median
  inequality and monotonicity of the central binomial point mass.
-/

public section

namespace Papers.arxiv_2212_12558

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped unitInterval

/-! ### Calculus helpers and Topsøe logarithmic bounds -/

private lemma nonneg_on_Ioc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ioc (-1 : ℝ) 0, HasDerivAt f (f' t) t)
    (hf'_nonpos : ∀ t ∈ Ioo (-1 : ℝ) 0, f' t ≤ 0) (hf0 : f 0 = 0)
    {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    0 ≤ f x := by
  have hanti : AntitoneOn f (Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1 : ℝ) 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Ioc] at ht
      exact (hderiv t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht; rw [(hderiv t ⟨ht.1, ht.2.le⟩).deriv]
      exact hf'_nonpos t ht
  rw [← hf0]
  exact hanti ⟨hx1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {a : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici a, HasDerivAt g (g' t) t)
    (hg'_nonneg : ∀ t ∈ Ioi a, 0 ≤ g' t) :
    MonotoneOn g (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (hderiv t ht.le).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht; rw [(hderiv t ht.le).deriv]
    exact hg'_nonneg t ht

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {a : ℝ} {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici a, HasDerivAt g (g' t) t)
    (hg'_nonpos : ∀ t ∈ Ioi a, g' t ≤ 0) :
    AntitoneOn g (Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (hderiv t ht.le).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht; rw [(hderiv t ht.le).deriv]
    exact hg'_nonpos t ht

private lemma hasDerivAt_log_const_sub_div (c k : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (hpos : 0 < c - k / t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (c - k / s)) ((k / t ^ 2) / (c - k / t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ c - k / s) (k / t ^ 2) t := by
    rw [show (fun s : ℝ ↦ c - k / s) = fun s ↦ c - k * s⁻¹ from
      funext fun s ↦ by rw [div_eq_mul_inv]]
    exact (((hasDerivAt_inv ht0).const_mul k).const_sub c).congr_deriv (by field_simp [ht0])
  exact harg.log hpos.ne'

/-- **Topsøe lower logarithmic bound**: for `-1 < x ≤ 0`,
`x * (2 + x) / (2 * (1 + x)) ≤ Real.log (1 + x)`. -/
theorem log_one_add_ge_of_mem_Ioc {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    x * (2 + x) / (2 * (1 + x)) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t * (2 + t) / (2 * (1 + t))
  let f' : ℝ → ℝ := fun t ↦ -t ^ 2 / (2 * (1 + t) ^ 2)
  have hderiv : ∀ t ∈ Ioc (-1 : ℝ) 0, HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have hdiv := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)).div
      (((hasDerivAt_id t).const_add 1).const_mul 2)
      (by simpa using mul_ne_zero two_ne_zero ht1.ne')
    refine (hlog.sub hdiv).congr_deriv ?_
    dsimp [f']; field_simp [ht1.ne']; ring
  have hf'_nonpos : ∀ t ∈ Ioo (-1 : ℝ) 0, f' t ≤ 0 := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
  have h := nonneg_on_Ioc_of_hasDerivAt_nonpos hderiv hf'_nonpos (by simp [f]) hx1 hx0
  dsimp [f] at h; linarith

/-- **Topsøe first upper logarithmic bound**: for `-1 < x ≤ 0`,
`Real.log (1 + x) ≤ 2 * x / (2 + x)`. -/
theorem log_one_add_le_two_mul_div_of_mem_Ioc {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    Real.log (1 + x) ≤ 2 * x / (2 + x) := by
  let f : ℝ → ℝ := fun t ↦ 2 * t / (2 + t) - Real.log (1 + t)
  let f' : ℝ → ℝ := fun t ↦ -t ^ 2 / ((2 + t) ^ 2 * (1 + t))
  have hderiv : ∀ t ∈ Ioc (-1 : ℝ) 0, HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 2 + t := by linarith [ht.1]
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have hdiv := ((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2) ht2.ne'
    refine (hdiv.sub hlog).congr_deriv ?_
    dsimp [f']; field_simp [ht1.ne', ht2.ne']; ring
  have hf'_nonpos : ∀ t ∈ Ioo (-1 : ℝ) 0, f' t ≤ 0 := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 2 + t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
  have h := nonneg_on_Ioc_of_hasDerivAt_nonpos hderiv hf'_nonpos (by simp [f]) hx1 hx0
  dsimp [f] at h; linarith

/-- **Topsøe second upper logarithmic bound**: for `-1 < x ≤ 0`,
`Real.log (1 + x) ≤ 3 * x * (2 + x) / (6 + 6 * x + x ^ 2)`. -/
theorem log_one_add_le_three_mul_div_of_mem_Ioc {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    Real.log (1 + x) ≤ 3 * x * (2 + x) / (6 + 6 * x + x ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ 3 * t * (2 + t) / (6 + 6 * t + t ^ 2) - Real.log (1 + t)
  let f' : ℝ → ℝ := fun t ↦ -t ^ 4 / ((6 + 6 * t + t ^ 2) ^ 2 * (1 + t))
  have hquad_pos : ∀ t : ℝ, -1 < t → 0 < 6 + 6 * t + t ^ 2 := fun t ht ↦ by nlinarith
  have hquad_eq : (fun s : ℝ ↦ 6 + 6 * s + s ^ 2) = fun s ↦ 6 + s * (6 + s) := by ext s; ring
  have hderiv : ∀ t ∈ Ioc (-1 : ℝ) 0, HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hq : 0 < 6 + 6 * t + t ^ 2 := hquad_pos t ht.1
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have hnum : HasDerivAt (fun s ↦ 3 * s * (2 + s)) (3 * 1 * (2 + t) + 3 * t * 1) t :=
      ((hasDerivAt_id t).const_mul 3).mul ((hasDerivAt_id t).const_add 2)
    have hden : HasDerivAt (fun s ↦ 6 + 6 * s + s ^ 2) (6 + 2 * t) t := by
      rw [hquad_eq]
      exact (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 6)).const_add 6).congr_deriv
        (by dsimp; ring)
    refine ((hnum.div hden hq.ne').sub hlog).congr_deriv ?_
    dsimp [f']; field_simp [ht1.ne', hq.ne']; ring
  have hf'_nonpos : ∀ t ∈ Ioo (-1 : ℝ) 0, f' t ≤ 0 := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hq : 0 < 6 + 6 * t + t ^ 2 := hquad_pos t ht.1
    have hpow : 0 ≤ t ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow) (by positivity)
  have h := nonneg_on_Ioc_of_hasDerivAt_nonpos hderiv hf'_nonpos (by simp [f]) hx1 hx0
  dsimp [f] at h; linarith

/-! ### Four boundary regions (`d = n - 1`, `d = n - 2`, `d = 1`, `d = 2`) -/

/-- Closed form on the upper boundary `d = n - 1` (`n ≥ 2`):
`alphaDag (n - 1) n = (1 - 1 / n) ^ n`. -/
theorem alphaDag_sub_one_eq {n : ℕ} (hn : 2 ≤ n) :
    alphaDag ((n : ℤ) - 1) n = (1 - 1 / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have harg0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
    linarith
  have harg1 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have h1 : (((n : ℤ) - 1 : ℤ) : ℝ) + 1 = (n : ℝ) := by push_cast; ring
  have h2 : (n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
  have h3 : (((n : ℤ) - 1 : ℤ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']
  rw [alphaDag_def, h1, h2, h3, regularizedIncompleteBeta_one_right hn_pos harg0 harg1,
    Real.rpow_natCast]

/-- Lower bound on `d = n - 1` (`n ≥ 2`): `1 / 4 ≤ alphaDag (n - 1) n`. -/
theorem one_fourth_le_alphaDag_sub_one {n : ℕ} (hn : 2 ≤ n) :
    1 / 4 ≤ alphaDag ((n : ℤ) - 1) n := by
  rw [alphaDag_sub_one_eq hn]
  let g : ℝ → ℝ := fun t ↦ t * Real.log (1 - 1 / t)
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 - 1 / t) + 1 / (t - 1)
  have hmono : MonotoneOn g (Ici (2 : ℝ)) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg (g' := g') ?_ ?_
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht
      have ht0 : t ≠ 0 := by linarith
      have hu : 0 < 1 - 1 / t := by
        have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht2
        linarith
      refine ((hasDerivAt_id t).mul (hasDerivAt_log_const_sub_div 1 1 ht0 hu)).congr_deriv ?_
      have ht1 : t - 1 ≠ 0 := by linarith
      dsimp [g']; rw [one_mul]; congr 1
      rw [one_sub_div ht0, div_div_eq_mul_div, show 1 / t ^ 2 * t = 1 / t by field_simp [ht0],
        mul_div_assoc', mul_one_div, div_self ht0]
    · intro t ht
      have ht2 : (2 : ℝ) < t := ht
      have hu : 0 < 1 - 1 / t := by
        have : 1 / t < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) ht2
        linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
      rw [Real.log_inv] at hinv
      have hinv_eq : (1 - 1 / t)⁻¹ - 1 = 1 / (t - 1) := by
        have ht0 : t ≠ 0 := by linarith
        have ht1 : t - 1 ≠ 0 := by linarith
        field_simp [ht0, ht1]; ring
      dsimp [g']; linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn := Real.exp_le_exp.mpr (hmono (le_rfl : (2 : ℝ) ∈ Ici 2) hn2 hn2)
  have hexp2 : Real.exp (g 2) = 1 / 4 := by
    dsimp [g]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ) * Real.log (1 / 2) = Real.log ((1 / 2 : ℝ) ^ (2 : ℕ)) by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    norm_num
  have hexpn : Real.exp (g (n : ℝ)) = (1 - 1 / (n : ℝ)) ^ n := by
    have hu : 0 < 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    dsimp [g]; rw [← Real.log_pow, Real.exp_log (pow_pos hu n)]
  linarith

/-- Closed form on `d = n - 2` (`n ≥ 3`):
`alphaDag (n - 2) n = (n - 2) ^ (n - 1) * (3 * n - 2) / n ^ n`. -/
theorem alphaDag_sub_two_eq {n : ℕ} (hn : 3 ≤ n) :
    alphaDag ((n : ℤ) - 2) n =
      ((n : ℝ) - 2) ^ (n - 1) * (3 * (n : ℝ) - 2) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx0 : 0 ≤ 1 - 2 / (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 this
    linarith
  have hx1 : 1 - 2 / (n : ℝ) ≤ 1 := by linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity]
  have h1 : (((n : ℤ) - 2 : ℤ) : ℝ) + 1 = (n : ℝ) - 1 := by push_cast; ring
  have h2 : (n : ℝ) - (((n : ℤ) - 2 : ℤ) : ℝ) = 1 + 1 := by push_cast; ring
  have h3 : (((n : ℤ) - 2 : ℤ) : ℝ) / (n : ℝ) = 1 - 2 / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']
  rw [alphaDag_def, h1, h2, h3, regularizedIncompleteBeta_add_one_right hn1 one_pos hx0 hx1,
    regularizedIncompleteBeta_one_right hn1 hx0 hx1, beta_one_right hn1, Real.rpow_one]
  have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast, Real.rpow_natCast, show (1 - 2 / (n : ℝ)) ^ (n - 1) =
      ((n : ℝ) - 2) ^ (n - 1) / (n : ℝ) ^ (n - 1) by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']]
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hpow, ← hcast]
  field_simp [hn_pos.ne', pow_ne_zero (n - 1) hn_pos.ne', hn1.ne']
  ring

/-- Lower bound on `d = n - 2` (`n ≥ 3`): `1 / 4 ≤ alphaDag (n - 2) n`. -/
theorem one_fourth_le_alphaDag_sub_two {n : ℕ} (hn : 3 ≤ n) :
    1 / 4 ≤ alphaDag ((n : ℤ) - 2) n := by
  rw [alphaDag_sub_two_eq hn]
  let g : ℝ → ℝ := fun t ↦ (t - 1) * Real.log (1 - 2 / t) + Real.log (3 - 2 / t)
  let g' : ℝ → ℝ := fun t ↦ 2 * (3 * t - 4) / ((t - 2) * (3 * t - 2)) + Real.log (1 - 2 / t)
  have hmono : MonotoneOn g (Ici (3 : ℝ)) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg (g' := g') ?_ ?_
    · intro t ht
      have ht3 : (3 : ℝ) ≤ t := ht
      have ht0 : t ≠ 0 := by linarith
      have ht2 : 0 < t - 2 := by linarith
      have h3t2 : 0 < 3 * t - 2 := by linarith
      have hu : 0 < 1 - 2 / t := by
        rw [show 1 - 2 / t = (t - 2) / t by field_simp [ht0]]; exact div_pos ht2 (by linarith)
      have hv : 0 < 3 - 2 / t := by
        rw [show 3 - 2 / t = (3 * t - 2) / t by field_simp [ht0]]
        exact div_pos h3t2 (by linarith)
      have hm := ((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_log_const_sub_div 1 2 ht0 hu)
      refine (hm.add (hasDerivAt_log_const_sub_div 3 2 ht0 hv)).congr_deriv ?_
      dsimp [g']
      simp only [one_mul]
      have h1 : (t - 1) * (2 / t ^ 2 / (1 - 2 / t)) = 2 * (t - 1) / (t * (t - 2)) := by
        rw [show 1 - 2 / t = (t - 2) / t by rw [sub_div, div_self ht0], div_div_eq_mul_div,
          show 2 / t ^ 2 * t = 2 / t by field_simp [ht0], div_div, mul_div_assoc']
        ring
      have h2 : 2 / t ^ 2 / (3 - 2 / t) = 2 / (t * (3 * t - 2)) := by
        rw [show 3 - 2 / t = (3 * t - 2) / t by rw [sub_div, mul_div_cancel_right₀ _ ht0],
          div_div_eq_mul_div, show 2 / t ^ 2 * t = 2 / t by field_simp [ht0], div_div]
      have hr : 2 * (t - 1) / (t * (t - 2)) + 2 / (t * (3 * t - 2)) =
          2 * (3 * t - 4) / ((t - 2) * (3 * t - 2)) := by
        rw [div_add_div _ _ (mul_ne_zero ht0 ht2.ne') (mul_ne_zero ht0 h3t2.ne'),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero ht0 ht2.ne') (mul_ne_zero ht0 h3t2.ne'))
            (mul_ne_zero ht2.ne' h3t2.ne')]
        ring
      rw [h1, h2]
      linear_combination hr
    · intro t ht
      have ht3 : (3 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      have ht2 : 0 < t - 2 := by linarith
      have h3t2 : 0 < 3 * t - 2 := by linarith
      have hx1 : -1 < -2 / t := by rw [neg_div, neg_lt_neg_iff, div_lt_one ht0]; linarith
      have hx0 : -2 / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) ht0.le
      have htop := log_one_add_ge_of_mem_Ioc hx1 hx0
      have hA : 2 + -2 / t = 2 * (t - 1) / t := by field_simp [ht0.ne']; ring
      have hB : 1 + -2 / t = (t - 2) / t := by
        rw [neg_div, ← sub_eq_add_neg, sub_div, div_self ht0.ne']
      have hsimp : (-2 / t) * (2 + -2 / t) / (2 * (1 + -2 / t)) =
          -2 * (t - 1) / (t * (t - 2)) := by
        rw [hA, hB, div_eq_div_iff (mul_ne_zero two_ne_zero (div_ne_zero ht2.ne' ht0.ne'))
          (mul_ne_zero ht0.ne' ht2.ne')]
        field_simp [ht0.ne']
      rw [hsimp, show (1 : ℝ) + -2 / t = 1 - 2 / t by ring] at htop
      have hpos : 0 ≤ 2 * (3 * t - 4) / ((t - 2) * (3 * t - 2)) +
          -2 * (t - 1) / (t * (t - 2)) := by
        have heq : 2 * (3 * t - 4) / ((t - 2) * (3 * t - 2)) + -2 * (t - 1) / (t * (t - 2)) =
            2 / (t * (3 * t - 2)) := by
          rw [div_add_div _ _ (mul_ne_zero ht2.ne' h3t2.ne') (mul_ne_zero ht0.ne' ht2.ne'),
            div_eq_div_iff (mul_ne_zero (mul_ne_zero ht2.ne' h3t2.ne')
              (mul_ne_zero ht0.ne' ht2.ne')) (mul_ne_zero ht0.ne' h3t2.ne')]
          ring
        rw [heq]; positivity
      dsimp [g']; linarith
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn := Real.exp_le_exp.mpr (hmono (le_rfl : (3 : ℝ) ∈ Ici 3) hn3 hn3)
  have hexp3 : Real.exp (g 3) = 7 / 27 := by
    dsimp [g]
    rw [show ((3 : ℝ) - 1) * Real.log (1 - 2 / 3) = Real.log ((1 - 2 / 3 : ℝ) ^ (2 : ℕ)) by
      rw [Real.log_pow]; norm_num,
      Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hexpn : Real.exp (g (n : ℝ)) =
      ((n : ℝ) - 2) ^ (n - 1) * (3 * (n : ℝ) - 2) / (n : ℝ) ^ n := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hu : 0 < 1 - 2 / (n : ℝ) := by
      rw [show 1 - 2 / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) by field_simp [hn0]]
      exact div_pos (by linarith) (by linarith)
    have hv : 0 < 3 - 2 / (n : ℝ) := by
      rw [show 3 - 2 / (n : ℝ) = (3 * (n : ℝ) - 2) / (n : ℝ) by field_simp [hn0]]
      exact div_pos (by linarith) (by linarith)
    have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp [g]
    rw [hcast, ← Real.log_pow, Real.exp_add, Real.exp_log (pow_pos hu _), Real.exp_log hv]
    rw [show (1 - 2 / (n : ℝ)) ^ (n - 1) = ((n : ℝ) - 2) ^ (n - 1) / (n : ℝ) ^ (n - 1) by
      rw [← div_pow]; congr 1; field_simp [hn0]]
    rw [show 3 - 2 / (n : ℝ) = (3 * (n : ℝ) - 2) / (n : ℝ) by field_simp [hn0]]
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hpow]; ring
  linarith

/-- Closed form on `d = 1` (`n ≥ 2`):
`alphaDag 1 n = 1 - (2 * n - 1) * (n - 1) ^ (n - 1) / n ^ n`. -/
theorem alphaDag_one_eq {n : ℕ} (hn : 2 ≤ n) :
    alphaDag 1 n = 1 - (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hx0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) hn_pos.le
  rw [alphaDag_def, Int.cast_one]
  rw [regularizedIncompleteBeta_add_one_left one_pos hb_pos hx0 hx1,
    regularizedIncompleteBeta_one_left hb_pos hx0 hx1, beta_one_left hb_pos, Real.rpow_one]
  have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast, Real.rpow_natCast]
  rw [show (1 - 1 / (n : ℝ)) ^ (n - 1) = ((n : ℝ) - 1) ^ (n - 1) / (n : ℝ) ^ (n - 1) by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']]
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hpow, ← hcast]
  field_simp [hn_pos.ne', hb_pos.ne', pow_ne_zero (n - 1) hn_pos.ne']
  ring

/-- Lower bound on `d = 1` (`n ≥ 2`): `1 / 4 ≤ alphaDag 1 n`. -/
theorem one_fourth_le_alphaDag_one {n : ℕ} (hn : 2 ≤ n) :
    1 / 4 ≤ alphaDag 1 n := by
  rw [alphaDag_one_eq hn]
  let g : ℝ → ℝ := fun t ↦ Real.log (2 - 1 / t) + (t - 1) * Real.log (1 - 1 / t)
  let g' : ℝ → ℝ := fun t ↦ 2 / (2 * t - 1) + Real.log (1 - 1 / t)
  have hanti : AntitoneOn g (Ici (2 : ℝ)) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos (g' := g') ?_ ?_
    · intro t ht
      have ht2 : (2 : ℝ) ≤ t := ht
      have ht0 : t ≠ 0 := by linarith
      have ht1 : 0 < t - 1 := by linarith
      have h2t1 : 0 < 2 * t - 1 := by linarith
      have hu : 0 < 1 - 1 / t := by
        rw [show 1 - 1 / t = (t - 1) / t by field_simp [ht0]]; exact div_pos ht1 (by linarith)
      have hv : 0 < 2 - 1 / t := by
        rw [show 2 - 1 / t = (2 * t - 1) / t by field_simp [ht0]]
        exact div_pos h2t1 (by linarith)
      have hm := ((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_log_const_sub_div 1 1 ht0 hu)
      refine ((hasDerivAt_log_const_sub_div 2 1 ht0 hv).add hm).congr_deriv ?_
      dsimp [g']
      simp only [one_mul]
      have h1 : 1 / t ^ 2 / (2 - 1 / t) = 1 / (t * (2 * t - 1)) := by
        rw [show 2 - 1 / t = (2 * t - 1) / t by rw [sub_div, mul_div_cancel_right₀ _ ht0],
          div_div_eq_mul_div, show 1 / t ^ 2 * t = 1 / t by field_simp [ht0], div_div]
      have h2 : (t - 1) * (1 / t ^ 2 / (1 - 1 / t)) = 1 / t := by
        rw [one_sub_div ht0, div_div_eq_mul_div, show 1 / t ^ 2 * t = 1 / t by field_simp [ht0],
          mul_div_assoc', mul_comm (t - 1), mul_div_cancel_right₀ _ ht1.ne']
      have hr : 1 / (t * (2 * t - 1)) + 1 / t = 2 / (2 * t - 1) := by
        rw [div_add_div _ _ (mul_ne_zero ht0 h2t1.ne') ht0,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero ht0 h2t1.ne') ht0) h2t1.ne']
        ring
      rw [h1, h2]
      linear_combination hr
    · intro t ht
      have ht2 : (2 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      have h2t1 : 0 < 2 * t - 1 := by linarith
      have hx1 : -1 < -1 / t := by rw [neg_div, neg_lt_neg_iff, div_lt_one ht0]; linarith
      have hx0 : -1 / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) ht0.le
      have htop := log_one_add_le_two_mul_div_of_mem_Ioc hx1 hx0
      have hA : 2 + -1 / t = (2 * t - 1) / t := by
        rw [neg_div, ← sub_eq_add_neg, sub_div, mul_div_cancel_right₀ _ ht0.ne']
      have hsimp : 2 * (-1 / t) / (2 + -1 / t) = -2 / (2 * t - 1) := by
        rw [hA, div_eq_div_iff (div_ne_zero h2t1.ne' ht0.ne') h2t1.ne']
        field_simp [ht0.ne']
      rw [hsimp, show (1 : ℝ) + -1 / t = 1 - 1 / t by ring, neg_div] at htop
      dsimp [g']; linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn := Real.exp_le_exp.mpr (hanti (le_rfl : (2 : ℝ) ∈ Ici 2) hn2 hn2)
  have hexp2 : Real.exp (g 2) = 3 / 4 := by
    dsimp [g]
    rw [show ((2 : ℝ) - 1) * Real.log (1 - 1 / 2) = Real.log (1 - 1 / 2) by ring,
      Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hexpn : Real.exp (g (n : ℝ)) =
      (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 1) / (n : ℝ) ^ n := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hu : 0 < 1 - 1 / (n : ℝ) := by
      rw [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp [hn0]]
      exact div_pos (by linarith) (by linarith)
    have hv : 0 < 2 - 1 / (n : ℝ) := by
      rw [show 2 - 1 / (n : ℝ) = (2 * (n : ℝ) - 1) / (n : ℝ) by field_simp [hn0]]
      exact div_pos (by linarith) (by linarith)
    have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp [g]
    rw [hcast, ← Real.log_pow, Real.exp_add, Real.exp_log hv, Real.exp_log (pow_pos hu _)]
    rw [show (1 - 1 / (n : ℝ)) ^ (n - 1) = ((n : ℝ) - 1) ^ (n - 1) / (n : ℝ) ^ (n - 1) by
      rw [← div_pow]; congr 1; field_simp [hn0]]
    rw [show 2 - 1 / (n : ℝ) = (2 * (n : ℝ) - 1) / (n : ℝ) by field_simp [hn0]]
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hpow, ← hcast]; ring
  linarith

/-- Closed form on `d = 2` (`n ≥ 3`):
`alphaDag 2 n = 1 - (5 * n ^ 2 - 10 * n + 4) * (n - 2) ^ (n - 2) / n ^ n`. -/
theorem alphaDag_two_eq {n : ℕ} (hn : 3 ≤ n) :
    alphaDag 2 n =
      1 - (5 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 4) * ((n : ℝ) - 2) ^ (n - 2) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hx0 : 0 ≤ 2 / (n : ℝ) := by positivity
  have hx1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (by linarith)
  have hbeta2 : beta (1 + 1) ((n : ℝ) - 2) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
    rw [beta_add_one_left one_ne_zero (by linarith), beta_one_left hb_pos]
    field_simp [hb_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
    ring
  rw [alphaDag_def, show ((2 : ℤ) : ℝ) + 1 = (1 + 1 : ℝ) + 1 by norm_num,
    show ((2 : ℤ) : ℝ) = 2 by norm_num]
  rw [regularizedIncompleteBeta_add_one_left (by norm_num) hb_pos hx0 hx1,
    regularizedIncompleteBeta_add_one_left one_pos hb_pos hx0 hx1,
    regularizedIncompleteBeta_one_left hb_pos hx0 hx1, hbeta2, beta_one_left hb_pos,
    Real.rpow_one]
  have hcast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]
  have hrpow2 : (2 / (n : ℝ)) ^ (1 + 1 : ℝ) = (2 / (n : ℝ)) ^ (2 : ℕ) := by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hcast, Real.rpow_natCast, hrpow2]
  rw [show (1 - 2 / (n : ℝ)) ^ (n - 2) = ((n : ℝ) - 2) ^ (n - 2) / (n : ℝ) ^ (n - 2) by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']]
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  rw [hpow, ← hcast]
  field_simp [hn_pos.ne', hb_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith),
    pow_ne_zero (n - 2) hn_pos.ne']
  ring

/-- Lower bound on `d = 2` (`n ≥ 3`): `1 / 4 ≤ alphaDag 2 n`. -/
theorem one_fourth_le_alphaDag_two {n : ℕ} (hn : 3 ≤ n) :
    1 / 4 ≤ alphaDag 2 n := by
  rw [alphaDag_two_eq hn]
  let g : ℝ → ℝ := fun t ↦
    Real.log (((5 * t - 10) * t + 4) / (t * t)) + (t - 2) * Real.log (1 - 2 / t)
  let g' : ℝ → ℝ := fun t ↦ (10 * t - 10) / (5 * t ^ 2 - 10 * t + 4) + Real.log (1 - 2 / t)
  have hpoly_pos : ∀ t : ℝ, 3 ≤ t → 0 < 5 * t ^ 2 - 10 * t + 4 := fun t ht ↦ by nlinarith
  have hq3_pos : ∀ t : ℝ, 3 ≤ t → 0 < 3 * t ^ 2 - 6 * t + 2 := fun t ht ↦ by nlinarith
  have hanti : AntitoneOn g (Ici (3 : ℝ)) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos (g' := g') ?_ ?_
    · intro t ht
      have ht3 : (3 : ℝ) ≤ t := ht
      have ht0 : t ≠ 0 := by linarith
      have ht2 : 0 < t - 2 := by linarith
      have hp : 0 < 5 * t ^ 2 - 10 * t + 4 := hpoly_pos t ht3
      have hu : 0 < 1 - 2 / t := by
        rw [show 1 - 2 / t = (t - 2) / t by field_simp [ht0]]; exact div_pos ht2 (by linarith)
      have hv : 0 < ((5 * t - 10) * t + 4) / (t * t) := by
        rw [show ((5 * t - 10) * t + 4) / (t * t) = (5 * t ^ 2 - 10 * t + 4) / t ^ 2 by ring]
        exact div_pos hp (sq_pos_of_pos (by linarith))
      have hnum : HasDerivAt (fun s : ℝ ↦ (5 * s - 10) * s + 4)
          ((5 * t + (5 * t - 10) * 1)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 5 * s - 10) 5 t := by
          simpa using ((hasDerivAt_id t).const_mul 5).sub_const 10
        exact (hlin.mul (hasDerivAt_id t)).add_const 4
      have hden : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hlog1 := (hnum.div hden (mul_ne_zero ht0 ht0)).log hv.ne'
      have hm := ((hasDerivAt_id t).sub_const 2).mul (hasDerivAt_log_const_sub_div 1 2 ht0 hu)
      refine (hlog1.add hm).congr_deriv ?_
      dsimp [g']
      simp only [one_mul, mul_one]
      have hterm1 :
          ((5 * t + (5 * t - 10)) * (t * t) - ((5 * t - 10) * t + 4) * (t + t)) /
              (t * t) ^ 2 / (((5 * t - 10) * t + 4) / (t * t)) =
            (10 * t - 8) / (t * (5 * t ^ 2 - 10 * t + 4)) := by
        have hden_ne : (t * t) ^ 2 * (((5 * t - 10) * t + 4) / (t * t)) ≠ 0 := by
          rw [show (5 * t - 10) * t + 4 = 5 * t ^ 2 - 10 * t + 4 by ring]
          exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ht0 ht0))
            (div_ne_zero hp.ne' (mul_ne_zero ht0 ht0))
        rw [div_div, div_eq_div_iff hden_ne (mul_ne_zero ht0 hp.ne')]
        have hcancel : (t * t) ^ 2 * (((5 * t - 10) * t + 4) / (t * t)) =
            (t * t) * (5 * t ^ 2 - 10 * t + 4) := by
          rw [show (5 * t - 10) * t + 4 = 5 * t ^ 2 - 10 * t + 4 by ring, sq, mul_assoc,
            mul_div_cancel₀ _ (mul_ne_zero ht0 ht0)]
        rw [hcancel]; ring
      have hterm2 : (t - 2) * (2 / t ^ 2 / (1 - 2 / t)) = 2 / t := by
        rw [show 1 - 2 / t = (t - 2) / t by rw [sub_div, div_self ht0],
          div_div_eq_mul_div, show 2 / t ^ 2 * t = 2 / t by field_simp [ht0], mul_div_assoc',
          mul_comm (t - 2), mul_div_cancel_right₀ _ ht2.ne']
      have hr : (10 * t - 8) / (t * (5 * t ^ 2 - 10 * t + 4)) + 2 / t =
          (10 * t - 10) / (5 * t ^ 2 - 10 * t + 4) := by
        rw [div_add_div _ _ (mul_ne_zero ht0 hp.ne') ht0,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero ht0 hp.ne') ht0) hp.ne']
        ring
      rw [hterm1, hterm2]
      linear_combination hr
    · intro t ht
      have ht3 : (3 : ℝ) < t := ht
      have ht0 : 0 < t := by linarith
      have hp : 0 < 5 * t ^ 2 - 10 * t + 4 := hpoly_pos t ht3.le
      have hq3 : 0 < 3 * t ^ 2 - 6 * t + 2 := hq3_pos t ht3.le
      have hx1 : -1 < -2 / t := by rw [neg_div, neg_lt_neg_iff, div_lt_one ht0]; linarith
      have hx0 : -2 / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) ht0.le
      have htop := log_one_add_le_three_mul_div_of_mem_Ioc hx1 hx0
      have hq_den : 6 + 6 * (-2 / t) + (-2 / t) ^ 2 = 2 * (3 * t ^ 2 - 6 * t + 2) / t ^ 2 := by
        field_simp [ht0.ne']; ring
      have hsimp : 3 * (-2 / t) * (2 + -2 / t) / (2 * (3 * t ^ 2 - 6 * t + 2) / t ^ 2) =
          -6 * (t - 1) / (3 * t ^ 2 - 6 * t + 2) := by
        field_simp [ht0.ne', hq3.ne']; ring
      rw [hq_den, hsimp, show (1 : ℝ) + -2 / t = 1 - 2 / t by ring] at htop
      have hdiff_nonpos : (10 * t - 10) / (5 * t ^ 2 - 10 * t + 4) +
          -6 * (t - 1) / (3 * t ^ 2 - 6 * t + 2) ≤ 0 := by
        have hle : (10 * t - 10) / (5 * t ^ 2 - 10 * t + 4) +
            -6 * (t - 1) / (3 * t ^ 2 - 6 * t + 2) =
            -4 * (t - 1) / ((5 * t ^ 2 - 10 * t + 4) * (3 * t ^ 2 - 6 * t + 2)) := by
          rw [div_add_div _ _ hp.ne' hq3.ne',
            div_eq_div_iff (mul_ne_zero hp.ne' hq3.ne') (mul_ne_zero hp.ne' hq3.ne')]
          ring
        rw [hle]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      dsimp [g']; linarith
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn := Real.exp_le_exp.mpr (hanti (le_rfl : (3 : ℝ) ∈ Ici 3) hn3 hn3)
  have hexp3 : Real.exp (g 3) = 19 / 27 := by
    dsimp [g]
    rw [show ((3 : ℝ) - 2) * Real.log (1 - 2 / 3) = Real.log (1 - 2 / 3) by ring,
      Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hexpn : Real.exp (g (n : ℝ)) =
      (5 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 4) * ((n : ℝ) - 2) ^ (n - 2) / (n : ℝ) ^ n := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hu : 0 < 1 - 2 / (n : ℝ) := by
      rw [show 1 - 2 / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) by field_simp [hn0]]
      exact div_pos (by linarith) (by linarith)
    have hv : 0 < ((5 * (n : ℝ) - 10) * (n : ℝ) + 4) / ((n : ℝ) * (n : ℝ)) := by
      rw [show ((5 * (n : ℝ) - 10) * (n : ℝ) + 4) / ((n : ℝ) * (n : ℝ)) =
          (5 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 4) / (n : ℝ) ^ 2 by ring]
      exact div_pos (hpoly_pos _ hn3) (sq_pos_of_pos (by linarith))
    have hcast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_two]
    dsimp [g]
    rw [hcast, ← Real.log_pow, Real.exp_add, Real.exp_log hv, Real.exp_log (pow_pos hu _)]
    rw [show (1 - 2 / (n : ℝ)) ^ (n - 2) = ((n : ℝ) - 2) ^ (n - 2) / (n : ℝ) ^ (n - 2) by
      rw [← div_pow]; congr 1; field_simp [hn0]]
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
    rw [hpow, ← hcast]; ring
  linarith

/-! ### Finite interior table (`6 ≤ n ≤ 15`, `3 ≤ d ≤ n - 3`) -/

private noncomputable def unitRatio {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) : unitInterval :=
  ⟨(d : ℝ) / (n : ℝ),
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg n)⟩⟩

private lemma alphaDag_nat_eq_sum_div {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    alphaDag (d : ℤ) n =
      ((∑ k ∈ Finset.Icc (d + 1) n, n.choose k * d ^ k * (n - d) ^ (n - k) : ℕ) : ℝ) /
        (n : ℝ) ^ n := by
  let p := unitRatio hn hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htail := sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (n := n) (m := d + 1) p
  have h1 : (((d + 1 : ℕ) : ℝ)) = ((d : ℤ) : ℝ) + 1 := by push_cast; ring
  have h2 : (n : ℝ) - (((d + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) - ((d : ℤ) : ℝ) := by push_cast; ring
  have hp : (p : ℝ) = ((d : ℤ) : ℝ) / (n : ℝ) := by dsimp [p, unitRatio]; push_cast; rfl
  have hp' : (p : ℝ) = (d : ℝ) / (n : ℝ) := rfl
  rw [alphaDag_def, ← h2, ← h1, ← hp, ← htail]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
  have h1d : 1 - (d : ℝ) / (n : ℝ) = ((n - d : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hd]; field_simp [hn_pos.ne']
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hp', h1d, div_pow, div_pow, hpow]
  field_simp [hn_pos.ne']

private lemma one_fourth_le_alphaDag_of_nat_check {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hchk : n ^ n ≤ 4 * ∑ k ∈ Finset.Icc (d + 1) n, n.choose k * d ^ k * (n - d) ^ (n - k)) :
    1 / 4 ≤ alphaDag (d : ℤ) n := by
  rw [alphaDag_nat_eq_sum_div hn hd, le_div_iff₀ (by positivity)]
  have hchkR : (n : ℝ) ^ n ≤
      4 * ((∑ k ∈ Finset.Icc (d + 1) n, n.choose k * d ^ k * (n - d) ^ (n - k) : ℕ) : ℝ) := by
    exact_mod_cast hchk
  linarith

private def fastDescFac (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastDescFac n k * (n - k)

private lemma fastDescFac_eq_factorial_mul_choose (n k : ℕ) :
    fastDescFac n k = Nat.factorial k * n.choose k := by
  induction k with
  | zero => simp [fastDescFac]
  | succ k ih =>
    rw [fastDescFac, ih, mul_assoc, ← Nat.choose_succ_right_eq, Nat.factorial_succ]
    ring

private def fastChoose (n k : ℕ) : ℕ :=
  fastDescFac n k / Nat.factorial k

private lemma fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  rw [fastChoose, fastDescFac_eq_factorial_mul_choose, Nat.mul_div_right _ (Nat.factorial_pos k)]

private def sumIccNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | a, 0 => f a
  | a, m + 1 => f a + sumIccNat f (a + 1) m

private lemma sum_Icc_eq_sumIccNat (f : ℕ → ℕ) (a m : ℕ) :
    ∑ k ∈ Finset.Icc a (a + m), f k = sumIccNat f a m := by
  induction m generalizing a with
  | zero => simp [sumIccNat]
  | succ m ih =>
    have hle : a ≤ a + (m + 1) := by omega
    rw [← Finset.insert_Icc_succ_left_eq_Icc hle,
      show Order.succ a = a + 1 from rfl,
      Finset.sum_insert (by simp : a ∉ Finset.Icc (a + 1) (a + (m + 1))),
      show a + (m + 1) = (a + 1) + m by omega, ih (a + 1), sumIccNat]

private def smallTailOk (n d : ℕ) : Bool :=
  decide (n ^ n ≤ 4 * sumIccNat (fun k ↦ fastChoose n k * d ^ k * (n - d) ^ (n - k))
    (d + 1) (n - (d + 1)))

private def checkRow (n : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => smallTailOk n (3 + m) && checkRow n m

private def checkSmallGrid : ℕ → Bool
  | 0 => true
  | r + 1 => checkRow (6 + r) (r + 1) && checkSmallGrid r

private lemma checkSmallGrid_ok : checkSmallGrid 10 = true := by decide

private lemma checkRow_sound {n M d : ℕ} (h : checkRow n M = true) (hd3 : 3 ≤ d)
    (hdM : d < 3 + M) (hdn : d + 1 ≤ n) :
    n ^ n ≤ 4 * ∑ k ∈ Finset.Icc (d + 1) n, n.choose k * d ^ k * (n - d) ^ (n - k) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [checkRow, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : d ≤ 3 + m) with rfl | hlt
    · have hs := of_decide_eq_true h.1
      have hsum :
          sumIccNat (fun k ↦ fastChoose n k * (3 + m) ^ k * (n - (3 + m)) ^ (n - k))
            (3 + m + 1) (n - (3 + m + 1)) =
          ∑ k ∈ Finset.Icc (3 + m + 1) n,
            n.choose k * (3 + m) ^ k * (n - (3 + m)) ^ (n - k) := by
        rw [← sum_Icc_eq_sumIccNat, show 3 + m + 1 + (n - (3 + m + 1)) = n by omega]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fastChoose_eq_choose]
      rwa [← hsum]
    · exact ih h.2 hlt

private lemma checkSmallGrid_sound {R n d : ℕ} (h : checkSmallGrid R = true)
    (hn6 : 6 ≤ n) (hnR : n < 6 + R) (hd3 : 3 ≤ d) (hdn : d ≤ n - 3) :
    n ^ n ≤ 4 * ∑ k ∈ Finset.Icc (d + 1) n, n.choose k * d ^ k * (n - d) ^ (n - k) := by
  induction R with
  | zero => omega
  | succ r ih =>
    rw [checkSmallGrid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : n ≤ 6 + r) with rfl | hlt
    · exact checkRow_sound h.1 hd3 (by omega) (by omega)
    · exact ih h.2 hlt

/-- Lower bound on the finite interior table (`6 ≤ n ≤ 15`, `3 ≤ d ≤ n - 3`). -/
theorem one_fourth_le_alphaDag_small {n d : ℕ} (hn6 : 6 ≤ n) (hn15 : n ≤ 15) (hd3 : 3 ≤ d)
    (hdn : d ≤ n - 3) :
    1 / 4 ≤ alphaDag (d : ℤ) n :=
  one_fourth_le_alphaDag_of_nat_check (by omega) (by omega)
    (checkSmallGrid_sound checkSmallGrid_ok hn6 (by omega) hd3 hdn)

/-! ### Asymptotic interior (`n ≥ 16`, `3 ≤ d ≤ n - 3`) -/

private noncomputable def binomPoint (n d : ℕ) : ℝ :=
  (n.choose d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ d * (1 - (d : ℝ) / (n : ℝ)) ^ (n - d)

private lemma alphaDag_eq_binomial_tail_sub {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    alphaDag (d : ℤ) n = Bin(n, unitRatio hn hd).real (Ici d) - binomPoint n d := by
  let p := unitRatio hn hd
  have htail_d : Bin(n, p).real (Ici d) =
      ∑ k ∈ Finset.Icc d n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    change Bin(n, p).real {k | d ≤ k} = _
    rw [binomial_tail_eq_regularizedIncompleteBeta p,
      sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p]
  have htail_succ : alphaDag (d : ℤ) n =
      ∑ k ∈ Finset.Icc (d + 1) n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    have h1 : (((d + 1 : ℕ) : ℝ)) = ((d : ℤ) : ℝ) + 1 := by push_cast; ring
    have h2 : (n : ℝ) - (((d + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) - ((d : ℤ) : ℝ) := by push_cast; ring
    have hp : (p : ℝ) = ((d : ℤ) : ℝ) / (n : ℝ) := by dsimp [p, unitRatio]; push_cast; rfl
    rw [alphaDag_def, ← h2, ← h1, ← hp,
      ← sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (n := n) (m := d + 1) p]
  have hins : Finset.Icc d n = insert d (Finset.Icc (d + 1) n) :=
    (Finset.insert_Icc_succ_left_eq_Icc hd).symm
  have hnotmem : d ∉ Finset.Icc (d + 1) n := by simp
  rw [htail_d, hins, Finset.sum_insert hnotmem, ← htail_succ]
  have hpt : (n.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (n - d) = binomPoint n d := rfl
  linarith

private lemma binomPoint_symm {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    binomPoint n (n - d) = binomPoint n d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : ((n - d : ℕ) : ℝ) / (n : ℝ) = 1 - (d : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hd]; field_simp [hn_pos.ne']
  dsimp [binomPoint]
  rw [Nat.choose_symm hd, h1, Nat.sub_sub_self hd]
  ring

private lemma one_add_inv_pow_mono_step {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbase_pos : 0 < (1 + 1 / (m : ℝ)) ^ (m + 1) := by positivity
  have hbern := one_add_mul_le_pow (a := -(1 / ((m : ℝ) + 1) ^ 2)) (by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith) (m + 1)
  have h1 : 1 + -(1 / ((m : ℝ) + 1) ^ 2) =
      (1 + 1 / ((m + 1 : ℕ) : ℝ)) / (1 + 1 / (m : ℝ)) := by
    push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have h2 : 1 + ((m + 1 : ℕ) : ℝ) * -(1 / ((m : ℝ) + 1) ^ 2) = (1 + 1 / (m : ℝ))⁻¹ := by
    push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  rw [h1, h2, div_pow] at hbern
  have hmul := mul_le_mul_of_nonneg_right hbern hbase_pos.le
  rw [div_mul_cancel₀ _ hbase_pos.ne', pow_succ',
    inv_mul_cancel_left₀ (by positivity : 1 + 1 / (m : ℝ) ≠ 0)] at hmul
  exact hmul

private lemma one_add_inv_pow_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 + 1 / (a : ℝ)) ^ a ≤ (1 + 1 / (b : ℝ)) ^ b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (one_add_inv_pow_mono_step (ha.trans hm))

private lemma binomPoint_succ_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    binomPoint (n + 1) d ≤ binomPoint n d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
  have hnd1_pos : (0 : ℝ) < ((n + 1 - d : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n + 1 - d)
  have hchoose : (n + 1).choose d * (n + 1 - d) = (n + 1) * n.choose d := by
    rw [← Nat.choose_symm (by omega : d ≤ n + 1),
      show n + 1 - d = (n - d) + 1 by omega,
      ← Nat.add_one_mul_choose_eq n (n - d), Nat.choose_symm hdn.le]
  have hchooseR : ((n + 1).choose d : ℝ) =
      ((n + 1 : ℝ) / ((n + 1 - d : ℕ) : ℝ)) * (n.choose d : ℝ) := by
    rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hnd1_pos.ne']
    exact_mod_cast hchoose.symm
  have h1 : binomPoint (n + 1) d =
      (n.choose d : ℝ) * (d : ℝ) ^ d * ((n + 1 - d : ℕ) : ℝ) ^ (n - d) / (n + 1 : ℝ) ^ n := by
    dsimp [binomPoint]
    have h1sub : 1 - (d : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ((n + 1 - d : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : d ≤ n + 1)]; push_cast; field_simp [hn1_pos.ne']
    rw [hchooseR, div_pow, h1sub, div_pow, Nat.cast_add, Nat.cast_one]
    have hpow1 : ((n + 1 - d : ℕ) : ℝ) ^ (n + 1 - d) =
        ((n + 1 - d : ℕ) : ℝ) ^ (n - d) * ((n + 1 - d : ℕ) : ℝ) := by
      rw [show n + 1 - d = (n - d) + 1 by omega, pow_succ]
    have hpow2 : (n + 1 : ℝ) ^ (n + 1) = (n + 1 : ℝ) ^ n * (n + 1 : ℝ) := pow_succ _ n
    have hpow3 : (n + 1 : ℝ) ^ (n + 1) = (n + 1 : ℝ) ^ d * (n + 1 : ℝ) ^ (n + 1 - d) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ n + 1)]
    rw [hpow1]
    field_simp [hn1_pos.ne', hnd1_pos.ne']
    rw [mul_assoc _ ((n + 1 : ℝ) ^ d) _, ← hpow3, hpow2]; ring
  have h2 : binomPoint n d =
      (n.choose d : ℝ) * (d : ℝ) ^ d * ((n - d : ℕ) : ℝ) ^ (n - d) / (n : ℝ) ^ n := by
    dsimp [binomPoint]
    rw [div_pow, show 1 - (d : ℝ) / (n : ℝ) = ((n - d : ℕ) : ℝ) / (n : ℝ) by
      rw [Nat.cast_sub hdn.le]; field_simp [hn_pos.ne'], div_pow]
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ d * (n : ℝ) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le hdn.le]
    field_simp [hn_pos.ne']; rw [hpow]; ring
  have hmono := one_add_inv_pow_mono (by omega : 1 ≤ n - d) (by omega : n - d ≤ n)
  have hL : (1 + 1 / ((n - d : ℕ) : ℝ)) ^ (n - d) =
      ((n + 1 - d : ℕ) : ℝ) ^ (n - d) / ((n - d : ℕ) : ℝ) ^ (n - d) := by
    rw [← div_pow]; congr 1
    have hnd_succ : ((n + 1 - d : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n + 1 - d = n - d + 1)
    rw [hnd_succ]; field_simp [hnd_pos.ne']
  have hR : (1 + 1 / (n : ℝ)) ^ n = (n + 1 : ℝ) ^ n / (n : ℝ) ^ n := by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']
  rw [hL, hR] at hmono
  have hratio : ((n + 1 - d : ℕ) : ℝ) ^ (n - d) / (n + 1 : ℝ) ^ n ≤
      ((n - d : ℕ) : ℝ) ^ (n - d) / (n : ℝ) ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmono' := (div_le_div_iff₀ (by positivity) (by positivity)).1 hmono
    linarith
  rw [h1, h2]
  have hcoef : 0 ≤ (n.choose d : ℝ) * (d : ℝ) ^ d := by positivity
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hratio hcoef

private lemma binomPoint_antitone_left {d a b : ℕ} (hd : 1 ≤ d) (hda : d < a) (hab : a ≤ b) :
    binomPoint b d ≤ binomPoint a d := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact (binomPoint_succ_le hd (hda.trans_le hm)).trans ih

private def check16 : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let d := 3 + m
    decide (4 * (d ^ d * (16 - d) ^ (16 - d) * fastChoose 16 d) < 16 ^ 16) && check16 m

private lemma check16_ok : check16 6 = true := by decide

private lemma binomPoint_16_check {M d : ℕ} (h : check16 M = true) (hd3 : 3 ≤ d)
    (hdM : d < 3 + M) :
    4 * (d ^ d * (16 - d) ^ (16 - d) * Nat.choose 16 d) < 16 ^ 16 := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [check16, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : d ≤ 3 + m) with rfl | hlt
    · have hs := of_decide_eq_true h.1
      rwa [fastChoose_eq_choose] at hs
    · exact ih h.2 hlt

private lemma binomPoint_16_lt_one_fourth {d : ℕ} (hd3 : 3 ≤ d) (hd8 : d ≤ 8) :
    binomPoint 16 d < 1 / 4 := by
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ 16 := by positivity
  have hval : binomPoint 16 d =
      ((d ^ d * (16 - d) ^ (16 - d) * Nat.choose 16 d : ℕ) : ℝ) / (16 : ℝ) ^ 16 := by
    dsimp [binomPoint]
    have h1 : 1 - (d : ℝ) / 16 = ((16 - d : ℕ) : ℝ) / 16 := by
      rw [Nat.cast_sub (by omega : d ≤ 16), Nat.cast_ofNat]; field_simp
    simp only [Nat.cast_mul, Nat.cast_pow] at *
    rw [h1, div_pow, div_pow]
    have hpow : (16 : ℝ) ^ 16 = (16 : ℝ) ^ d * (16 : ℝ) ^ (16 - d) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ 16)]
    rw [hpow]; ring
  have hchk := binomPoint_16_check check16_ok hd3 (by omega)
  have hchkR : (4 : ℝ) * ((d ^ d * (16 - d) ^ (16 - d) * Nat.choose 16 d : ℕ) : ℝ) <
      (16 : ℝ) ^ 16 := by
    exact_mod_cast hchk
  rw [hval, div_lt_iff₀ h16_pos]; linarith

private lemma binomPoint_lt_one_fourth {n d : ℕ} (hn : 16 ≤ n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 3) :
    binomPoint n d < 1 / 4 := by
  by_cases hd8 : d ≤ 8
  · exact (binomPoint_antitone_left (by omega) (by omega : d < 16) hn).trans_lt
      (binomPoint_16_lt_one_fourth hd3 hd8)
  · by_cases hd13 : d ≤ 13
    · refine (binomPoint_antitone_left (by omega) (by omega : d < 16) hn).trans_lt ?_
      rw [← binomPoint_symm (n := 16) (by omega) (by omega)]
      exact binomPoint_16_lt_one_fourth (by omega) (by omega)
    · have hd_ge14 : 14 ≤ d := by omega
      have h1 : binomPoint n d ≤ binomPoint (d + 3) d :=
        binomPoint_antitone_left (by omega) (by omega) (by omega)
      have h2 : binomPoint (d + 3) d = binomPoint (d + 3) 3 := by
        simpa [Nat.add_sub_cancel_left] using
          binomPoint_symm (n := d + 3) (d := 3) (by omega) (by omega)
      have h3 : binomPoint (d + 3) 3 ≤ binomPoint 16 3 :=
        binomPoint_antitone_left (by omega) (by omega) (by omega)
      exact ((h1.trans_eq h2).trans h3).trans_lt (binomPoint_16_lt_one_fourth le_rfl (by omega))

/-- Lower bound on the asymptotic interior (`n ≥ 16`, `3 ≤ d ≤ n - 3`). -/
theorem one_fourth_le_alphaDag_large {n d : ℕ} (hn : 16 ≤ n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 3) :
    1 / 4 ≤ alphaDag (d : ℤ) n := by
  have hdecomp := alphaDag_eq_binomial_tail_sub (n := n) (d := d) (by omega) (by omega)
  have hmed : 1 / 2 < Bin(n, unitRatio (n := n) (d := d) (by omega) (by omega)).real (Ici d) :=
    one_half_lt_binomial_real_Ici_of_eq_div (by omega) (by omega) rfl
  have hpt := binomPoint_lt_one_fourth hn hd3 hdn
  linarith

/-! ### Main lower bounds on `\alpha^\dagger` and `\alpha^*` -/

/-- **Six-region lower bound on `\alpha^\dagger`**: for every `n : ℕ` and `d : ℤ` with
`1 ≤ d ≤ n - 1`, `1 / 4 ≤ alphaDag d n`. -/
theorem one_fourth_le_alphaDag {n : ℕ} {d : ℤ} (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    1 / 4 ≤ alphaDag d n := by
  have hd_nat : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  set m : ℕ := d.toNat
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n - 1 := by omega
  have hn2 : 2 ≤ n := by omega
  by_cases hm_eq1 : m = 1
  · have hcast : d = 1 := by omega
    rw [hcast]; exact one_fourth_le_alphaDag_one hn2
  · by_cases hm_top : m = n - 1
    · have hcast : d = (n : ℤ) - 1 := by omega
      rw [hcast]; exact one_fourth_le_alphaDag_sub_one hn2
    · by_cases hm_eq2 : m = 2
      · have hcast : d = 2 := by omega
        rw [hcast]; exact one_fourth_le_alphaDag_two (by omega)
      · by_cases hm_sub2 : m = n - 2
        · have hcast : d = (n : ℤ) - 2 := by omega
          rw [hcast]; exact one_fourth_le_alphaDag_sub_two (by omega)
        · have hm3 : 3 ≤ m := by omega
          have hmn3 : m ≤ n - 3 := by omega
          have hn6 : 6 ≤ n := by omega
          rw [hd_nat]
          by_cases hn15 : n ≤ 15
          · exact one_fourth_le_alphaDag_small hn6 hn15 hm3 hmn3
          · exact one_fourth_le_alphaDag_large (by omega) hm3 hmn3

/-- **Sample-level lower bound on `\alpha^*`**: for every `2 ≤ k ≤ n`,
`1 / 4 ≤ alphaStar k n`. -/
theorem one_fourth_le_alphaStar {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    1 / 4 ≤ alphaStar k n := by
  rw [alphaStar_eq_alphaDag]
  exact one_fourth_le_alphaDag (by omega) (by omega)

end Papers.arxiv_2212_12558
