module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13256.Defs
public import Papers.arxiv_2211_13256.FaaDiBruno
public import Papers.arxiv_2211_13256.BellIdentitiesPart2

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Implicit Expansion Kernels (Section 2.2, Cases 1–6)

This module formalizes Section 2.2 ("Formulas without explicit expression for `g`", Cases 1–6,
`eq:app14`–`eq:app19`, `gPowers.tex:255-305`) of Andrej Liptaj, *Approximation by Power Series of
Functions* (`arXiv:2211.13256v1`) under standard Lean axioms.

For each inverse kernel `g⁻¹`, we establish smoothness (two-sided at `0` for Cases 1–5 and
left-sided on `Set.Iic 0` for Case 6), removable-singularity limits at `0` (Cases 3, 4, 6),
exact higher-order derivative formulas at `0`, local invertibility near `0`, and—for Cases 1–2—
explicit derivative-matching and Bell-polynomial partial-sum formulas. All declarations live in
`namespace Papers.«arxiv-2211.13256»`.
-/

namespace Papers.arxiv_2211_13256

open scoped Topology ENNReal

/-! ### Shared calculus and power-series helpers -/

private lemma iteratedDeriv_zero_fun (n : ℕ) :
    iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih]; ext x; simp

private lemma iteratedDeriv_const_of_pos (c : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    iteratedDeriv j (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) by ext y; simp,
    iteratedDeriv_zero_fun]

private lemma iteratedDeriv_exp_zero (n : ℕ) : iteratedDeriv n Real.exp 0 = 1 := by
  have h : ∀ m, iteratedDeriv m Real.exp = Real.exp := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [h, Real.exp_zero]

private lemma iteratedDeriv_mul_exp_zero (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ x * Real.exp x) 0 = (n : ℝ) := by
  have h : ∀ m, iteratedDeriv m (fun x : ℝ ↦ x * Real.exp x) =
      fun x : ℝ ↦ (x + (m : ℝ)) * Real.exp x := by
    intro m; induction m with
    | zero => ext x; simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]; ext x
      have h1 : HasDerivAt (fun t : ℝ ↦ t + (m : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).add_const (m : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t + (m : ℝ)) * Real.exp t)
          (1 * Real.exp x + (x + (m : ℝ)) * Real.exp x) x :=
        h1.mul (Real.hasDerivAt_exp x)
      rw [h2.deriv]; push_cast; ring
  rw [h]; simp

private lemma iteratedDeriv_id_zero (j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ x) 0 = if j = 1 then (1 : ℝ) else 0 := by
  match j with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) by ext x; simp,
      iteratedDeriv_const_of_pos 1 (Nat.succ_pos k)]
    simp

private lemma iteratedDeriv_sq_zero (j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ x ^ 2) 0 = if j = 2 then (2 : ℝ) else 0 := by
  have hdsq : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp
  match j with
  | 0 => simp
  | 1 => rw [iteratedDeriv_one, hdsq]; norm_num
  | 2 => rw [iteratedDeriv_succ', hdsq, iteratedDeriv_const_mul_field, iteratedDeriv_id_zero]; simp
  | k + 3 =>
    rw [iteratedDeriv_succ', hdsq, iteratedDeriv_const_mul_field, iteratedDeriv_id_zero]; simp

private lemma exists_local_inverse_of_inv {N : ℕ} (hN : 1 ≤ N) {gInv : ℝ → ℝ}
    (hgInv : ContDiffAt ℝ (⊤ : ℕ∞) gInv 0) (hgInv0 : gInv 0 = 0)
    (hgInv1 : iteratedDeriv 1 gInv 0 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, gInv (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (gInv y) = y) := by
  have hd : deriv gInv 0 ≠ 0 := by rwa [← iteratedDeriv_one]
  obtain ⟨g, hg, hg0, hleft, hright⟩ :=
    exists_local_inverse_of_deriv_ne_zero hN (hgInv.of_le (by simp)) hgInv0 hd
  exact ⟨g, hg, hg0, hright, hleft⟩

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_exp_tail3 (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ (j + 3) / ((j + 3).factorial : ℝ))
      (Real.exp x - (1 + x + x ^ 2 / 2)) := by
  have h := (hasSum_nat_add_iff' 3).mpr (hasSum_exp_real x)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma enorm_lt_two_of_abs_lt {x : ℝ} (hx : |x| < 2) : ‖x‖ₑ < 2 := by
  rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hx

private lemma ofScalarsSum_zero_of_c0 {c : ℕ → ℝ} (hc0 : c 0 = 0) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ) c 0 = 0 := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq, tsum_eq_single 0]
  · simp [hc0]
  · intro n hn; simp [zero_pow hn]

/-! ### Case 1 (`eq:app14`, `gPowers.tex:262-266`) -/

public section

/-- Section 2.2 Case 1 vanishes at `0`. -/
theorem g14Inv_zero (w : ℝ) : g14Inv w 0 = 0 := by simp

/-- Section 2.2 Case 1 is smooth at `0`. -/
theorem contDiffAt_g14Inv (w : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g14Inv w) 0 := by
  rw [show g14Inv w = fun x : ℝ ↦ (w - 1 + Real.exp x) * x from funext (g14Inv_apply w)]
  exact (contDiffAt_const.add (Real.contDiff_exp.contDiffAt.of_le le_top)).mul contDiffAt_id

/-- Higher derivatives at `0` for Section 2.2 Case 1 (`eq:app14`). -/
theorem iteratedDeriv_g14Inv (w : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g14Inv w) 0 = if j = 1 then w else (j : ℝ) := by
  have heq : g14Inv w = fun x : ℝ ↦ (w - 1) * x + x * Real.exp x := by
    ext x; simp only [g14Inv_apply]; ring
  have h1 : ContDiffAt ℝ j (fun x : ℝ ↦ (w - 1) * x) 0 := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ j (fun x : ℝ ↦ x * Real.exp x) 0 :=
    contDiffAt_id.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  rw [heq, iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_id_zero,
    iteratedDeriv_mul_exp_zero]
  split_ifs with h
  · subst h; norm_num
  · ring

/-- Existence of a `C^N` local inverse for Section 2.2 Case 1 when `w ≠ 0`. -/
theorem exists_local_inverse_g14Inv {w : ℝ} (hw : w ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g14Inv w (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (g14Inv w y) = y) := by
  refine exists_local_inverse_of_inv hN (contDiffAt_g14Inv w) (g14Inv_zero w) ?_
  rw [iteratedDeriv_g14Inv w le_rfl]; simpa using hw

/-- Derivative matching up to order `N` for Section 2.2 Case 1. -/
theorem matchesDerivsUpTo_case1 (w : ℝ) {N : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0) (hg0 : g 0 = 0)
    (hcomp : ∀ᶠ x in 𝓝 0, g14Inv w (g x) = x) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g (g14Inv w) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf hg ((contDiffAt_g14Inv w).of_le (by simp))
    hg0 (g14Inv_zero w) hcomp

/-- Explicit Bell-polynomial partial sum for Section 2.2 Case 1 (`eq:app14`). -/
theorem gSeriesPartialSum_case1 (w : ℝ) (f g : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g (g14Inv w) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              ((n.choose k : ℝ) * ∑ r ∈ Finset.range (k + 1),
                (k.choose r : ℝ) * ((k - r : ℕ) : ℝ) ^ (n - k) * (w - 1) ^ r)) *
          (g x) ^ n := by
  rw [gSeriesPartialSum_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (fun m hm _ ↦ iteratedDeriv_g14Inv w hm),
    bell_case1 w (Finset.mem_Icc.mp hk).2]

/-! ### Case 2 (`eq:app15`, `gPowers.tex:268-276`) -/

/-- Section 2.2 Case 2 vanishes at `0`. -/
theorem g15Inv_zero : g15Inv 0 = 0 := by simp

/-- Section 2.2 Case 2 is smooth at `0`. -/
theorem contDiffAt_g15Inv : ContDiffAt ℝ (⊤ : ℕ∞) g15Inv 0 := by
  rw [show g15Inv = fun x : ℝ ↦ Real.exp x * (x - 2) - x + 2 from funext g15Inv_apply]
  exact (((Real.contDiff_exp.contDiffAt.of_le le_top).mul
    (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_id).add contDiffAt_const

/-- Higher derivatives at `0` for Section 2.2 Case 2 (`eq:app15`). -/
theorem iteratedDeriv_g15Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g15Inv 0 = if j = 1 then (-2 : ℝ) else (j : ℝ) - 2 := by
  have heq : g15Inv = fun x : ℝ ↦
      (x * Real.exp x + (-2 : ℝ) * Real.exp x) + ((-1 : ℝ) * x + (2 : ℝ)) := by
    ext x; simp only [g15Inv_apply]; ring
  have h1 : ContDiffAt ℝ j (fun x : ℝ ↦ x * Real.exp x) 0 :=
    contDiffAt_id.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  have h2 : ContDiffAt ℝ j (fun x : ℝ ↦ (-2 : ℝ) * Real.exp x) 0 :=
    contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  have h3 : ContDiffAt ℝ j (fun x : ℝ ↦ (-1 : ℝ) * x) 0 := contDiffAt_const.mul contDiffAt_id
  have h4 : ContDiffAt ℝ j (fun _ : ℝ ↦ (2 : ℝ)) 0 := contDiffAt_const
  rw [heq, iteratedDeriv_fun_add (h1.add h2) (h3.add h4), iteratedDeriv_fun_add h1 h2,
    iteratedDeriv_fun_add h3 h4, iteratedDeriv_mul_exp_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_zero, iteratedDeriv_const_mul_field, iteratedDeriv_id_zero,
    iteratedDeriv_const_of_pos 2 hj]
  split_ifs with h
  · subst h; norm_num
  · ring

/-- Existence of a `C^N` local inverse for Section 2.2 Case 2. -/
theorem exists_local_inverse_g15Inv {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g15Inv (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (g15Inv y) = y) := by
  refine exists_local_inverse_of_inv hN contDiffAt_g15Inv g15Inv_zero ?_
  rw [iteratedDeriv_g15Inv le_rfl]; norm_num

/-- Derivative matching up to order `N` for Section 2.2 Case 2. -/
theorem matchesDerivsUpTo_case2 {N : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0) (hg0 : g 0 = 0)
    (hcomp : ∀ᶠ x in 𝓝 0, g15Inv (g x) = x) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g g15Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf hg (contDiffAt_g15Inv.of_le (by simp))
    hg0 g15Inv_zero hcomp

/-- Explicit Bell-polynomial partial sum for Section 2.2 Case 2 (`eq:app15`). -/
theorem gSeriesPartialSum_case2 (f g : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g g15Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              ∑ r ∈ Finset.range (n + 1),
                (r.factorial : ℝ) * (n.choose r : ℝ) * (k.choose r : ℝ) *
                  (-2 : ℝ) ^ (k - r) * (Nat.stirlingSecond (n - r) k : ℝ)) *
          (g x) ^ n := by
  rw [gSeriesPartialSum_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (fun m hm _ ↦ iteratedDeriv_g15Inv hm), bell_case2]

end

/-! ### Case 3 (`eq:app16`, `gPowers.tex:278-282`) -/

private noncomputable def c16 (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 : ℝ) / ((n + 2).factorial : ℝ)

private lemma radius_c16_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c16).radius := by
  refine zero_lt_one.trans_le (FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_)
  change ‖FormalMultilinearSeries.ofScalars ℝ c16 n‖ * (1 : ℝ) ^ n ≤ 1
  rw [FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one]
  by_cases hn : n = 0
  · simp [c16, hn]
  · simp only [c16, hn, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n + 2).factorial : ℝ))]
    have hfac : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + 2))
    exact div_le_one_of_le₀ hfac (by positivity)

private lemma g16Inv_eq_ofScalarsSum :
    g16Inv = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c16 := by
  ext x
  by_cases hx : x = 0
  · subst hx; rw [g16Inv_zero, ofScalarsSum_zero_of_c0 (by simp [c16])]
  · rw [FormalMultilinearSeries.ofScalars_sum_eq, g16Inv_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    have hdiv : HasSum (fun j : ℕ ↦ x ^ (j + 1) / ((j + 3).factorial : ℝ))
        ((2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2)) := by
      have h := (hasSum_exp_tail3 x).div_const (x ^ 2)
      rw [show (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2 =
          (2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2) by field_simp [hx]; ring] at h
      refine h.congr_fun fun j ↦ ?_
      rw [show x ^ (j + 3) = x ^ (j + 1) * x ^ 2 by rw [← pow_add]]
      field_simp [hx]
    have hfull : HasSum (fun n : ℕ ↦ c16 n • x ^ n)
        ((2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, c16, ↓reduceIte, zero_smul, sub_zero]
      exact hdiv.congr_fun fun j ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    exact hfull.tsum_eq.symm

public section

/-- Section 2.2 Case 3 is smooth at `0`. -/
theorem contDiffAt_g16Inv : ContDiffAt ℝ (⊤ : ℕ∞) g16Inv 0 := by
  rw [g16Inv_eq_ofScalarsSum]
  exact ((FormalMultilinearSeries.ofScalars ℝ c16).hasFPowerSeriesOnBall
    radius_c16_pos).hasFPowerSeriesAt.analyticAt.contDiffAt

/-- Removable-singularity limit at `0` for Section 2.2 Case 3 (`eq:app16`). -/
theorem tendsto_g16Inv_zero :
    Filter.Tendsto (fun x : ℝ ↦ (2 * Real.exp x - x ^ 2 - 2 * x - 2) / (2 * x ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Filter.Tendsto g16Inv (𝓝[≠] 0) (𝓝 (g16Inv 0)) :=
    contDiffAt_g16Inv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [g16Inv_zero] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [g16Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]

/-- Higher derivatives at `0` for Section 2.2 Case 3 (`eq:app16`). -/
theorem iteratedDeriv_g16Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g16Inv 0 = (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
  rw [g16Inv_eq_ofScalarsSum,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c16 radius_c16_pos j]
  simp only [c16, show j ≠ 0 by omega, ↓reduceIte]
  rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((j : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2, h3]; ring

/-- Existence of a `C^N` local inverse for Section 2.2 Case 3. -/
theorem exists_local_inverse_g16Inv {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g16Inv (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (g16Inv y) = y) := by
  refine exists_local_inverse_of_inv hN contDiffAt_g16Inv g16Inv_zero ?_
  rw [iteratedDeriv_g16Inv le_rfl]; norm_num

end

/-! ### Case 4 (`eq:app17`, `gPowers.tex:284-288`) -/

private noncomputable def c17 (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n + 1 : ℕ) : ℝ) / ((n + 3).factorial : ℝ)

private lemma radius_c17_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c17).radius := by
  refine zero_lt_one.trans_le (FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_)
  change ‖FormalMultilinearSeries.ofScalars ℝ c17 n‖ * (1 : ℝ) ^ n ≤ 1
  rw [FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one]
  by_cases hn : n = 0
  · simp [c17, hn]
  · simp only [c17, hn, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 3).factorial : ℝ))]
    have hfac : ((n + 1 : ℕ) : ℝ) ≤ ((n + 3).factorial : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + 3).trans (Nat.self_le_factorial (n + 3))
    exact div_le_one_of_le₀ hfac (by positivity)

private lemma g17Inv_eq_ofScalarsSum :
    g17Inv = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c17 := by
  ext x
  by_cases hx : x = 0
  · subst hx; rw [g17Inv_zero, ofScalarsSum_zero_of_c0 (by simp [c17])]
  · rw [FormalMultilinearSeries.ofScalars_sum_eq, g17Inv_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    have hexp4 : HasSum (fun j : ℕ ↦ x ^ (j + 4) / ((j + 4).factorial : ℝ))
        (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        (hasSum_nat_add_iff' 4).mpr (hasSum_exp_real x)
    have hcomb : HasSum
        (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * x ^ (j + 4) / ((j + 4).factorial : ℝ))
        (x * (Real.exp x - (1 + x + x ^ 2 / 2)) -
          2 * (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))) := by
      refine (((hasSum_exp_tail3 x).mul_left x).sub (hexp4.mul_left 2)).congr_fun fun j ↦ ?_
      rw [Nat.factorial_succ (j + 3), ← mul_div_assoc,
        show x * x ^ (j + 3) = x ^ (j + 4) by rw [← pow_succ']]
      push_cast
      have hfac1 : ((j + 3).factorial : ℝ) ≠ 0 := by positivity
      have hfac2 : ((j : ℝ) + 4) ≠ 0 := by positivity
      field_simp [hfac1, hfac2]; ring
    have hdiv : HasSum (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * x ^ (j + 1) / ((j + 4).factorial : ℝ))
        ((6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3)) := by
      have h := hcomb.div_const (x ^ 3)
      rw [show (x * (Real.exp x - (1 + x + x ^ 2 / 2)) -
          2 * (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))) / x ^ 3 =
          (6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3) by
        field_simp [hx]; ring] at h
      refine h.congr_fun fun j ↦ ?_
      rw [show x ^ (j + 4) = x ^ (j + 1) * x ^ 3 by rw [← pow_add]]
      field_simp [hx]
    have hfull : HasSum (fun n : ℕ ↦ c17 n • x ^ n)
        ((6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, c17, ↓reduceIte, zero_smul, sub_zero]
      refine hdiv.congr_fun fun j ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul,
        show j + 1 + 1 = j + 2 by omega, show j + 1 + 3 = j + 4 by omega]
      ring
    exact hfull.tsum_eq.symm

public section

/-- Section 2.2 Case 4 is smooth at `0`. -/
theorem contDiffAt_g17Inv : ContDiffAt ℝ (⊤ : ℕ∞) g17Inv 0 := by
  rw [g17Inv_eq_ofScalarsSum]
  exact ((FormalMultilinearSeries.ofScalars ℝ c17).hasFPowerSeriesOnBall
    radius_c17_pos).hasFPowerSeriesAt.analyticAt.contDiffAt

/-- Removable-singularity limit at `0` for Section 2.2 Case 4 (`eq:app17`). -/
theorem tendsto_g17Inv_zero :
    Filter.Tendsto
      (fun x : ℝ ↦ (6 * x * Real.exp x - 12 * Real.exp x - x ^ 3 + 6 * x + 12) / (6 * x ^ 3))
      (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Filter.Tendsto g17Inv (𝓝[≠] 0) (𝓝 (g17Inv 0)) :=
    contDiffAt_g17Inv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [g17Inv_zero] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [g17Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]

/-- Higher derivatives at `0` for Section 2.2 Case 4 (`eq:app17`). -/
theorem iteratedDeriv_g17Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g17Inv 0 = (1 : ℝ) / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
  rw [g17Inv_eq_ofScalarsSum,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c17 radius_c17_pos j]
  simp only [c17, show j ≠ 0 by omega, ↓reduceIte]
  rw [Nat.factorial_succ (j + 2), Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((j : ℝ) + 2) ≠ 0 := by positivity
  have h4 : ((j : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]; ring

/-- Existence of a `C^N` local inverse for Section 2.2 Case 4. -/
theorem exists_local_inverse_g17Inv {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g17Inv (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (g17Inv y) = y) := by
  refine exists_local_inverse_of_inv hN contDiffAt_g17Inv g17Inv_zero ?_
  rw [iteratedDeriv_g17Inv le_rfl]; norm_num

/-! ### Case 5 (`eq:app18`, `gPowers.tex:290-297`) -/

/-- Section 2.2 Case 5 vanishes at `0`. -/
theorem g18Inv_zero (α a₁ a₂ : ℝ) : g18Inv α a₁ a₂ 0 = 0 := by simp

/-- Section 2.2 Case 5 is smooth at `0`. -/
theorem contDiffAt_g18Inv (α a₁ a₂ : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g18Inv α a₁ a₂) 0 := by
  rw [show g18Inv α a₁ a₂ =
      fun x : ℝ ↦ α + (α + a₁ - 1) * x + (1 / 2 : ℝ) * (α + a₂ - 2) * x ^ 2 +
        (x - α) * Real.exp x from funext (g18Inv_apply α a₁ a₂)]
  exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
    (contDiffAt_const.mul (contDiffAt_id.pow 2))).add
      ((contDiffAt_id.sub contDiffAt_const).mul (Real.contDiff_exp.contDiffAt.of_le le_top))

/-- Higher derivatives at `0` for Section 2.2 Case 5 (`eq:app18`). -/
theorem iteratedDeriv_g18Inv (α a₁ a₂ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g18Inv α a₁ a₂) 0 =
      if j = 1 then a₁ else if j = 2 then a₂ else (j : ℝ) - α := by
  have heq : g18Inv α a₁ a₂ = fun x : ℝ ↦
      ((α + (α + a₁ - 1) * x) + ((1 / 2 : ℝ) * (α + a₂ - 2)) * x ^ 2) +
        (x * Real.exp x + (-α) * Real.exp x) := by
    ext x; simp only [g18Inv_apply]; ring
  have h0 : ContDiffAt ℝ j (fun _ : ℝ ↦ α) 0 := contDiffAt_const
  have h1 : ContDiffAt ℝ j (fun x : ℝ ↦ (α + a₁ - 1) * x) 0 := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ j (fun x : ℝ ↦ ((1 / 2 : ℝ) * (α + a₂ - 2)) * x ^ 2) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow 2)
  have h3 : ContDiffAt ℝ j (fun x : ℝ ↦ x * Real.exp x) 0 :=
    contDiffAt_id.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  have h4 : ContDiffAt ℝ j (fun x : ℝ ↦ (-α) * Real.exp x) 0 :=
    contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  rw [heq, iteratedDeriv_fun_add ((h0.add h1).add h2) (h3.add h4),
    iteratedDeriv_fun_add (h0.add h1) h2, iteratedDeriv_fun_add h0 h1,
    iteratedDeriv_fun_add h3 h4, iteratedDeriv_const_of_pos α hj,
    iteratedDeriv_const_mul_field, iteratedDeriv_id_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_sq_zero, iteratedDeriv_mul_exp_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_zero]
  by_cases hj1 : j = 1
  · subst hj1; simp; ring
  · by_cases hj2 : j = 2
    · subst hj2; simp; ring
    · simp only [hj1, hj2, ↓reduceIte]; ring

/-- Existence of a `C^N` local inverse for Section 2.2 Case 5 when `a₁ ≠ 0`. -/
theorem exists_local_inverse_g18Inv (α : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ N g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, g18Inv α a₁ a₂ (g x) = x) ∧ (∀ᶠ y in 𝓝 0, g (g18Inv α a₁ a₂ y) = y) := by
  refine exists_local_inverse_of_inv hN (contDiffAt_g18Inv α a₁ a₂) (g18Inv_zero α a₁ a₂) ?_
  rw [iteratedDeriv_g18Inv α a₁ a₂ le_rfl]; simpa using ha₁

/-- Specialization of Section 2.2 Case 5 (`a₁ = 1 - α`, `a₂ = 2 - α`) recovers `A₁₀` (`eq:app10`,
`gPowers.tex:294-297`). -/
theorem g18Inv_eq_g10Inv (α x : ℝ) : g18Inv α (1 - α) (2 - α) x = g10Inv (1 - α) x := by
  simp only [g18Inv_apply, g10Inv_apply]; ring

end

/-! ### Case 6 (`eq:app19`, `gPowers.tex:299-304`) -/

private noncomputable def c19 (j : ℕ) : ℝ :=
  if j = 0 then 0
  else (-1 : ℝ) ^ j * (2 ^ (j + 1) * (j.factorial : ℝ) ^ 2) / ((2 * j + 2).factorial : ℝ)

private noncomputable def d19 (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (-1 : ℝ) ^ m * (2 ^ (m + 1) * ((m - 1).factorial : ℝ) ^ 2) / ((2 * m).factorial : ℝ)

private noncomputable def F19 : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) c19

private noncomputable def y19 : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) d19

private lemma F19_zero : F19 0 = 0 := ofScalarsSum_zero_of_c0 (by simp [c19])

private lemma two_pow_mul_sq_factorial_le (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (2 * m - 1) * ((m - 1).factorial) ^ 2 ≤ (2 * m).factorial := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    simp only [Nat.add_sub_cancel]
    have h1 : 2 ^ (2 * (m + 1) - 1) * (m.factorial) ^ 2 =
        4 * m ^ 2 * (2 ^ (2 * m - 1) * ((m - 1).factorial) ^ 2) := by
      have hm_eq : (m - 1) + 1 = m := by omega
      have hfac : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [← hm_eq, Nat.factorial_succ, hm_eq]
      have hpow : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
        rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; ring
      rw [hpow, hfac, mul_pow]; ring
    have h2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ (2 * m), mul_assoc]
    rw [h1, h2]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.mul_le_mul_right _ (by nlinarith))

private lemma norm_d19_mul_two_pow_le (m : ℕ) : ‖d19 m‖ * (2 : ℝ) ^ m ≤ 4 := by
  by_cases hm : m = 0
  · simp [d19, hm]
  · simp only [d19, hm, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m - 1).factorial : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m).factorial : ℝ))]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hbound : ((2 ^ (2 * m - 1) * ((m - 1).factorial) ^ 2 : ℕ) : ℝ) ≤
        ((2 * m).factorial : ℝ) := by
      exact_mod_cast two_pow_mul_sq_factorial_le m (Nat.pos_of_ne_zero hm)
    push_cast at hbound
    have hpow : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (2 * m - 1) := by
      rw [← pow_add, show m + 1 + m = (2 * m - 1) + 2 by omega, pow_add]; ring
    nlinarith

private lemma two_le_radius_d19 :
    (2 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ d19).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ 4 fun m ↦ ?_
  change ‖FormalMultilinearSeries.ofScalars ℝ d19 m‖ * (2 : ℝ) ^ m ≤ 4
  rw [FormalMultilinearSeries.ofScalars_norm]
  exact norm_d19_mul_two_pow_le m

private lemma d19_succ_eq_neg_two_mul_c19 {j : ℕ} (hj : 1 ≤ j) :
    d19 (j + 1) = -2 * c19 j := by
  simp only [d19, c19, Nat.succ_ne_zero, show j ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]; ring

private lemma two_le_radius_c19 :
    (2 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c19).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun j ↦ ?_
  change ‖FormalMultilinearSeries.ofScalars ℝ c19 j‖ * (2 : ℝ) ^ j ≤ 1
  rw [FormalMultilinearSeries.ofScalars_norm]
  by_cases hj : j = 0
  · simp [c19, hj]
  · have hd : ‖d19 (j + 1)‖ * (2 : ℝ) ^ (j + 1) ≤ 4 := norm_d19_mul_two_pow_le (j + 1)
    rw [show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j by rw [pow_succ]; ring] at hd
    have hc : ‖c19 j‖ = ‖d19 (j + 1)‖ / 2 := by
      rw [d19_succ_eq_neg_two_mul_c19 (Nat.pos_of_ne_zero hj), norm_mul,
        show ‖(-2 : ℝ)‖ = 2 by norm_num]; ring
    rw [hc]; linarith

private lemma radius_c19_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c19).radius :=
  (by positivity : (0 : ℝ≥0∞) < 2).trans_le two_le_radius_c19

private lemma hasFPowerSeriesOnBall_y19 :
    HasFPowerSeriesOnBall y19 (FormalMultilinearSeries.ofScalars ℝ d19) 0 2 :=
  ((FormalMultilinearSeries.ofScalars ℝ d19).hasFPowerSeriesOnBall
    ((by positivity : (0 : ℝ≥0∞) < 2).trans_le two_le_radius_d19)).mono
      (by positivity) two_le_radius_d19

private lemma hasFPowerSeriesOnBall_F19 :
    HasFPowerSeriesOnBall F19 (FormalMultilinearSeries.ofScalars ℝ c19) 0 2 :=
  ((FormalMultilinearSeries.ofScalars ℝ c19).hasFPowerSeriesOnBall
    radius_c19_pos).mono (by positivity) two_le_radius_c19

private lemma contDiffAt_F19 : ContDiffAt ℝ (⊤ : ℕ∞) F19 0 :=
  hasFPowerSeriesOnBall_F19.hasFPowerSeriesAt.analyticAt.contDiffAt

private lemma y19_eq_neg_two_mul (x : ℝ) (hx : |x| < 2) :
    y19 x = -2 * x * (1 + F19 x) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) 2 := by
    rw [Metric.mem_eball, edist_zero_right]; exact enorm_lt_two_of_abs_lt hx
  have hF : HasSum (fun j : ℕ ↦ c19 j * x ^ j) (F19 x) := by
    have h := hasFPowerSeriesOnBall_F19.hasSum hx'; rw [zero_add] at h
    exact h.congr_fun fun j ↦ by simp [mul_comm]
  have hy : HasSum (fun m : ℕ ↦ d19 m * x ^ m) (y19 x) := by
    have h := hasFPowerSeriesOnBall_y19.hasSum hx'; rw [zero_add] at h
    exact h.congr_fun fun m ↦ by simp [mul_comm]
  have hy1 : HasSum (fun j : ℕ ↦ d19 (j + 1) * x ^ (j + 1)) (y19 x) := by
    simpa [d19] using (hasSum_nat_add_iff' 1).mpr hy
  have hy2 : HasSum (fun j : ℕ ↦ d19 (j + 2) * x ^ (j + 2)) (y19 x - (-2 * x)) := by
    have hd1 : d19 1 = -2 := by norm_num [d19, Nat.factorial]
    simpa [hd1] using (hasSum_nat_add_iff' 1).mpr hy1
  have hF1 : HasSum (fun j : ℕ ↦ c19 (j + 1) * x ^ (j + 1)) (F19 x) := by
    simpa [c19] using (hasSum_nat_add_iff' 1).mpr hF
  have hF2 : HasSum (fun j : ℕ ↦ d19 (j + 2) * x ^ (j + 2)) (-2 * x * F19 x) := by
    refine (hF1.mul_left (-2 * x)).congr_fun fun j ↦ ?_
    rw [d19_succ_eq_neg_two_mul_c19 (Nat.succ_pos j), pow_succ']; ring
  linarith [hy2.unique hF2]

private lemma d19_recurrence (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * d19 (k + 2) +
      ((k + 1 : ℕ) : ℝ) ^ 2 * d19 (k + 1) = 0 := by
  simp only [d19, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [show k + 2 - 1 = k + 1 by omega]
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((2 * (k + 2)).factorial : ℝ) =
      ((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
    rw [show 2 * (k + 2) = (2 * k + 3) + 1 by omega, Nat.factorial_succ,
      show 2 * k + 3 = (2 * (k + 1)) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hne1 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
  have hne2 : ((2 * k + 4 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac1, hfac2, pow_succ (-1 : ℝ) (k + 1), pow_succ (2 : ℝ) (k + 2)]
  field_simp [hne1, hne2, hne3]; push_cast; ring

private lemma hasSum_iteratedDeriv_y19 {x : ℝ} (hx : |x| < 2) (n : ℕ) :
    HasSum (fun l : ℕ ↦ ((l + n).descFactorial n : ℝ) * d19 (l + n) * x ^ l)
      (iteratedDeriv n y19 x) := by
  have hx' : ‖x‖ₑ < 2 := enorm_lt_two_of_abs_lt hx
  set p := FormalMultilinearSeries.ofScalars ℝ d19
  have hderiv : iteratedDeriv n y19 x = (n.factorial : ℝ) * p.changeOrigin x n fun _ ↦ 1 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [zero_add, nsmul_eq_mul] using
      ((hasFPowerSeriesOnBall_y19.changeOrigin hx').factorial_smul 1 n).symm
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact hx'.trans_le hasFPowerSeriesOnBall_y19.r_le
  have hsum := ContinuousMultilinearMap.hasSum_eval
    ((p.hasFPowerSeriesOnBall_changeOrigin n
      (hasFPowerSeriesOnBall_y19.r_pos.trans_le hasFPowerSeriesOnBall_y19.r_le)).hasSum hmem)
      fun _ ↦ (1 : ℝ)
  rw [zero_add] at hsum; rw [hderiv]
  refine (hsum.mul_left (n.factorial : ℝ)).congr_fun fun l ↦ ?_
  simp only [p, FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, nsmul_eq_mul,
    smul_eq_mul, one_pow, mul_one]
  rw [add_comm l n, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
  push_cast; ring

private lemma y19_ode {x : ℝ} (hx : |x| < 2) :
    (-2 * x - x ^ 2) * deriv (deriv y19) x - (1 + x) * deriv y19 x = 2 := by
  have h1 : HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ) * d19 (l + 1) * x ^ l) (deriv y19 x) := by
    have h := hasSum_iteratedDeriv_y19 hx 1; rw [iteratedDeriv_one] at h
    exact h.congr_fun fun l ↦ by simp
  have h2 : HasSum (fun l : ℕ ↦ ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * d19 (l + 2) * x ^ l)
      (deriv (deriv y19) x) := by
    have h := hasSum_iteratedDeriv_y19 hx 2; rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    refine h.congr_fun fun l ↦ ?_
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, show l + 2 - 1 = l + 1 by omega]
    push_cast; ring
  have ha : HasSum (fun k : ℕ ↦ -((k + 2 : ℕ) : ℝ) * d19 (k + 2) * x ^ (k + 1))
      (-deriv y19 x - 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr h1.neg
    have hd1 : d19 1 = -2 := by norm_num [d19, Nat.factorial]
    have hval : -deriv y19 x -
        ∑ i ∈ Finset.range 1, -(((i + 1 : ℕ) : ℝ) * d19 (i + 1) * x ^ i) =
        -deriv y19 x - 2 := by simp [hd1]
    rw [hval] at h
    refine h.congr_fun fun k ↦ by rw [show k + 1 + 1 = k + 2 by omega]; ring
  have hb : HasSum (fun k : ℕ ↦ -((k + 1 : ℕ) : ℝ) * d19 (k + 1) * x ^ (k + 1))
      (-x * deriv y19 x) :=
    (h1.mul_left (-x)).congr_fun fun k ↦ by rw [pow_succ']; ring
  have hc : HasSum
      (fun k : ℕ ↦ -2 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * d19 (k + 2) * x ^ (k + 1))
      (-2 * x * deriv (deriv y19) x) :=
    (h2.mul_left (-2 * x)).congr_fun fun k ↦ by rw [pow_succ']; ring
  have hd : HasSum
      (fun k : ℕ ↦ -((k + 1 : ℕ) : ℝ) * (k : ℝ) * d19 (k + 1) * x ^ (k + 1))
      (-x ^ 2 * deriv (deriv y19) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    refine (h2.mul_left (-x ^ 2)).congr_fun fun l ↦ ?_
    rw [show l + 1 + 1 = l + 2 by omega,
      show x ^ (l + 2) = x ^ 2 * x ^ l by rw [← pow_add, add_comm]]
    push_cast; ring
  have hsum : HasSum (fun _ : ℕ ↦ (0 : ℝ))
      ((-deriv y19 x - 2) + (-x * deriv y19 x) +
        (-2 * x * deriv (deriv y19) x) + (-x ^ 2 * deriv (deriv y19) x)) := by
    refine (((ha.add hb).add hc).add hd).congr_fun fun k ↦ ?_
    have hrec := d19_recurrence k; push_cast at hrec ⊢
    linear_combination x ^ (k + 1) * hrec
  linarith [hsum.unique hasSum_zero]

private lemma abs_cos_sub_one_lt_two {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.cos (2 * t) - 1| < 2 := by
  have h1 : Real.cos (2 * t) ≤ 1 := Real.cos_le_one _
  have h2 : -1 < Real.cos (2 * t) := by
    by_cases h0 : 0 ≤ 2 * t
    · have hlt : 2 * t < Real.pi := by linarith [ht.2]
      simpa [Real.cos_pi] using Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0, hlt.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt
    · push Not at h0
      have hlt : -(2 * t) < Real.pi := by linarith [ht.1]
      simpa [Real.cos_neg, Real.cos_pi] using Real.strictAntiOn_cos
        (Set.mem_Icc.mpr ⟨by linarith, hlt.le⟩) (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt
  rw [abs_lt]; constructor <;> linarith

private lemma y19_cos_two_mul_sub_one {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    y19 (Real.cos (2 * t) - 1) = 4 * t ^ 2 := by
  let p : ℝ → ℝ := fun s ↦ y19 (Real.cos (2 * s) - 1)
  have hu : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.cos (2 * r) - 1) (-2 * Real.sin (2 * s)) s := by
    intro s
    have h2s : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * r)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s h2s
    convert hcos.sub_const 1 using 1; ring
  have hIoo_cont : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ContDiffAt ℝ (⊤ : ℕ∞) y19 (Real.cos (2 * s) - 1) := by
    intro s hs
    have hx' : Real.cos (2 * s) - 1 ∈ Metric.eball (0 : ℝ) 2 := by
      rw [Metric.mem_eball, edist_zero_right]
      exact enorm_lt_two_of_abs_lt (abs_cos_sub_one_lt_two hs)
    exact (hasFPowerSeriesOnBall_y19.analyticAt_of_mem hx').contDiffAt
  have hp_deriv : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt p (-2 * Real.sin (2 * s) * deriv y19 (Real.cos (2 * s) - 1)) s := by
    intro s hs
    have hy : DifferentiableAt ℝ y19 (Real.cos (2 * s) - 1) :=
      (hIoo_cont s hs).differentiableAt (by simp)
    have hcomp : HasDerivAt p (deriv y19 (Real.cos (2 * s) - 1) * (-2 * Real.sin (2 * s))) s :=
      hy.hasDerivAt.comp s (hu s)
    convert hcomp using 1; ring
  have hp_deriv2 : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun r : ℝ ↦ -2 * Real.sin (2 * r) * deriv y19 (Real.cos (2 * r) - 1)) 8 s := by
    intro s hs
    have h2y : ContDiffAt ℝ (2 : ℕ) y19 (Real.cos (2 * s) - 1) := (hIoo_cont s hs).of_le (by simp)
    have hdy : DifferentiableAt ℝ (deriv y19) (Real.cos (2 * s) - 1) :=
      (h2y.derivWithin (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun r : ℝ ↦ deriv y19 (Real.cos (2 * r) - 1))
        (deriv (deriv y19) (Real.cos (2 * s) - 1) * (-2 * Real.sin (2 * s))) s :=
      HasDerivAt.comp (h₂ := deriv y19) s hdy.hasDerivAt (hu s)
    have hsin : HasDerivAt (fun r : ℝ ↦ -2 * Real.sin (2 * r)) (-4 * Real.cos (2 * s)) s := by
      have h2s : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hs1 : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * r)) (Real.cos (2 * s) * 2) s :=
        (Real.hasDerivAt_sin (2 * s)).comp s h2s
      convert hs1.const_mul (-2 : ℝ) using 1; ring
    have hmul : HasDerivAt
        (fun r : ℝ ↦ -2 * Real.sin (2 * r) * deriv y19 (Real.cos (2 * r) - 1))
        ((-4 * Real.cos (2 * s)) * deriv y19 (Real.cos (2 * s) - 1) +
          (-2 * Real.sin (2 * s)) *
            (deriv (deriv y19) (Real.cos (2 * s) - 1) * (-2 * Real.sin (2 * s)))) s :=
      hsin.mul hcomp
    convert hmul using 1
    have hode := y19_ode (abs_cos_sub_one_lt_two hs)
    have htrig : Real.sin (2 * s) ^ 2 + Real.cos (2 * s) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * s)
    linear_combination -4 * hode - 4 * deriv (deriv y19) (Real.cos (2 * s) - 1) * htrig
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hq_deriv : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt
        (fun r : ℝ ↦ -2 * Real.sin (2 * r) * deriv y19 (Real.cos (2 * r) - 1) - 8 * r) 0 s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ ↦ 8 * r) 8 s := by
      simpa using (hasDerivAt_id s).const_mul 8
    have hsub : HasDerivAt
        (fun r : ℝ ↦ -2 * Real.sin (2 * r) * deriv y19 (Real.cos (2 * r) - 1) - 8 * r) (8 - 8) s :=
      (hp_deriv2 s hs).sub hlin
    simpa only [sub_self] using hsub
  have hq_const : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      -2 * Real.sin (2 * s) * deriv y19 (Real.cos (2 * s) - 1) - 8 * s = 0 := by
    intro s hs
    simpa using isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hq_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hq_deriv r hr).deriv) hs h0mem
  have hr_deriv : ∀ s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun r : ℝ ↦ p r - 4 * r ^ 2) 0 s := by
    intro s hs
    have hsq : HasDerivAt (fun r : ℝ ↦ 4 * r ^ 2) (8 * s) s := by
      have h : HasDerivAt (fun r : ℝ ↦ 4 * (r * r)) (4 * (1 * s + s * 1)) s :=
        ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul 4
      convert h using 1
      · ext r; ring
      · ring
    have hsub : HasDerivAt (fun r : ℝ ↦ p r - 4 * r ^ 2)
        (-2 * Real.sin (2 * s) * deriv y19 (Real.cos (2 * s) - 1) - 8 * s) s :=
      (hp_deriv s hs).sub hsq
    rwa [hq_const s hs] at hsub
  have hval : p t - 4 * t ^ 2 = p 0 - 4 * (0 : ℝ) ^ 2 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hr_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hr_deriv s hs).deriv) ht h0mem
  have hp0 : p 0 = 0 := by
    change y19 (Real.cos (2 * 0) - 1) = 0
    rw [mul_zero, Real.cos_zero, sub_self]
    exact ofScalarsSum_zero_of_c0 (by simp [d19])
  linarith [hval, hp0]

private lemma g19Inv_eq_F19_on_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-2 : ℝ) 0) :
    g19Inv x = F19 x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [g19Inv_zero, F19_zero]
  · have hx_lt : x < 0 := lt_of_le_of_ne hx.2 hx0
    have hx_gt : -2 < x := hx.1
    have ht_pos : 0 < Real.arccos (x + 1) := Real.arccos_pos.mpr (by linarith)
    have ht_lt : Real.arccos (x + 1) < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
    have ht_mem : Real.arccos (x + 1) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcos : Real.cos (2 * (Real.arccos (x + 1) / 2)) - 1 = x := by
      rw [show 2 * (Real.arccos (x + 1) / 2) = Real.arccos (x + 1) by ring,
        Real.cos_arccos (by linarith) (by linarith)]; ring
    have hy : y19 x = (Real.arccos (x + 1)) ^ 2 := by
      have h := y19_cos_two_mul_sub_one ht_mem; rw [hcos] at h; rw [h]; ring
    have hyF := y19_eq_neg_two_mul x (by rw [abs_lt]; constructor <;> linarith)
    rw [g19Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
    have h2x : 2 * x ≠ 0 := by linarith
    field_simp [h2x]; linarith [hy, hyF]

private lemma g19Inv_eventuallyEq_F19 : g19Inv =ᶠ[𝓝[Set.Iic (0 : ℝ)] 0] F19 := by
  have hmem : Set.Ioc (-2 : ℝ) 0 ∈ 𝓝[Set.Iic (0 : ℝ)] 0 := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi (-2 : ℝ), isOpen_Ioi, by norm_num, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
  filter_upwards [hmem] with x hx
  exact g19Inv_eq_F19_on_Ioc hx

public section

/-- Left-sided removable-singularity limit at `0` for Section 2.2 Case 6 (`eq:app19`). -/
theorem tendsto_g19Inv_zero :
    Filter.Tendsto (fun x : ℝ ↦ -(Real.arccos (x + 1)) ^ 2 / (2 * x) - 1) (𝓝[<] 0) (𝓝 0) := by
  have htend : Filter.Tendsto F19 (𝓝[<] 0) (𝓝 (F19 0)) :=
    contDiffAt_F19.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [F19_zero] at htend
  refine htend.congr' ?_
  have hmem : Set.Ioo (-2 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi (-2 : ℝ), isOpen_Ioi, by norm_num, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
  filter_upwards [hmem] with x hx
  have hEq := g19Inv_eq_F19_on_Ioc ⟨hx.1, hx.2.le⟩
  rw [g19Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hx.2))] at hEq
  exact hEq.symm

/-- Section 2.2 Case 6 is smooth within `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_g19Inv_Iic : ContDiffWithinAt ℝ (⊤ : ℕ∞) g19Inv (Set.Iic 0) 0 :=
  contDiffAt_F19.contDiffWithinAt.congr_of_eventuallyEq g19Inv_eventuallyEq_F19
    (g19Inv_eq_F19_on_Ioc ⟨by norm_num, le_rfl⟩)

/-- Left-sided higher derivatives at `0` for Section 2.2 Case 6 (`eq:app19`). -/
theorem iteratedDerivWithin_g19Inv_Iic {j : ℕ} (hj : 1 ≤ j) :
    iteratedDerivWithin j g19Inv (Set.Iic 0) 0 =
      (-1 : ℝ) ^ j * (2 ^ (j + 1) * (j.factorial : ℝ) ^ 3) / ((2 * j + 2).factorial : ℝ) := by
  rw [g19Inv_eventuallyEq_F19.iteratedDerivWithin_eq (g19Inv_eq_F19_on_Ioc ⟨by norm_num, le_rfl⟩),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) (contDiffAt_F19.of_le (by simp))
      (by simp),
    F19, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c19 radius_c19_pos j]
  simp only [c19, show j ≠ 0 by omega, ↓reduceIte]; ring

/-- Explicit first three left-sided derivatives at `0` for Section 2.2 Case 6 (`gPowers.tex:302`).
-/
theorem iteratedDerivWithin_g19Inv_values :
    iteratedDerivWithin 1 g19Inv (Set.Iic 0) 0 = -2 / 12 ∧
      iteratedDerivWithin 2 g19Inv (Set.Iic 0) 0 = 4 / 45 ∧
      iteratedDerivWithin 3 g19Inv (Set.Iic 0) 0 = -6 / 70 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_g19Inv_Iic (by omega)]; norm_num [Nat.factorial]
  · rw [iteratedDerivWithin_g19Inv_Iic (by omega)]; norm_num [Nat.factorial]
  · rw [iteratedDerivWithin_g19Inv_Iic (by omega)]; norm_num [Nat.factorial]

/-- Existence of a right-sided `C^N` local inverse on `Set.Ici 0` for Section 2.2 Case 6. -/
theorem exists_local_inverse_g19Inv_Ici {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : ℝ → ℝ, ContDiffWithinAt ℝ N g (Set.Ici 0) 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝[Set.Ici 0] 0, g19Inv (g x) = x) := by
  have hFd1 : deriv F19 0 = -1 / 6 := by
    rw [← iteratedDeriv_one, F19,
      FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c19 radius_c19_pos 1]
    norm_num [c19, Nat.factorial]
  obtain ⟨g, hg, hg0, hright, _⟩ := exists_local_inverse_of_inv hN contDiffAt_F19 F19_zero (by
    rw [iteratedDeriv_one, hFd1]; norm_num)
  have hg_diff : DifferentiableAt ℝ g 0 :=
    hg.differentiableAt (by exact_mod_cast (by omega : N ≠ 0))
  have hF_diff : DifferentiableAt ℝ F19 (g 0) := by
    rw [hg0]; exact contDiffAt_F19.differentiableAt (by simp)
  have hgd : deriv g 0 = -6 := by
    have hcomp : HasDerivAt (F19 ∘ g) (deriv F19 0 * deriv g 0) 0 := by
      simpa [hg0] using hF_diff.hasDerivAt.comp 0 hg_diff.hasDerivAt
    have hid : deriv (F19 ∘ g) 0 = 1 := by
      have hev : (F19 ∘ g) =ᶠ[𝓝 (0 : ℝ)] id := hright
      rw [hev.deriv_eq, deriv_id]
    rw [hcomp.deriv, hFd1] at hid; linarith
  have hneg_right : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x < 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hgd ▸ hg_diff.hasDerivAt)
    have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope g 0 x < 0 :=
      (hslope.mono_left (nhdsWithin_mono 0 (fun x hx ↦ ne_of_gt hx))).eventually
        (Iio_mem_nhds (by norm_num : (-6 : ℝ) < 0))
    filter_upwards [hlt, self_mem_nhdsWithin] with x hx hxpos
    rw [slope_def_field, hg0, sub_zero, sub_zero, div_lt_iff₀ hxpos, zero_mul] at hx
    exact hx
  have hle_Ici : ∀ᶠ x in 𝓝[Set.Ici (0 : ℝ)] 0, g x ≤ 0 := by
    rw [eventually_nhdsWithin_iff] at hneg_right ⊢
    filter_upwards [hneg_right] with x hx hx0
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · rw [hg0]
    · exact (hx hpos).le
  have hgt : ∀ᶠ x in 𝓝 (0 : ℝ), -2 < g x :=
    hg.continuousAt.eventually (by rw [hg0]; exact Ioi_mem_nhds (by norm_num : (-2 : ℝ) < 0))
  refine ⟨g, hg.contDiffWithinAt, hg0, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hright, nhdsWithin_le_nhds hgt, hle_Ici] with x hFx hgt' hle'
  rw [g19Inv_eq_F19_on_Ioc ⟨hgt', hle'⟩, hFx]

end

end Papers.arxiv_2211_13256
