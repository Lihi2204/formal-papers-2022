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
public import Papers.arxiv_2211_13256.BellIdentitiesPart1

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Verification of Expansions A₁ through A₉ and the A₆ Erratum

This module verifies the analytic properties of the first nine explicit `g`-power-series
expansions (`A₁` through `A₉`) from Andrej Liptaj, *Approximation by Power Series of Functions*
(`arXiv:2211.13256v1`), under standard Lean axioms:

- vanishing at `0`, exact nonzero first derivative at `0`, and `C^∞` smoothness at `0` for each
  kernel `g_i` and inverse `g_iInv`;
- local left and right inverse identities near `0`;
- exact higher-order derivative sequences `iteratedDeriv j g_iInv 0`;
- derivative-matching theorems `matchesDerivsUpTo_A1` through `matchesDerivsUpTo_A9` and
  closed-form `gSeriesPartialSum` expansions wired directly to `bell_A1` through `bell_A9`;
- the Taylor polynomial specialization of `A₅` at `α = 1`;
- the counterexample and sign-branch repair for the `A₆` negative-parameter erratum.
-/

namespace Papers.arxiv_2211_13256

open scoped Topology
open Filter

/-! ### Private Analytic and Combinatorial Helpers -/

private lemma ev_pos_one_add : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < x + 1 :=
  (continuousAt_id.add continuousAt_const).eventually (Ioi_mem_nhds (by norm_num))

private lemma ev_pos_one_sub : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < 1 - x :=
  (continuousAt_const.sub continuousAt_id).eventually (Ioi_mem_nhds (by norm_num))

private lemma iteratedDeriv_const_of_pos {j : ℕ} (hj : 1 ≤ j) (c x : ℝ) :
    iteratedDeriv j (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℝ ↦ c) = (0 : ℝ → ℝ) := by ext y; exact deriv_const y c
  rw [hd, iteratedDeriv_const_zero]

private lemma iteratedDeriv_sub_const_of_pos {j : ℕ} (hj : 1 ≤ j) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ j f x) (c : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ f t - c) x = iteratedDeriv j f x := by
  change iteratedDeriv j (f - fun _ ↦ c) x = _
  rw [iteratedDeriv_sub hf contDiffAt_const, iteratedDeriv_const_of_pos hj c x, sub_zero]

private lemma iteratedDeriv_rpow_of_pos (p : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun t : ℝ ↦ t ^ p) x =
      (descPochhammer ℝ j).eval p * x ^ (p - (j : ℝ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ t ^ p) =ᶠ[𝓝 x]
        fun t ↦ (descPochhammer ℝ j).eval p * t ^ (p - (j : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; exact ih ht
    rw [hev.deriv_eq]
    have hd := ((Real.hasDerivAt_rpow_const (p := p - (j : ℝ)) (Or.inl hx.ne')).const_mul
      ((descPochhammer ℝ j).eval p)).deriv
    rw [hd, descPochhammer_succ_eval]; push_cast; rw [sub_sub]; ring

private lemma iteratedDeriv_comp_affine (a b : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f (a + b * x)) :
    iteratedDeriv n (fun t : ℝ ↦ f (a + b * t)) x =
      b ^ n * iteratedDeriv n f (a + b * x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hf1 : ContDiffAt ℝ (1 : ℕ) f (a + b * x) := hf.of_le (by exact_mod_cast Nat.succ_pos n)
    have hdiff_ev : ∀ᶠ y in 𝓝 (a + b * x), DifferentiableAt ℝ f y := by
      filter_upwards [hf1.eventually (by simp)] with y hy; exact hy.differentiableAt (by simp)
    have hcont : ContinuousAt (fun t : ℝ ↦ a + b * t) x :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hderiv_ev : deriv (fun t : ℝ ↦ f (a + b * t)) =ᶠ[𝓝 x]
        fun t ↦ b * deriv f (a + b * t) := by
      filter_upwards [hcont.tendsto.eventually hdiff_ev] with t ht
      have haff : HasDerivAt (fun u : ℝ ↦ a + b * u) b t := by
        simpa using ((hasDerivAt_id t).const_mul b).const_add a
      have hc := (ht.hasDerivAt.comp t haff).deriv
      change deriv (fun u : ℝ ↦ f (a + b * u)) t = _ at hc
      rw [hc, mul_comm]
    rw [hderiv_ev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
    have hdf : ContDiffAt ℝ n (deriv f) (a + b * x) := hf.derivWithin (by exact_mod_cast le_rfl)
    rw [ih hdf, ← iteratedDeriv_succ', pow_succ']; ring

private lemma iteratedDeriv_affine_rpow_zero (a b p : ℝ) (ha : 0 < a) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (a + b * t) ^ p) 0 =
      b ^ j * ((descPochhammer ℝ j).eval p * a ^ (p - (j : ℝ))) := by
  have hrpow : ContDiffAt ℝ j (fun u : ℝ ↦ u ^ p) (a + b * (0 : ℝ)) :=
    Real.contDiffAt_rpow_const_of_ne (by simp [ha.ne'])
  rw [iteratedDeriv_comp_affine a b j hrpow]
  simp only [mul_zero, add_zero]
  rw [iteratedDeriv_rpow_of_pos p j ha]

private lemma iteratedDeriv_affine_rpow_sub_const_zero (a b p c : ℝ) (ha : 0 < a)
    {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (fun t : ℝ ↦ (a + b * t) ^ p - c) 0 =
      b ^ j * ((descPochhammer ℝ j).eval p * a ^ (p - (j : ℝ))) := by
  have hbase : ContDiffAt ℝ j (fun t : ℝ ↦ (a + b * t) ^ p) 0 :=
    (Real.contDiffAt_rpow_const_of_ne (x := a + b * (0 : ℝ)) (p := p) (by simp [ha.ne'])).comp 0
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  rw [iteratedDeriv_sub_const_of_pos hj hbase c, iteratedDeriv_affine_rpow_zero a b p ha j]

private lemma neg_one_pow_mul_descPochhammer_neg_one (j : ℕ) :
    (-1 : ℝ) ^ j * (descPochhammer ℝ j).eval (-1 : ℝ) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval, pow_succ, Nat.factorial_succ]; push_cast
    linear_combination ((j : ℝ) + 1) * ih

private lemma neg_one_pow_mul_descPochhammer_neg_two (j : ℕ) :
    (-1 : ℝ) ^ j * (descPochhammer ℝ j).eval (-2 : ℝ) = ((j + 1).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval, pow_succ, Nat.factorial_succ (j + 1)]; push_cast
    linear_combination ((j : ℝ) + 2) * ih

private lemma gSeriesPartialSum_congr_bell (f g gInv : ℝ → ℝ) (N : ℕ) (x : ℝ)
    {B : ℕ → ℕ → ℝ}
    (hB : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 n,
      Combinatorics.incompleteBellPoly n k (fun j ↦ iteratedDeriv j gInv 0) = B n k) :
    gSeriesPartialSum f g gInv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * B n k) * (g x) ^ n := by
  rw [gSeriesPartialSum_def]; congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hB n hn k hk]

private lemma iteratedDeriv_exp_eq (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

private lemma iteratedDeriv_sinh_eq (n : ℕ) :
    iteratedDeriv n Real.sinh = if Even n then Real.sinh else Real.cosh := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    by_cases h : Even n
    · simp [h, show ¬ Even (n + 1) by simp [Nat.even_add_one, h], Real.deriv_sinh]
    · simp [h, show Even (n + 1) by simp [Nat.even_add_one, h], Real.deriv_cosh]

private lemma iteratedDeriv_sin_succ_succ (n : ℕ) :
    iteratedDeriv (n + 2) Real.sin = fun x ↦ -iteratedDeriv n Real.sin x := by
  induction n with
  | zero =>
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]; simp
  | succ n ih =>
    ext x; rw [iteratedDeriv_succ, ih]
    change deriv (-iteratedDeriv n Real.sin) x = -iteratedDeriv (n + 1) Real.sin x
    rw [deriv.neg, ← iteratedDeriv_succ]

public section

/-! ### Expansion A₁: Logarithm-Based Expansion -/

/-- The kernel `g1` vanishes at `0`. -/
theorem g1_zero : g1 0 = 0 := by simp
/-- The inverse kernel `g1Inv` vanishes at `0`. -/
theorem g1Inv_zero : g1Inv 0 = 0 := by simp
/-- The first derivative of `g1` at `0` equals `1`. -/
theorem deriv_g1_zero : deriv g1 0 = 1 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
  have h := (hlin.log (by norm_num)).deriv
  rw [show g1 = fun x : ℝ ↦ Real.log (x + 1) from funext g1_apply, h]; norm_num
/-- The first derivative of `g1` at `0` is nonzero. -/
theorem deriv_g1_zero_ne_zero : deriv g1 0 ≠ 0 := by rw [deriv_g1_zero]; norm_num
/-- The kernel `g1` is smooth at `0`. -/
theorem contDiffAt_g1 : ContDiffAt ℝ (⊤ : ℕ∞) g1 0 := by
  rw [show g1 = fun x : ℝ ↦ Real.log (x + 1) from funext g1_apply]
  exact (Real.contDiffAt_log.mpr (by norm_num : (0 : ℝ) + 1 ≠ 0)).comp 0
    (contDiffAt_id.add contDiffAt_const)
/-- The inverse kernel `g1Inv` is smooth at `0`. -/
theorem contDiffAt_g1Inv : ContDiffAt ℝ (⊤ : ℕ∞) g1Inv 0 := by
  rw [show g1Inv = fun x : ℝ ↦ Real.exp x - 1 from funext g1Inv_apply]
  exact (Real.contDiff_exp.contDiffAt.of_le le_top).sub contDiffAt_const
/-- Local left inverse identity for `A₁` near `0`. -/
theorem g1Inv_g1_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g1Inv (g1 x) = x := by
  filter_upwards [ev_pos_one_add] with x hx; simp [Real.exp_log hx]
/-- Local right inverse identity for `A₁` near `0`. -/
theorem g1_g1Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g1 (g1Inv y) = y :=
  Eventually.of_forall fun y ↦ by simp
/-- Higher-order derivatives of `g1Inv` at `0` all equal `1`. -/
theorem iteratedDeriv_g1Inv_zero {j : ℕ} (hj : 1 ≤ j) : iteratedDeriv j g1Inv 0 = 1 := by
  rw [show g1Inv = fun t : ℝ ↦ Real.exp t - 1 from funext g1Inv_apply,
    iteratedDeriv_sub_const_of_pos hj (Real.contDiff_exp.contDiffAt.of_le le_top) 1,
    iteratedDeriv_exp_eq]; simp
/-- Derivative matching up to order `N` for expansion `A₁`. -/
theorem matchesDerivsUpTo_A1 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g1 g1Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g1.of_le (by simp))
    (contDiffAt_g1Inv.of_le (by simp)) g1_zero g1Inv_zero g1Inv_g1_eventually
/-- Closed-form partial sum for expansion `A₁` in terms of Stirling numbers of the second kind. -/
theorem gSeriesPartialSum_A1 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g1 g1Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * (Nat.stirlingSecond n k : ℝ)) *
        (g1 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g1 g1Inv N x fun n _ k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (y := fun _ ↦ (1 : ℝ))
    (fun m hm _ ↦ iteratedDeriv_g1Inv_zero hm), bell_A1]

/-! ### Expansion A₂: Exponential-Based Expansion -/

/-- The kernel `g2` vanishes at `0`. -/
theorem g2_zero : g2 0 = 0 := by simp
/-- The inverse kernel `g2Inv` vanishes at `0`. -/
theorem g2Inv_zero : g2Inv 0 = 0 := by simp
/-- The first derivative of `g2` at `0` equals `1`. -/
theorem deriv_g2_zero : deriv g2 0 = 1 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
    ((hasDerivAt_id' (0 : ℝ)).fun_neg.exp)).deriv
  rw [show g2 = fun x : ℝ ↦ 1 - Real.exp (-x) from funext g2_apply, h]; simp
/-- The first derivative of `g2` at `0` is nonzero. -/
theorem deriv_g2_zero_ne_zero : deriv g2 0 ≠ 0 := by rw [deriv_g2_zero]; norm_num
/-- The kernel `g2` is smooth at `0`. -/
theorem contDiffAt_g2 : ContDiffAt ℝ (⊤ : ℕ∞) g2 0 := by
  rw [show g2 = fun x : ℝ ↦ 1 - Real.exp (-x) from funext g2_apply]
  exact contDiffAt_const.sub ((Real.contDiff_exp.contDiffAt.of_le le_top).comp 0 contDiffAt_id.neg)
/-- The inverse kernel `g2Inv` is smooth at `0`. -/
theorem contDiffAt_g2Inv : ContDiffAt ℝ (⊤ : ℕ∞) g2Inv 0 := by
  rw [show g2Inv = fun x : ℝ ↦ -Real.log (1 - x) from funext g2Inv_apply]
  exact ((Real.contDiffAt_log.mpr (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0
    (contDiffAt_const.sub contDiffAt_id)).neg
/-- Local left inverse identity for `A₂` near `0`. -/
theorem g2Inv_g2_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g2Inv (g2 x) = x :=
  Eventually.of_forall fun x ↦ by simp
/-- Local right inverse identity for `A₂` near `0`. -/
theorem g2_g2Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g2 (g2Inv y) = y := by
  filter_upwards [ev_pos_one_sub] with y hy; simp [Real.exp_log hy]
/-- Higher-order derivatives of `g2Inv` at `0` equal `(j - 1)!`. -/
theorem iteratedDeriv_g2Inv_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g2Inv 0 = ((j - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ', Nat.add_sub_cancel]
  have hderiv_ev : deriv g2Inv =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (1 + (-1 : ℝ) * t) ^ (-1 : ℝ) := by
    filter_upwards [ev_pos_one_sub] with t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd := ((hlin.log ht.ne').fun_neg).deriv
    rw [show g2Inv = fun u : ℝ ↦ -Real.log (1 - u) from funext g2Inv_apply, hd,
      show 1 + (-1 : ℝ) * t = 1 - t by ring, Real.rpow_neg_one]; ring
  rw [hderiv_ev.iteratedDeriv_eq, iteratedDeriv_affine_rpow_zero 1 (-1) (-1) one_pos m,
    Real.one_rpow, mul_one, neg_one_pow_mul_descPochhammer_neg_one]
/-- Derivative matching up to order `N` for expansion `A₂`. -/
theorem matchesDerivsUpTo_A2 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g2 g2Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g2.of_le (by simp))
    (contDiffAt_g2Inv.of_le (by simp)) g2_zero g2Inv_zero g2Inv_g2_eventually
/-- Closed-form partial sum for expansion `A₂` in terms of signed Stirling numbers of the first
kind. -/
theorem gSeriesPartialSum_A2 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g2 g2Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n,
          iteratedDeriv k f 0 * ((-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℝ))) *
        (g2 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g2 g2Inv N x fun n _ k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ ((j - 1).factorial : ℝ))
    (fun m hm _ ↦ iteratedDeriv_g2Inv_zero hm), bell_A2]

/-! ### Expansion A₃: Inverse Hyperbolic Sine Expansion -/

/-- The kernel `g3` vanishes at `0`. -/
theorem g3_zero : g3 0 = 0 := by simp
/-- The inverse kernel `g3Inv` vanishes at `0`. -/
theorem g3Inv_zero : g3Inv 0 = 0 := by simp
/-- The first derivative of `g3` at `0` equals `1`. -/
theorem deriv_g3_zero : deriv g3 0 = 1 := by
  rw [show g3 = Real.arsinh from funext g3_apply]
  simpa using (Real.hasDerivAt_arsinh 0).deriv
/-- The first derivative of `g3` at `0` is nonzero. -/
theorem deriv_g3_zero_ne_zero : deriv g3 0 ≠ 0 := by rw [deriv_g3_zero]; norm_num
/-- The kernel `g3` is smooth at `0`. -/
theorem contDiffAt_g3 : ContDiffAt ℝ (⊤ : ℕ∞) g3 0 := by
  rw [show g3 = Real.arsinh from funext g3_apply]
  exact Real.contDiff_arsinh.contDiffAt.of_le le_top
/-- The inverse kernel `g3Inv` is smooth at `0`. -/
theorem contDiffAt_g3Inv : ContDiffAt ℝ (⊤ : ℕ∞) g3Inv 0 := by
  rw [show g3Inv = Real.sinh from funext g3Inv_apply]
  exact Real.contDiff_sinh.contDiffAt.of_le le_top
/-- Local left inverse identity for `A₃` near `0`. -/
theorem g3Inv_g3_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g3Inv (g3 x) = x :=
  Eventually.of_forall fun x ↦ by simp [Real.sinh_arsinh]
/-- Local right inverse identity for `A₃` near `0`. -/
theorem g3_g3Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g3 (g3Inv y) = y :=
  Eventually.of_forall fun y ↦ by simp [Real.arsinh_sinh]
/-- Higher-order derivatives of `g3Inv` at `0` alternate between `0` and `1`. -/
theorem iteratedDeriv_g3Inv_zero (j : ℕ) :
    iteratedDeriv j g3Inv 0 = if Odd j then 1 else 0 := by
  rw [show g3Inv = Real.sinh from funext g3Inv_apply, iteratedDeriv_sinh_eq]
  by_cases hodd : Odd j
  · simp [hodd, Nat.not_even_iff_odd.mpr hodd]
  · simp [hodd, Nat.not_odd_iff_even.mp hodd]
/-- Derivative matching up to order `N` for expansion `A₃`. -/
theorem matchesDerivsUpTo_A3 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g3 g3Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g3.of_le (by simp))
    (contDiffAt_g3Inv.of_le (by simp)) g3_zero g3Inv_zero g3Inv_g3_eventually
/-- Closed-form partial sum for expansion `A₃`. -/
theorem gSeriesPartialSum_A3 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g3 g3Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * (((2 ^ k * (k.factorial : ℝ))⁻¹) *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k : ℝ) - 2 * (l : ℝ)) ^ n)) *
        (g3 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g3 g3Inv N x fun n _ k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ if Odd j then (1 : ℝ) else 0)
    (fun m _ _ ↦ iteratedDeriv_g3Inv_zero m), bell_A3]

/-! ### Expansion A₄: Arcsine-Based Expansion -/

/-- The kernel `g4` vanishes at `0`. -/
theorem g4_zero : g4 0 = 0 := by simp
/-- The inverse kernel `g4Inv` vanishes at `0`. -/
theorem g4Inv_zero : g4Inv 0 = 0 := by simp
/-- The first derivative of `g4` at `0` equals `1`. -/
theorem deriv_g4_zero : deriv g4 0 = 1 := by
  rw [show g4 = Real.arcsin from funext g4_apply,
    (Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)).deriv]; simp
/-- The first derivative of `g4` at `0` is nonzero. -/
theorem deriv_g4_zero_ne_zero : deriv g4 0 ≠ 0 := by rw [deriv_g4_zero]; norm_num
/-- The kernel `g4` is smooth at `0`. -/
theorem contDiffAt_g4 : ContDiffAt ℝ (⊤ : ℕ∞) g4 0 := by
  rw [show g4 = Real.arcsin from funext g4_apply]
  exact Real.contDiffAt_arcsin (by norm_num) (by norm_num)
/-- The inverse kernel `g4Inv` is smooth at `0`. -/
theorem contDiffAt_g4Inv : ContDiffAt ℝ (⊤ : ℕ∞) g4Inv 0 := by
  rw [show g4Inv = Real.sin from funext g4Inv_apply]
  exact Real.contDiff_sin.contDiffAt.of_le le_top
/-- Local left inverse identity for `A₄` near `0`. -/
theorem g4Inv_g4_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g4Inv (g4 x) = x := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
  simp [Real.sin_arcsin hx.1.le hx.2.le]
/-- Local right inverse identity for `A₄` near `0`. -/
theorem g4_g4Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g4 (g4Inv y) = y := by
  have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hpi) hpi] with y hy
  simp [Real.arcsin_sin hy.1.le hy.2.le]
/-- Higher-order derivatives of `g4Inv` at `0` equal `(-1)^(j/2)` for odd `j` and `0` otherwise. -/
theorem iteratedDeriv_g4Inv_zero (j : ℕ) :
    iteratedDeriv j g4Inv 0 = if Odd j then (-1 : ℝ) ^ (j / 2) else 0 := by
  rw [show g4Inv = Real.sin from funext g4Inv_apply]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | r
    · simp
    · simp [iteratedDeriv_one, Real.deriv_sin]
    · rw [iteratedDeriv_sin_succ_succ]; dsimp only
      rw [ih r (by omega)]
      have hodd : Odd (r + 2) ↔ Odd r := by simp [Nat.odd_add]
      by_cases hr : Odd r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hodd.mpr hr) h),
          show (r + 2) / 2 = r / 2 + 1 by omega, pow_succ]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hodd.mp h) hr), neg_zero]
/-- Derivative matching up to order `N` for expansion `A₄`. -/
theorem matchesDerivsUpTo_A4 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g4 g4Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g4.of_le (by simp))
    (contDiffAt_g4Inv.of_le (by simp)) g4_zero g4Inv_zero g4Inv_g4_eventually
/-- Closed-form partial sum for expansion `A₄`. -/
theorem gSeriesPartialSum_A4 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g4 g4Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 *
          (((-1 : ℝ) ^ k / (2 ^ k * (k.factorial : ℝ))) *
            Real.cos (((n : ℝ) - (k : ℝ)) * Real.pi / 2) *
            ∑ q ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ q * (k.choose q : ℝ) * (2 * (q : ℝ) - (k : ℝ)) ^ n)) *
        (g4 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g4 g4Inv N x fun n _ k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ if Odd j then (-1 : ℝ) ^ (j / 2) else 0)
    (fun m _ _ ↦ iteratedDeriv_g4Inv_zero m), bell_A4]

/-! ### Expansion A₅: Power-Root Expansion and Taylor Polynomial Special Case -/

/-- The kernel `g5 α` vanishes at `0`. -/
theorem g5_zero (α : ℝ) : g5 α 0 = 0 := by simp
/-- The inverse kernel `g5Inv α` vanishes at `0`. -/
theorem g5Inv_zero (α : ℝ) : g5Inv α 0 = 0 := by simp
/-- The first derivative of `g5 α` at `0` equals `1 / α`. -/
theorem deriv_g5_zero (α : ℝ) : deriv (g5 α) 0 = 1 / α := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
  have hpow := ((hlin.rpow_const (p := 1 / α)
    (Or.inl (by norm_num : (0 : ℝ) + 1 ≠ 0))).sub_const (1 : ℝ)).deriv
  rw [show g5 α = fun x : ℝ ↦ (x + 1) ^ (1 / α) - 1 from funext (g5_apply α), hpow]; simp
/-- The first derivative of `g5 α` at `0` is nonzero when `α ≠ 0`. -/
theorem deriv_g5_zero_ne_zero {α : ℝ} (hα : α ≠ 0) : deriv (g5 α) 0 ≠ 0 := by
  rw [deriv_g5_zero]; positivity
/-- The kernel `g5 α` is smooth at `0`. -/
theorem contDiffAt_g5 (α : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g5 α) 0 := by
  rw [show g5 α = fun x : ℝ ↦ (x + 1) ^ (1 / α) - 1 from funext (g5_apply α)]
  exact ((Real.contDiffAt_rpow_const_of_ne (x := (0 : ℝ) + 1) (p := 1 / α)
    (by norm_num)).comp 0 (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
/-- The inverse kernel `g5Inv α` is smooth at `0`. -/
theorem contDiffAt_g5Inv (α : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g5Inv α) 0 := by
  rw [show g5Inv α = fun x : ℝ ↦ (1 + x) ^ α - 1 from funext (g5Inv_apply α)]
  exact ((Real.contDiffAt_rpow_const_of_ne (x := (1 : ℝ) + 0) (p := α)
    (by norm_num)).comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
/-- Local left inverse identity for `A₅` near `0`. -/
theorem g5Inv_g5_eventually {α : ℝ} (hα : α ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g5Inv α (g5 α x) = x := by
  filter_upwards [ev_pos_one_add] with x hx
  simp only [g5Inv_apply, g5_apply]
  rw [show 1 + ((x + 1) ^ (1 / α) - 1) = (x + 1) ^ (1 / α) by ring,
    ← Real.rpow_mul hx.le, one_div_mul_cancel hα, Real.rpow_one]; ring
/-- Local right inverse identity for `A₅` near `0`. -/
theorem g5_g5Inv_eventually {α : ℝ} (hα : α ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : ℝ), g5 α (g5Inv α y) = y := by
  filter_upwards [ev_pos_one_add] with y hy
  simp only [g5_apply, g5Inv_apply]
  rw [show (1 + y) ^ α - 1 + 1 = (1 + y) ^ α by ring, show 1 + y = y + 1 by ring,
    ← Real.rpow_mul hy.le, mul_one_div_cancel hα, Real.rpow_one]; ring
/-- Higher-order derivatives of `g5Inv α` at `0` equal the falling factorial `⟨α⟩_j`. -/
theorem iteratedDeriv_g5Inv_zero (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g5Inv α) 0 = (descPochhammer ℝ j).eval α := by
  rw [show g5Inv α = fun t : ℝ ↦ (1 + (1 : ℝ) * t) ^ α - 1 from by ext t; simp [g5Inv_apply],
    iteratedDeriv_affine_rpow_sub_const_zero 1 1 α 1 one_pos hj]; simp
/-- Derivative matching up to order `N` for expansion `A₅`. -/
theorem matchesDerivsUpTo_A5 {α : ℝ} (hα : α ≠ 0) {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f (g5 α) (g5Inv α) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf ((contDiffAt_g5 α).of_le (by simp))
    ((contDiffAt_g5Inv α).of_le (by simp)) (g5_zero α) (g5Inv_zero α) (g5Inv_g5_eventually hα)
/-- Closed-form partial sum for expansion `A₅`. -/
theorem gSeriesPartialSum_A5 (α : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g5 α) (g5Inv α) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * (((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ l * (k.choose l : ℝ) * (descPochhammer ℝ n).eval (α * (l : ℝ)))) *
        (g5 α x) ^ n := by
  refine gSeriesPartialSum_congr_bell f (g5 α) (g5Inv α) N x fun n _ k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ (descPochhammer ℝ j).eval α)
    (fun m hm _ ↦ iteratedDeriv_g5Inv_zero α hm), bell_A5]

private lemma incompleteBellPoly_descPochhammer_one (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun j ↦ (descPochhammer ℝ j).eval (1 : ℝ)) =
      if k = n then 1 else 0 := by
  have hexp :
      PowerSeries.expGenSeries (fun j ↦ (descPochhammer ℝ j).eval (1 : ℝ)) = PowerSeries.X := by
    ext m; rcases m with _ | _ | r
    · simp
    · simp [PowerSeries.coeff_expGenSeries_succ, descPochhammer_one]
    · rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : r + 1 + 1 ≠ 1)),
        show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < r + 1 + 1)]; simp
  have h := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow (R := ℝ) n k
    (fun j ↦ (descPochhammer ℝ j).eval (1 : ℝ))
  rw [hexp, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow] at h
  simp only [map_inv₀, map_natCast] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte, mul_one] at h ⊢
    exact mul_left_cancel₀ (inv_ne_zero hn) (by rw [← h, mul_one])
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (Ne.symm hkn)), mul_zero] at h
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hkn)]
    exact mul_left_cancel₀ (inv_ne_zero hn) (by rw [← h, mul_zero])

/-- Specialization of expansion `A₅` at `α = 1`: `gSeriesPartialSum` reduces to the standard
`N`-th degree Taylor polynomial of `f` at `0`. -/
theorem gSeriesPartialSum_A5_one (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g5 1) (g5Inv 1) N x =
      ∑ n ∈ Finset.range (N + 1), (iteratedDeriv n f 0 / (n.factorial : ℝ)) * x ^ n := by
  have hg5_one : ∀ t : ℝ, g5 1 t = t := fun t ↦ by simp [g5_apply]
  rw [gSeriesPartialSum_congr_bell f (g5 1) (g5Inv 1) N x
    (B := fun n k ↦ if k = n then (1 : ℝ) else 0) (fun n _ k _ ↦ by
      rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ (descPochhammer ℝ j).eval (1 : ℝ))
        (fun m hm _ ↦ iteratedDeriv_g5Inv_zero 1 hm), incompleteBellPoly_descPochhammer_one])]
  rw [Finset.sum_range_succ']; conv_rhs => rw [add_comm]
  congr 1
  · simp
  · refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; rw [Finset.mem_Icc] at hn
      have hsum : ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * (if k = n then (1 : ℝ) else 0) =
          iteratedDeriv n f 0 := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hn.1, le_rfl⟩) h
      rw [hsum, hg5_one, show n - 1 + 1 = n by omega, div_eq_inv_mul]

/-! ### Expansion A₆: Square-Root-Based Expansion and Negative-Parameter Erratum -/

/-- Counterexample showing `g6 w 0 = -2 w ≠ 0` whenever `w < 0`, refuting the unrestricted
parameter condition `w ∈ ℝ \ {0}` for `A₆`. -/
theorem erratum_A6_neg_counterexample {w : ℝ} (hw : w < 0) :
    g6 w 0 = -2 * w ∧ g6 w 0 ≠ 0 := by
  have hval : g6 w 0 = -2 * w := by
    simp only [g6_apply, mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hw]; ring
  exact ⟨hval, by linarith⟩
/-- Explicit numerical counterexample at `w = -1` for the `A₆` parameter domain erratum. -/
theorem erratum_A6_counterexample : (-1 : ℝ) ≠ 0 ∧ g6 (-1) 0 = 2 ∧ g6 (-1) 0 ≠ 0 := by
  have h := erratum_A6_neg_counterexample (w := -1) (by norm_num)
  exact ⟨by norm_num, by linarith [h.1], h.2⟩
/-- The kernel `g6 w` vanishes at `0` for `w > 0`. -/
theorem g6_zero {w : ℝ} (hw : 0 < w) : g6 w 0 = 0 := by
  simp [g6_apply, Real.sqrt_sq hw.le]
/-- The inverse kernel `g6Inv w` vanishes at `0`. -/
theorem g6Inv_zero (w : ℝ) : g6Inv w 0 = 0 := by simp
/-- The first derivative of `g6 w` at `0` equals `1 / w` for `w > 0`. -/
theorem deriv_g6_zero {w : ℝ} (hw : 0 < w) : deriv (g6 w) 0 = 1 / w := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + w ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add_const (w ^ 2)
  have hsqrt := ((hlin.sqrt (by nlinarith : 2 * (0 : ℝ) + w ^ 2 ≠ 0)).sub_const w).deriv
  rw [show g6 w = fun x : ℝ ↦ Real.sqrt (2 * x + w ^ 2) - w from funext (g6_apply w), hsqrt]
  simp only [mul_zero, zero_add, Real.sqrt_sq hw.le]
  have hw0 : w ≠ 0 := hw.ne'; field_simp [hw0]
/-- The first derivative of `g6 w` at `0` is nonzero for `w > 0`. -/
theorem deriv_g6_zero_ne_zero {w : ℝ} (hw : 0 < w) : deriv (g6 w) 0 ≠ 0 := by
  rw [deriv_g6_zero hw]; positivity
/-- The kernel `g6 w` is smooth at `0` whenever `w ≠ 0`. -/
theorem contDiffAt_g6 {w : ℝ} (hw : w ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (g6 w) 0 := by
  rw [show g6 w = fun x : ℝ ↦ Real.sqrt (2 * x + w ^ 2) - w from funext (g6_apply w)]
  exact ((Real.contDiffAt_sqrt (x := 2 * (0 : ℝ) + w ^ 2) (by simp [hw])).comp 0
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)).sub contDiffAt_const
/-- The inverse kernel `g6Inv w` is smooth at `0`. -/
theorem contDiffAt_g6Inv (w : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g6Inv w) 0 := by
  rw [show g6Inv w = fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + w * x from funext (g6Inv_apply w)]
  exact (contDiffAt_const.mul (contDiffAt_id.pow 2)).add (contDiffAt_const.mul contDiffAt_id)
/-- Local left inverse identity for `A₆` near `0` when `w > 0`. -/
theorem g6Inv_g6_eventually {w : ℝ} (hw : 0 < w) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g6Inv w (g6 w x) = x := by
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < 2 * x + w ^ 2 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually
      (Ioi_mem_nhds (by nlinarith : (0 : ℝ) < 2 * 0 + w ^ 2))
  filter_upwards [hpos] with x hx
  simp only [g6Inv_apply, g6_apply]
  linear_combination (1 / 2 : ℝ) * Real.sq_sqrt hx.le
/-- Local right inverse identity for `A₆` near `0` when `w > 0`. -/
theorem g6_g6Inv_eventually {w : ℝ} (hw : 0 < w) :
    ∀ᶠ y in 𝓝 (0 : ℝ), g6 w (g6Inv w y) = y := by
  have hpos : ∀ᶠ y in 𝓝 (0 : ℝ), (0 : ℝ) < y + w :=
    (continuousAt_id.add continuousAt_const).eventually (Ioi_mem_nhds (by simpa using hw))
  filter_upwards [hpos] with y hy
  simp only [g6_apply, g6Inv_apply]
  rw [show 2 * ((1 / 2 : ℝ) * y ^ 2 + w * y) + w ^ 2 = (y + w) ^ 2 by ring,
    Real.sqrt_sq hy.le]; ring
/-- Higher-order derivatives of `g6Inv w` at `0`: `w` at order `1`, `1` at order `2`, and `0`
thereafter. -/
theorem iteratedDeriv_g6Inv_zero (w : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g6Inv w) 0 = if j = 1 then w else if j = 2 then 1 else 0 := by
  have h1 : deriv (g6Inv w) = fun x : ℝ ↦ x + w := by
    ext x
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd := ((hsq.const_mul (1 / 2 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul w)).deriv
    rw [show g6Inv w = fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 + w * u from funext (g6Inv_apply w), hd]
    ring
  have h2 : deriv (deriv (g6Inv w)) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext x; rw [h1]; exact ((hasDerivAt_id x).add_const w).deriv
  rcases j with _ | _ | _ | r
  · omega
  · rw [iteratedDeriv_one, h1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h2]; simp
  · rw [iteratedDeriv_succ', h1, iteratedDeriv_succ', ← h1, h2,
      iteratedDeriv_const_of_pos (Nat.succ_pos r)]
    simp [show r + 3 ≠ 2 by omega]
/-- Derivative matching up to order `N` for expansion `A₆` when `w > 0`. -/
theorem matchesDerivsUpTo_A6 {w : ℝ} (hw : 0 < w) {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f (g6 w) (g6Inv w) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf ((contDiffAt_g6 hw.ne').of_le (by simp))
    ((contDiffAt_g6Inv w).of_le (by simp)) (g6_zero hw) (g6Inv_zero w) (g6Inv_g6_eventually hw)
/-- Closed-form partial sum for expansion `A₆`. -/
theorem gSeriesPartialSum_A6 {w : ℝ} (hw : w ≠ 0) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g6 w) (g6Inv w) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 *
          (((2 : ℝ) ^ (n - k))⁻¹ * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (k.choose (n - k) : ℝ) * w ^ (2 * (k : ℤ) - (n : ℤ)))) *
        (g6 w x) ^ n := by
  refine gSeriesPartialSum_congr_bell f (g6 w) (g6Inv w) N x fun n _ k hk ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ if j = 1 then w else if j = 2 then 1 else 0)
    (fun m hm _ ↦ iteratedDeriv_g6Inv_zero w hm), bell_A6 hw (Finset.mem_Icc.mp hk).2]

/-- Sign-branch repair of the `A₆` kernel for negative parameters `w < 0`:
`g6Neg w x = -√(2x + w²) - w`. -/
noncomputable def g6Neg (w x : ℝ) : ℝ := -Real.sqrt (2 * x + w ^ 2) - w
/-- Definitional simplification for `g6Neg`. -/
@[simp] theorem g6Neg_apply (w x : ℝ) : g6Neg w x = -Real.sqrt (2 * x + w ^ 2) - w := by rfl
/-- The negative-branch kernel `g6Neg w` vanishes at `0` for `w < 0`. -/
theorem g6Neg_zero {w : ℝ} (hw : w < 0) : g6Neg w 0 = 0 := by
  simp only [g6Neg_apply, mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hw]; ring
/-- The first derivative of `g6Neg w` at `0` equals `1 / w` for `w < 0`. -/
theorem deriv_g6Neg_zero {w : ℝ} (hw : w < 0) : deriv (g6Neg w) 0 = 1 / w := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + w ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add_const (w ^ 2)
  have hsqrt := ((hlin.sqrt (by nlinarith : 2 * (0 : ℝ) + w ^ 2 ≠ 0)).fun_neg.sub_const w).deriv
  rw [show g6Neg w = fun x : ℝ ↦ -Real.sqrt (2 * x + w ^ 2) - w from funext (g6Neg_apply w), hsqrt]
  simp only [mul_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hw]
  have hw0 : w ≠ 0 := hw.ne; field_simp [hw0]
/-- The negative-branch kernel `g6Neg w` is smooth at `0` whenever `w ≠ 0`. -/
theorem contDiffAt_g6Neg {w : ℝ} (hw : w ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (g6Neg w) 0 := by
  rw [show g6Neg w = fun x : ℝ ↦ -Real.sqrt (2 * x + w ^ 2) - w from funext (g6Neg_apply w)]
  exact ((Real.contDiffAt_sqrt (x := 2 * (0 : ℝ) + w ^ 2) (by simp [hw])).comp 0
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)).neg.sub contDiffAt_const
/-- Local left inverse identity for the negative-branch repair `g6Neg` near `0`. -/
theorem g6Inv_g6Neg_eventually {w : ℝ} (hw : w < 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g6Inv w (g6Neg w x) = x := by
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < 2 * x + w ^ 2 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually
      (Ioi_mem_nhds (by nlinarith : (0 : ℝ) < 2 * 0 + w ^ 2))
  filter_upwards [hpos] with x hx
  simp only [g6Inv_apply, g6Neg_apply]
  linear_combination (1 / 2 : ℝ) * Real.sq_sqrt hx.le
/-- Local right inverse identity for the negative-branch repair `g6Neg` near `0`. -/
theorem g6Neg_g6Inv_eventually {w : ℝ} (hw : w < 0) :
    ∀ᶠ y in 𝓝 (0 : ℝ), g6Neg w (g6Inv w y) = y := by
  have hneg : ∀ᶠ y in 𝓝 (0 : ℝ), y + w < 0 :=
    (continuousAt_id.add continuousAt_const).eventually (Iio_mem_nhds (by simpa using hw))
  filter_upwards [hneg] with y hy
  simp only [g6Neg_apply, g6Inv_apply]
  rw [show 2 * ((1 / 2 : ℝ) * y ^ 2 + w * y) + w ^ 2 = (y + w) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_neg hy]; ring
/-- Derivative matching up to order `N` for the negative-branch repair of `A₆` when `w < 0`. -/
theorem matchesDerivsUpTo_A6_neg {w : ℝ} (hw : w < 0) {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f (g6Neg w) (g6Inv w) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf ((contDiffAt_g6Neg hw.ne).of_le (by simp))
    ((contDiffAt_g6Inv w).of_le (by simp)) (g6Neg_zero hw) (g6Inv_zero w)
    (g6Inv_g6Neg_eventually hw)
/-- Closed-form partial sum for the negative-branch repair of `A₆`. -/
theorem gSeriesPartialSum_A6_neg {w : ℝ} (hw : w ≠ 0) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g6Neg w) (g6Inv w) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 *
          (((2 : ℝ) ^ (n - k))⁻¹ * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (k.choose (n - k) : ℝ) * w ^ (2 * (k : ℤ) - (n : ℤ)))) *
        (g6Neg w x) ^ n := by
  refine gSeriesPartialSum_congr_bell f (g6Neg w) (g6Inv w) N x fun n _ k hk ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ if j = 1 then w else if j = 2 then 1 else 0)
    (fun m hm _ ↦ iteratedDeriv_g6Inv_zero w hm), bell_A6 hw (Finset.mem_Icc.mp hk).2]

/-! ### Expansion A₇: Quadratic Polynomial Expansion -/

/-- The kernel `g7 α β` vanishes at `0`. -/
theorem g7_zero (α β : ℝ) : g7 α β 0 = 0 := by simp
/-- The inverse kernel `g7Inv α β` vanishes at `0`. -/
theorem g7Inv_zero (α β : ℝ) : g7Inv α β 0 = 0 := by simp
/-- The first derivative of `g7 α β` at `0` equals `2 √α / β`. -/
theorem deriv_g7_zero (α β : ℝ) : deriv (g7 α β) 0 = 2 * Real.sqrt α / β := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd :=
    ((hsq.fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.sqrt α))).div_const β).deriv
  rw [show g7 α β = fun x : ℝ ↦ (x ^ 2 + 2 * Real.sqrt α * x) / β from funext (g7_apply α β), hd]
  simp
/-- The first derivative of `g7 α β` at `0` is nonzero for `α > 0` and `β ≠ 0`. -/
theorem deriv_g7_zero_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    deriv (g7 α β) 0 ≠ 0 := by
  rw [deriv_g7_zero]
  exact div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hα).ne') hβ
/-- The kernel `g7 α β` is smooth at `0`. -/
theorem contDiffAt_g7 (α β : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g7 α β) 0 := by
  rw [show g7 α β = fun x : ℝ ↦ (x ^ 2 + 2 * Real.sqrt α * x) / β from funext (g7_apply α β)]
  exact ((contDiffAt_id.pow 2).add (contDiffAt_const.mul contDiffAt_id)).div_const β
/-- The inverse kernel `g7Inv α β` is smooth at `0` when `α > 0`. -/
theorem contDiffAt_g7Inv {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (g7Inv α β) 0 := by
  rw [show g7Inv α β = fun x : ℝ ↦ Real.sqrt (α + β * x) - Real.sqrt α from
    funext (g7Inv_apply α β)]
  exact ((Real.contDiffAt_sqrt (x := α + β * (0 : ℝ)) (by simp [hα.ne'])).comp 0
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).sub contDiffAt_const
/-- Local left inverse identity for `A₇` near `0`. -/
theorem g7Inv_g7_eventually {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), g7Inv α β (g7 α β x) = x := by
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), (0 : ℝ) < x + Real.sqrt α :=
    (continuousAt_id.add continuousAt_const).eventually
      (Ioi_mem_nhds (by simpa using Real.sqrt_pos.mpr hα))
  filter_upwards [hpos] with x hx
  simp only [g7Inv_apply, g7_apply]
  have hsq : α + β * ((x ^ 2 + 2 * Real.sqrt α * x) / β) = (x + Real.sqrt α) ^ 2 := by
    rw [mul_div_cancel₀ _ hβ]; linear_combination -Real.sq_sqrt hα.le
  rw [hsq, Real.sqrt_sq hx.le]; ring
/-- Local right inverse identity for `A₇` near `0`. -/
theorem g7_g7Inv_eventually {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : ℝ), g7 α β (g7Inv α β y) = y := by
  have hpos : ∀ᶠ y in 𝓝 (0 : ℝ), (0 : ℝ) < α + β * y :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Ioi_mem_nhds (by simpa using hα))
  filter_upwards [hpos] with y hy
  simp only [g7_apply, g7Inv_apply]
  have hnum : (Real.sqrt (α + β * y) - Real.sqrt α) ^ 2 +
      2 * Real.sqrt α * (Real.sqrt (α + β * y) - Real.sqrt α) = β * y := by
    linear_combination Real.sq_sqrt hy.le - Real.sq_sqrt hα.le
  rw [hnum, mul_div_cancel_left₀ _ hβ]
/-- Higher-order derivatives of `g7Inv α β` at `0`. -/
theorem iteratedDeriv_g7Inv_zero {α : ℝ} (hα : 0 < α) (β : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g7Inv α β) 0 =
      α ^ ((1 / 2 : ℝ) - (j : ℝ)) * β ^ j *
        ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ)) := by
  rw [show g7Inv α β = fun t : ℝ ↦ (α + β * t) ^ (1 / 2 : ℝ) - Real.sqrt α from by
    ext t; simp [g7Inv_apply, Real.sqrt_eq_rpow],
    iteratedDeriv_affine_rpow_sub_const_zero α β (1 / 2 : ℝ) (Real.sqrt α) hα hj,
    d7_eq_sqrt_mul_descPochhammer hα β j, Real.sqrt_eq_rpow, Real.rpow_sub hα,
    Real.rpow_natCast, div_pow]; ring
/-- Derivative matching up to order `N` for expansion `A₇`. -/
theorem matchesDerivsUpTo_A7 {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f (g7 α β) (g7Inv α β) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf ((contDiffAt_g7 α β).of_le (by simp))
    ((contDiffAt_g7Inv hα β).of_le (by simp)) (g7_zero α β) (g7Inv_zero α β)
    (g7Inv_g7_eventually hα hβ)
/-- Closed-form partial sum for expansion `A₇`. -/
theorem gSeriesPartialSum_A7 {α : ℝ} (hα : 0 < α) (β : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g7 α β) (g7Inv α β) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 *
          ((-1 : ℝ) ^ (n + k) * ((Int.doubleFactorial (2 * ((n - k : ℕ) : ℤ) - 1) : ℝ) /
            α ^ ((n : ℝ) - (k : ℝ) / 2)) * (β / 2) ^ n *
            ((2 * n - k - 1).choose (2 * (n - k)) : ℝ))) *
        (g7 α β x) ^ n := by
  refine gSeriesPartialSum_congr_bell f (g7 α β) (g7Inv α β) N x fun n _ k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ α ^ ((1 / 2 : ℝ) - (j : ℝ)) * β ^ j *
      ∏ i ∈ Finset.Icc 1 j, ((i : ℝ) + 1 / 2 - (j : ℝ)))
    (fun m hm _ ↦ iteratedDeriv_g7Inv_zero hα β hm), bell_A7 hα hk.1 hk.2]

/-! ### Expansion A₈: Reciprocal Square-Root Expansion -/

/-- The kernel `g8` vanishes at `0`. -/
theorem g8_zero : g8 0 = 0 := by simp
/-- The inverse kernel `g8Inv` vanishes at `0`. -/
theorem g8Inv_zero : g8Inv 0 = 0 := by simp
/-- The first derivative of `g8` at `0` equals `1 / 2`. -/
theorem deriv_g8_zero : deriv g8 0 = 1 / 2 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
  have hinv := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
    ((hlin.sqrt (by norm_num)).inv (by norm_num))).deriv
  change deriv (fun x : ℝ ↦ 1 - (Real.sqrt (x + 1))⁻¹) 0 = _ at hinv
  rw [show g8 = fun x : ℝ ↦ 1 - (Real.sqrt (x + 1))⁻¹ from by ext x; simp [g8_apply, one_div],
    hinv]; simp
/-- The first derivative of `g8` at `0` is nonzero. -/
theorem deriv_g8_zero_ne_zero : deriv g8 0 ≠ 0 := by rw [deriv_g8_zero]; norm_num
/-- The kernel `g8` is smooth at `0`. -/
theorem contDiffAt_g8 : ContDiffAt ℝ (⊤ : ℕ∞) g8 0 := by
  rw [show g8 = fun x : ℝ ↦ 1 - 1 / Real.sqrt (x + 1) from funext g8_apply]
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.sqrt (x + 1)) 0 :=
    (Real.contDiffAt_sqrt (x := (0 : ℝ) + 1) (by norm_num)).comp 0
      (contDiffAt_id.add contDiffAt_const)
  exact contDiffAt_const.sub (contDiffAt_const.div hsqrt (by norm_num))
/-- The inverse kernel `g8Inv` is smooth at `0`. -/
theorem contDiffAt_g8Inv : ContDiffAt ℝ (⊤ : ℕ∞) g8Inv 0 := by
  rw [show g8Inv = fun x : ℝ ↦ 1 / (x - 1) ^ 2 - 1 from funext g8Inv_apply]
  exact (contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).pow 2) (by norm_num)).sub
    contDiffAt_const
/-- Local left inverse identity for `A₈` near `0`. -/
theorem g8Inv_g8_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g8Inv (g8 x) = x := by
  filter_upwards [ev_pos_one_add] with x hx
  simp only [g8Inv_apply, g8_apply]
  rw [show 1 - 1 / Real.sqrt (x + 1) - 1 = -(1 / Real.sqrt (x + 1)) by ring,
    neg_sq, div_pow, one_pow, Real.sq_sqrt hx.le, one_div_one_div]; ring
/-- Local right inverse identity for `A₈` near `0`. -/
theorem g8_g8Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g8 (g8Inv y) = y := by
  filter_upwards [ev_pos_one_sub] with y hy
  simp only [g8_apply, g8Inv_apply]
  have hsq : 1 / (y - 1) ^ 2 - 1 + 1 = (1 / (1 - y)) ^ 2 := by
    rw [sub_add_cancel, show (y - 1) ^ 2 = (1 - y) ^ 2 by ring, div_pow, one_pow]
  rw [hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (1 - y)), one_div_one_div]; ring
/-- Higher-order derivatives of `g8Inv` at `0` equal `(j + 1)!`. -/
theorem iteratedDeriv_g8Inv_zero {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g8Inv 0 = ((j + 1).factorial : ℝ) := by
  have hev : g8Inv =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (1 + (-1 : ℝ) * t) ^ (-2 : ℝ) - 1 := by
    filter_upwards [ev_pos_one_sub] with t _
    simp only [g8Inv_apply]
    rw [show 1 + (-1 : ℝ) * t = 1 - t by ring,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (1 - t) ^ (2 : ℤ) = (t - 1) ^ 2 by norm_cast; ring, one_div]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_affine_rpow_sub_const_zero 1 (-1) (-2) 1 one_pos hj,
    Real.one_rpow, mul_one, neg_one_pow_mul_descPochhammer_neg_two]
/-- Derivative matching up to order `N` for expansion `A₈`. -/
theorem matchesDerivsUpTo_A8 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g8 g8Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g8.of_le (by simp))
    (contDiffAt_g8Inv.of_le (by simp)) g8_zero g8Inv_zero g8Inv_g8_eventually
/-- Closed-form partial sum for expansion `A₈`. -/
theorem gSeriesPartialSum_A8 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g8 g8Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 * (((n.factorial : ℝ) / (k.factorial : ℝ)) *
          ∑ l ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - l) * (k.choose l : ℝ) * ((n + 2 * l - 1).choose n : ℝ))) *
        (g8 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g8 g8Inv N x fun n _ k hk ↦ ?_
  rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ ((j + 1).factorial : ℝ))
    (fun m hm _ ↦ iteratedDeriv_g8Inv_zero hm), bell_A8 (Finset.mem_Icc.mp hk).1]

/-! ### Expansion A₉: Algebraic-Fraction Expansion -/

/-- Rationalized global representation of `g9` eliminating the removable singularity at `0`. -/
theorem g9_eq_div (x : ℝ) : g9 x = 2 * x / (1 + Real.sqrt (4 * x ^ 2 + 1)) := by
  rw [g9_def]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    have hden : 1 + Real.sqrt (4 * x ^ 2 + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hx) hden]
    linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * x ^ 2 + 1)
/-- The removed-singularity expression for `g9` tends to `0` as `x → 0` along `x ≠ 0`. -/
theorem tendsto_g9_zero :
    Tendsto (fun x : ℝ ↦ (-1 + Real.sqrt (4 * x ^ 2 + 1)) / (2 * x)) (𝓝[≠] 0) (𝓝 0) := by
  have hev : (fun x : ℝ ↦ (-1 + Real.sqrt (4 * x ^ 2 + 1)) / (2 * x)) =ᶠ[𝓝[≠] 0]
      fun x : ℝ ↦ 2 * x / (1 + Real.sqrt (4 * x ^ 2 + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    rw [← g9_eq_div, g9_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun x : ℝ ↦ 2 * x / (1 + Real.sqrt (4 * x ^ 2 + 1))) 0 := by
    refine (continuousAt_const.mul continuousAt_id).div ?_ (by positivity)
    exact continuousAt_const.add ((Real.continuous_sqrt.continuousAt).comp
      ((continuousAt_const.mul (continuousAt_id.pow 2)).add continuousAt_const))
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
/-- The inverse kernel `g9Inv` vanishes at `0`. -/
theorem g9Inv_zero : g9Inv 0 = 0 := by simp
/-- The first derivative of `g9` at `0` equals `1`. -/
theorem deriv_g9_zero : deriv g9 0 = 1 := by
  rw [show g9 = fun x : ℝ ↦ 2 * x / (1 + Real.sqrt (4 * x ^ 2 + 1)) from funext g9_eq_div]
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hden := (((hsq.const_mul (4 : ℝ)).add_const 1).sqrt (by norm_num)).const_add 1
  rw [(hnum.fun_div hden (by norm_num)).deriv]; norm_num
/-- The first derivative of `g9` at `0` is nonzero. -/
theorem deriv_g9_zero_ne_zero : deriv g9 0 ≠ 0 := by rw [deriv_g9_zero]; norm_num
/-- The kernel `g9` is smooth at `0`. -/
theorem contDiffAt_g9 : ContDiffAt ℝ (⊤ : ℕ∞) g9 0 := by
  rw [show g9 = fun x : ℝ ↦ 2 * x / (1 + Real.sqrt (4 * x ^ 2 + 1)) from funext g9_eq_div]
  have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 + Real.sqrt (4 * x ^ 2 + 1)) 0 :=
    contDiffAt_const.add ((Real.contDiffAt_sqrt (x := 4 * (0 : ℝ) ^ 2 + 1) (by norm_num)).comp 0
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const))
  exact (contDiffAt_const.mul contDiffAt_id).div hden (by norm_num)
/-- The inverse kernel `g9Inv` is smooth at `0`. -/
theorem contDiffAt_g9Inv : ContDiffAt ℝ (⊤ : ℕ∞) g9Inv 0 := by
  rw [show g9Inv = fun x : ℝ ↦ x / (1 - x ^ 2) from funext g9Inv_apply]
  exact contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_id.pow 2)) (by norm_num)
/-- Local left inverse identity for `A₉` (in fact global on `ℝ`). -/
theorem g9Inv_g9_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), g9Inv (g9 x) = x := by
  refine Eventually.of_forall fun x ↦ ?_
  rw [g9Inv_apply, g9_eq_div]
  set s : ℝ := Real.sqrt (4 * x ^ 2 + 1)
  have hs1 : 1 + s ≠ 0 := by positivity
  have hden : 1 - (2 * x / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp [hs1]; linear_combination Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * x ^ 2 + 1)
  rw [hden]; field_simp [hs1]
/-- Local right inverse identity for `A₉` near `0`. -/
theorem g9_g9Inv_eventually : ∀ᶠ y in 𝓝 (0 : ℝ), g9 (g9Inv y) = y := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [g9_eq_div, g9Inv_apply]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hrad : 4 * (y / (1 - y ^ 2)) ^ 2 + 1 = ((1 + y ^ 2) / (1 - y ^ 2)) ^ 2 := by
    field_simp [h1y.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 + y ^ 2) / (1 - y ^ 2)),
    show 1 + (1 + y ^ 2) / (1 - y ^ 2) = 2 / (1 - y ^ 2) by field_simp [h1y.ne']; ring]
  field_simp [h1y.ne']
/-- Higher-order derivatives of `g9Inv` at `0` equal `j!` for odd `j` and `0` for even `j`. -/
theorem iteratedDeriv_g9Inv_zero (j : ℕ) :
    iteratedDeriv j g9Inv 0 = if Odd j then (j.factorial : ℝ) else 0 := by
  have hev : g9Inv =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        ((1 + (-1 : ℝ) * t) ^ (-1 : ℝ) - (1 + (1 : ℝ) * t) ^ (-1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    simp only [g9Inv_apply]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1s : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    rw [show 1 + (-1 : ℝ) * t = 1 - t by ring, show 1 + (1 : ℝ) * t = 1 + t by ring,
      Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [h1m, h1p, h1s]; ring
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have hcd1 : ContDiffAt ℝ j (fun t : ℝ ↦ (1 + (-1 : ℝ) * t) ^ (-1 : ℝ)) 0 :=
    (Real.contDiffAt_rpow_const_of_ne (x := 1 + (-1 : ℝ) * 0) (p := (-1 : ℝ))
      (by norm_num)).comp 0 (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  have hcd2 : ContDiffAt ℝ j (fun t : ℝ ↦ (1 + (1 : ℝ) * t) ^ (-1 : ℝ)) 0 :=
    (Real.contDiffAt_rpow_const_of_ne (x := 1 + (1 : ℝ) * 0) (p := (-1 : ℝ))
      (by norm_num)).comp 0 (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  change (1 / 2 : ℝ) * iteratedDeriv j
    ((fun t : ℝ ↦ (1 + (-1 : ℝ) * t) ^ (-1 : ℝ)) -
      (fun t : ℝ ↦ (1 + (1 : ℝ) * t) ^ (-1 : ℝ))) 0 = _
  rw [iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_affine_rpow_zero 1 (-1) (-1) one_pos j,
    iteratedDeriv_affine_rpow_zero 1 1 (-1) one_pos j, Real.one_rpow, mul_one, one_pow, one_mul,
    neg_one_pow_mul_descPochhammer_neg_one]
  have hdp : (descPochhammer ℝ j).eval (-1 : ℝ) = (-1 : ℝ) ^ j * (j.factorial : ℝ) := by
    have h := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ j * z) (neg_one_pow_mul_descPochhammer_neg_one j)
    rw [← mul_assoc, ← pow_add, show j + j = 2 * j by omega, pow_mul] at h; simpa using h
  rw [hdp]
  by_cases hodd : Odd j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), hodd.neg_one_pow]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd),
      (Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring
/-- Derivative matching up to order `N` for expansion `A₉`. -/
theorem matchesDerivsUpTo_A9 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g9 g9Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g9.of_le (by simp))
    (contDiffAt_g9Inv.of_le (by simp)) g9_zero g9Inv_zero g9Inv_g9_eventually
/-- Closed-form partial sum for expansion `A₉`. -/
theorem gSeriesPartialSum_A9 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g9 g9Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f 0 *
          (((1 + (-1 : ℝ) ^ (n + k)) / 2) * ((n.factorial : ℝ) / (k.factorial : ℝ)) *
            (((n + k) / 2 - 1).choose (k - 1) : ℝ))) *
        (g9 x) ^ n := by
  refine gSeriesPartialSum_congr_bell f g9 g9Inv N x fun n _ k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ if Odd j then (j.factorial : ℝ) else 0)
    (fun m _ _ ↦ iteratedDeriv_g9Inv_zero m), bell_A9 hk.1 hk.2]

end

end Papers.arxiv_2211_13256
