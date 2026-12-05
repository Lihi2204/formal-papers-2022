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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Analytic Expansions `A₁₀` through `A₁₃` and the `A₁₀` Erratum

This module verifies the analytic kernel properties, inverse identities, derivative sequences,
derivative-matching theorems, and closed-form partial sums for expansions `A₁₀`–`A₁₃` of
Andrej Liptaj, *Approximation by Power Series of Functions* (`arXiv:2211.13256v1`,
`gPowers.tex:199-253`), under standard Lean axioms.

It also establishes the counterexample to the paper's `w ∈ ℝ \ {0}` domain claim in `A₁₀`
(`gPowers.tex:201`) for `w < 0`, together with the sharp repair on `w > 0`, and proves the
one-sided validity domains for `A₁₁` (`Set.Ici 0`) and `A₁₂` (`Set.Iic 0`).

All declarations live in `namespace Papers.«arxiv-2211.13256»`.
-/

namespace Papers.arxiv_2211_13256

open scoped Topology

/-! ### Shared private utilities -/

private lemma neg_exp_neg_one_lt_mul_exp {t : ℝ} (ht : t ≠ -1) :
    -Real.exp (-1) < t * Real.exp t := by
  have h1 : -(t + 1) + 1 < Real.exp (-(t + 1)) := Real.add_one_lt_exp (fun h ↦ ht (by linarith))
  have h2 : Real.exp (-(t + 1)) * Real.exp t = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp t := Real.exp_pos t
  nlinarith

private lemma neg_exp_neg_one_le_mul_exp (t : ℝ) :
    -Real.exp (-1) ≤ t * Real.exp t := by
  by_cases ht : t = -1
  · subst ht; ring_nf; exact le_rfl
  · exact (neg_exp_neg_one_lt_mul_exp ht).le

private lemma exists_local_inverse_top {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g 0) (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) h 0 ∧ h 0 = 0 ∧
      (∀ᶠ y in 𝓝 0, h (g y) = y) ∧ (∀ᶠ x in 𝓝 0, g (h x) = x) := by
  have hdiff : DifferentiableAt ℝ g 0 := hg.differentiableAt (by simp)
  let u : ℝˣ := Units.mk0 (deriv g 0) hg'
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ u
  have hf' : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) 0 := by
    convert hdiff.hasDerivAt.hasFDerivAt using 1
    ext
    simp [f', u]
  have htop0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hg.localInverse hf' htop0, ?_, ?_, ?_, ?_⟩
  · simpa [hg0] using hg.to_localInverse hf' htop0
  · simpa [hg0] using hg.localInverse_apply_image hf' htop0
  · exact (hg.hasStrictFDerivAt hf' htop0).eventually_left_inverse
  · have h := (hg.hasStrictFDerivAt hf' htop0).eventually_right_inverse
    rw [hg0] at h
    exact h

private lemma contDiffWithinAt_of_left_inv {s : Set ℝ} {g gInv : ℝ → ℝ}
    (hgInv : ContDiffAt ℝ (⊤ : ℕ∞) gInv 0) (hgInv0 : gInv 0 = 0) (hgInv' : deriv gInv 0 ≠ 0)
    (hg0 : g 0 = 0) (hg_cont : ContinuousWithinAt g s 0)
    (hcomp : ∀ᶠ x in 𝓝[s] 0, gInv (g x) = x) :
    ContDiffWithinAt ℝ (⊤ : ℕ∞) g s 0 := by
  obtain ⟨h, hh, hh0, hleft, _⟩ := exists_local_inverse_top hgInv hgInv0 hgInv'
  have hmem : ∀ᶠ x in 𝓝[s] 0, h (gInv (g x)) = g x :=
    hg_cont.tendsto.eventually (by simpa [hg0] using hleft)
  have heq : g =ᶠ[𝓝[s] 0] h := by
    filter_upwards [hmem, hcomp] with x hx1 hx2
    rw [← hx1, hx2]
  exact hh.contDiffWithinAt.congr_of_eventuallyEq heq (hg0.trans hh0.symm)

private lemma contDiffAt_of_left_inv {g gInv : ℝ → ℝ}
    (hgInv : ContDiffAt ℝ (⊤ : ℕ∞) gInv 0) (hgInv0 : gInv 0 = 0) (hgInv' : deriv gInv 0 ≠ 0)
    (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0)
    (hcomp : ∀ᶠ x in 𝓝 0, gInv (g x) = x) :
    ContDiffAt ℝ (⊤ : ℕ∞) g 0 :=
  contDiffWithinAt_univ.mp <|
    contDiffWithinAt_of_left_inv hgInv hgInv0 hgInv' hg0 hg_cont.continuousWithinAt
      (by simpa [nhdsWithin_univ] using hcomp)

private lemma radius_ofScalars_pos_of_norm_le_one {c : ℕ → ℝ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    0 < (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  have hle : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using hc n
  exact lt_of_lt_of_le (by simp) hle

/-! ### 1. Expansion `A₁₀` (`eq:app10`, `gPowers.tex:201-210`) & Erratum 2 -/

private lemma iteratedDeriv_g10Inv_aux (w : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ (w + x - 1) * Real.exp x) =
      fun x : ℝ ↦ (w + x + (j : ℝ) - 1) * Real.exp x := by
  induction j with
  | zero =>
    ext x
    simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h1 : HasDerivAt (fun t : ℝ ↦ w + t + (j : ℝ) - 1) 1 x :=
      (((hasDerivAt_id x).const_add w).add_const (j : ℝ)).sub_const (1 : ℝ)
    have hmul : HasDerivAt (fun t : ℝ ↦ (w + t + (j : ℝ) - 1) * Real.exp t)
        (1 * Real.exp x + (w + x + (j : ℝ) - 1) * Real.exp x) x :=
      h1.mul (Real.hasDerivAt_exp x)
    rw [hmul.deriv]
    push_cast
    ring

public section

/-- Erratum 2 (`eq:app10`, `gPowers.tex:201`): for any `w < 0`, the argument of `Real.lambertW`
in `g10 w 0` lies strictly above `-exp(-1)`, yet `g10 w 0 > 0` (so `g10 w 0 ≠ 0` and `g10 w`
cannot serve as a zero-fixing expansion kernel at `0`). -/
theorem erratum_A10_neg_counterexample {w : ℝ} (hw : w < 0) :
    -Real.exp (-1) < Real.exp (w - 1) * (w + 0 - 1) ∧ 0 < g10 w 0 := by
  have harg : -Real.exp (-1) < Real.exp (w - 1) * (w + 0 - 1) := by
    have h := neg_exp_neg_one_lt_mul_exp (t := w - 1) (by linarith)
    linarith [mul_comm (w - 1) (Real.exp (w - 1))]
  refine ⟨harg, ?_⟩
  rw [g10_apply]
  have hW : -1 < Real.lambertW (Real.exp (w - 1) * (w + 0 - 1)) :=
    Real.lambertW_neg_one_lt harg
  linarith

/-- Concrete witness for Erratum 2 at `w = -1 ∈ ℝ \ {0}`: `g10 (-1) 0 ≠ 0`. -/
theorem erratum_A10_counterexample :
    (-1 : ℝ) ≠ 0 ∧ -Real.exp (-1) < Real.exp (-1 - 1) * (-1 + 0 - 1) ∧ g10 (-1) 0 ≠ 0 := by
  have ⟨harg, hpos⟩ := erratum_A10_neg_counterexample (w := -1) (by norm_num)
  exact ⟨by norm_num, harg, ne_of_gt hpos⟩

/-- For `w > 0`, the `A₁₀` kernel fixes `0`. -/
theorem g10_zero {w : ℝ} (hw : 0 < w) : g10 w 0 = 0 := by
  rw [g10_apply, show Real.exp (w - 1) * (w + 0 - 1) = (w - 1) * Real.exp (w - 1) by ring,
    Real.lambertW_mul_exp_self (by linarith)]
  ring

/-- The inverse kernel `g10Inv w` fixes `0` for all `w : ℝ`. -/
theorem g10Inv_zero (w : ℝ) : g10Inv w 0 = 0 := by
  simp [g10Inv_apply]

/-- `g10Inv w` is smooth at `0` for all `w : ℝ`. -/
theorem contDiffAt_g10Inv (w : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (g10Inv w) 0 := by
  have heq : g10Inv w = fun x : ℝ ↦ (w + x - 1) * Real.exp x + 1 - w := funext (g10Inv_apply w)
  rw [heq]
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ w + x - 1) 0 :=
    (contDiffAt_const.add contDiffAt_id).sub contDiffAt_const
  exact ((h1.mul (Real.contDiff_exp.contDiffAt.of_le le_top)).add contDiffAt_const).sub
    contDiffAt_const

/-- Exact derivative sequence of `g10Inv w` at `0`: `(g10Inv w)^{(j)}(0) = w + j - 1` for `j ≥ 1`
(`gPowers.tex:205`). -/
theorem iteratedDeriv_g10Inv (w : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j (g10Inv w) 0 = w + (j : ℝ) - 1 := by
  have heq : g10Inv w = (fun x : ℝ ↦ (w + x - 1) * Real.exp x) + fun _ : ℝ ↦ 1 - w := by
    ext x
    simp only [g10Inv_apply, Pi.add_apply]
    ring
  rw [heq]
  have h1 : ContDiffAt ℝ j (fun x : ℝ ↦ (w + x - 1) * Real.exp x) 0 := by
    have ha : ContDiffAt ℝ j (fun x : ℝ ↦ w + x - 1) 0 :=
      (contDiffAt_const.add contDiffAt_id).sub contDiffAt_const
    exact ha.mul (Real.contDiff_exp.contDiffAt.of_le le_top)
  rw [iteratedDeriv_add h1 contDiffAt_const, iteratedDeriv_const,
    ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, iteratedDeriv_g10Inv_aux]
  simp

/-- For `w > 0`, `g10 w (g10Inv w y) = y` in a neighborhood of `0`. -/
theorem g10_g10Inv_eventually {w : ℝ} (hw : 0 < w) :
    ∀ᶠ y in 𝓝 0, g10 w (g10Inv w y) = y := by
  filter_upwards [Ioi_mem_nhds (show -w < (0 : ℝ) by linarith)] with y hy
  rw [g10_apply, g10Inv_apply]
  have harg : Real.exp (w - 1) * (w + ((w + y - 1) * Real.exp y + 1 - w) - 1) =
      (w + y - 1) * Real.exp (w + y - 1) := by
    have hexp : Real.exp (w - 1) * Real.exp y = Real.exp (w + y - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (w - 1) * (w + ((w + y - 1) * Real.exp y + 1 - w) - 1)
        = (w + y - 1) * (Real.exp (w - 1) * Real.exp y) := by ring
      _ = (w + y - 1) * Real.exp (w + y - 1) := by rw [hexp]
  rw [harg, Real.lambertW_mul_exp_self (by linarith [Set.mem_Ioi.mp hy])]
  ring

/-- For `w > 0`, `g10Inv w (g10 w x) = x` in a neighborhood of `0`. -/
theorem g10Inv_g10_eventually {w : ℝ} (hw : 0 < w) :
    ∀ᶠ x in 𝓝 0, g10Inv w (g10 w x) = x := by
  have harg0 : -Real.exp (-1) < Real.exp (w - 1) * (w + 0 - 1) := by
    have h := neg_exp_neg_one_lt_mul_exp (t := w - 1) (by linarith)
    linarith [mul_comm (w - 1) (Real.exp (w - 1))]
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (w - 1) * (w + x - 1)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).sub continuousAt_const)
  filter_upwards [hcont.eventually (Ioi_mem_nhds harg0)] with x hx
  rw [g10Inv_apply, g10_apply]
  set u : ℝ := Real.exp (w - 1) * (w + x - 1)
  set W : ℝ := Real.lambertW u
  have hW : W * Real.exp W = u := Real.lambertW_mul_exp (le_of_lt hx)
  have hexp : Real.exp (W + 1 - w) = Real.exp W * Real.exp (1 - w) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp (w - 1) * Real.exp (1 - w) = 1 := by
    rw [← Real.exp_add, show w - 1 + (1 - w) = 0 by ring, Real.exp_zero]
  calc (w + (W + 1 - w) - 1) * Real.exp (W + 1 - w) + 1 - w
      = (W * Real.exp W) * Real.exp (1 - w) + 1 - w := by rw [hexp]; ring
    _ = (Real.exp (w - 1) * Real.exp (1 - w)) * (w + x - 1) + 1 - w := by
        rw [hW]; simp only [u]; ring
    _ = x := by rw [hcancel]; ring

/-- For `w > 0`, `g10 w` is smooth at `0`. -/
theorem contDiffAt_g10 {w : ℝ} (hw : 0 < w) : ContDiffAt ℝ (⊤ : ℕ∞) (g10 w) 0 := by
  have harg0 : -Real.exp (-1) < Real.exp (w - 1) * (w + 0 - 1) := by
    have h := neg_exp_neg_one_lt_mul_exp (t := w - 1) (by linarith)
    linarith [mul_comm (w - 1) (Real.exp (w - 1))]
  have hcont_u : ContinuousAt (fun x : ℝ ↦ Real.exp (w - 1) * (w + x - 1)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).sub continuousAt_const)
  have hcont_W : ContinuousAt (fun x : ℝ ↦ Real.lambertW (Real.exp (w - 1) * (w + x - 1))) 0 :=
    ContinuousAt.comp (g := Real.lambertW) (f := fun x : ℝ ↦ Real.exp (w - 1) * (w + x - 1))
      (Real.continuousAt_lambertW harg0) hcont_u
  have hcont_g10 : ContinuousAt (g10 w) 0 := by
    have heq : g10 w = fun x : ℝ ↦ Real.lambertW (Real.exp (w - 1) * (w + x - 1)) + 1 - w :=
      funext (g10_apply w)
    rw [heq]
    exact (hcont_W.add continuousAt_const).sub continuousAt_const
  have hderiv : deriv (g10Inv w) 0 ≠ 0 := by
    have h1 := iteratedDeriv_g10Inv w (j := 1) le_rfl
    rw [iteratedDeriv_one] at h1
    push_cast at h1
    linarith
  exact contDiffAt_of_left_inv (contDiffAt_g10Inv w) (g10Inv_zero w) hderiv (g10_zero hw)
    hcont_g10 (g10Inv_g10_eventually hw)

/-- Derivative matching up to order `N` for expansion `A₁₀` (`eq:app10`, `w > 0`). -/
theorem matchesDerivsUpTo_A10 {w : ℝ} (hw : 0 < w) {N : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f (g10 w) (g10Inv w) N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf ((contDiffAt_g10 hw).of_le (by simp))
    ((contDiffAt_g10Inv w).of_le (by simp)) (g10_zero hw) (g10Inv_zero w)
    (g10Inv_g10_eventually hw)

/-- Closed-form partial sum for expansion `A₁₀` (`eq:app10`, `gPowers.tex:201-210`). -/
theorem gSeriesPartialSum_A10 (w : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f (g10 w) (g10Inv w) N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              ((k : ℝ) ^ (n - k) * (n.choose k : ℝ) *
                ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
                  (∑ q ∈ Finset.range (n - k + 1),
                    ((-1 : ℝ) ^ q / (k : ℝ) ^ q) * ((n - k).choose q : ℝ) *
                      ((Nat.stirlingSecond (l + q) l : ℝ) / ((l + q).choose l : ℝ))) *
                  (w - 1) ^ l)) *
          (g10 w x) ^ n := by
  rw [gSeriesPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  congr 1
  rw [Combinatorics.incompleteBellPoly_congr (y := fun j ↦ w + (j : ℝ) - 1)
    (fun m hm _ ↦ iteratedDeriv_g10Inv w hm)]
  exact bell_A10 w hk.1 hk.2

end

/-! ### 2. Expansion `A₁₁` (`eq:app11`, `gPowers.tex:212-223`, right neighborhood `Set.Ici 0`) -/

private noncomputable def c11 (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 : ℝ) / ((n + 1 : ℕ) : ℝ)

private lemma radius_c11_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c11).radius := by
  refine radius_ofScalars_pos_of_norm_le_one fun n ↦ ?_
  simp only [c11]
  split_ifs with h0
  · simp
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by positivity)

private lemma g11Inv_eq_ofScalarsSum {x : ℝ} (hx : |x| < 1) :
    g11Inv x = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c11 x := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  by_cases hx0 : x = 0
  · subst hx0
    rw [g11Inv_zero]
    have hzero : (fun n : ℕ ↦ c11 n * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
      ext n
      cases n <;> simp [c11]
    simp only [smul_eq_mul]
    rw [hzero, tsum_zero]
  · have hlog : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
      simpa using Real.hasSum_pow_div_log_of_abs_lt_one hx
    have hshift :
        HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) (-Real.log (1 - x) - x) := by
      convert (hasSum_nat_add_iff' 1).mpr hlog using 1
      simp
    have hdiv := hshift.div_const x
    have hval : (-Real.log (1 - x) - x) / x = g11Inv x := by
      rw [g11Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), sub_div, div_self hx0]
    have hterm : (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2 : ℕ) : ℝ) / x) =
        fun n : ℕ ↦ c11 (n + 1) * x ^ (n + 1) := by
      ext n
      simp only [c11, Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ x (n + 1)]
      field_simp [hx0]
    rw [hval, hterm] at hdiv
    have hfull : HasSum (fun n : ℕ ↦ c11 n * x ^ n) (g11Inv x) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [c11, Finset.sum_range_one] using hdiv
    exact hfull.tsum_eq.symm

private lemma g11Inv_eventuallyEq_ofScalarsSum :
    g11Inv =ᶠ[𝓝 0] FormalMultilinearSeries.ofScalarsSum (E := ℝ) c11 := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hball] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact g11Inv_eq_ofScalarsSum hx

public section

/-- `g11Inv` is smooth at `0`. -/
theorem contDiffAt_g11Inv : ContDiffAt ℝ (⊤ : ℕ∞) g11Inv 0 := by
  have hAnal : AnalyticAt ℝ (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c11) 0 :=
    ((FormalMultilinearSeries.ofScalars ℝ c11).hasFPowerSeriesOnBall
      radius_c11_pos).hasFPowerSeriesAt.analyticAt
  exact hAnal.contDiffAt.congr_of_eventuallyEq g11Inv_eventuallyEq_ofScalarsSum

/-- Removable-singularity limit for `g11Inv` at `0`: `-ln(1 - x) / x - 1 → 0` as `x → 0`
(`eq:app11`, `gPowers.tex:213`). -/
theorem tendsto_g11Inv_zero :
    Filter.Tendsto (fun x : ℝ ↦ -Real.log (1 - x) / x - 1) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Filter.Tendsto g11Inv (𝓝[≠] 0) (𝓝 0) := by
    simpa [g11Inv_zero] using contDiffAt_g11Inv.continuousAt.continuousWithinAt.tendsto
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  rw [g11Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]

/-- Exact derivative sequence of `g11Inv` at `0`: `g11Inv^{(j)}(0) = j! / (j + 1)` for `j ≥ 1`
(`gPowers.tex:216`). -/
theorem iteratedDeriv_g11Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g11Inv 0 = (j.factorial : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  rw [g11Inv_eventuallyEq_ofScalarsSum.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c11 radius_c11_pos j]
  simp [c11, show j ≠ 0 by omega, div_eq_mul_inv]

/-- The `A₁₁` kernel fixes `0`. -/
theorem g11_zero : g11 0 = 0 := by
  rw [g11_apply]
  have harg : -Real.exp (-(0 + 1 : ℝ)) * (0 + 1) = -Real.exp (-1) := by norm_num
  rw [harg, Real.lambertW_neg_exp_neg_one]
  norm_num

/-- For all `x ≥ 0`, `g11Inv (g11 x) = x` (`eq:app11`, `gPowers.tex:213`). -/
theorem g11Inv_g11_of_nonneg {x : ℝ} (hx : 0 ≤ x) : g11Inv (g11 x) = x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [g11_zero, g11Inv_zero]
  set t : ℝ := -(x + 1)
  have ht_lt : t < -1 := by simp only [t]; linarith
  have harg : -Real.exp (-(x + 1)) * (x + 1) = t * Real.exp t := by simp only [t]; ring
  have hgt : -Real.exp (-1) < t * Real.exp t := neg_exp_neg_one_lt_mul_exp (ne_of_lt ht_lt)
  have hu_neg : t * Real.exp t < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos t)
  set w : ℝ := Real.lambertW (t * Real.exp t)
  have hw_gt : -1 < w := Real.lambertW_neg_one_lt hgt
  have hw_neg : w < 0 := by
    by_contra hge
    push Not at hge
    have := (Real.lambertW_nonneg_iff hgt.le).mp hge
    linarith
  have hw_eq : w * Real.exp w = t * Real.exp t := Real.lambertW_mul_exp hgt.le
  set y : ℝ := g11 x
  have hy_eq : y = w / (x + 1) + 1 := by simp only [y, g11_apply, harg, w]
  have hx1 : 0 < x + 1 := by linarith
  have hy_pos : 0 < y := by
    rw [hy_eq]
    have hdiv : -1 < w / (x + 1) := by
      rw [lt_div_iff₀ hx1]; linarith
    linarith
  have h1y : 1 - y = Real.exp (t - w) := by
    rw [hy_eq, Real.exp_sub]
    have hexpw : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    have h1 : 1 - (w / (x + 1) + 1) = -w / (x + 1) := by ring
    rw [h1, div_eq_div_iff hx1.ne' hexpw]
    have hmul : -w * Real.exp w = (x + 1) * Real.exp t := by
      have : -t = x + 1 := by simp only [t]; ring
      linarith [hw_eq, this]
    linarith
  rw [g11Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hy_pos.ne'), h1y, Real.log_exp]
  have hnum : -(t - w) = (x + 1) * y := by
    rw [hy_eq]; simp only [t]; field_simp [hx1.ne']; ring
  rw [hnum, mul_div_cancel_right₀ (x + 1) hy_pos.ne']
  ring

/-- For `-1 < x < 0`, `g11 x = 0`, explaining why `A₁₁` is valid only in the right neighborhood
of `0` (`gPowers.tex:221-223`). -/
theorem g11_eq_zero_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 0) : g11 x = 0 := by
  rw [g11_apply]
  have harg : -Real.exp (-(x + 1)) * (x + 1) = (-(x + 1)) * Real.exp (-(x + 1)) := by ring
  rw [harg, Real.lambertW_mul_exp_self (by linarith [hx.2])]
  have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
  field_simp [hx1]
  ring

/-- `g11` is smooth from the right on `Set.Ici 0` at `0`. -/
theorem contDiffWithinAt_g11_Ici : ContDiffWithinAt ℝ (⊤ : ℕ∞) g11 (Set.Ici 0) 0 := by
  have hcont_u : Continuous (fun x : ℝ ↦ -Real.exp (-(x + 1)) * (x + 1)) :=
    (Real.continuous_exp.comp (continuous_id.add continuous_const).neg).neg.mul
      (continuous_id.add continuous_const)
  have hmaps : Set.MapsTo (fun x : ℝ ↦ -Real.exp (-(x + 1)) * (x + 1))
      (Set.Ici 0) (Set.Ici (-Real.exp (-1))) := by
    intro x _
    have h := neg_exp_neg_one_le_mul_exp (-(x + 1))
    have heq : -Real.exp (-(x + 1)) * (x + 1) = (-(x + 1)) * Real.exp (-(x + 1)) := by ring
    exact Set.mem_Ici.mpr (by linarith)
  have hcont_W : ContinuousWithinAt
      (fun x : ℝ ↦ Real.lambertW (-Real.exp (-(x + 1)) * (x + 1))) (Set.Ici 0) 0 :=
    ContinuousWithinAt.comp (g := Real.lambertW)
      (f := fun x : ℝ ↦ -Real.exp (-(x + 1)) * (x + 1))
      (Real.continuousOn_lambertW _ (hmaps le_rfl)) hcont_u.continuousWithinAt hmaps
  have hcont_g11 : ContinuousWithinAt g11 (Set.Ici 0) 0 := by
    have heq : g11 = fun x : ℝ ↦ Real.lambertW (-Real.exp (-(x + 1)) * (x + 1)) / (x + 1) + 1 :=
      funext g11_apply
    rw [heq]
    exact (hcont_W.div (continuousWithinAt_id.add continuousWithinAt_const) (by norm_num)).add
      continuousWithinAt_const
  have hderiv : deriv g11Inv 0 ≠ 0 := by
    have h1 := iteratedDeriv_g11Inv (j := 1) le_rfl
    rw [iteratedDeriv_one] at h1
    norm_num [h1]
  have hcomp : ∀ᶠ x in 𝓝[Set.Ici 0] 0, g11Inv (g11 x) = x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact g11Inv_g11_of_nonneg hx
  exact contDiffWithinAt_of_left_inv contDiffAt_g11Inv g11Inv_zero hderiv g11_zero hcont_g11 hcomp

/-- One-sided derivative matching up to order `N` on `Set.Ici 0` for expansion `A₁₁`
(`eq:app11`, `gPowers.tex:212-223`). -/
theorem matchesDerivsWithinUpTo_A11 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsWithinUpTo N (Set.Ici 0) f (gSeriesPartialSum f g11 g11Inv N) 0 := by
  refine matchesDerivsWithinUpTo_gSeriesPartialSum (uniqueDiffOn_Ici 0)
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hf (contDiffWithinAt_g11_Ici.of_le (by simp))
    (contDiffAt_g11Inv.of_le (by simp)) g11_zero g11Inv_zero ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact g11Inv_g11_of_nonneg hx

/-- Closed-form partial sum for expansion `A₁₁` (`eq:app11`, `gPowers.tex:212-220`). -/
theorem gSeriesPartialSum_A11 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g11 g11Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              (((-1 : ℝ) ^ (n - k) / (k.factorial : ℝ)) *
                ∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ m * (k.choose m : ℝ) *
                  ((Nat.signedStirlingFirst (n + m) m : ℝ) / ((n + m).choose m : ℝ)))) *
          (g11 x) ^ n := by
  rw [gSeriesPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  congr 1
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ (j.factorial : ℝ) / ((j + 1 : ℕ) : ℝ))
    (fun m hm _ ↦ iteratedDeriv_g11Inv hm)]
  exact bell_A11 hk.2

end

/-! ### 3. Expansion `A₁₂` (`eq:app12`, `gPowers.tex:225-236`, left neighborhood `Set.Iic 0`) -/

private noncomputable def c12 (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 : ℝ) / ((n + 1).factorial : ℝ)

private lemma radius_c12_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c12).radius := by
  refine radius_ofScalars_pos_of_norm_le_one fun n ↦ ?_
  simp only [c12]
  split_ifs with h0
  · simp
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1)) (by positivity)

private lemma g12Inv_eq_ofScalarsSum (x : ℝ) :
    g12Inv x = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c12 x := by
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  by_cases hx0 : x = 0
  · subst hx0
    rw [g12Inv_zero]
    have hzero : (fun n : ℕ ↦ c12 n * (0 : ℝ) ^ n) = fun _ ↦ 0 := by
      ext n
      cases n <;> simp [c12]
    simp only [smul_eq_mul]
    rw [hzero, tsum_zero]
  · have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
      have h := (Real.summable_pow_div_factorial x).hasSum
      have htsum : (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rwa [htsum] at h
    have hshift :
        HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp x - (1 + x)) := by
      have h := (hasSum_nat_add_iff' 2).mpr hexp
      simpa [Finset.sum_range_succ] using h
    have hdiv := hshift.div_const x
    have hval : (Real.exp x - (1 + x)) / x = g12Inv x := by
      rw [g12Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
      field_simp [hx0]
      ring
    have hterm : (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2).factorial : ℝ) / x) =
        fun n : ℕ ↦ c12 (n + 1) * x ^ (n + 1) := by
      ext n
      simp only [c12, Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ x (n + 1)]
      field_simp [hx0]
    rw [hval, hterm] at hdiv
    have hfull : HasSum (fun n : ℕ ↦ c12 n * x ^ n) (g12Inv x) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [c12, Finset.sum_range_one] using hdiv
    exact hfull.tsum_eq.symm

public section

/-- `g12Inv` is smooth at `0`. -/
theorem contDiffAt_g12Inv : ContDiffAt ℝ (⊤ : ℕ∞) g12Inv 0 := by
  have heq : g12Inv = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c12 :=
    funext g12Inv_eq_ofScalarsSum
  rw [heq]
  exact ((FormalMultilinearSeries.ofScalars ℝ c12).hasFPowerSeriesOnBall
    radius_c12_pos).hasFPowerSeriesAt.analyticAt.contDiffAt

/-- Removable-singularity limit for `g12Inv` at `0`: `(exp(x) - 1) / x - 1 → 0` as `x → 0`
(`eq:app12`, `gPowers.tex:227`). -/
theorem tendsto_g12Inv_zero :
    Filter.Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x - 1) (𝓝[≠] 0) (𝓝 0) := by
  have hcont : Filter.Tendsto g12Inv (𝓝[≠] 0) (𝓝 0) := by
    simpa [g12Inv_zero] using contDiffAt_g12Inv.continuousAt.continuousWithinAt.tendsto
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  rw [g12Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]

/-- Exact derivative sequence of `g12Inv` at `0`: `g12Inv^{(j)}(0) = 1 / (j + 1)` for `j ≥ 1`
(`gPowers.tex:230`). -/
theorem iteratedDeriv_g12Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g12Inv 0 = (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  have heq : g12Inv = FormalMultilinearSeries.ofScalarsSum (E := ℝ) c12 :=
    funext g12Inv_eq_ofScalarsSum
  rw [heq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c12 radius_c12_pos j]
  simp only [c12, show j ≠ 0 by omega, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- The `A₁₂` kernel fixes `0`. -/
theorem g12_zero : g12 0 = 0 := by
  rw [g12_apply]
  have harg : -Real.exp (-(1 / (1 + (0 : ℝ)))) / (1 + 0) = -Real.exp (-1) := by norm_num
  rw [harg, Real.lambertW_neg_exp_neg_one]
  norm_num

/-- For all `x ∈ (-1, 0]`, `g12Inv (g12 x) = x` (`eq:app12`, `gPowers.tex:226-227`). -/
theorem g12Inv_g12_of_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-1) 0) : g12Inv (g12 x) = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxneg
  · rw [g12_zero, g12Inv_zero]
  have h1x_pos : 0 < 1 + x := by linarith [hx.1]
  have h1x_lt : 1 + x < 1 := by linarith
  set t : ℝ := -(1 / (1 + x))
  have ht_lt : t < -1 := by
    simp only [t]
    have : 1 < 1 / (1 + x) := (one_lt_div h1x_pos).mpr h1x_lt
    linarith
  have harg : -Real.exp (-(1 / (1 + x))) / (1 + x) = t * Real.exp t := by
    simp only [t]; ring
  have hgt : -Real.exp (-1) < t * Real.exp t := neg_exp_neg_one_lt_mul_exp (ne_of_lt ht_lt)
  set w : ℝ := Real.lambertW (t * Real.exp t)
  have hw_gt : -1 < w := Real.lambertW_neg_one_lt hgt
  have hw_eq : w * Real.exp w = t * Real.exp t := Real.lambertW_mul_exp hgt.le
  set y : ℝ := g12 x
  have hy_eq : y = t - w := by
    simp only [y, g12_apply, harg, w, t]
    field_simp [h1x_pos.ne']
    ring
  have hy_neg : y < 0 := by linarith
  have hexp_y : Real.exp y = w / t := by
    rw [hy_eq, Real.exp_sub]
    have hexpw : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    have ht0 : t ≠ 0 := by linarith
    rw [div_eq_div_iff hexpw ht0]
    linarith [hw_eq]
  rw [g12Inv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hy_neg.ne), hexp_y]
  have hnum : w / t - 1 = y * (1 + x) := by
    rw [hy_eq]
    simp only [t]
    field_simp [h1x_pos.ne']
    ring
  rw [hnum, mul_div_cancel_left₀ (1 + x) hy_neg.ne]
  ring

/-- For `x > 0`, `g12 x = 0`, explaining why `A₁₂` is valid only in the left neighborhood of `0`
(`gPowers.tex:235-236`). -/
theorem g12_eq_zero_of_pos {x : ℝ} (hx : 0 < x) : g12 x = 0 := by
  rw [g12_apply]
  have h1x_pos : 0 < 1 + x := by linarith
  set t : ℝ := -(1 / (1 + x))
  have ht_ge : -1 ≤ t := by
    simp only [t]
    have : 1 / (1 + x) ≤ 1 := (div_le_one h1x_pos).mpr (by linarith)
    linarith
  have harg : -Real.exp (-(1 / (1 + x))) / (1 + x) = t * Real.exp t := by simp only [t]; ring
  rw [harg, Real.lambertW_mul_exp_self ht_ge]
  simp only [t]
  field_simp [h1x_pos.ne']
  ring

/-- `g12` is smooth from the left on `Set.Iic 0` at `0`. -/
theorem contDiffWithinAt_g12_Iic : ContDiffWithinAt ℝ (⊤ : ℕ∞) g12 (Set.Iic 0) 0 := by
  have hcont_u : ContinuousAt (fun x : ℝ ↦ -Real.exp (-(1 / (1 + x))) / (1 + x)) 0 := by
    have h1 : ContinuousAt (fun x : ℝ ↦ 1 + x) 0 := continuousAt_const.add continuousAt_id
    have h1ne : (1 : ℝ) + 0 ≠ 0 := by norm_num
    exact ((Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div h1 h1ne).neg)).neg).div h1 h1ne
  have hmaps : Set.MapsTo (fun x : ℝ ↦ -Real.exp (-(1 / (1 + x))) / (1 + x))
      (Set.Ioc (-1) 0) (Set.Ici (-Real.exp (-1))) := by
    intro x _
    have h := neg_exp_neg_one_le_mul_exp (-(1 / (1 + x)))
    have heq : -Real.exp (-(1 / (1 + x))) / (1 + x) =
        (-(1 / (1 + x))) * Real.exp (-(1 / (1 + x))) := by ring
    exact Set.mem_Ici.mpr (by linarith)
  have hcont_W_Ioc : ContinuousWithinAt
      (fun x : ℝ ↦ Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x))) (Set.Ioc (-1) 0) 0 :=
    ContinuousWithinAt.comp (g := Real.lambertW)
      (f := fun x : ℝ ↦ -Real.exp (-(1 / (1 + x))) / (1 + x))
      (Real.continuousOn_lambertW _ (hmaps ⟨by norm_num, le_rfl⟩)) hcont_u.continuousWithinAt hmaps
  have hcont_W : ContinuousWithinAt
      (fun x : ℝ ↦ Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x))) (Set.Iic 0) 0 := by
    have hnhds : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioi (-1 : ℝ) = Set.Ioc (-1) 0 := by
      ext x; simp [Set.mem_Ioc, and_comm]
    rw [← continuousWithinAt_inter hnhds, hinter]
    exact hcont_W_Ioc
  have hcont_g12 : ContinuousWithinAt g12 (Set.Iic 0) 0 := by
    have heq : g12 = fun x : ℝ ↦
        -(Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) +
          x * Real.lambertW (-Real.exp (-(1 / (1 + x))) / (1 + x)) + 1) / (1 + x) :=
      funext g12_apply
    rw [heq]
    exact (((hcont_W.add (continuousWithinAt_id.mul hcont_W)).add continuousWithinAt_const).neg).div
      (continuousWithinAt_const.add continuousWithinAt_id) (by norm_num)
  have hderiv : deriv g12Inv 0 ≠ 0 := by
    have h1 := iteratedDeriv_g12Inv (j := 1) le_rfl
    rw [iteratedDeriv_one] at h1
    norm_num [h1]
  have hcomp : ∀ᶠ x in 𝓝[Set.Iic 0] 0, g12Inv (g12 x) = x := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      self_mem_nhdsWithin] with x hx1 hx2
    exact g12Inv_g12_of_Ioc ⟨hx1, hx2⟩
  exact contDiffWithinAt_of_left_inv contDiffAt_g12Inv g12Inv_zero hderiv g12_zero hcont_g12 hcomp

/-- One-sided derivative matching up to order `N` on `Set.Iic 0` for expansion `A₁₂`
(`eq:app12`, `gPowers.tex:225-236`). -/
theorem matchesDerivsWithinUpTo_A12 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsWithinUpTo N (Set.Iic 0) f (gSeriesPartialSum f g12 g12Inv N) 0 := by
  refine matchesDerivsWithinUpTo_gSeriesPartialSum (uniqueDiffOn_Iic 0)
    (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hf (contDiffWithinAt_g12_Iic.of_le (by simp))
    (contDiffAt_g12Inv.of_le (by simp)) g12_zero g12Inv_zero ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    self_mem_nhdsWithin] with x hx1 hx2
  exact g12Inv_g12_of_Ioc ⟨hx1, hx2⟩

/-- Closed-form partial sum for expansion `A₁₂` (`eq:app12`, `gPowers.tex:225-234`). -/
theorem gSeriesPartialSum_A12 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g12 g12Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              (((n.factorial : ℝ) / ((n + k).factorial : ℝ)) *
                ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) *
                  ((n + k).choose (k - l) : ℝ) * (Nat.stirlingSecond (n + l) l : ℝ))) *
          (g12 x) ^ n := by
  rw [gSeriesPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
    (fun m hm _ ↦ iteratedDeriv_g12Inv hm)]
  exact bell_A12 n k

end

/-! ### 4. Expansion `A₁₃` (`eq:app13`, `gPowers.tex:238-252`) -/

private lemma arcsin_ode_eventually :
    ((fun x : ℝ ↦ 1 - x ^ 2) * deriv (deriv Real.arcsin)) =ᶠ[𝓝 (0 : ℝ)]
      ((fun x : ℝ ↦ x) * deriv Real.arcsin) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    convert h using 1
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      (1 / (2 * Real.sqrt (1 - x ^ 2)) * (-2 * x)) x :=
    (Real.hasDerivAt_sqrt h1x.ne').comp x h1
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2))⁻¹)
      (-(1 / (2 * Real.sqrt (1 - x ^ 2)) * (-2 * x)) / (Real.sqrt (1 - x ^ 2)) ^ 2) x :=
    hsqrt.inv hsqrt_pos.ne'
  have hder : deriv (deriv Real.arcsin) x =
      -(1 / (2 * Real.sqrt (1 - x ^ 2)) * (-2 * x)) / (Real.sqrt (1 - x ^ 2)) ^ 2 := by
    rw [Real.deriv_arcsin]
    simpa [one_div] using hinv.deriv
  rw [Pi.mul_apply, Pi.mul_apply, hder, Real.deriv_arcsin, Real.sq_sqrt h1x.le]
  field_simp [h1x.ne', hsqrt_pos.ne']

private lemma iteratedDeriv_one_sub_sq (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 1 - x ^ 2) 0 =
      if k = 0 then 1 else if k = 2 then -2 else 0 := by
  have hd1 : deriv (fun x : ℝ ↦ 1 - x ^ 2) = fun x : ℝ ↦ -2 * x := by
    ext x
    have h := (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    rw [h.deriv]
    ring
  have hd2 : deriv (fun x : ℝ ↦ -2 * x) = fun _ : ℝ ↦ (-2 : ℝ) := by
    ext x
    have h := (hasDerivAt_id' x).const_mul (-2 : ℝ)
    rw [h.deriv]
    ring
  match k with
  | 0 => simp
  | 1 => rw [iteratedDeriv_one, hd1]; simp
  | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; norm_num
  | m + 3 =>
    rw [show m + 3 = (m + 1) + 2 by omega, iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2,
      iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp

private lemma iteratedDeriv_id_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ x) 0 = if k = 1 then 1 else 0 := by
  match k with
  | 0 => simp
  | 1 => rw [iteratedDeriv_one]; simp
  | m + 2 =>
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ x) = fun _ : ℝ ↦ (1 : ℝ) from by
      ext x; exact (hasDerivAt_id x).deriv, iteratedDeriv_const,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp

private lemma iteratedDeriv_arcsin_add_two (m : ℕ) :
    iteratedDeriv (m + 2) Real.arcsin 0 = (m : ℝ) ^ 2 * iteratedDeriv m Real.arcsin 0 := by
  have harc : ContDiffAt ℝ (⊤ : ℕ∞) Real.arcsin 0 :=
    (Real.deriv_arcsin_aux (by norm_num) (by norm_num)).2.of_le le_top
  have hd1 : ContDiffAt ℝ m (deriv Real.arcsin) 0 :=
    (harc.of_le (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
      (by exact_mod_cast le_rfl)
  have hd2 : ContDiffAt ℝ m (deriv (deriv Real.arcsin)) 0 :=
    ((harc.of_le (by simp : ((m + 2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
      (by exact_mod_cast le_rfl :
        ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 2 : ℕ) : WithTop ℕ∞))).derivWithin
      (by exact_mod_cast le_rfl)
  have hp1 : ContDiffAt ℝ m (fun x : ℝ ↦ 1 - x ^ 2) 0 :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hp2 : ContDiffAt ℝ m (fun x : ℝ ↦ x) 0 := contDiffAt_id
  have heq := arcsin_ode_eventually.iteratedDeriv_eq (n := m)
  rw [iteratedDeriv_mul hp1 hd2, iteratedDeriv_mul hp2 hd1] at heq
  have h_id1 : ∀ k : ℕ, iteratedDeriv k (deriv Real.arcsin) 0 =
      iteratedDeriv (k + 1) Real.arcsin 0 := fun k ↦ by
    rw [← iteratedDeriv_succ']
  have h_id2 : ∀ k : ℕ, iteratedDeriv k (deriv (deriv Real.arcsin)) 0 =
      iteratedDeriv (k + 2) Real.arcsin 0 := fun k ↦ by
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
  simp_rw [iteratedDeriv_one_sub_sq, iteratedDeriv_id_zero, h_id1, h_id2] at heq
  cases m with
  | zero => simpa using heq
  | succ r =>
    cases r with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at heq
      norm_num at heq ⊢
      linarith
    | succ s =>
      have hlhs :
          ∑ k ∈ Finset.range (s + 2 + 1),
              ((s + 2).choose k : ℝ) * (if k = 0 then (1 : ℝ) else if k = 2 then -2 else 0) *
                iteratedDeriv (s + 2 - k + 2) Real.arcsin 0 =
            iteratedDeriv (s + 4) Real.arcsin 0 -
              2 * ((s + 2).choose 2 : ℝ) * iteratedDeriv (s + 2) Real.arcsin 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range s,
            ((s + 2).choose (x + 1 + 1 + 1) : ℝ) *
              (if x + 1 + 1 + 1 = 0 then (1 : ℝ) else if x + 1 + 1 + 1 = 2 then -2 else 0) *
              iteratedDeriv (s + 2 - (x + 1 + 1 + 1) + 2) Real.arcsin 0 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp
        rw [htail]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, ↓reduceIte, one_mul,
          one_ne_zero, OfNat.one_ne_ofNat, mul_zero, zero_mul, zero_add, add_zero,
          show (2 : ℕ) ≠ 0 by omega, show s + 2 - 2 + 2 = s + 2 by omega,
          show s + 2 + 2 = s + 4 by omega]
        ring
      have hrhs :
          ∑ k ∈ Finset.range (s + 2 + 1),
              ((s + 2).choose k : ℝ) * (if k = 1 then (1 : ℝ) else 0) *
                iteratedDeriv (s + 2 - k + 1) Real.arcsin 0 =
            ((s + 2 : ℕ) : ℝ) * iteratedDeriv (s + 2) Real.arcsin 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range (s + 1),
            ((s + 2).choose (x + 1 + 1) : ℝ) * (if x + 1 + 1 = 1 then (1 : ℝ) else 0) *
              iteratedDeriv (s + 2 - (x + 1 + 1) + 1) Real.arcsin 0 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp
        rw [htail]
        simp
      rw [hlhs, hrhs] at heq
      have hchoose : 2 * ((s + 2).choose 2 : ℝ) = ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
        have hnat : 2 * (s + 2).choose 2 = (s + 2) * (s + 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (s + 2)).two_dvd
        exact_mod_cast hnat
      rw [hchoose] at heq
      push_cast at heq ⊢
      linarith

public section

/-- The `A₁₃` kernel fixes `0`. -/
theorem g13_zero : g13 0 = 0 := by simp [g13_apply]

/-- The inverse kernel `g13Inv` fixes `0`. -/
theorem g13Inv_zero : g13Inv 0 = 0 := by simp [g13Inv_apply]

/-- Derivative of `g13` at `0` equals `1`. -/
theorem deriv_g13_zero : deriv g13 0 = 1 := by
  have heq : g13 = Real.sin := funext g13_apply
  rw [heq, Real.deriv_sin, Real.cos_zero]

/-- `g13` is smooth at `0`. -/
theorem contDiffAt_g13 : ContDiffAt ℝ (⊤ : ℕ∞) g13 0 := by
  have heq : g13 = Real.sin := funext g13_apply
  rw [heq]
  exact Real.contDiff_sin.contDiffAt.of_le le_top

/-- `g13Inv` is smooth at `0`. -/
theorem contDiffAt_g13Inv : ContDiffAt ℝ (⊤ : ℕ∞) g13Inv 0 := by
  have heq : g13Inv = Real.arcsin := funext g13Inv_apply
  rw [heq]
  exact (Real.deriv_arcsin_aux (by norm_num) (by norm_num)).2.of_le le_top

/-- `g13Inv (g13 x) = x` in a neighborhood of `0`. -/
theorem g13Inv_g13_eventually : ∀ᶠ x in 𝓝 0, g13Inv (g13 x) = x := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hpi) hpi] with x hx
  rw [g13Inv_apply, g13_apply]
  exact Real.arcsin_sin hx.1.le hx.2.le

/-- `g13 (g13Inv y) = y` in a neighborhood of `0`. -/
theorem g13_g13Inv_eventually : ∀ᶠ y in 𝓝 0, g13 (g13Inv y) = y := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [g13_apply, g13Inv_apply]
  exact Real.sin_arcsin hy.1.le hy.2.le

/-- Exact derivative sequence of `g13Inv` at `0`: `arcsin^{(j)}(0) = ((j - 2)!!)^2` for odd
`j ≥ 1` and `0` for even `j` (`gPowers.tex:243`). -/
theorem iteratedDeriv_g13Inv {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j g13Inv 0 =
      if Odd j then ((Int.doubleFactorial ((j : ℤ) - 2) : ℝ) ^ 2) else 0 := by
  have heq : g13Inv = Real.arcsin := funext g13Inv_apply
  rw [heq]
  induction j using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [iteratedDeriv_one, Real.deriv_arcsin]
      norm_num [Int.doubleFactorial_neg_one]
    | 2 =>
      rw [iteratedDeriv_arcsin_add_two 0]
      norm_num
    | m + 3 =>
      rw [iteratedDeriv_arcsin_add_two (m + 1), ih (m + 1) (by omega) (by omega)]
      by_cases hodd : Odd (m + 1)
      · have hodd2 : Odd (m + 3) := by rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        simp only [hodd, hodd2, ↓reduceIte]
        have hdf : (Int.doubleFactorial (((m + 3 : ℕ) : ℤ) - 2) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Int.doubleFactorial (((m + 1 : ℕ) : ℤ) - 2) : ℝ) := by
          rw [show (((m + 3 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 2 by omega,
            Int.cast_doubleFactorial_add_two (by omega)]
          push_cast; ring
        rw [hdf]; ring
      · have hodd2 : ¬ Odd (m + 3) := fun ⟨t, ht⟩ ↦ hodd ⟨t - 1, by omega⟩
        simp [hodd, hodd2]

/-- Derivative matching up to order `N` for expansion `A₁₃` (`eq:app13`, `gPowers.tex:238-252`). -/
theorem matchesDerivsUpTo_A13 {N : ℕ} {f : ℝ → ℝ} (hf : ContDiffAt ℝ N f 0) :
    MatchesDerivsUpTo N f (gSeriesPartialSum f g13 g13Inv N) 0 :=
  matchesDerivsUpTo_gSeriesPartialSum hf (contDiffAt_g13.of_le (by simp))
    (contDiffAt_g13Inv.of_le (by simp)) g13_zero g13Inv_zero g13Inv_g13_eventually

/-- Closed-form partial sum for expansion `A₁₃` (`eq:app13`, `gPowers.tex:238-248`). -/
theorem gSeriesPartialSum_A13 (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    gSeriesPartialSum f g13 g13Inv N x =
      f 0 + ∑ n ∈ Finset.Icc 1 N,
        (((n.factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.Icc 1 n,
            iteratedDeriv k f 0 *
              ((if (n - k) % 2 = 0 then (1 : ℝ) else 0) * (-1 : ℝ) ^ ((n - k) / 2) *
                (2 : ℝ) ^ (n - k) *
                ∑ l ∈ Finset.range (n - k + 1),
                  ((k + l - 1).choose (k - 1) : ℝ) *
                    (Nat.signedStirlingFirst (n - 1) (k + l - 1) : ℝ) *
                    (((n : ℝ) - 2) / 2) ^ l)) *
          (g13 x) ^ n := by
  rw [gSeriesPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  congr 1
  rw [Combinatorics.incompleteBellPoly_congr
    (y := fun j ↦ if Odd j then ((Int.doubleFactorial ((j : ℤ) - 2) : ℝ) ^ 2) else 0)
    (fun m hm _ ↦ iteratedDeriv_g13Inv hm)]
  exact bell_A13 hk.1 hk.2

end

end Papers.arxiv_2211_13256
