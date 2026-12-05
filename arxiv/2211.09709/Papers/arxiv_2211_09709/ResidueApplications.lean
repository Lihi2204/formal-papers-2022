module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.Model
public import Papers.arxiv_2211_09709.ContourDirect
public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Contour Evaluation for Distinct and Uniform Particle Speeds (Sections 5.1–5.2)

Formalization of Sections 5.1 and 5.2 of Kyeong Min Kim, *"Toy model of particle scattering
theory"*, `arXiv:2211.09709v1` (2022), evaluating `scatteringWinProb` via simple-pole residues
when `A`-speeds are distinct and via higher-order Cauchy derivatives for uniform speed groups.
All results are proved under standard Lean axioms.

## Main declarations

- **Distinct `A`-speeds**: `residue_directIntegrandW_of_distinct`,
  `scatteringWinProb_eq_neg_sum_residue_of_distinct`, `scatteringWinProb_distinct`,
  `unifiedSpeed`, `scatteringWinProb_distinct_unified`, `erratum_distinct_unified_counterexample`.
- **Uniform speeds**: `twoSpeedWinProb`, `sameSpeedWinProb`, `sameSpeedWinProb_zero_right`,
  `sameSpeedWinProb_zero_left`, `sameSpeedWinProb_add_swap`, `sameSpeedWinProb_diag`,
  `isAPoleCircleW_twoSpeed_one_half`, `twoSpeedWinProb_eq_contourIntegral`,
  `twoSpeedWinProb_eq_iteratedDeriv`, `twoSpeedWinProb_eq_sum_choose`,
  `sameSpeedWinProb_eq_contourIntegral`, `sameSpeedWinProb_eq_iteratedDeriv`,
  `sameSpeedWinProb_eq_sum_choose`, `sameSpeedWinProb_diag_eq_contourIntegralT`,
  `tendsto_semicircle_sameSpeed_diag`, `erratum_semicircle_missing_jacobian_counterexample`.

## Source correspondence

- Section 5.1, Eq. (5.1)–(5.2): `residue_directIntegrandW_of_distinct`,
  `scatteringWinProb_eq_neg_sum_residue_of_distinct`.
- Section 5.1, Eq. (5.3): `scatteringWinProb_distinct`, `unifiedSpeed`,
  `scatteringWinProb_distinct_unified`, `erratum_distinct_unified_counterexample`.
- Section 5.2.1, Eq. (5.4)–(5.5) & semicircular contour limit: `sameSpeedWinProb`,
  `sameSpeedWinProb_zero_right`, `sameSpeedWinProb_zero_left`, `sameSpeedWinProb_add_swap`,
  `sameSpeedWinProb_diag`, `sameSpeedWinProb_eq_contourIntegral`,
  `sameSpeedWinProb_eq_iteratedDeriv`, `sameSpeedWinProb_eq_sum_choose`,
  `sameSpeedWinProb_diag_eq_contourIntegralT`, `tendsto_semicircle_sameSpeed_diag`,
  `erratum_semicircle_missing_jacobian_counterexample`.
- Section 5.2.2, Eq. (5.6)–(5.7): `twoSpeedWinProb`, `isAPoleCircleW_twoSpeed_one_half`,
  `twoSpeedWinProb_eq_contourIntegral`, `twoSpeedWinProb_eq_iteratedDeriv`,
  `twoSpeedWinProb_eq_sum_choose`.

## Formalization Notes

1. Section 5.1, Eq. (5.3), second line: sets $a_{m+r} = -b_r$ but prints
   $\sum_{i=1}^{m+n} \prod_{k=1, k\neq i}^{m} a_i / (a_i - a_k)$, summing to $m + n$ while leaving
   the product upper limit at $m$. The repaired formula sums over $i \in \{1, \dots, m\}$ with
   product over $k \in \{1, \dots, m+n\} \setminus \{i\}$ (`scatteringWinProb_distinct_unified`).
   At $a = [2], b = [1]$, `scatteringWinProb [2] [1] = 2/3`, whereas the product-to-$m$ sum gives
   $4/3$ and the product-to-$m+n$ sum gives $1$ (`erratum_distinct_unified_counterexample`).
2. Section 5.2.1, unnumbered display for $s(n,n)$: writes
   $\lim_{r\to 0} -\frac{1}{2\pi i}\int_{\pi}^{0} \frac{d\theta}{re^{i\theta}(1+r^2e^{2i\theta})^n}
   = \frac{1}{2}$, omitting the Jacobian factor $dt/d\theta = i r e^{i\theta}$ along the upper
   semicircle $t(\theta) = r e^{i\theta}$. Including $dt/d\theta = i r e^{i\theta}$ yields limit
   $1/2$ (`tendsto_semicircle_sameSpeed_diag`), whereas the printed expression without
   $i r e^{i\theta}$ behaves as $-1/(\pi r)$ and does not converge to $1/2$
   (`erratum_semicircle_missing_jacobian_counterexample`).
-/

public section

open Complex Metric MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Complex-Analytic Preliminaries in the `w`-Plane -/

private lemma meromorphicAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, MeromorphicAt (f i) z₀) : MeromorphicAt (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const.meromorphicAt
  | succ m ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun i => hf i.succ)

private lemma analyticAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) z₀) : AnalyticAt ℂ (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const
  | succ m ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih _ fun i => hf i.succ)

private lemma continuousAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) z₀) : ContinuousAt (fun z => ∏ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      fun_prop

private lemma eq_inv_of_one_sub_mul {x : ℝ} {w : ℂ} (hx : (x : ℂ) ≠ 0) (h : 1 - x * w = 0) :
    w = (x : ℂ)⁻¹ := by
  have h1 : (x : ℂ) * w = 1 := by linear_combination -h
  rw [show w = (x : ℂ)⁻¹ * ((x : ℂ) * w) from by field_simp [hx], h1, mul_one]

private lemma eq_neg_inv_of_one_add_mul {y : ℝ} {w : ℂ} (hy : (y : ℂ) ≠ 0) (h : 1 + y * w = 0) :
    w = -(y : ℂ)⁻¹ := by
  have h1 : (y : ℂ) * w = -1 := by linear_combination h
  rw [show w = (y : ℂ)⁻¹ * ((y : ℂ) * w) from by field_simp [hy], h1]; ring

private lemma meromorphicOn_directIntegrandW {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    MeromorphicOn (directIntegrandW a b) Set.univ := by
  rw [show directIntegrandW a b = _ from funext (directIntegrandW_def a b)]
  intro w _
  refine ((meromorphicAt_fin_prod _ w fun i => analyticAt_const.meromorphicAt.div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt).mul
    (meromorphicAt_fin_prod _ w fun j => analyticAt_const.meromorphicAt.div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).meromorphicAt)).mul
    (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)

private lemma analyticAt_directIntegrandW {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) {w : ℂ}
    (hw0 : w ≠ 0) (ha : ∀ i, w ≠ (a i : ℂ)⁻¹) (hb : ∀ j, w ≠ -(b j : ℂ)⁻¹) :
    AnalyticAt ℂ (directIntegrandW a b) w := by
  rw [show directIntegrandW a b = _ from funext (directIntegrandW_def a b)]
  refine ((analyticAt_fin_prod _ w fun i => ?_).mul
    (analyticAt_fin_prod _ w fun j => ?_)).mul (analyticAt_const.div analyticAt_id hw0)
  · refine analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ?_
    intro heq; by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact ha i (eq_inv_of_one_sub_mul hai heq)
  · refine analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) ?_
    intro heq; by_cases hbj : (b j : ℂ) = 0
    · simp [hbj] at heq
    · exact hb j (eq_neg_inv_of_one_add_mul hbj heq)

private lemma directIntegrandW_poles_subset {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    {c : ℂ} {R : ℝ} (U : Finset ℂ) (h0 : (0 : ℂ) ∈ Metric.closedBall c R → (0 : ℂ) ∈ U)
    (ha : ∀ i, (a i : ℂ)⁻¹ ∈ Metric.closedBall c R → (a i : ℂ)⁻¹ ∈ U)
    (hb : ∀ j, -(b j : ℂ)⁻¹ ∈ Metric.closedBall c R → -(b j : ℂ)⁻¹ ∈ U) :
    ∀ w ∈ Metric.closedBall c R, meromorphicOrderAt (directIntegrandW a b) w < 0 → w ∈ U := by
  intro w hw hneg; by_contra hwU
  have hw0 : w ≠ 0 := by intro h; subst h; exact hwU (h0 hw)
  have hwa : ∀ i, w ≠ (a i : ℂ)⁻¹ := by intro i h; subst h; exact hwU (ha i hw)
  have hwb : ∀ j, w ≠ -(b j : ℂ)⁻¹ := by intro j h; subst h; exact hwU (hb j hw)
  exact absurd (analyticAt_directIntegrandW a b hw0 hwa hwb).meromorphicOrderAt_nonneg
    (not_le.mpr hneg)

private lemma circleIntegral_directIntegrandW_eq_sum {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (U : Finset ℂ) (hU : ∀ s ∈ U, s ∈ Metric.ball c R)
    (h0 : (0 : ℂ) ∈ Metric.closedBall c R → (0 : ℂ) ∈ U)
    (ha : ∀ i, (a i : ℂ)⁻¹ ∈ Metric.closedBall c R → (a i : ℂ)⁻¹ ∈ U)
    (hb : ∀ j, -(b j : ℂ)⁻¹ ∈ Metric.closedBall c R → -(b j : ℂ)⁻¹ ∈ U) :
    ∮ w in C(c, R), directIntegrandW a b w =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ U, TauCeti.Contour.residue (directIntegrandW a b) s :=
  TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR U
    (fun w _ => meromorphicOn_directIntegrandW a b w (Set.mem_univ w)) hU
    (directIntegrandW_poles_subset a b U h0 ha hb)

private lemma residue_directIntegrandW_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    TauCeti.Contour.residue (directIntegrandW a b) 0 = 1 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicOn_directIntegrandW a b 0 (Set.mem_univ 0)) ?_
  have heq : (fun w : ℂ => (w - 0) * directIntegrandW a b w) =ᶠ[𝓝[≠] 0]
      fun w : ℂ => (∏ i : Fin m, (1 : ℂ) / (1 - (a i : ℂ) * w)) *
        (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := hw; simp only [directIntegrandW_def, sub_zero]; field_simp [hw0]
  rw [tendsto_congr' heq]
  have hcont : ContinuousAt (fun w : ℂ =>
      (∏ i : Fin m, (1 : ℂ) / (1 - (a i : ℂ) * w)) *
        (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w))) 0 := by fun_prop (disch := simp)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma contourIntegralW_zero_right {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (b : Fin 0 → ℝ)
    (ha : ∀ i, 0 < a i) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(c, R), directIntegrandW a b w = 1 := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rw [IsAPoleCircleW_def] at hc; rcases hc with ⟨hR, ha_ball, h0_out, _⟩
  let S : Finset ℂ := Finset.univ.image fun i : Fin (m' + 1) => (a i : ℂ)⁻¹
  have hS_int := circleIntegral_directIntegrandW_eq_sum a b c hR S
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_ball i)
    (fun h => absurd h h0_out) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun j _ => Fin.elim0 j)
  let Rbig : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m' + 1) => (a i)⁻¹) + 1
  have hRbig : 0 < Rbig := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (m' + 1) => (a i)⁻¹)
    have : 0 < (a i₀)⁻¹ := inv_pos.mpr (ha i₀); dsimp only [Rbig]; linarith
  have ha_big : ∀ i : Fin (m' + 1), (a i : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig := fun i => by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha i)]
    have := Finset.le_sup' (fun k : Fin (m' + 1) => (a k)⁻¹) (Finset.mem_univ i)
    dsimp only [Rbig]; linarith
  have hbig_val : ∮ w in C(0, Rbig), directIntegrandW a b w = 0 := by
    have hbig_zero := lemma_4_2_1_circleIntegral_eq_zero (fun i : Fin (m' + 1) => -a i)
      (fun i => neg_ne_zero.mpr (ha i).ne') (z₀ := 0) hRbig (by simp [hRbig])
      (fun i => by simpa using ha_big i)
    have hcongr : ∮ w in C(0, Rbig), directIntegrandW a b w =
        ∮ w in C(0, Rbig), (1 / w) * ∏ i : Fin (m' + 1), (1 / (1 + ((-a i : ℝ) : ℂ) * w)) :=
      circleIntegral.integral_congr hRbig.le fun w _ => by
        rw [directIntegrandW_def]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Complex.ofReal_neg, neg_mul]
        rw [Finset.prod_congr rfl fun i _ => by rw [sub_eq_add_neg]]; ring
    rw [hcongr]; exact (mul_eq_zero.mp hbig_zero).resolve_left (by simp)
  have h0_notS : (0 : ℂ) ∉ S := fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne') hi
  have hbig_res := circleIntegral_directIntegrandW_eq_sum a b 0 hRbig (insert (0 : ℂ) S)
    (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · simp [hRbig]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_big i)
    (fun _ => Finset.mem_insert_self 0 S)
    (fun i _ => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    (fun j _ => Fin.elim0 j)
  rw [hbig_val, Finset.sum_insert h0_notS, residue_directIntegrandW_zero] at hbig_res
  have hsum_neg : ∑ s ∈ S, TauCeti.Contour.residue (directIntegrandW a b) s = -1 := by
    have hz := (mul_eq_zero.mp hbig_res.symm).resolve_left Complex.two_pi_I_ne_zero
    linear_combination hz
  rw [hS_int, hsum_neg]; field_simp [Complex.two_pi_I_ne_zero]

private lemma contourIntegralW_eq_scatteringWinProb_all {m n : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(c, R), directIntegrandW a b w =
      (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [contourIntegralW_zero_right hm a b ha hc]
    rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
    rw [List.ofFn_succ, List.ofFn_zero, scatteringWinProb_cons_nil, Complex.ofReal_one]
  · exact contourIntegralW_eq_scatteringWinProb hm hn a b ha hb hc

/-! ### Section 5.1: Distinct Speeds -/

/-- Simple-pole residue of `directIntegrandW a b` at `(a i)⁻¹` when all `a`-speeds are distinct
and all particle speeds are positive. -/
theorem residue_directIntegrandW_of_distinct {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i : Fin m) :
    TauCeti.Contour.residue (directIntegrandW a b) (a i : ℂ)⁻¹ =
      -((∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ))) *
        (∏ j : Fin n, (a i : ℂ) / ((a i : ℂ) + (b j : ℂ)))) := by
  let w₀ : ℂ := (a i : ℂ)⁻¹
  have hai : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
  have hw₀ : w₀ ≠ 0 := inv_ne_zero hai
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicOn_directIntegrandW a b w₀ (Set.mem_univ w₀)) ?_
  have heq : (fun w : ℂ => (w - w₀) * directIntegrandW a b w) =ᶠ[𝓝[≠] w₀]
      fun w : ℂ => -(a i : ℂ)⁻¹ *
        (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w)) *
        (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w)) * (1 / w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hww₀ : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
    have hfac : 1 - (a i : ℂ) * w = -(a i : ℂ) * (w - w₀) := by
      simp only [w₀]; field_simp [hai]; ring
    rw [directIntegrandW_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hfac]
    field_simp [hww₀, hai]
  rw [tendsto_congr' heq]
  have ha_ne : ∀ k ∈ Finset.univ.erase i, 1 - (a k : ℂ) * w₀ ≠ 0 := fun k hk => by
    have hd : (a i : ℂ) - (a k : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (ha_inj h).symm
    rw [show 1 - (a k : ℂ) * w₀ = ((a i : ℂ) - (a k : ℂ)) / (a i : ℂ) from by
      simp only [w₀]; field_simp [hai]]; exact div_ne_zero hd hai
  have hb_ne : ∀ j : Fin n, 1 + (b j : ℂ) * w₀ ≠ 0 := fun j => by
    have hs : (a i : ℂ) + (b j : ℂ) ≠ 0 := by exact_mod_cast (add_pos (ha i) (hb j)).ne'
    rw [show 1 + (b j : ℂ) * w₀ = ((a i : ℂ) + (b j : ℂ)) / (a i : ℂ) from by
      simp only [w₀]; field_simp [hai]]; exact div_ne_zero hs hai
  have hcont : ContinuousAt (fun w : ℂ => -(a i : ℂ)⁻¹ *
      (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w)) *
      (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w)) * (1 / w)) w₀ :=
    ((continuousAt_const.mul (continuousAt_finset_prod _ _ w₀ fun k hk =>
      continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (ha_ne k hk))).mul (continuousAt_finset_prod _ _ w₀ fun j _ =>
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (hb_ne j))).mul (continuousAt_const.div continuousAt_id hw₀)
  have hA : ∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w₀) =
      ∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ)) :=
    Finset.prod_congr rfl fun k hk => by
      have := ha_ne k hk; simp only [w₀] at this ⊢; field_simp [hai]
  have hB : ∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w₀) =
      ∏ j : Fin n, (a i : ℂ) / ((a i : ℂ) + (b j : ℂ)) :=
    Finset.prod_congr rfl fun j _ => by
      have := hb_ne j; simp only [w₀] at this ⊢; field_simp [hai]
  have heval : -(a i : ℂ)⁻¹ * (∏ k ∈ Finset.univ.erase i, (1 : ℂ) / (1 - (a k : ℂ) * w₀)) *
      (∏ j : Fin n, (1 : ℂ) / (1 + (b j : ℂ) * w₀)) * (1 / w₀) =
      -((∏ k ∈ Finset.univ.erase i, (a i : ℂ) / ((a i : ℂ) - (a k : ℂ))) *
        (∏ j : Fin n, (a i : ℂ) / ((a i : ℂ) + (b j : ℂ)))) := by
    rw [hA, hB, show (1 : ℂ) / w₀ = (a i : ℂ) from by simp [w₀]]; field_simp [hai]
  rw [← heval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Residue-sum representation of `scatteringWinProb` for distinct `a`-speeds. -/
theorem scatteringWinProb_eq_neg_sum_residue_of_distinct {m n : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -∑ i : Fin m, TauCeti.Contour.residue (directIntegrandW a b) (a i : ℂ)⁻¹ := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  have hc := isAPoleCircleW_canonicalRight a b ha hb
  have hc' := hc; rw [IsAPoleCircleW_def] at hc'; rcases hc' with ⟨hR, ha_ball, h0_out, hb_out⟩
  have hint := contourIntegralW_eq_scatteringWinProb_all (Nat.succ_pos m') a b ha hb hc
  let S : Finset ℂ := Finset.univ.image fun i : Fin (m' + 1) => (a i : ℂ)⁻¹
  have hres := circleIntegral_directIntegrandW_eq_sum a b (canonicalRightCenter a) hR S
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_ball i)
    (fun h => absurd h h0_out) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun j h => absurd h (hb_out j))
  have hinjC : Function.Injective (fun i : Fin (m' + 1) => (a i : ℂ)⁻¹) := fun i k h =>
    ha_inj (Complex.ofReal_injective (inv_injective h))
  rw [← hint, hres, Finset.sum_image (fun i _ k _ h => hinjC h)]
  field_simp [Complex.two_pi_I_ne_zero]

/-- Closed-form product formula for `scatteringWinProb` when all `a`-speeds are distinct and all
particle speeds are positive (covering both `n = 0` and `0 < n`). -/
theorem scatteringWinProb_distinct {m n : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    scatteringWinProb (List.ofFn a) (List.ofFn b) =
      ∑ i : Fin m,
        (∏ k ∈ Finset.univ.erase i, a i / (a i - a k)) * (∏ j : Fin n, a i / (a i + b j)) := by
  apply Complex.ofReal_injective
  rw [scatteringWinProb_eq_neg_sum_residue_of_distinct hm ha_inj ha hb]
  simp_rw [residue_directIntegrandW_of_distinct ha_inj ha hb]
  simp only [Finset.sum_neg_distrib, neg_neg]; push_cast; rfl

/-- Combined speed vector `a_1, ..., a_m, -b_1, ..., -b_n` of length `m + n`. -/
def unifiedSpeed {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : Fin (m + n) → ℝ :=
  Fin.addCases a (fun j => -b j)

/-- Definitional equation for `unifiedSpeed`. -/
theorem unifiedSpeed_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    unifiedSpeed a b = Fin.addCases a (fun j => -b j) := by
  ext x; simp [unifiedSpeed]

/-- Evaluation of `unifiedSpeed` on the first `m` indices (`A`-particles). -/
@[simp]
theorem unifiedSpeed_castAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (i : Fin m) :
    unifiedSpeed a b (Fin.castAdd n i) = a i := by simp [unifiedSpeed_def]

/-- Evaluation of `unifiedSpeed` on the last `n` indices (`B`-particles). -/
@[simp]
theorem unifiedSpeed_natAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (j : Fin n) :
    unifiedSpeed a b (Fin.natAdd m j) = -b j := by simp [unifiedSpeed_def]

/-- Unified single-product formula for `scatteringWinProb` when `a`-speeds are distinct, summing
over `i : Fin m` and taking the product over all `k ≠ Fin.castAdd n i` in `Fin (m + n)`. -/
theorem scatteringWinProb_distinct_unified {m n : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_inj : Function.Injective a) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    scatteringWinProb (List.ofFn a) (List.ofFn b) =
      ∑ i : Fin m, ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
        unifiedSpeed a b (Fin.castAdd n i) /
          (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) := by
  rw [scatteringWinProb_distinct hm ha_inj ha hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f : Fin (m + n) → ℝ := fun k => if k = Fin.castAdd n i then 1 else
    unifiedSpeed a b (Fin.castAdd n i) / (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k)
  have hself : f (Fin.castAdd n i) = 1 := ite_eq_left_iff.mpr fun h => absurd rfl h
  have h1 : ∏ k ∈ Finset.univ.erase (Fin.castAdd n i),
      unifiedSpeed a b (Fin.castAdd n i) /
        (unifiedSpeed a b (Fin.castAdd n i) - unifiedSpeed a b k) = ∏ k : Fin (m + n), f k := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (Fin.castAdd n i)), hself, one_mul]
    exact Finset.prod_congr rfl fun k hk =>
      (ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hk)).symm
  have hA : ∏ k' : Fin m, f (Fin.castAdd n k') =
      ∏ k' ∈ Finset.univ.erase i, a i / (a i - a k') := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k' => f (Fin.castAdd n k')) (Finset.mem_univ i),
      hself, one_mul]
    refine Finset.prod_congr rfl fun k' hk' => ?_
    have hne : Fin.castAdd n k' ≠ Fin.castAdd n i := fun h =>
      Finset.ne_of_mem_erase hk' (Fin.ext (by simpa using congrArg Fin.val h))
    simp only [f, ite_eq_right_iff.mpr (fun h => absurd h hne), unifiedSpeed_castAdd]
  have hB : ∏ j : Fin n, f (Fin.natAdd m j) = ∏ j : Fin n, a i / (a i + b j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : Fin.natAdd m j ≠ Fin.castAdd n i := fun h => by
      have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
    simp only [f, ite_eq_right_iff.mpr (fun h => absurd h hne), unifiedSpeed_castAdd,
      unifiedSpeed_natAdd, sub_neg_eq_add]
  rw [h1, Fin.prod_univ_add f, hA, hB]

/-- Erratum counterexample for the printed unified formula: for `a = ![2]`, `b = ![1]`
(`m = n = 1`), `scatteringWinProb [2] [1] = 2 / 3`, whereas summing over `i : Fin (m + n)` gives
`4 / 3` when the product ranges over `k < m` (`k ≠ i`) and `1` when the product ranges over
`Finset.univ.erase i` in `Fin (m + n)`. -/
theorem erratum_distinct_unified_counterexample :
    let a : Fin 1 → ℝ := ![2]
    let b : Fin 1 → ℝ := ![1]
    let c := unifiedSpeed a b
    let printedSumToM : ℝ := ∑ i : Fin (1 + 1),
      ∏ k ∈ Finset.univ.filter (fun k : Fin 1 => Fin.castAdd 1 k ≠ i),
        c i / (c i - c (Fin.castAdd 1 k))
    let printedSumAll : ℝ := ∑ i : Fin (1 + 1), ∏ k ∈ Finset.univ.erase i, c i / (c i - c k)
    scatteringWinProb [2] [1] = 2 / 3 ∧
      printedSumToM = 4 / 3 ∧ printedSumToM ≠ scatteringWinProb [2] [1] ∧
      printedSumAll = 1 ∧ printedSumAll ≠ scatteringWinProb [2] [1] := by
  intro a b c printedSumToM printedSumAll
  have htrue : scatteringWinProb [2] [1] = 2 / 3 := by rw [scatteringWinProb_one_one]; norm_num
  have h0 : c 0 = 2 := by simpa [c, a] using unifiedSpeed_castAdd a b 0
  have h1 : c 1 = -1 := by simpa [c, b] using unifiedSpeed_natAdd a b 0
  have hm : printedSumToM = 4 / 3 := by
    dsimp [printedSumToM]; rw [Fin.sum_univ_two]
    rw [show Finset.univ.filter (fun k : Fin 1 => Fin.castAdd 1 k ≠ (0 : Fin 2)) = ∅ by decide,
      show Finset.univ.filter (fun k : Fin 1 => Fin.castAdd 1 k ≠ (1 : Fin 2)) = {0} by decide,
      Finset.prod_empty, Finset.prod_singleton,
      show Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) from rfl, h0, h1]; norm_num
  have hall : printedSumAll = 1 := by
    dsimp [printedSumAll]; rw [Fin.sum_univ_two]
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton, h0, h1]; norm_num
  refine ⟨htrue, hm, ?_, hall, ?_⟩ <;> [rw [htrue, hm]; rw [htrue, hall]] <;> norm_num

/-! ### Section 5.2: Identical Speeds Within Each Group -/

/-- Win probability for `m` type-`A` particles of speed `1` against `n` type-`B` particles of
speed `v`. -/
def twoSpeedWinProb (m n : ℕ) (v : ℝ) : ℝ :=
  scatteringWinProb (List.replicate m 1) (List.replicate n v)

/-- Definitional equation for `twoSpeedWinProb`. -/
theorem twoSpeedWinProb_def (m n : ℕ) (v : ℝ) :
    twoSpeedWinProb m n v = scatteringWinProb (List.replicate m 1) (List.replicate n v) := by
  rw [twoSpeedWinProb]

/-- Win probability for `m` type-`A` particles of speed `1` against `n` type-`B` particles of
speed `1`. -/
def sameSpeedWinProb (m n : ℕ) : ℝ :=
  scatteringWinProb (List.replicate m 1) (List.replicate n 1)

/-- Definitional equation for `sameSpeedWinProb`. -/
theorem sameSpeedWinProb_def (m n : ℕ) :
    sameSpeedWinProb m n = scatteringWinProb (List.replicate m 1) (List.replicate n 1) := by
  rw [sameSpeedWinProb]

/-- Specialization relating `sameSpeedWinProb` to `twoSpeedWinProb` at `v = 1`. -/
theorem sameSpeedWinProb_eq_twoSpeedWinProb (m n : ℕ) :
    sameSpeedWinProb m n = twoSpeedWinProb m n 1 := by
  rw [sameSpeedWinProb_def, twoSpeedWinProb_def]

/-- The circle `C(1, 1 / 2)` encloses the `A`-pole `1` while keeping `0` and the `B`-pole `-v⁻¹`
outside its closed disc whenever `0 < v`. -/
theorem isAPoleCircleW_twoSpeed_one_half (m n : ℕ) {v : ℝ} (hv : 0 < v) :
    IsAPoleCircleW (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => v) 1 (1 / 2) := by
  rw [IsAPoleCircleW_def]
  refine ⟨by norm_num, fun _ => by simp [Metric.mem_ball], ?_, fun _ => ?_⟩
  · rw [Metric.mem_closedBall, not_le, dist_zero_left, norm_one]; norm_num
  · rw [Metric.mem_closedBall, not_le, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      ← Complex.ofReal_one, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith [inv_pos.mpr hv])]
    linarith [inv_pos.mpr hv]

/-- Contour-integral representation of `twoSpeedWinProb m n v` for `0 < m` and `0 < v`. -/
theorem twoSpeedWinProb_eq_contourIntegral {m n : ℕ} (hm : 0 < m) {v : ℝ} (hv : 0 < v)
    {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleW (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => v) c R) :
    (twoSpeedWinProb m n v : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), (1 / t) * (1 / (1 - t)) ^ m * (1 / (1 + (v : ℂ) * t)) ^ n := by
  have hint := contourIntegralW_eq_scatteringWinProb_all hm (fun _ : Fin m => (1 : ℝ))
    (fun _ : Fin n => v) (fun _ => one_pos) (fun _ => hv) hc
  have hfun : directIntegrandW (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => v) =
      fun t : ℂ => (1 / t) * (1 / (1 - t)) ^ m * (1 / (1 + (v : ℂ) * t)) ^ n := by
    ext t; rw [directIntegrandW_def]
    simp only [Complex.ofReal_one, one_mul, Finset.prod_const, Finset.card_fin]; ring
  rw [twoSpeedWinProb_def, ← List.ofFn_const m (1 : ℝ), ← List.ofFn_const n v, ← hint, hfun]

/-- Iterated-derivative formula for `twoSpeedWinProb m n v` (`0 < m`, `0 < v`). -/
theorem twoSpeedWinProb_eq_iteratedDeriv {m n : ℕ} (hm : 0 < m) {v : ℝ} (hv : 0 < v) :
    (twoSpeedWinProb m n v : ℂ) =
      ((-1 : ℂ) ^ (m + 1) / ((m - 1).factorial : ℂ)) *
        iteratedDeriv (m - 1) (fun t : ℂ => 1 / (t * (1 + (v : ℂ) * t) ^ n)) 1 := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  have hc := isAPoleCircleW_twoSpeed_one_half (m' + 1) n hv
  rw [twoSpeedWinProb_eq_contourIntegral (Nat.succ_pos m') hv hc]
  have hf_eq : (fun t : ℂ => (1 / t) * (1 / (1 - t)) ^ (m' + 1) * (1 / (1 + (v : ℂ) * t)) ^ n) =
      directIntegrandW (fun _ : Fin (m' + 1) => (1 : ℝ)) (fun _ : Fin n => v) := by
    ext t; rw [directIntegrandW_def]
    simp only [Complex.ofReal_one, one_mul, Finset.prod_const, Finset.card_fin]; ring
  have hc' := hc; rw [IsAPoleCircleW_def] at hc'; rcases hc' with ⟨hR, _, h0_out, hb_out⟩
  have hint := circleIntegral_directIntegrandW_eq_sum
    (fun _ : Fin (m' + 1) => (1 : ℝ)) (fun _ : Fin n => v) 1 hR {1}
    (fun s hs => by rw [Finset.mem_singleton.mp hs]; norm_num [Metric.mem_ball])
    (fun h => absurd h h0_out) (fun _ _ => by simp) (fun j h => absurd h (hb_out j))
  rw [Finset.sum_singleton] at hint
  let g : ℂ → ℂ := fun t => 1 / (t * (1 + (v : ℂ) * t) ^ n)
  have hv1 : 1 + (v : ℂ) * 1 ≠ 0 := by
    rw [mul_one]; exact_mod_cast (by linarith : (0 : ℝ) < 1 + v).ne'
  have hg_ana : AnalyticAt ℂ g 1 := analyticAt_const.div
    (analyticAt_id.mul ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow n))
    (mul_ne_zero one_ne_zero (pow_ne_zero n hv1))
  have hrewrite : directIntegrandW (fun _ : Fin (m' + 1) => (1 : ℝ)) (fun _ : Fin n => v) =
      fun t : ℂ => (-1 : ℂ) ^ (m' + 1) * (g t / (t - 1) ^ (m' + 1)) := by
    ext t; rw [← hf_eq]; dsimp only
    rw [show (1 / (1 - t)) ^ (m' + 1) = (-1 : ℂ) ^ (m' + 1) / (t - 1) ^ (m' + 1) from by
      rw [show (1 : ℂ) - t = -(t - 1) from by ring, one_div, inv_neg, ← one_div,
        ← neg_one_mul (1 / (t - 1)), mul_pow, one_div_pow]; ring]
    simp only [g, one_div_pow]; ring
  rw [hf_eq, hint, hrewrite, TauCeti.Contour.residue_const_mul,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_ana m', Nat.add_sub_cancel,
    show -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (2 * (Real.pi : ℂ) * Complex.I *
        ((-1 : ℂ) ^ (m' + 1) * (iteratedDeriv m' g 1 / (m'.factorial : ℂ)))) =
      ((-1 : ℂ) ^ (m' + 1 + 1) / (m'.factorial : ℂ)) * iteratedDeriv m' g 1 from by
      rw [pow_succ (-1 : ℂ) (m' + 1)]; field_simp [Complex.two_pi_I_ne_zero]]

private lemma nat_mul_choose_add_eq (n r : ℕ) :
    n * Nat.choose (n + r) r = (r + 1) * Nat.choose (n + r) (r + 1) := by
  have h := Nat.choose_succ_right_eq (n + r) r; rw [Nat.add_sub_cancel] at h; linarith

private lemma iteratedDeriv_inv_affine_pow (a b : ℂ) (r n' : ℕ) {t₀ : ℂ}
    (ht₀ : a + b * t₀ ≠ 0) :
    iteratedDeriv r (fun t : ℂ => ((a + b * t)⁻¹) ^ (n' + 1)) t₀ =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) * (Nat.choose (n' + r) r : ℂ) *
        b ^ r * ((a + b * t₀)⁻¹) ^ (n' + 1 + r) := by
  induction r generalizing n' t₀ with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ']
      have hev : ∀ᶠ t in 𝓝 t₀, a + b * t ≠ 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne ht₀
      have hderiv : deriv (fun t : ℂ => ((a + b * t)⁻¹) ^ (n' + 1)) =ᶠ[𝓝 t₀]
          fun t : ℂ => -((n' + 1 : ℕ) : ℂ) * b * ((a + b * t)⁻¹) ^ (n' + 2) := by
        filter_upwards [hev] with t ht
        have hd1 : HasDerivAt (fun w : ℂ => a + b * w) b t := by
          simpa using ((hasDerivAt_id t).const_mul b).const_add a
        have hd2 : HasDerivAt (fun w : ℂ => ((a + b * w)⁻¹) ^ (n' + 1))
            (((n' + 1 : ℕ) : ℂ) * ((a + b * t)⁻¹) ^ n' * (-b / (a + b * t) ^ 2)) t := by
          convert (hd1.inv ht).pow (n' + 1); omega
        rw [hd2.deriv, div_eq_mul_inv,
          show ((a + b * t) ^ 2)⁻¹ = ((a + b * t)⁻¹) ^ 2 from (inv_pow _ 2).symm,
          show ((n' + 1 : ℕ) : ℂ) * ((a + b * t)⁻¹) ^ n' * (-b * ((a + b * t)⁻¹) ^ 2) =
            -((n' + 1 : ℕ) : ℂ) * b * (((a + b * t)⁻¹) ^ n' * ((a + b * t)⁻¹) ^ 2) from by
            ring, ← pow_add]
      rw [hderiv.iteratedDeriv_eq r, iteratedDeriv_const_mul_field, ih (n' + 1) ht₀]
      have hnat : ((n' + 1 : ℕ) : ℂ) * (r.factorial : ℂ) * (Nat.choose (n' + 1 + r) r : ℂ) =
          ((r + 1).factorial : ℂ) * (Nat.choose (n' + 1 + r) (r + 1) : ℂ) := by
        rw [Nat.factorial_succ]
        exact_mod_cast (by
          have h := nat_mul_choose_add_eq (n' + 1) r
          calc (n' + 1) * r.factorial * Nat.choose (n' + 1 + r) r
              = r.factorial * ((n' + 1) * Nat.choose (n' + 1 + r) r) := by ring
            _ = r.factorial * ((r + 1) * Nat.choose (n' + 1 + r) (r + 1)) := by rw [h]
            _ = (r + 1) * r.factorial * Nat.choose (n' + 1 + r) (r + 1) := by ring)
      rw [show n' + 1 + 1 + r = n' + 1 + (r + 1) from by omega, pow_succ (-1 : ℂ) r, pow_succ b r,
        show (-((n' + 1 : ℕ) : ℂ) * b) *
            ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (Nat.choose (n' + 1 + r) r : ℂ) *
              b ^ r * ((a + b * t₀)⁻¹) ^ (n' + 1 + (r + 1))) =
          ((-1 : ℂ) ^ r * -1) *
            (((n' + 1 : ℕ) : ℂ) * (r.factorial : ℂ) * (Nat.choose (n' + 1 + r) r : ℂ)) *
            (b ^ r * b) * ((a + b * t₀)⁻¹) ^ (n' + 1 + (r + 1)) from by ring, hnat,
        show n' + 1 + r = n' + (r + 1) from by omega]
      ring

private lemma coeff_iteratedDeriv_inv_mul_pow (k n' : ℕ) {v : ℂ} (hv : 1 + v ≠ 0) :
    ((-1 : ℂ) ^ (k + 2) / (k.factorial : ℂ)) *
        iteratedDeriv k (fun t : ℂ => 1 / (t * (1 + v * t) ^ (n' + 1))) 1 =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (n' + i) i : ℂ) * (v ^ i / (1 + v) ^ (n' + 1 + i)) := by
  let f₁ : ℂ → ℂ := fun t => t⁻¹; let f₂ : ℂ → ℂ := fun t => ((1 + v * t)⁻¹) ^ (n' + 1)
  have hfun : (fun t : ℂ => 1 / (t * (1 + v * t) ^ (n' + 1))) = f₁ * f₂ := by
    ext t; simp only [Pi.mul_apply, f₁, f₂, one_div, mul_inv, inv_pow]
  have hf₁ : ContDiffAt ℂ k f₁ 1 := (analyticAt_id.inv one_ne_zero).contDiffAt
  have hf₂ : ContDiffAt ℂ k f₂ 1 :=
    (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv
      (by simpa using hv)).pow (n' + 1)).contDiffAt
  rw [hfun, iteratedDeriv_mul hf₁ hf₂, Finset.mul_sum]
  have hterms : ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k + 2) / (k.factorial : ℂ)) *
      ((k.choose j : ℂ) * iteratedDeriv j f₁ 1 * iteratedDeriv (k - j) f₂ 1) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (n' + (k - j)) (k - j) : ℂ) *
          (v ^ (k - j) / (1 + v) ^ (n' + 1 + (k - j))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hd1 : iteratedDeriv j f₁ 1 = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
      simpa [f₁] using iteratedDeriv_inv_affine_pow 0 1 j 0 (t₀ := 1) (by simp)
    have hd2 : iteratedDeriv (k - j) f₂ 1 = (-1 : ℂ) ^ (k - j) * ((k - j).factorial : ℂ) *
        (Nat.choose (n' + (k - j)) (k - j) : ℂ) * v ^ (k - j) *
        ((1 + v)⁻¹) ^ (n' + 1 + (k - j)) := by
      simpa [f₂] using iteratedDeriv_inv_affine_pow 1 v (k - j) n' (t₀ := 1) (by simpa using hv)
    have hsign : (-1 : ℂ) ^ (k + 2) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - j) = 1 := by
      rw [← pow_add, ← pow_add, show k + 2 + j + (k - j) = 2 * (k + 1) from by omega, pow_mul]
      norm_num
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcomb : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    rw [hd1, hd2, show ((-1 : ℂ) ^ (k + 2) / (k.factorial : ℂ)) *
        ((k.choose j : ℂ) * ((-1 : ℂ) ^ j * (j.factorial : ℂ)) *
          ((-1 : ℂ) ^ (k - j) * ((k - j).factorial : ℂ) *
            (Nat.choose (n' + (k - j)) (k - j) : ℂ) * v ^ (k - j) *
            ((1 + v)⁻¹) ^ (n' + 1 + (k - j)))) =
        ((-1 : ℂ) ^ (k + 2) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - j)) *
          ((k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) / (k.factorial : ℂ)) *
          ((Nat.choose (n' + (k - j)) (k - j) : ℂ) *
            (v ^ (k - j) * ((1 + v)⁻¹) ^ (n' + 1 + (k - j)))) from by ring,
      hsign, hcomb, div_self hk0, one_mul, one_mul, inv_pow, ← div_eq_mul_inv]
  rw [hterms]
  refine Finset.sum_bij (fun j _ => k - j) (fun j _ => Finset.mem_range.mpr (by omega))
    (fun j₁ hj₁ j₂ hj₂ h => by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun i hi => ⟨k - i, Finset.mem_range.mpr (by omega), by
      have := Finset.mem_range.mp hi; omega⟩) (fun _ _ => rfl)

/-- Closed-form binomial sum for `twoSpeedWinProb m n v` (`0 < m`, `0 < n`, `0 < v`). -/
theorem twoSpeedWinProb_eq_sum_choose {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    twoSpeedWinProb m n v =
      ∑ i ∈ Finset.range m, (Nat.choose (n + i - 1) i : ℝ) * (v ^ i / (1 + v) ^ (n + i)) := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rcases n with _ | n'; · exact absurd hn (Nat.lt_irrefl 0)
  apply Complex.ofReal_injective
  have hvC : (1 : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + v).ne'
  rw [twoSpeedWinProb_eq_iteratedDeriv (Nat.succ_pos m') hv, Nat.succ_sub_one,
    show m'.succ + 1 = m' + 2 from rfl, coeff_iteratedDeriv_inv_mul_pow m' n' hvC]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [show n'.succ + i - 1 = n' + i from by omega]

/-- All-`A` win probability against zero `B` particles is `1` when `0 < m`. -/
theorem sameSpeedWinProb_zero_right {m : ℕ} (hm : 0 < m) : sameSpeedWinProb m 0 = 1 := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rw [sameSpeedWinProb_def, List.replicate_succ, List.replicate_zero, scatteringWinProb_cons_nil]

/-- Zero-`A` win probability against any number of `B` particles is `0`. -/
@[simp]
theorem sameSpeedWinProb_zero_left (n : ℕ) : sameSpeedWinProb 0 n = 0 := by
  rw [sameSpeedWinProb_def, List.replicate_zero, scatteringWinProb_nil_left]

/-- Complementarity for equal-speed particle groups whenever at least one particle is present. -/
theorem sameSpeedWinProb_add_swap {m n : ℕ} (hne : 0 < m ∨ 0 < n) :
    sameSpeedWinProb m n + sameSpeedWinProb n m = 1 := by
  rw [sameSpeedWinProb_def, sameSpeedWinProb_def]
  refine scatteringWinProb_add_swap _ _
    (fun x hx => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx; exact one_pos)
    (fun y hy => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy; exact one_pos) ?_
  rcases hne with hm | hn <;> [exact Or.inl (by simp [hm.ne']); exact Or.inr (by simp [hn.ne'])]

/-- Equal-size equal-speed collision symmetry: `sameSpeedWinProb k k = 1 / 2` for `0 < k`. -/
theorem sameSpeedWinProb_diag {k : ℕ} (hk : 0 < k) : sameSpeedWinProb k k = 1 / 2 := by
  have h := sameSpeedWinProb_add_swap (m := k) (n := k) (Or.inl hk); linarith

/-- Contour-integral representation of `sameSpeedWinProb m n` for `0 < m`. -/
theorem sameSpeedWinProb_eq_contourIntegral {m n : ℕ} (hm : 0 < m) {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleW (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) c R) :
    (sameSpeedWinProb m n : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), (1 / t) * (1 / (1 - t)) ^ m * (1 / (1 + t)) ^ n := by
  rw [sameSpeedWinProb_eq_twoSpeedWinProb]
  simpa using twoSpeedWinProb_eq_contourIntegral hm one_pos hc

/-- Iterated-derivative representation of `sameSpeedWinProb m n` (`0 < m`). -/
theorem sameSpeedWinProb_eq_iteratedDeriv {m n : ℕ} (hm : 0 < m) :
    (sameSpeedWinProb m n : ℂ) =
      ((-1 : ℂ) ^ (m + 1) / ((m - 1).factorial : ℂ)) *
        iteratedDeriv (m - 1) (fun t : ℂ => 1 / (t * (1 + t) ^ n)) 1 := by
  rw [sameSpeedWinProb_eq_twoSpeedWinProb]
  simpa using twoSpeedWinProb_eq_iteratedDeriv hm one_pos

/-- Closed-form binomial sum for `sameSpeedWinProb m n` (`0 < m`, `0 < n`). -/
theorem sameSpeedWinProb_eq_sum_choose {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    sameSpeedWinProb m n =
      ∑ i ∈ Finset.range m, (Nat.choose (n + i - 1) i : ℝ) * (2 : ℝ) ^ (-(n + i : ℤ)) := by
  rw [sameSpeedWinProb_eq_twoSpeedWinProb, twoSpeedWinProb_eq_sum_choose hm hn one_pos]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, one_add_one_eq_two, one_div, ← Int.natCast_add, zpow_neg, zpow_natCast]

/-- Symmetric `t`-plane contour integral `(1 / t) * (1 / (1 + t ^ 2)) ^ k` for
`sameSpeedWinProb k k` when `0 < k`. -/
theorem sameSpeedWinProb_diag_eq_contourIntegralT {k : ℕ} (hk : 0 < k) {c : ℂ} {R : ℝ}
    (hc : IsAPoleCircleT (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => (1 : ℝ)) c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), (1 / t) * (1 / (1 + t ^ 2)) ^ k =
      (sameSpeedWinProb k k : ℂ) := by
  have hint := contourIntegralT_eq_scatteringWinProb hk hk (fun _ : Fin k => (1 : ℝ))
    (fun _ : Fin k => (1 : ℝ)) (fun _ => one_pos) (fun _ => one_pos) hc
  have hfun : directIntegrandT (fun _ : Fin k => (1 : ℝ)) (fun _ : Fin k => (1 : ℝ)) =
      fun t : ℂ => (1 / t) * (1 / (1 + t ^ 2)) ^ k := by
    ext t; rw [directIntegrandT_def]
    simp only [Complex.ofReal_one, mul_one, Finset.prod_const, Finset.card_fin]
    have hsq : (1 + Complex.I * t) * (1 - Complex.I * t) = 1 + t ^ 2 := by
      linear_combination -t ^ 2 * Complex.I_sq
    rw [← mul_pow, one_div_mul_one_div, hsq, mul_comm _ (1 / t)]
  rw [sameSpeedWinProb_def, ← List.ofFn_const k (1 : ℝ), ← hint, hfun]

private lemma norm_one_add_sq_exp_ge {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (θ : ℝ) :
    (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ := by
  let w : ℂ := ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2
  have hw : ‖w‖ ≤ 1 / 4 := by
    simp only [w, norm_pow, norm_mul, Complex.norm_of_nonneg hr0, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + w‖ + ‖w‖ := by simpa using norm_sub_le ((1 : ℂ) + w) w
  linarith

private lemma tendsto_semicircle_weighted (n : ℕ) (g : ℝ → ℂ) (hg_cont : Continuous g)
    {M : ℝ} (hg_norm : ∀ θ, ‖g θ‖ ≤ M) :
    Filter.Tendsto (fun r : ℝ => ∫ θ in Real.pi..(0 : ℝ),
        g θ / (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in Real.pi..(0 : ℝ), g θ)) := by
  let F : ℝ → ℝ → ℂ := fun r θ =>
    g θ / (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M * (4 / 3 : ℝ) ^ n) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hIoo] with r hr
    refine (hg_cont.div ?_ fun θ => ?_).aestronglyMeasurable
    · exact ((continuous_const.add ((continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).pow 2)).pow
        n)
    · refine pow_ne_zero n fun h0 => ?_
      have := norm_one_add_sq_exp_ge hr.1.le hr.2.le θ; rw [h0, norm_zero] at this; linarith
  · filter_upwards [hIoo] with r hr
    refine ae_of_all _ fun θ _ => ?_
    simp only [norm_div, norm_pow]
    have hden := norm_one_add_sq_exp_ge hr.1.le hr.2.le θ
    have hinv : (‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ ^ n)⁻¹ ≤
        (4 / 3 : ℝ) ^ n := by
      rw [← inv_pow, show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ from by norm_num]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hden) n
    rw [div_eq_mul_inv]
    exact mul_le_mul (hg_norm θ) hinv (by positivity) (le_trans (norm_nonneg _) (hg_norm 0))
  · refine ae_of_all _ fun θ _ => ?_
    have hcont : ContinuousAt (fun r : ℝ => F r θ) 0 := by
      refine continuousAt_const.div ?_ (by simp)
      exact ((continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).pow 2)).pow
        n).continuousAt
    simpa [F] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Upper-semicircular contour evaluation of `sameSpeedWinProb n n` (`0 < n`): along the clockwise
arc `θ ↦ r * exp (I * θ)` from `π` to `0` with Jacobian `I * r * exp (I * θ)`, the normalized
integral converges as `r → 0⁺` to `sameSpeedWinProb n n` (`1 / 2`). -/
theorem tendsto_semicircle_sameSpeed_diag {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in Real.pi..(0 : ℝ),
        (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
          (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sameSpeedWinProb n n : ℂ)) := by
  rw [sameSpeedWinProb_diag hn]
  have hlim := (tendsto_semicircle_weighted n (fun _ => Complex.I) continuous_const
    (M := 1) (fun _ => by simp)).const_mul (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
  have heval : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ _ in Real.pi..(0 : ℝ), Complex.I) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp [hpi, hI]; ring
  rw [heval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hrC, hexp]

/-- Erratum counterexample for the semicircular contour formula when the Jacobian factor
`I * r * exp (I * θ)` is omitted: multiplying by `r` converges to `-1 / π` as `r → 0⁺`, so the
literal Jacobian-omitted expression has no finite complex limit as `r → 0⁺` (in particular, it
never converges to `1 / 2` or `sameSpeedWinProb n n`). -/
theorem erratum_semicircle_missing_jacobian_counterexample (n : ℕ) :
    Filter.Tendsto (fun r : ℝ => (r : ℂ) * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in Real.pi..(0 : ℝ),
        (1 : ℂ) / (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (Real.pi : ℂ)))) ∧
    ∀ L : ℂ, ¬ Filter.Tendsto (fun r : ℝ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in Real.pi..(0 : ℝ),
        (1 : ℂ) / (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have hg_cont : Continuous (fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).inv₀
      fun _ => Complex.exp_ne_zero _
  have hg_norm : ∀ θ : ℝ, ‖(Complex.exp (Complex.I * (θ : ℂ)))⁻¹‖ ≤ 1 := fun θ => by
    rw [norm_inv, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, inv_one]
  have hint_g : ∫ θ in Real.pi..(0 : ℝ), (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      2 * Complex.I := by
    have hderiv : ∀ θ ∈ Set.uIcc Real.pi (0 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.I * Complex.exp (-(Complex.I * (x : ℂ))))
          ((Complex.exp (Complex.I * (θ : ℂ)))⁻¹) θ := fun θ _ => by
      have hd := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).neg.cexp).const_mul
        Complex.I
      refine hd.congr_deriv ?_
      simp only [Pi.neg_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
        Complex.exp_neg]
      linear_combination -Complex.I_sq * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    rw [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num; ring
  have hlim1 : Filter.Tendsto (fun r : ℝ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in Real.pi..(0 : ℝ),
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ /
          (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (Real.pi : ℂ)))) := by
    have h := (tendsto_semicircle_weighted n _ hg_cont hg_norm).const_mul
      (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
    have heval : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∫ θ in Real.pi..(0 : ℝ), (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) =
        -(1 / (Real.pi : ℂ)) := by
      rw [hint_g]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hpi, hI]
    rwa [heval] at h
  have hr_lim : Filter.Tendsto (fun r : ℝ => (r : ℂ) * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in Real.pi..(0 : ℝ),
        (1 : ℂ) / (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (1 + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) ^ n)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (Real.pi : ℂ)))) := by
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [← mul_assoc (r : ℂ), mul_comm (r : ℂ),
      mul_assoc (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    field_simp [hrC, Complex.exp_ne_zero (Complex.I * (θ : ℂ))]
  refine ⟨hr_lim, fun L hbad => ?_⟩
  have hr0 : Filter.Tendsto (fun r : ℝ => (r : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [Complex.ofReal_zero] at hr0
  have hmul0 := hr0.mul hbad
  rw [zero_mul] at hmul0
  have heq : -(1 / (Real.pi : ℂ)) = 0 := tendsto_nhds_unique hr_lim hmul0
  exact (neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) heq

end

end Papers.arxiv_2211_09709
