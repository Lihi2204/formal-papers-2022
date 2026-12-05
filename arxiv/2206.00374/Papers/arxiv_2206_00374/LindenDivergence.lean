module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo R. Ferreira, "A note on forward
   iteration of inner functions", arXiv:2206.00374 (v1), https://arxiv.org/abs/2206.00374, DOI:
   https://doi.org/10.1112/blms.12779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00374.InnerIteration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ferreira Forward Iteration and Linden's Everywhere-Divergent Blaschke Products

Canonical definitions and interior convergence for `\label{thm:ex}` of G. R. Ferreira, *A note on
forward iteration of inner functions* (`arXiv:2206.00374`), together with the repaired
multiplicative everywhere-divergence theorem of C. N. Linden (1976).

## Main declarations

- `Papers.arxiv_2206_00374.ferreiraAngle`, `Papers.arxiv_2206_00374.ferreiraZero`,
  `Papers.arxiv_2206_00374.ferreiraStepMap`,
  `Papers.arxiv_2206_00374.ferreiraStepMap_eq`: Frostman-angle sequence and degree-two Blaschke
  step maps on the
  unit disc `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2206_00374.norm_one_sub_real_mul_sq`,
  `Papers.arxiv_2206_00374.norm_mul_normalizedBlaschkeFactor_sub_le_of_norm_lt_one`,
  `Papers.arxiv_2206_00374.norm_mul_normalizedBlaschkeFactor_sub_le_of_ne_exp`: exact quadratic
  modulus identity
  and interior/boundary displacement bounds.
- `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp`: locally uniform
  convergence of
  `forwardComp (ferreiraStepMap r)` on `ball (0 : ℂ) 1` to a non-constant holomorphic self-map
  fixing `0`.
- `Papers.arxiv_2206_00374.lindenPartialProd`,
  `Papers.arxiv_2206_00374.linden_blaschkeProduct_diverges_everywhere`,
  `Papers.arxiv_2206_00374.exists_linden_divergent_blaschkeProduct`: Linden's repaired
  multiplicative theorem
  (with `Monotone r`) and explicit witness `r n = 1 - 1 / ((n + 4) * (Real.log (n + 4)) ^ 2)`.

## Source correspondence

- `main.tex` (`\label{thm:ex}`, lines 130–140 and 281–288):
  - Interior locally uniform convergence:
    `Papers.arxiv_2206_00374.tendstoLocallyUniformlyOn_ferreira_forwardComp`.
  - Repaired multiplicative boundary divergence (Linden 1976):
    `Papers.arxiv_2206_00374.linden_blaschkeProduct_diverges_everywhere`,
    `Papers.arxiv_2206_00374.exists_linden_divergent_blaschkeProduct`.

## Formalization Notes

See `Papers.arxiv_2206_00374.BoundaryCounterexample` for the compiling counterexample disproving
the unconditional forward-iteration boundary-divergence claim of `\label{thm:ex}`. This module
proves interior convergence unconditionally and establishes the sharp repaired multiplicative
theorem (Linden 1976) with `Monotone r`.
-/

@[expose] public section

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2206_00374

section FerreiraDefinitions

/-- Cumulative Frostman-type angle `θ_n := ∑_{i=0}^n (1 - r_i) log (1 / (1 - r_i))`. -/
noncomputable def ferreiraAngle (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (1 - r i) * Real.log (1 / (1 - r i))

/-- Definitional unfolding of `Papers.arxiv_2206_00374.ferreiraAngle`. -/
theorem ferreiraAngle_def (r : ℕ → ℝ) (n : ℕ) :
    ferreiraAngle r n = ∑ i ∈ Finset.range (n + 1), (1 - r i) * Real.log (1 / (1 - r i)) := rfl

@[simp] theorem ferreiraAngle_zero (r : ℕ → ℝ) :
    ferreiraAngle r 0 = (1 - r 0) * Real.log (1 / (1 - r 0)) := by simp [ferreiraAngle]

/-- Stepwise recurrence for `Papers.arxiv_2206_00374.ferreiraAngle`. -/
theorem ferreiraAngle_succ (r : ℕ → ℝ) (n : ℕ) :
    ferreiraAngle r (n + 1) =
      ferreiraAngle r n + (1 - r (n + 1)) * Real.log (1 / (1 - r (n + 1))) := by
  rw [ferreiraAngle_def, ferreiraAngle_def, Finset.sum_range_succ]

/-- The `n`-th Ferreira zero `z_n := r_n exp (i θ_n)`. -/
noncomputable def ferreiraZero (r : ℕ → ℝ) (n : ℕ) : ℂ :=
  (r n : ℂ) * Complex.exp ((ferreiraAngle r n : ℂ) * Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2206_00374.ferreiraZero`. -/
theorem ferreiraZero_def (r : ℕ → ℝ) (n : ℕ) :
    ferreiraZero r n = (r n : ℂ) * Complex.exp ((ferreiraAngle r n : ℂ) * Complex.I) := rfl

/-- Modulus of `Papers.arxiv_2206_00374.ferreiraZero` when `0 ≤ r n`. -/
theorem norm_ferreiraZero {r : ℕ → ℝ} {n : ℕ} (hr : 0 ≤ r n) : ‖ferreiraZero r n‖ = r n := by
  rw [ferreiraZero_def, norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Non-vanishing of `Papers.arxiv_2206_00374.ferreiraZero` when `0 < r n`. -/
theorem ferreiraZero_ne_zero {r : ℕ → ℝ} {n : ℕ} (hr : 0 < r n) : ferreiraZero r n ≠ 0 := by
  intro h; have hn := norm_ferreiraZero hr.le; rw [h, norm_zero] at hn; linarith

/-- Unit-disc membership of `Papers.arxiv_2206_00374.ferreiraZero` when `r n ∈ (0, 1)`. -/
theorem ferreiraZero_mem_ball {r : ℕ → ℝ} {n : ℕ} (hr : r n ∈ Set.Ioo (0 : ℝ) 1) :
    ferreiraZero r n ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ferreiraZero hr.1.le]; exact hr.2

/-- The `n`-th Ferreira degree-two Blaschke step map
`b_n(z) = z * normalizedBlaschkeFactor (ferreiraZero r n) z`. -/
noncomputable def ferreiraStepMap (r : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z * normalizedBlaschkeFactor (ferreiraZero r n) z

/-- Definitional unfolding of `Papers.arxiv_2206_00374.ferreiraStepMap`. -/
theorem ferreiraStepMap_def (r : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    ferreiraStepMap r n z = z * normalizedBlaschkeFactor (ferreiraZero r n) z := rfl

@[simp] theorem ferreiraStepMap_zero (r : ℕ → ℝ) (n : ℕ) : ferreiraStepMap r n 0 = 0 := by
  simp [ferreiraStepMap]

/-- Explicit Blaschke-factor expression for `Papers.arxiv_2206_00374.ferreiraStepMap` matching the
source formula
`b_n(z) = z * (|z_n| / z_n) * ((z_n - z) / (1 - conj z_n * z))`. -/
theorem ferreiraStepMap_eq {r : ℕ → ℝ} {n : ℕ} (hr : 0 < r n) (z : ℂ) :
    ferreiraStepMap r n z =
      z * ((‖ferreiraZero r n‖ : ℂ) / ferreiraZero r n) *
        ((ferreiraZero r n - z) / (1 - starRingEnd ℂ (ferreiraZero r n) * z)) := by
  have ha0 := ferreiraZero_ne_zero hr
  have hn0 : (‖ferreiraZero r n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  rw [ferreiraStepMap_def, normalizedBlaschkeFactor_def, ite_eq_right ha0, ← mul_assoc]
  congr 2; rw [div_eq_div_iff hn0 ha0]
  have hcm := Complex.conj_mul' (ferreiraZero r n); rw [sq] at hcm; exact hcm

/-- Modulus bound `‖normalizedBlaschkeFactor a z‖ ≤ 1` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem norm_normalizedBlaschkeFactor_le_one_of_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖normalizedBlaschkeFactor a z‖ ≤ 1 := by
  rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  rcases eq_or_lt_of_le hz with hz1 | hz1
  · have h := norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one ha hz1
    rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr] at h; exact h.le
  · exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz1 ha).le

/-- Forward iterates of Ferreira step maps are contractions on the closed unit disc. -/
theorem norm_forwardComp_ferreiraStepMap_le {r : ℕ → ℝ} {N : ℕ}
    (hr : ∀ k ≤ N, r k ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖forwardComp (ferreiraStepMap r) N z‖ ≤ ‖z‖ := by
  induction N with
  | zero =>
    rw [forwardComp_zero, ferreiraStepMap_def, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg z) (norm_normalizedBlaschkeFactor_le_one_of_le
      (by rw [norm_ferreiraZero (hr 0 le_rfl).1.le]; exact (hr 0 le_rfl).2) hz)
  | succ k ih =>
    have hk := ih fun i hi ↦ hr i (Nat.le_succ_of_le hi)
    rw [forwardComp_succ, ferreiraStepMap_def, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_normalizedBlaschkeFactor_le_one_of_le
      (by rw [norm_ferreiraZero (hr (k + 1) le_rfl).1.le]; exact (hr (k + 1) le_rfl).2)
      (hk.trans hz))).trans hk

/-- Forward iterates of Ferreira step maps preserve the unit circle `‖z‖ = 1`. -/
theorem norm_forwardComp_ferreiraStepMap_eq_one {r : ℕ → ℝ} {N : ℕ}
    (hr : ∀ k ≤ N, r k ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖forwardComp (ferreiraStepMap r) N z‖ = 1 := by
  induction N with
  | zero =>
    rw [forwardComp_zero, ferreiraStepMap_def, norm_mul, hz, one_mul]
    exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
      (by rw [norm_ferreiraZero (hr 0 le_rfl).1.le]; exact (hr 0 le_rfl).2) hz
  | succ k ih =>
    have hk := ih fun i hi ↦ hr i (Nat.le_succ_of_le hi)
    rw [forwardComp_succ, ferreiraStepMap_def, norm_mul, hk, one_mul]
    exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one
      (by rw [norm_ferreiraZero (hr (k + 1) le_rfl).1.le]; exact (hr (k + 1) le_rfl).2) hk

private lemma iter_zero (r : ℕ → ℝ) (n : ℕ) : forwardComp (ferreiraStepMap r) n 0 = 0 := by
  induction n with
  | zero => exact ferreiraStepMap_zero r 0
  | succ k ih => rw [forwardComp_succ, ih, ferreiraStepMap_zero]

private lemma differentiableOn_nbf {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    DifferentiableOn ℂ (normalizedBlaschkeFactor a) (ball (0 : ℂ) 1) := by
  rw [show normalizedBlaschkeFactor a = fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) *
      ((a - z) / (1 - starRingEnd ℂ a * z)) from
    funext fun _ ↦ by rw [normalizedBlaschkeFactor_def, ite_eq_right ha0]]
  exact (differentiableOn_const _).mul (((differentiableOn_const _).sub differentiableOn_id).div
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
    fun _ hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha)

private lemma differentiableOn_iter {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    DifferentiableOn ℂ (forwardComp (ferreiraStepMap r) n) (ball (0 : ℂ) 1) := by
  induction n with
  | zero =>
    exact differentiableOn_id.mul
      (differentiableOn_nbf (ferreiraZero_mem_ball (hr 0)) (ferreiraZero_ne_zero (hr 0).1))
  | succ k ih =>
    rw [forwardComp_eq_comp]
    refine (differentiableOn_id.mul (differentiableOn_nbf (ferreiraZero_mem_ball (hr (k + 1)))
      (ferreiraZero_ne_zero (hr (k + 1)).1))).comp ih fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    exact (norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ hr i) hz.le).trans_lt hz

private lemma hasDerivAt_iter_zero {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    HasDerivAt (forwardComp (ferreiraStepMap r) n)
      (∏ i ∈ Finset.range (n + 1), (r i : ℂ)) 0 := by
  have hstep : ∀ k, HasDerivAt (ferreiraStepMap r k) (r k : ℂ) 0 := fun k ↦ by
    have ha0 := ferreiraZero_ne_zero (hr k).1
    have hdiff := (differentiableOn_nbf (ferreiraZero_mem_ball (hr k)) ha0).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hval : normalizedBlaschkeFactor (ferreiraZero r k) 0 = (r k : ℂ) := by
      have hn0 : (‖ferreiraZero r k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
      rw [normalizedBlaschkeFactor_def, ite_eq_right ha0, sub_zero, mul_zero, sub_zero, div_one,
        div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn0,
        norm_ferreiraZero (hr k).1.le]
    have hmul := (hasDerivAt_id (0 : ℂ)).mul hdiff.hasDerivAt
    rw [id_eq, zero_mul, add_zero, one_mul, hval] at hmul
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  induction n with
  | zero => rw [Finset.prod_range_one]; exact hstep 0
  | succ k ih =>
    rw [forwardComp_eq_comp, Finset.prod_range_succ, mul_comm]
    exact (iter_zero r k ▸ hstep (k + 1)).comp 0 ih

end FerreiraDefinitions

section Part1Convergence

/-- Exact quadratic identity `‖1 - r w‖² = r ‖1 - w‖² + (1 - r)(1 - r ‖w‖²)` for `r : ℝ` and
`w : ℂ`. -/
theorem norm_one_sub_real_mul_sq (r : ℝ) (w : ℂ) :
    ‖1 - (r : ℂ) * w‖ ^ 2 = r * ‖1 - w‖ ^ 2 + (1 - r) * (1 - r * ‖w‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma norm_mul_nbf_sub_le_div {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    let a : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖z * normalizedBlaschkeFactor a z - z‖ ≤ 2 * (1 - r) / ‖1 - starRingEnd ℂ a * z‖ := by
  intro a
  have ha_norm : ‖a‖ = r := by
    rw [show a = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl, norm_mul,
      Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha_norm; linarith [hr.1]
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz (ha_norm.symm ▸ hr.2)
  rw [show z * normalizedBlaschkeFactor a z - z = -(z * (1 - normalizedBlaschkeFactor a z)) by ring,
    norm_neg, norm_mul, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, ha_norm, Complex.norm_of_nonneg (sub_nonneg.mpr hr.2.le), ← mul_div_assoc]
  have hunit : ‖starRingEnd ℂ a / (r : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, ha_norm, Complex.norm_of_nonneg hr.1.le, div_self hr.1.ne']
  have hnum : ‖1 + starRingEnd ℂ a / (r : ℂ) * z‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have h2 := mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr hr.2.le)
  linarith [mul_le_mul hz h2 (mul_nonneg (sub_nonneg.mpr hr.2.le) (norm_nonneg _)) zero_le_one]

/-- Interior displacement bound (Bound A): for `r ∈ (0, 1)` and `‖z‖ < 1`,
`‖z * normalizedBlaschkeFactor (r e^{i θ}) z - z‖ ≤ 2 (1 - r) / (1 - ‖z‖)`. -/
theorem norm_mul_normalizedBlaschkeFactor_sub_le_of_norm_lt_one {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z * normalizedBlaschkeFactor ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z - z‖ ≤
      2 * (1 - r) / (1 - ‖z‖) := by
  set a : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have ha_norm : ‖a‖ = r := by
    rw [show a = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl, norm_mul,
      Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_ge : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a * z))
    rw [show (1 - starRingEnd ℂ a * z) - (-(starRingEnd ℂ a * z)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj, ha_norm] at htri; nlinarith [norm_nonneg z, hr.2]
  exact (norm_mul_nbf_sub_le_div hr θ hz.le).trans
    (div_le_div_of_nonneg_left (by linarith [hr.2]) (sub_pos.mpr hz) hden_ge)

/-- Boundary-separation displacement bound (Bound B): for `r ∈ [1/2, 1)`, `‖z‖ ≤ 1`, and
`z ≠ e^{i θ}`, `‖z * normalizedBlaschkeFactor (r e^{i θ}) z - z‖ ≤ 4 (1 - r) / ‖z - e^{i θ}‖`. -/
theorem norm_mul_normalizedBlaschkeFactor_sub_le_of_ne_exp {r : ℝ}
    (hr1 : (1 / 2 : ℝ) ≤ r) (hr2 : r < 1) (θ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hne : z ≠ Complex.exp ((θ : ℂ) * Complex.I)) :
    ‖z * normalizedBlaschkeFactor ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z - z‖ ≤
      4 * (1 - r) / ‖z - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hr2⟩
  set u := Complex.exp ((θ : ℂ) * Complex.I); set a := (r : ℂ) * u; set w := starRingEnd ℂ u * z
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hden_eq : 1 - starRingEnd ℂ a * z = 1 - (r : ℂ) * w := by
    simp [a, w, map_mul, Complex.conj_ofReal, mul_assoc]
  have h1w : ‖1 - w‖ = ‖z - u‖ := by
    have hcu : u * starRingEnd ℂ u = 1 := by
      rw [mul_comm, Complex.conj_mul' u, hu_norm]; norm_num
    calc ‖1 - w‖ = ‖u * (1 - w)‖ := by rw [norm_mul, hu_norm, one_mul]
      _ = ‖u - z‖ := by rw [show u * (1 - w) = u - (u * starRingEnd ℂ u) * z by dsimp [w]; ring,
          hcu, one_mul]
      _ = ‖z - u‖ := norm_sub_rev u z
  have hpos_rem : 0 ≤ (1 - r) * (1 - r * ‖w‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hr2.le) (by
      have : ‖w‖ = ‖z‖ := by simp [w, hu_norm]
      nlinarith [norm_nonneg z, hr.1])
  have hden_ge : ‖z - u‖ / 2 ≤ ‖1 - starRingEnd ℂ a * z‖ :=
    le_of_sq_le_sq (by rw [hden_eq, norm_one_sub_real_mul_sq, h1w]; nlinarith [sq_nonneg ‖z - u‖])
      (norm_nonneg _)
  have hzu_pos : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (norm_mul_nbf_sub_le_div hr θ hz).trans
    ((div_le_div_of_nonneg_left (by linarith) (by positivity) hden_ge).trans_eq (by ring))

/-- Telescoping interior displacement bound along forward iterates of Ferreira step maps. -/
theorem norm_forwardComp_ferreiraStepMap_sub_le_sum {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Ioo (0 : ℝ) 1)
    {m n : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖forwardComp (ferreiraStepMap r) n z - forwardComp (ferreiraStepMap r) m z‖ ≤
      (2 / (1 - ‖z‖)) * ∑ k ∈ Finset.Ioc m n, (1 - r k) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep : ‖forwardComp (ferreiraStepMap r) (k + 1) z -
        forwardComp (ferreiraStepMap r) k z‖ ≤ (2 / (1 - ‖z‖)) * (1 - r (k + 1)) := by
      set w := forwardComp (ferreiraStepMap r) k z
      have hw_le : ‖w‖ ≤ ‖z‖ := norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ hr i) hz.le
      rw [forwardComp_succ, ferreiraStepMap_def, ferreiraZero_def]
      exact (norm_mul_normalizedBlaschkeFactor_sub_le_of_norm_lt_one (hr (k + 1)) _
        (hw_le.trans_lt hz)).trans ((div_le_div_of_nonneg_left (by linarith [(hr (k + 1)).2])
        (sub_pos.mpr hz) (by linarith)).trans_eq (by ring))
    have htri := norm_add_le
      (forwardComp (ferreiraStepMap r) (k + 1) z - forwardComp (ferreiraStepMap r) k z)
      (forwardComp (ferreiraStepMap r) k z - forwardComp (ferreiraStepMap r) m z)
    rw [sub_add_sub_cancel] at htri
    have hIoc : Finset.Ioc m (k + 1) = insert (k + 1) (Finset.Ioc m k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), mul_add]; linarith

private lemma sum_Ioc_eq_range_sub (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ioc m n, f k =
      ∑ k ∈ Finset.range (n + 1), f k - ∑ k ∈ Finset.range (m + 1), f k := by
  have hsdiff : Finset.range (n + 1) \ Finset.range (m + 1) = Finset.Ioc m n := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]; omega
  rw [← hsdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.succ_le_succ hmn))]

/-- Interior convergence for Ferreira's Blaschke step sequence: for any `r : ℕ → ℝ` in `(0, 1)`
with `∑ (1 - r n) < ∞`, the forward compositions `forwardComp (ferreiraStepMap r)` converge locally
uniformly on `ball (0 : ℂ) 1` to a non-constant holomorphic self-map `B` of `ball (0 : ℂ) 1`
fixing `0` with `deriv B 0 ≠ 0`. -/
theorem tendstoLocallyUniformlyOn_ferreira_forwardComp {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (hsum : Summable (fun n ↦ 1 - r n)) :
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B (ball (0 : ℂ) 1) ∧
      MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      B 0 = 0 ∧
      deriv B 0 ≠ 0 ∧
      ¬ (∀ z ∈ ball (0 : ℂ) 1, B z = B 0) ∧
      TendstoLocallyUniformlyOn (forwardComp (ferreiraStepMap r)) B atTop (ball (0 : ℂ) 1) := by
  classical
  let F : ℕ → ℂ → ℂ := forwardComp (ferreiraStepMap r)
  have hcauchy_pt : ∀ z ∈ ball (0 : ℂ) 1, CauchySeq (fun n ↦ F n z) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz; rw [Metric.cauchySeq_iff]; intro ε hε
    have hC : 0 < 2 / (1 - ‖z‖) := div_pos two_pos (sub_pos.mpr hz)
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq)
      (ε / (2 / (1 - ‖z‖))) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_comm, dist_eq_norm]
    have hnn : 0 ≤ ∑ k ∈ Finset.Ioc m n, (1 - r k) :=
      Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hr k).2.le
    have hd := hN (n + 1) (by omega) (m + 1) (by omega)
    rw [Real.dist_eq, ← sum_Ioc_eq_range_sub _ hmn, abs_of_nonneg hnn] at hd
    exact (norm_forwardComp_ferreiraStepMap_sub_le_sum hr hmn hz).trans_lt
      ((mul_lt_mul_of_pos_left hd hC).trans_eq (mul_div_cancel₀ ε hC.ne'))
  choose B hB_pt using fun z (hz : z ∈ ball (0 : ℂ) 1) ↦
    cauchySeq_tendsto_of_complete (hcauchy_pt z hz)
  let B' : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then B z hz else 0
  have hB'_pt : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (B' z)) := fun z hz ↦ by
    have hEq : B' z = B z hz := dite_eq_left hz; rw [hEq]; exact hB_pt z hz
  have hunif_cb : ∀ ρ < (1 : ℝ), TendstoUniformlyOn F B' atTop (closedBall (0 : ℂ) ρ) := by
    intro ρ hρ; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hC : 0 < 2 / (1 - ρ) := div_pos two_pos (sub_pos.mpr hρ)
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq)
      (ε / (2 * (2 / (1 - ρ)))) (by positivity)
    filter_upwards [eventually_ge_atTop N] with m hm z hz
    rw [mem_closedBall_zero_iff] at hz; have hz1 : ‖z‖ < 1 := hz.trans_lt hρ
    have hbound : ∀ n ≥ m, ‖F n z - F m z‖ ≤ ε / 2 := fun n hmn ↦ by
      have hnn : 0 ≤ ∑ k ∈ Finset.Ioc m n, (1 - r k) :=
        Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hr k).2.le
      have hd := hN (n + 1) (by omega) (m + 1) (by omega)
      rw [Real.dist_eq, ← sum_Ioc_eq_range_sub _ hmn, abs_of_nonneg hnn] at hd
      calc ‖F n z - F m z‖ ≤ (2 / (1 - ‖z‖)) * ∑ k ∈ Finset.Ioc m n, (1 - r k) :=
            norm_forwardComp_ferreiraStepMap_sub_le_sum hr hmn hz1
        _ ≤ (2 / (1 - ρ)) * ∑ k ∈ Finset.Ioc m n, (1 - r k) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hρ) (by linarith)) hnn
        _ ≤ (2 / (1 - ρ)) * (ε / (2 * (2 / (1 - ρ)))) := mul_le_mul_of_nonneg_left hd.le hC.le
        _ = ε / 2 := by field_simp [hC.ne']
    have hle_half : ‖B' z - F m z‖ ≤ ε / 2 :=
      le_of_tendsto ((continuous_norm.continuousAt.tendsto).comp
        ((hB'_pt z (mem_ball_zero_iff.mpr hz1)).sub tendsto_const_nhds))
        (eventually_atTop.mpr ⟨m, hbound⟩)
    rw [dist_eq_norm]; linarith
  have hloc : TendstoLocallyUniformlyOn F B' atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact (hunif_cb 0 zero_lt_one).mono (empty_subset _)
    · obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      exact (hunif_cb ‖z₀‖ (mem_ball_zero_iff.mp (hK_sub hz₀))).mono
        fun _ hw ↦ mem_closedBall_zero_iff.mpr (hmax hw)
  have hdiff := hloc.differentiableOn (Eventually.of_forall (differentiableOn_iter hr)) isOpen_ball
  have hmaps : MapsTo B' (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    exact (le_of_tendsto ((continuous_norm.continuousAt.tendsto).comp
      (hB'_pt z (mem_ball_zero_iff.mpr hz)))
      (Eventually.of_forall fun n ↦
        norm_forwardComp_ferreiraStepMap_le (fun i _ ↦ hr i) hz.le)).trans_lt hz
  have hB'0 : B' 0 = 0 :=
    tendsto_nhds_unique (hB'_pt 0 (mem_ball_self zero_lt_one))
      (by simp_rw [F, iter_zero]; exact tendsto_const_nhds)
  have hderiv_ne : deriv B' 0 ≠ 0 := by
    have hderiv0 : Tendsto (fun n ↦ deriv (F n) 0) atTop (𝓝 (deriv B' 0)) :=
      (hloc.deriv (Eventually.of_forall (differentiableOn_iter hr))
        isOpen_ball).tendsto_at (mem_ball_self zero_lt_one)
    rw [show (fun n ↦ deriv (F n) 0) = fun n ↦ ∏ i ∈ Finset.range (n + 1), (r i : ℂ) from
      funext fun n ↦ (hasDerivAt_iter_zero hr n).deriv] at hderiv0
    have hsum_neg : Summable (fun k ↦ ‖(-((1 - r k : ℝ) : ℂ))‖) :=
      hsum.congr fun k ↦ by rw [norm_neg, Complex.norm_of_nonneg (sub_nonneg.mpr (hr k).2.le)]
    have hne : ∀ k, (1 : ℂ) + (-((1 - r k : ℝ) : ℂ)) ≠ 0 := fun k ↦ by
      rw [show (1 : ℂ) + (-((1 - r k : ℝ) : ℂ)) = (r k : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (hr k).1.ne'
    have hm : Multipliable (fun k ↦ (r k : ℂ)) :=
      (multipliable_one_add_of_summable hsum_neg).congr fun k ↦ by push_cast; ring
    have htp : ∏' k, (r k : ℂ) ≠ 0 := by
      have := tprod_one_add_ne_zero_of_summable hne hsum_neg
      convert this using 1; exact tprod_congr fun k ↦ by push_cast; ring
    rw [tendsto_nhds_unique hderiv0 (hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1))]
    exact htp
  have hnonconst : ¬ (∀ z ∈ ball (0 : ℂ) 1, B' z = B' 0) := fun hconst ↦ by
    have hEq : B' =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ B' 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hconst
    exact hderiv_ne (by rw [hEq.deriv_eq, deriv_const])
  exact ⟨B', hdiff, hmaps, hB'0, hderiv_ne, hnonconst, hloc⟩

end Part1Convergence


section LindenDefinitions

/-- The `n`-th partial Blaschke product along the Ferreira zero sequence `ferreiraZero r`:
`z * ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) z`. -/
noncomputable def lindenPartialProd (r : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z * ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) z

/-- Definitional unfolding of `Papers.arxiv_2206_00374.lindenPartialProd`. -/
theorem lindenPartialProd_def (r : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    lindenPartialProd r n z =
      z * ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) z := rfl

@[simp]
theorem lindenPartialProd_zero (r : ℕ → ℝ) (z : ℂ) :
    lindenPartialProd r 0 z = z * normalizedBlaschkeFactor (ferreiraZero r 0) z := by
  simp [lindenPartialProd]

/-- Stepwise product recurrence for `Papers.arxiv_2206_00374.lindenPartialProd`. -/
theorem lindenPartialProd_succ (r : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    lindenPartialProd r (n + 1) z =
      lindenPartialProd r n z * normalizedBlaschkeFactor (ferreiraZero r (n + 1)) z := by
  simp [lindenPartialProd, Finset.prod_range_succ, mul_assoc]

/-- Multiplicative tail factorization of `Papers.arxiv_2206_00374.lindenPartialProd` across `m ≤
n`. -/
theorem lindenPartialProd_eq_mul_prod_Ioc (r : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    lindenPartialProd r n z =
      lindenPartialProd r m z *
        ∏ i ∈ Finset.Ioc m n, normalizedBlaschkeFactor (ferreiraZero r i) z := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hIoc : Finset.Ioc m (k + 1) = insert (k + 1) (Finset.Ioc m k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [lindenPartialProd_succ, ih, hIoc, Finset.prod_insert (by simp), mul_assoc,
      mul_comm (normalizedBlaschkeFactor (ferreiraZero r (k + 1)) z)]

/-- Unimodularity of `Papers.arxiv_2206_00374.lindenPartialProd` on the unit circle `‖z‖ = 1`. -/
theorem norm_lindenPartialProd_eq_one {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖lindenPartialProd r n z‖ = 1 := by
  rw [lindenPartialProd_def, norm_mul, hz, one_mul, norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have ha : ‖ferreiraZero r i‖ < 1 := by
    rw [norm_ferreiraZero (hr i).1.le]; exact (hr i).2
  exact norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one ha hz

end LindenDefinitions

section LindenProof

private lemma normalizedBlaschkeFactor_exp_eq_exp_neg_two_arctan {r θ α : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hα0 : 0 < α) (hα2pi : α < 2 * Real.pi) :
    let a : ℝ := (1 - r) * Real.cos (α / 2)
    let b : ℝ := (1 + r) * Real.sin (α / 2)
    normalizedBlaschkeFactor ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-2 * (Real.arctan (a / b) : ℂ) * Complex.I) := by
  intro a b
  have hb_pos : 0 < b :=
    mul_pos (by linarith [hr.1]) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have ha0 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Complex.exp_ne_zero _)
  have ha_norm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hconj_exp : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  have hprod : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hprod2 : Complex.exp (-(θ : ℂ) * Complex.I) *
      Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstep1 : normalizedBlaschkeFactor ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I)) =
      ((r : ℂ) - Complex.exp ((α : ℂ) * Complex.I)) /
        (1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
    rw [normalizedBlaschkeFactor_def, ite_eq_right ha0, ha_norm, map_mul, Complex.conj_ofReal,
      hconj_exp, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.1.ne')]
    have hnum : Complex.exp (-(θ : ℂ) * Complex.I) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I)) =
        (r : ℂ) - Complex.exp ((α : ℂ) * Complex.I) := by
      rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp (-(θ : ℂ) * Complex.I)) (r : ℂ),
        mul_assoc, hprod, mul_one, hprod2]
    have hden : 1 - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) =
        1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [mul_assoc, hprod2]
    rw [hden, ← mul_div_assoc, hnum]
  rw [hstep1]
  -- Multiply numerator and denominator by I * exp (-(α/2) * I)
  set ehalf : ℂ := Complex.exp (-((α / 2 : ℝ) : ℂ) * Complex.I)
  have hehalf_ne : ehalf ≠ 0 := Complex.exp_ne_zero _
  have hmul_c : ehalf * Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ehalf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he_plus : Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) =
      (Real.cos (α / 2) : ℂ) + (Real.sin (α / 2) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he_minus : ehalf =
      (Real.cos (α / 2) : ℂ) - (Real.sin (α / 2) : ℂ) * Complex.I := by
    dsimp [ehalf]
    rw [show -((α / 2 : ℝ) : ℂ) * Complex.I = ((-(α / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hnum2 : Complex.I * ehalf * ((r : ℂ) - Complex.exp ((α : ℂ) * Complex.I)) =
      (b : ℂ) - (a : ℂ) * Complex.I := by
    rw [mul_assoc, mul_sub, mul_comm ehalf (r : ℂ), hmul_c, he_plus, he_minus]
    dsimp [a, b]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    linear_combination -((1 + (r : ℂ)) * (Real.sin (α / 2) : ℂ)) * Complex.I_sq
  have hden2 : Complex.I * ehalf * (1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      (b : ℂ) + (a : ℂ) * Complex.I := by
    rw [mul_assoc, mul_sub, mul_one, ← mul_assoc, mul_comm ehalf (r : ℂ), mul_assoc, hmul_c,
      he_plus, he_minus]
    dsimp [a, b]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    linear_combination -((1 + (r : ℂ)) * (Real.sin (α / 2) : ℂ)) * Complex.I_sq
  have hba_ne : (b : ℂ) + (a : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  have hstep2 : ((r : ℂ) - Complex.exp ((α : ℂ) * Complex.I)) /
        (1 - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      ((b : ℂ) - (a : ℂ) * Complex.I) / ((b : ℂ) + (a : ℂ) * Complex.I) := by
    have hIe : Complex.I * ehalf ≠ 0 := mul_ne_zero Complex.I_ne_zero hehalf_ne
    rw [← mul_div_mul_left _ _ hIe, hnum2, hden2]
  rw [hstep2]
  -- Evaluate exp (-2 γ I) via cos_arctan and sin_arctan
  set γ : ℝ := Real.arctan (a / b)
  set R : ℝ := Real.sqrt (1 + (a / b) ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hbR_ne : ((b * R : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hb_pos hR_pos).ne'
  have hexp_neg : Complex.exp (-(γ : ℂ) * Complex.I) =
      ((b : ℂ) - (a : ℂ) * Complex.I) / ((b * R : ℝ) : ℂ) := by
    rw [show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    have hcos : Real.cos (-γ) = 1 / R := by rw [Real.cos_neg]; exact Real.cos_arctan (a / b)
    have hsin : Real.sin (-γ) = -(a / b) / R := by
      rw [Real.sin_neg, Real.sin_arctan]; ring
    rw [show Complex.cos ((-γ : ℝ) : ℂ) = (Real.cos (-γ) : ℂ) from (Complex.ofReal_cos _).symm,
      show Complex.sin ((-γ : ℝ) : ℂ) = (Real.sin (-γ) : ℂ) from (Complex.ofReal_sin _).symm,
      hcos, hsin]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hb_pos.ne', Complex.ofReal_ne_zero.mpr hR_pos.ne']
    ring
  have hexp_pos : Complex.exp ((γ : ℂ) * Complex.I) =
      ((b : ℂ) + (a : ℂ) * Complex.I) / ((b * R : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I]
    have hcos : Real.cos γ = 1 / R := Real.cos_arctan (a / b)
    have hsin : Real.sin γ = (a / b) / R := Real.sin_arctan (a / b)
    rw [show Complex.cos (γ : ℂ) = (Real.cos γ : ℂ) from (Complex.ofReal_cos _).symm,
      show Complex.sin (γ : ℂ) = (Real.sin γ : ℂ) from (Complex.ofReal_sin _).symm,
      hcos, hsin]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hb_pos.ne', Complex.ofReal_ne_zero.mpr hR_pos.ne']
  have h2g : Complex.exp (-2 * (γ : ℂ) * Complex.I) =
      Complex.exp (-(γ : ℂ) * Complex.I) / Complex.exp ((γ : ℂ) * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [h2g, hexp_neg, hexp_pos, div_div_div_cancel_right₀ hbR_ne]

private lemma half_mul_le_arctan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have hlt_pi2 : x / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hgt_npi2 : -(Real.pi / 2) < x / 2 := by linarith [Real.pi_gt_three]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (x / 2) := by
    have hcos : Real.cos (x / 2) = 1 - 2 * Real.sin (x / 4) ^ 2 := by
      have h := Real.cos_two_mul' (x / 4)
      rw [show 2 * (x / 4) = x / 2 by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (x / 4)]
    have hs := (Real.abs_sin_le_abs : |Real.sin (x / 4)| ≤ |x / 4|)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hx0] at hs
    have hs2 : Real.sin (x / 4) ^ 2 ≤ (x / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (x / 4))]
    nlinarith
  have htan_le : Real.tan (x / 2) ≤ x := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    have hsin : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
    nlinarith
  calc x / 2 = Real.arctan (Real.tan (x / 2)) := (Real.arctan_tan hgt_npi2 hlt_pi2).symm
    _ ≤ Real.arctan x := Real.arctan_mono htan_le

private lemma mul_log_one_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ Real.exp (-1)) :
    x * Real.log (1 / x) ≤ y * Real.log (1 / y) := by
  have hy_pos : 0 < y := hx.trans_le hxy
  have hlogy : 1 ≤ Real.log (1 / y) := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log hy_pos hy
    rw [Real.log_exp] at h
    linarith
  have hlog_diff : Real.log (y / x) ≤ (y - x) / x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy_pos hx)
    rwa [div_sub_one hx.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left hlog_diff hx.le
  rw [mul_div_cancel₀ _ hx.ne', Real.log_div hy_pos.ne' hx.ne'] at hmul
  have h1 : x * Real.log (1 / x) = -x * Real.log x := by rw [one_div, Real.log_inv]; ring
  have h2 : y * Real.log (1 / y) = -y * Real.log y := by rw [one_div, Real.log_inv]; ring
  rw [h1, h2]
  have hlogy' : 1 ≤ -Real.log y := by rwa [one_div, Real.log_inv] at hlogy
  nlinarith

private lemma mul_log_one_div_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 / x) ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_sqrt hx.le]; ring
  have h2 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)]
  calc x * Real.log (1 / x) = x * (2 * Real.log (1 / Real.sqrt x)) := by rw [h1]
    _ ≤ x * (2 * (1 / Real.sqrt x)) := by gcongr
    _ = 2 * (x / Real.sqrt x) := by ring
    _ = 2 * Real.sqrt x := by
        congr 1; rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hx.le]

private lemma norm_exp_neg_sub_one_ge {s : ℝ} (hs1 : 1 / 8 ≤ s) (hs2 : s ≤ Real.pi) :
    (1 / 10 : ℝ) ≤ ‖Complex.exp (-(s : ℂ) * Complex.I) - 1‖ := by
  have hsq : ‖Complex.exp (-(s : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (s / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      show -(s : ℂ) * Complex.I = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero, Real.cos_neg,
      Real.sin_neg]
    have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h := Real.cos_two_mul' (s / 2)
      rw [show 2 * (s / 2) = s by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (s / 2)]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hsin_nn : 0 ≤ Real.sin (s / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm_eq : ‖Complex.exp (-(s : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (s / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hnorm_eq]
  have hsin_ge : Real.sin (1 / 16) ≤ Real.sin (s / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith)
      (by linarith)
  have hcube := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)
  linarith

private lemma norm_normalizedBlaschkeFactor_sub_one_le_local {a z : ℂ} {ρ : ℝ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hρ : ρ < 1) (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖normalizedBlaschkeFactor a z - 1‖ ≤ ((1 + ρ) / (1 - ρ)) * (1 - ‖a‖) := by
  have hz_le : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hz_le.trans_lt hρ).le ha
  have hden_ge : 1 - ρ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a * z))
    rw [show (1 - starRingEnd ℂ a * z) - (-(starRingEnd ℂ a * z)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le hz_le (norm_nonneg _) zero_le_one]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖ ≤ 1 + ρ :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul]; linarith)
  have ha_nonneg : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha.le
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nonneg, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * z‖
      ≤ (1 - ‖a‖) * (1 + ρ) := mul_le_mul_of_nonneg_left hnum_le ha_nonneg
    _ = (((1 + ρ) / (1 - ρ)) * (1 - ‖a‖)) * (1 - ρ) := by field_simp [(sub_pos.mpr hρ).ne']
    _ ≤ (((1 + ρ) / (1 - ρ)) * (1 - ‖a‖)) * ‖1 - starRingEnd ℂ a * z‖ :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (div_nonneg (by linarith [norm_nonneg z]) (sub_nonneg.mpr hρ.le)) ha_nonneg)

private lemma continuousOn_normalizedBlaschkeFactor_closedBall {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousOn (normalizedBlaschkeFactor a) (closedBall (0 : ℂ) 1) := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun z ↦ by
      rw [ha0, normalizedBlaschkeFactor_zero]; rfl]
    exact continuousOn_id
  · rw [show normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) from
      funext fun z ↦ by rw [normalizedBlaschkeFactor_def, ite_eq_right ha0]]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp ha))

/-- Linden's everywhere-divergence theorem (1976): let `r : ℕ → ℝ` satisfy
`∀ n, r n ∈ Set.Ioo (0 : ℝ) 1`, `Monotone r`, `Summable (fun n ↦ 1 - r n)`, and
`¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n)))`. Then:
1. The partial Blaschke products `lindenPartialProd r` converge locally uniformly on
   `ball (0 : ℂ) 1` to the infinite Blaschke product
   `z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z`.
2. For every `z : ℂ` with `‖z‖ = 1`, `¬ CauchySeq (fun n ↦ lindenPartialProd r n z)` (and hence
   `lindenPartialProd r n z` has no limit `L : ℂ` as `n → ∞`). -/
private lemma tendstoLocallyUniformlyOn_lindenPartialProd {r : ℕ → ℝ}
    (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (hr_sum : Summable (fun n ↦ 1 - r n)) :
    TendstoLocallyUniformlyOn (lindenPartialProd r)
      (fun z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z)
      atTop (ball (0 : ℂ) 1) := by
  have hunif_cb : ∀ ρ < (1 : ℝ), TendstoUniformlyOn (lindenPartialProd r)
      (fun z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z)
      atTop (closedBall (0 : ℂ) ρ) := by
    intro ρ hρ
    have hhasProd : HasProdUniformlyOn
        (fun i w ↦ normalizedBlaschkeFactor (ferreiraZero r i) w)
        (fun w ↦ ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) w)
        (closedBall (0 : ℂ) ρ) := by
      let g : ℕ → ℂ → ℂ := fun i w ↦ normalizedBlaschkeFactor (ferreiraZero r i) w - 1
      have hcts : ∀ i, ContinuousOn (g i) (closedBall (0 : ℂ) ρ) := fun i ↦
        ((continuousOn_normalizedBlaschkeFactor_closedBall
          (ferreiraZero_mem_ball (hr_mem i))).mono
          (closedBall_subset_closedBall hρ.le)).sub continuousOn_const
      have hbound : ∀ᶠ i in cofinite, ∀ w ∈ closedBall (0 : ℂ) ρ,
          ‖g i w‖ ≤ ((1 + ρ) / (1 - ρ)) * (1 - r i) :=
        Eventually.of_forall fun i w hw ↦ by
          have h1 := norm_normalizedBlaschkeFactor_sub_one_le_local
            (ferreiraZero_ne_zero (hr_mem i).1)
            (by rw [norm_ferreiraZero (hr_mem i).1.le]; exact (hr_mem i).2) hρ hw
          rwa [norm_ferreiraZero (hr_mem i).1.le] at h1
      simpa [g] using Summable.hasProdUniformlyOn_one_add (isCompact_closedBall 0 ρ)
        (hr_sum.mul_left ((1 + ρ) / (1 - ρ))) hbound hcts
    have htend_prod : TendstoUniformlyOn
        (fun n w ↦ ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) w)
        (fun w ↦ ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) w)
        atTop (closedBall (0 : ℂ) ρ) := fun u hu ↦
      (tendsto_add_atTop_nat 1).eventually (hhasProd.tendstoUniformlyOn_finsetRange u hu)
    rw [Metric.tendstoUniformlyOn_iff] at htend_prod ⊢
    intro ε hε
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · filter_upwards [htend_prod ε hε] with n hn z hz
      have hz0 : z = 0 := norm_le_zero_iff.mp ((mem_closedBall_zero_iff.mp hz).trans hρ0)
      subst hz0; simp only [lindenPartialProd_def, zero_mul, dist_self]; exact hε
    · filter_upwards [htend_prod (ε / ρ) (div_pos hε hρ0)] with n hn z hz
      rw [dist_eq_norm, lindenPartialProd_def, ← mul_sub, norm_mul]
      have hz_le : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
      have hlt := hn z hz
      rw [dist_eq_norm] at hlt
      calc ‖z‖ * ‖(∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z) -
            ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) z‖
          ≤ ρ * ‖(∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z) -
            ∏ i ∈ Finset.range (n + 1), normalizedBlaschkeFactor (ferreiraZero r i) z‖ :=
            mul_le_mul_of_nonneg_right hz_le (norm_nonneg _)
        _ < ρ * (ε / ρ) := mul_lt_mul_of_pos_left hlt hρ0
        _ = ε := mul_div_cancel₀ ε hρ0.ne'
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_comp
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact (hunif_cb 0 zero_lt_one).mono (empty_subset _)
  · obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    exact (hunif_cb ‖z₀‖ (mem_ball_zero_iff.mp (hK_sub hz₀))).mono
      fun _ hw ↦ mem_closedBall_zero_iff.mpr (hmax hw)

private lemma normalizedBlaschkeFactor_ferreiraZero_eq_neg_one_of_angle_eq {r : ℕ → ℝ}
    (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} {T : ℝ}
    (hexp_T : Complex.exp ((T : ℂ) * Complex.I) = z) (hθn_eq : ferreiraAngle r n = T) :
    normalizedBlaschkeFactor (ferreiraZero r n) z = -1 := by
  have ha0 : ferreiraZero r n ≠ 0 := ferreiraZero_ne_zero (hr_mem n).1
  have ha_norm : ‖ferreiraZero r n‖ = r n := norm_ferreiraZero (hr_mem n).1.le
  have hzn : ferreiraZero r n = (r n : ℂ) * z := by rw [ferreiraZero_def, hθn_eq, hexp_T]
  have hconj_z : starRingEnd ℂ z * z = 1 := by rw [Complex.conj_mul' z, hz]; norm_num
  rw [normalizedBlaschkeFactor_def, ite_eq_right ha0, ha_norm, hzn, map_mul,
    Complex.conj_ofReal, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hr_mem n).1.ne')]
  have h1mr : (1 : ℂ) - (r n : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (r n : ℂ) = (((1 - r n : ℝ)) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hr_mem n).2).ne'
  have hden : 1 - (r n : ℂ) * starRingEnd ℂ z * z = 1 - (r n : ℂ) := by
    rw [mul_assoc, hconj_z, mul_one]
  have hnum : starRingEnd ℂ z * ((r n : ℂ) * z - z) = (r n : ℂ) - 1 := by
    calc starRingEnd ℂ z * ((r n : ℂ) * z - z)
        = (r n : ℂ) * (starRingEnd ℂ z * z) - starRingEnd ℂ z * z := by ring
      _ = (r n : ℂ) - 1 := by rw [hconj_z, mul_one]
  rw [hden, ← mul_div_assoc, hnum, show (r n : ℂ) - 1 = -(1 - (r n : ℂ)) by ring,
    neg_div, div_self h1mr]

private lemma linden_arctan_step_lower {r : ℕ → ℝ} (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1)
    (hr_mono : Monotone r) {T : ℝ} {i n : ℕ} (hi_ge : 1 ≤ i) (hi_le : i ≤ n)
    (hαi0 : 0 < T - ferreiraAngle r i) (hαi1 : T - ferreiraAngle r i ≤ 1)
    (hsmall : 2 * Real.arctan (((1 - r i) * Real.cos ((T - ferreiraAngle r i) / 2)) /
      ((1 + r i) * Real.sin ((T - ferreiraAngle r i) / 2))) < 1 / 8) :
    (1 / (2 * Real.log (1 / (1 - r n)))) *
        (Real.log (T - ferreiraAngle r (i - 1)) - Real.log (T - ferreiraAngle r i)) ≤
      2 * Real.arctan (((1 - r i) * Real.cos ((T - ferreiraAngle r i) / 2)) /
        ((1 + r i) * Real.sin ((T - ferreiraAngle r i) / 2))) := by
  let δ : ℕ → ℝ := fun k ↦ 1 - r k
  let Δ : ℕ → ℝ := fun k ↦ δ k * Real.log (1 / δ k)
  let α : ℕ → ℝ := fun k ↦ T - ferreiraAngle r k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ sub_pos.mpr (hr_mem k).2
  have hδ_lt1 : ∀ k, δ k < 1 := fun k ↦ by dsimp [δ]; linarith [(hr_mem k).1]
  have hδ_anti : Antitone δ := fun a b hab ↦ by dsimp [δ]; linarith [hr_mono hab]
  have hΔ_pos : ∀ k, 0 < Δ k := fun k ↦
    mul_pos (hδ_pos k) (Real.log_pos ((one_lt_div (hδ_pos k)).mpr (hδ_lt1 k)))
  set q := ((1 - r i) * Real.cos (α i / 2)) / ((1 + r i) * Real.sin (α i / 2))
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (α i / 2) := by
    have hcos : Real.cos (α i / 2) = 1 - 2 * Real.sin (α i / 4) ^ 2 := by
      have h := Real.cos_two_mul' (α i / 4)
      rw [show 2 * (α i / 4) = α i / 2 by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (α i / 4)]
    have hs := (Real.abs_sin_le_abs : |Real.sin (α i / 4)| ≤ |α i / 4|)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hαi0] at hs
    have hs2 : Real.sin (α i / 4) ^ 2 ≤ (α i / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (α i / 4))]
    nlinarith
  have hsin_pos : 0 < Real.sin (α i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (α i / 2) ≤ α i / 2 := Real.sin_le (by linarith)
  have hq_pos : 0 < q := div_pos (mul_pos (hδ_pos i) (by linarith))
    (mul_pos (by linarith [(hr_mem i).1]) hsin_pos)
  have hq_le1 : q ≤ 1 := by
    by_contra hgt; push Not at hgt
    have harc : Real.pi / 4 ≤ Real.arctan q :=
      Real.arctan_one.symm.trans_le (Real.arctan_mono hgt.le)
    linarith [Real.pi_gt_three]
  have h2γ_ge_q : q ≤ 2 * Real.arctan q := by
    have := half_mul_le_arctan hq_pos.le hq_le1; linarith
  have hq_ge : δ i / (2 * α i) ≤ q := by
    dsimp [q, δ]
    have h2α : 0 < 2 * α i := mul_pos two_pos hαi0
    rw [div_le_div_iff₀ h2α (mul_pos (by linarith [(hr_mem i).1]) hsin_pos)]
    have h1 : (1 + r i) * Real.sin (α i / 2) ≤ α i := by
      have := mul_le_mul (by linarith [(hr_mem i).2] : 1 + r i ≤ 2) hsin_le hsin_pos.le zero_le_two
      linarith
    have h2 : (1 - r i) * (1 / 2) ≤ (1 - r i) * Real.cos (α i / 2) :=
      mul_le_mul_of_nonneg_left hcos_ge (sub_nonneg.mpr (hr_mem i).2.le)
    have h3 : (1 - r i) * ((1 + r i) * Real.sin (α i / 2)) ≤ (1 - r i) * α i :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hr_mem i).2.le)
    have h4 : (1 - r i) * α i ≤ (1 - r i) * Real.cos (α i / 2) * (2 * α i) := by
      have := mul_le_mul_of_nonneg_right h2 h2α.le; linarith
    exact h3.trans h4
  have hlog_le : Real.log (1 / δ i) ≤ Real.log (1 / δ n) :=
    Real.log_le_log (div_pos one_pos (hδ_pos i))
      (div_le_div_of_nonneg_left zero_le_one (hδ_pos n) (hδ_anti hi_le))
  have hlogn_pos : 0 < Real.log (1 / δ n) :=
    Real.log_pos ((one_lt_div (hδ_pos n)).mpr (hδ_lt1 n))
  have hδi_ge : Δ i / Real.log (1 / δ n) ≤ δ i :=
    (div_le_iff₀ hlogn_pos).mpr (mul_le_mul_of_nonneg_left hlog_le (hδ_pos i).le)
  have hα_prev : α (i - 1) - α i = Δ i := by
    have his : (i - 1) + 1 = i := by omega
    dsimp [α, Δ, δ]
    conv_lhs => rw [← his, ferreiraAngle_succ, his]
    ring
  have hα_prev_pos : 0 < α (i - 1) := by linarith [hΔ_pos i]
  have hlog_step : Real.log (α (i - 1)) - Real.log (α i) ≤ Δ i / α i := by
    rw [← Real.log_div hα_prev_pos.ne' hαi0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hα_prev_pos hαi0)
    rwa [div_sub_one hαi0.ne', hα_prev] at h1
  calc (1 / (2 * Real.log (1 / δ n))) * (Real.log (α (i - 1)) - Real.log (α i))
      ≤ (1 / (2 * Real.log (1 / δ n))) * (Δ i / α i) :=
        mul_le_mul_of_nonneg_left hlog_step (by positivity)
    _ = (Δ i / Real.log (1 / δ n)) / (2 * α i) := by
        have h2α : (2 * α i) ≠ 0 := (mul_pos two_pos hαi0).ne'
        field_simp [hlogn_pos.ne', h2α]
    _ ≤ δ i / (2 * α i) := div_le_div_of_nonneg_right hδi_ge (mul_pos two_pos hαi0).le
    _ ≤ q := hq_ge
    _ ≤ 2 * Real.arctan q := h2γ_ge_q

private lemma linden_arctan_sum_ge_quarter {r : ℕ → ℝ} (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1)
    (hr_mono : Monotone r) {T : ℝ} {m n : ℕ} (hmn : m < n)
    (hδn_le : 1 - r n ≤ Real.exp (-4)) (hαm : 1 < T - ferreiraAngle r m)
    (hαn_pos : 0 < T - ferreiraAngle r n)
    (hαn_lt : T - ferreiraAngle r n < (1 - r (n + 1)) * Real.log (1 / (1 - r (n + 1))))
    (hγ_lower : ∀ i ∈ Finset.Ioc m n,
      (1 / (2 * Real.log (1 / (1 - r n)))) *
        (Real.log (T - ferreiraAngle r (i - 1)) - Real.log (T - ferreiraAngle r i)) ≤
        2 * Real.arctan (((1 - r i) * Real.cos ((T - ferreiraAngle r i) / 2)) /
          ((1 + r i) * Real.sin ((T - ferreiraAngle r i) / 2)))) :
    (1 / 4 : ℝ) ≤ ∑ i ∈ Finset.Ioc m n,
      2 * Real.arctan (((1 - r i) * Real.cos ((T - ferreiraAngle r i) / 2)) /
        ((1 + r i) * Real.sin ((T - ferreiraAngle r i) / 2))) := by
  let δ : ℕ → ℝ := fun k ↦ 1 - r k
  let Δ : ℕ → ℝ := fun k ↦ δ k * Real.log (1 / δ k)
  let α : ℕ → ℝ := fun k ↦ T - ferreiraAngle r k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ sub_pos.mpr (hr_mem k).2
  have htele : ∀ k, m ≤ k →
      ∑ i ∈ Finset.Ioc m k, (Real.log (α (i - 1)) - Real.log (α i)) =
        Real.log (α m) - Real.log (α k) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have hIoc : Finset.Ioc m (k + 1) = insert (k + 1) (Finset.Ioc m k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  have h1 : (1 / (2 * Real.log (1 / δ n))) * (Real.log (α m) - Real.log (α n)) ≤
      ∑ i ∈ Finset.Ioc m n,
        2 * Real.arctan (((1 - r i) * Real.cos (α i / 2)) / ((1 + r i) * Real.sin (α i / 2))) := by
    rw [← htele n hmn.le, Finset.mul_sum]
    exact Finset.sum_le_sum hγ_lower
  have hΔ_le : Δ (n + 1) ≤ Δ n :=
    mul_log_one_div_mono (hδ_pos (n + 1)) (by dsimp [δ]; linarith [hr_mono (Nat.le_succ n)])
      (hδn_le.trans (Real.exp_le_exp.mpr (by norm_num)))
  have hlog_αm : 0 < Real.log (α m) := Real.log_pos hαm
  have hlog_αn : Real.log (α n) < Real.log (Δ n) := Real.log_lt_log hαn_pos (hαn_lt.trans_le hΔ_le)
  set L : ℝ := Real.log (1 / δ n)
  have hL_ge4 : 4 ≤ L := by
    dsimp [L]; rw [one_div, Real.log_inv]
    have h := Real.log_le_log (hδ_pos n) hδn_le; rw [Real.log_exp] at h; linarith
  have hlog_Δ : Real.log (Δ n) = -L + Real.log L := by
    dsimp [Δ, L]
    rw [Real.log_mul (hδ_pos n).ne' (by linarith : Real.log (1 / δ n) ≠ 0),
      one_div, Real.log_inv]; ring
  have hlogL_le : Real.log L ≤ L / 2 := by
    have hexp : L ≤ Real.exp (L / 2) := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ L / 2) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; nlinarith
    have := Real.log_le_log (by linarith) hexp
    rwa [Real.log_exp] at this
  have hratio : 1 / 4 ≤ (1 / (2 * L)) * (Real.log (α m) - Real.log (α n)) := by
    have hdiff : L / 2 ≤ Real.log (α m) - Real.log (α n) := by linarith
    have : (1 / (2 * L)) * (L / 2) = 1 / 4 := by field_simp [show L ≠ 0 by linarith]; ring
    calc (1 / 4 : ℝ) = (1 / (2 * L)) * (L / 2) := this.symm
      _ ≤ (1 / (2 * L)) * (Real.log (α m) - Real.log (α n)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
  linarith

private lemma not_cauchySeq_lindenPartialProd {r : ℕ → ℝ}
    (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (hr_mono : Monotone r)
    (hr_sum : Summable (fun n ↦ 1 - r n))
    (hr_nsum : ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n))))
    {z : ℂ} (hz : ‖z‖ = 1) : ¬ CauchySeq (fun n ↦ lindenPartialProd r n z) := by
  let δ : ℕ → ℝ := fun n ↦ 1 - r n
  let Δ : ℕ → ℝ := fun n ↦ δ n * Real.log (1 / δ n)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ sub_pos.mpr (hr_mem n).2
  have hδ_lt1 : ∀ n, δ n < 1 := fun n ↦ by dsimp [δ]; linarith [(hr_mem n).1]
  have hΔ_pos : ∀ n, 0 < Δ n := fun n ↦
    mul_pos (hδ_pos n) (Real.log_pos ((one_lt_div (hδ_pos n)).mpr (hδ_lt1 n)))
  have hθ_strictMono : StrictMono (ferreiraAngle r) := strictMono_nat_of_lt_succ fun n ↦ by
    rw [ferreiraAngle_succ]; linarith [hΔ_pos (n + 1)]
  have hθ_unbdd : ∀ B : ℝ, ∃ n, B < ferreiraAngle r n := fun B ↦ by
    by_contra! hle; apply hr_nsum
    refine summable_of_sum_range_le (fun n ↦ (hΔ_pos n).le) (c := max B 0) fun n ↦ ?_
    cases n with | zero => simp | succ m => exact (hle m).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ k ≥ N₀, δ k ≤ Real.exp (-4) ∧ Δ k ≤ 1 / 2 := by
    have hε : 0 < min (Real.exp (-4)) (1 / 16 : ℝ) := lt_min (Real.exp_pos _) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hr_sum.tendsto_atTop_zero) _ hε
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have hd := hN₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at hd
    have hsq : Real.sqrt (δ k) ≤ 1 / 4 :=
      (Real.sqrt_le_sqrt (lt_of_lt_of_le hd (min_le_right _ _)).le).trans_eq (by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    exact ⟨(lt_of_lt_of_le hd (min_le_left _ _)).le,
      by linarith [mul_log_one_div_le_two_sqrt (hδ_pos k)]⟩
  intro hcauchy
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hcauchy) (1 / 10) (by norm_num)
  set φ : ℝ := Complex.arg z
  have hexp_φ : Complex.exp ((φ : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z; rw [hz] at h; simpa [φ] using h
  set M : ℕ := max N N₀
  obtain ⟨j, hj⟩ := exists_nat_gt ((ferreiraAngle r M + 2 - φ) / (2 * Real.pi))
  set T : ℝ := φ + (j : ℝ) * (2 * Real.pi)
  have hT_gt : ferreiraAngle r M + 2 < T := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hj; dsimp [T]; linarith
  have hexp_T : Complex.exp ((T : ℂ) * Complex.I) = z := by
    dsimp [T]
    rw [show ((φ + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp_φ]
  classical
  have hex_n : ∃ k, T < ferreiraAngle r k := hθ_unbdd T
  let n₁ := Nat.find hex_n; have hn₁_gt : T < ferreiraAngle r n₁ := Nat.find_spec hex_n
  have hn₁_gtM : M < n₁ := by
    by_contra hle; push Not at hle; linarith [hθ_strictMono.monotone hle]
  set n : ℕ := n₁ - 1; have hn_geM : M ≤ n := by omega
  have hθn_le : ferreiraAngle r n ≤ T := le_of_not_gt (Nat.find_min hex_n (by omega : n < n₁))
  have hθn_succ : T < ferreiraAngle r (n + 1) := (by omega : n + 1 = n₁) ▸ hn₁_gt
  have hex_m : ∃ k, T - 1 ≤ ferreiraAngle r k := ⟨n + 1, by linarith⟩
  let m₁ := Nat.find hex_m; have hm₁_ge : T - 1 ≤ ferreiraAngle r m₁ := Nat.find_spec hex_m
  have hm₁_gtM : M < m₁ := by
    by_contra hle; push Not at hle; linarith [hθ_strictMono.monotone hle]
  have hθn_ge : T - 1 ≤ ferreiraAngle r n := by
    have hΔn1 : Δ (n + 1) ≤ 1 / 2 := (hN₀ (n + 1) (by omega)).2
    linarith [ferreiraAngle_succ r n]
  have hm₁_le_n : m₁ ≤ n := Nat.find_min' hex_m hθn_ge
  set m : ℕ := m₁ - 1; have hm_geM : M ≤ m := by omega
  have hm_lt_n : m < n := by omega
  have hθm_lt : ferreiraAngle r m < T - 1 := lt_of_not_ge (Nat.find_min hex_m (by omega : m < m₁))
  let α : ℕ → ℝ := fun i ↦ T - ferreiraAngle r i
  rcases eq_or_lt_of_le (sub_nonneg.mpr hθn_le : 0 ≤ α n) with hαn0 | hαn_pos
  · have hbf := normalizedBlaschkeFactor_ferreiraZero_eq_neg_one_of_angle_eq hr_mem hz hexp_T
      (n := n) (by linarith)
    have hdist : ‖lindenPartialProd r n z - lindenPartialProd r (n - 1) z‖ = 2 := by
      have hns : (n - 1) + 1 = n := by omega
      conv_lhs => rw [← hns, lindenPartialProd_succ, hns, hbf]
      rw [show lindenPartialProd r (n - 1) z * (-1) - lindenPartialProd r (n - 1) z =
          (-2 : ℂ) * lindenPartialProd r (n - 1) z by ring,
        norm_mul, norm_lindenPartialProd_eq_one hr_mem (n - 1) hz, mul_one]; norm_num
    have hlt := hN n (by omega) (n - 1) (by omega); rw [dist_eq_norm, hdist] at hlt; norm_num at hlt
  · have hα_mem : ∀ i ∈ Finset.Ioc m n, 0 < α i ∧ α i ≤ 1 := fun i hi ↦ by
      simp only [Finset.mem_Ioc] at hi
      exact ⟨by dsimp [α]; linarith [hθ_strictMono.monotone hi.2],
        by dsimp [α]; linarith [hm₁_ge.trans (hθ_strictMono.monotone (by omega : m₁ ≤ i))]⟩
    let γ : ℕ → ℝ := fun i ↦
      Real.arctan (((1 - r i) * Real.cos (α i / 2)) / ((1 + r i) * Real.sin (α i / 2)))
    have hbf_eq : ∀ i ∈ Finset.Ioc m n,
        normalizedBlaschkeFactor (ferreiraZero r i) z = Complex.exp (-2 * (γ i : ℂ) * Complex.I) :=
      fun i hi ↦ by
        rw [ferreiraZero_def, show z = Complex.exp (((ferreiraAngle r i + α i : ℝ) : ℂ) * Complex.I)
          by rw [← hexp_T, show ferreiraAngle r i + α i = T by dsimp [α]; ring]]
        exact normalizedBlaschkeFactor_exp_eq_exp_neg_two_arctan (hr_mem i) (hα_mem i hi).1
          (by linarith [(hα_mem i hi).2, Real.pi_gt_three])
    by_cases hbig : ∃ i ∈ Finset.Ioc m n, (1 / 8 : ℝ) ≤ 2 * γ i
    · obtain ⟨i, hi, hγi⟩ := hbig; simp only [Finset.mem_Ioc] at hi
      have hγ_lt : 2 * γ i ≤ Real.pi := by
        linarith [Real.arctan_lt_pi_div_two
          (((1 - r i) * Real.cos (α i / 2)) / ((1 + r i) * Real.sin (α i / 2)))]
      have hdist_ge : (1 / 10 : ℝ) ≤ ‖lindenPartialProd r i z - lindenPartialProd r (i - 1) z‖ := by
        have his : (i - 1) + 1 = i := by omega
        have hstep_i : lindenPartialProd r i z =
            lindenPartialProd r (i - 1) z * Complex.exp (-2 * (γ i : ℂ) * Complex.I) := by
          conv_lhs => rw [← his, lindenPartialProd_succ, his]
          rw [hbf_eq i (Finset.mem_Ioc.mpr hi)]
        rw [hstep_i, show (-2 * (γ i : ℂ) * Complex.I : ℂ) = -((2 * γ i : ℝ) : ℂ) * Complex.I
            by push_cast; ring,
          show lindenPartialProd r (i - 1) z * Complex.exp (-((2 * γ i : ℝ) : ℂ) * Complex.I) -
            lindenPartialProd r (i - 1) z = lindenPartialProd r (i - 1) z *
            (Complex.exp (-((2 * γ i : ℝ) : ℂ) * Complex.I) - 1) by ring,
          norm_mul, norm_lindenPartialProd_eq_one hr_mem (i - 1) hz, one_mul]
        exact norm_exp_neg_sub_one_ge hγi hγ_lt
      have hlt := hN i (by omega) (i - 1) (by omega); rw [dist_eq_norm] at hlt; linarith
    · push Not at hbig
      have hsum_ge : (1 / 4 : ℝ) ≤ ∑ i ∈ Finset.Ioc m n, (2 * γ i) :=
        linden_arctan_sum_ge_quarter hr_mem hr_mono hm_lt_n (hN₀ n (by omega)).1
          (by linarith) hαn_pos (by linarith [ferreiraAngle_succ r n])
          fun i hi ↦ linden_arctan_step_lower hr_mem hr_mono
            (by simp only [Finset.mem_Ioc] at hi; omega)
            (Finset.mem_Ioc.mp hi).2 (hα_mem i hi).1 (hα_mem i hi).2 (hbig i hi)
      have hex_k : ∃ k, (1 / 8 : ℝ) ≤ ∑ i ∈ Finset.Ioc m k, (2 * γ i) := ⟨n, by linarith⟩
      let k := Nat.find hex_k; have hk_ge := Nat.find_spec hex_k
      have hk_le_n : k ≤ n := Nat.find_min' hex_k (by linarith)
      have hk_gt_m : m < k := by
        by_contra hle; push Not at hle
        rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty] at hk_ge; norm_num at hk_ge
      have hk_prev : ∑ i ∈ Finset.Ioc m (k - 1), (2 * γ i) < 1 / 8 :=
        lt_of_not_ge (Nat.find_min hex_k (by omega : k - 1 < k))
      have hk_lt_quarter : ∑ i ∈ Finset.Ioc m k, (2 * γ i) < 1 / 4 := by
        have hIoc : Finset.Ioc m k = insert k (Finset.Ioc m (k - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp; omega)]
        linarith [hbig k (Finset.mem_Ioc.mpr ⟨hk_gt_m, hk_le_n⟩)]
      set S : ℝ := ∑ i ∈ Finset.Ioc m k, (2 * γ i)
      have hprod_eq : ∏ i ∈ Finset.Ioc m k, normalizedBlaschkeFactor (ferreiraZero r i) z =
          Complex.exp (-(S : ℂ) * Complex.I) := by
        rw [Finset.prod_congr rfl fun i hi ↦ hbf_eq i (Finset.Ioc_subset_Ioc_right hk_le_n hi),
          ← Complex.exp_sum]
        congr 1; dsimp [S]; push_cast; rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdist_ge : (1 / 10 : ℝ) ≤ ‖lindenPartialProd r k z - lindenPartialProd r m z‖ := by
        rw [lindenPartialProd_eq_mul_prod_Ioc r hk_gt_m.le z, hprod_eq,
          show lindenPartialProd r m z * Complex.exp (-(S : ℂ) * Complex.I) -
            lindenPartialProd r m z =
            lindenPartialProd r m z * (Complex.exp (-(S : ℂ) * Complex.I) - 1) by ring,
          norm_mul, norm_lindenPartialProd_eq_one hr_mem m hz, one_mul]
        exact norm_exp_neg_sub_one_ge hk_ge (by linarith [Real.pi_gt_three])
      have hlt := hN k (by omega) m (by omega); rw [dist_eq_norm] at hlt; linarith

/-- **Linden's everywhere-divergent Blaschke product theorem (1976)**: let `r : ℕ → ℝ` satisfy
`r n ∈ (0, 1)`, `Monotone r`, `∑ (1 - r n) < ∞`, and `∑ (1 - r n) log (1 / (1 - r n)) = ∞`.
Then:
1. The partial Blaschke products `lindenPartialProd r` converge locally uniformly on
   `ball (0 : ℂ) 1` to the infinite Blaschke product
   `z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z`.
2. For every `z : ℂ` with `‖z‖ = 1`, `¬ CauchySeq (fun n ↦ lindenPartialProd r n z)` (and hence
   `lindenPartialProd r n z` has no limit `L : ℂ` as `n → ∞`). -/
theorem linden_blaschkeProduct_diverges_everywhere {r : ℕ → ℝ}
    (hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) (hr_mono : Monotone r)
    (hr_sum : Summable (fun n ↦ 1 - r n))
    (hr_nsum : ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n)))) :
    TendstoLocallyUniformlyOn (lindenPartialProd r)
      (fun z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z)
      atTop (ball (0 : ℂ) 1) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ¬ CauchySeq (fun n ↦ lindenPartialProd r n z)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ∀ L : ℂ, ¬ Tendsto (fun n ↦ lindenPartialProd r n z) atTop (𝓝 L)) :=
  ⟨tendstoLocallyUniformlyOn_lindenPartialProd hr_mem hr_sum,
    fun _ hz ↦ not_cauchySeq_lindenPartialProd hr_mem hr_mono hr_sum hr_nsum hz,
    fun _ hz _ hL ↦ not_cauchySeq_lindenPartialProd hr_mem hr_mono hr_sum hr_nsum hz hL.cauchySeq⟩

/-- Concrete witness for Linden's everywhere-divergent Blaschke product theorem using
`r n = 1 - 1 / ((n + 4) * (Real.log (n + 4)) ^ 2)`. -/
theorem exists_linden_divergent_blaschkeProduct :
    ∃ r : ℕ → ℝ,
      (∀ n, r n ∈ Set.Ioo (0 : ℝ) 1) ∧
      Monotone r ∧
      Summable (fun n ↦ 1 - r n) ∧
      ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n))) ∧
      TendstoLocallyUniformlyOn (lindenPartialProd r)
        (fun z ↦ z * ∏' i, normalizedBlaschkeFactor (ferreiraZero r i) z)
        atTop (ball (0 : ℂ) 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ¬ CauchySeq (fun n ↦ lindenPartialProd r n z)) := by
  let d : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4) ^ 2)
  let r : ℕ → ℝ := fun n ↦ 1 - d n
  have hlog_gt1 : ∀ n : ℕ, 1 < Real.log ((n : ℝ) + 4) := fun n ↦ by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) n])
  have hd_pos : ∀ n, 0 < d n := fun n ↦
    div_pos one_pos (mul_pos (by positivity) (pow_pos (by linarith [hlog_gt1 n]) 2))
  have hd_lt1 : ∀ n, d n < 1 := fun n ↦ by
    dsimp [d]
    rw [div_lt_one (mul_pos (by positivity) (pow_pos (by linarith [hlog_gt1 n]) 2))]
    have h1 : (1 : ℝ) < Real.log ((n : ℝ) + 4) ^ 2 := by nlinarith [hlog_gt1 n]
    have h2 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [r]; linarith [hd_lt1 n], by dsimp [r]; linarith [hd_pos n]⟩
  have hd_anti : Antitone d := by
    intro m n hmn
    dsimp [d]
    have hmn' : (m : ℝ) + 4 ≤ (n : ℝ) + 4 := by gcongr
    have hlog_le : Real.log ((m : ℝ) + 4) ≤ Real.log ((n : ℝ) + 4) :=
      Real.log_le_log (by positivity) hmn'
    refine div_le_div_of_nonneg_left zero_le_one
      (mul_pos (by positivity) (pow_pos (by linarith [hlog_gt1 m]) 2)) ?_
    exact mul_le_mul hmn' (pow_le_pow_left₀ (by linarith [hlog_gt1 m]) hlog_le 2)
      (by positivity) (by positivity)
  have hr_mono : Monotone r := fun m n hmn ↦ by dsimp [r]; linarith [hd_anti hmn]
  have hr_sum : Summable (fun n ↦ 1 - r n) := by
    have heq : (fun n ↦ 1 - r n) = d := funext fun n ↦ by dsimp [r]; ring
    rw [heq, ← summable_condensed_iff_of_nonneg (fun n ↦ (hd_pos n).le)
      (fun m n _ hmn ↦ hd_anti hmn)]
    rw [← summable_nat_add_iff 1]
    have hsum_sq : Summable (fun k : ℕ ↦ (1 / Real.log 2 ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      have h0 : Summable (fun k : ℕ ↦ (1 / Real.log 2 ^ 2) * (1 / (k : ℝ) ^ 2)) :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
      exact (summable_nat_add_iff 1).mpr h0
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hd_pos _).le)
      (fun k ↦ ?_) hsum_sq
    dsimp [d]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 4) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      push_cast; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_sq_ge : (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
        Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_ge 2
    have hden_ge : (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
        (((2 ^ (k + 1) : ℕ) : ℝ) + 4) * Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 4) ^ 2 := by
      refine mul_le_mul ?_ hlog_sq_ge (by positivity) (by positivity)
      push_cast; linarith
    rw [mul_one_div, mul_one_div, div_div,
      div_le_div_iff₀ (mul_pos (by positivity) (pow_pos (by linarith [hlog_gt1 (2 ^ (k + 1))]) 2))
        (by positivity)]
    have hmul : (2 : ℝ) ^ (k + 1) * (Real.log 2 ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by ring
    linarith
  have hr_nsum : ¬ Summable (fun n ↦ (1 - r n) * Real.log (1 / (1 - r n))) := by
    let g : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 4) * Real.log ((n : ℝ) + 4))
    have hg_pos : ∀ n, 0 < g n := fun n ↦
      div_pos one_pos (mul_pos (by positivity) (by linarith [hlog_gt1 n]))
    have hg_anti : Antitone g := by
      intro m n hmn
      dsimp [g]
      have hmn' : (m : ℝ) + 4 ≤ (n : ℝ) + 4 := by gcongr
      have hlog_le : Real.log ((m : ℝ) + 4) ≤ Real.log ((n : ℝ) + 4) :=
        Real.log_le_log (by positivity) hmn'
      refine div_le_div_of_nonneg_left zero_le_one
        (mul_pos (by positivity) (by linarith [hlog_gt1 m])) ?_
      exact mul_le_mul hmn' hlog_le (by linarith [hlog_gt1 m]) (by positivity)
    have hg_le : ∀ n, g n ≤ (1 - r n) * Real.log (1 / (1 - r n)) := by
      intro n
      have h1mr : 1 - r n = d n := by dsimp [r]; ring
      rw [h1mr]
      have hinv : 1 / d n = ((n : ℝ) + 4) * Real.log ((n : ℝ) + 4) ^ 2 := by
        dsimp [d]; rw [one_div_one_div]
      have hlog_ge : Real.log ((n : ℝ) + 4) ≤ Real.log (1 / d n) := by
        rw [hinv]
        refine Real.log_le_log (by positivity) ?_
        have h1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 4) ^ 2 := by nlinarith [hlog_gt1 n]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc g n = d n * Real.log ((n : ℝ) + 4) := by
            dsimp [g, d]
            field_simp [(by positivity : (n : ℝ) + 4 ≠ 0),
              (by linarith [hlog_gt1 n] : Real.log ((n : ℝ) + 4) ≠ 0)]
        _ ≤ d n * Real.log (1 / d n) := mul_le_mul_of_nonneg_left hlog_ge (hd_pos n).le
    intro hsum
    have hg_sum : Summable g := Summable.of_nonneg_of_le (fun n ↦ (hg_pos n).le) hg_le hsum
    rw [← summable_condensed_iff_of_nonneg (fun n ↦ (hg_pos n).le)
      (fun m n _ hmn ↦ hg_anti hmn)] at hg_sum
    have hg_shift : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 2) * g (2 ^ (k + 2))) :=
      (summable_nat_add_iff 2).mpr hg_sum
    have hharm_le : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (k + 2) * g (2 ^ (k + 2)) := by
      intro k
      dsimp [g]
      have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ one_le_two (by omega)
        linarith
      have hnum_le : (((2 ^ (k + 2) : ℕ) : ℝ) + 4) ≤ 2 * (2 : ℝ) ^ (k + 2) := by
        push_cast; linarith
      have hlog_le : Real.log (((2 ^ (k + 2) : ℕ) : ℝ) + 4) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by
        have h1 : Real.log (((2 ^ (k + 2) : ℕ) : ℝ) + 4) ≤ Real.log ((2 : ℝ) ^ (k + 3)) := by
          refine Real.log_le_log (by positivity) ?_
          have hpow3 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
            rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
          rw [hpow3]; push_cast; linarith
        have h2 : Real.log ((2 : ℝ) ^ (k + 3)) = ((k + 3 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow]
        have hlog2_lt1 : Real.log 2 ≤ 1 := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log two_pos (by linarith [Real.exp_one_gt_d9])
        have h3 : ((k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [Real.log_pos one_lt_two]
      have hden_le : (((2 ^ (k + 2) : ℕ) : ℝ) + 4) * Real.log (((2 ^ (k + 2) : ℕ) : ℝ) + 4) ≤
          4 * (2 : ℝ) ^ (k + 2) * ((k + 2 : ℕ) : ℝ) := by
        have := mul_le_mul hnum_le hlog_le (by linarith [hlog_gt1 (2 ^ (k + 2))]) (by positivity)
        linarith
      rw [mul_one_div, mul_one_div, div_div,
        div_le_div_iff₀ (by positivity)
          (mul_pos (by positivity) (by linarith [hlog_gt1 (2 ^ (k + 2))]))]
      nlinarith
    have hharm_sum : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity) hharm_le hg_shift
    have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) := by
      have := hharm_sum.mul_left 4
      refine this.congr fun k ↦ ?_; ring
    have h2 : Summable (fun k : ℕ ↦ (1 / (k : ℝ))) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 2).mp h1
    exact Real.not_summable_one_div_natCast h2
  obtain ⟨hloc, hnot_c, _⟩ :=
    linden_blaschkeProduct_diverges_everywhere hr_mem hr_mono hr_sum hr_nsum
  exact ⟨r, hr_mem, hr_mono, hr_sum, hr_nsum, hloc, hnot_c⟩

end LindenProof

end Papers.arxiv_2206_00374
end
