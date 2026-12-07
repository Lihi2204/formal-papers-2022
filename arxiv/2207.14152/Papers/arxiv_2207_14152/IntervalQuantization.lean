module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2207_14152.OverlapMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2207_14152.Basic

/-!
# Uniform Interval Quantization and Endpoint-Constrained Optimality

This module formalizes Propositions 2.3 and 2.5 from
Section 2 of `arXiv:2207.14152v2`: optimal $n$-means quantization on a closed interval $[a, b]$
under constant Lebesgue density $t > 0$ (and normalized conditional probability), together with
the endpoint-constrained $(n + 1)$-means quantization problem containing $b$.

## Main declarations

- `uniformIntervalCodebook`: the $n$-point midpoint codebook
  $\{a + (2j - 1)(b - a)/(2n) : 1 \le j \le n\}$.
- `prop55_unnormalized`, `prop55_normalized`, `prop55_cond`, `prop55_normalized_counterexample`:
  optimal $n$-means distortion and uniqueness on $[a, b]$ for unnormalized constant density $t$,
  normalized `TauCeti.Probability.uniformMeasure a b`, and conditional probability
  $P(\cdot|_{[a, b]})$, plus the explicit discrepancy example.
- `rightEndpointUniformCodebook`: the $(n + 1)$-point codebook with right endpoint $b$.
- `prop56_unnormalized`, `prop56_normalized`, `prop56_cond`: optimal endpoint-constrained
  $(n + 1)$-means containing $b$, its parametric formula in terms of $a_1$, and its exact
  quantization error.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Proposition 2.3 (lines 361–375): `uniformIntervalCodebook`, `prop55_unnormalized`,
    `prop55_normalized`, `prop55_cond`.
  - Proposition 2.5 (lines 381–430): `rightEndpointUniformCodebook`, `prop56_unnormalized`,
    `prop56_normalized`, `prop56_cond`.

## Formalization Notes

- Both Propositions 2.3 and 2.5 write `P(\cdot|_{[a, b]})` while giving the unnormalized formula
  `t * (b - a)^3 / (12 n^2)` (`P(\cdot|_{[a, b]})` normalizes by `P([a, b]) = t(b - a)` unless
  `t = (b - a)^{-1}`); Proposition 2.5 also describes an optimal `(n + 1)`-means containing the
  endpoint `b`, which holds under the constraint `b ∈ α` (recorded in `prop56_unnormalized`,
  `prop56_normalized`, and `prop56_cond`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Elementary Interval Integrals and Cubic Jensen Inequalities -/

/-- Exact integral of $(x - c)^2$ over $[u, v]$ in midpoint-offset form:
$\int_u^v (x - c)^2\,dx = \frac{(v - u)^3}{12} + (v - u)\left(c - \frac{u + v}{2}\right)^2$. -/
theorem intervalIntegral_sub_sq_eq (u v c : ℝ) :
    ∫ x in u..v, (x - c) ^ 2 = (v - u) ^ 3 / 12 + (v - u) * (c - (u + v) / 2) ^ 2 := by
  have h1 : ∫ x in u..v, (x - c) ^ 2 = ∫ t in (u - c)..(v - c), t ^ 2 :=
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) c
  rw [h1, integral_pow]
  norm_num
  ring

/-- Interval integral of $(x - c)^2$ over $[u, v]$ is bounded below by $(v - u)^3 / 12$
whenever $u \le v$. -/
theorem intervalIntegral_sub_sq_ge {u v : ℝ} (huv : u ≤ v) (c : ℝ) :
    (v - u) ^ 3 / 12 ≤ ∫ x in u..v, (x - c) ^ 2 := by
  rw [intervalIntegral_sub_sq_eq]
  have hnonneg : 0 ≤ (v - u) * (c - (u + v) / 2) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr huv) (sq_nonneg _)
  linarith

/-- On a closed interval $[u, v]$ with $u < v$, the integral $\int_u^v (x - c)^2\,dx$ equals
$(v - u)^3 / 12$ if and only if $c = (u + v) / 2$. -/
theorem intervalIntegral_sub_sq_eq_iff {u v : ℝ} (huv : u < v) (c : ℝ) :
    ∫ x in u..v, (x - c) ^ 2 = (v - u) ^ 3 / 12 ↔ c = (u + v) / 2 := by
  rw [intervalIntegral_sub_sq_eq]
  constructor
  · intro h
    have hmul : (v - u) * (c - (u + v) / 2) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hvu | hsq
    · exact absurd hvu (sub_pos.mpr huv).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hc
    rw [hc]
    ring

private lemma cube_sub_tangent_nonneg {u μ : ℝ} (hu : 0 ≤ u) (hμ : 0 ≤ μ) :
    0 ≤ u ^ 3 - μ ^ 3 - 3 * μ ^ 2 * (u - μ) := by
  have hid : u ^ 3 - μ ^ 3 - 3 * μ ^ 2 * (u - μ) = (u - μ) ^ 2 * (u + 2 * μ) := by ring
  rw [hid]
  exact mul_nonneg (sq_nonneg _) (by linarith)

private lemma sum_cube_ge_of_sum_eq {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) {L : ℝ} (hL : 0 ≤ L) (hsum : ∑ i, u i = L) :
    L ^ 3 / (n : ℝ) ^ 2 ≤ ∑ i, u i ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : ℝ := L / n
  have hμ : 0 ≤ μ := div_nonneg hL hn_pos.le
  have hterm : ∀ i : Fin n, μ ^ 3 + 3 * μ ^ 2 * (u i - μ) ≤ u i ^ 3 := by
    intro i
    linarith [cube_sub_tangent_nonneg (hu i) hμ]
  have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    hsum] at hsum_ge
  have hlin : (n : ℝ) * μ ^ 3 + 3 * μ ^ 2 * (L - n * μ) = L ^ 3 / (n : ℝ) ^ 2 := by
    simp only [μ]
    field_simp [hn_pos.ne']
    ring
  linarith

private lemma sum_cube_eq_iff {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) {L : ℝ} (hL : 0 < L) (hsum : ∑ i, u i = L) :
    ∑ i, u i ^ 3 = L ^ 3 / (n : ℝ) ^ 2 ↔ ∀ i, u i = L / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : ℝ := L / n
  have hμ_pos : 0 < μ := div_pos hL hn_pos
  have hid : ∑ i, u i ^ 3 - L ^ 3 / (n : ℝ) ^ 2 =
      ∑ i, (u i - μ) ^ 2 * (u i + 2 * μ) := by
    have hterm : ∀ i : Fin n, (u i - μ) ^ 2 * (u i + 2 * μ) =
        u i ^ 3 - μ ^ 3 - 3 * μ ^ 2 * (u i - μ) := fun i ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hsum]
    simp only [μ]
    field_simp [hn_pos.ne']
    ring
  constructor
  · intro heq i
    have hdiff0 : ∑ j : Fin n, (u j - μ) ^ 2 * (u j + 2 * μ) = 0 := by
      rw [← hid, heq, sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (u j - μ) ^ 2 * (u j + 2 * μ) := fun j _ ↦
      mul_nonneg (sq_nonneg _) (by linarith [hu j, hμ_pos])
    have hi0 := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hdiff0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hsq | hpos
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · linarith [hu i, hμ_pos]
  · intro hconst
    have heq' : ∀ i : Fin n, u i ^ 3 = (L / n) ^ 3 := fun i ↦ by rw [hconst i]
    simp_rw [heq', Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']

private lemma sum_cube_endpoint_ge {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) (hsum : ∑ i, u i + w = L) :
    4 * L ^ 3 / (2 * (n : ℝ) + 1) ^ 2 ≤ ∑ i, u i ^ 3 + 4 * w ^ 3 := by
  have hden_pos : (0 : ℝ) < 2 * n + 1 := by positivity
  let ν : ℝ := L / (2 * n + 1)
  have hν : 0 ≤ ν := div_nonneg hL hden_pos.le
  have hterm : ∀ i : Fin n, (2 * ν) ^ 3 + 12 * ν ^ 2 * (u i - 2 * ν) ≤ u i ^ 3 := by
    intro i
    have hid : u i ^ 3 - (2 * ν) ^ 3 - 12 * ν ^ 2 * (u i - 2 * ν) =
        (u i - 2 * ν) ^ 2 * (u i + 4 * ν) := by ring
    have hnn : 0 ≤ (u i - 2 * ν) ^ 2 * (u i + 4 * ν) :=
      mul_nonneg (sq_nonneg _) (by linarith [hu i, hν])
    linarith
  have hwterm : 4 * ν ^ 3 + 12 * ν ^ 2 * (w - ν) ≤ 4 * w ^ 3 := by
    have hid : 4 * w ^ 3 - 4 * ν ^ 3 - 12 * ν ^ 2 * (w - ν) =
        4 * (w - ν) ^ 2 * (w + 2 * ν) := by ring
    have hnn : 0 ≤ 4 * (w - ν) ^ 2 * (w + 2 * ν) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    linarith
  have hsum_ge := add_le_add
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i) hwterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hsum_ge
  have hcomb : (n : ℝ) * (2 * ν) ^ 3 + 12 * ν ^ 2 * (∑ i, u i - n * (2 * ν)) +
      (4 * ν ^ 3 + 12 * ν ^ 2 * (w - ν)) = 4 * L ^ 3 / (2 * n + 1) ^ 2 := by
    have hsum' : ∑ i, u i + w = L := hsum
    have hsplit : ∑ i, u i - (n : ℝ) * (2 * ν) + (w - ν) = L - (2 * n + 1) * ν := by
      linarith
    have h0 : L - (2 * (n : ℝ) + 1) * ν = 0 := by
      simp only [ν]
      field_simp [hden_pos.ne']
      ring
    calc
      (n : ℝ) * (2 * ν) ^ 3 + 12 * ν ^ 2 * (∑ i, u i - n * (2 * ν)) +
          (4 * ν ^ 3 + 12 * ν ^ 2 * (w - ν))
        = (8 * n + 4) * ν ^ 3 + 12 * ν ^ 2 * (∑ i, u i - n * (2 * ν) + (w - ν)) := by ring
      _ = (8 * n + 4) * ν ^ 3 + 12 * ν ^ 2 * 0 := by rw [hsplit, h0]
      _ = 4 * L ^ 3 / (2 * n + 1) ^ 2 := by
          simp only [ν]
          field_simp [hden_pos.ne']
          ring
  linarith

private lemma sum_cube_endpoint_eq_iff {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    {w L : ℝ} (hw : 0 ≤ w) (hL : 0 < L) (hsum : ∑ i, u i + w = L) :
    ∑ i, u i ^ 3 + 4 * w ^ 3 = 4 * L ^ 3 / (2 * (n : ℝ) + 1) ^ 2 ↔
      (∀ i, u i = 2 * L / (2 * n + 1)) ∧ w = L / (2 * n + 1) := by
  have hden_pos : (0 : ℝ) < 2 * n + 1 := by positivity
  let ν : ℝ := L / (2 * n + 1)
  have hν_pos : 0 < ν := div_pos hL hden_pos
  have hid : ∑ i, u i ^ 3 + 4 * w ^ 3 - 4 * L ^ 3 / (2 * (n : ℝ) + 1) ^ 2 =
      ∑ i, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) + 4 * (w - ν) ^ 2 * (w + 2 * ν) := by
    have hterm : ∀ i : Fin n, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) =
        u i ^ 3 - (2 * ν) ^ 3 - 12 * ν ^ 2 * (u i - 2 * ν) := fun i ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hw_id : 4 * (w - ν) ^ 2 * (w + 2 * ν) =
        4 * w ^ 3 - 4 * ν ^ 3 - 12 * ν ^ 2 * (w - ν) := by ring
    rw [hw_id]
    have hsum' : ∑ i, u i = L - w := by linarith
    rw [hsum']
    simp only [ν]
    field_simp [hden_pos.ne']
    ring
  constructor
  · intro heq
    have hzero : ∑ i : Fin n, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) +
        4 * (w - ν) ^ 2 * (w + 2 * ν) = 0 := by
      rw [← hid, heq, sub_self]
    have hsum_nn : 0 ≤ ∑ i : Fin n, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (by linarith [hu i, hν_pos])
    have hw_nn : 0 ≤ 4 * (w - ν) ^ 2 * (w + 2 * ν) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    have h1 : ∑ i : Fin n, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) = 0 := by linarith
    have h2 : 4 * (w - ν) ^ 2 * (w + 2 * ν) = 0 := by linarith
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_nonneg (sq_nonneg _) (by linarith [hu j, hν_pos])) |>.mp h1 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hsq | hpos
      · have : u i = 2 * ν := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [this]; ring
      · linarith [hu i, hν_pos]
    · have hw_pos : 0 < w + 2 * ν := by linarith
      have hsq0 : (w - ν) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨hu_eq, hw_eq⟩
    have hsum' : ∑ i, (u i - 2 * ν) ^ 2 * (u i + 4 * ν) +
        4 * (w - ν) ^ 2 * (w + 2 * ν) = 0 := by
      have hu0 : ∀ i : Fin n, u i - 2 * ν = 0 := fun i ↦ by
        rw [hu_eq i]
        simp only [ν]
        ring
      have hw0 : w - ν = 0 := by rw [hw_eq]; simp only [ν]; ring
      simp [hu0, hw0]
    linarith

/-! ### Clamped Voronoi Interval Decomposition of `minSqDist` -/

private lemma distortionError_smul_volume_restrict_Icc {t a b : ℝ} (ht : 0 ≤ t) (hab : a ≤ b)
    (α : Finset ℝ) :
    distortionError (ENNReal.ofReal t • volume.restrict (Icc a b)) α =
      t * ∫ x in a..b, minSqDist α x := by
  rw [distortionError_eq_integral_minSqDist, integral_smul_measure, ENNReal.toReal_ofReal ht,
    smul_eq_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hab]

private lemma uniformMeasure_eq_smul_Icc {a b : ℝ} (hab : a < b) :
    TauCeti.Probability.uniformMeasure a b =
      ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Icc a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private noncomputable def clampedCuts (a b : ℝ) {k : ℕ} (c : Fin k ↪o ℝ) (j : ℕ) : ℝ :=
  if hj0 : j = 0 then a
  else if hj : j < k then
    max a (min b ((c ⟨j - 1, lt_trans (Nat.pred_lt hj0) hj⟩ + c ⟨j, hj⟩) / 2))
  else b

private lemma clampedCuts_zero (a b : ℝ) {k : ℕ} (c : Fin k ↪o ℝ) :
    clampedCuts a b c 0 = a := by
  simp [clampedCuts]

private lemma clampedCuts_ge (a b : ℝ) {k : ℕ} (c : Fin k ↪o ℝ) {j : ℕ} (hj : k ≤ j)
    (hk : 1 ≤ k) : clampedCuts a b c j = b := by
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j < k := not_lt.mpr hj
  simp [clampedCuts, hj0, hnot]

private lemma clampedCuts_mem_Icc {a b : ℝ} (hab : a ≤ b) {k : ℕ} (c : Fin k ↪o ℝ) (j : ℕ) :
    clampedCuts a b c j ∈ Icc a b := by
  unfold clampedCuts
  split_ifs with hj0 hj
  · exact ⟨le_rfl, hab⟩
  · exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · exact ⟨hab, le_rfl⟩

private lemma clampedCuts_step_le {a b : ℝ} (hab : a ≤ b) {k : ℕ} (c : Fin k ↪o ℝ) {j : ℕ}
    (hj : j < k) : clampedCuts a b c j ≤ clampedCuts a b c (j + 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [clampedCuts_zero]
    exact (clampedCuts_mem_Icc hab c 1).1
  · by_cases hj1 : j + 1 < k
    · have h1 : clampedCuts a b c j = max a (min b
          ((c ⟨j - 1, lt_trans (Nat.pred_lt hj0) hj⟩ + c ⟨j, hj⟩) / 2)) := by
        simp [clampedCuts, hj0, hj]
      have h2 : clampedCuts a b c (j + 1) = max a (min b
          ((c ⟨j, hj⟩ + c ⟨j + 1, hj1⟩) / 2)) := by
        simp [clampedCuts, hj1]
      rw [h1, h2]
      have hc1 : c ⟨j - 1, lt_trans (Nat.pred_lt hj0) hj⟩ ≤ c ⟨j, hj⟩ :=
        c.monotone (Fin.mk_le_mk.mpr (Nat.sub_le j 1))
      have hc2 : c ⟨j, hj⟩ ≤ c ⟨j + 1, hj1⟩ :=
        c.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j))
      exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
    · have hj1_ge : k ≤ j + 1 := not_lt.mp hj1
      have h2 : clampedCuts a b c (j + 1) = b :=
        clampedCuts_ge a b c hj1_ge (by omega)
      rw [h2]
      exact (clampedCuts_mem_Icc hab c j).2

private lemma clampedCuts_eq_of_Ioo {a b : ℝ} {k : ℕ} (c : Fin k ↪o ℝ) {j : ℕ}
    (hj0 : 0 < j) (hj : j < k)
    (hm : (c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ + c ⟨j, hj⟩) / 2 ∈ Ioo a b) :
    clampedCuts a b c j =
      (c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ + c ⟨j, hj⟩) / 2 := by
  simp only [clampedCuts, hj0.ne', ↓reduceDIte, hj]
  rw [min_eq_right hm.2.le, max_eq_right hm.1.le]

private lemma minSqDist_eq_on_clampedCuts_Ioo {a b : ℝ} (hab : a ≤ b) {α : Finset ℝ}
    {k : ℕ} (hcard : α.card = k) {j : ℕ} (hj : j < k) {x : ℝ}
    (hx : x ∈ Ioo (clampedCuts a b (α.orderEmbOfFin hcard) j)
      (clampedCuts a b (α.orderEmbOfFin hcard) (j + 1))) :
    minSqDist α x = (x - (α.orderEmbOfFin hcard) ⟨j, hj⟩) ^ 2 := by
  let c := α.orderEmbOfFin hcard
  have hc_mem : c ⟨j, hj⟩ ∈ α := Finset.orderEmbOfFin_mem α hcard ⟨j, hj⟩
  refine le_antisymm ?_ ?_
  · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le hc_mem x
  · rw [minSqDist_of_nonempty ⟨_, hc_mem⟩, Finset.le_min'_iff]
    intro v hv
    obtain ⟨y, hyα, rfl⟩ := Finset.mem_image.mp hv
    have hy_range : y ∈ Set.range c := by
      simpa [c, Finset.range_orderEmbOfFin] using hyα
    obtain ⟨i, rfl⟩ := hy_range
    rw [Real.norm_eq_abs, sq_abs]
    rcases lt_trichotomy i.1 j with hij | hij | hji
    · have hj0 : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hij
      have hyj_lt_b : clampedCuts a b c j < b :=
        lt_trans hx.1 (lt_of_lt_of_le hx.2 (clampedCuts_mem_Icc hab c (j + 1)).2)
      have hcut_eq : clampedCuts a b c j = max a (min b
          ((c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ + c ⟨j, hj⟩) / 2)) := by
        simp [clampedCuts, hj0.ne', hj]
      have hm_lt_b :
          (c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ + c ⟨j, hj⟩) / 2 < b := by
        by_contra hge
        push Not at hge
        rw [hcut_eq, min_eq_left hge, max_eq_right hab] at hyj_lt_b
        exact lt_irrefl b hyj_lt_b
      have hm_le_cut :
          (c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ + c ⟨j, hj⟩) / 2 ≤
            clampedCuts a b c j := by
        rw [hcut_eq, min_eq_right hm_lt_b.le]
        exact le_max_right _ _
      have hci_le : c i ≤ c ⟨j - 1, lt_trans (Nat.pred_lt hj0.ne') hj⟩ :=
        c.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hij))
      have hci_lt : c i < c ⟨j, hj⟩ := c.strictMono (Fin.mk_lt_mk.mpr hij)
      have hmid_lt_x : (c i + c ⟨j, hj⟩) / 2 < x := by
        have hx1 : clampedCuts a b c j < x := hx.1
        linarith
      nlinarith
    · have hieq : i = ⟨j, hj⟩ := Fin.ext hij
      rw [hieq]
    · have hj1_lt : j + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2
      have ha_lt_cut : a < clampedCuts a b c (j + 1) :=
        lt_trans (lt_of_le_of_lt (clampedCuts_mem_Icc hab c j).1 hx.1) hx.2
      have hcut_eq : clampedCuts a b c (j + 1) = max a (min b
          ((c ⟨j, hj⟩ + c ⟨j + 1, hj1_lt⟩) / 2)) := by
        simp [clampedCuts, hj1_lt]
      have ha_lt_min : a < min b ((c ⟨j, hj⟩ + c ⟨j + 1, hj1_lt⟩) / 2) := by
        by_contra hle
        push Not at hle
        rw [hcut_eq, max_eq_left hle] at ha_lt_cut
        exact lt_irrefl a ha_lt_cut
      have hcut_le_m :
          clampedCuts a b c (j + 1) ≤ (c ⟨j, hj⟩ + c ⟨j + 1, hj1_lt⟩) / 2 := by
        rw [hcut_eq, max_eq_right ha_lt_min.le]
        exact min_le_right _ _
      have hc_le_ci : c ⟨j + 1, hj1_lt⟩ ≤ c i :=
        c.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hji))
      have hcj_lt : c ⟨j, hj⟩ < c i := c.strictMono (Fin.mk_lt_mk.mpr hji)
      have hx_lt_mid : x < (c ⟨j, hj⟩ + c i) / 2 := by
        have hx2 : x < clampedCuts a b c (j + 1) := hx.2
        linarith
      nlinarith

private lemma intervalIntegral_minSqDist_clamped {a b : ℝ} (hab : a ≤ b) {α : Finset ℝ}
    (hα : α.Nonempty) :
    ∫ x in a..b, minSqDist α x =
      ∑ j : Fin α.card,
        ∫ x in (clampedCuts a b (α.orderEmbOfFin rfl) j.1)..
            (clampedCuts a b (α.orderEmbOfFin rfl) (j.1 + 1)),
          (x - (α.orderEmbOfFin rfl) j) ^ 2 := by
  let k := α.card
  let c := α.orderEmbOfFin (rfl : α.card = k)
  let y := clampedCuts a b c
  have hk : 1 ≤ k := Finset.one_le_card.mpr hα
  have hsum : ∑ j ∈ Finset.range k, ∫ x in (y j)..(y (j + 1)), minSqDist α x =
      ∫ x in a..b, minSqDist α x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := y) (n := k)
      (f := minSqDist α) (μ := volume) fun j _ ↦
        (continuous_minSqDist α).intervalIntegrable _ _
    have hy0 : y 0 = a := clampedCuts_zero a b c
    have hyk : y k = b := clampedCuts_ge a b c le_rfl hk
    rwa [hy0, hyk] at hadj
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : y j.1 ≤ y (j.1 + 1) := clampedCuts_step_le hab c j.2
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  exact minSqDist_eq_on_clampedCuts_Ioo hab rfl j.2 hx

/-! ### Proposition 2.3: Uniform Interval Quantization -/

/-- The canonical optimal $n$-means codebook
$\{a + \frac{(2j - 1)(b - a)}{2n} : 1 \le j \le n\}$ on $[a, b]$. -/
@[expose] noncomputable def uniformIntervalCodebook (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j : ℕ ↦ a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ))

/-- Definitional equation for `uniformIntervalCodebook`. -/
theorem uniformIntervalCodebook_def (a b : ℝ) (n : ℕ) :
    uniformIntervalCodebook a b n =
      (Finset.range n).image fun j : ℕ ↦ a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) :=
  rfl

/-- Equivalent $1$-indexed presentation
$\{a + \frac{(2j - 1)(b - a)}{2n} : 1 \le j \le n\}$ of `uniformIntervalCodebook`. -/
theorem uniformIntervalCodebook_eq_Icc (a b : ℝ) (n : ℕ) :
    uniformIntervalCodebook a b n =
      (Finset.Icc 1 n).image fun j : ℕ ↦ a + (2 * (j : ℝ) - 1) * (b - a) / (2 * (n : ℝ)) := by
  ext x
  simp only [uniformIntervalCodebook_def, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, ⟨Nat.succ_le_succ (Nat.zero_le _), hj⟩, ?_⟩
    push_cast
    ring_nf
  · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    rw [hcast]
    ring_nf

/-- Cardinality of `uniformIntervalCodebook a b n` for $a < b$ and $n \ge 1$. -/
theorem uniformIntervalCodebook_card {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    (uniformIntervalCodebook a b n).card = n := by
  rw [uniformIntervalCodebook_def, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro i j hij
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : (i : ℝ) = (j : ℝ) := by
    have h1 : (2 * (i : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) =
        (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by linarith
    have h2 : (2 * (i : ℝ) + 1) * (b - a) = (2 * (j : ℝ) + 1) * (b - a) :=
      (div_left_inj₀ (by positivity)).mp h1
    have h3 : 2 * (i : ℝ) + 1 = 2 * (j : ℝ) + 1 := mul_right_cancel₀ hba.ne' h2
    linarith
  exact Nat.cast_injective hcast

/-- Every point of `uniformIntervalCodebook a b n` lies strictly inside $(a, b)$ when $a < b$. -/
theorem uniformIntervalCodebook_mem_Ioo {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : c ∈ uniformIntervalCodebook a b n) : c ∈ Ioo a b := by
  rw [uniformIntervalCodebook_def, Finset.mem_image] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj_lt : (j : ℝ) + 1 ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  constructor
  · have hpos : 0 < (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by positivity
    linarith
  · have hlt : (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) < b - a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

private lemma orderEmbOfFin_uniformIntervalCodebook {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    (uniformIntervalCodebook a b n).orderEmbOfFin (uniformIntervalCodebook_card hab hn) =
      OrderEmbedding.ofStrictMono
        (fun j : Fin n ↦ a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ)))
        (by
          have hmono : StrictMono (fun j : Fin n ↦
              a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ))) := by
            intro i j hij
            dsimp only
            have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
            have hnum : (2 * (i.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) <
                (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by
              gcongr
            linarith
          exact hmono) := by
  symm
  refine Finset.orderEmbOfFin_unique' (uniformIntervalCodebook_card hab hn) fun j ↦ ?_
  rw [uniformIntervalCodebook_def, Finset.mem_image]
  exact ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩

private lemma intervalIntegral_minSqDist_uniformIntervalCodebook {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in a..b, minSqDist (uniformIntervalCodebook a b n) x =
      (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let α := uniformIntervalCodebook a b n
  have hα_ne : α.Nonempty := by
    rw [← Finset.card_pos, uniformIntervalCodebook_card hab hn]
    exact hn
  rw [intervalIntegral_minSqDist_clamped hab.le hα_ne]
  have hcard : α.card = n := uniformIntervalCodebook_card hab hn
  let e : Fin α.card ≃ Fin n := finCongr hcard
  rw [← Equiv.sum_comp e.symm]
  have hemb := orderEmbOfFin_uniformIntervalCodebook hab hn
  have hc_val : ∀ j : Fin n,
      (α.orderEmbOfFin rfl) (e.symm j) =
        a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by
    intro j
    have h1 : (α.orderEmbOfFin rfl) (e.symm j) = (α.orderEmbOfFin hcard) j := by
      simp [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff, e]
    rw [h1, hemb]
    rfl
  have hcut_val : ∀ m ≤ n,
      clampedCuts a b (α.orderEmbOfFin rfl) m = a + (m : ℝ) * (b - a) / (n : ℝ) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [clampedCuts_zero]
    · by_cases hmn : m = n
      · subst hmn
        rw [clampedCuts_ge a b (α.orderEmbOfFin rfl) (by omega) (by omega)]
        field_simp [hn_pos.ne']
        ring
      · have hm_lt : m < n := lt_of_le_of_ne hm hmn
        have hm_lt_card : m < α.card := hcard.symm ▸ hm_lt
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hc_prev : (α.orderEmbOfFin rfl) ⟨m - 1, lt_trans (Nat.pred_lt hm0) hm_lt_card⟩ =
            a + (2 * ((m - 1 : ℕ) : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by
          simpa [e] using hc_val ⟨m - 1, lt_trans (Nat.pred_lt hm0) hm_lt⟩
        have hc_cur : (α.orderEmbOfFin rfl) ⟨m, hm_lt_card⟩ =
            a + (2 * (m : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by
          simpa [e] using hc_val ⟨m, hm_lt⟩
        have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]
        have hmid_eq : ((α.orderEmbOfFin rfl) ⟨m - 1, lt_trans (Nat.pred_lt hm0) hm_lt_card⟩ +
            (α.orderEmbOfFin rfl) ⟨m, hm_lt_card⟩) / 2 =
            a + (m : ℝ) * (b - a) / (n : ℝ) := by
          rw [hc_prev, hc_cur, hcast_m1]
          field_simp [hn_pos.ne']
          ring
        have hba : 0 < b - a := sub_pos.mpr hab
        have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hm_lt_r : (m : ℝ) < n := Nat.cast_lt.mpr hm_lt
        have hm_Ioo : a + (m : ℝ) * (b - a) / (n : ℝ) ∈ Ioo a b := by
          constructor
          · have hpos : 0 < (m : ℝ) * (b - a) / (n : ℝ) := by positivity
            linarith
          · have hlt : (m : ℝ) * (b - a) / (n : ℝ) < b - a := by
              rw [div_lt_iff₀ hn_pos]
              nlinarith
            linarith
        rw [clampedCuts_eq_of_Ioo _ hm_pos hm_lt_card (hmid_eq ▸ hm_Ioo), hmid_eq]
  have hterm : ∀ j : Fin n,
      ∫ x in (clampedCuts a b (α.orderEmbOfFin rfl) (e.symm j).1)..
          (clampedCuts a b (α.orderEmbOfFin rfl) ((e.symm j).1 + 1)),
        (x - (α.orderEmbOfFin rfl) (e.symm j)) ^ 2 =
      (b - a) ^ 3 / (12 * (n : ℝ) ^ 3) := by
    intro j
    have hj_val : (e.symm j).1 = j.1 := by simp [e]
    rw [hj_val, hcut_val j.1 j.2.le, hcut_val (j.1 + 1) (Nat.succ_le_of_lt j.2), hc_val j,
      intervalIntegral_sub_sq_eq]
    push_cast
    field_simp [hn_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

private lemma intervalIntegral_minSqDist_ge_and_eq_iff {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 1 ≤ n) {α : Finset ℝ} (hα1 : 1 ≤ α.card) (hαn : α.card ≤ n) :
    (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) ≤ ∫ x in a..b, minSqDist α x ∧
      (∫ x in a..b, minSqDist α x = (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) ↔
        α = uniformIntervalCodebook a b n) := by
  let k := α.card
  let c := α.orderEmbOfFin (rfl : α.card = k)
  let y := clampedCuts a b c
  have hα_ne : α.Nonempty := Finset.card_pos.mp hα1
  have hdecomp := intervalIntegral_minSqDist_clamped hab.le hα_ne
  let u : Fin n → ℝ := fun j ↦ if hj : j.1 < k then y (j.1 + 1) - y j.1 else 0
  have hu_nn : ∀ j, 0 ≤ u j := by
    intro j
    dsimp only [u]
    split_ifs with hj
    · exact sub_nonneg.mpr (clampedCuts_step_le hab.le c hj)
    · exact le_rfl
  have hu_sum : ∑ j : Fin n, u j = b - a := by
    have h1 : ∑ j : Fin n, u j = ∑ j ∈ Finset.range k, (y (j + 1) - y j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < k then y (j + 1) - y j else 0)]
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j ↦ if hj : j < k then y (j + 1) - y j else 0) hαn
      have hzero : ∑ j ∈ Finset.Ico k n,
          (if hj : j < k then y (j + 1) - y j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ j < k := not_lt.mpr (Finset.mem_Ico.mp hj).1
        simp [hnot]
      rw [hzero, add_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_range.mp hj]
    have hyk : y k = b := clampedCuts_ge a b c le_rfl hα1
    have hy0 : y 0 = a := clampedCuts_zero a b c
    rw [h1, Finset.sum_range_sub y k, hyk, hy0]
  have hcube_sum : ∑ j : Fin n, u j ^ 3 = ∑ j : Fin k, (y (j.1 + 1) - y j.1) ^ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if hj : j < k then y (j + 1) - y j else 0) ^ 3),
      Fin.sum_univ_eq_sum_range (fun j ↦ (y (j + 1) - y j) ^ 3)]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j ↦ (if hj : j < k then y (j + 1) - y j else 0) ^ 3) hαn
    have hzero : ∑ j ∈ Finset.Ico k n,
        (if hj : j < k then y (j + 1) - y j else 0) ^ 3 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : ¬ j < k := not_lt.mpr (Finset.mem_Ico.mp hj).1
      simp [hnot]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  have hterm_ge : ∀ j : Fin k,
      (y (j.1 + 1) - y j.1) ^ 3 / 12 ≤ ∫ x in (y j.1)..(y (j.1 + 1)), (x - c j) ^ 2 :=
    fun j ↦ intervalIntegral_sub_sq_ge (clampedCuts_step_le hab.le c j.2) (c j)
  have hsum_term_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_ge j
  rw [← hdecomp, ← Finset.sum_div, ← hcube_sum] at hsum_term_ge
  have hjensen := sum_cube_ge_of_sum_eq hn hu_nn (sub_nonneg.mpr hab.le) hu_sum
  have hlower : (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) ≤ ∫ x in a..b, minSqDist α x := by
    have h1 : (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) = ((b - a) ^ 3 / (n : ℝ) ^ 2) / 12 := by ring
    linarith [h1, div_le_div_of_nonneg_right hjensen (by norm_num : (0 : ℝ) ≤ 12)]
  refine ⟨hlower, ?_⟩
  constructor
  · intro heq
    have hcube_eq : ∑ j : Fin n, u j ^ 3 = (b - a) ^ 3 / (n : ℝ) ^ 2 := by
      have h1 : (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) = ((b - a) ^ 3 / (n : ℝ) ^ 2) / 12 := by ring
      linarith
    have hu_const : ∀ j : Fin n, u j = (b - a) / n :=
      (sum_cube_eq_iff hn hu_nn (sub_pos.mpr hab) hu_sum).mp hcube_eq
    have hk_eq : k = n := by
      by_contra hne
      have hk_lt : k < n := lt_of_le_of_ne hαn hne
      have hu_k := hu_const ⟨k, hk_lt⟩
      have hu_k0 : u ⟨k, hk_lt⟩ = 0 := by simp [u]
      rw [hu_k0] at hu_k
      have hpos : 0 < (b - a) / n := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
      linarith
    have hstep : ∀ j : Fin k, y (j.1 + 1) - y j.1 = (b - a) / n := by
      intro j
      have h := hu_const ⟨j.1, hk_eq ▸ j.2⟩
      simpa [u, j.2] using h
    have hy_val : ∀ m ≤ k, y m = a + (m : ℝ) * (b - a) / n := by
      intro m
      induction m with
      | zero => intro _; simp [y, clampedCuts_zero]
      | succ m ih =>
          intro hm
          have hm' : m < k := Nat.lt_of_succ_le hm
          have ih' := ih hm'.le
          have hs := hstep ⟨m, hm'⟩
          push_cast
          linarith [show (m : ℝ) * (b - a) / n + (b - a) / n =
            ((m : ℝ) + 1) * (b - a) / n by ring]
    have hterm_eq : ∀ j : Fin k,
        ∫ x in (y j.1)..(y (j.1 + 1)), (x - c j) ^ 2 = (y (j.1 + 1) - y j.1) ^ 3 / 12 := by
      intro j
      have hsum_all_eq :
          ∑ i : Fin k, (y (i.1 + 1) - y i.1) ^ 3 / 12 =
            ∑ i : Fin k, ∫ x in (y i.1)..(y (i.1 + 1)), (x - c i) ^ 2 := by
        rw [← Finset.sum_div, ← hcube_sum, hcube_eq, ← hdecomp, heq]
        ring
      exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_ge i).mp hsum_all_eq j
        (Finset.mem_univ j)).symm
    have hc_val : ∀ j : Fin k,
        c j = a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) := by
      intro j
      have hpos_len : 0 < y (j.1 + 1) - y j.1 := by
        rw [hstep j]
        exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
      have hmid := (intervalIntegral_sub_sq_eq_iff (sub_pos.mp hpos_len) (c j)).mp (hterm_eq j)
      rw [hy_val j.1 j.2.le, hy_val (j.1 + 1) (Nat.succ_le_of_lt j.2)] at hmid
      push_cast at hmid
      rw [hmid]
      ring
    have hcard_eq : α.card = n := hk_eq
    ext z
    rw [← Finset.image_orderEmbOfFin_univ α rfl, Finset.mem_image, uniformIntervalCodebook_def,
      Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      refine ⟨j.1, Finset.mem_range.mpr (hcard_eq ▸ j.2), ?_⟩
      exact (hc_val j).symm
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, hcard_eq.symm ▸ Finset.mem_range.mp hj⟩, Finset.mem_univ _, ?_⟩
      exact hc_val _
  · rintro rfl
    exact intervalIntegral_minSqDist_uniformIntervalCodebook hab hn

/-- **Proposition 2.3 (`08.02.2025.Overlap_mixed_distribution.tex:361-364`, unnormalized density
form)**: On $[a, b]$ with $a < b$ and constant Lebesgue density $t > 0$, the codebook
`uniformIntervalCodebook a b n` uniquely minimizes `distortionError` among all codebooks of size
$1 \le \mathrm{card}(\alpha) \le n$, with exact optimal distortion $(b - a)^3 t / (12 n^2)$. -/
theorem prop55_unnormalized {a b t : ℝ} (hab : a < b) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    let μ : Measure ℝ := ENNReal.ofReal t • volume.restrict (Icc a b)
    distortionError μ (uniformIntervalCodebook a b n) = (b - a) ^ 3 * t / (12 * (n : ℝ) ^ 2) ∧
      (∀ α : Finset ℝ, 1 ≤ α.card → α.card ≤ n →
        (b - a) ^ 3 * t / (12 * (n : ℝ) ^ 2) ≤ distortionError μ α) ∧
      (∀ α : Finset ℝ, 1 ≤ α.card → α.card ≤ n →
        (distortionError μ α = (b - a) ^ 3 * t / (12 * (n : ℝ) ^ 2) ↔
          α = uniformIntervalCodebook a b n)) := by
  intro μ
  have hval : distortionError μ (uniformIntervalCodebook a b n) =
      (b - a) ^ 3 * t / (12 * (n : ℝ) ^ 2) := by
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le,
      intervalIntegral_minSqDist_uniformIntervalCodebook hab hn]
    ring
  refine ⟨hval, ?_, ?_⟩
  · intro α h1 hle
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le]
    have hge := (intervalIntegral_minSqDist_ge_and_eq_iff hab hn h1 hle).1
    have hmul := mul_le_mul_of_nonneg_left hge ht.le
    linarith [show t * ((b - a) ^ 3 / (12 * (n : ℝ) ^ 2)) =
      (b - a) ^ 3 * t / (12 * (n : ℝ) ^ 2) by ring]
  · intro α h1 hle
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le]
    have heq_iff := (intervalIntegral_minSqDist_ge_and_eq_iff hab hn h1 hle).2
    rw [← heq_iff]
    constructor
    · intro h
      have h' : t * ∫ x in a..b, minSqDist α x =
          t * ((b - a) ^ 3 / (12 * (n : ℝ) ^ 2)) := by rw [h]; ring
      exact mul_left_cancel₀ ht.ne' h'
    · intro h
      rw [h]
      ring

/-- **Proposition 2.3 (`08.02.2025.Overlap_mixed_distribution.tex:361-364`, normalized conditional
probability form)**: For `TauCeti.Probability.uniformMeasure a b` ($a < b$),
`uniformIntervalCodebook a b n` is the unique optimal set of $n$-means, with exact $n$-th
quantization error $(b - a)^2 / (12 n^2)$ (which equals $(b - a)^3 t / (12 n^2)$ iff
$t = (b - a)^{-1}$). -/
theorem prop55_normalized {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    IsOptimalNMeans n (TauCeti.Probability.uniformMeasure a b)
        (uniformIntervalCodebook a b n) ∧
      quantizationError n (TauCeti.Probability.uniformMeasure a b) =
        (b - a) ^ 2 / (12 * (n : ℝ) ^ 2) ∧
      (∀ α : Finset ℝ, IsOptimalNMeans n (TauCeti.Probability.uniformMeasure a b) α →
        α = uniformIntervalCodebook a b n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_un := prop55_unnormalized hab (inv_pos.mpr hba) hn
  have hval :
      distortionError (TauCeti.Probability.uniformMeasure a b) (uniformIntervalCodebook a b n) =
        (b - a) ^ 2 / (12 * (n : ℝ) ^ 2) := by
    rw [uniformMeasure_eq_smul_Icc hab, h_un.1]
    field_simp [hba.ne']
  have hq : quantizationError n (TauCeti.Probability.uniformMeasure a b) =
      (b - a) ^ 2 / (12 * (n : ℝ) ^ 2) := by
    refine le_antisymm ?_ ?_
    · rw [← hval]
      exact quantizationError_le_distortionError
        (Finset.card_pos.mp (by rw [uniformIntervalCodebook_card hab hn]; exact hn))
        (uniformIntervalCodebook_card hab hn).le
    · refine ProbabilityTheory.le_quantizationError hn fun α hα hle ↦ ?_
      have h2 := h_un.2.1 α (Finset.one_le_card.mpr hα) hle
      have hnorm : (b - a) ^ 3 * (b - a)⁻¹ / (12 * (n : ℝ) ^ 2) =
          (b - a) ^ 2 / (12 * (n : ℝ) ^ 2) := by
        field_simp [hba.ne']
      rwa [uniformMeasure_eq_smul_Icc hab, ← hnorm]
  refine ⟨isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
    ⟨Finset.card_pos.mp (by rw [uniformIntervalCodebook_card hab hn]; exact hn),
      (uniformIntervalCodebook_card hab hn).le, hval.trans hq.symm⟩, hq, ?_⟩
  intro α hopt
  have heq : distortionError (TauCeti.Probability.uniformMeasure a b) α =
      (b - a) ^ 3 * (b - a)⁻¹ / (12 * (n : ℝ) ^ 2) := by
    rw [hopt.distortionError_eq_quantizationError, hq]
    field_simp [hba.ne']
  exact (h_un.2.2 α (Finset.one_le_card.mpr hopt.nonempty) hopt.card_le).mp
    (by simpa [uniformMeasure_eq_smul_Icc hab] using heq)

/-- Discrepancy witness for Proposition 2.3: for
`P = overlapUniformMeasure (1/2)` restricted conditionally to `[0, 1/2]`, where the unnormalized
density on `[0, 1/2]` is `t = 1/2`, the normalized conditional `1`-st quantization error is
`1 / 48` rather than `(1/2 - 0)^3 * (1/2) / 12 = 1 / 192`. -/
theorem prop55_normalized_counterexample :
    ((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)] =
        TauCeti.Probability.uniformMeasure 0 (1 / 2)) ∧
      quantizationError 1 ((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)]) = 1 / 48 ∧
      (1 / 2 - (0 : ℝ)) ^ 3 * (1 / 2) / (12 * (1 : ℝ) ^ 2) = 1 / 192 ∧
      quantizationError 1 ((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)]) ≠
        (1 / 2 - (0 : ℝ)) ^ 3 * (1 / 2) / (12 * (1 : ℝ) ^ 2) := by
  have hcond_eq : (overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)] =
      TauCeti.Probability.uniformMeasure 0 (1 / 2) := by
    have hP_Icc : overlapUniformMeasure (1 / 2) (Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
      rw [overlapUniformMeasure_def, withDensity_apply _ measurableSet_Icc]
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (overlapUniformDensity (1 / 2) x))
          (fun _ ↦ ENNReal.ofReal (1 / 2)) (Icc (0 : ℝ) (1 / 2)) := by
        intro x hx
        simp only [overlapUniformDensity_def, hx, ↓reduceIte]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    ext s hs
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, hP_Icc,
      uniformMeasure_eq_smul_Icc (by norm_num : (0 : ℝ) < 1 / 2),
      smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hP_inter : overlapUniformMeasure (1 / 2) (Icc (0 : ℝ) (1 / 2) ∩ s) =
        ENNReal.ofReal (1 / 2) * volume (s ∩ Icc (0 : ℝ) (1 / 2)) := by
      rw [overlapUniformMeasure_def, withDensity_apply _ (measurableSet_Icc.inter hs)]
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (overlapUniformDensity (1 / 2) x))
          (fun _ ↦ ENNReal.ofReal (1 / 2)) (Icc (0 : ℝ) (1 / 2) ∩ s) := by
        intro x hx
        simp only [overlapUniformDensity_def, hx.1, ↓reduceIte]
      rw [setLIntegral_congr_fun (measurableSet_Icc.inter hs) hcongr, setLIntegral_const,
        Set.inter_comm]
    rw [hP_inter, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    norm_num
  have hnorm := (prop55_normalized (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) le_rfl).2.1
  rw [← hcond_eq] at hnorm
  have h148 : quantizationError 1 ((overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)]) =
      1 / 48 := by
    rw [hnorm]
    norm_num
  refine ⟨hcond_eq, h148, by norm_num, ?_⟩
  rw [h148]
  norm_num

/-! ### Proposition 2.5: Endpoint-Constrained $(n+1)$-Means -/

/-- The endpoint-constrained $(n + 1)$-means codebook on $[a, b]$ containing the right endpoint $b$:
$a + \frac{(2j - 1)(b - a)}{2n + 1}$ for $1 \le j \le n$ together with $b$. -/
@[expose] noncomputable def rightEndpointUniformCodebook (a b : ℝ) (n : ℕ) : Finset ℝ :=
  insert b ((Finset.range n).image fun j : ℕ ↦
    a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1))

/-- Definitional equation for `rightEndpointUniformCodebook`. -/
theorem rightEndpointUniformCodebook_def (a b : ℝ) (n : ℕ) :
    rightEndpointUniformCodebook a b n =
      insert b ((Finset.range n).image fun j : ℕ ↦
        a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1)) :=
  rfl

/-- Right endpoint $b$ belongs to `rightEndpointUniformCodebook a b n`. -/
@[simp]
theorem mem_rightEndpointUniformCodebook_self (a b : ℝ) (n : ℕ) :
    b ∈ rightEndpointUniformCodebook a b n :=
  Finset.mem_insert_self _ _

/-- Parametric formula matching Proposition 2.5: setting
$a_1 = a + (b - a)/(2n + 1)$, the $n$ interior sites equal
$a + (2j - 1)(b - a_1)/(2n)$ for $1 \le j \le n$. -/
theorem rightEndpointUniformCodebook_eq_parametric {a b : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    let a₁ : ℝ := a + (b - a) / (2 * (n : ℝ) + 1)
    rightEndpointUniformCodebook a b n =
      insert b ((Finset.Icc 1 n).image fun j : ℕ ↦
        a + (2 * (j : ℝ) - 1) * (b - a₁) / (2 * (n : ℝ))) := by
  intro a₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext x
  simp only [rightEndpointUniformCodebook_def, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range, Finset.mem_Icc]
  refine or_congr_right ?_
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, ⟨Nat.succ_le_succ (Nat.zero_le _), hj⟩, ?_⟩
    simp only [a₁]
    push_cast
    field_simp [hn_pos.ne']
    ring
  · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    rw [hcast]
    simp only [a₁]
    field_simp [hn_pos.ne']
    ring

/-- Cardinality of `rightEndpointUniformCodebook a b n` for $a < b$. -/
theorem rightEndpointUniformCodebook_card {a b : ℝ} (hab : a < b) (n : ℕ) :
    (rightEndpointUniformCodebook a b n).card = n + 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb_not : b ∉ (Finset.range n).image fun j : ℕ ↦
      a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, h⟩
    have hj_lt : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hlt : (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) < b - a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [rightEndpointUniformCodebook_def, Finset.card_insert_of_notMem hb_not,
    Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro i j hij
  have hcast : (i : ℝ) = (j : ℝ) := by
    have h1 : (2 * (i : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) =
        (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by linarith
    have h2 : (2 * (i : ℝ) + 1) * (b - a) = (2 * (j : ℝ) + 1) * (b - a) :=
      (div_left_inj₀ (by positivity)).mp h1
    have h3 : 2 * (i : ℝ) + 1 = 2 * (j : ℝ) + 1 := mul_right_cancel₀ hba.ne' h2
    linarith
  exact Nat.cast_injective hcast

private lemma orderEmbOfFin_rightEndpointUniformCodebook {a b : ℝ} (hab : a < b) (n : ℕ) :
    (rightEndpointUniformCodebook a b n).orderEmbOfFin
        (rightEndpointUniformCodebook_card hab n) =
      OrderEmbedding.ofStrictMono
        (fun j : Fin (n + 1) ↦
          if j.1 < n then a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) else b)
        (by
          have hmono : StrictMono (fun j : Fin (n + 1) ↦
              if j.1 < n then a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) else b) := by
            intro i j hij
            dsimp only
            split_ifs with hi hj hj
            · have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
              have hlt : (2 * (i.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) <
                  (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by
                gcongr
              linarith
            · have hi_lt : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
              have hlt : (2 * (i.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) < b - a := by
                rw [div_lt_iff₀ (by positivity)]
                nlinarith
              linarith
            · exact absurd (Nat.lt_trans hij hj) hi
            · have h1 : n ≤ i.1 := not_lt.mp hi
              have h2 : j.1 ≤ n := Nat.le_of_lt_succ j.2
              exact absurd hij (not_lt.mpr (h2.trans h1))
          exact hmono) := by
  symm
  refine Finset.orderEmbOfFin_unique' (rightEndpointUniformCodebook_card hab n) fun j ↦ ?_
  rw [rightEndpointUniformCodebook_def, Finset.mem_insert, Finset.mem_image]
  dsimp only [OrderEmbedding.coe_ofStrictMono]
  split_ifs with hj
  · exact Or.inr ⟨j.1, Finset.mem_range.mpr hj, rfl⟩
  · exact Or.inl rfl

private lemma intervalIntegral_minSqDist_rightEndpoint {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∫ x in a..b, minSqDist (rightEndpointUniformCodebook a b n) x =
      (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
  let α := rightEndpointUniformCodebook a b n
  have hα_ne : α.Nonempty := ⟨b, mem_rightEndpointUniformCodebook_self a b n⟩
  rw [intervalIntegral_minSqDist_clamped hab.le hα_ne]
  have hcard : α.card = n + 1 := rightEndpointUniformCodebook_card hab n
  let e : Fin α.card ≃ Fin (n + 1) := finCongr hcard
  rw [← Equiv.sum_comp e.symm]
  have hemb := orderEmbOfFin_rightEndpointUniformCodebook hab n
  have hc_val : ∀ j : Fin (n + 1),
      (α.orderEmbOfFin rfl) (e.symm j) =
        if j.1 < n then a + (2 * (j.1 : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) else b := by
    intro j
    have h1 : (α.orderEmbOfFin rfl) (e.symm j) = (α.orderEmbOfFin hcard) j := by
      simp [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff, e]
    rw [h1, hemb]
    rfl
  have hcut_val : ∀ m ≤ n + 1,
      clampedCuts a b (α.orderEmbOfFin rfl) m =
        if m = n + 1 then b else a + 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [clampedCuts_zero]
    · by_cases hm_top : m = n + 1
      · simp only [hm_top, ↓reduceIte]
        exact clampedCuts_ge a b (α.orderEmbOfFin rfl) (by omega) (by omega)
      · simp only [hm_top, ↓reduceIte]
        have hm_le_n : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hm hm_top)
        have hm_lt_card : m < α.card := hcard.symm ▸ (Nat.lt_succ_of_le hm_le_n)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hm1_lt : m - 1 < n := by omega
        have hc_prev : (α.orderEmbOfFin rfl) ⟨m - 1, lt_trans (Nat.pred_lt hm0) hm_lt_card⟩ =
            a + (2 * ((m - 1 : ℕ) : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by
          have h := hc_val ⟨m - 1, Nat.lt_succ_of_lt hm1_lt⟩
          simpa [e, hm1_lt] using h
        have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]
        have hba : 0 < b - a := sub_pos.mpr hab
        have hmid_eq : ((α.orderEmbOfFin rfl) ⟨m - 1, lt_trans (Nat.pred_lt hm0) hm_lt_card⟩ +
            (α.orderEmbOfFin rfl) ⟨m, hm_lt_card⟩) / 2 =
            a + 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) := by
          have hcur := hc_val ⟨m, Nat.lt_succ_of_le hm_le_n⟩
          by_cases hmn : m < n
          · have hc_cur : (α.orderEmbOfFin rfl) ⟨m, hm_lt_card⟩ =
                a + (2 * (m : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by
              simpa [e, hmn] using hcur
            rw [hc_prev, hc_cur, hcast_m1]
            field_simp
            ring
          · have hmeq : m = n := le_antisymm hm_le_n (not_lt.mp hmn)
            have hc_cur : (α.orderEmbOfFin rfl) ⟨m, hm_lt_card⟩ = b := by
              simpa [e, hmeq] using hcur
            rw [hc_prev, hc_cur, hcast_m1, hmeq]
            field_simp
            ring
        have hm_Ioo : a + 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) ∈ Ioo a b := by
          have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
          have hm_le_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hm_le_n
          constructor
          · have hpos : 0 < 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) := by positivity
            linarith
          · have hlt : 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) < b - a := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            linarith
        rw [clampedCuts_eq_of_Ioo _ hm_pos hm_lt_card (hmid_eq ▸ hm_Ioo), hmid_eq]
  rw [Fin.sum_univ_castSucc]
  have hint_sum : ∑ j : Fin n,
      ∫ x in (clampedCuts a b (α.orderEmbOfFin rfl) (e.symm j.castSucc).1)..
          (clampedCuts a b (α.orderEmbOfFin rfl) ((e.symm j.castSucc).1 + 1)),
        (x - (α.orderEmbOfFin rfl) (e.symm j.castSucc)) ^ 2 =
      (n : ℝ) * ((2 * (b - a) / (2 * (n : ℝ) + 1)) ^ 3 / 12) := by
    have hterm : ∀ j : Fin n,
        ∫ x in (clampedCuts a b (α.orderEmbOfFin rfl) (e.symm j.castSucc).1)..
            (clampedCuts a b (α.orderEmbOfFin rfl) ((e.symm j.castSucc).1 + 1)),
          (x - (α.orderEmbOfFin rfl) (e.symm j.castSucc)) ^ 2 =
        (2 * (b - a) / (2 * (n : ℝ) + 1)) ^ 3 / 12 := by
      intro j
      have hj_val : (e.symm j.castSucc).1 = j.1 := by simp [e]
      have hj_top1 : j.1 ≠ n + 1 := by omega
      have hj_top2 : j.1 + 1 ≠ n + 1 := by omega
      rw [hj_val, hcut_val j.1 (by omega), hcut_val (j.1 + 1) (by omega), hc_val j.castSucc]
      simp only [hj_top1, hj_top2, Fin.val_castSucc, j.2, ↓reduceIte, intervalIntegral_sub_sq_eq]
      push_cast
      have hdiff : (a + 2 * ((j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1)) -
          (a + 2 * (j : ℝ) * (b - a) / (2 * (n : ℝ) + 1)) =
          2 * (b - a) / (2 * (n : ℝ) + 1) := by ring
      have hmid : a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) -
          (a + 2 * (j : ℝ) * (b - a) / (2 * (n : ℝ) + 1) +
            (a + 2 * ((j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1))) / 2 = 0 := by ring
      rw [hdiff, hmid]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hlast :
      ∫ x in (clampedCuts a b (α.orderEmbOfFin rfl) (e.symm (Fin.last n)).1)..
          (clampedCuts a b (α.orderEmbOfFin rfl) ((e.symm (Fin.last n)).1 + 1)),
        (x - (α.orderEmbOfFin rfl) (e.symm (Fin.last n))) ^ 2 =
      ((b - a) / (2 * (n : ℝ) + 1)) ^ 3 / 3 := by
    have hlast_val : (e.symm (Fin.last n)).1 = n := by simp [e]
    rw [hlast_val, hcut_val n (Nat.le_succ n), hcut_val (n + 1) le_rfl, hc_val (Fin.last n)]
    simp only [Nat.ne_of_lt (Nat.lt_succ_self n), Fin.val_last, lt_self_iff_false, ↓reduceIte,
      intervalIntegral_sub_sq_eq, div_pow]
    field_simp [hden]
    ring
  rw [hint_sum, hlast]
  simp only [div_pow]
  field_simp [hden]
  ring

private lemma intervalIntegral_minSqDist_endpoint_ge_and_eq_iff {a b : ℝ} (hab : a < b) (n : ℕ)
    {α : Finset ℝ} (hb : b ∈ α) (hαn : α.card ≤ n + 1) :
    (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) ≤ ∫ x in a..b, minSqDist α x ∧
      (∫ x in a..b, minSqDist α x = (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) ↔
        α = rightEndpointUniformCodebook a b n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let k := α.card
  let c := α.orderEmbOfFin (rfl : α.card = k)
  let y := clampedCuts a b c
  have hα_ne : α.Nonempty := ⟨b, hb⟩
  have hk1 : 1 ≤ k := Finset.one_le_card.mpr hα_ne
  have hb_range : b ∈ Set.range c := by simpa [c, Finset.range_orderEmbOfFin] using hb
  obtain ⟨r, hr⟩ := hb_range
  have hy_tail : ∀ m, r.1 + 1 ≤ m → y m = b := by
    intro m hm
    by_cases hmk : m < k
    · have hm0 : m ≠ 0 := by omega
      have hle_m1 : r.1 ≤ m - 1 := by omega
      have hcr1 : b ≤ c ⟨m - 1, lt_trans (Nat.pred_lt hm0) hmk⟩ := by
        rw [← hr]
        exact c.monotone (Fin.mk_le_mk.mpr hle_m1)
      have hcr2 : b < c ⟨m, hmk⟩ := by
        rw [← hr]
        exact c.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hm_ge : b ≤ (c ⟨m - 1, lt_trans (Nat.pred_lt hm0) hmk⟩ + c ⟨m, hmk⟩) / 2 := by
        linarith
      have hmk' : m < α.card := hmk
      simp only [y, clampedCuts, hm0, hmk', ↓reduceDIte]
      rw [min_eq_left hm_ge, max_eq_right hab.le]
    · exact clampedCuts_ge a b c (not_lt.mp hmk) hk1
  have hy_r1 : y (r.1 + 1) = b := hy_tail (r.1 + 1) le_rfl
  have hdecomp := intervalIntegral_minSqDist_clamped hab.le hα_ne
  let term : ℕ → ℝ := fun j ↦
    if hj : j < k then ∫ x in (y j)..(y (j + 1)), (x - c ⟨j, hj⟩) ^ 2 else 0
  have hsum_split : ∑ j : Fin k, ∫ x in (y j.1)..(y (j.1 + 1)), (x - c j) ^ 2 =
      ∑ j ∈ Finset.range r.1, term j + (b - y r.1) ^ 3 / 3 := by
    have h0 : ∑ j : Fin k, ∫ x in (y j.1)..(y (j.1 + 1)), (x - c j) ^ 2 =
        ∑ j : Fin k, term j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [term, j.2]
    rw [h0, Fin.sum_univ_eq_sum_range term,
      ← Finset.sum_range_add_sum_Ico term (Nat.succ_le_of_lt r.2)]
    have htail0 : ∑ j ∈ Finset.Ico (r.1 + 1) k, term j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ge := (Finset.mem_Ico.mp hj).1
      dsimp only [term]
      split_ifs with hjk
      · rw [hy_tail j hj_ge, hy_tail (j + 1) (hj_ge.trans (Nat.le_succ j)),
          intervalIntegral.integral_same]
      · rfl
    rw [htail0, add_zero, Finset.sum_range_succ]
    have hr_lt_k : r.1 < k := r.2
    have hr_term : term r.1 = (b - y r.1) ^ 3 / 3 := by
      simp only [term, hr_lt_k, ↓reduceDIte, hy_r1, hr, intervalIntegral_sub_sq_eq]
      ring
    rw [hr_term]
  let u : Fin n → ℝ := fun i ↦ if i.1 < r.1 then y (i.1 + 1) - y i.1 else 0
  let w : ℝ := b - y r.1
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := by
    intro i
    dsimp only [u]
    split_ifs with hi
    · exact sub_nonneg.mpr (clampedCuts_step_le hab.le c (lt_trans hi r.2))
    · exact le_rfl
  have hw_nn : 0 ≤ w := sub_nonneg.mpr (clampedCuts_mem_Icc hab.le c r.1).2
  have hr_le_n : r.1 ≤ n := by omega
  have hu_sum : ∑ i : Fin n, u i + w = b - a := by
    have h1 : ∑ i : Fin n, u i = ∑ j ∈ Finset.range r.1, (y (j + 1) - y j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < r.1 then y (j + 1) - y j else 0),
        ← Finset.sum_range_add_sum_Ico (fun j ↦ if j < r.1 then y (j + 1) - y j else 0) hr_le_n]
      have hzero : ∑ j ∈ Finset.Ico r.1 n, (if j < r.1 then y (j + 1) - y j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_range.mp hj]
    rw [h1, Finset.sum_range_sub y r.1]
    simp only [y, clampedCuts_zero, w]
    ring
  have hcube_sum : ∑ i : Fin n, u i ^ 3 =
      ∑ j ∈ Finset.range r.1, (y (j + 1) - y j) ^ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j < r.1 then y (j + 1) - y j else 0) ^ 3),
      ← Finset.sum_range_add_sum_Ico
        (fun j ↦ (if j < r.1 then y (j + 1) - y j else 0) ^ 3) hr_le_n]
    have hzero : ∑ j ∈ Finset.Ico r.1 n,
        (if j < r.1 then y (j + 1) - y j else 0) ^ 3 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  have hterm_ge : ∀ j ∈ Finset.range r.1, (y (j + 1) - y j) ^ 3 / 12 ≤ term j := by
    intro j hj
    have hjr : j < r.1 := Finset.mem_range.mp hj
    have hjk : j < k := lt_trans hjr r.2
    simp only [term, hjk, ↓reduceDIte]
    exact intervalIntegral_sub_sq_ge (clampedCuts_step_le hab.le c hjk) (c ⟨j, hjk⟩)
  have hsum_term_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.sum_div, ← hcube_sum] at hsum_term_ge
  have hjensen := sum_cube_endpoint_ge hu_nn hw_nn (sub_nonneg.mpr hab.le) hu_sum
  have hlower : (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) ≤ ∫ x in a..b, minSqDist α x := by
    have h1 : (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) =
        (4 * (b - a) ^ 3 / (2 * (n : ℝ) + 1) ^ 2) / 12 := by field_simp; ring
    have h2 : (b - y r.1) ^ 3 / 3 = 4 * w ^ 3 / 12 := by dsimp only [w]; ring
    linarith [hdecomp, hsum_split, hsum_term_ge, h1, h2,
      div_le_div_of_nonneg_right hjensen (by norm_num : (0 : ℝ) ≤ 12)]
  refine ⟨hlower, ?_⟩
  constructor
  · intro heq
    have hcube_eq : ∑ i : Fin n, u i ^ 3 + 4 * w ^ 3 =
        4 * (b - a) ^ 3 / (2 * (n : ℝ) + 1) ^ 2 := by
      have h1 : (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) =
          (4 * (b - a) ^ 3 / (2 * (n : ℝ) + 1) ^ 2) / 12 := by field_simp; ring
      have h2 : (b - y r.1) ^ 3 / 3 = 4 * w ^ 3 / 12 := by dsimp only [w]; ring
      linarith [hdecomp, hsum_split, hsum_term_ge, h1, h2, heq]
    obtain ⟨hu_const, hw_const⟩ :=
      (sum_cube_endpoint_eq_iff hu_nn hw_nn (sub_pos.mpr hab) hu_sum).mp hcube_eq
    have hr_eq : r.1 = n := by
      by_contra hne
      have hr_lt : r.1 < n := lt_of_le_of_ne hr_le_n hne
      have hu_r := hu_const ⟨r.1, hr_lt⟩
      have hu_r0 : u ⟨r.1, hr_lt⟩ = 0 := by simp [u]
      rw [hu_r0] at hu_r
      have hpos : 0 < 2 * (b - a) / (2 * (n : ℝ) + 1) := by positivity
      linarith
    have hcard_eq : α.card = n + 1 := by
      change k = n + 1
      omega
    have hstep : ∀ j < n, y (j + 1) - y j = 2 * (b - a) / (2 * (n : ℝ) + 1) := by
      intro j hj
      have h := hu_const ⟨j, hj⟩
      simpa [u, hr_eq, hj] using h
    have hy_val : ∀ m ≤ n, y m = a + 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) := by
      intro m
      induction m with
      | zero => intro _; simp [y, clampedCuts_zero]
      | succ m ih =>
          intro hm
          have hm' : m < n := Nat.lt_of_succ_le hm
          have ih' := ih hm'.le
          have hs := hstep m hm'
          push_cast
          linarith [show 2 * (m : ℝ) * (b - a) / (2 * (n : ℝ) + 1) +
            2 * (b - a) / (2 * (n : ℝ) + 1) =
            2 * ((m : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) by ring]
    have hterm_eq : ∀ j (hj : j < n),
        ∫ x in (y j)..(y (j + 1)), (x - c ⟨j, hcard_eq.symm ▸ Nat.lt_succ_of_lt hj⟩) ^ 2 =
          (y (j + 1) - y j) ^ 3 / 12 := by
      intro j hj
      have hsum_all_eq :
          ∑ i ∈ Finset.range r.1, (term i - (y (i + 1) - y i) ^ 3 / 12) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hcube_sum]
        have h1 : (b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2) =
            (4 * (b - a) ^ 3 / (2 * (n : ℝ) + 1) ^ 2) / 12 := by field_simp; ring
        have h2 : (b - y r.1) ^ 3 / 3 = 4 * w ^ 3 / 12 := by dsimp only [w]; ring
        linarith [hdecomp, hsum_split, hcube_eq, h1, h2, heq]
      have hnn : ∀ i ∈ Finset.range r.1, 0 ≤ term i - (y (i + 1) - y i) ^ 3 / 12 :=
        fun i hi ↦ sub_nonneg.mpr (hterm_ge i hi)
      have hj0 := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hsum_all_eq j
        (Finset.mem_range.mpr (hr_eq ▸ hj))
      have hjk : j < k := show j < α.card from hcard_eq.symm ▸ Nat.lt_succ_of_lt hj
      have hterm_j : term j = ∫ x in (y j)..(y (j + 1)), (x - c ⟨j, hjk⟩) ^ 2 := by
        simp [term, hjk]
      linarith
    have hc_val : ∀ j (hj : j < n),
        c ⟨j, hcard_eq.symm ▸ Nat.lt_succ_of_lt hj⟩ =
          a + (2 * (j : ℝ) + 1) * (b - a) / (2 * (n : ℝ) + 1) := by
      intro j hj
      have hpos_len : 0 < y (j + 1) - y j := by
        rw [hstep j hj]
        positivity
      have hmid := (intervalIntegral_sub_sq_eq_iff (sub_pos.mp hpos_len)
        (c ⟨j, hcard_eq.symm ▸ Nat.lt_succ_of_lt hj⟩)).mp (hterm_eq j hj)
      rw [hy_val j hj.le, hy_val (j + 1) (Nat.succ_le_of_lt hj)] at hmid
      push_cast at hmid
      rw [hmid]
      ring
    ext z
    rw [← Finset.image_orderEmbOfFin_univ α rfl, Finset.mem_image,
      rightEndpointUniformCodebook_def, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      by_cases hjn : j.1 < n
      · refine Or.inr ⟨j.1, Finset.mem_range.mpr hjn, ?_⟩
        exact (hc_val j.1 hjn).symm
      · have hjeq : j = r := Fin.ext (by omega)
        exact Or.inl (hjeq ▸ hr)
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨r, Finset.mem_univ _, hr⟩
      · have hjn : j < n := Finset.mem_range.mp hj
        refine ⟨⟨j, hcard_eq.symm ▸ Nat.lt_succ_of_lt hjn⟩, Finset.mem_univ _, ?_⟩
        exact hc_val j hjn
  · rintro rfl
    exact intervalIntegral_minSqDist_rightEndpoint hab n

/-- **Proposition 2.5 (`08.02.2025.Overlap_mixed_distribution.tex:381-391`, unnormalized density
form)**: On $[a, b]$ with $a < b$ and constant Lebesgue density $t > 0$, among all codebooks
$\alpha$ of size $1 \le \mathrm{card}(\alpha) \le n + 1$ containing the right endpoint $b$,
`rightEndpointUniformCodebook a b n` uniquely minimizes `distortionError`, with exact optimal
distortion $(b - a)^3 t / (3 (2n + 1)^2) = \frac{t}{12 n^2}(b - a_1)^3 + \frac{t}{3}(a_1 - a)^3$
where $a_1 = a + (b - a)/(2n + 1)$. -/
theorem prop56_unnormalized {a b t : ℝ} (hab : a < b) (ht : 0 < t) (n : ℕ) :
    let μ : Measure ℝ := ENNReal.ofReal t • volume.restrict (Icc a b)
    let a₁ : ℝ := a + (b - a) / (2 * (n : ℝ) + 1)
    distortionError μ (rightEndpointUniformCodebook a b n) =
        (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) ∧
      (1 ≤ n →
        (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) =
          t / (12 * (n : ℝ) ^ 2) * (b - a₁) ^ 3 + t / 3 * (a₁ - a) ^ 3) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) ≤ distortionError μ α) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (distortionError μ α = (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) ↔
          α = rightEndpointUniformCodebook a b n)) := by
  intro μ a₁
  have hval : distortionError μ (rightEndpointUniformCodebook a b n) =
      (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le,
      intervalIntegral_minSqDist_rightEndpoint hab n]
    ring
  refine ⟨hval, ?_, ?_, ?_⟩
  · intro hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [a₁]
    field_simp [hn_pos.ne']
    ring
  · intro α hb hle
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le]
    have hge := (intervalIntegral_minSqDist_endpoint_ge_and_eq_iff hab n hb hle).1
    have hmul := mul_le_mul_of_nonneg_left hge ht.le
    linarith [show t * ((b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2)) =
      (b - a) ^ 3 * t / (3 * (2 * (n : ℝ) + 1) ^ 2) by ring]
  · intro α hb hle
    rw [distortionError_smul_volume_restrict_Icc ht.le hab.le]
    have heq_iff := (intervalIntegral_minSqDist_endpoint_ge_and_eq_iff hab n hb hle).2
    rw [← heq_iff]
    constructor
    · intro h
      have h' : t * ∫ x in a..b, minSqDist α x =
          t * ((b - a) ^ 3 / (3 * (2 * (n : ℝ) + 1) ^ 2)) := by rw [h]; ring
      exact mul_left_cancel₀ ht.ne' h'
    · intro h
      rw [h]
      ring

/-- **Proposition 2.5 (`08.02.2025.Overlap_mixed_distribution.tex:381-391`, normalized conditional
probability form)**: For `TauCeti.Probability.uniformMeasure a b` ($a < b$), among all codebooks
$\alpha$ of size $1 \le \mathrm{card}(\alpha) \le n + 1$ containing $b$,
`rightEndpointUniformCodebook a b n` uniquely minimizes `distortionError`, with exact optimal
distortion $(b - a)^2 / (3 (2n + 1)^2)$. -/
theorem prop56_normalized {a b : ℝ} (hab : a < b) (n : ℕ) :
    distortionError (TauCeti.Probability.uniformMeasure a b) (rightEndpointUniformCodebook a b n) =
        (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ≤
          distortionError (TauCeti.Probability.uniformMeasure a b) α) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (distortionError (TauCeti.Probability.uniformMeasure a b) α =
          (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ↔
          α = rightEndpointUniformCodebook a b n)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_un := prop56_unnormalized hab (inv_pos.mpr hba) n
  have hnorm : (b - a) ^ 3 * (b - a)⁻¹ / (3 * (2 * (n : ℝ) + 1) ^ 2) =
      (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) := by
    field_simp [hba.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [uniformMeasure_eq_smul_Icc hab, h_un.1, hnorm]
  · intro α hb hle
    rw [uniformMeasure_eq_smul_Icc hab, ← hnorm]
    exact h_un.2.2.1 α hb hle
  · intro α hb hle
    rw [uniformMeasure_eq_smul_Icc hab, ← hnorm]
    exact h_un.2.2.2 α hb hle

/-- Conditioning any measure $P$ whose restriction to $[a, b]$ has constant Lebesgue density
$t > 0$ yields `TauCeti.Probability.uniformMeasure a b`. -/
theorem cond_eq_uniformMeasure_of_restrict_eq {P : Measure ℝ} {a b t : ℝ}
    (hab : a < b) (ht : 0 < t)
    (hP : P.restrict (Icc a b) = ENNReal.ofReal t • volume.restrict (Icc a b)) :
    P[|Icc a b] = TauCeti.Probability.uniformMeasure a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hP_Icc : P (Icc a b) = ENNReal.ofReal (t * (b - a)) := by
    have h1 : P (Icc a b) = (P.restrict (Icc a b)) Set.univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [h1, hP, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      Real.volume_Icc, ← ENNReal.ofReal_mul ht.le]
  ext s hs
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, hP_Icc,
    uniformMeasure_eq_smul_Icc hab, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hP_inter : P (Icc a b ∩ s) = ENNReal.ofReal t * volume (s ∩ Icc a b) := by
    have h1 : P (Icc a b ∩ s) = (P.restrict (Icc a b)) s := by
      rw [Measure.restrict_apply hs, Set.inter_comm]
    rw [h1, hP, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  rw [hP_inter, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (mul_pos ht hba),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos ht hba).le)]
  congr 2
  field_simp [ht.ne', hba.ne']

/-- **Proposition 2.3 (`08.02.2025.Overlap_mixed_distribution.tex:361-364`, conditional probability
form)**: For any measure $P$ having constant density $t > 0$ on $[a, b]$ ($a < b$),
`uniformIntervalCodebook a b n` is the unique optimal set of $n$-means for $P(\cdot|_{[a, b]})$,
with exact $n$-th quantization error $(b - a)^2 / (12 n^2)$. -/
theorem prop55_cond {P : Measure ℝ} {a b t : ℝ} (hab : a < b) (ht : 0 < t)
    (hP : P.restrict (Icc a b) = ENNReal.ofReal t • volume.restrict (Icc a b))
    {n : ℕ} (hn : 1 ≤ n) :
    IsOptimalNMeans n (P[|Icc a b]) (uniformIntervalCodebook a b n) ∧
      quantizationError n (P[|Icc a b]) = (b - a) ^ 2 / (12 * (n : ℝ) ^ 2) ∧
      (∀ α : Finset ℝ, IsOptimalNMeans n (P[|Icc a b]) α →
        α = uniformIntervalCodebook a b n) := by
  rw [cond_eq_uniformMeasure_of_restrict_eq hab ht hP]
  exact prop55_normalized hab hn

/-- **Proposition 2.5 (`08.02.2025.Overlap_mixed_distribution.tex:381-391`, conditional probability
form)**: For any measure $P$ having constant density $t > 0$ on $[a, b]$ ($a < b$), among all
codebooks $\alpha$ of size $\le n + 1$ containing $b$, `rightEndpointUniformCodebook a b n`
uniquely minimizes `distortionError (P[|Icc a b])`, with exact optimal distortion
$(b - a)^2 / (3 (2n + 1)^2)$. -/
theorem prop56_cond {P : Measure ℝ} {a b t : ℝ} (hab : a < b) (ht : 0 < t)
    (hP : P.restrict (Icc a b) = ENNReal.ofReal t • volume.restrict (Icc a b)) (n : ℕ) :
    distortionError (P[|Icc a b]) (rightEndpointUniformCodebook a b n) =
        (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ≤ distortionError (P[|Icc a b]) α) ∧
      (∀ α : Finset ℝ, b ∈ α → α.card ≤ n + 1 →
        (distortionError (P[|Icc a b]) α = (b - a) ^ 2 / (3 * (2 * (n : ℝ) + 1) ^ 2) ↔
          α = rightEndpointUniformCodebook a b n)) := by
  rw [cond_eq_uniformMeasure_of_restrict_eq hab ht hP]
  exact prop56_normalized hab n

end Papers.arxiv_2207_14152

