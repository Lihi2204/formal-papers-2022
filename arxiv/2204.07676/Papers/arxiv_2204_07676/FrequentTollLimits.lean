module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentBuckets
public import Papers.arxiv_2204_07676.FrequentMeans
public import Papers.arxiv_2204_07676.FrequentPartition
public import Papers.arxiv_2204_07676.FrequentRecurrence
public import Papers.arxiv_2204_07676.FrequentTransitions
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Tactic.Linarith

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Toll Coefficient Expansions and Main Asymptotic Terms

Formalizes the complete inverse-power asymptotic expansions and exact
leading-order contributions of all toll sequences in Lemma 9 for patterns
`(c-i)` and `(c-ii)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.yLim`, `Papers.arxiv_2204_07676.xLim`,
  `Papers.arxiv_2204_07676.tLim`, `Papers.arxiv_2204_07676.hom2Poly4`,
  `Papers.arxiv_2204_07676.linPartQuad`, `Papers.arxiv_2204_07676.tollLim0`,
  `Papers.arxiv_2204_07676.tollLim1`, `Papers.arxiv_2204_07676.tildeC`.
* `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_tollC`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_tollC1`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_tollC2`.
* `Papers.arxiv_2204_07676.asymptoticSim_tollC_sum`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(`Lemma 9`, , , and `(c-ii)` analog ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset FreqPart
open scoped BigOperators Topology

/-! ### 1. Asymptotic Mean Limits and Homogeneous/Linear Polynomial Extractors -/

/-- Limiting linear slope `lim E[Y_n] / n` (`4 / 735` for `(c-i)`, `1 / 735` for `(c-ii)`). -/
noncomputable def yLim : CMode → ℝ
  | .c1 => 4 / 735
  | .c2 => 1 / 735

@[simp] theorem yLim_c1 : yLim .c1 = 4 / 735 := by unfold yLim; rfl
@[simp] theorem yLim_c2 : yLim .c2 = 1 / 735 := by unfold yLim; rfl

/-- Limiting linear slope `lim E[X_n] / n` (`4 / 77` for `(c-i)`, `2 / 77` for `(c-ii)`). -/
noncomputable def xLim : CMode → ℝ
  | .c1 => 4 / 77
  | .c2 => 2 / 77

@[simp] theorem xLim_c1 : xLim .c1 = 4 / 77 := by unfold xLim; rfl
@[simp] theorem xLim_c2 : xLim .c2 = 2 / 77 := by unfold xLim; rfl

/-- Limiting linear slope `lim E[T_n] / n = 1 / 7`. -/
noncomputable def tLim : ℝ := 1 / 7

@[simp] theorem tLim_def : tLim = 1 / 7 := by unfold tLim; rfl

private lemma exists_hasCompleteAsymptoticExpansion_meanY_div (mode : CMode) :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanY mode n / (n : ℝ)) lam ∧
      lam 0 = yLim mode := by
  cases mode
  · simpa only [meanY_c1, yLim_c1] using exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div
  · simpa only [meanY_c2, yLim_c2] using exists_hasCompleteAsymptoticExpansion_meanOverlapC2_div

private lemma exists_hasCompleteAsymptoticExpansion_meanX_div (mode : CMode) :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanX mode n / (n : ℝ)) lam ∧
      lam 0 = xLim mode := by
  cases mode
  · simpa only [meanX_c1, xLim_c1] using exists_hasCompleteAsymptoticExpansion_meanC1_div
  · simpa only [meanX_c2, xLim_c2] using exists_hasCompleteAsymptoticExpansion_meanC2_div

private lemma exists_hasCompleteAsymptoticExpansion_meanY_diff (mode : CMode) :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanY mode n - meanY mode (n + 1)) lam ∧
      lam 0 = -yLim mode := by
  cases mode
  · simpa only [meanY_c1, yLim_c1, neg_div] using
      exists_hasCompleteAsymptoticExpansion_meanOverlapC1_diff
  · simpa only [meanY_c2, yLim_c2, neg_div] using
      exists_hasCompleteAsymptoticExpansion_meanOverlapC2_diff

private lemma exists_hasCompleteAsymptoticExpansion_meanX_diff (mode : CMode) :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanX mode n - meanX mode (n + 1)) lam ∧
      lam 0 = -xLim mode := by
  cases mode
  · simpa only [meanX_c1, xLim_c1, neg_div] using exists_hasCompleteAsymptoticExpansion_meanC1_diff
  · simpa only [meanX_c2, xLim_c2, neg_div] using exists_hasCompleteAsymptoticExpansion_meanC2_diff

/-- Degree-`2` homogeneous part of a `Poly4` evaluated at `(y, x, t, 1)`. -/
def hom2Poly4 (p : Poly4) (y x t : ℝ) : ℝ :=
  (p.x00 : ℝ) * y ^ 2 + (p.x01 : ℝ) * y * x + (p.x02 : ℝ) * y * t + (p.x03 : ℝ) * y +
    (p.x11 : ℝ) * x ^ 2 + (p.x12 : ℝ) * x * t + (p.x13 : ℝ) * x +
    (p.x22 : ℝ) * t ^ 2 + (p.x23 : ℝ) * t + (p.x33 : ℝ)

theorem hom2Poly4_def (p : Poly4) (y x t : ℝ) :
    hom2Poly4 p y x t =
      (p.x00 : ℝ) * y ^ 2 + (p.x01 : ℝ) * y * x + (p.x02 : ℝ) * y * t + (p.x03 : ℝ) * y +
        (p.x11 : ℝ) * x ^ 2 + (p.x12 : ℝ) * x * t + (p.x13 : ℝ) * x +
        (p.x22 : ℝ) * t ^ 2 + (p.x23 : ℝ) * t + (p.x33 : ℝ) := by rfl

/-- Leading `O(n)` coefficient of `quadField m (shiftPoly4R p y0 x0 t0 n)` for `m ∈ {1, 2, 3}`
(and `0` otherwise). -/
def linPartQuad (m : Fin 10) (p : Poly4) (y x t : ℝ) : ℝ :=
  match m with
  | 1 => 2 * (p.x00 : ℝ) * y + (p.x01 : ℝ) * x + (p.x02 : ℝ) * t + (p.x03 : ℝ)
  | 2 => (p.x01 : ℝ) * y + 2 * (p.x11 : ℝ) * x + (p.x12 : ℝ) * t + (p.x13 : ℝ)
  | 3 => (p.x02 : ℝ) * y + (p.x12 : ℝ) * x + 2 * (p.x22 : ℝ) * t + (p.x23 : ℝ)
  | _ => 0

@[simp] theorem linPartQuad_apply (m : Fin 10) (p : Poly4) (y x t : ℝ) :
    linPartQuad m p y x t = match m with
      | 1 => 2 * (p.x00 : ℝ) * y + (p.x01 : ℝ) * x + (p.x02 : ℝ) * t + (p.x03 : ℝ)
      | 2 => (p.x01 : ℝ) * y + 2 * (p.x11 : ℝ) * x + (p.x12 : ℝ) * t + (p.x13 : ℝ)
      | 3 => (p.x02 : ℝ) * y + (p.x12 : ℝ) * x + 2 * (p.x22 : ℝ) * t + (p.x23 : ℝ)
      | _ => 0 := by rfl

private lemma fin10_cases (m : Fin 10) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
  fin_cases m <;> simp

private lemma monPow_sum_le_two (m : Fin 10) :
    (monPow m).1 + (monPow m).2.1 + (monPow m).2.2 ≤ 2 := by
  rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [monPow_apply]

private lemma exists_hasCompleteAsymptoticExpansion_const_div_sq (c : ℝ) :
    ∃ lam : ℕ → ℝ, HasCompleteAsymptoticExpansion (fun n : ℕ ↦ c / (n : ℝ) ^ 2) lam ∧
      lam 0 = 0 ∧ lam 1 = 0 := by
  refine ⟨_, ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul c).congr_eventually
    (Eventually.of_forall fun n ↦ by dsimp only; ring), by simp, by simp⟩

private lemma hasCompleteAsymptoticExpansion_lin_div_sq {g lg : ℕ → ℝ} (c0 : ℝ)
    (hg : HasCompleteAsymptoticExpansion g lg) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n : ℕ ↦ c0 / (n : ℝ) ^ 2 + g n / (n : ℝ)) lam ∧
        lam 0 = 0 ∧ lam 1 = lg 0 := by
  have h1 := ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul c0).add
    (hg.mul (hasCompleteAsymptoticExpansion_inv_pow 1))
  refine ⟨_, h1.congr_eventually (Eventually.of_forall fun n ↦ by
    dsimp only; rw [pow_one]; ring), ?_, ?_⟩
  · simp
  · simp [Finset.sum_range_succ, Finset.range_one]

/-- Complete inverse-power asymptotic expansion of `quadField m (shiftPoly4R p y0 x0 t0 n) / n^2`
with explicit `lam 0` and `(m ≠ 0 → lam 1 = ...)`. -/
theorem exists_hasCompleteAsymptoticExpansion_quadField_div_sq (mode : CMode) (m : Fin 10)
    (p : Poly4) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion
        (fun n ↦ quadField m (shiftPoly4R p (meanY mode n) (meanX mode n) (tridentMean n) n) /
          (n : ℝ) ^ 2) lam ∧
      lam 0 = (if m = 0 then hom2Poly4 p (yLim mode) (xLim mode) tLim else 0) ∧
      (m ≠ 0 → lam 1 = linPartQuad m p (yLim mode) (xLim mode) tLim) := by
  obtain ⟨ly, hly, hly0⟩ := exists_hasCompleteAsymptoticExpansion_meanY_div mode
  obtain ⟨lx, hlx, hlx0⟩ := exists_hasCompleteAsymptoticExpansion_meanX_div mode
  obtain ⟨lt, hlt, hlt0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  have hyy := (hly.mul hly).const_mul (p.x00 : ℝ)
  have hyx := (hly.mul hlx).const_mul (p.x01 : ℝ)
  have hyt := (hly.mul hlt).const_mul (p.x02 : ℝ)
  have hy1 := hly.const_mul (p.x03 : ℝ)
  have hxx := (hlx.mul hlx).const_mul (p.x11 : ℝ)
  have hxt := (hlx.mul hlt).const_mul (p.x12 : ℝ)
  have hx1 := hlx.const_mul (p.x13 : ℝ)
  have htt := (hlt.mul hlt).const_mul (p.x22 : ℝ)
  have ht1 := hlt.const_mul (p.x23 : ℝ)
  have hc33 := hasCompleteAsymptoticExpansion_const (p.x33 : ℝ)
  rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlin := (((((hly.const_mul (p.x0 : ℝ)).add (hlx.const_mul (p.x1 : ℝ))).add
        (hlt.const_mul (p.x2 : ℝ))).add (hasCompleteAsymptoticExpansion_const (p.x3 : ℝ))).mul
        (hasCompleteAsymptoticExpansion_inv_pow 1))
    have hq2 := (((((((((hyy.add hyx).add hyt).add hy1).add hxx).add hxt).add hx1).add
        htt).add ht1).add hc33)
    have hconst := ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul (p.c : ℝ))
    refine ⟨_, ((hconst.add hlin).add hq2).congr_eventually ?_, ?_, fun hm ↦ absurd rfl hm⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [quadField_shiftPoly4R_0, evalPoly4R_def]; simp only [pow_one]; field_simp [hn0]; ring
    · simp [hly0, hlx0, hlt0, hom2Poly4_def, tLim_def]; ring
  · have hg := (((hly.const_mul (2 * (p.x00 : ℝ))).add (hlx.const_mul (p.x01 : ℝ))).add
        (hlt.const_mul (p.x02 : ℝ))).add (hasCompleteAsymptoticExpansion_const (p.x03 : ℝ))
    obtain ⟨lam, hlam, h0, h1⟩ := hasCompleteAsymptoticExpansion_lin_div_sq (p.x0 : ℝ) hg
    refine ⟨lam, hlam.congr_eventually ?_, by simp [h0], fun _ ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [quadField_shiftPoly4R_1]; field_simp [hn0]; ring
    · rw [h1]; simp only [hly0, hlx0, hlt0, linPartQuad_apply, tLim_def, ite_true]
  · have hg := (((hly.const_mul (p.x01 : ℝ)).add (hlx.const_mul (2 * (p.x11 : ℝ)))).add
        (hlt.const_mul (p.x12 : ℝ))).add (hasCompleteAsymptoticExpansion_const (p.x13 : ℝ))
    obtain ⟨lam, hlam, h0, h1⟩ := hasCompleteAsymptoticExpansion_lin_div_sq (p.x1 : ℝ) hg
    refine ⟨lam, hlam.congr_eventually ?_, by simp [h0], fun _ ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [quadField_shiftPoly4R_2]; field_simp [hn0]; ring
    · rw [h1]; simp only [hly0, hlx0, hlt0, linPartQuad_apply, tLim_def, ite_true]
  · have hg := (((hly.const_mul (p.x02 : ℝ)).add (hlx.const_mul (p.x12 : ℝ))).add
        (hlt.const_mul (2 * (p.x22 : ℝ)))).add (hasCompleteAsymptoticExpansion_const (p.x23 : ℝ))
    obtain ⟨lam, hlam, h0, h1⟩ := hasCompleteAsymptoticExpansion_lin_div_sq (p.x2 : ℝ) hg
    refine ⟨lam, hlam.congr_eventually ?_, by simp [h0], fun _ ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [quadField_shiftPoly4R_3]; field_simp [hn0]; ring
    · rw [h1]; simp only [hly0, hlx0, hlt0, linPartQuad_apply, tLim_def, ite_true]
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x00 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_4]), by simp [h0], fun _ ↦ by simp [h1]⟩
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x01 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_5]), by simp [h0], fun _ ↦ by simp [h1]⟩
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x02 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_6]), by simp [h0], fun _ ↦ by simp [h1]⟩
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x11 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_7]), by simp [h0], fun _ ↦ by simp [h1]⟩
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x12 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_8]), by simp [h0], fun _ ↦ by simp [h1]⟩
  · obtain ⟨lam, hlam, h0, h1⟩ := exists_hasCompleteAsymptoticExpansion_const_div_sq (p.x22 : ℝ)
    exact ⟨lam, hlam.congr_eventually (Eventually.of_forall fun n ↦ by
      dsimp only; rw [quadField_shiftPoly4R_9]), by simp [h0], fun _ ↦ by simp [h1]⟩

/-! ### 2. Complete Asymptotic Expansion of Toll Sequences -/

private noncomputable def wSumScaled (mode : CMode) (m : Fin 10) (e1 e2 e3 n : ℕ) : ℝ :=
  (keys28ABC.map fun k ↦
    quadField m (shiftPoly4R (substYXT (stepPolySpec (qualCount mode) k))
      (meanY mode n) (meanX mode n) (tridentMean n) n) *
      (meanY mode n - meanY mode (n + 1) + ((deltaYXT k).1 : ℝ)) ^ e1 *
      (meanX mode n - meanX mode (n + 1) + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
      (tridentMean n - tridentMean (n + 1) + ((deltaYXT k).2.2 : ℝ)) ^ e3).sum /
    (n : ℝ) ^ 2

private lemma tollC_eq_sum_wSumScaled (mode : CMode) (r s t r' s' t' n : ℕ) :
    tollC mode r s t r' s' t' n =
      ∑ m : Fin 10,
        if (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
            r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t then
          (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s' - (monPow m).2.1) : ℝ) *
            (t.choose (t' - (monPow m).2.2) : ℝ) *
            wSumScaled mode m (r - (r' - (monPow m).1)) (s - (s' - (monPow m).2.1))
              (t - (t' - (monPow m).2.2)) n
        else 0 := by
  rw [tollC_def, tollCoeffGen_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  split_ifs with h
  · dsimp only [wSumScaled]; ring
  · rfl

private lemma wSumScaled_eq_sum (mode : CMode) (m : Fin 10) (e1 e2 e3 n : ℕ) :
    wSumScaled mode m e1 e2 e3 n =
      ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1), ∑ i3 ∈ Finset.range (e3 + 1),
        (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
          ((meanY mode n - meanY mode (n + 1)) ^ (e1 - i1) *
            (meanX mode n - meanX mode (n + 1)) ^ (e2 - i2) *
            (tridentMean n - tridentMean (n + 1)) ^ (e3 - i3) *
            (quadField m (shiftPoly4R (wPoly (qualCount mode) i1 i2 i3)
              (meanY mode n) (meanX mode n) (tridentMean n) n) / (n : ℝ) ^ 2)) := by
  dsimp only [wSumScaled]
  rw [wSum_of_le2, Finset.sum_div]
  refine Finset.sum_congr rfl fun i1 _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i2 _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i3 _ ↦ ?_
  dsimp only; ring

/-- Weighted `n^0` sum over binomial shifts for `(e1, e2, e3)`. -/
noncomputable def w0Coeff (mode : CMode) (e1 e2 e3 : ℕ) : ℝ :=
  ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1), ∑ i3 ∈ Finset.range (e3 + 1),
    (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
      (-yLim mode) ^ (e1 - i1) * (-xLim mode) ^ (e2 - i2) * (-tLim) ^ (e3 - i3) *
      hom2Poly4 (wPoly (qualCount mode) i1 i2 i3) (yLim mode) (xLim mode) tLim

/-- Weighted `1/n` sum over binomial shifts for `(m, e1, e2, e3)`. -/
noncomputable def w1Coeff (mode : CMode) (m : Fin 10) (e1 e2 e3 : ℕ) : ℝ :=
  ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1), ∑ i3 ∈ Finset.range (e3 + 1),
    (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
      (-yLim mode) ^ (e1 - i1) * (-xLim mode) ^ (e2 - i2) * (-tLim) ^ (e3 - i3) *
      linPartQuad m (wPoly (qualCount mode) i1 i2 i3) (yLim mode) (xLim mode) tLim

/-- Leading `n^0` limit `λ_{r',s',t',0}` of `tollC`. -/
noncomputable def tollLim0 (mode : CMode) (r s t r' s' t' : ℕ) : ℝ :=
  if r' ≤ r ∧ s' ≤ s ∧ t' ≤ t then
    (r.choose r' : ℝ) * (s.choose s' : ℝ) * (t.choose t' : ℝ) *
      w0Coeff mode (r - r') (s - s') (t - t')
  else 0

/-- Leading `1/n` coefficient `λ_{r',s',t',1}` of `tollC` whenever `(r', s', t')` does not
dominate `(r, s, t)` coordinatewise (`¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t)`). -/
noncomputable def tollLim1 (mode : CMode) (r s t r' s' t' : ℕ) : ℝ :=
  ∑ m : Fin 10,
    let a := (monPow m).1; let b := (monPow m).2.1; let c := (monPow m).2.2
    if m ≠ 0 ∧ a ≤ r' ∧ b ≤ s' ∧ c ≤ t' ∧ r' - a ≤ r ∧ s' - b ≤ s ∧ t' - c ≤ t then
      (r.choose (r' - a) : ℝ) * (s.choose (s' - b) : ℝ) * (t.choose (t' - c) : ℝ) *
        w1Coeff mode m (r - (r' - a)) (s - (s' - b)) (t - (t' - c))
    else 0

private lemma exists_hasCompleteAsymptoticExpansion_wSumScaled (mode : CMode) (m : Fin 10)
    (e1 e2 e3 : ℕ) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦ wSumScaled mode m e1 e2 e3 n) lam ∧
      lam 0 = (if m = 0 then w0Coeff mode e1 e2 e3 else 0) ∧
      (m ≠ 0 → lam 1 = w1Coeff mode m e1 e2 e3) := by
  obtain ⟨ldy, hldy, hldy0⟩ := exists_hasCompleteAsymptoticExpansion_meanY_diff mode
  obtain ⟨ldx, hldx, hldx0⟩ := exists_hasCompleteAsymptoticExpansion_meanX_diff mode
  obtain ⟨ldt, hldt, hldt0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_diff
  have hterm (i1 i2 i3 : ℕ) : ∃ l : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦
        (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
          ((meanY mode n - meanY mode (n + 1)) ^ (e1 - i1) *
            (meanX mode n - meanX mode (n + 1)) ^ (e2 - i2) *
            (tridentMean n - tridentMean (n + 1)) ^ (e3 - i3) *
            (quadField m (shiftPoly4R (wPoly (qualCount mode) i1 i2 i3)
              (meanY mode n) (meanX mode n) (tridentMean n) n) / (n : ℝ) ^ 2))) l ∧
      l 0 = (if m = 0 then
        (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
          (-yLim mode) ^ (e1 - i1) * (-xLim mode) ^ (e2 - i2) * (-tLim) ^ (e3 - i3) *
          hom2Poly4 (wPoly (qualCount mode) i1 i2 i3) (yLim mode) (xLim mode) tLim else 0) ∧
      (m ≠ 0 → l 1 =
        (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
          (-yLim mode) ^ (e1 - i1) * (-xLim mode) ^ (e2 - i2) * (-tLim) ^ (e3 - i3) *
          linPartQuad m (wPoly (qualCount mode) i1 i2 i3) (yLim mode) (xLim mode) tLim) := by
    obtain ⟨p1, hp1, hp1_0⟩ := hldy.pow (e1 - i1)
    obtain ⟨p2, hp2, hp2_0⟩ := hldx.pow (e2 - i2)
    obtain ⟨p3, hp3, hp3_0⟩ := hldt.pow (e3 - i3)
    obtain ⟨lq, hlq, hlq0, hlq1⟩ :=
      exists_hasCompleteAsymptoticExpansion_quadField_div_sq
        mode m (wPoly (qualCount mode) i1 i2 i3)
    let c := (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ)
    refine ⟨_, (((hp1.mul hp2).mul hp3).mul hlq).const_mul c, ?_, fun hm ↦ ?_⟩
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_self, hp1_0, hp2_0, hp3_0, hldy0, hldx0, hldt0, hlq0, tLim_def]
      split_ifs
      · simp only [c]; ring
      · simp only [mul_zero]
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        show (1 : ℕ) - 1 = 0 by rfl, hlq0, hm, ↓reduceIte, hlq1 hm]
      simp only [hp1_0, hp2_0, hp3_0, hldy0, hldx0, hldt0, tLim_def, c]
      ring
  choose l hl hl0 hl1 using hterm
  refine ⟨fun ℓ ↦ ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1),
    ∑ i3 ∈ Finset.range (e3 + 1), l i1 i2 i3 ℓ, ?_, ?_, fun hm ↦ ?_⟩
  · refine (HasCompleteAsymptoticExpansion.finset_sum _ fun i1 _ ↦
      HasCompleteAsymptoticExpansion.finset_sum _ fun i2 _ ↦
      HasCompleteAsymptoticExpansion.finset_sum _ fun i3 _ ↦ hl i1 i2 i3).congr_eventually
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [wSumScaled_eq_sum]
  · simp_rw [hl0]
    split_ifs <;> simp [w0Coeff, Finset.sum_const_zero]
  · simp_rw [hl1 _ _ _ hm]; rfl

/-- **Complete asymptotic expansion of all toll coefficients (`Lemma 9`, )**:
for every `mode` and indices `r, s, t, r', s', t'`, `tollC` admits a complete inverse-power
asymptotic expansion with leading coefficient `tollLim0` and `1/n` coefficient `tollLim1` whenever
`(r', s', t')` does not lie in the coordinatewise lower box of `(r, s, t)`. -/
theorem exists_hasCompleteAsymptoticExpansion_tollC (mode : CMode) (r s t r' s' t' : ℕ) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦ tollC mode r s t r' s' t' n) lam ∧
      lam 0 = tollLim0 mode r s t r' s' t' ∧
      (¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) → lam 1 = tollLim1 mode r s t r' s' t') := by
  have hm_term (m : Fin 10) : ∃ lm : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦
        if (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
            r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t then
          (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s' - (monPow m).2.1) : ℝ) *
            (t.choose (t' - (monPow m).2.2) : ℝ) *
            wSumScaled mode m (r - (r' - (monPow m).1)) (s - (s' - (monPow m).2.1))
              (t - (t' - (monPow m).2.2)) n
        else 0) lm ∧
      lm 0 = (if m = 0 ∧ r' ≤ r ∧ s' ≤ s ∧ t' ≤ t then tollLim0 mode r s t r' s' t' else 0) ∧
      (¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) → lm 1 =
        if m ≠ 0 ∧ (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
            r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t then
          (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s' - (monPow m).2.1) : ℝ) *
            (t.choose (t' - (monPow m).2.2) : ℝ) *
            w1Coeff mode m (r - (r' - (monPow m).1)) (s - (s' - (monPow m).2.1))
              (t - (t' - (monPow m).2.2))
        else 0) := by
    by_cases hc : (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
        r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t
    · obtain ⟨lw, hlw, hlw0, hlw1⟩ := exists_hasCompleteAsymptoticExpansion_wSumScaled mode m
        (r - (r' - (monPow m).1)) (s - (s' - (monPow m).2.1)) (t - (t' - (monPow m).2.2))
      let cf := (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s' - (monPow m).2.1) : ℝ) *
        (t.choose (t' - (monPow m).2.2) : ℝ)
      refine ⟨fun ℓ ↦ cf * lw ℓ, (hlw.const_mul cf).congr_eventually
        (Eventually.of_forall fun _ ↦ by dsimp only; split_ifs; rfl), ?_, fun hnot ↦ ?_⟩
      · by_cases hm0 : m = 0
        · subst hm0
          have h0 : r' ≤ r ∧ s' ≤ s ∧ t' ≤ t := by
            simp only [monPow_apply, Nat.zero_le, Nat.sub_zero, true_and] at hc; exact hc
          simp only [true_and, h0, ↓reduceIte, tollLim0, hlw0, monPow_apply, Nat.sub_zero, cf]
        · simp only [hm0, false_and, ↓reduceIte, hlw0, mul_zero]
      · by_cases hm0 : m = 0
        · subst hm0
          have h0 : r' ≤ r ∧ s' ≤ s ∧ t' ≤ t := by
            simp only [monPow_apply, Nat.zero_le, Nat.sub_zero, true_and] at hc; exact hc
          exact absurd h0 hnot
        · simp only [hm0, ne_eq, not_false_eq_true, hc, and_self, ↓reduceIte, hlw1 hm0]; rfl
    · refine ⟨fun ℓ ↦ if ℓ = 0 then 0 else 0,
        (hasCompleteAsymptoticExpansion_const 0).congr_eventually
          (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]),
        ?_, fun _ ↦ ?_⟩
      · dsimp only; simp only [↓reduceIte]; split_ifs with h
        · exfalso; apply hc; obtain ⟨rfl, hr, hs, ht⟩ := h
          simp only [monPow_apply]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hr, hs, ht⟩
        · rfl
      · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]; split_ifs with h
        · exact absurd h.2 hc
        · rfl
  choose lm hlm hlm0 hlm1 using hm_term
  refine ⟨fun ℓ ↦ ∑ m : Fin 10, lm m ℓ, ?_, ?_, fun hnot ↦ ?_⟩
  · refine (HasCompleteAsymptoticExpansion.finset_sum Finset.univ fun m _ ↦ hlm m).congr_eventually
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [← tollC_eq_sum_wSumScaled]
  · simp_rw [hlm0]
    by_cases h0 : r' ≤ r ∧ s' ≤ s ∧ t' ≤ t
    · rw [Finset.sum_eq_single 0]
      · simp [h0]
      · intro b _ hb; simp [hb]
      · simp
    · simp [h0, tollLim0]
  · simp_rw [hlm1 _ hnot]; rfl

theorem exists_hasCompleteAsymptoticExpansion_tollC1 (r s t r' s' t' : ℕ) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦ tollC1 r s t r' s' t' n) lam ∧
      lam 0 = tollLim0 .c1 r s t r' s' t' ∧
      (¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) → lam 1 = tollLim1 .c1 r s t r' s' t') := by
  simpa only [tollC1_def] using exists_hasCompleteAsymptoticExpansion_tollC .c1 r s t r' s' t'

theorem exists_hasCompleteAsymptoticExpansion_tollC2 (r s t r' s' t' : ℕ) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n ↦ tollC2 r s t r' s' t' n) lam ∧
      lam 0 = tollLim0 .c2 r s t r' s' t' ∧
      (¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) → lam 1 = tollLim1 .c2 r s t r' s' t') := by
  simpa only [tollC2_def] using exists_hasCompleteAsymptoticExpansion_tollC .c2 r s t r' s' t'

/-! ### 3. Explicit Evaluation of `w0Coeff` and `w1Coeff` -/

private lemma qualCount_c1_int : (qualCount .c1 : ℤ) = 2 := by rw [qualCount_def]; rfl
private lemma qualCount_c2_int : (qualCount .c2 : ℤ) = 1 := by rw [qualCount_def]; rfl

private lemma w0Coeff_c1_100 : w0Coeff .c1 1 0 0 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_100, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_010 : w0Coeff .c1 0 1 0 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_010, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_001 : w0Coeff .c1 0 0 1 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_001, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_200 : w0Coeff .c1 2 0 0 = 80092 / 540225 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c1_int, wPoly_2_000, wPoly_2_100, wPoly_2_200, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_020 : w0Coeff .c1 0 2 0 = 21916 / 29645 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c1_int, wPoly_2_000, wPoly_2_010, wPoly_2_020, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_002 : w0Coeff .c1 0 0 2 = 24 / 49 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c1_int, wPoly_2_000, wPoly_2_001, wPoly_2_002, hom2Poly4_def,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_110 : w0Coeff .c1 1 1 0 = 712 / 3773 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_100, wPoly_2_010, wPoly_2_110,
    hom2Poly4_def, yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_101 : w0Coeff .c1 1 0 1 = -32 / 343 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_100, wPoly_2_001, wPoly_2_101,
    hom2Poly4_def, yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c1_011 : w0Coeff .c1 0 1 1 = -128 / 539 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_010, wPoly_2_001, wPoly_2_011,
    hom2Poly4_def, yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w0Coeff_c2_100 : w0Coeff .c2 1 0 0 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_100, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_010 : w0Coeff .c2 0 1 0 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_010, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_001 : w0Coeff .c2 0 0 1 = 0 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_001, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_200 : w0Coeff .c2 2 0 0 = 20992 / 540225 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c2_int, wPoly_1_000, wPoly_1_100, wPoly_1_200, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_020 : w0Coeff .c2 0 2 0 = 13564 / 29645 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c2_int, wPoly_1_000, wPoly_1_010, wPoly_1_020, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_002 : w0Coeff .c2 0 0 2 = 24 / 49 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
    Nat.sub_self, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_zero, pow_one,
    qualCount_c2_int, wPoly_1_000, wPoly_1_001, wPoly_1_002, hom2Poly4_def,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_110 : w0Coeff .c2 1 1 0 = 652 / 11319 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_100, wPoly_1_010, wPoly_1_110,
    hom2Poly4_def, yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_101 : w0Coeff .c2 1 0 1 = -8 / 343 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_100, wPoly_1_001, wPoly_1_101,
    hom2Poly4_def, yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w0Coeff_c2_011 : w0Coeff .c2 0 1 1 = -64 / 539 := by
  simp only [w0Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_010, wPoly_1_001, wPoly_1_011,
    hom2Poly4_def, yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w1Coeff_m_ge4 (mode : CMode) {m : Fin 10}
    (hm : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3) (e1 e2 e3 : ℕ) :
    w1Coeff mode m e1 e2 e3 = 0 := by
  dsimp only [w1Coeff]
  refine Finset.sum_eq_zero fun i1 _ ↦ Finset.sum_eq_zero fun i2 _ ↦
    Finset.sum_eq_zero fun i3 _ ↦ ?_
  have hz : linPartQuad m (wPoly (qualCount mode) i1 i2 i3)
      (yLim mode) (xLim mode) tLim = 0 := by
    rcases fin10_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd rfl hm.1
    · exact absurd rfl hm.2.1
    · exact absurd rfl hm.2.2
    all_goals rfl
  rw [hz, mul_zero]

private lemma w1Coeff_1_010 (mode : CMode) : w1Coeff mode 1 0 1 0 = 0 := by
  cases mode
  · simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
      pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_010, linPartQuad_apply,
      yLim_c1, xLim_c1, tLim_def]
    norm_num
  · simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
      pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_010, linPartQuad_apply,
      yLim_c2, xLim_c2, tLim_def]
    norm_num

private lemma w1Coeff_3_010_c1 : w1Coeff .c1 3 0 1 0 = 4 := by
  simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_010, linPartQuad_apply,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w1Coeff_3_010_c2 : w1Coeff .c2 3 0 1 0 = 2 := by
  simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_010, linPartQuad_apply,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

private lemma w1Coeff_3_100_c1 : w1Coeff .c1 3 1 0 0 = 8 / 7 := by
  simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c1_int, wPoly_2_000, wPoly_2_100, linPartQuad_apply,
    yLim_c1, xLim_c1, tLim_def]
  norm_num

private lemma w1Coeff_3_100_c2 : w1Coeff .c2 3 1 0 0 = 2 / 7 := by
  simp only [w1Coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    pow_zero, pow_one, qualCount_c2_int, wPoly_1_000, wPoly_1_100, linPartQuad_apply,
    yLim_c2, xLim_c2, tLim_def]
  norm_num

/-! ### 4. Main Asymptotic Terms of Lemma 9 -/

/-- Exact asymptotic main-term expression `\tilde{c}_{r,s,t}` of Lemma 9 evaluated on a table `c
: ℕ → ℕ → ℕ → ℝ`. -/
noncomputable def tildeC (mode : CMode) (r s t : ℕ) (c : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  match mode with
  | .c1 =>
    4 * (s : ℝ) * c r (s - 1) (t + 1) +
    (8 / 7 : ℝ) * (r : ℝ) * c (r - 1) s (t + 1) +
    (r.choose 2 : ℝ) * (80092 / 540225) * c (r - 2) s t +
    (s.choose 2 : ℝ) * (21916 / 29645) * c r (s - 2) t +
    (t.choose 2 : ℝ) * (24 / 49) * c r s (t - 2) -
    (128 / 539 : ℝ) * (s : ℝ) * (t : ℝ) * c r (s - 1) (t - 1) -
    (32 / 343 : ℝ) * (r : ℝ) * (t : ℝ) * c (r - 1) s (t - 1) +
    (712 / 3773 : ℝ) * (r : ℝ) * (s : ℝ) * c (r - 1) (s - 1) t
  | .c2 =>
    2 * (s : ℝ) * c r (s - 1) (t + 1) +
    (2 / 7 : ℝ) * (r : ℝ) * c (r - 1) s (t + 1) +
    (r.choose 2 : ℝ) * (20992 / 540225) * c (r - 2) s t +
    (s.choose 2 : ℝ) * (13564 / 29645) * c r (s - 2) t +
    (t.choose 2 : ℝ) * (24 / 49) * c r s (t - 2) -
    (64 / 539 : ℝ) * (s : ℝ) * (t : ℝ) * c r (s - 1) (t - 1) -
    (8 / 343 : ℝ) * (r : ℝ) * (t : ℝ) * c (r - 1) s (t - 1) +
    (652 / 11319 : ℝ) * (r : ℝ) * (s : ℝ) * c (r - 1) (s - 1) t

/-- Unfolding characterization of `tildeC .c1`. -/
theorem tildeC_c1 (r s t : ℕ) (c : ℕ → ℕ → ℕ → ℝ) :
    tildeC .c1 r s t c =
      4 * (s : ℝ) * c r (s - 1) (t + 1) +
      (8 / 7 : ℝ) * (r : ℝ) * c (r - 1) s (t + 1) +
      (r.choose 2 : ℝ) * (80092 / 540225) * c (r - 2) s t +
      (s.choose 2 : ℝ) * (21916 / 29645) * c r (s - 2) t +
      (t.choose 2 : ℝ) * (24 / 49) * c r s (t - 2) -
      (128 / 539 : ℝ) * (s : ℝ) * (t : ℝ) * c r (s - 1) (t - 1) -
      (32 / 343 : ℝ) * (r : ℝ) * (t : ℝ) * c (r - 1) s (t - 1) +
      (712 / 3773 : ℝ) * (r : ℝ) * (s : ℝ) * c (r - 1) (s - 1) t := by rfl

/-- Unfolding characterization of `tildeC .c2`. -/
theorem tildeC_c2 (r s t : ℕ) (c : ℕ → ℕ → ℕ → ℝ) :
    tildeC .c2 r s t c =
      2 * (s : ℝ) * c r (s - 1) (t + 1) +
      (2 / 7 : ℝ) * (r : ℝ) * c (r - 1) s (t + 1) +
      (r.choose 2 : ℝ) * (20992 / 540225) * c (r - 2) s t +
      (s.choose 2 : ℝ) * (13564 / 29645) * c r (s - 2) t +
      (t.choose 2 : ℝ) * (24 / 49) * c r s (t - 2) -
      (64 / 539 : ℝ) * (s : ℝ) * (t : ℝ) * c r (s - 1) (t - 1) -
      (8 / 343 : ℝ) * (r : ℝ) * (t : ℝ) * c (r - 1) s (t - 1) +
      (652 / 11319 : ℝ) * (r : ℝ) * (s : ℝ) * c (r - 1) (s - 1) t := by rfl

private noncomputable def mainTermCoeff (mode : CMode) (r s t : ℕ) (q : ℕ × ℕ × ℕ) : ℝ :=
  if q.1 + q.2.1 + q.2.2 = r + s + t then
    if 1 ≤ s ∧ q = (r, s - 1, t + 1) then (if mode = .c1 then 4 else 2) * (s : ℝ)
    else if 1 ≤ r ∧ q = (r - 1, s, t + 1) then (if mode = .c1 then 8 / 7 else 2 / 7) * (r : ℝ)
    else 0
  else if q.1 + q.2.1 + q.2.2 + 2 = r + s + t then
    tollLim0 mode r s t q.1 q.2.1 q.2.2
  else 0

private lemma lex_lt_imp_not_all_le {r s t r' s' t' : ℕ}
    (hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s', r', t') (s, r, t))
    (hsum : r + s + t ≤ r' + s' + t') :
    ¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) := by
  intro ⟨hr, hs, ht⟩
  have h1 : r' = r := by omega
  have h2 : s' = s := by omega
  have h3 : t' = t := by omega
  subst h1 h2 h3
  cases hlex with
  | left _ _ h => exact Nat.lt_irrefl _ h
  | right _ h =>
    cases h with
    | left _ _ h => exact Nat.lt_irrefl _ h
    | right _ h => exact Nat.lt_irrefl _ h

private lemma tollC_eq_zero_of_sum_add_two_le {mode : CMode} {r s t r' s' t' : ℕ}
    (hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s', r', t') (s, r, t))
    (hsum : r + s + t + 2 ≤ r' + s' + t') (n : ℕ) :
    tollC mode r s t r' s' t' n = 0 := by
  rw [tollC_eq_sum_wSumScaled]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs with hc
  · exfalso
    have hms := monPow_sum_le_two m
    have h1 : (monPow m).1 + (monPow m).2.1 + (monPow m).2.2 = 2 := by omega
    have hr : r' = r + (monPow m).1 := by omega
    have hs : s' = s + (monPow m).2.1 := by omega
    have ht : t' = t + (monPow m).2.2 := by omega
    cases hlex with
    | left _ _ h => omega
    | right _ h =>
      cases h with
      | left _ _ h => omega
      | right _ h => omega
  · rfl

private lemma tollLim1_eq_zero_of_sum_add_one_le {mode : CMode} {r s t r' s' t' : ℕ}
    (hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s', r', t') (s, r, t))
    (hsum : r + s + t + 1 ≤ r' + s' + t') :
    tollLim1 mode r s t r' s' t' = 0 := by
  rw [tollLim1]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  dsimp only
  split_ifs with hc
  · by_cases hm : m = 1 ∨ m = 2 ∨ m = 3
    · exfalso
      rcases hm with rfl | rfl | rfl
      · simp only [monPow_apply] at hc
        have hr : r' = r + 1 := by omega
        have hs : s' = s := by omega
        have ht : t' = t := by omega
        cases hlex with
        | left _ _ h => omega
        | right _ h => cases h with | left _ _ h => omega | right _ h => omega
      · simp only [monPow_apply] at hc
        have hr : r' = r := by omega
        have hs : s' = s + 1 := by omega
        have ht : t' = t := by omega
        cases hlex with
        | left _ _ h => omega
        | right _ h => cases h with | left _ _ h => omega | right _ h => omega
      · simp only [monPow_apply] at hc
        have hr : r' = r := by omega
        have hs : s' = s := by omega
        have ht : t' = t + 1 := by omega
        cases hlex with
        | left _ _ h => omega
        | right _ h => cases h with | left _ _ h => omega | right _ h => omega
    · push Not at hm
      rw [w1Coeff_m_ge4 mode hm, mul_zero]
  · rfl

private lemma tollLim1_eq_of_sum_eq {mode : CMode} {r s t r' s' t' : ℕ}
    (hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s', r', t') (s, r, t))
    (hsum : r' + s' + t' = r + s + t) :
    tollLim1 mode r s t r' s' t' =
      (if 1 ≤ s ∧ (r', s', t') = (r, s - 1, t + 1) then
          (if mode = .c1 then 4 else 2) * (s : ℝ)
        else if 1 ≤ r ∧ (r', s', t') = (r - 1, s, t + 1) then
          (if mode = .c1 then 8 / 7 else 2 / 7) * (r : ℝ)
        else 0) := by
  have h10 (f : Fin 10 → ℝ) : (∑ m : Fin 10, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl
  rw [tollLim1, h10]
  have hm4 : ∀ m : Fin 10, m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 →
      (if m ≠ 0 ∧ (monPow m).1 ≤ r' ∧ (monPow m).2.1 ≤ s' ∧ (monPow m).2.2 ≤ t' ∧
          r' - (monPow m).1 ≤ r ∧ s' - (monPow m).2.1 ≤ s ∧ t' - (monPow m).2.2 ≤ t then
        (r.choose (r' - (monPow m).1) : ℝ) * (s.choose (s' - (monPow m).2.1) : ℝ) *
          (t.choose (t' - (monPow m).2.2) : ℝ) *
          w1Coeff mode m (r - (r' - (monPow m).1)) (s - (s' - (monPow m).2.1))
            (t - (t' - (monPow m).2.2)) else 0) = 0 := fun m hm ↦ by
    split_ifs with h
    · rw [w1Coeff_m_ge4 mode hm, mul_zero]
    · rfl
  have hz0 : (if (0 : Fin 10) ≠ 0 ∧ (monPow 0).1 ≤ r' ∧ (monPow 0).2.1 ≤ s' ∧
      (monPow 0).2.2 ≤ t' ∧ r' - (monPow 0).1 ≤ r ∧ s' - (monPow 0).2.1 ≤ s ∧
      t' - (monPow 0).2.2 ≤ t then
      (r.choose (r' - (monPow 0).1) : ℝ) * (s.choose (s' - (monPow 0).2.1) : ℝ) *
        (t.choose (t' - (monPow 0).2.2) : ℝ) *
        w1Coeff mode 0 (r - (r' - (monPow 0).1)) (s - (s' - (monPow 0).2.1))
          (t - (t' - (monPow 0).2.2)) else 0) = 0 := by simp
  rw [hz0, hm4 4 (by decide), hm4 5 (by decide), hm4 6 (by decide), hm4 7 (by decide),
    hm4 8 (by decide), hm4 9 (by decide)]
  simp only [zero_add, add_zero]
  have hz1 : (if (1 : Fin 10) ≠ 0 ∧ (monPow 1).1 ≤ r' ∧ (monPow 1).2.1 ≤ s' ∧
      (monPow 1).2.2 ≤ t' ∧ r' - (monPow 1).1 ≤ r ∧ s' - (monPow 1).2.1 ≤ s ∧
      t' - (monPow 1).2.2 ≤ t then
      (r.choose (r' - (monPow 1).1) : ℝ) * (s.choose (s' - (monPow 1).2.1) : ℝ) *
        (t.choose (t' - (monPow 1).2.2) : ℝ) *
        w1Coeff mode 1 (r - (r' - (monPow 1).1)) (s - (s' - (monPow 1).2.1))
          (t - (t' - (monPow 1).2.2)) else 0) = 0 := by
    split_ifs with h
    · simp only [monPow_apply] at h ⊢
      have hs_lt : s' < s := by
        cases hlex with
        | left _ _ hl => exact hl
        | right _ hl =>
          cases hl with
          | left _ _ hr => exfalso; omega
          | right _ ht => exfalso; omega
      have hval : r' = r + 1 ∧ s' = s - 1 ∧ t' = t := by omega
      rw [hval.1, hval.2.1, hval.2.2, show r - (r + 1 - 1) = 0 by omega,
        show s - (s - 1 - 0) = 1 by omega, show t - (t - 0) = 0 by omega, w1Coeff_1_010, mul_zero]
    · rfl
  have hz2 : (if (2 : Fin 10) ≠ 0 ∧ (monPow 2).1 ≤ r' ∧ (monPow 2).2.1 ≤ s' ∧
      (monPow 2).2.2 ≤ t' ∧ r' - (monPow 2).1 ≤ r ∧ s' - (monPow 2).2.1 ≤ s ∧
      t' - (monPow 2).2.2 ≤ t then
      (r.choose (r' - (monPow 2).1) : ℝ) * (s.choose (s' - (monPow 2).2.1) : ℝ) *
        (t.choose (t' - (monPow 2).2.2) : ℝ) *
        w1Coeff mode 2 (r - (r' - (monPow 2).1)) (s - (s' - (monPow 2).2.1))
          (t - (t' - (monPow 2).2.2)) else 0) = 0 := by
    split_ifs with h
    · exfalso
      simp only [monPow_apply] at h
      have hs_le : s' ≤ s := by
        cases hlex with
        | left _ _ hl => omega
        | right _ hl => omega
      have hrt : r' = r ∧ s' = s ∧ t' = t := by omega
      rcases hrt with ⟨rfl, rfl, rfl⟩
      cases hlex with
      | left _ _ hl => exact Nat.lt_irrefl _ hl
      | right _ hl =>
        cases hl with
        | left _ _ hr => exact Nat.lt_irrefl _ hr
        | right _ ht => exact Nat.lt_irrefl _ ht
    · rfl
  rw [hz1, hz2, zero_add, zero_add]
  have h3not : ∀ h3 : (3 : Fin 10) ≠ 0 ∧ (monPow 3).1 ≤ r' ∧ (monPow 3).2.1 ≤ s' ∧
      (monPow 3).2.2 ≤ t' ∧ r' - (monPow 3).1 ≤ r ∧ s' - (monPow 3).2.1 ≤ s ∧
      t' - (monPow 3).2.2 ≤ t,
      (1 ≤ s ∧ (r', s', t') = (r, s - 1, t + 1)) ∨
        (1 ≤ r ∧ (r', s', t') = (r - 1, s, t + 1)) := by
    intro h3
    simp only [monPow_apply] at h3
    have ht_gt : t' = t + 1 := by
      by_contra hne
      have hrt : r' = r ∧ s' = s ∧ t' = t := by omega
      rcases hrt with ⟨rfl, rfl, rfl⟩
      cases hlex with
      | left _ _ hl => exact Nat.lt_irrefl _ hl
      | right _ hl =>
        cases hl with
        | left _ _ hr => exact Nat.lt_irrefl _ hr
        | right _ ht => exact Nat.lt_irrefl _ ht
    by_cases hr' : r' = r
    · left; refine ⟨by omega, ?_⟩; simp only [Prod.mk.injEq]; exact ⟨hr', by omega, ht_gt⟩
    · right; refine ⟨by omega, ?_⟩; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, ht_gt⟩
  by_cases hA : 1 ≤ s ∧ (r', s', t') = (r, s - 1, t + 1)
  · have hs1 : 1 ≤ s := hA.1
    have hq : (r', s', t') = (r, s - 1, t + 1) := hA.2
    have hr'_eq : r' = r := congrArg Prod.fst hq
    have hs'_eq : s' = s - 1 := congrArg (Prod.fst ∘ Prod.snd) hq
    have ht'_eq : t' = t + 1 := congrArg (Prod.snd ∘ Prod.snd) hq
    have hcond : (3 : Fin 10) ≠ 0 ∧ (monPow 3).1 ≤ r' ∧ (monPow 3).2.1 ≤ s' ∧
        (monPow 3).2.2 ≤ t' ∧ r' - (monPow 3).1 ≤ r ∧ s' - (monPow 3).2.1 ≤ s ∧
        t' - (monPow 3).2.2 ≤ t := by
      simp only [monPow_apply]; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hA).elim]
    simp only [monPow_apply, hr'_eq, hs'_eq, ht'_eq,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one, one_mul,
      show s.choose (s - 1) = s by rw [Nat.choose_symm hs1, Nat.choose_one_right],
      show r - r = 0 by omega, show s - (s - 1) = 1 by omega, show t - t = 0 by omega]
    cases mode
    · simp only [↓reduceIte, w1Coeff_3_010_c1]; ring
    · simp only [show ¬(CMode.c2 = CMode.c1) by decide, ↓reduceIte, w1Coeff_3_010_c2]; ring
  · by_cases hB : 1 ≤ r ∧ (r', s', t') = (r - 1, s, t + 1)
    · have hr1 : 1 ≤ r := hB.1
      have hq : (r', s', t') = (r - 1, s, t + 1) := hB.2
      have hr'_eq : r' = r - 1 := congrArg Prod.fst hq
      have hs'_eq : s' = s := congrArg (Prod.fst ∘ Prod.snd) hq
      have ht'_eq : t' = t + 1 := congrArg (Prod.snd ∘ Prod.snd) hq
      have hcond : (3 : Fin 10) ≠ 0 ∧ (monPow 3).1 ≤ r' ∧ (monPow 3).2.1 ≤ s' ∧
          (monPow 3).2.2 ≤ t' ∧ r' - (monPow 3).1 ≤ r ∧ s' - (monPow 3).2.1 ≤ s ∧
          t' - (monPow 3).2.2 ≤ t := by
        simp only [monPow_apply]; omega
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim, ite_eq_right_iff.mpr fun hc ↦ (hA hc).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hB).elim]
      simp only [monPow_apply, hr'_eq, hs'_eq, ht'_eq,
        Nat.sub_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, mul_one,
        show r.choose (r - 1) = r by rw [Nat.choose_symm hr1, Nat.choose_one_right],
        show r - (r - 1) = 1 by omega, show s - s = 0 by omega, show t - t = 0 by omega]
      cases mode
      · simp only [↓reduceIte, w1Coeff_3_100_c1]; ring
      · simp only [show ¬(CMode.c2 = CMode.c1) by decide, ↓reduceIte, w1Coeff_3_100_c2]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hA hc).elim, ite_eq_right_iff.mpr fun hc ↦ (hB hc).elim]
      split_ifs with h3
      · exfalso; rcases h3not h3 with h | h <;> contradiction
      · rfl

private lemma tollLim0_eq_zero_of_sum_sub_one {mode : CMode} {r s t r' s' t' : ℕ}
    (hsum : r' + s' + t' + 1 = r + s + t) :
    tollLim0 mode r s t r' s' t' = 0 := by
  rw [tollLim0]
  split_ifs with h
  · have hcases : (r - r' = 1 ∧ s - s' = 0 ∧ t - t' = 0) ∨
        (r - r' = 0 ∧ s - s' = 1 ∧ t - t' = 0) ∨
        (r - r' = 0 ∧ s - s' = 0 ∧ t - t' = 1) := by omega
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h1, h2, h3] <;> cases mode <;>
      simp [w0Coeff_c1_100, w0Coeff_c1_010, w0Coeff_c1_001,
        w0Coeff_c2_100, w0Coeff_c2_010, w0Coeff_c2_001]
  · rfl

private lemma sum_mainTermCoeff_eq_tildeC (mode : CMode) (r s t : ℕ) (c : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ lowerLexBox r s t, mainTermCoeff mode r s t q * c q.1 q.2.1 q.2.2) =
      tildeC mode r s t c := by
  let p1 : ℕ × ℕ × ℕ := (r, s - 1, t + 1)
  let p2 : ℕ × ℕ × ℕ := (r - 1, s, t + 1)
  let p3 : ℕ × ℕ × ℕ := (r - 2, s, t)
  let p4 : ℕ × ℕ × ℕ := (r, s - 2, t)
  let p5 : ℕ × ℕ × ℕ := (r, s, t - 2)
  let p6 : ℕ × ℕ × ℕ := (r, s - 1, t - 1)
  let p7 : ℕ × ℕ × ℕ := (r - 1, s, t - 1)
  let p8 : ℕ × ℕ × ℕ := (r - 1, s - 1, t)
  let f (q : ℕ × ℕ × ℕ) : ℝ := mainTermCoeff mode r s t q * c q.1 q.2.1 q.2.2
  let S1 : Finset (ℕ × ℕ × ℕ) := if 1 ≤ s then {p1} else ∅
  let S2 : Finset (ℕ × ℕ × ℕ) := if 1 ≤ r then {p2} else ∅
  let S3 : Finset (ℕ × ℕ × ℕ) := if 2 ≤ r then {p3} else ∅
  let S4 : Finset (ℕ × ℕ × ℕ) := if 2 ≤ s then {p4} else ∅
  let S5 : Finset (ℕ × ℕ × ℕ) := if 2 ≤ t then {p5} else ∅
  let S6 : Finset (ℕ × ℕ × ℕ) := if 1 ≤ s ∧ 1 ≤ t then {p6} else ∅
  let S7 : Finset (ℕ × ℕ × ℕ) := if 1 ≤ r ∧ 1 ≤ t then {p7} else ∅
  let S8 : Finset (ℕ × ℕ × ℕ) := if 1 ≤ r ∧ 1 ≤ s then {p8} else ∅
  let T : Finset (ℕ × ℕ × ℕ) := S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8
  have hmem_box (q1 q2 q3 : ℕ) (h1 : q1 < r + 3) (h2 : q2 < s + 3) (h3 : q3 < t + 3)
      (hl : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (q2, q1, q3) (s, r, t)) :
      (q1, q2, q3) ∈ lowerLexBox r s t := by
    rw [lowerLexBox_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨h1, h2, h3⟩, hl⟩
  have hT_sub : T ⊆ lowerLexBox r s t := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · dsimp only [S1]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.left _ _ (by omega)))
      · exact Finset.empty_subset _
    · dsimp only [S2]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))))
      · exact Finset.empty_subset _
    · dsimp only [S3]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))))
      · exact Finset.empty_subset _
    · dsimp only [S4]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.left _ _ (by omega)))
      · exact Finset.empty_subset _
    · dsimp only [S5]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.right _ (Prod.Lex.right _ (by omega))))
      · exact Finset.empty_subset _
    · dsimp only [S6]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.left _ _ (by omega)))
      · exact Finset.empty_subset _
    · dsimp only [S7]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))))
      · exact Finset.empty_subset _
    · dsimp only [S8]; split_ifs with h
      · exact Finset.singleton_subset_iff.mpr (hmem_box _ _ _ (by omega) (by omega) (by omega)
          (Prod.Lex.left _ _ (by omega)))
      · exact Finset.empty_subset _
  have hS1 : ∀ q ∈ S1, 1 ≤ s ∧ q = p1 := fun q h ↦ by
    dsimp only [S1] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS2 : ∀ q ∈ S2, 1 ≤ r ∧ q = p2 := fun q h ↦ by
    dsimp only [S2] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS3 : ∀ q ∈ S3, 2 ≤ r ∧ q = p3 := fun q h ↦ by
    dsimp only [S3] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS4 : ∀ q ∈ S4, 2 ≤ s ∧ q = p4 := fun q h ↦ by
    dsimp only [S4] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS5 : ∀ q ∈ S5, 2 ≤ t ∧ q = p5 := fun q h ↦ by
    dsimp only [S5] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS6 : ∀ q ∈ S6, (1 ≤ s ∧ 1 ≤ t) ∧ q = p6 := fun q h ↦ by
    dsimp only [S6] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS7 : ∀ q ∈ S7, (1 ≤ r ∧ 1 ≤ t) ∧ q = p7 := fun q h ↦ by
    dsimp only [S7] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hS8 : ∀ q ∈ S8, (1 ≤ r ∧ 1 ≤ s) ∧ q = p8 := fun q h ↦ by
    dsimp only [S8] at h; split_ifs at h with hP
    · exact ⟨hP, Finset.mem_singleton.mp h⟩
    · simp at h
  have hzero : ∀ q ∈ lowerLexBox r s t, q ∉ T → f q = 0 := by
    intro ⟨q1, q2, q3⟩ _ hnot
    dsimp only [f]
    by_cases hsum0 : q1 + q2 + q3 = r + s + t
    · rw [mainTermCoeff]; simp only [hsum0, ↓reduceIte]
      by_cases hs1 : 1 ≤ s ∧ (q1, q2, q3) = (r, s - 1, t + 1)
      · exfalso; apply hnot
        have hq : (q1, q2, q3) = p1 := hs1.2
        rw [hq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (by simp [S1, hs1.1])))))))
      · by_cases hs2 : 1 ≤ r ∧ (q1, q2, q3) = (r - 1, s, t + 1)
        · exfalso; apply hnot
          have hq : (q1, q2, q3) = p2 := hs2.2
          rw [hq]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (by simp [S2, hs2.1])))))))
        · rw [ite_eq_right_iff.mpr fun hc ↦ (hs1 hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (hs2 hc).elim, zero_mul]
    · by_cases hsum2 : q1 + q2 + q3 + 2 = r + s + t
      · rw [mainTermCoeff]; simp only [hsum0, hsum2, ↓reduceIte, tollLim0]
        by_cases hle : q1 ≤ r ∧ q2 ≤ s ∧ q3 ≤ t
        · exfalso; apply hnot
          have hdiff : (r - q1 = 2 ∧ s - q2 = 0 ∧ t - q3 = 0) ∨
              (r - q1 = 0 ∧ s - q2 = 2 ∧ t - q3 = 0) ∨
              (r - q1 = 0 ∧ s - q2 = 0 ∧ t - q3 = 2) ∨
              (r - q1 = 0 ∧ s - q2 = 1 ∧ t - q3 = 1) ∨
              (r - q1 = 1 ∧ s - q2 = 0 ∧ t - q3 = 1) ∨
              (r - q1 = 1 ∧ s - q2 = 1 ∧ t - q3 = 0) := by omega
          rcases hdiff with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ |
              ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
          · have hq : (q1, q2, q3) = p3 := by
              simp only [p3, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have hr2 : 2 ≤ r := by omega
            rw [hq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (by simp [S3, hr2]))))))
          · have hq : (q1, q2, q3) = p4 := by
              simp only [p4, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have hs2 : 2 ≤ s := by omega
            rw [hq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S4, hs2])))))
          · have hq : (q1, q2, q3) = p5 := by
              simp only [p5, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have ht2 : 2 ≤ t := by omega
            rw [hq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (by simp [S5, ht2]))))
          · have hq : (q1, q2, q3) = p6 := by
              simp only [p6, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have hst : 1 ≤ s ∧ 1 ≤ t := by omega
            rw [hq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (by simp [S6, hst])))
          · have hq : (q1, q2, q3) = p7 := by
              simp only [p7, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have hrt : 1 ≤ r ∧ 1 ≤ t := by omega
            rw [hq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S7, hrt]))
          · have hq : (q1, q2, q3) = p8 := by
              simp only [p8, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
            have hrs : 1 ≤ r ∧ 1 ≤ s := by omega
            rw [hq]
            exact Finset.mem_union_right _ (by simp [S8, hrs])
        · simp [hle]
      · simp [mainTermCoeff, hsum0, hsum2]
  have hsumT : (∑ q ∈ lowerLexBox r s t, f q) = ∑ q ∈ T, f q := by
    rw [← Finset.sum_subset_zero_on_sdiff hT_sub (fun q hq ↦
      hzero q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2) (fun _ _ ↦ rfl)]
  have hU12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨_, rfl⟩ := hS1 q hq1; obtain ⟨_, heq⟩ := hS2 _ hq2
    simp only [p1, p2, Prod.mk.injEq] at heq; omega
  have hU13 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro q hq12 hq3
    obtain ⟨_, rfl⟩ := hS3 q hq3; simp only [Finset.mem_union] at hq12
    rcases hq12 with hq1 | hq2
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p3, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p3, Prod.mk.injEq] at h; omega
  have hU14 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro q hq13 hq4
    obtain ⟨_, rfl⟩ := hS4 q hq4; simp only [Finset.mem_union] at hq13
    rcases hq13 with (hq1 | hq2) | hq3
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p4, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p4, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS3 _ hq3; simp only [p3, p4, Prod.mk.injEq] at h; omega
  have hU15 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S5 := by
    rw [Finset.disjoint_left]; intro q hq14 hq5
    obtain ⟨_, rfl⟩ := hS5 q hq5; simp only [Finset.mem_union] at hq14
    rcases hq14 with ((hq1 | hq2) | hq3) | hq4
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p5, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p5, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS3 _ hq3; simp only [p3, p5, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS4 _ hq4; simp only [p4, p5, Prod.mk.injEq] at h; omega
  have hU16 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 := by
    rw [Finset.disjoint_left]; intro q hq15 hq6
    obtain ⟨_, rfl⟩ := hS6 q hq6; simp only [Finset.mem_union] at hq15
    rcases hq15 with (((hq1 | hq2) | hq3) | hq4) | hq5
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p6, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p6, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS3 _ hq3; simp only [p3, p6, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS4 _ hq4; simp only [p4, p6, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS5 _ hq5; simp only [p5, p6, Prod.mk.injEq] at h; omega
  have hU17 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7 := by
    rw [Finset.disjoint_left]; intro q hq16 hq7
    obtain ⟨_, rfl⟩ := hS7 q hq7; simp only [Finset.mem_union] at hq16
    rcases hq16 with ((((hq1 | hq2) | hq3) | hq4) | hq5) | hq6
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p7, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p7, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS3 _ hq3; simp only [p3, p7, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS4 _ hq4; simp only [p4, p7, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS5 _ hq5; simp only [p5, p7, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS6 _ hq6; simp only [p6, p7, Prod.mk.injEq] at h; omega
  have hU18 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) S8 := by
    rw [Finset.disjoint_left]; intro q hq17 hq8
    obtain ⟨_, rfl⟩ := hS8 q hq8; simp only [Finset.mem_union] at hq17
    rcases hq17 with (((((hq1 | hq2) | hq3) | hq4) | hq5) | hq6) | hq7
    · obtain ⟨_, h⟩ := hS1 _ hq1; simp only [p1, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS2 _ hq2; simp only [p2, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS3 _ hq3; simp only [p3, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS4 _ hq4; simp only [p4, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS5 _ hq5; simp only [p5, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS6 _ hq6; simp only [p6, p8, Prod.mk.injEq] at h; omega
    · obtain ⟨_, h⟩ := hS7 _ hq7; simp only [p7, p8, Prod.mk.injEq] at h; omega
  rw [hsumT]
  dsimp only [T]
  rw [Finset.sum_union hU18, Finset.sum_union hU17, Finset.sum_union hU16,
    Finset.sum_union hU15, Finset.sum_union hU14, Finset.sum_union hU13, Finset.sum_union hU12]
  have hf1 : (∑ q ∈ S1, f q) = (if mode = .c1 then 4 else 2) * (s : ℝ) * c r (s - 1) (t + 1) := by
    dsimp only [S1]; by_cases h : 1 ≤ s
    · simp only [h, ↓reduceIte, Finset.sum_singleton, f, mainTermCoeff, p1,
        show r + (s - 1) + (t + 1) = r + s + t by omega, true_and]
    · obtain rfl : s = 0 := by omega
      simp
  have hf2 : (∑ q ∈ S2, f q) =
      (if mode = .c1 then 8 / 7 else 2 / 7) * (r : ℝ) * c (r - 1) s (t + 1) := by
    dsimp only [S2]; by_cases h : 1 ≤ r
    · simp only [h, ↓reduceIte, Finset.sum_singleton, f, mainTermCoeff, p2,
        show r - 1 + s + (t + 1) = r + s + t by omega, true_and]
      by_cases h1 : 1 ≤ s ∧ (r - 1, s, t + 1) = (r, s - 1, t + 1)
      · exfalso; have := congrArg Prod.fst h1.2; dsimp at this; omega
      · simp only [h1, ↓reduceIte]
    · obtain rfl : r = 0 := by omega
      simp
  have hf3 : (∑ q ∈ S3, f q) =
      (r.choose 2 : ℝ) * w0Coeff mode 2 0 0 * c (r - 2) s t := by
    dsimp only [S3]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p3,
        show ¬(r - 2 + s + t = r + s + t) by omega, show r - 2 + s + t + 2 = r + s + t by
        omega, ↓reduceIte, tollLim0, show r - 2 ≤ r ∧ s ≤ s ∧ t ≤ t by omega, and_self,
        Nat.choose_self, Nat.cast_one, mul_one, show r - (r - 2) = 2 by omega,
        Nat.sub_self, Nat.choose_symm h]
    · have hc0 : r.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc0]
  have hf4 : (∑ q ∈ S4, f q) =
      (s.choose 2 : ℝ) * w0Coeff mode 0 2 0 * c r (s - 2) t := by
    dsimp only [S4]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p4,
        show ¬(r + (s - 2) + t = r + s + t) by omega, show r + (s - 2) + t + 2 = r + s + t by
        omega, ↓reduceIte, tollLim0, show r ≤ r ∧ s - 2 ≤ s ∧ t ≤ t by omega, and_self,
        Nat.choose_self, Nat.cast_one, mul_one, one_mul, show s - (s - 2) = 2 by omega,
        Nat.sub_self, Nat.choose_symm h]
    · have hc0 : s.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc0]
  have hf5 : (∑ q ∈ S5, f q) =
      (t.choose 2 : ℝ) * w0Coeff mode 0 0 2 * c r s (t - 2) := by
    dsimp only [S5]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p5,
        show ¬(r + s + (t - 2) = r + s + t) by omega, show r + s + (t - 2) + 2 = r + s + t by
        omega, ↓reduceIte, tollLim0, show r ≤ r ∧ s ≤ s ∧ t - 2 ≤ t by omega, and_self,
        Nat.choose_self, Nat.cast_one, mul_one, one_mul, show t - (t - 2) = 2 by omega,
        Nat.sub_self, Nat.choose_symm h]
    · have hc0 : t.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc0]
  have hf6 : (∑ q ∈ S6, f q) =
      (s : ℝ) * (t : ℝ) * w0Coeff mode 0 1 1 * c r (s - 1) (t - 1) := by
    dsimp only [S6]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p6,
        show ¬(r + (s - 1) + (t - 1) = r + s + t) by omega,
        show r + (s - 1) + (t - 1) + 2 = r + s + t by omega, ↓reduceIte, tollLim0,
        show r ≤ r ∧ s - 1 ≤ s ∧ t - 1 ≤ t by omega, and_self, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_self, show s - (s - 1) = 1 by omega, show t - (t - 1) = 1 by omega,
        show (s.choose (s - 1) : ℝ) = (s : ℝ) by
          rw [Nat.choose_symm h.1, Nat.choose_one_right],
        show (t.choose (t - 1) : ℝ) = (t : ℝ) by
          rw [Nat.choose_symm h.2, Nat.choose_one_right]]
    · rcases not_and_or.mp h with hs0 | ht0
      · obtain rfl : s = 0 := by omega
        simp
      · obtain rfl : t = 0 := by omega
        simp
  have hf7 : (∑ q ∈ S7, f q) =
      (r : ℝ) * (t : ℝ) * w0Coeff mode 1 0 1 * c (r - 1) s (t - 1) := by
    dsimp only [S7]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p7,
        show ¬(r - 1 + s + (t - 1) = r + s + t) by omega,
        show r - 1 + s + (t - 1) + 2 = r + s + t by omega, ↓reduceIte, tollLim0,
        show r - 1 ≤ r ∧ s ≤ s ∧ t - 1 ≤ t by omega, and_self, Nat.choose_self, Nat.cast_one,
        mul_one, Nat.sub_self, show r - (r - 1) = 1 by omega, show t - (t - 1) = 1 by omega,
        show (r.choose (r - 1) : ℝ) = (r : ℝ) by
          rw [Nat.choose_symm h.1, Nat.choose_one_right],
        show (t.choose (t - 1) : ℝ) = (t : ℝ) by
          rw [Nat.choose_symm h.2, Nat.choose_one_right]]
    · rcases not_and_or.mp h with hr0 | ht0
      · obtain rfl : r = 0 := by omega
        simp
      · obtain rfl : t = 0 := by omega
        simp
  have hf8 : (∑ q ∈ S8, f q) =
      (r : ℝ) * (s : ℝ) * w0Coeff mode 1 1 0 * c (r - 1) (s - 1) t := by
    dsimp only [S8]; split_ifs with h
    · simp only [Finset.sum_singleton, f, mainTermCoeff, p8,
        show ¬(r - 1 + (s - 1) + t = r + s + t) by omega,
        show r - 1 + (s - 1) + t + 2 = r + s + t by omega, ↓reduceIte, tollLim0,
        show r - 1 ≤ r ∧ s - 1 ≤ s ∧ t ≤ t by omega, and_self, Nat.choose_self, Nat.cast_one,
        mul_one, Nat.sub_self, show r - (r - 1) = 1 by omega, show s - (s - 1) = 1 by omega,
        show (r.choose (r - 1) : ℝ) = (r : ℝ) by
          rw [Nat.choose_symm h.1, Nat.choose_one_right],
        show (s.choose (s - 1) : ℝ) = (s : ℝ) by
          rw [Nat.choose_symm h.2, Nat.choose_one_right]]
    · rcases not_and_or.mp h with hr0 | hs0
      · obtain rfl : r = 0 := by omega
        simp
      · obtain rfl : s = 0 := by omega
        simp
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
  cases mode
  · simp only [↓reduceIte, tildeC, w0Coeff_c1_200, w0Coeff_c1_020, w0Coeff_c1_002,
      w0Coeff_c1_110, w0Coeff_c1_101, w0Coeff_c1_011]
    ring
  · simp only [show ¬(CMode.c2 = CMode.c1) by decide, ↓reduceIte, tildeC, w0Coeff_c2_200,
      w0Coeff_c2_020, w0Coeff_c2_002, w0Coeff_c2_110, w0Coeff_c2_101, w0Coeff_c2_011]
    ring

private lemma inv_pow_two_isLittleO_rpow_neg_one :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hsim : AsymptoticSim (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) 1 (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
    by rw [asymptoticSim_def]; simp
  refine (hsim.isLittleO_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]

/-- **Main-term asymptotic transfer (`Lemma 9`, )**: assuming the induction
hypothesis `hih` for all triples strictly below `(s, r, t)` in `lowerLexBox r s t`, the toll sum
in `centralCMoment_succ` is asymptotic to `tildeC mode r s t c * n ^ ((r + s + t)/2 - 1)`. -/
theorem asymptoticSim_tollC_sum (mode : CMode) (r s t : ℕ) (c : ℕ → ℕ → ℕ → ℝ)
    (hih : ∀ q ∈ lowerLexBox r s t,
      AsymptoticSim (fun n ↦ centralCMoment mode n q.1 q.2.1 q.2.2) (c q.1 q.2.1 q.2.2)
        (fun n ↦ (n : ℝ) ^ (((q.1 + q.2.1 + q.2.2 : ℕ) : ℝ) / 2))) :
    AsymptoticSim
      (fun n ↦ ∑ q ∈ lowerLexBox r s t,
        centralCMoment mode n q.1 q.2.1 q.2.2 * tollC mode r s t q.1 q.2.1 q.2.2 n)
      (tildeC mode r s t c)
      (fun n ↦ (n : ℝ) ^ (((r + s + t : ℕ) : ℝ) / 2 - 1)) := by
  rw [← sum_mainTermCoeff_eq_tildeC mode r s t c]
  refine AsymptoticSim.finset_sum (lowerLexBox r s t) fun q hq ↦ ?_
  rcases q with ⟨r', s', t'⟩
  have hlex : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s', r', t') (s, r, t) := by
    rw [lowerLexBox_def, Finset.mem_filter] at hq; exact hq.2
  have hq_sim := hih (r', s', t') hq
  obtain ⟨lam, hlam, hlam0, hlam1⟩ :=
    exists_hasCompleteAsymptoticExpansion_tollC mode r s t r' s' t'
  let N := r + s + t
  let M := r' + s' + t'
  by_cases hM2 : N + 2 ≤ M
  · have hz_toll : ∀ n, tollC mode r s t r' s' t' n = 0 :=
      fun n ↦ tollC_eq_zero_of_sum_add_two_le hlex hM2 n
    have hz_coeff : mainTermCoeff mode r s t (r', s', t') = 0 := by
      dsimp only [mainTermCoeff]; split_ifs <;> first | exfalso; omega | rfl
    simp only [hz_toll, mul_zero, hz_coeff, zero_mul, asymptoticSim_zero_iff]
    exact isLittleO_zero _ _
  · by_cases hM1 : M = N + 1
    · have hnot : ¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) := lex_lt_imp_not_all_le hlex (by omega)
      have h0 : lam 0 = 0 := by simp only [hlam0, tollLim0, hnot, ↓reduceIte]
      have h1 : lam 1 = 0 := by
        rw [hlam1 hnot]; exact tollLim1_eq_zero_of_sum_add_one_le hlex (by omega)
      have hbigO : (fun n ↦ tollC mode r s t r' s' t' n) =O[atTop]
          (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
        have h2 := (hasCompleteAsymptoticExpansion_def _ _).mp hlam 2
        refine h2.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
        dsimp only
        rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, h0, h1, zero_div, zero_div, add_zero, sub_zero]
      have hprod := hq_sim.isBigO_right.mul hbigO
      have hscale : (fun n : ℕ ↦ (n : ℝ) ^ ((M : ℝ) / 2) * (1 / (n : ℝ) ^ 2)) =o[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 1)) := by
        have hs : AsymptoticSim (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 3 / 2)) 1
            (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 3 / 2)) := by
          rw [asymptoticSim_def]; simp
        refine (hs.isLittleO_rpow_of_lt (by linarith)).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, show (M : ℝ) = (N : ℝ) + 1 by
            exact_mod_cast hM1]
        congr 1; ring
      have hz_coeff : mainTermCoeff mode r s t (r', s', t') = 0 := by
        dsimp only [mainTermCoeff]; split_ifs <;> first | exfalso; omega | rfl
      rw [hz_coeff, zero_mul, asymptoticSim_zero_iff]
      exact hprod.trans_isLittleO hscale
    · by_cases hM0 : M = N
      · have hnot : ¬(r' ≤ r ∧ s' ≤ s ∧ t' ≤ t) := lex_lt_imp_not_all_le hlex (by omega)
        have h0 : lam 0 = 0 := by simp only [hlam0, tollLim0, hnot, ↓reduceIte]
        have h1 : lam 1 = tollLim1 mode r s t r' s' t' := hlam1 hnot
        have h2 := (hasCompleteAsymptoticExpansion_def _ _).mp hlam 2
        have hdiffO : (fun n : ℕ ↦ tollC mode r s t r' s' t' n -
            lam 1 * ((n : ℝ) ^ (-1 : ℝ))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
          refine h2.congr' ?_ EventuallyEq.rfl
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.range_one,
            Finset.sum_singleton, h0, zero_div, zero_add, pow_one,
            Real.rpow_neg_one, ← div_eq_mul_inv]
        have htol_sim : AsymptoticSim (fun n ↦ tollC mode r s t r' s' t' n)
            (mainTermCoeff mode r s t (r', s', t')) (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
          have hsum : r' + s' + t' = r + s + t := hM0
          have hmt : mainTermCoeff mode r s t (r', s', t') = lam 1 := by
            rw [h1, tollLim1_eq_of_sum_eq hlex hsum]
            simp only [mainTermCoeff, hsum, ite_true]
          rw [asymptoticSim_def, hmt]
          exact hdiffO.trans_isLittleO inv_pow_two_isLittleO_rpow_neg_one
        have hprod := hq_sim.mul htol_sim
        rw [mul_comm (c r' s' t') _] at hprod
        refine hprod.congr_eventually_right ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [← Real.rpow_add hpos, show (M : ℝ) = (N : ℝ) by exact_mod_cast hM0]
        congr 1
      · by_cases hMm1 : M + 1 = N
        · have h0 : lam 0 = 0 := by rw [hlam0]; exact tollLim0_eq_zero_of_sum_sub_one hMm1
          have hbigO : (fun n ↦ tollC mode r s t r' s' t' n) =O[atTop]
              (fun n : ℕ ↦ 1 / (n : ℝ)) := by
            have h1 := (hasCompleteAsymptoticExpansion_def _ _).mp hlam 1
            refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
              (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_one])
            simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, h0, sub_zero]
          have hprod := hq_sim.isBigO_right.mul hbigO
          have hscale : (fun n : ℕ ↦ (n : ℝ) ^ ((M : ℝ) / 2) * (1 / (n : ℝ))) =o[atTop]
              (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 1)) := by
            have hs : AsymptoticSim (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 3 / 2)) 1
                (fun n : ℕ ↦ (n : ℝ) ^ ((N : ℝ) / 2 - 3 / 2)) := by
              rw [asymptoticSim_def]; simp
            refine (hs.isLittleO_rpow_of_lt (by linarith)).congr' ?_ EventuallyEq.rfl
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hpos, show (M : ℝ) = (N : ℝ) - 1 by
              have : (M : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hMm1
              linarith]
            congr 1; ring
          have hz_coeff : mainTermCoeff mode r s t (r', s', t') = 0 := by
            dsimp only [mainTermCoeff]; split_ifs <;> first | exfalso; omega | rfl
          rw [hz_coeff, zero_mul, asymptoticSim_zero_iff]
          exact hprod.trans_isLittleO hscale
        · by_cases hMm2 : M + 2 = N
          · have htol_sim : AsymptoticSim (fun n ↦ tollC mode r s t r' s' t' n)
                (mainTermCoeff mode r s t (r', s', t')) (fun _ ↦ (1 : ℝ)) := by
              rw [asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)]
              have hmt : mainTermCoeff mode r s t (r', s', t') = lam 0 := by
                rw [hlam0]; dsimp only [mainTermCoeff]
                simp only [show ¬(r' + s' + t' = r + s + t) by omega,
                  show r' + s' + t' + 2 = r + s + t by omega, ↓reduceIte]
              simpa only [div_one, hmt] using hlam.tendsto_atTop
            have hprod := hq_sim.mul htol_sim
            rw [mul_comm (c r' s' t') _] at hprod
            refine hprod.congr_eventually_right (Eventually.of_forall fun n ↦ ?_)
            dsimp only; rw [mul_one, show (M : ℝ) = (N : ℝ) - 2 by
              have : (M : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hMm2
              linarith]
            congr 1; ring
          · have hlt : M + 3 ≤ N := by omega
            have hltR : (M : ℝ) / 2 < (N : ℝ) / 2 - 1 := by
              have : (M : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hlt
              linarith
            have hlo := hq_sim.isLittleO_rpow_of_lt hltR
            have hz_coeff : mainTermCoeff mode r s t (r', s', t') = 0 := by
              dsimp only [mainTermCoeff]; split_ifs <;> first | exfalso; omega | rfl
            rw [hz_coeff, zero_mul, asymptoticSim_zero_iff]
            exact (hlo.mul_isBigO hlam.isBigO_one).congr' EventuallyEq.rfl
              (Eventually.of_forall fun _ ↦ mul_one _)

end Papers.arxiv_2204_07676
