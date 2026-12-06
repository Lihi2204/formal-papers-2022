module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_01543.Algorithm
public import Papers.arxiv_2209_01543.Defs
public import Papers.arxiv_2209_01543.UniformMeasure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_01543.Geometry

/-!
# Expected `O(N)` Complexity of Algorithm 2 on Uniformly Distributed Planar Points

This module proves the headline expected linear complexity theorem for Skala's exact maximum
distance algorithm (`arXiv:2209.01543`, Title, Abstract, Sections 1, 4, and 5): on `N` i.i.d.
points uniformly distributed on any non-degenerate axis-aligned rectangle `[0, a] × [0, b] ⊂ ℝ²`
(`a, b > 0`),

1. the expected number of surviving points after Step 3 pruning is `O(1)`
   (`expected_initialSurvivors_le`), matching the constant surviving-point counts in Table 2 and
   Fig. 6;
2. the expected number of surviving pairs is `O(1)` (`expected_initialSurvivor_pairs_le`); and
3. the exact total `distance_2` evaluation count `fastMaxDistComparisons` satisfies a
   non-asymptotic linear bound `≤ 11 N + 72 + 65536 (a / b + b / a)⁴` and `O_exp(N)`
   (`fastMaxDist_expected_complexity_isBigO_linear`).

## Main results

- `Papers.arxiv_2209_01543.expected_initialSurvivors_le`: expected surviving point count after
  Step 3 is at most `256 * (a / b + b / a)²`.
- `Papers.arxiv_2209_01543.expected_initialSurvivor_pairs_le`: expected surviving pair count
  after Step 3 is at most `65536 * (a / b + b / a)⁴`.
- `Papers.arxiv_2209_01543.fastMaxDistComparisons_expected_le`: non-asymptotic expected
  comparison bound `≤ 11 * N + 72 + 65536 * (a / b + b / a)⁴`.
- `Papers.arxiv_2209_01543.fastMaxDist_expected_complexity_isBigO_linear`: expected complexity
  is `O(N)` as `N → ∞`.
-/

namespace Papers.arxiv_2209_01543

public section

open scoped ENNReal

/-! ### Corner-Shell Measure Bound and Corner-Min Moment Bounds -/

private def rectCorner (a b : ℝ) (s : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  mkE2 (if s 0 then a else 0) (if s 1 then b else 0)

private lemma rectCorner_eq_AABB_corner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Fin 2 → Bool) :
    rectCorner a b s = (AABB.rect a b ha hb).corner s := by
  ext i
  fin_cases i
  · change rectCorner a b s 0 = (AABB.rect a b ha hb).corner s 0
    rw [rectCorner, mkE2_apply_zero, AABB.corner_apply, AABB.rect_lo_zero, AABB.rect_hi_zero]
  · change rectCorner a b s 1 = (AABB.rect a b ha hb).corner s 1
    rw [rectCorner, mkE2_apply_one, AABB.corner_apply, AABB.rect_lo_one, AABB.rect_hi_one]

private def cornerShell (a b Δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ rectBox a b | ∃ s : Fin 2 → Bool, Real.sqrt (a ^ 2 + b ^ 2) - Δ ≤ dist p (rectCorner a b s)}

private lemma rectUniformMeasure_cornerShell_le {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΔ : 0 ≤ Δ) :
    rectUniformMeasure a b (cornerShell a b Δ) ≤
      ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) := by
  set D := Real.sqrt (a ^ 2 + b ^ 2)
  have hD_sq : D ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hsub : cornerShell a b Δ ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin 2 → Bool)),
        {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)} := by
    intro p hp
    rcases hp with ⟨hpbox, s, hs⟩
    exact Set.mem_biUnion (Finset.mem_univ s) ⟨hpbox, hs⟩
  have hsingle : ∀ s : Fin 2 → Bool,
      rectUniformMeasure a b {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)} ≤
        ENNReal.ofReal (4 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) := by
    intro s
    set rx := 2 * D * Δ / a
    set ry := 2 * D * Δ / b
    have hrx_nn : 0 ≤ rx := by positivity
    have hry_nn : 0 ≤ ry := by positivity
    let box_s : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Icc (if s 0 then 0 else a - rx) (if s 0 then rx else a) ∧
           p 1 ∈ Set.Icc (if s 1 then 0 else b - ry) (if s 1 then ry else b)}
    have hinc : {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)} ⊆ box_s := by
      intro p ⟨hpbox, hdist⟩
      rw [mem_rectBox_iff] at hpbox
      have hsq_coord :
          (p 0 - if s 0 then a else 0) ^ 2 + (p 1 - if s 1 then b else 0) ^ 2 =
            distSq p (rectCorner a b s) := by
        rw [distSq_fin2, rectCorner, mkE2_apply_zero, mkE2_apply_one]
      let u : ℝ := if s 0 then p 0 else a - p 0
      let v : ℝ := if s 1 then p 1 else b - p 1
      have hu0 : 0 ≤ u := by dsimp only [u]; cases s 0 <;> simp <;> linarith
      have hua : u ≤ a := by dsimp only [u]; cases s 0 <;> simp <;> linarith
      have hv0 : 0 ≤ v := by dsimp only [v]; cases s 1 <;> simp <;> linarith
      have hvb : v ≤ b := by dsimp only [v]; cases s 1 <;> simp <;> linarith
      have hdist_uv : (a - u) ^ 2 + (b - v) ^ 2 = distSq p (rectCorner a b s) := by
        rw [← hsq_coord]
        dsimp only [u, v]
        cases s 0 <;> cases s 1 <;> simp <;> ring
      have hlin : a * u + b * v ≤ 2 * D * Δ := by
        by_cases hΔD : Δ ≤ D
        · have hge_sq : (D - Δ) ^ 2 ≤ distSq p (rectCorner a b s) :=
            (le_distSq_iff_sqrt_le (by linarith)).mpr hdist
          rw [← hdist_uv] at hge_sq
          nlinarith [hD_sq, sq_nonneg Δ]
        · push Not at hΔD
          nlinarith [hD_sq]
      have hu_le : u ≤ rx := by
        dsimp only [rx]
        rw [le_div_iff₀ ha]
        nlinarith
      have hv_le : v ≤ ry := by
        dsimp only [ry]
        rw [le_div_iff₀ hb]
        nlinarith
      dsimp only [box_s]
      refine ⟨?_, ?_⟩
      · dsimp only [u] at hu_le
        cases hs0 : s 0 <;> simp only [hs0, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] at hu_le ⊢
        · exact ⟨by linarith, hpbox.1.2⟩
        · exact ⟨hpbox.1.1, hu_le⟩
      · dsimp only [v] at hv_le
        cases hs1 : s 1 <;> simp only [hs1, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] at hv_le ⊢
        · exact ⟨by linarith, hpbox.2.2⟩
        · exact ⟨hpbox.2.1, hv_le⟩
    have hvol_box : MeasureTheory.volume box_s = ENNReal.ofReal (rx * ry) := by
      dsimp only [box_s]
      rw [volume_axisBox]
      have hdx : (if s 0 then rx else a) - (if s 0 then 0 else a - rx) = rx := by
        cases s 0 <;> simp
      have hdy : (if s 1 then ry else b) - (if s 1 then 0 else b - ry) = ry := by
        cases s 1 <;> simp
      rw [hdx, hdy, ENNReal.ofReal_mul hrx_nn]
    calc
      rectUniformMeasure a b {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)}
          ≤ rectUniformMeasure a b box_s := MeasureTheory.measure_mono hinc
      _ ≤ (ENNReal.ofReal (a * b))⁻¹ * MeasureTheory.volume box_s := rectUniformMeasure_apply_le
      _ = (ENNReal.ofReal (a * b))⁻¹ * ENNReal.ofReal (rx * ry) := by rw [hvol_box]
      _ = ENNReal.ofReal (4 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) := by
        rw [← ENNReal.ofReal_inv_of_pos (mul_pos ha hb),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (mul_pos ha hb)))]
        congr 1
        dsimp only [rx, ry]
        have ha0 : a ≠ 0 := ne_of_gt ha
        have hb0 : b ≠ 0 := ne_of_gt hb
        calc
          (a * b)⁻¹ * (2 * D * Δ / a * (2 * D * Δ / b))
              = 4 * D ^ 2 / (a ^ 2 * b ^ 2) * Δ ^ 2 := by field_simp [ha0, hb0]; ring
          _ = 4 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2 := by rw [hD_sq]
  calc
    rectUniformMeasure a b (cornerShell a b Δ)
        ≤ rectUniformMeasure a b
            (⋃ s ∈ (Finset.univ : Finset (Fin 2 → Bool)),
              {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)}) :=
      MeasureTheory.measure_mono hsub
    _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin 2 → Bool)),
          rectUniformMeasure a b {p ∈ rectBox a b | D - Δ ≤ dist p (rectCorner a b s)} :=
      MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin 2 → Bool)),
          ENNReal.ofReal (4 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) :=
      Finset.sum_le_sum fun s _ ↦ hsingle s
    _ = 4 * ENNReal.ofReal (4 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    _ = ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ ^ 2) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

private lemma rectUniformMeasure_dist_gt_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Fin 2 → Bool) :
    rectUniformMeasure a b {p | t * Real.sqrt (a ^ 2 + b ^ 2) < dist p (rectCorner a b s)} ≤
      ENNReal.ofReal (1 - t ^ 2) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  let subBox : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (if s 0 then (1 - t) * a else 0) (if s 0 then a else t * a) ∧
         p 1 ∈ Set.Icc (if s 1 then (1 - t) * b else 0) (if s 1 then b else t * b)}
  have hsub_rect : subBox ⊆ rectBox a b := by
    intro p hp
    rw [mem_rectBox_iff]
    refine ⟨?_, ?_⟩
    · cases hs0 : s 0 <;> simp only [subBox, Set.mem_ofPred_eq, hs0, ↓reduceIte,
        Bool.false_eq_true, Set.mem_Icc] at hp
      · exact ⟨hp.1.1, by nlinarith [hp.1.2]⟩
      · exact ⟨by nlinarith [hp.1.1], hp.1.2⟩
    · cases hs1 : s 1 <;> simp only [subBox, Set.mem_ofPred_eq, hs1, ↓reduceIte,
        Bool.false_eq_true, Set.mem_Icc] at hp
      · exact ⟨hp.2.1, by nlinarith [hp.2.2]⟩
      · exact ⟨by nlinarith [hp.2.1], hp.2.2⟩
  have hsub_ball : subBox ⊆ {p | dist p (rectCorner a b s) ≤ t * Real.sqrt (a ^ 2 + b ^ 2)} := by
    intro p hp
    rw [Set.mem_ofPred_eq, ← distSq_le_iff_le_sqrt (by positivity), distSq_fin2,
      rectCorner, mkE2_apply_zero, mkE2_apply_one]
    have hx : (p 0 - if s 0 then a else 0) ^ 2 ≤ (t * a) ^ 2 := by
      cases hs0 : s 0 <;> simp only [subBox, Set.mem_ofPred_eq, hs0, ↓reduceIte,
        Bool.false_eq_true, Set.mem_Icc] at hp ⊢
      · nlinarith [hp.1.1, hp.1.2]
      · nlinarith [hp.1.1, hp.1.2]
    have hy : (p 1 - if s 1 then b else 0) ^ 2 ≤ (t * b) ^ 2 := by
      cases hs1 : s 1 <;> simp only [subBox, Set.mem_ofPred_eq, hs1, ↓reduceIte,
        Bool.false_eq_true, Set.mem_Icc] at hp ⊢
      · nlinarith [hp.2.1, hp.2.2]
      · nlinarith [hp.2.1, hp.2.2]
    have hD : (t * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = (t * a) ^ 2 + (t * b) ^ 2 := by
      calc
        (t * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = t ^ 2 * Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by ring
        _ = t ^ 2 * (a ^ 2 + b ^ 2) := by rw [Real.sq_sqrt (by positivity)]
        _ = (t * a) ^ 2 + (t * b) ^ 2 := by ring
    linarith
  have hmeas_subBox : MeasurableSet subBox := by
    have h0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    exact (measurableSet_Icc.preimage h0).inter (measurableSet_Icc.preimage h1)
  have hvol_subBox : rectUniformMeasure a b subBox = ENNReal.ofReal (t ^ 2) := by
    rw [rectUniformMeasure_apply hmeas_subBox, Set.inter_eq_left.mpr hsub_rect]
    dsimp only [subBox]
    rw [volume_axisBox]
    have hdx : (if s 0 then a else t * a) - (if s 0 then (1 - t) * a else 0) = t * a := by
      cases s 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
    have hdy : (if s 1 then b else t * b) - (if s 1 then (1 - t) * b else 0) = t * b := by
      cases s 1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
    rw [hdx, hdy, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_inv_of_pos (mul_pos ha hb),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (mul_pos ha hb)))]
    congr 1
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    field_simp [ha0, hb0]
  have hcompl :
      {p | t * Real.sqrt (a ^ 2 + b ^ 2) < dist p (rectCorner a b s)} ⊆ subBoxᶜ := by
    intro p hp hmem
    have hle : dist p (rectCorner a b s) ≤ t * Real.sqrt (a ^ 2 + b ^ 2) := hsub_ball hmem
    exact not_le.mpr hp hle
  calc
    rectUniformMeasure a b {p | t * Real.sqrt (a ^ 2 + b ^ 2) < dist p (rectCorner a b s)}
        ≤ rectUniformMeasure a b subBoxᶜ := MeasureTheory.measure_mono hcompl
    _ = 1 - rectUniformMeasure a b subBox := MeasureTheory.prob_compl_eq_one_sub hmeas_subBox
    _ = 1 - ENNReal.ofReal (t ^ 2) := by rw [hvol_subBox]
    _ = ENNReal.ofReal (1 - t ^ 2) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (sq_nonneg t)]

private lemma integral_four_t_cubed_one_sub_sq_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, 4 * (1 - t ^ 2) ^ m * t ^ 3 = 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  let G : ℝ → ℝ := fun t ↦
    2 * (1 - t ^ 2) ^ (m + 2) / ((m : ℝ) + 2) - 2 * (1 - t ^ 2) ^ (m + 1) / ((m : ℝ) + 1)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (4 * (1 - t ^ 2) ^ m * t ^ 3) t := by
    intro t _
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      convert h1 using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x ^ 2) ^ (m + 2) / ((m : ℝ) + 2))
        (2 * (((m + 2 : ℕ) : ℝ) * (1 - t ^ 2) ^ (m + 1) * (-2 * t)) / ((m : ℝ) + 2)) t := by
      have hpow := (hasDerivAt_pow (m + 2) (1 - t ^ 2)).comp t hbase
      have hmul := HasDerivAt.const_mul 2 hpow
      exact HasDerivAt.div_const hmul ((m : ℝ) + 2)
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x ^ 2) ^ (m + 1) / ((m : ℝ) + 1))
        (2 * (((m + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ m * (-2 * t)) / ((m : ℝ) + 1)) t := by
      have hpow := (hasDerivAt_pow (m + 1) (1 - t ^ 2)).comp t hbase
      have hmul := HasDerivAt.const_mul 2 hpow
      exact HasDerivAt.div_const hmul ((m : ℝ) + 1)
    convert hd2.sub hd1 using 1
    push_cast
    field_simp [hm1, hm2]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 4 * (1 - t ^ 2) ^ m * t ^ 3)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  have h1 : (1 - (1 : ℝ) ^ 2) ^ (m + 2) = 0 := by
    rw [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _)]
  have h2 : (1 - (1 : ℝ) ^ 2) ^ (m + 1) = 0 := by
    rw [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _)]
  rw [h1, h2]
  simp only [mul_zero, zero_div, sub_self, zero_sub, zero_pow (by decide : 2 ≠ 0), sub_zero,
    one_pow, mul_one]
  field_simp [hm1, hm2]
  ring

private lemma integral_two_t_one_sub_sq_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, 2 * (1 - t ^ 2) ^ m * t = 1 / ((m : ℝ) + 1) := by
  let H : ℝ → ℝ := fun t ↦ -(1 - t ^ 2) ^ (m + 1) / ((m : ℝ) + 1)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (2 * (1 - t ^ 2) ^ m * t) t := by
    intro t _
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      convert h1 using 1
      ring
    have hpow := (hasDerivAt_pow (m + 1) (1 - t ^ 2)).comp t hbase
    have hneg := HasDerivAt.neg hpow
    have hd := HasDerivAt.div_const hneg ((m : ℝ) + 1)
    have hH : H = fun x ↦ (-(fun y : ℝ ↦ y ^ (m + 1)) ∘ fun y : ℝ ↦ 1 - y ^ 2) x /
        ((m : ℝ) + 1) := rfl
    rw [hH]
    convert hd using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [hm1]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 * (1 - t ^ 2) ^ m * t)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [H]
  have h1 : (1 - (1 : ℝ) ^ 2) ^ (m + 1) = 0 := by
    rw [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _)]
  rw [h1]
  simp only [neg_zero, zero_div, zero_sub, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow,
    neg_div, neg_neg]

private lemma lintegral_minNormDist_pow_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ι : Type*} [Fintype ι] (hne : Nonempty ι) (s : Fin 2 → Bool) (p : ℕ) (hp : 0 < p) :
    let μ := MeasureTheory.Measure.pi fun _ : ι ↦ rectUniformMeasure a b
    let D := Real.sqrt (a ^ 2 + b ^ 2)
    let f : (ι → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne)
        (fun k ↦ dist (z k) (rectCorner a b s)) / D
    ∫⁻ z, ENNReal.ofReal (f z ^ p) ∂μ ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, (p : ℝ) * (1 - t ^ 2) ^ Fintype.card ι * t ^ (p - 1)) := by
  intro μ D f
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  have : MeasureTheory.IsProbabilityMeasure μ := by
    dsimp only [μ]; infer_instance
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hf_nn : ∀ z, 0 ≤ f z := by
    intro z
    refine div_nonneg ?_ (le_of_lt hD_pos)
    exact Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg
  have hf_meas : Measurable f := by
    refine Measurable.div_const ?_ D
    exact measurable_finset_inf' _ fun k _ ↦
      (continuous_id.dist continuous_const).measurable.comp (measurable_pi_apply k)
  have hf_rpow : (fun z ↦ ENNReal.ofReal (f z ^ p)) =
      fun z ↦ ENNReal.ofReal (f z ^ (p : ℝ)) := by
    ext z; rw [Real.rpow_natCast]
  rw [hf_rpow, MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hf_nn) hf_meas.aemeasurable (Nat.cast_pos.mpr hp)]
  have htail_ge1 : ∀ t : ℝ, 1 ≤ t → μ {z | t < f z} = 0 := by
    intro t ht
    have hae := ae_forall_mem_rectBox ha hb ι
    refine MeasureTheory.measure_mono_null (t := {z | ¬ ∀ k : ι, z k ∈ rectBox a b}) ?_ ?_
    · intro z hz hbox
      rw [Set.mem_ofPred_eq] at hz
      have hfz_le1 : f z ≤ 1 := by
        dsimp only [f]
        rw [div_le_one hD_pos]
        obtain ⟨k₀⟩ := hne
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ k₀)) ?_
        rw [rectCorner_eq_AABB_corner (le_of_lt ha) (le_of_lt hb)]
        have hbox' : z k₀ ∈ (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).box := by
          rw [AABB.mem_box_iff, Fin.forall_fin_two, AABB.rect_lo_zero, AABB.rect_hi_zero,
            AABB.rect_lo_one, AABB.rect_hi_one]
          exact mem_rectBox_iff.mp (hbox k₀)
        have hdiag := (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).dist_le_diagLength_of_mem_box
          hbox' ((AABB.rect a b (le_of_lt ha) (le_of_lt hb)).corner_mem_box s)
        have hd_eq : (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).diagLength = D := by
          dsimp only [D]
          have hsq : (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).diagSq = a ^ 2 + b ^ 2 := by
            rw [AABB.diagSq_eq_sum, Fin.sum_univ_two, AABB.rect_side_zero, AABB.rect_side_one]
          have : (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).diagLength ^ 2 = a ^ 2 + b ^ 2 := by
            rw [AABB.diagLength_sq, hsq]
          calc
            (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).diagLength
                = Real.sqrt ((AABB.rect a b (le_of_lt ha) (le_of_lt hb)).diagLength ^ 2) :=
              (Real.sqrt_sq (AABB.diagLength_nonneg _)).symm
            _ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [this]
        rwa [hd_eq] at hdiag
      linarith
    · exact MeasureTheory.ae_iff.mp hae
  have htail_lt1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      μ {z | t < f z} ≤ ENNReal.ofReal ((1 - t ^ 2) ^ Fintype.card ι) := by
    intro t ht
    have hset : {z | t < f z} =
        Set.pi Set.univ fun _ : ι ↦ {x | t * D < dist x (rectCorner a b s)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, f]
      rw [lt_div_iff₀ hD_pos, Finset.lt_inf'_iff]
      simp
    rw [hset, MeasureTheory.Measure.pi_pi]
    calc
      ∏ _k : ι, rectUniformMeasure a b {x | t * D < dist x (rectCorner a b s)}
          ≤ ∏ _k : ι, ENNReal.ofReal (1 - t ^ 2) :=
        Finset.prod_le_prod fun _ _ ↦
          rectUniformMeasure_dist_gt_le ha hb (le_of_lt ht.1) ht.2 s
      _ = ENNReal.ofReal (1 - t ^ 2) ^ Fintype.card ι := by simp
      _ = ENNReal.ofReal ((1 - t ^ 2) ^ Fintype.card ι) :=
        (ENNReal.ofReal_pow (by nlinarith [ht.1, ht.2]) _).symm
  have hsplit :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {z | t < f z} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {z | t < f z} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h
        by_cases h1 : t ≤ 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (not_le.mp h1)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
      rw [Set.disjoint_left]
      intro t h1 h2; exact not_le.mpr h2 h1.2
    rw [hunion, MeasureTheory.lintegral_union measurableSet_Ioi hdisj]
    have hzero : ∫⁻ t in Set.Ioi (1 : ℝ),
        μ {z | t < f z} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) = 0 := by
      rw [MeasureTheory.lintegral_eq_zero_iff']
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        rw [htail_ge1 t (le_of_lt ht), zero_mul]
        rfl
      · refine AEMeasurable.mul ?_ ?_
        · have hanti : Antitone (fun t : ℝ ↦ μ {z | t < f z}) := fun t₁ t₂ ht ↦
            MeasureTheory.measure_mono fun z hz ↦ lt_of_le_of_lt ht hz
          exact hanti.measurable.aemeasurable
        · exact (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
    rw [hzero, add_zero]
  rw [hsplit]
  have hle_lint :
      ENNReal.ofReal (p : ℝ) *
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {z | t < f z} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((p : ℝ) * (1 - t ^ 2) ^ Fintype.card ι * t ^ (p - 1)) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hpow_eq : t ^ ((p : ℝ) - 1) = t ^ (p - 1) := by
      rw [← Nat.cast_one, ← Nat.cast_sub (Nat.succ_le_of_lt hp), Real.rpow_natCast]
    have h1 := htail_lt1 t ht
    calc
      ENNReal.ofReal (p : ℝ) * (μ {z | t < f z} * ENNReal.ofReal (t ^ ((p : ℝ) - 1)))
          ≤ ENNReal.ofReal (p : ℝ) *
              (ENNReal.ofReal ((1 - t ^ 2) ^ Fintype.card ι) * ENNReal.ofReal (t ^ (p - 1))) := by
        rw [hpow_eq]
        exact mul_le_mul_right (mul_le_mul_left h1 _) _
      _ = ENNReal.ofReal ((p : ℝ) * (1 - t ^ 2) ^ Fintype.card ι * t ^ (p - 1)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (by nlinarith [ht.1, ht.2]) _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg p), mul_assoc]
  refine le_trans hle_lint ?_
  have hint_fn : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (p : ℝ) * (1 - t ^ 2) ^ Fintype.card ι * t ^ (p - 1)) (Set.Ioc 0 1)
      MeasureTheory.volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fn]
  · rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 : 0 ≤ t := le_of_lt ht.1
    positivity

/-! ### Leave-One-Out and Leave-Two-Out Expected Survivor Bounds -/

private lemma cornerMin_gap_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) {pts : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ k : Fin N, pts k ∈ rectBox a b)
    {I : Finset (Fin N)} (hI : I.Nonempty) :
    let r3 := I.inf' hI fun k ↦ dist (pts k) (rectCorner a b Quadrant.q3.toSign)
    let r1 := I.inf' hI fun k ↦ dist (pts k) (rectCorner a b Quadrant.q1.toSign)
    ∀ i : Fin N, i ∈ initialSurvivors hN pts →
      pts i ∈ cornerShell a b (2 * (r3 + r1)) := by
  intro r3 r1 i hi
  set D := Real.sqrt (a ^ 2 + b ^ 2)
  set B := AABB.ofPts hN pts
  have hB_in_R : ∀ p, p ∈ B.box → p ∈ (AABB.rect a b (le_of_lt ha) (le_of_lt hb)).box := by
    intro p hp
    rw [AABB.mem_box_iff, Fin.forall_fin_two, AABB.rect_lo_zero, AABB.rect_hi_zero,
      AABB.rect_lo_one, AABB.rect_hi_one]
    have hp0 := AABB.mem_box_iff.mp hp 0
    have hp1 := AABB.mem_box_iff.mp hp 1
    have hlo0 : 0 ≤ B.lo 0 := by
      rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun k _ ↦ (mem_rectBox_iff.mp (hbox k)).1.1
    have hhi0 : B.hi 0 ≤ a := by
      rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun k _ ↦ (mem_rectBox_iff.mp (hbox k)).1.2
    have hlo1 : 0 ≤ B.lo 1 := by
      rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun k _ ↦ (mem_rectBox_iff.mp (hbox k)).2.1
    have hhi1 : B.hi 1 ≤ b := by
      rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun k _ ↦ (mem_rectBox_iff.mp (hbox k)).2.2
    exact ⟨⟨le_trans hlo0 hp0.1, le_trans hp0.2 hhi0⟩,
      ⟨le_trans hlo1 hp1.1, le_trans hp1.2 hhi1⟩⟩
  let i3 := argminFin hN (fun k ↦ distSq (pts k) (B.quadrantCorner .q3))
  let i1 := argminFin hN (fun k ↦ distSq (pts k) (B.quadrantCorner .q1))
  have hdist_p3 : dist (pts i3) (rectCorner a b Quadrant.q3.toSign) ≤ 2 * r3 := by
    have hle_all : ∀ k ∈ I,
        dist (pts i3) (rectCorner a b Quadrant.q3.toSign) ≤
          2 * dist (pts k) (rectCorner a b Quadrant.q3.toSign) := by
      intro k _
      have hk := mem_rectBox_iff.mp (hbox k)
      have hlo0 : 0 ≤ B.lo 0 := by
        rw [AABB.ofPts_lo_eq_inf']
        exact Finset.le_inf' _ _ fun l _ ↦ (mem_rectBox_iff.mp (hbox l)).1.1
      have hlo1 : 0 ≤ B.lo 1 := by
        rw [AABB.ofPts_lo_eq_inf']
        exact Finset.le_inf' _ _ fun l _ ↦ (mem_rectBox_iff.mp (hbox l)).2.1
      have hk0 : B.lo 0 ≤ pts k 0 := AABB.ofPts_lo_le hN pts k 0
      have hk1 : B.lo 1 ≤ pts k 1 := AABB.ofPts_lo_le hN pts k 1
      have hstep1 : dist (pts i3) (B.quadrantCorner .q3) ≤
          dist (pts k) (B.quadrantCorner .q3) :=
        distSq_le_distSq_iff.mp (argminFin_le hN (fun l ↦ distSq (pts l) (B.quadrantCorner .q3)) k)
      have hstep2 : dist (pts k) (B.quadrantCorner .q3) ≤
          dist (pts k) (rectCorner a b Quadrant.q3.toSign) := by
        rw [← distSq_le_distSq_iff, distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply, rectCorner, mkE2_apply_zero, mkE2_apply_one]
        simp only [Quadrant.toSign_q3_zero, Quadrant.toSign_q3_one, Bool.false_eq_true, ↓reduceIte]
        nlinarith
      have hstep3 : dist (B.quadrantCorner .q3) (rectCorner a b Quadrant.q3.toSign) ≤
          dist (pts k) (rectCorner a b Quadrant.q3.toSign) := by
        rw [← distSq_le_distSq_iff, distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply, rectCorner, mkE2_apply_zero, mkE2_apply_one]
        simp only [Quadrant.toSign_q3_zero, Quadrant.toSign_q3_one, Bool.false_eq_true, ↓reduceIte]
        nlinarith
      calc
        dist (pts i3) (rectCorner a b Quadrant.q3.toSign)
            ≤ dist (pts i3) (B.quadrantCorner .q3) +
                dist (B.quadrantCorner .q3) (rectCorner a b Quadrant.q3.toSign) :=
          dist_triangle _ _ _
        _ ≤ dist (pts k) (rectCorner a b Quadrant.q3.toSign) +
              dist (pts k) (rectCorner a b Quadrant.q3.toSign) :=
          add_le_add (le_trans hstep1 hstep2) hstep3
        _ = 2 * dist (pts k) (rectCorner a b Quadrant.q3.toSign) := by ring
    obtain ⟨k, hkI, hk_eq⟩ := Finset.exists_mem_eq_inf' hI
      (fun k ↦ dist (pts k) (rectCorner a b Quadrant.q3.toSign))
    have h := hle_all k hkI
    dsimp only [r3]
    rwa [hk_eq]
  have hdist_p1 : dist (pts i1) (rectCorner a b Quadrant.q1.toSign) ≤ 2 * r1 := by
    have hle_all : ∀ k ∈ I,
        dist (pts i1) (rectCorner a b Quadrant.q1.toSign) ≤
          2 * dist (pts k) (rectCorner a b Quadrant.q1.toSign) := by
      intro k _
      have hk := mem_rectBox_iff.mp (hbox k)
      have hhi0 : B.hi 0 ≤ a := by
        rw [AABB.ofPts_hi_eq_sup']
        exact Finset.sup'_le _ _ fun l _ ↦ (mem_rectBox_iff.mp (hbox l)).1.2
      have hhi1 : B.hi 1 ≤ b := by
        rw [AABB.ofPts_hi_eq_sup']
        exact Finset.sup'_le _ _ fun l _ ↦ (mem_rectBox_iff.mp (hbox l)).2.2
      have hk0 : pts k 0 ≤ B.hi 0 := AABB.le_ofPts_hi hN pts k 0
      have hk1 : pts k 1 ≤ B.hi 1 := AABB.le_ofPts_hi hN pts k 1
      have hstep1 : dist (pts i1) (B.quadrantCorner .q1) ≤
          dist (pts k) (B.quadrantCorner .q1) :=
        distSq_le_distSq_iff.mp (argminFin_le hN (fun l ↦ distSq (pts l) (B.quadrantCorner .q1)) k)
      have hstep2 : dist (pts k) (B.quadrantCorner .q1) ≤
          dist (pts k) (rectCorner a b Quadrant.q1.toSign) := by
        rw [← distSq_le_distSq_iff, distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply, rectCorner, mkE2_apply_zero, mkE2_apply_one]
        simp only [Quadrant.toSign_q1_zero, Quadrant.toSign_q1_one, ↓reduceIte]
        nlinarith
      have hstep3 : dist (B.quadrantCorner .q1) (rectCorner a b Quadrant.q1.toSign) ≤
          dist (pts k) (rectCorner a b Quadrant.q1.toSign) := by
        rw [← distSq_le_distSq_iff, distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply, rectCorner, mkE2_apply_zero, mkE2_apply_one]
        simp only [Quadrant.toSign_q1_zero, Quadrant.toSign_q1_one, ↓reduceIte]
        nlinarith
      calc
        dist (pts i1) (rectCorner a b Quadrant.q1.toSign)
            ≤ dist (pts i1) (B.quadrantCorner .q1) +
                dist (B.quadrantCorner .q1) (rectCorner a b Quadrant.q1.toSign) :=
          dist_triangle _ _ _
        _ ≤ dist (pts k) (rectCorner a b Quadrant.q1.toSign) +
              dist (pts k) (rectCorner a b Quadrant.q1.toSign) :=
          add_le_add (le_trans hstep1 hstep2) hstep3
        _ = 2 * dist (pts k) (rectCorner a b Quadrant.q1.toSign) := by ring
    obtain ⟨k, hkI, hk_eq⟩ := Finset.exists_mem_eq_inf' hI
      (fun k ↦ dist (pts k) (rectCorner a b Quadrant.q1.toSign))
    have h := hle_all k hkI
    dsimp only [r1]
    rwa [hk_eq]
  have hdiag_eq :
      dist (rectCorner a b Quadrant.q3.toSign) (rectCorner a b Quadrant.q1.toSign) = D := by
    rw [← sqrt_distSq, distSq_fin2, rectCorner, rectCorner]
    simp only [Quadrant.toSign_q3_zero, Quadrant.toSign_q3_one, Quadrant.toSign_q1_zero,
      Quadrant.toSign_q1_one, Bool.false_eq_true, ↓reduceIte, mkE2_apply_zero, mkE2_apply_one,
      zero_sub, neg_sq]
    rfl
  have hdist_i3_i1 : D - 2 * (r3 + r1) ≤ dist (pts i3) (pts i1) := by
    have htri := dist_triangle4 (rectCorner a b Quadrant.q3.toSign) (pts i3) (pts i1)
      (rectCorner a b Quadrant.q1.toSign)
    rw [hdiag_eq, dist_comm (rectCorner a b Quadrant.q3.toSign) (pts i3)] at htri
    linarith
  have hd0_ge : dist (pts i3) (pts i1) ≤ Real.sqrt (initialDistSq hN pts) := by
    have hsq := distSq_cornerMin_le_initialDistSq hN pts .q3 .q1
    calc
      dist (pts i3) (pts i1) = Real.sqrt (distSq (pts i3) (pts i1)) := (sqrt_distSq _ _).symm
      _ ≤ Real.sqrt (initialDistSq hN pts) := Real.sqrt_le_sqrt hsq
  rw [mem_initialSurvivors_iff] at hi
  have hi_dist : Real.sqrt (initialDistSq hN pts) ≤
      dist (pts i) (B.oppositeCorner (B.orthantSign (pts i))) := by
    calc
      Real.sqrt (initialDistSq hN pts)
          ≤ Real.sqrt (distSq (pts i) (B.oppositeCorner (B.orthantSign (pts i)))) :=
        Real.sqrt_le_sqrt hi
      _ = dist (pts i) (B.oppositeCorner (B.orthantSign (pts i))) := sqrt_distSq _ _
  set R := AABB.rect a b (le_of_lt ha) (le_of_lt hb)
  have hR_le := R.dist_le_oppositeCorner_of_mem_box
    (hB_in_R _ (AABB.pts_mem_box_ofPts hN pts i))
    (hB_in_R _ (B.corner_mem_box (fun m ↦ !(B.orthantSign (pts i) m))))
  rw [← B.oppositeCorner_eq_corner] at hR_le
  refine ⟨hbox i, fun m ↦ !(R.orthantSign (pts i) m), ?_⟩
  rw [rectCorner_eq_AABB_corner (le_of_lt ha) (le_of_lt hb), ← R.oppositeCorner_eq_corner]
  linarith

private lemma inf'_filter_eq_inf'_subtype {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (hne : Nonempty {k : Fin N // ¬ p k}) (hI : (Finset.univ.filter fun k ↦ ¬ p k).Nonempty)
    (f : Fin N → ℝ) (g : {k : Fin N // ¬ p k} → ℝ)
    (hfg : ∀ l : {k : Fin N // ¬ p k}, f l.1 = g l) :
    (Finset.univ.filter fun k ↦ ¬ p k).inf' hI f =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) g := by
  apply le_antisymm
  · exact Finset.le_inf' (Finset.univ_nonempty_iff.mpr hne) _ fun l _ ↦ by
      rw [← hfg l]
      exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ l.1, l.2⟩)
  · exact Finset.le_inf' hI _ fun l hl ↦ by
      have hnl : ¬ p l := (Finset.mem_filter.mp hl).2
      rw [hfg ⟨l, hnl⟩]
      exact Finset.inf'_le g (Finset.mem_univ ⟨l, hnl⟩)

private lemma pair_survivor_prob_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN0 : 0 < N) (hN : 3 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    rectUniformPi a b N
      ({pts | i ∈ initialSurvivors hN0 pts} ∩ {pts | j ∈ initialSurvivors hN0 pts}) ≤
      ENNReal.ofReal (131072 * (a / b + b / a) ^ 4 / ((N : ℝ) * ((N : ℝ) - 1))) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  set D := Real.sqrt (a ^ 2 + b ^ 2)
  have hD_sq : D ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let p : Fin N → Prop := fun k ↦ k = i ∨ k = j
  let I : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬ p k
  have hcard_p : Fintype.card {k : Fin N // p k} = 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter p) = {i, j} := by
      ext k; simp [p]
    rw [hfilt, Finset.card_pair hij]
  have hcard_notp : Fintype.card {k : Fin N // ¬ p k} = N - 2 := by
    have hsum := Fintype.card_subtype_compl p
    rw [Fintype.card_fin, hcard_p] at hsum
    exact hsum
  have hne_notp : Nonempty {k : Fin N // ¬ p k} := by
    rw [← Fintype.card_pos_iff, hcard_notp]; omega
  have hI_ne : I.Nonempty := by
    obtain ⟨⟨k, hk⟩⟩ := hne_notp
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let S3 : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne_notp)
      (fun k ↦ dist (z k) (rectCorner a b Quadrant.q3.toSign)) / D
  let S1 : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne_notp)
      (fun k ↦ dist (z k) (rectCorner a b Quadrant.q1.toSign)) / D
  let Δ : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun z ↦ 2 * D * (S3 z + S1 z)
  have hS3_nn : ∀ z, 0 ≤ S3 z := fun z ↦
    div_nonneg (Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg) (le_of_lt hD_pos)
  have hS1_nn : ∀ z, 0 ≤ S1 z := fun z ↦
    div_nonneg (Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg) (le_of_lt hD_pos)
  let E : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    (⋂ k : Fin N, (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ pts k) ⁻¹' rectBox a b) ∩
      ({pts | i ∈ initialSurvivors hN0 pts} ∩ {pts | j ∈ initialSurvivors hN0 pts})
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.iInter fun k ↦
      (measurableSet_rectBox a b).preimage (measurable_pi_apply k)).inter
      ((measurableSet_mem_initialSurvivors hN0 i).inter (measurableSet_mem_initialSurvivors hN0 j))
  have hmeas_eq :
      rectUniformPi a b N
          ({pts | i ∈ initialSurvivors hN0 pts} ∩ {pts | j ∈ initialSurvivors hN0 pts}) =
        rectUniformPi a b N E := by
    refine MeasureTheory.measure_congr ?_
    filter_upwards [ae_forall_mem_rectBox_pi ha hb N] with pts hbox
    exact ⟨fun h ↦ ⟨Set.mem_iInter.mpr hbox, h⟩, fun h ↦ h.2⟩
  rw [hmeas_eq, rectUniformPi_apply_eq_lintegral_split ha hb p hE_meas]
  have hfiber : ∀ z : {k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2),
      MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} ≤
        ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) ^ 2 := by
    intro z
    have hsub :
        {y : {k : Fin N // p k} → EuclideanSpace ℝ (Fin 2) |
          (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} ⊆
          Set.pi Set.univ (fun _ : {k : Fin N // p k} ↦ cornerShell a b (Δ z)) := by
      intro y hy k _
      set pts := (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) p).symm (y, z)
      have hpts_z : ∀ l : {k : Fin N // ¬ p k}, pts l.1 = z l := fun l ↦ by
        change (if h : p l.1 then y ⟨l.1, h⟩ else z ⟨l.1, h⟩) = z l
        simp [l.2]
      have hpts_y : ∀ l : {k : Fin N // p k}, pts l.1 = y l := fun l ↦ by
        change (if h : p l.1 then y ⟨l.1, h⟩ else z ⟨l.1, h⟩) = y l
        simp [l.2]
      have hr3_eq : I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign)) =
          D * S3 z := by
        dsimp only [S3]
        rw [mul_div_cancel₀ _ (ne_of_gt hD_pos)]
        exact inf'_filter_eq_inf'_subtype p hne_notp hI_ne
          (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign))
          (fun l ↦ dist (z l) (rectCorner a b Quadrant.q3.toSign))
          fun l ↦ congrArg (dist · _) (hpts_z l)
      have hr1_eq : I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign)) =
          D * S1 z := by
        dsimp only [S1]
        rw [mul_div_cancel₀ _ (ne_of_gt hD_pos)]
        exact inf'_filter_eq_inf'_subtype p hne_notp hI_ne
          (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign))
          (fun l ↦ dist (z l) (rectCorner a b Quadrant.q1.toSign))
          fun l ↦ congrArg (dist · _) (hpts_z l)
      have hΔ_eq : 2 * (I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign)) +
          I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign))) = Δ z := by
        rw [hr3_eq, hr1_eq]; dsimp only [Δ]; ring
      have hmem : k.1 ∈ initialSurvivors hN0 pts := by
        rcases k.2 with hk | hk
        · rw [hk]; exact hy.2.1
        · rw [hk]; exact hy.2.2
      have hbox_y : ∀ l : Fin N, pts l ∈ rectBox a b := fun l ↦ Set.mem_iInter.mp hy.1 l
      have hshell := cornerMin_gap_bound ha hb hN0 hbox_y hI_ne k.1 hmem
      rw [hΔ_eq, hpts_y k] at hshell
      exact hshell
    calc
      MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
          {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
          ≤ MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
              (Set.pi Set.univ fun _ : {k : Fin N // p k} ↦ cornerShell a b (Δ z)) :=
        MeasureTheory.measure_mono hsub
      _ = ∏ _k : {k : Fin N // p k}, rectUniformMeasure a b (cornerShell a b (Δ z)) :=
        MeasureTheory.Measure.pi_pi _ _
      _ = rectUniformMeasure a b (cornerShell a b (Δ z)) ^ 2 := by
        simp [hcard_p]
      _ ≤ ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) ^ 2 :=
        pow_le_pow_left' (rectUniformMeasure_cornerShell_le ha hb
          (mul_nonneg (by positivity) (add_nonneg (hS3_nn z) (hS1_nn z)))) 2
  set C := (64 * (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2)) ^ 2 * 8
  have hC_nn : 0 ≤ C := by positivity
  have hpw : ∀ z,
      ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) ^ 2 ≤
        ENNReal.ofReal C * (ENNReal.ofReal (S3 z ^ 4) + ENNReal.ofReal (S1 z ^ 4)) := by
    intro z
    rw [← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (pow_nonneg (hS3_nn z) 4) (pow_nonneg (hS1_nn z) 4),
      ← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (S3 z + S1 z) ^ 4 ≤ 8 * (S3 z ^ 4 + S1 z ^ 4) := by
      have hid : 8 * (S3 z ^ 4 + S1 z ^ 4) - (S3 z + S1 z) ^ 4 =
          (S3 z - S1 z) ^ 2 * (7 * (S3 z ^ 2 + S1 z ^ 2) + 10 * (S3 z * S1 z)) := by ring
      have hnn : 0 ≤ (S3 z - S1 z) ^ 2 * (7 * (S3 z ^ 2 + S1 z ^ 2) + 10 * (S3 z * S1 z)) :=
        mul_nonneg (sq_nonneg _)
          (by nlinarith [hS3_nn z, hS1_nn z, sq_nonneg (S3 z), sq_nonneg (S1 z)])
      linarith
    have hrew : (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) ^ 2 =
        (64 * (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2)) ^ 2 * (S3 z + S1 z) ^ 4 := by
      dsimp only [Δ]
      have hD4 : D ^ 4 = (a ^ 2 + b ^ 2) ^ 2 := by
        calc
          D ^ 4 = (D ^ 2) ^ 2 := by ring
          _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [hD_sq]
      calc
        (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * (2 * D * (S3 z + S1 z)) ^ 2) ^ 2
            = (64 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2)) ^ 2 * D ^ 4 * (S3 z + S1 z) ^ 4 := by ring
        _ = (64 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2)) ^ 2 * (a ^ 2 + b ^ 2) ^ 2 *
              (S3 z + S1 z) ^ 4 := by rw [hD4]
        _ = (64 * (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2)) ^ 2 * (S3 z + S1 z) ^ 4 := by ring
    rw [hrew]
    dsimp only [C]
    nlinarith [sq_nonneg (64 * (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2))]
  have hS3_m : Measurable (fun z ↦ ENNReal.ofReal (S3 z ^ 4)) :=
    (((measurable_finset_inf' _ fun k _ ↦
      (continuous_id.dist continuous_const).measurable.comp
        (measurable_pi_apply k)).div_const D).pow_const 4).ennreal_ofReal
  have hS1_m : Measurable (fun z ↦ ENNReal.ofReal (S1 z ^ 4)) :=
    (((measurable_finset_inf' _ fun k _ ↦
      (continuous_id.dist continuous_const).measurable.comp
        (measurable_pi_apply k)).div_const D).pow_const 4).ennreal_ofReal
  have hm3 := lintegral_minNormDist_pow_le ha hb hne_notp Quadrant.q3.toSign 4 (by decide)
  have hm1 := lintegral_minNormDist_pow_le ha hb hne_notp Quadrant.q1.toSign 4 (by decide)
  have hint4 : ∫ t in (0 : ℝ)..1,
      (4 : ℝ) * (1 - t ^ 2) ^ Fintype.card {k : Fin N // ¬ p k} * t ^ (4 - 1) =
      2 / (((N : ℝ) - 1) * (N : ℝ)) := by
    have h := integral_four_t_cubed_one_sub_sq_pow (Fintype.card {k : Fin N // ¬ p k})
    rw [hcard_notp] at h ⊢
    have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hcast] at h
    convert h using 1
    ring
  dsimp only at hm3 hm1
  simp only [Nat.cast_ofNat] at hm3 hm1
  rw [hint4] at hm3 hm1
  calc
    ∫⁻ z, MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
        ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b)
        ≤ ∫⁻ z, ENNReal.ofReal C * (ENNReal.ofReal (S3 z ^ 4) + ENNReal.ofReal (S1 z ^ 4))
            ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b) :=
      MeasureTheory.lintegral_mono fun z ↦ le_trans (hfiber z) (hpw z)
    _ = ENNReal.ofReal C *
          ((∫⁻ z, ENNReal.ofReal (S3 z ^ 4)
              ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b)) +
           (∫⁻ z, ENNReal.ofReal (S1 z ^ 4)
              ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦
                rectUniformMeasure a b))) := by
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        MeasureTheory.lintegral_add_left hS3_m]
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (2 / (((N : ℝ) - 1) * (N : ℝ))) +
           ENNReal.ofReal (2 / (((N : ℝ) - 1) * (N : ℝ)))) :=
      mul_le_mul_right (add_le_add hm3 hm1) _
    _ = ENNReal.ofReal (131072 * (a / b + b / a) ^ 4 / ((N : ℝ) * ((N : ℝ) - 1))) := by
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC_nn]
      congr 1
      dsimp only [C]
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hb0 : b ≠ 0 := ne_of_gt hb
      have hratio : (a ^ 2 + b ^ 2) / (a * b) = a / b + b / a := by
        field_simp [ha0, hb0]
      have hC_eq : (64 * (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2)) ^ 2 * 8 =
          32768 * (a / b + b / a) ^ 4 := by
        rw [← hratio]
        field_simp [ha0, hb0]
        ring
      rw [hC_eq]
      field_simp [ne_of_gt hN1, ne_of_gt hNpos]
      ring

private lemma single_survivor_prob_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN0 : 0 < N) (hN : 2 ≤ N) (i : Fin N) :
    rectUniformPi a b N {pts | i ∈ initialSurvivors hN0 pts} ≤
      ENNReal.ofReal (256 * (a / b + b / a) ^ 2 / (N : ℝ)) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  set D := Real.sqrt (a ^ 2 + b ^ 2)
  have hD_sq : D ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let p : Fin N → Prop := fun k ↦ k = i
  let I : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬ p k
  have hcard_p : Fintype.card {k : Fin N // p k} = 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter p) = {i} := by ext k; simp [p]
    rw [hfilt, Finset.card_singleton]
  have hcard_notp : Fintype.card {k : Fin N // ¬ p k} = N - 1 := by
    have hsum := Fintype.card_subtype_compl p
    rw [Fintype.card_fin, hcard_p] at hsum
    exact hsum
  have hne_notp : Nonempty {k : Fin N // ¬ p k} := by
    rw [← Fintype.card_pos_iff, hcard_notp]; omega
  have hI_ne : I.Nonempty := by
    obtain ⟨⟨k, hk⟩⟩ := hne_notp
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let S3 : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne_notp)
      (fun k ↦ dist (z k) (rectCorner a b Quadrant.q3.toSign)) / D
  let S1 : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne_notp)
      (fun k ↦ dist (z k) (rectCorner a b Quadrant.q1.toSign)) / D
  let Δ : ({k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun z ↦ 2 * D * (S3 z + S1 z)
  have hS3_nn : ∀ z, 0 ≤ S3 z := fun z ↦
    div_nonneg (Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg) (le_of_lt hD_pos)
  have hS1_nn : ∀ z, 0 ≤ S1 z := fun z ↦
    div_nonneg (Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg) (le_of_lt hD_pos)
  let E : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    (⋂ k : Fin N, (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ pts k) ⁻¹' rectBox a b) ∩
      {pts | i ∈ initialSurvivors hN0 pts}
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.iInter fun k ↦
      (measurableSet_rectBox a b).preimage (measurable_pi_apply k)).inter
      (measurableSet_mem_initialSurvivors hN0 i)
  have hmeas_eq :
      rectUniformPi a b N {pts | i ∈ initialSurvivors hN0 pts} = rectUniformPi a b N E := by
    refine MeasureTheory.measure_congr ?_
    filter_upwards [ae_forall_mem_rectBox_pi ha hb N] with pts hbox
    exact ⟨fun h ↦ ⟨Set.mem_iInter.mpr hbox, h⟩, fun h ↦ h.2⟩
  rw [hmeas_eq, rectUniformPi_apply_eq_lintegral_split ha hb p hE_meas]
  have hfiber : ∀ z : {k : Fin N // ¬ p k} → EuclideanSpace ℝ (Fin 2),
      MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} ≤
        ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) := by
    intro z
    have hsub :
        {y : {k : Fin N // p k} → EuclideanSpace ℝ (Fin 2) |
          (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E} ⊆
          Set.pi Set.univ (fun _ : {k : Fin N // p k} ↦ cornerShell a b (Δ z)) := by
      intro y hy k _
      set pts := (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 2)) p).symm (y, z)
      have hpts_z : ∀ l : {k : Fin N // ¬ p k}, pts l.1 = z l := fun l ↦ by
        change (if h : p l.1 then y ⟨l.1, h⟩ else z ⟨l.1, h⟩) = z l
        simp [l.2]
      have hpts_y : ∀ l : {k : Fin N // p k}, pts l.1 = y l := fun l ↦ by
        change (if h : p l.1 then y ⟨l.1, h⟩ else z ⟨l.1, h⟩) = y l
        simp [l.2]
      have hr3_eq : I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign)) =
          D * S3 z := by
        dsimp only [S3]
        rw [mul_div_cancel₀ _ (ne_of_gt hD_pos)]
        exact inf'_filter_eq_inf'_subtype p hne_notp hI_ne
          (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign))
          (fun l ↦ dist (z l) (rectCorner a b Quadrant.q3.toSign))
          fun l ↦ congrArg (dist · _) (hpts_z l)
      have hr1_eq : I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign)) =
          D * S1 z := by
        dsimp only [S1]
        rw [mul_div_cancel₀ _ (ne_of_gt hD_pos)]
        exact inf'_filter_eq_inf'_subtype p hne_notp hI_ne
          (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign))
          (fun l ↦ dist (z l) (rectCorner a b Quadrant.q1.toSign))
          fun l ↦ congrArg (dist · _) (hpts_z l)
      have hΔ_eq : 2 * (I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q3.toSign)) +
          I.inf' hI_ne (fun l ↦ dist (pts l) (rectCorner a b Quadrant.q1.toSign))) = Δ z := by
        rw [hr3_eq, hr1_eq]; dsimp only [Δ]; ring
      have hmem : k.1 ∈ initialSurvivors hN0 pts := by
        have hk : k.1 = i := k.2
        rw [hk]; exact hy.2
      have hbox_y : ∀ l : Fin N, pts l ∈ rectBox a b := fun l ↦ Set.mem_iInter.mp hy.1 l
      have hshell := cornerMin_gap_bound ha hb hN0 hbox_y hI_ne k.1 hmem
      rw [hΔ_eq, hpts_y k] at hshell
      exact hshell
    calc
      MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
          {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
          ≤ MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
              (Set.pi Set.univ fun _ : {k : Fin N // p k} ↦ cornerShell a b (Δ z)) :=
        MeasureTheory.measure_mono hsub
      _ = ∏ _k : {k : Fin N // p k}, rectUniformMeasure a b (cornerShell a b (Δ z)) :=
        MeasureTheory.Measure.pi_pi _ _
      _ = rectUniformMeasure a b (cornerShell a b (Δ z)) := by simp
      _ ≤ ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) :=
        rectUniformMeasure_cornerShell_le ha hb
          (mul_nonneg (by positivity) (add_nonneg (hS3_nn z) (hS1_nn z)))
  set C := 128 * (a / b + b / a) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hpw : ∀ z,
      ENNReal.ofReal (16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (S3 z ^ 2) + ENNReal.ofReal (S1 z ^ 2)) := by
    intro z
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hC_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (S3 z + S1 z) ^ 2 ≤ 2 * (S3 z ^ 2 + S1 z ^ 2) := by
      nlinarith [sq_nonneg (S3 z - S1 z)]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hratio : (a ^ 2 + b ^ 2) / (a * b) = a / b + b / a := by field_simp [ha0, hb0]
    have hrew : 16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * Δ z ^ 2 =
        64 * (a / b + b / a) ^ 2 * (S3 z + S1 z) ^ 2 := by
      dsimp only [Δ]
      rw [← hratio]
      calc
        16 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * (2 * D * (S3 z + S1 z)) ^ 2
            = 64 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * D ^ 2 * (S3 z + S1 z) ^ 2 := by ring
        _ = 64 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) * (a ^ 2 + b ^ 2) * (S3 z + S1 z) ^ 2 := by
          rw [hD_sq]
        _ = 64 * ((a ^ 2 + b ^ 2) / (a * b)) ^ 2 * (S3 z + S1 z) ^ 2 := by
          field_simp [ha0, hb0]
    rw [hrew]
    dsimp only [C]
    nlinarith [sq_nonneg (a / b + b / a)]
  have hS3_m : Measurable (fun z ↦ ENNReal.ofReal (S3 z ^ 2)) :=
    (((measurable_finset_inf' _ fun k _ ↦
      (continuous_id.dist continuous_const).measurable.comp
        (measurable_pi_apply k)).div_const D).pow_const 2).ennreal_ofReal
  have hS1_m : Measurable (fun z ↦ ENNReal.ofReal (S1 z ^ 2)) :=
    (((measurable_finset_inf' _ fun k _ ↦
      (continuous_id.dist continuous_const).measurable.comp
        (measurable_pi_apply k)).div_const D).pow_const 2).ennreal_ofReal
  have hm3 := lintegral_minNormDist_pow_le ha hb hne_notp Quadrant.q3.toSign 2 (by decide)
  have hm1 := lintegral_minNormDist_pow_le ha hb hne_notp Quadrant.q1.toSign 2 (by decide)
  have hint2 : ∫ t in (0 : ℝ)..1,
      (2 : ℝ) * (1 - t ^ 2) ^ Fintype.card {k : Fin N // ¬ p k} * t ^ (2 - 1) = 1 / (N : ℝ) := by
    have h := integral_two_t_one_sub_sq_pow (Fintype.card {k : Fin N // ¬ p k})
    rw [hcard_notp] at h ⊢
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast] at h
    simpa only [Nat.reduceSub, pow_one, sub_add_cancel] using h
  dsimp only at hm3 hm1
  simp only [Nat.cast_ofNat] at hm3 hm1
  rw [hint2] at hm3 hm1
  rw [show (Subtype.fintype p : Fintype {k : Fin N // p k}) = Fintype.subtypeEq i from
    Subsingleton.elim _ _]
  calc
    ∫⁻ z, MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
        ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b)
        ≤ ∫⁻ z, ENNReal.ofReal C * (ENNReal.ofReal (S3 z ^ 2) + ENNReal.ofReal (S1 z ^ 2))
            ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b) :=
      MeasureTheory.lintegral_mono fun z ↦ le_trans (hfiber z) (hpw z)
    _ = ENNReal.ofReal C *
          ((∫⁻ z, ENNReal.ofReal (S3 z ^ 2)
              ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b)) +
           (∫⁻ z, ENNReal.ofReal (S1 z ^ 2)
              ∂(MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦
                rectUniformMeasure a b))) := by
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        MeasureTheory.lintegral_add_left hS3_m]
    _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (1 / (N : ℝ)) + ENNReal.ofReal (1 / (N : ℝ))) :=
      mul_le_mul_right (add_le_add hm3 hm1) _
    _ = ENNReal.ofReal (256 * (a / b + b / a) ^ 2 / (N : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC_nn]
      congr 1
      dsimp only [C]
      ring

private lemma ratio_sum_ge_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a / b + b / a := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have hab : 0 < a * b := mul_pos ha hb
  have hrew : a / b + b / a - 2 = (a - b) ^ 2 / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  have hnn : 0 ≤ (a - b) ^ 2 / (a * b) := div_nonneg h (le_of_lt hab)
  linarith

private lemma card_lt_pairs {N : ℕ} (S : Finset (Fin N)) :
    ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card = S.card * (S.card - 1) / 2 := by
  have hdisj :
      Disjoint ((S ×ˢ S).filter fun p ↦ p.1 < p.2)
        ((S ×ˢ S).filter fun p ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hswap :
      ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card =
        ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hdiag : ((S ×ˢ S).filter fun p ↦ p.1 = p.2).card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.symm.trans (heq.trans hp₂.2))
    · intro i hi
      exact ⟨(i, i), by simp [hi], rfl⟩
  have hunion :
      S ×ˢ S =
        (((S ×ˢ S).filter fun p ↦ p.1 < p.2) ∪
          ((S ×ˢ S).filter fun p ↦ p.2 < p.1)) ∪
          ((S ×ˢ S).filter fun p ↦ p.1 = p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
      · exact Or.inl (Or.inr ⟨hp, h3⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj2 :
      Disjoint
        (((S ×ˢ S).filter fun p ↦ p.1 < p.2) ∪ ((S ×ˢ S).filter fun p ↦ p.2 < p.1))
        ((S ×ˢ S).filter fun p ↦ p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h | h <;> exact ne_of_lt h.2 (by simp [h2.2])
  have htot := congrArg Finset.card hunion
  rw [Finset.card_product, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj, hswap, hdiag] at htot
  cases hm : S.card with
  | zero =>
    rw [hm] at htot
    simp only [mul_zero] at htot
    omega
  | succ k =>
    rw [hm] at htot
    have hmul : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by ring
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    omega

/-- **Expected Constant Surviving-Point Count (`O(1)`)** (`paper.md`, Section 5, Table 2 & Fig. 6):
for any rectangle `[0, a] × [0, b]` (`a, b > 0`) and any `N ≥ 1`, the expected number of points
surviving Step 3 pruning is bounded by a constant `256 * (a / b + b / a)²` independent of `N`. -/
public theorem expected_initialSurvivors_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) :
    ∫ pts, ((initialSurvivors hN pts).card : ℝ) ∂(rectUniformPi a b N) ≤
      256 * (a / b + b / a) ^ 2 := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  have hratio := ratio_sum_ge_two ha hb
  have hmeas : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      ((initialSurvivors hN pts).card : ℝ)) :=
    measurable_finset_card_of_mem (measurableSet_mem_initialSurvivors hN)
  by_cases hN2 : 2 ≤ N
  · rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hmeas.aestronglyMeasurable]
    have hsum_eq :
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal ((initialSurvivors hN pts).card : ℝ)) =
          fun pts ↦ ∑ i : Fin N,
            Set.indicator {pts' | i ∈ initialSurvivors hN pts'}
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) pts := by
      ext pts
      have hcard : (initialSurvivors hN pts).card =
          ∑ i : Fin N, if i ∈ initialSurvivors hN pts then 1 else 0 := by simp
      rw [hcard, Nat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ initialSurvivors hN pts <;> simp [Set.indicator, hi]
    have hlint_le :
        ∫⁻ pts, ENNReal.ofReal ((initialSurvivors hN pts).card : ℝ) ∂(rectUniformPi a b N) ≤
          ENNReal.ofReal (256 * (a / b + b / a) ^ 2) := by
      rw [hsum_eq, MeasureTheory.lintegral_finsetSum Finset.univ fun i _ ↦
        show Measurable
            (Set.indicator {pts' | i ∈ initialSurvivors hN pts'}
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)) from
          measurable_const.indicator (measurableSet_mem_initialSurvivors hN i)]
      calc
        ∑ i : Fin N, ∫⁻ pts,
            Set.indicator {pts' | i ∈ initialSurvivors hN pts'}
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) pts
            ∂(rectUniformPi a b N)
            = ∑ i : Fin N, rectUniformPi a b N {pts | i ∈ initialSurvivors hN pts} := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.lintegral_indicator_one (measurableSet_mem_initialSurvivors hN i)]
        _ ≤ ∑ _i : Fin N, ENNReal.ofReal (256 * (a / b + b / a) ^ 2 / (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ single_survivor_prob_le ha hb hN hN2 i
        _ = ENNReal.ofReal (256 * (a / b + b / a) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
    calc
      (∫⁻ pts, ENNReal.ofReal ((initialSurvivors hN pts).card : ℝ) ∂(rectUniformPi a b N)).toReal
          ≤ (ENNReal.ofReal (256 * (a / b + b / a) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      _ = 256 * (a / b + b / a) ^ 2 := ENNReal.toReal_ofReal (by positivity)
  · have hN1 : N = 1 := by omega
    have hbound : ∀ pts : Fin N → EuclideanSpace ℝ (Fin 2),
        ((initialSurvivors hN pts).card : ℝ) ≤ 256 * (a / b + b / a) ^ 2 := by
      intro pts
      have hcard : (initialSurvivors hN pts).card ≤ 1 := by
        have hsub := Finset.card_le_card (Finset.subset_univ (initialSurvivors hN pts))
        simpa only [Finset.card_univ, Fintype.card_fin, hN1] using hsub
      have hc : ((initialSurvivors hN pts).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      nlinarith
    have hint : MeasureTheory.Integrable
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ ((initialSurvivors hN pts).card : ℝ))
        (rectUniformPi a b N) := by
      refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable
        (256 * (a / b + b / a) ^ 2) (Filter.Eventually.of_forall fun pts ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hbound pts
    calc
      ∫ pts, ((initialSurvivors hN pts).card : ℝ) ∂(rectUniformPi a b N)
          ≤ ∫ _pts, (256 * (a / b + b / a) ^ 2 : ℝ) ∂(rectUniformPi a b N) :=
        MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) hbound
      _ = 256 * (a / b + b / a) ^ 2 := by simp

/-- **Expected Constant Surviving-Pairs Count (`O(1)`)**: for any rectangle `[0, a] × [0, b]`
(`a, b > 0`) and any `N ≥ 1`, the expected number of surviving unordered pairs
`|Ω_rem| * (|Ω_rem| - 1) / 2` is bounded by `65536 * (a / b + b / a)⁴`, independent of `N`. -/
public theorem expected_initialSurvivor_pairs_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) :
    ∫ pts, (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ)
        ∂(rectUniformPi a b N) ≤
      65536 * (a / b + b / a) ^ 4 := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  have hratio := ratio_sum_ge_two ha hb
  have hmeas : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ)) :=
    measurable_nat_div2_of_card (measurableSet_mem_initialSurvivors hN)
  by_cases hN3 : 3 ≤ N
  · rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hmeas.aestronglyMeasurable]
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hcard_pairs : pairs.card = N * (N - 1) / 2 := by
      have h := card_lt_pairs (Finset.univ : Finset (Fin N))
      have huniv : ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))) =
          Finset.univ := by ext p; simp
      simpa only [huniv, Finset.card_univ, Fintype.card_fin] using h
    have hsum_eq :
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal
              (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) :
                ℝ)) =
          fun pts ↦ ∑ p ∈ pairs,
            Set.indicator
              ({pts' | p.1 ∈ initialSurvivors hN pts'} ∩ {pts' | p.2 ∈ initialSurvivors hN pts'})
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) pts := by
      ext pts
      set S := initialSurvivors hN pts
      have hpair_card :
          S.card * (S.card - 1) / 2 =
            (pairs.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S).card := by
        have hfilt_eq :
            ((S ×ˢ S).filter fun p ↦ p.1 < p.2) =
              pairs.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S := by
          ext p
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          tauto
        rw [← hfilt_eq, card_lt_pairs S]
      rw [hpair_card, Finset.card_filter, Nat.cast_sum,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 ∈ initialSurvivors hN pts ∧ p.2 ∈ initialSurvivors hN pts
      · have hpS : p.1 ∈ S ∧ p.2 ∈ S := hp
        simp [Set.indicator, hpS, hp.1, hp.2]
      · have hpS : ¬ (p.1 ∈ S ∧ p.2 ∈ S) := hp
        simp only [hpS, ↓reduceIte, Nat.cast_zero, ENNReal.ofReal_zero]
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hp ⟨hmem.1, hmem.2⟩
    have hlint_le :
        ∫⁻ pts, ENNReal.ofReal
            (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ)
            ∂(rectUniformPi a b N) ≤
          ENNReal.ofReal (65536 * (a / b + b / a) ^ 4) := by
      rw [hsum_eq, MeasureTheory.lintegral_finsetSum pairs fun p _ ↦
        show Measurable
            (Set.indicator
              ({pts' | p.1 ∈ initialSurvivors hN pts'} ∩ {pts' | p.2 ∈ initialSurvivors hN pts'})
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)) from
          measurable_const.indicator
            ((measurableSet_mem_initialSurvivors hN p.1).inter
              (measurableSet_mem_initialSurvivors hN p.2))]
      calc
        ∑ p ∈ pairs, ∫⁻ pts,
            Set.indicator
              ({pts' | p.1 ∈ initialSurvivors hN pts'} ∩ {pts' | p.2 ∈ initialSurvivors hN pts'})
              (1 : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞) pts ∂(rectUniformPi a b N)
            = ∑ p ∈ pairs, rectUniformPi a b N
                ({pts | p.1 ∈ initialSurvivors hN pts} ∩
                  {pts | p.2 ∈ initialSurvivors hN pts}) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [MeasureTheory.lintegral_indicator_one
            ((measurableSet_mem_initialSurvivors hN p.1).inter
              (measurableSet_mem_initialSurvivors hN p.2))]
        _ ≤ ∑ _p ∈ pairs,
              ENNReal.ofReal (131072 * (a / b + b / a) ^ 4 / ((N : ℝ) * ((N : ℝ) - 1))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          exact pair_survivor_prob_le ha hb hN hN3 p.1 p.2 (ne_of_lt hlt)
        _ = ENNReal.ofReal (65536 * (a / b + b / a) ^ 4) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_pairs]
          rw [← ENNReal.ofReal_natCast (N * (N - 1) / 2),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have heven : 2 ∣ N * (N - 1) := by
            rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (k + k - 1), by ring⟩
            · exact ⟨(2 * k + 1) * k, by simp; ring⟩
          have hdiv : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
            have hmul : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N - 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel heven
            have hsub : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hN1 : (N : ℝ) - 1 ≠ 0 := by
            have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            linarith
          rw [hdiv]
          field_simp [hNpos, hN1]
          ring
    calc
      (∫⁻ pts, ENNReal.ofReal
          (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ)
          ∂(rectUniformPi a b N)).toReal
          ≤ (ENNReal.ofReal (65536 * (a / b + b / a) ^ 4)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      _ = 65536 * (a / b + b / a) ^ 4 := ENNReal.toReal_ofReal (by positivity)
  · have hNle2 : N ≤ 2 := by omega
    have hbound : ∀ pts : Fin N → EuclideanSpace ℝ (Fin 2),
        (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ) ≤
          65536 * (a / b + b / a) ^ 4 := by
      intro pts
      have hcard : (initialSurvivors hN pts).card ≤ 2 := by
        have hsub := Finset.card_le_card (Finset.subset_univ (initialSurvivors hN pts))
        simp only [Finset.card_univ, Fintype.card_fin] at hsub
        omega
      have hpair :
          (initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 ≤ 1 := by
        have hmul := Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)
        exact Nat.div_le_of_le_mul (by omega)
      have hc :
          (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ) ≤
          1 := by exact_mod_cast hpair
      have h2 : (4 : ℝ) ≤ (a / b + b / a) ^ 2 := by nlinarith
      have h4 : (16 : ℝ) ≤ (a / b + b / a) ^ 4 := by nlinarith
      linarith
    have hint : MeasureTheory.Integrable
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
          (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ))
        (rectUniformPi a b N) := by
      refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable
        (65536 * (a / b + b / a) ^ 4) (Filter.Eventually.of_forall fun pts ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hbound pts
    calc
      ∫ pts, (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ)
          ∂(rectUniformPi a b N)
          ≤ ∫ _pts, (65536 * (a / b + b / a) ^ 4 : ℝ) ∂(rectUniformPi a b N) :=
        MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) hbound
      _ = 65536 * (a / b + b / a) ^ 4 := by simp

/-! ### Headline Expected `O(N)` Complexity Theorem (`paper.md`, Sections 1, 4, 5) -/

/-- **Non-Asymptotic Expected Linear Complexity of Algorithm 2**:
for any non-degenerate rectangle `[0, a] × [0, b] ⊂ ℝ²` (`a, b > 0`) and any `N : ℕ`, the
expected number of `distance_2` evaluations performed by Algorithm 2 on `N` i.i.d. uniform
points in `[0, a] × [0, b]` satisfies
`E[fastMaxDistComparisons] ≤ 11 * N + 72 + 65536 * (a / b + b / a)⁴`. -/
public theorem fastMaxDistComparisons_expected_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(rectUniformPi a b N) ≤
      11 * (N : ℝ) + 72 + 65536 * (a / b + b / a) ^ 4 := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : (fun pts : Fin 0 → EuclideanSpace ℝ (Fin 2) ↦
        (fastMaxDistComparisons pts : ℝ)) = fun _ ↦ 0 := by
      ext pts; simp [fastMaxDistComparisons_zero]
    rw [hzero, MeasureTheory.integral_zero]
    positivity
  · have hint_pairs : MeasureTheory.Integrable
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
          (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) : ℝ))
        (rectUniformPi a b N) := by
      refine MeasureTheory.Integrable.of_bound
        (measurable_nat_div2_of_card (measurableSet_mem_initialSurvivors hN)).aestronglyMeasurable
        ((N * (N - 1) / 2 : ℕ) : ℝ) (Filter.Eventually.of_forall fun pts ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hSN : (initialSurvivors hN pts).card ≤ N := by
        have hsub := Finset.card_le_card (Finset.subset_univ (initialSurvivors hN pts))
        simpa only [Finset.card_univ, Fintype.card_fin] using hsub
      exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul hSN (Nat.sub_le_sub_right hSN 1))
    have hpw : ∀ pts : Fin N → EuclideanSpace ℝ (Fin 2),
        (fastMaxDistComparisons pts : ℝ) ≤
          (11 * (N : ℝ) + 72) +
            (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) :
              ℝ) := by
      intro pts
      have h := fastMaxDistComparisons_le_linear_add_pairs hN pts
      have hcast :
          ((fastMaxDistComparisons pts : ℕ) : ℝ) ≤
            ((11 * N + 72 +
              (initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) :
                ℝ) :=
        Nat.cast_le.mpr h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    calc
      ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(rectUniformPi a b N)
          ≤ ∫ pts, ((11 * (N : ℝ) + 72) +
              (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) :
                ℝ)) ∂(rectUniformPi a b N) :=
        MeasureTheory.integral_mono (integrable_fastMaxDistComparisons ha hb N)
          ((MeasureTheory.integrable_const _).add hint_pairs) hpw
      _ = (11 * (N : ℝ) + 72) +
            ∫ pts,
              (((initialSurvivors hN pts).card * ((initialSurvivors hN pts).card - 1) / 2 : ℕ) :
                ℝ) ∂(rectUniformPi a b N) := by
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) hint_pairs,
          MeasureTheory.integral_const]
        simp
      _ ≤ 11 * (N : ℝ) + 72 + 65536 * (a / b + b / a) ^ 4 := by
        linarith [expected_initialSurvivor_pairs_le ha hb hN]

/-- **Headline Theorem: `O_exp(N)` Expected Linear Complexity of Skala's Algorithm**
(`paper.md`, Title, Abstract, Sections 1, 4, and 5):
for any non-degenerate rectangle `[0, a] × [0, b] ⊂ ℝ²` (`a, b > 0`), the expected number of
`distance_2` evaluations performed by Algorithm 2 on `N` i.i.d. uniformly distributed points is
`O(N)` as `N → ∞`. -/
public theorem fastMaxDist_expected_complexity_isBigO_linear {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(rectUniformPi a b N))
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨11 + 72 + 65536 * (a / b + b / a) ^ 4, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hnn : 0 ≤ ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(rectUniformPi a b N) :=
    MeasureTheory.integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg N)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle := fastMaxDistComparisons_expected_le ha hb N
  have hc_nn : 0 ≤ 72 + 65536 * (a / b + b / a) ^ 4 := by positivity
  nlinarith

/-- Expected `distance_2` evaluation count is invariant under translating `[0, a] × [0, b]` to any
axis-aligned rectangle `[x₀, x₀ + a] × [y₀, y₀ + b]` (`a, b > 0`). -/
public theorem fastMaxDistComparisons_expected_eq_shifted {x₀ y₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(shiftedRectUniformPi x₀ y₀ a b N) =
      ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(rectUniformPi a b N) := by
  rw [shiftedRectUniformPi_eq_map_translate ha hb N]
  have hmeas_map : Measurable
      (fun (pts : Fin N → EuclideanSpace ℝ (Fin 2)) i ↦ pts i + mkE2 x₀ y₀) :=
    (continuous_pi fun i ↦ (continuous_apply i).add continuous_const).measurable
  rw [MeasureTheory.integral_map hmeas_map.aemeasurable
    (measurable_fastMaxDistComparisons N).aestronglyMeasurable]
  congr 1
  ext pts
  simp only [fastMaxDistComparisons_translate]

/-- **Expected `O(N)` Complexity on Axis-Aligned Rectangles `[x₀, x₀ + a] × [y₀, y₀ + b]`**
(covering centered intervals `[-a/2, a/2] × [-b/2, b/2]` as in `paper.md`, Section 2, line 69):
for any `x₀, y₀ : ℝ` and `a, b > 0`, the expected comparison count on `N` i.i.d. uniform points is
`O(N)` as `N → ∞`. -/
public theorem fastMaxDist_expected_complexity_isBigO_linear_shifted (x₀ y₀ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ ∫ pts, (fastMaxDistComparisons pts : ℝ) ∂(shiftedRectUniformPi x₀ y₀ a b N))
      (fun N : ℕ ↦ (N : ℝ)) := by
  simpa only [fastMaxDistComparisons_expected_eq_shifted ha hb] using
    fastMaxDist_expected_complexity_isBigO_linear ha hb

end

end Papers.arxiv_2209_01543
