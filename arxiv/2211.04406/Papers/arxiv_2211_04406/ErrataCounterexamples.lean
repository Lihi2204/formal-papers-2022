module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.GaussianLowerBound
public import Papers.arxiv_2211_04406.PlotkinBound
public import Papers.arxiv_2211_04406.SphericalImproved
public import Papers.arxiv_2211_04406.SphericalKhinchin

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2211_04406.EliasBassalygo
import Papers.arxiv_2211_04406.SpherePackingReduction

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module provides compiling counterexamples on genuine Euclidean and probabilistic carriers
satisfying all standing assumptions of `arXiv:2211.04406` for the seven compiled-TeX statement
discrepancies documented in `README.md#formalization-notes`, together with concrete
intended-domain non-vacuity witnesses for multiple packings and the finite-`L` capacity bounds,
all proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».erratum_compare_lb_gaussian_counterexample`: counterexample to the
  `+ 1` sign discrepancy in `\label{eqn:compare-lb-gaussian}` at `L = 2, P = 2, N = 1`.
- `Papers.«arxiv-2211.04406».erratum_avgrad_listdec_cap_large_bdd_counterexample`: counterexample
  to `\label{thm:avgrad-listdec-cap-large-bdd}` for `N > P` (`P = 1, N = 2`).
- `Papers.«arxiv-2211.04406».erratum_reduction_noise_counterexample`,
  `Papers.«arxiv-2211.04406».erratum_reduction_noise_existential_counterexample`,
  `Papers.«arxiv-2211.04406».erratum_reduction_rate_counterexample`,
  `Papers.«arxiv-2211.04406».erratum_reduction_rate_existential_counterexample`: counterexamples to
  the printed noise `nN / (N + 1)` and finite-`n` rate preservation in
  `\label{thm:reduction-ball-to-spherical}`.
- `Papers.«arxiv-2211.04406».erratum_rand_cod_expurg_counterexample`: counterexample to the
  reversed exponent inequalities in `\label{thm:rand-cod-expurg}`.
- `Papers.«arxiv-2211.04406».erratum_khinchin_spherical_p_one`,
  `Papers.«arxiv-2211.04406».erratum_khinchin_ball_p_one`: counterexamples at `p = 1` to the
  `1 ≤ p < ∞` range in `\label{thm:khinchin-spherical}` and `\label{thm:khinchin-ball}`.
- `Papers.«arxiv-2211.04406».erratum_bound_ramsey_number_counterexample`: counterexample at
  `N = 1, M = 3` to `\label{thm:bound-ramsey-number}`.
- `Papers.«arxiv-2211.04406».erratum_plotkin_obtuse_alpha_counterexample`: counterexample at
  `α = 3π / 4` to the `0 < α < π` range in `\label{thm:plotkin}`.
- `Papers.«arxiv-2211.04406».nonvacuous_bounded_multiple_packing_witness`,
  `Papers.«arxiv-2211.04406».nonvacuous_capacity_bounds_ordered`: intended-domain non-vacuity
  witnesses at `P = 4, N = 1, L = 3`.

## Source correspondence

Corresponds to the compiled statements `\label{eqn:compare-lb-gaussian}`,
`\label{thm:avgrad-listdec-cap-large-bdd}`, `\label{thm:reduction-ball-to-spherical}`,
`\label{thm:rand-cod-expurg}`, `\label{thm:khinchin-spherical}`, `\label{thm:khinchin-ball}`,
`\label{thm:bound-ramsey-number}`, and `\label{thm:plotkin}` of `arXiv:2211.04406`.

## Formalization Notes

All seven compiled-TeX discrepancies in `arXiv:2211.04406` are verified by counterexamples in this
module and documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti.Probability
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Private Helper Lemmas -/

private lemma avgRadSq_pair_eq {n : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x = (1 / 4 : ℝ) * ‖x 0 - x 1‖ ^ 2 := by
  rw [avgRadSq_eq_pairwise_dist_sq (by decide : 1 ≤ 2)]
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  rw [hoff, Finset.sum_pair (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0)),
    norm_sub_rev (x 1) (x 0)]
  norm_num
  ring

private lemma chebRadSq_pair_eq {n : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    chebRadSq x = (1 / 4 : ℝ) * ‖x 0 - x 1‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine chebRadSq_le_of_forall_norm_sub_sq_le (by decide : 1 ≤ 2)
      (y := (1 / 2 : ℝ) • (x 0 + x 1)) fun i ↦ ?_
    fin_cases i
    · change ‖x 0 - (1 / 2 : ℝ) • (x 0 + x 1)‖ ^ 2 ≤ _
      have hdiff : x 0 - (1 / 2 : ℝ) • (x 0 + x 1) = (1 / 2 : ℝ) • (x 0 - x 1) := by
        rw [smul_add, smul_sub, sub_add_eq_sub_sub]
        module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      norm_num
    · change ‖x 1 - (1 / 2 : ℝ) • (x 0 + x 1)‖ ^ 2 ≤ _
      have hdiff : x 1 - (1 / 2 : ℝ) • (x 0 + x 1) = (-(1 / 2 : ℝ)) • (x 0 - x 1) := by
        rw [smul_add, smul_sub, sub_add_eq_sub_sub]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      norm_num
  · rw [← avgRadSq_pair_eq x]
    exact avgRadSq_le_chebRadSq (by decide : 1 ≤ 2) x

private lemma isBoundedMultiplePacking_antipodal_pair {n : ℕ} {P N r : ℝ} (hN : 0 ≤ N)
    (hrP : r ^ 2 ≤ (n : ℝ) * P) (hrN : (n : ℝ) * N < r ^ 2) (v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = r) :
    IsBoundedMultiplePacking n P N 2 ({-v, v} : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [isBoundedMultiplePacking_iff]
  refine ⟨?_, (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by decide) hN).2 ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff]
    rcases hx with rfl | rfl
    · rw [norm_neg, hv]; exact Real.le_sqrt_of_sq_le hrP
    · rw [hv]; exact Real.le_sqrt_of_sq_le hrP
  · intro x hinj hx
    have h01 : x 0 ≠ x 1 := hinj.ne (by decide)
    have hnorm : ‖x 0 - x 1‖ = 2 * r := by
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · rw [h0, h1, show -v - v = (-2 : ℝ) • v by module, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg zero_le_two, hv]
      · rw [h0, h1, show v - -v = (2 : ℝ) • v by module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg zero_le_two, hv]
      · exact absurd (h0.trans h1.symm) h01
    rw [chebRadSq_pair_eq, hnorm]
    nlinarith

private lemma norm_sub_sq_orthogonal_single {n : ℕ} {c₁ c₂ : ℝ} {i j : Fin n} (hij : i ≠ j) :
    ‖c₁ • EuclideanSpace.single i (1 : ℝ) - c₂ • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      c₁ ^ 2 + c₂ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_zero, mul_zero, mul_zero, mul_zero, sub_zero]

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).encard ≤ ∑ a ∈ s, (f a).encard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma boundedRate_le_of_encard_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hcard : C.encard ≤ k) :
    boundedRate n C ≤ (((n : ℝ)⁻¹ * Real.log (k : ℝ) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  rw [boundedRate_def]
  have hlog : ENNReal.log (ENat.toENNReal C.encard) ≤ (Real.log (k : ℝ) : EReal) := by
    have h1 : ENat.toENNReal C.encard ≤ ENNReal.ofReal (k : ℝ) := by
      simpa [ENNReal.ofReal_natCast] using ENat.toENNReal_mono hcard
    exact (ENNReal.logOrderIso.monotone h1).trans_eq (ENNReal.log_ofReal_of_pos hk_pos)
  induction hl : ENNReal.log (ENat.toENNReal C.encard) using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hn_pos)]
    exact bot_le
  | top =>
    rw [hl] at hlog
    exact absurd hlog (not_le_of_gt (EReal.coe_lt_top _))
  | coe x =>
    rw [hl, EReal.coe_le_coe_iff] at hlog
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hn_pos.le)

private lemma sphere_sqrt_two_subset_eight_balls :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) ⊆
      ⋃ c ∈ ({ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6 / 5, 0],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-6 / 5, 0],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 6 / 5],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -6 / 5],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 1],
               (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, -1] } :
          Finset (EuclideanSpace ℝ (Fin 2))),
        closedBall c (Real.sqrt (9 / 10)) := by
  intro p hp
  rw [mem_sphere_zero_iff_norm] at hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 2 := by
    have h1 := EuclideanSpace.norm_sq_eq p
    rw [hp, Real.sq_sqrt zero_le_two, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hmem_ball : ∀ a b : ℝ, (p 0 - a) ^ 2 + (p 1 - b) ^ 2 ≤ 9 / 10 →
      p ∈ closedBall ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]) (Real.sqrt (9 / 10)) := by
    intro a b hab
    rw [mem_closedBall, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hab
  have hquad : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 2 → 0 ≤ x → 0 ≤ y →
      (x - 6 / 5) ^ 2 + y ^ 2 ≤ 9 / 10 ∨
      x ^ 2 + (y - 6 / 5) ^ 2 ≤ 9 / 10 ∨
      (x - 1) ^ 2 + (y - 1) ^ 2 ≤ 9 / 10 := by
    intro x y hxy hx hy
    by_cases h1 : 2 * y ≤ x
    · left
      have hx2 : 8 / 5 ≤ x ^ 2 := by nlinarith
      have hxge : 6 / 5 ≤ x := by nlinarith
      nlinarith
    · by_cases h2 : 2 * x ≤ y
      · right; left
        have hy2 : 8 / 5 ≤ y ^ 2 := by nlinarith
        have hyge : 6 / 5 ≤ y := by nlinarith
        nlinarith
      · right; right
        push Not at h1 h2
        have hsum2 : (17 / 10 : ℝ) ^ 2 ≤ (x + y) ^ 2 := by nlinarith
        have hsum : 17 / 10 ≤ x + y := by nlinarith
        nlinarith
  rw [Set.mem_iUnion₂]
  rcases le_total 0 (p 0) with hx | hx <;> rcases le_total 0 (p 1) with hy | hy
  · rcases hquad (p 0) (p 1) hsq hx hy with h | h | h
    · exact ⟨_, by simp, hmem_ball (6 / 5) 0 (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 0 (6 / 5) (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 1 1 h⟩
  · rcases hquad (p 0) (-p 1) (by linarith) hx (neg_nonneg.2 hy) with h | h | h
    · exact ⟨_, by simp, hmem_ball (6 / 5) 0 (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 0 (-6 / 5) (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 1 (-1) (by linarith)⟩
  · rcases hquad (-p 0) (p 1) (by linarith) (neg_nonneg.2 hx) hy with h | h | h
    · exact ⟨_, by simp, hmem_ball (-6 / 5) 0 (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 0 (6 / 5) (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball (-1) 1 (by linarith)⟩
  · rcases hquad (-p 0) (-p 1) (by linarith) (neg_nonneg.2 hx) (neg_nonneg.2 hy) with h | h | h
    · exact ⟨_, by simp, hmem_ball (-6 / 5) 0 (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball 0 (-6 / 5) (by linarith)⟩
    · exact ⟨_, by simp, hmem_ball (-1) (-1) (by linarith)⟩

private lemma dirac_pi_measureReal_eq_one {n L : ℕ} {s : Set (Fin L → EuclideanSpace ℝ (Fin n))}
    (h0 : (fun _ : Fin L ↦ (0 : EuclideanSpace ℝ (Fin n))) ∈ s) :
    (Measure.pi (fun _ : Fin L ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin n)))).real s = 1 := by
  let ν := Measure.pi (fun _ : Fin L ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin n)))
  have hsub : Set.univ.pi (fun _ : Fin L ↦ ({0} : Set (EuclideanSpace ℝ (Fin n)))) ⊆ s := by
    intro x hx
    have hxeq : x = fun _ : Fin L ↦ 0 := funext fun i ↦ by
      simpa using hx i (Set.mem_univ i)
    rwa [hxeq]
  have hpi : ν (Set.univ.pi (fun _ : Fin L ↦ ({0} : Set (EuclideanSpace ℝ (Fin n))))) = 1 := by
    dsimp only [ν]
    rw [Measure.pi_pi]
    simp
  have hle : ν s ≤ 1 := by
    calc ν s ≤ ν Set.univ := measure_mono (Set.subset_univ s)
      _ = 1 := measure_univ
  have hge : 1 ≤ ν s := hpi ▸ measure_mono hsub
  rw [Measure.real, le_antisymm hle hge, ENNReal.toReal_one]

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

public section

/-! ### Erratum 1: Sign Typo in `\label{eqn:compare-lb-gaussian}` -/

/-- Counterexample to the `+ 1` sign discrepancy in `\label{eqn:compare-lb-gaussian}` (compiled
line 188 of `arXiv:2211.04406`, vs. `- 1` in `\label{thm:lb-gaussian}`): at the Plotkin threshold
`L = 2, P = 2, N = 1`, `boundedAvgRadCapacity 2 1 2 = 0`, whereas the printed expression evaluates
to `1 > 0`. -/
theorem erratum_compare_lb_gaussian_counterexample :
    boundedAvgRadCapacity 2 1 2 = 0 ∧
      boundedAvgRadCapacity 2 1 2 <
        (((1 / 2 : ℝ) * (Real.log (((2 : ℝ) - 1) * 2 / (2 * 1)) +
          2 * 1 / (((2 : ℝ) - 1) * 2) + 1) : ℝ) : EReal) := by
  have hle : boundedAvgRadCapacity 2 1 2 ≤ 0 := by
    have heb := elias_bassalygo_bounded_avgRad (L := 2) le_rfl (P := 2) (N := 1)
      (by norm_num) one_pos (by norm_num)
    have hzero : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [hzero, Real.log_one] using heb
  have hcap0 : boundedAvgRadCapacity 2 1 2 = 0 :=
    le_antisymm hle (zero_le_boundedAvgRadCapacity le_rfl)
  refine ⟨hcap0, ?_⟩
  rw [hcap0]
  have hval : (1 / 2 : ℝ) * (Real.log (((2 : ℝ) - 1) * 2 / (2 * 1)) +
      2 * 1 / (((2 : ℝ) - 1) * 2) + 1) = 1 := by
    norm_num [Real.log_one]
  rw [hval]
  exact EReal.coe_lt_coe_iff.2 zero_lt_one

/-! ### Erratum 2: Omitted `N ≤ P` Hypothesis in `\label{thm:avgrad-listdec-cap-large-bdd}` -/

/-- Counterexample to `\label{thm:avgrad-listdec-cap-large-bdd}` (compiled line 389 of
`arXiv:2211.04406`), which omits `N ≤ P`: at `P = 1, N = 2`, every finite-`L` average-radius
capacity (`L ≥ 2`) vanishes by the Plotkin bound, so `largeLBoundedAvgRadCapacity 1 2 = 0`, whereas
`(1 / 2) * log (1 / 2) < 0`. -/
theorem erratum_avgrad_listdec_cap_large_bdd_counterexample :
    largeLBoundedAvgRadCapacity 1 2 = 0 ∧
      (((1 / 2 : ℝ) * Real.log (1 / 2) : ℝ) : EReal) < largeLBoundedAvgRadCapacity 1 2 := by
  have hev : ∀ᶠ L : ℕ in Filter.atTop, boundedAvgRadCapacity 1 2 L = (0 : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hNP : ((L : ℝ) - 1) / (L : ℝ) * 1 < 2 := by
      rw [mul_one, div_lt_iff₀ hLpos]
      linarith
    exact (plotkin_boundedCapacity_eq_zero hL one_pos two_pos hNP).2
  have hcap : largeLBoundedAvgRadCapacity 1 2 = 0 := by
    rw [largeLBoundedAvgRadCapacity_def, Filter.limsup_congr hev, Filter.limsup_const]
  refine ⟨hcap, ?_⟩
  rw [hcap, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ### Erratum 3: Noise Parameter Typo and Rate Scaling in
`\label{thm:reduction-ball-to-spherical}` -/

/-- Counterexample to the printed noise parameter `nN / (N + 1)` in
`\label{thm:reduction-ball-to-spherical}` (compiled line 1113 of `arXiv:2211.04406`, vs.
`nN / (n + 1)` derived in line 1145): at `n = 4, L = 2, P = 4, N = 1`, the antipodal code
`C = {-v₀, v₀}` with `v₀ = (5 / 2) • e₀` is a `(4, 1, 1)`-multiple packing, its spherical
augmentation `augmentToSphere 4 4 '' C` satisfies the repaired noise `4 * 1 / (4 + 1) = 4 / 5`,
and it fails the printed noise `4 * 1 / (1 + 1) = 2`. -/
theorem erratum_reduction_noise_counterexample :
    let v₀ : EuclideanSpace ℝ (Fin 4) := (5 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 4) 1
    let C : Set (EuclideanSpace ℝ (Fin 4)) := {-v₀, v₀}
    IsBoundedMultiplePacking 4 4 1 2 C ∧
      ¬ IsBoundedMultiplePacking 5 4 ((4 : ℝ) * 1 / (1 + 1)) 2 (augmentToSphere 4 4 '' C) ∧
      IsBoundedMultiplePacking 5 4 ((4 : ℝ) * 1 / ((4 + 1 : ℕ) : ℝ)) 2
        (augmentToSphere 4 4 '' C) := by
  intro v₀ C
  have hv₀_norm : ‖v₀‖ = 5 / 2 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hC : IsBoundedMultiplePacking 4 4 1 2 C :=
    isBoundedMultiplePacking_antipodal_pair zero_le_one (by norm_num) (by norm_num) v₀ hv₀_norm
  have hred := reduction_ball_to_spherical (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 4)
    zero_le_one hC
  refine ⟨hC, ?_, hred.2.1⟩
  intro hbad
  have hpack := (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by decide)
    (by norm_num : (0 : ℝ) ≤ (4 : ℝ) * 1 / (1 + 1))).1 (isBoundedMultiplePacking_iff.1 hbad).2
  let x : Fin 2 → EuclideanSpace ℝ (Fin 5) :=
    ![augmentToSphere 4 4 (-v₀), augmentToSphere 4 4 v₀]
  have hv_ne : -v₀ ≠ v₀ := by
    intro h
    have h0 : (-v₀) 0 = v₀ 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h
    simp [v₀] at h0
    norm_num at h0
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (augmentToSphere_injective 4 4 hij) hv_ne
    · exact absurd (augmentToSphere_injective 4 4 hij.symm) hv_ne
    · rfl
  have hx_mem : ∀ i : Fin 2, x i ∈ augmentToSphere 4 4 '' C := by
    intro i
    fin_cases i
    · exact ⟨-v₀, Set.mem_insert _ _, rfl⟩
    · exact ⟨v₀, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
  have hgt := hpack x hx_inj hx_mem
  have hdiff_sq : ‖x 0 - x 1‖ ^ 2 = 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hlast : (x 0 - x 1) (Fin.last 4) = 0 := by
      change (augmentToSphere 4 4 (-v₀)) (Fin.last 4) - (augmentToSphere 4 4 v₀) (Fin.last 4) = 0
      rw [augmentToSphere_last, augmentToSphere_last, norm_neg, sub_self]
    have hinit : ∑ i : Fin 4, ‖(x 0 - x 1) (Fin.castSucc i)‖ ^ 2 = ‖-v₀ - v₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [x, PiLp.sub_apply, augmentToSphere_castSucc]
    rw [hlast, norm_zero, zero_pow two_ne_zero, add_zero, hinit,
      show -v₀ - v₀ = (-2 : ℝ) • v₀ by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg zero_le_two, hv₀_norm]
    norm_num
  rw [chebRadSq_pair_eq, hdiff_sq] at hgt
  norm_num at hgt

/-- Existential refutation of the printed noise parameter `nN / (N + 1)` in
`\label{thm:reduction-ball-to-spherical}`: at `n = 4, L = 2, P = 1, N = 1 / 2`, there exists a
`(1, 1 / 2, 1)`-multiple packing `C ⊆ B⁴(2)` of cardinality `2` (positive rate `(1 / 4) * log 2`),
whereas every `(1, 4 * (1 / 2) / (1 / 2 + 1), 1)`-multiple packing `C' ⊆ B⁵(√5)` has cardinality at
most `1`, so no code in `ℝ⁵` can attain both the printed noise and positive rate. -/
theorem erratum_reduction_noise_existential_counterexample :
    ∃ C : Set (EuclideanSpace ℝ (Fin 4)),
      IsBoundedMultiplePacking 4 1 (1 / 2) 2 C ∧
      (0 : EReal) < boundedRate 4 C ∧
      ∀ C' : Set (EuclideanSpace ℝ (Fin 5)),
        IsBoundedMultiplePacking 5 1 ((4 : ℝ) * (1 / 2) / ((1 / 2) + 1)) 2 C' →
        C'.encard ≤ 1 ∧ boundedRate 5 C' < boundedRate 4 C := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 4) 1
  let C : Set (EuclideanSpace ℝ (Fin 4)) := {-v₀, v₀}
  have hv₀_norm : ‖v₀‖ = 3 / 2 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hC : IsBoundedMultiplePacking 4 1 (1 / 2) 2 C :=
    isBoundedMultiplePacking_antipodal_pair (by norm_num) (by norm_num) (by norm_num) v₀ hv₀_norm
  have hv_ne : -v₀ ≠ v₀ := by
    intro h
    have h0 : (-v₀) 0 = v₀ 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h
    simp [v₀] at h0
    norm_num at h0
  have hC_fin : C.Finite := (Set.finite_singleton v₀).insert (-v₀)
  have hC_card : C.ncard = 2 := Set.ncard_pair hv_ne
  have hrateC : boundedRate 4 C = (((1 / 4 : ℝ) * Real.log 2 : ℝ) : EReal) := by
    rw [boundedRate_eq_of_finite_nonempty hC_fin ⟨-v₀, Set.mem_insert _ _⟩, hC_card]
    norm_num
  have hrateC_pos : (0 : EReal) < boundedRate 4 C := by
    rw [hrateC, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  refine ⟨C, hC, hrateC_pos, fun C' hC' ↦ ?_⟩
  rw [isBoundedMultiplePacking_iff] at hC'
  have hrad_le :
      Real.sqrt (((5 : ℕ) : ℝ) * 1) ≤
        Real.sqrt (((5 : ℕ) : ℝ) * ((4 : ℝ) * (1 / 2) / (1 / 2 + 1))) :=
    Real.sqrt_le_sqrt (by norm_num)
  have hsub :
      C' ⊆ closedBall 0 (Real.sqrt (((5 : ℕ) : ℝ) * ((4 : ℝ) * (1 / 2) / (1 / 2 + 1)))) :=
    hC'.1.trans (closedBall_subset_closedBall hrad_le)
  have hencard : C'.encard ≤ 1 := by
    have h0 := (isUnboundedMultiplePacking_iff.1 hC'.2) 0
    rw [Set.inter_eq_left.2 hsub] at h0
    simpa using h0
  have hrate'_le : boundedRate 5 C' ≤ 0 := by
    have h := boundedRate_le_of_encard_le (n := 5) (k := 1) (by decide) le_rfl hencard
    simpa [Real.log_one] using h
  exact ⟨hencard, lt_of_le_of_lt hrate'_le hrateC_pos⟩

/-- Counterexample to exact finite-`n` rate preservation under the augmentation map in
`\label{thm:reduction-ball-to-spherical}` (compiled line 1113 of `arXiv:2211.04406`): for
`n = 1, P = 4, N = 1, L = 2` and `C = {-2 • e₀, 2 • e₀}`, `boundedRate 1 C = log 2`, while the
augmented spherical code in `ℝ²` has rate `(1 / 2) * log 2 ≠ log 2`. -/
theorem erratum_reduction_rate_counterexample :
    let v₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {-v₀, v₀}
    IsBoundedMultiplePacking 1 4 1 2 C ∧
      boundedRate 1 C = ((Real.log 2 : ℝ) : EReal) ∧
      boundedRate 2 (augmentToSphere 1 4 '' C) = (((1 / 2 : ℝ) * Real.log 2 : ℝ) : EReal) ∧
      boundedRate 2 (augmentToSphere 1 4 '' C) ≠ boundedRate 1 C := by
  intro v₀ C
  have hv₀_norm : ‖v₀‖ = 2 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hC : IsBoundedMultiplePacking 1 4 1 2 C :=
    isBoundedMultiplePacking_antipodal_pair zero_le_one (by norm_num) (by norm_num) v₀ hv₀_norm
  have hv_ne : -v₀ ≠ v₀ := by
    intro h
    have h0 : (-v₀) 0 = v₀ 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp [v₀] at h0
    norm_num at h0
  have hC_fin : C.Finite := (Set.finite_singleton v₀).insert (-v₀)
  have hC_ne : C.Nonempty := ⟨-v₀, Set.mem_insert _ _⟩
  have hC_card : C.ncard = 2 := Set.ncard_pair hv_ne
  have hrate1 : boundedRate 1 C = ((Real.log 2 : ℝ) : EReal) := by
    rw [boundedRate_eq_of_finite_nonempty hC_fin hC_ne, hC_card]
    norm_num
  have hC'_card : (augmentToSphere 1 4 '' C).ncard = 2 := by
    rw [Set.ncard_image_of_injective C (augmentToSphere_injective 1 4), hC_card]
  have hrate2 :
      boundedRate 2 (augmentToSphere 1 4 '' C) = (((1 / 2 : ℝ) * Real.log 2 : ℝ) : EReal) := by
    rw [boundedRate_eq_of_finite_nonempty (hC_fin.image _) (hC_ne.image _), hC'_card]
    norm_num
  refine ⟨hC, hrate1, hrate2, ?_⟩
  rw [hrate1, hrate2]
  intro hEq
  have hreal : (1 / 2 : ℝ) * Real.log 2 = Real.log 2 := EReal.coe_eq_coe_iff.1 hEq
  linarith [Real.log_pos one_lt_two]

/-- Existential refutation of finite-`n` rate preservation in
`\label{thm:reduction-ball-to-spherical}` even with the repaired noise `nN / (n + 1)`: at
`n = 1, P = 1, N = 9 / 10, L = 8`, there exists a `(1, 9 / 10, 7)`-multiple packing `C ⊆ B¹(1)` of
rate `log 8`, whereas every spherical `(1, 9 / 20, 7)`-multiple packing `C' ⊆ S¹(√2)` has
cardinality at most `56` and hence rate strictly less than `log 8`. -/
theorem erratum_reduction_rate_existential_counterexample :
    ∃ C : Set (EuclideanSpace ℝ (Fin 1)),
      IsBoundedMultiplePacking 1 1 (9 / 10) 8 C ∧
      boundedRate 1 C = ((Real.log 8 : ℝ) : EReal) ∧
      ∀ C' : Set (EuclideanSpace ℝ (Fin 2)),
        IsSphericalCode 2 1 C' →
        IsBoundedMultiplePacking 2 1 ((1 : ℝ) * (9 / 10) / ((1 + 1 : ℕ) : ℝ)) 8 C' →
        C'.encard ≤ 56 ∧ boundedRate 2 C' < boundedRate 1 C := by
  let f : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ (((2 * (i : ℕ) : ℝ) - 7) / 7) • EuclideanSpace.single (0 : Fin 1) 1
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hij
    simp only [f, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one] at h0
    have hnat : (i : ℕ) = (j : ℕ) := by
      have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext hnat
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Set.range f
  have hC_fin : C.Finite := Set.finite_range f
  have hC_ne : C.Nonempty := ⟨f 0, ⟨0, rfl⟩⟩
  have hC_card : C.ncard = 8 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  have hrate1 : boundedRate 1 C = ((Real.log 8 : ℝ) : EReal) := by
    rw [boundedRate_eq_of_finite_nonempty hC_fin hC_ne, hC_card]
    norm_num
  have hC_pack : IsBoundedMultiplePacking 1 1 (9 / 10) 8 C := by
    rw [isBoundedMultiplePacking_iff]
    refine ⟨?_, (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by decide)
      (by norm_num)).2 ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hi_le : ((i : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : (i : ℕ) ≤ 7)
      have hi_nn : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have habs : |2 * ((i : ℕ) : ℝ) - 7| / 7 ≤ 1 := by
        rw [div_le_one (by norm_num), abs_le]
        constructor <;> linarith
      simpa [f, norm_smul, Real.norm_eq_abs] using habs
    · intro x hx_inj hx_mem
      choose g hg using hx_mem
      have hg_inj : Function.Injective g := fun i j hij ↦
        hx_inj (by rw [← hg i, ← hg j, hij])
      have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.1 hg_inj
      obtain ⟨i₀, hi₀⟩ := hg_surj 0
      obtain ⟨i₇, hi₇⟩ := hg_surj 7
      have hge1 : (1 : ℝ) ≤ chebRadSq x := by
        rw [chebRadSq_def]
        refine le_csInf ?_ ?_
        · refine ⟨∑ i : Fin 8, ‖x i‖ ^ 2, 0, fun i ↦ ?_⟩
          simpa using Finset.single_le_sum (f := fun j : Fin 8 ↦ ‖x j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        · rintro r ⟨y, hy⟩
          have h0 : x i₀ = (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
            rw [← hg i₀, hi₀]; dsimp [f]; norm_num
          have h7 : x i₇ = (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := by
            rw [← hg i₇, hi₇]; dsimp [f]; norm_num
          have hdist : (2 : ℝ) ≤ ‖x i₀ - y‖ + ‖x i₇ - y‖ := by
            have htri : ‖x i₇ - x i₀‖ ≤ ‖x i₇ - y‖ + ‖x i₀ - y‖ := by
              calc ‖x i₇ - x i₀‖ = ‖(x i₇ - y) + (y - x i₀)‖ := by congr 1; abel
                _ ≤ ‖x i₇ - y‖ + ‖y - x i₀‖ := norm_add_le _ _
                _ = ‖x i₇ - y‖ + ‖x i₀ - y‖ := by rw [norm_sub_rev y (x i₀)]
            have h2 : ‖x i₇ - x i₀‖ = 2 := by
              rw [h7, h0, show (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
                (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
                (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by module,
                norm_smul, PiLp.norm_single, norm_one, mul_one,
                Real.norm_of_nonneg zero_le_two]
            linarith
          nlinarith [hy i₀, hy i₇, sq_nonneg (‖x i₀ - y‖ - ‖x i₇ - y‖)]
      linarith
  refine ⟨C, hC_pack, hrate1, fun C' hC'_sph hC'_pack ↦ ?_⟩
  let centers : Finset (EuclideanSpace ℝ (Fin 2)) :=
    { (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6 / 5, 0],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-6 / 5, 0],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 6 / 5],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -6 / 5],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, 1],
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, -1] }
  have hcenters_card : centers.card ≤ 8 := by
    dsimp [centers]
    exact (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1) 1) 1) 1) 1) 1
  have hcover : C' ⊆ ⋃ c ∈ centers, (C' ∩ closedBall c (Real.sqrt (9 / 10))) := by
    intro p hp
    have hpsph : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) := by
      have h1 := (isSphericalCode_iff.1 hC'_sph) hp
      simpa using h1
    have hmem := sphere_sqrt_two_subset_eight_balls hpsph
    rw [Set.mem_iUnion₂] at hmem ⊢
    obtain ⟨c, hc, hpc⟩ := hmem
    exact ⟨c, hc, hp, hpc⟩
  have heach : ∀ c ∈ centers, (C' ∩ closedBall c (Real.sqrt (9 / 10))).encard ≤ (7 : ℕ∞) := by
    intro c _
    have hpack := (isUnboundedMultiplePacking_iff.1 (isBoundedMultiplePacking_iff.1 hC'_pack).2) c
    have hrad : ((2 : ℕ) : ℝ) * ((1 : ℝ) * (9 / 10) / ((1 + 1 : ℕ) : ℝ)) = 9 / 10 := by norm_num
    rw [hrad] at hpack
    simpa using hpack
  have hencard : C'.encard ≤ 56 := by
    calc C'.encard ≤ (⋃ c ∈ centers, (C' ∩ closedBall c (Real.sqrt (9 / 10)))).encard :=
          Set.encard_le_encard hcover
      _ ≤ ∑ c ∈ centers, (C' ∩ closedBall c (Real.sqrt (9 / 10))).encard :=
          encard_biUnion_finset_le centers _
      _ ≤ ∑ _c ∈ centers, (7 : ℕ∞) := Finset.sum_le_sum heach
      _ = (centers.card : ℕ∞) * 7 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 : ℕ∞) * 7 := by gcongr; exact_mod_cast hcenters_card
      _ = 56 := by norm_num
  refine ⟨hencard, ?_⟩
  have hrate2_le := boundedRate_le_of_encard_le (n := 2) (k := 56) (by decide) (by decide) hencard
  refine lt_of_le_of_lt hrate2_le ?_
  rw [hrate1, EReal.coe_lt_coe_iff]
  have hlog : Real.log (56 : ℝ) < Real.log (64 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have h64 : Real.log (64 : ℝ) = 2 * Real.log (8 : ℝ) := by
    rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  norm_num at hlog h64 ⊢
  linarith

/-! ### Erratum 4: Reversed Exponent Inequality in `\label{thm:rand-cod-expurg}` -/

/-- Counterexample to the reversed `≥` exponent inequalities in `\label{thm:rand-cod-expurg}`
(compiled lines 1194–1195 of `arXiv:2211.04406`): at `P = 2, N = 3 / 2, L = 2`, the Dirac
distributions `μ n = Measure.dirac 0` are supported on `closedBall 0 √(2 n)` and yield exponent
limit `0` for both `chebRadSq` and `avgRadSq`, so `E = 1` satisfies `E ≥ 0`, yet both
`boundedCapacity 2 (3 / 2) 2` and `boundedAvgRadCapacity 2 (3 / 2) 2` equal `0 < E / (L - 1)`. -/
theorem erratum_rand_cod_expurg_counterexample :
    let μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) := fun _ ↦ Measure.dirac 0
    (∀ n : ℕ, μ n (closedBall 0 (Real.sqrt ((n : ℝ) * 2)))ᶜ = 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ -((n : ℝ)⁻¹) * Real.log
          ((Measure.pi (fun _ : Fin 2 ↦ μ n)).real {x | chebRadSq x ≤ (n : ℝ) * (3 / 2)}))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ -((n : ℝ)⁻¹) * Real.log
          ((Measure.pi (fun _ : Fin 2 ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * (3 / 2)}))
        Filter.atTop (nhds 0) ∧
      (0 : ℝ) ≤ 1 ∧
      boundedCapacity 2 (3 / 2) 2 = 0 ∧
      boundedAvgRadCapacity 2 (3 / 2) 2 = 0 ∧
      boundedCapacity 2 (3 / 2) 2 < (((1 : ℝ) / ((2 : ℝ) - 1) : ℝ) : EReal) ∧
      boundedAvgRadCapacity 2 (3 / 2) 2 < (((1 : ℝ) / ((2 : ℝ) - 1) : ℝ) : EReal) := by
  intro μ
  have hsupp : ∀ n : ℕ, μ n (closedBall 0 (Real.sqrt ((n : ℝ) * 2)))ᶜ = 0 := by
    intro n
    rw [Measure.dirac_apply' _ isClosed_closedBall.measurableSet.compl]
    simp [Set.indicator_of_notMem]
  have hcheb_prob : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin 2 ↦ μ n)).real {x | chebRadSq x ≤ (n : ℝ) * (3 / 2)} = 1 := by
    intro n
    refine dirac_pi_measureReal_eq_one ?_
    simp only [Set.mem_ofPred_eq, chebRadSq_const (by decide : 1 ≤ 2)]
    positivity
  have havg_prob : ∀ n : ℕ,
      (Measure.pi (fun _ : Fin 2 ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * (3 / 2)} = 1 := by
    intro n
    refine dirac_pi_measureReal_eq_one ?_
    simp only [Set.mem_ofPred_eq, avgRadSq_const (by decide : 1 ≤ 2)]
    positivity
  have hcap := plotkin_boundedCapacity_eq_zero (L := 2) le_rfl (P := 2) (N := 3 / 2)
    two_pos (by norm_num) (by norm_num)
  have hlt : (0 : EReal) < (((1 : ℝ) / ((2 : ℝ) - 1) : ℝ) : EReal) := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  refine ⟨hsupp, ?_, ?_, zero_le_one, hcap.1, hcap.2, hcap.1 ▸ hlt, hcap.2 ▸ hlt⟩
  · simp [hcheb_prob, Real.log_one]
  · simp [havg_prob, Real.log_one]

/-! ### Erratum 5: `p = 1` Counterexamples to `\label{thm:khinchin-spherical}` and
`\label{thm:khinchin-ball}` -/

/-- Counterexample at `n = 2, p = 1, k = 1, α = ![1]` to the printed range `1 ≤ p < ∞` in
`\label{thm:khinchin-spherical}` (compiled line 1615 of `arXiv:2211.04406`, vs. `2 ≤ p < ∞` in
König–Kwapień Theorem 3): for a single uniform vector on `S¹ ⊆ ℝ²`,
`(𝔼 ‖U‖¹)¹ = 1 > √π / 2 = C_{2, 1} * ‖α‖₂`. -/
theorem erratum_khinchin_spherical_p_one :
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let P := Measure.pi (fun _ : Fin 1 ↦ σ)
    let U : Fin 1 → (Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i x ↦ x i
    let α : Fin 1 → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
      iIndepFun U P ∧
      (∀ i, HasLaw (U i) σ P) ∧
      sphericalKhintchineConst 2 1 * Real.sqrt (∑ i : Fin 1, α i ^ 2) <
        (∫ ω, ‖∑ i : Fin 1, α i • (U i ω : EuclideanSpace ℝ (Fin 2))‖ ^ (1 : ℝ) ∂P) ^
          (1 / (1 : ℝ)) := by
  intro σ P U α
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun U P :=
    iIndepFun_pi (μ := fun _ : Fin 1 ↦ σ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 1, HasLaw (U i) σ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 1 ↦ σ) i).map_eq⟩
  refine ⟨hP, hindep, hlaw, ?_⟩
  have hrhs :
      (∫ ω, ‖∑ i : Fin 1, α i • (U i ω : EuclideanSpace ℝ (Fin 2))‖ ^ (1 : ℝ) ∂P) ^
          (1 / (1 : ℝ)) =
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖(u : EuclideanSpace ℝ (Fin 2))‖ ∂σ := by
    simp only [Fin.sum_univ_one, α, one_smul, Real.rpow_one, div_one]
    have hmap := integral_map (μ := P) (φ := U 0)
      (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖(u : EuclideanSpace ℝ (Fin 2))‖)
      (hlaw 0).aemeasurable (by fun_prop)
    rw [(hlaw 0).map_eq] at hmap
    exact hmap.symm
  rw [hrhs]
  simpa [α] using sphericalKhintchineConst_two_one_lt_integral_norm_uniformSphereMeasure

/-- Counterexample at `n = 1, p = 1, k = 1, α = ![1]` to the printed range `1 ≤ p < ∞` in
`\label{thm:khinchin-ball}` (compiled line 1708 of `arXiv:2211.04406`, vs. `2 ≤ p < ∞` in
König–Kwapień Theorem 5): for a single uniform vector on the unit ball `B¹ = [-1, 1] ⊆ ℝ¹`,
`(𝔼 ‖V‖¹)¹ = 1 / 2 > √(2 / (3π)) = \wt C_{1, 1} * ‖α‖₂`. -/
theorem erratum_khinchin_ball_p_one :
    let μ := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    let P := Measure.pi (fun _ : Fin 1 ↦ μ)
    let V : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun i x ↦ x i
    let α : Fin 1 → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
      iIndepFun V P ∧
      (∀ i, HasLaw (V i) μ P) ∧
      ballKhintchineConst 1 1 * Real.sqrt (∑ i : Fin 1, α i ^ 2) <
        (∫ ω, ‖∑ i : Fin 1, α i • V i ω‖ ^ (1 : ℝ) ∂P) ^ (1 / (1 : ℝ)) := by
  intro μ P V α
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun V P :=
    iIndepFun_pi (μ := fun _ : Fin 1 ↦ μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 1, HasLaw (V i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 1 ↦ μ) i).map_eq⟩
  refine ⟨hP, hindep, hlaw, ?_⟩
  have hrhs :
      (∫ ω, ‖∑ i : Fin 1, α i • V i ω‖ ^ (1 : ℝ) ∂P) ^ (1 / (1 : ℝ)) =
        ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ∂μ := by
    simp only [Fin.sum_univ_one, α, one_smul, Real.rpow_one, div_one]
    have hmap := integral_map (μ := P) (φ := V 0) (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖)
      (hlaw 0).aemeasurable (by fun_prop)
    rw [(hlaw 0).map_eq] at hmap
    exact hmap.symm
  rw [hrhs]
  simpa [α] using ballKhintchineConst_one_one_lt_integral_norm_uniformBallMeasure

/-! ### Erratum 6: `N = 1` Counterexample to `\label{thm:bound-ramsey-number}` -/

/-- Counterexample at `N = 1, M = 3` to `\label{thm:bound-ramsey-number}` (compiled lines
2021–2022 of `arXiv:2211.04406`), which states `R_N(M) ≤ 2 ^ (N * M ^ (N - 1))` for all
`N, M ≥ 1`: for `N = 1` and `M = 3`, `diagonalRamsey 1 3 = 3 > 2 = 2 ^ (1 * 3 ^ (1 - 1))`. -/
theorem erratum_bound_ramsey_number_counterexample :
    diagonalRamsey 1 3 = 3 ∧ 2 ^ (1 * 3 ^ (1 - 1)) < diagonalRamsey 1 3 := by
  have hval : diagonalRamsey 1 3 = 3 := by
    rw [diagonalRamsey_def, SimpleGraph.multicolorCliqueRamsey_unique]
  exact ⟨hval, by rw [hval]; decide⟩

/-! ### Erratum 7: Obtuse-Angle Counterexample (`α = 3π / 4`) to `\label{thm:plotkin}` -/

/-- Counterexample at `α = 3π / 4` to the printed angular range `0 < α < π` in `\label{thm:plotkin}`
(compiled line 2003 of `arXiv:2211.04406`, repaired to `0 < α ≤ π / 2`): at `L = 2, P = 1,
N = 1 / 3, ρ = 1 / 3`, the threshold `((L - 1) / L) * (sin α) ^ 2 * (1 + ρ) ≤ N / P` holds, yet
the orthogonal code `{√n • e_{j+1} | j : Fin (n - 1)}` lies on `sphericalCap n 1 (3π / 4) e₀`, is a
`(1, 1 / 3, 1)`-multiple packing, and has unbounded size `n - 1` as `n → ∞`, refuting any
dimension-independent bound `F (ρ⁻¹ + 1)`. -/
theorem erratum_plotkin_obtuse_alpha_counterexample :
    0 < 3 * Real.pi / 4 ∧ 3 * Real.pi / 4 < Real.pi ∧
      ((2 : ℝ) - 1) / (2 : ℝ) * (Real.sin (3 * Real.pi / 4)) ^ 2 * (1 + 1 / 3) ≤
        (1 / 3 : ℝ) / 1 ∧
      ¬ ∃ F : ℝ → ℕ,
          ∀ n : ℕ, 1 ≤ n →
            ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
              ∀ C : Set (EuclideanSpace ℝ (Fin n)),
                C ⊆ sphericalCap n 1 (3 * Real.pi / 4) u →
                IsBoundedMultiplePacking n 1 (1 / 3) 2 C →
                C.ncard ≤ F ((1 / 3 : ℝ)⁻¹ + 1) := by
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_⟩
  · rw [hsin, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · rintro ⟨F, hF⟩
    set M : ℕ := F ((1 / 3 : ℝ)⁻¹ + 1) + 1
    set n : ℕ := M + 1
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
    have hu : ‖u‖ = 1 := by simp [u]
    let f : Fin M → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ Real.sqrt (n : ℝ) • EuclideanSpace.single j.succ (1 : ℝ)
    let C : Set (EuclideanSpace ℝ (Fin n)) := Set.range f
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i.succ) hij
      simp only [f, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one] at hcoord
      by_contra hne
      have hsucc_ne : i.succ ≠ j.succ := fun h ↦ hne (Fin.succ_injective _ h)
      simp [hsucc_ne] at hcoord
    have hC_cap : C ⊆ sphericalCap n 1 (3 * Real.pi / 4) u := by
      rintro _ ⟨j, rfl⟩
      rw [mem_sphericalCap, mem_sphere_zero_iff_norm]
      refine ⟨?_, ?_⟩
      · simp only [f, mul_one]
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hsqrt_pos.le]
      · have hinner : ⟪f j, u⟫ = 0 := by
          simp [f, u, EuclideanSpace.inner_single_right, (Fin.succ_ne_zero j).symm]
        rw [hinner, hcos]
        nlinarith [Real.sqrt_nonneg ((n : ℝ) * 1), Real.sqrt_nonneg (2 : ℝ)]
    have hC_pack : IsBoundedMultiplePacking n 1 (1 / 3) 2 C := by
      rw [isBoundedMultiplePacking_iff]
      refine ⟨hC_cap.trans fun _ hx ↦ sphere_subset_closedBall (mem_sphericalCap.1 hx).1,
        (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by decide) (by norm_num)).2 ?_⟩
      intro x hx_inj hx_mem
      obtain ⟨j₀, hj₀⟩ := hx_mem 0
      obtain ⟨j₁, hj₁⟩ := hx_mem 1
      have hj_ne : j₀ ≠ j₁ := fun h ↦
        hx_inj.ne (by decide : (0 : Fin 2) ≠ 1) (by rw [← hj₀, ← hj₁, h])
      have hdist_sq : ‖x 0 - x 1‖ ^ 2 = 2 * (n : ℝ) := by
        rw [← hj₀, ← hj₁]
        dsimp only [f]
        rw [norm_sub_sq_orthogonal_single (Fin.succ_injective _ |>.ne hj_ne),
          Real.sq_sqrt hn_pos.le]
        ring
      rw [chebRadSq_pair_eq, hdist_sq]
      linarith
    have hcard_le := hF n hn1 u hu C hC_cap hC_pack
    have hcard_eq : C.ncard = M := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    omega

/-! ### Non-Vacuity Witnesses at `P = 4, N = 1, L = 3` -/

/-- Concrete intended-domain non-vacuity witness for bounded multiple packings and average-radius
multiple packings at `P = 4, N = 1, L = 3` in `ℝ³`: the `6`-point octahedron `{±3 e₀, ±3 e₁, ±3 e₂}`
lies in `closedBall 0 √(3 * 4)`, satisfies both `IsBoundedAvgRadPacking 3 4 1 3 C` and
`IsBoundedMultiplePacking 3 4 1 3 C`, and has a `3`-tuple with `avgRadSq = 6 > 3 * 1`. -/
theorem nonvacuous_bounded_multiple_packing_witness :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3))) (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      C.Finite ∧
      C.ncard = 6 ∧
      IsBoundedAvgRadPacking 3 4 1 3 C ∧
      IsBoundedMultiplePacking 3 4 1 3 C ∧
      Function.Injective x₀ ∧
      (∀ i : Fin 3, x₀ i ∈ C) ∧
      ((3 : ℕ) : ℝ) * 1 < avgRadSq x₀ := by
  let f : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (if p.2 then (3 : ℝ) else -3) • EuclideanSpace.single p.1 (1 : ℝ)
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i₁) h
    simp only [f, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one] at h1
    have hi : i₁ = i₂ := by
      by_contra hne
      simp [hne] at h1
      cases b₁ <;> norm_num at h1
    subst hi
    have hb : b₁ = b₂ := by
      simp only [↓reduceIte, mul_one] at h1
      cases b₁ <;> cases b₂
      · rfl
      · norm_num at h1
      · norm_num at h1
      · rfl
    exact Prod.ext rfl hb
  have hf_dist_ge : ∀ p q : Fin 3 × Bool, p ≠ q → (18 : ℝ) ≤ ‖f p - f q‖ ^ 2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hpq
    by_cases hi : i₁ = i₂
    · subst hi
      have hb : b₁ ≠ b₂ := fun h ↦ hpq (Prod.ext rfl h)
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · dsimp only [f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (-3 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) -
              (3 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) =
            (-6 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) by module,
          norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        norm_num
      · dsimp only [f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (3 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) -
              (-3 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) =
            (6 : ℝ) • EuclideanSpace.single i₁ (1 : ℝ) by module,
          norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        norm_num
      · exact absurd rfl hb
    · dsimp only [f]
      rw [norm_sub_sq_orthogonal_single hi]
      cases b₁ <;> cases b₂ <;> norm_num
  let C : Set (EuclideanSpace ℝ (Fin 3)) := Set.range f
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ f (k, true)
  have hC_ball : C ⊆ closedBall 0 (Real.sqrt ((3 : ℝ) * 4)) := by
    rintro _ ⟨⟨k, b⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    dsimp only [f]
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    cases b <;> norm_num
  have hC_avg : IsBoundedAvgRadPacking 3 4 1 3 C := by
    rw [isBoundedAvgRadPacking_iff]
    refine ⟨hC_ball, isUnboundedAvgRadPacking_iff.2 fun x hx_inj hx_mem ↦ ?_⟩
    choose g hg using hx_mem
    have hg_inj : Function.Injective g := fun i j hij ↦
      hx_inj (by rw [← hg i, ← hg j, hij])
    rw [avgRadSq_eq_pairwise_dist_sq (by decide : 1 ≤ 3)]
    have hsum :
        (108 : ℝ) ≤ ∑ p ∈ (Finset.univ : Finset (Fin 3)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
      have hcard : (Finset.univ : Finset (Fin 3)).offDiag.card = 6 := by decide
      calc (108 : ℝ) = ∑ _p ∈ (Finset.univ : Finset (Fin 3)).offDiag, (18 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
        _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin 3)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [← hg p.1, ← hg p.2]
            exact hf_dist_ge _ _ (hg_inj.ne (Finset.mem_offDiag.1 hp).2.2)
    norm_num at hsum ⊢
    linarith
  have hx₀_inj : Function.Injective x₀ := fun i j hij ↦
    congrArg Prod.fst (hf_inj hij)
  have hx₀_mem : ∀ i : Fin 3, x₀ i ∈ C := fun i ↦ ⟨(i, true), rfl⟩
  have hC_card : C.ncard = 6 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  exact ⟨C, x₀, Set.finite_range f, hC_card, hC_avg,
    hC_avg.toMultiplePacking (by decide) zero_le_one, hx₀_inj, hx₀_mem,
    (isUnboundedAvgRadPacking_iff.1 (isBoundedAvgRadPacking_iff.1 hC_avg).2) x₀ hx₀_inj hx₀_mem⟩

/-- Concrete intended-domain non-vacuity and strict separation of the finite-`L` capacity bounds at
`P = 4, N = 1, L = 3`: the hypotheses of `lb_gaussian`, `lb_spherical_via_khinchin`,
`lb_spherical_improved`, `lb_blachman_few_avgrad`, `lb_blachman_few`, and `elias_bassalygo_bounded`
are jointly satisfied, and the resulting bounds are strictly positive and ordered:
`0 < gaussianLowerBound 4 1 3 < sphericalImprovedBound 4 1 3 ≤ boundedAvgRadCapacity 4 1 3 ≤
boundedCapacity 4 1 3 ≤ (1 / 2) * log (8 / 3)`. -/
theorem nonvacuous_capacity_bounds_ordered :
    let lbSph := (1 / 2 : ℝ) * (1 - ((3 : ℕ) : ℝ) * 1 / ((((3 : ℕ) : ℝ) - 1) * 4) -
      (((3 : ℕ) : ℝ) - 1)⁻¹ * Real.log (((3 : ℕ) : ℝ) * (4 - 1) / 4))
    let lbBF := (1 / 2 : ℝ) * Real.log ((((3 : ℕ) : ℝ) - 1) ^ 2 * 4 ^ 2 /
      (((3 : ℕ) : ℝ) * 1 * (2 * (((3 : ℕ) : ℝ) - 1) * 4 - ((3 : ℕ) : ℝ) * 1)))
    let ubEB := (1 / 2 : ℝ) * Real.log ((((3 : ℕ) : ℝ) - 1) * 4 / (((3 : ℕ) : ℝ) * 1))
    0 < lbSph ∧
      0 < lbBF ∧
      0 < gaussianLowerBound 4 1 3 ∧
      gaussianLowerBound 4 1 3 < sphericalImprovedBound 4 1 3 ∧
      (lbSph : EReal) ≤ boundedAvgRadCapacity 4 1 3 ∧
      (lbBF : EReal) ≤ boundedAvgRadCapacity 4 1 3 ∧
      (lbBF : EReal) ≤ boundedCapacity 4 1 3 ∧
      ((gaussianLowerBound 4 1 3 : ℝ) : EReal) ≤ boundedAvgRadCapacity 4 1 3 ∧
      ((sphericalImprovedBound 4 1 3 : ℝ) : EReal) ≤ boundedAvgRadCapacity 4 1 3 ∧
      boundedAvgRadCapacity 4 1 3 ≤ boundedCapacity 4 1 3 ∧
      boundedCapacity 4 1 3 ≤ (ubEB : EReal) ∧
      sphericalImprovedBound 4 1 3 < ubEB := by
  intro lbSph lbBF ubEB
  have hP : (0 : ℝ) < 4 := by norm_num
  have hN : (0 : ℝ) < 1 := one_pos
  have hL : 2 ≤ (3 : ℕ) := by decide
  have hNP : (1 : ℝ) / 4 ≤ (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) := by norm_num
  have hNP_bf : (1 : ℝ) ≤ (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * 4 := by norm_num
  have hlog83 : (5 / 8 : ℝ) < Real.log (8 / 3) := by
    have hexp5 : Real.exp 5 < (8 / 3 : ℝ) ^ (8 : ℕ) := by
      have h1 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ (5 : ℕ) < (3 : ℝ) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by decide)
      rw [h1]
      linarith [show (3 : ℝ) ^ (5 : ℕ) < (8 / 3 : ℝ) ^ (8 : ℕ) by norm_num]
    have hlog := Real.log_lt_log (Real.exp_pos 5) hexp5
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlog94 : Real.log (9 / 4 : ℝ) < 5 / 4 := by
    have hpow : (9 / 4 : ℝ) ^ (4 : ℕ) < Real.exp 5 := by
      have h1 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (2 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ exp_one_gt_two zero_le_two (by decide)
      rw [h1]
      linarith [show (9 / 4 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (5 : ℕ) by norm_num]
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hlbSph_pos : 0 < lbSph := by
    have hEq : lbSph = (1 / 2 : ℝ) * (5 / 8 - (1 / 2) * Real.log (9 / 4)) := by
      dsimp only [lbSph]; norm_num
    rw [hEq]
    linarith
  have hlbBF_pos : 0 < lbBF := by
    have hEq : lbBF = (1 / 2 : ℝ) * Real.log (64 / 39) := by
      dsimp only [lbBF]; norm_num
    rw [hEq]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hgauss_pos : 0 < gaussianLowerBound 4 1 3 := by
    rw [gaussianLowerBound_def]
    have hEq : (1 / 2 : ℝ) * (Real.log ((((3 : ℕ) : ℝ) - 1) * 4 / (((3 : ℕ) : ℝ) * 1)) +
        ((3 : ℕ) : ℝ) * 1 / ((((3 : ℕ) : ℝ) - 1) * 4) - 1) =
        (1 / 2 : ℝ) * (Real.log (8 / 3) - 5 / 8) := by norm_num; ring
    rw [hEq]
    linarith
  have hgauss_lt_sph : gaussianLowerBound 4 1 3 < sphericalImprovedBound 4 1 3 := by
    rw [gaussianLowerBound_def, sphericalImprovedBound_def]
    have h49 : Real.log (4 / 9 : ℝ) = -Real.log (9 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have h1 : (1 / 2 : ℝ) * (Real.log ((((3 : ℕ) : ℝ) - 1) * 4 / (((3 : ℕ) : ℝ) * 1)) +
        ((3 : ℕ) : ℝ) * 1 / ((((3 : ℕ) : ℝ) - 1) * 4) - 1) =
        (1 / 2 : ℝ) * (Real.log (8 / 3) - 5 / 8) := by norm_num; ring
    have h2 : (1 / 2 : ℝ) * (Real.log ((((3 : ℕ) : ℝ) - 1) * 4 / (((3 : ℕ) : ℝ) * 1)) +
        (((3 : ℕ) : ℝ) - 1)⁻¹ * Real.log (4 / (((3 : ℕ) : ℝ) * (4 - 1)))) =
        (1 / 2 : ℝ) * (Real.log (8 / 3) + (1 / 2) * Real.log (4 / 9)) := by norm_num
    rw [h1, h2, h49]
    linarith
  have hsph_lt_eb : sphericalImprovedBound 4 1 3 < ubEB := by
    rw [sphericalImprovedBound_def]
    have hlog_neg : Real.log (4 / (((3 : ℕ) : ℝ) * (4 - 1))) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hinv_pos : (0 : ℝ) < (((3 : ℕ) : ℝ) - 1)⁻¹ := by norm_num
    dsimp only [ubEB]
    nlinarith
  exact ⟨hlbSph_pos, hlbBF_pos, hgauss_pos, hgauss_lt_sph,
    lb_spherical_via_khinchin hL hP hN hNP,
    lb_blachman_few_avgrad hL hP hN hNP_bf,
    lb_blachman_few hL hP hN hNP_bf,
    lb_gaussian hL hP hN hNP,
    lb_spherical_improved hL hP hN hNP,
    boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega),
    elias_bassalygo_bounded hL hP hN hNP,
    hsph_lt_eb⟩

end

end Papers.arxiv_2211_04406
