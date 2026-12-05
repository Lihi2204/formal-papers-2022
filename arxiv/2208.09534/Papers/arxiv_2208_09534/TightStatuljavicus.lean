module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.SymmCharFunNorm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Central Peak Lower Bound and Tightened Statuljavičus Characteristic-Function Decay

Establishes the two complementary bounds needed for Corollary 3.3 (`C = 5200`):
1. `setIntegral_norm_charFun_rpow_ball_ge` (Step B): lower bound `(5 / 3) * min ε (1 / √n)` on
   the central characteristic-function integral `∫ t in {|t| < ε}, ‖f t‖ ^ n` via Bernoulli's
   inequality on `‖f t‖ ^ (2 * n₀) ≥ 1 - n₀ * t ^ 2`.
2. `charFunSupAway_tight_statuljavicus` (Step C): tightened Statuljavičus exterior supremum bound
   with constant `435` (general case) and `192` (`3 ≤ M`), proved by parametric layer-cake and
   Chebyshev-truncation estimates on the symmetrized `n₀`-fold convolution power.

## Main declarations

- `setIntegral_norm_charFun_rpow_ball_ge`: central peak lower bound on `{t | |t| < ε}`.
- `charFunSupAway_tight_statuljavicus`: tightened Statuljavičus decay on `charFunSupAway`.

## Source correspondence

- `main.tex`, Section 3, Corollary 3.3 (lines 641–687):
  `setIntegral_norm_charFun_rpow_ball_ge` and `charFunSupAway_tight_statuljavicus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! #### Step B: Central peak lower bound -/

private lemma bernoulli_rpow_ge {u p : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : 1 ≤ p) :
    1 - p * u ≤ (1 - u) ^ p := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) ^ p - (1 - p * x)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ fun x hx ↦ ?_
    · exact (((continuous_const.sub continuous_id).rpow_const fun _ ↦
        Or.inr (by linarith : 0 ≤ p)).sub
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    · refine DifferentiableOn.sub ?_ ((differentiableOn_const _).sub
        (differentiableOn_id.const_mul p))
      intro x hx
      rw [interior_Icc] at hx
      have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
      exact (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).rpow_const
        (Or.inl hx1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
        have h0 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
        have hcomp := (Real.hasDerivAt_rpow_const (x := 1 - x) (p := p) (Or.inl hx1)).comp x h0
        simpa [Function.comp_def, mul_comm, mul_assoc, neg_mul] using hcomp
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - p * t) (-p) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul p)).congr_deriv (by ring)
      have hdf : HasDerivAt f (-p * (1 - x) ^ (p - 1) - (-p)) x := hd1.sub hd2
      change 0 ≤ deriv f x
      rw [hdf.deriv]
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have h1x_le : 1 - x ≤ 1 := by linarith [hx.1]
      have hrp : (1 - x) ^ (p - 1) ≤ 1 := Real.rpow_le_one h1x h1x_le (by linarith)
      nlinarith only [hrp, hp]
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0; dsimp only [f] at h0; linarith

/-- Central peak lower bound: for `4 * n₀ ≤ n` and `0 < ε`,
`(5 / 3) * min ε (1 / √n) ≤ ∫ t in {t | |t| < ε}, ‖charFun (P.map X) t‖ ^ n`. -/
theorem setIntegral_norm_charFun_rpow_ball_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ n : ℕ} {M ε : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (hn : 4 * n₀ ≤ n) :
    (5 / 3 : ℝ) * min ε (1 / Real.sqrt n) ≤
      ∫ t in {t : ℝ | |t| < ε}, ‖charFun (P.map X) t‖ ^ n := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  let μ := (P.map X).convolutionPower n₀
  have : IsProbabilityMeasure μ := inferInstance
  obtain ⟨hmem_μ, hvar_μ⟩ := convPower_memLp_variance hX hvar hn₀
  have hnorm_sq_ge : ∀ t : ℝ, 1 - (n₀ : ℝ) * t ^ 2 ≤ ‖charFun μ t‖ ^ 2 := fun t ↦ by
    obtain ⟨⟨hZ_mean, hZ_var⟩, hchar_sq⟩ := prod_sub_mean_variance_and_norm_sq hmem_μ t
    have hfst := hmem_μ.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hsnd := hmem_μ.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    have hZ_mem : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (μ.prod μ) := hfst.sub hsnd
    have hZ_sq_val : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 * (n₀ : ℝ) := by
      have hv := variance_eq_integral hZ_mem.aemeasurable
      rw [hZ_mean] at hv; simp only [sub_zero] at hv; linarith
    have hint_sin : Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * (p.1 - p.2) / 2) ^ 2) (μ.prod μ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith only [Real.sin_sq_le_one (t * (p.1 - p.2) / 2)])
    have hsin_le : ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) ≤
        (n₀ : ℝ) * t ^ 2 / 2 := by
      have hquad : Integrable (fun p : ℝ × ℝ ↦ t ^ 2 / 4 * (p.1 - p.2) ^ 2) (μ.prod μ) :=
        hZ_mem.integrable_sq.const_mul _
      calc ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ)
          ≤ ∫ p : ℝ × ℝ, t ^ 2 / 4 * (p.1 - p.2) ^ 2 ∂(μ.prod μ) :=
            integral_mono hint_sin hquad fun p ↦ by
              have h0 := Real.abs_sin_le_abs (x := t * (p.1 - p.2) / 2)
              have h1 := pow_le_pow_left₀ (abs_nonneg _) h0 2
              rw [sq_abs, sq_abs] at h1
              exact h1.trans_eq (by ring)
        _ = (t ^ 2 / 4) * ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) := integral_const_mul _ _
        _ = (n₀ : ℝ) * t ^ 2 / 2 := by rw [hZ_sq_val]; ring
    linarith
  let T : ℝ := min ε (1 / Real.sqrt n)
  have hT_pos : 0 < T := lt_min hε (by positivity)
  have hT_le_eps : T ≤ ε := min_le_left _ _
  have hT_le_inv : T ≤ 1 / Real.sqrt n := min_le_right _ _
  let R : ℝ := (n : ℝ) / n₀
  have hR_ge : 4 ≤ R := (le_div_iff₀ hn₀_pos).mpr (by exact_mod_cast hn)
  have hsub : Set.Ioo (-T) T ⊆ {t : ℝ | |t| < ε} := fun t ⟨ht1, ht2⟩ ↦
    (abs_lt.mpr ⟨by linarith, by linarith⟩ : |t| < T).trans_le hT_le_eps
  have hint_n :=
    (integrable_norm_charFun_pow_of_normalizedSumLaw hX.aemeasurable hM (by omega : 2 * n₀ ≤ n)).1
  have hpoly_int : IntegrableOn (fun t : ℝ ↦ 1 - (n : ℝ) / 2 * t ^ 2) (Set.Ioo (-T) T) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  have hstep1 : ∫ t in Set.Ioo (-T) T, (1 - (n : ℝ) / 2 * t ^ 2) ≤
      ∫ t in Set.Ioo (-T) T, ‖charFun (P.map X) t‖ ^ n := by
    refine setIntegral_mono_on hpoly_int hint_n.integrableOn measurableSet_Ioo fun t ht ↦ ?_
    have ht_abs : |t| ≤ T := (abs_lt.mpr ht).le
    have hnt2 : (n : ℝ) * t ^ 2 ≤ 1 := by
      have hsq : t ^ 2 ≤ 1 / (n : ℝ) := by
        have h1 : |t| ≤ 1 / Real.sqrt n := ht_abs.trans hT_le_inv
        have h2 := pow_le_pow_left₀ (abs_nonneg t) h1 2
        rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hn_pos.le] at h2
      calc (n : ℝ) * t ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    have hn0t2 : (n₀ : ℝ) * t ^ 2 ≤ 1 := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ ≤ n)
      nlinarith [sq_nonneg t]
    have hg_eq : ‖charFun (P.map X) t‖ ^ n = (‖charFun μ t‖ ^ 2) ^ (R / 2) := by
      rw [← Real.rpow_natCast, Measure.charFun_convolutionPower, norm_pow, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp only [R]; field_simp [hn₀_pos.ne']; ring
    rw [hg_eq]
    calc 1 - (n : ℝ) / 2 * t ^ 2
        = 1 - (R / 2) * ((n₀ : ℝ) * t ^ 2) := by dsimp only [R]; field_simp [hn₀_pos.ne']
      _ ≤ (1 - (n₀ : ℝ) * t ^ 2) ^ (R / 2) :=
          bernoulli_rpow_ge (by positivity) hn0t2 (by linarith)
      _ ≤ (‖charFun μ t‖ ^ 2) ^ (R / 2) :=
          Real.rpow_le_rpow (by linarith) (hnorm_sq_ge t) (by positivity)
  have hstep2 : ∫ t in Set.Ioo (-T) T, ‖charFun (P.map X) t‖ ^ n ≤
      ∫ t in {t : ℝ | |t| < ε}, ‖charFun (P.map X) t‖ ^ n :=
    setIntegral_mono_set hint_n.integrableOn (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall hsub)
  have hval : ∫ t in Set.Ioo (-T) T, (1 - (n : ℝ) / 2 * t ^ 2) =
      2 * T - (n : ℝ) / 3 * T ^ 3 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]; ring
  have hge : (5 / 3 : ℝ) * T ≤ 2 * T - (n : ℝ) / 3 * T ^ 3 := by
    have hnT2 : (n : ℝ) * T ^ 2 ≤ 1 := by
      have hsq : T ^ 2 ≤ 1 / (n : ℝ) := by
        have h := pow_le_pow_left₀ hT_pos.le hT_le_inv 2
        rwa [div_pow, one_pow, Real.sq_sqrt hn_pos.le] at h
      calc (n : ℝ) * T ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    nlinarith
  exact hge.trans ((hval ▸ hstep1).trans hstep2)

/-! #### Step C: Tightened Chebyshev Statuljavičus decay -/

private lemma symmDiff_measure_le_tight {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) s ≤ ENNReal.ofReal M * volume s := by
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [Measure.map_apply hsub hs, Measure.prod_apply_symm (hsub hs)]
  refine (lintegral_mono fun y ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) =
    (fun x : ℝ ↦ x + -y) ⁻¹' s by ext x; simp [sub_eq_add_neg]]
  have hb : μ ((fun x : ℝ ↦ x + -y) ⁻¹' s) ≤
      ENNReal.ofReal M * volume ((fun x : ℝ ↦ x + -y) ⁻¹' s) := by
    calc μ ((fun x : ℝ ↦ x + -y) ⁻¹' s)
        = (volume.withDensity (μ.rnDeriv volume)) ((fun x : ℝ ↦ x + -y) ⁻¹' s) := by
          rw [Measure.withDensity_rnDeriv_eq μ volume hμ]
      _ ≤ ∫⁻ _ in (fun x : ℝ ↦ x + -y) ⁻¹' s, ENNReal.ofReal M :=
          (withDensity_apply _ (hs.preimage (by fun_prop))).trans_le
            (setLIntegral_mono_ae' (hs.preimage (by fun_prop)) (hM.mono fun _ hx _ ↦ hx))
      _ = ENNReal.ofReal M * volume ((fun x : ℝ ↦ x + -y) ⁻¹' s) := by
          rw [setLIntegral_const, mul_comm]
  exact hb.trans_eq (by rw [measure_preimage_add_right volume (-y) s])

private lemma volume_Icc_zero_pi_abs_sin_le_tight {r : ℝ} (hr0 : 0 ≤ r) :
    volume {u : ℝ | u ∈ Set.Icc 0 Real.pi ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal (2 * r) := by
  have hsub : {u : ℝ | u ∈ Set.Icc 0 Real.pi ∧ |Real.sin u| ≤ Real.sin r} ⊆
      Set.Icc 0 r ∪ Set.Icc (Real.pi - r) Real.pi := fun u ⟨⟨hu0, hupi⟩, hsin⟩ ↦ by
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hu0, hupi⟩)] at hsin
    rcases le_or_gt u (Real.pi / 2) with hu_half | hu_half
    · exact Or.inl ⟨hu0, le_of_not_gt fun hgt ↦ absurd hsin (not_le_of_gt
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_half hgt))⟩
    · refine Or.inr ⟨le_of_not_gt fun hlt ↦ ?_, hupi⟩
      have hlt' := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith : Real.pi - u ≤ Real.pi / 2) (by linarith : r < Real.pi - u)
      rw [Real.sin_pi_sub] at hlt'; exact absurd hsin (not_le_of_gt hlt')
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [Real.volume_Icc, Real.volume_Icc, sub_zero, show Real.pi - (Real.pi - r) = r by ring,
    ← ENNReal.ofReal_add hr0 hr0, two_mul]

private lemma volume_Icc_symm_abs_sin_le_tight {L r : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) :
    volume {u : ℝ | u ∈ Set.Icc (-L) L ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal (2 * (2 * L + Real.pi) / Real.pi * r) := by
  have hpi : 0 < Real.pi := Real.pi_pos; let m₀ : ℕ := ⌊L / Real.pi⌋₊
  have hsin_shift (k : ℕ) (u : ℝ) : |Real.sin u| = |Real.sin (u + -((k : ℝ) * Real.pi))| := by
    conv_lhs => rw [show u = (u + -((k : ℝ) * Real.pi)) + (k : ℝ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let S_k : ℕ → Set ℝ := fun k ↦
    {u : ℝ | u ∈ Set.Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧ |Real.sin u| ≤ Real.sin r}
  let R_m : Set ℝ := {u : ℝ | u ∈ Set.Icc ((m₀ : ℝ) * Real.pi) L ∧ |Real.sin u| ≤ Real.sin r}
  have hcov0 : {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r} ⊆
      (⋃ k ∈ Finset.range m₀, S_k k) ∪ R_m := fun u ⟨⟨hu0, huL⟩, hsin⟩ ↦
    (le_or_gt ((m₀ : ℝ) * Real.pi) u).elim (fun hum ↦ Or.inr ⟨⟨hum, huL⟩, hsin⟩) fun hum ↦
      Or.inl (Set.mem_iUnion₂.mpr ⟨⌊u / Real.pi⌋₊, Finset.mem_range.mpr
        ((Nat.floor_lt (div_nonneg hu0 hpi.le)).mpr ((div_lt_iff₀ hpi).mpr hum)),
        ⟨⟨(le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg hu0 hpi.le)),
          ((div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (u / Real.pi))).le⟩, hsin⟩⟩)
  have hSk_le : ∀ k : ℕ, volume (S_k k) ≤ ENNReal.ofReal (2 * r) := fun k ↦
    (measure_mono (s := S_k k) (t := (fun u : ℝ ↦ u + -((k : ℝ) * Real.pi)) ⁻¹'
      {v : ℝ | v ∈ Set.Icc 0 Real.pi ∧ |Real.sin v| ≤ Real.sin r})
      fun u ⟨⟨h1, h2⟩, hsin⟩ ↦ ⟨⟨by linarith, by linarith⟩, hsin_shift k u ▸ hsin⟩).trans
      ((measure_preimage_add_right volume _ _).trans_le (volume_Icc_zero_pi_abs_sin_le_tight hr0))
  have hsum_le : volume (⋃ k ∈ Finset.range m₀, S_k k) ≤ ENNReal.ofReal (2 * (m₀ : ℝ) * r) :=
    (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hSk_le k).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]; congr 1; ring))
  have hpos_le : volume {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal ((2 * L + Real.pi) / Real.pi * r) := by
    refine (measure_mono hcov0).trans ((measure_union_le _ _).trans ?_)
    have hL_lt : L < ((m₀ : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (L / Real.pi))
    rcases lt_or_ge (L - (m₀ : ℝ) * Real.pi) (Real.pi / 2) with hθ_half | hθ_half
    · have hRm_le : volume R_m ≤ ENNReal.ofReal r := by
        refine (measure_mono (s := R_m)
          (t := (fun u : ℝ ↦ u + -((m₀ : ℝ) * Real.pi)) ⁻¹' Set.Icc 0 r)
          fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦ ?_).trans_eq
          ((measure_preimage_add_right volume _ _).trans (by rw [Real.volume_Icc, sub_zero]))
        rw [hsin_shift m₀ u, abs_of_nonneg
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)] at hsin
        exact ⟨by linarith, le_of_not_gt fun hgt ↦ absurd hsin (not_le_of_gt
          (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hgt))⟩
      have hd : 2 * (m₀ : ℝ) + 1 ≤ (2 * L + Real.pi) / Real.pi :=
        (le_div_iff₀ hpi).mpr
          (by linarith [(le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg hL hpi.le))])
      refine (add_le_add hsum_le hRm_le).trans ?_; rw [← ENNReal.ofReal_add (by positivity) hr0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · have hRm_le : volume R_m ≤ ENNReal.ofReal (2 * r) :=
        (measure_mono (s := R_m) (t := S_k m₀)
          fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦ ⟨⟨hu1, by linarith⟩, hsin⟩).trans (hSk_le m₀)
      have hd : 2 * (m₀ : ℝ) + 2 ≤ (2 * L + Real.pi) / Real.pi :=
        (le_div_iff₀ hpi).mpr (by linarith)
      refine (add_le_add hsum_le hRm_le).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  let S_pos : Set ℝ := {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r}
  have hcov : {u : ℝ | u ∈ Set.Icc (-L) L ∧ |Real.sin u| ≤ Real.sin r} ⊆
      ((-1 : ℝ) * ·) ⁻¹' S_pos ∪ S_pos := fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦
    (le_total 0 u).elim (fun hu0 ↦ Or.inr ⟨⟨hu0, hu2⟩, hsin⟩) fun hu0 ↦
      Or.inl ⟨⟨by linarith, by linarith⟩, by simpa [neg_one_mul, Real.sin_neg] using hsin⟩
  have hnn : 0 ≤ (2 * L + Real.pi) / Real.pi * r := by positivity
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_preimage_mul_left (by norm_num) S_pos, show |(-1 : ℝ)⁻¹| = 1 by norm_num,
    ENNReal.ofReal_one, one_mul]
  exact (add_le_add hpos_le hpos_le).trans_eq (by rw [← ENNReal.ofReal_add hnn hnn]; ring_nf)

private lemma volume_Icc_sub_pi_abs_sin_le {L r : ℝ} (_hL : 0 ≤ L) (hr0 : 0 < r)
    (_hr_pi : r < Real.pi / 2) (hL_pi : L + r < Real.pi) :
    volume {v : ℝ | v ∈ Set.Icc (-L) L ∧ |Real.sin v| ≤ Real.sin r} ≤
      ENNReal.ofReal (2 * r) := by
  have hpos : ∀ v : ℝ, 0 ≤ v → v ≤ L → |Real.sin v| ≤ Real.sin r → v ≤ r := by
    intro v hv0 hvL hsin
    rcases le_or_gt v (Real.pi / 2) with hv_half | hv_half
    · rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hv0, by linarith⟩)] at hsin
      exact le_of_not_gt fun hgt ↦ absurd hsin (not_le_of_gt
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ r) hv_half hgt))
    · have hpi_v : Real.sin (Real.pi - v) = |Real.sin v| := by
        rw [Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hv0, by linarith⟩)]
      have hgt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ r)
        (by linarith : Real.pi - v ≤ Real.pi / 2) (by linarith : r < Real.pi - v)
      linarith
  have hsub : {v : ℝ | v ∈ Set.Icc (-L) L ∧ |Real.sin v| ≤ Real.sin r} ⊆ Set.Icc (-r) r := by
    intro v ⟨⟨hv1, hv2⟩, hsin⟩
    rcases le_total 0 v with hv0 | hv0
    · exact ⟨by linarith, hpos v hv0 hv2 hsin⟩
    · have hneg := hpos (-v) (by linarith) (by linarith)
        (by simpa [Real.sin_neg, abs_neg] using hsin)
      exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc, sub_neg_eq_add, two_mul]

private lemma integral_sin_sq_lower_param {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M t k γ B : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (hmem : MemLp id 2 μ) (ht : t ≠ 0) (hk : 2 < k ^ 2) (hk_nn : 0 < k) (hγ : 0 < γ)
    (hB : 0 < B)
    (hsin : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * M * γ * B / |t|) → u ≤ Real.sin (γ * u))
    (hvol : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * M * γ * B / |t|) →
      volume {v : ℝ | v ∈ Set.Icc (-(k / 2 * Real.sqrt (variance id μ) * |t|))
          (k / 2 * Real.sqrt (variance id μ) * |t|) ∧ |Real.sin v| ≤ Real.sin (γ * u)} ≤
        ENNReal.ofReal (B * (γ * u))) :
    (1 - 2 / k ^ 2) ^ 3 * |t| ^ 2 / (12 * M ^ 2 * γ ^ 2 * B ^ 2) ≤
      ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM
  have hvar_pos : 0 < variance id μ := variance_pos_of_rnDeriv_ae_le hμ hM hmem
  set σ : ℝ := Real.sqrt (variance id μ); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  let ν : Measure ℝ := (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsub_meas.aemeasurable).mpr inferInstance
  have hsin_cont : Continuous (fun z : ℝ ↦ Real.sin (t * z / 2) ^ 2) := by fun_prop
  rw [← integral_map hsub_meas.aemeasurable hsin_cont.aestronglyMeasurable]
  set a : ℝ := 1 - 2 / k ^ 2
  have ha_pos : 0 < a := sub_pos.mpr ((div_lt_one (by positivity)).mpr hk)
  set K' : ℝ := 2 * M * γ * B / |t|
  have hK'_pos : 0 < K' := by positivity
  have hcheb_Icc : a ≤ ν.real (Set.Icc (-k * σ) (k * σ)) := by
    let Z : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
    have hfst := hmem.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hsnd := hmem.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    have hZ_mem : MemLp Z 2 (μ.prod μ) := hfst.sub hsnd
    have hZ_mean : ∫ p, Z p ∂(μ.prod μ) = 0 := by
      change ∫ p : ℝ × ℝ, (id ∘ Prod.fst) p - (id ∘ Prod.snd) p ∂(μ.prod μ) = 0
      rw [integral_sub (hfst.integrable one_le_two) (hsnd.integrable one_le_two)]
      dsimp only [Function.comp_apply, id_eq]
      have hi1 : ∫ p : ℝ × ℝ, p.1 ∂(μ.prod μ) = ∫ x : ℝ, x ∂μ := by
        simpa using (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm.trans
          (congrArg (∫ x, x ∂·) (measurePreserving_fst (μ := μ) (ν := μ)).map_eq)
      have hi2 : ∫ p : ℝ × ℝ, p.2 ∂(μ.prod μ) = ∫ y : ℝ, y ∂μ := by
        simpa using (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm.trans
          (congrArg (∫ y, y ∂·) (measurePreserving_snd (μ := μ) (ν := μ)).map_eq)
      rw [hi1, hi2, sub_self]
    have hZ_var : variance Z (μ.prod μ) = 2 * σ ^ 2 := by
      rw [show Z = fun p : ℝ × ℝ ↦ id p.1 + (-id) p.2 by ext p; simp [Z, sub_eq_add_neg],
        variance_add_prod hmem hmem.neg, variance_neg, Real.sq_sqrt hvar_pos.le, two_mul]
    have hcheb := meas_ge_le_variance_div_sq hZ_mem (c := k * σ) (by positivity)
    rw [hZ_mean, hZ_var, show 2 * σ ^ 2 / (k * σ) ^ 2 = 2 / k ^ 2 by
      field_simp [hσ_pos.ne']] at hcheb
    simp_rw [sub_zero] at hcheb
    have htail : (μ.prod μ).real {p : ℝ × ℝ | k * σ ≤ |Z p|} ≤ 2 / k ^ 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [map_measureReal_apply hsub_meas measurableSet_Icc]
    refine le_trans ?_ (measureReal_mono fun p (hp : p ∈ {p : ℝ × ℝ | k * σ ≤ |Z p|}ᶜ) ↦ ?_)
    · rw [measureReal_compl (measurableSet_le measurable_const (by fun_prop)), probReal_univ]
      dsimp only [a]; linarith
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
      exact ⟨by linarith [(abs_lt.mp hp).1], by linarith [(abs_lt.mp hp).2]⟩
  have htail : ∀ u : ℝ, 0 < u → u ≤ a / K' →
      a - K' * u ≤ ν.real {z : ℝ | u ≤ |Real.sin (t * z / 2)|} := fun u hu0 huU ↦ by
    have hu_sin : u ≤ Real.sin (γ * u) := hsin u hu0 huU
    let A_r : Set ℝ :=
      {z : ℝ | z ∈ Set.Icc (-k * σ) (k * σ) ∧ |Real.sin (t * z / 2)| ≤ Real.sin (γ * u)}
    have hAr_meas : MeasurableSet A_r := measurableSet_Icc.inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ ↦ |Real.sin (t * z / 2)|)
        measurable_const)
    have hAr_pre : A_r ⊆ ((|t| / 2) * ·) ⁻¹'
        {v : ℝ | v ∈ Set.Icc (-(k / 2 * σ * |t|)) (k / 2 * σ * |t|) ∧
          |Real.sin v| ≤ Real.sin (γ * u)} :=
      fun z ⟨⟨hz1, hz2⟩, hsinz⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, (le_total 0 t).elim
        (fun ht0 ↦ by simpa [abs_of_nonneg ht0, show t / 2 * z = t * z / 2 by ring] using hsinz)
        (fun ht0 ↦ by simpa [abs_of_nonpos ht0, show -t / 2 * z = -(t * z / 2) by ring,
          Real.sin_neg] using hsinz)⟩
    have hAr_vol : volume A_r ≤ ENNReal.ofReal (2 * B * γ * u / |t|) := by
      refine ((measure_mono hAr_pre).trans_eq
        (Real.volume_preimage_mul_left (by positivity) _)).trans
          ((mul_le_mul_right (hvol u hu0 huU) _).trans_eq ?_)
      rw [show |(|t| / 2)⁻¹| = 2 / |t| by rw [abs_of_pos (by positivity)]; field_simp [ht_pos.ne'],
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hAr_ν : ν.real A_r ≤ K' * u := by
      have h1 := (symmDiff_measure_le_tight hμ hM hAr_meas).trans (mul_le_mul_right hAr_vol _)
      rw [← ENNReal.ofReal_mul hM_pos.le, show M * (2 * B * γ * u / |t|) = K' * u by
        dsimp only [K']; ring] at h1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc a - K' * u ≤ ν.real (Set.Icc (-k * σ) (k * σ)) - ν.real A_r := sub_le_sub hcheb_Icc hAr_ν
      _ = ν.real (Set.Icc (-k * σ) (k * σ) \ A_r) := (measureReal_sdiff
          (show A_r ⊆ Set.Icc (-k * σ) (k * σ) from fun _ h ↦ h.1) hAr_meas).symm
      _ ≤ ν.real {z : ℝ | u ≤ |Real.sin (t * z / 2)|} := measureReal_mono fun z ⟨hzIcc, hz_not⟩ ↦
          hu_sin.trans (lt_of_not_ge fun hle ↦ hz_not ⟨hzIcc, hle⟩).le
  have hlow : ENNReal.ofReal (a ^ 3 / (3 * K' ^ 2)) ≤
      ∫⁻ z, ENNReal.ofReal (|Real.sin (t * z / 2)| ^ 2) ∂ν := by
    have hg_nn : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ 2 * u :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by linarith [mem_Ioi.mp hu])
    have hlc := lintegral_comp_eq_lintegral_meas_le_mul ν (f := fun z : ℝ ↦ |Real.sin (t * z / 2)|)
      (g := fun u : ℝ ↦ 2 * u) (ae_of_all _ fun _ ↦ abs_nonneg _)
      (by fun_prop : Measurable fun z : ℝ ↦ |Real.sin (t * z / 2)|).aemeasurable
      (fun u _ ↦ (by fun_prop : Continuous fun v : ℝ ↦ 2 * v).intervalIntegrable 0 u) hg_nn
    have h_eval : ∀ z : ℝ, ∫ u in (0 : ℝ)..|Real.sin (t * z / 2)|, 2 * u =
        |Real.sin (t * z / 2)| ^ 2 := fun z ↦ by
      have hp := integral_pow (a := (0 : ℝ)) (b := |Real.sin (t * z / 2)|) 1
      simp only [pow_one, Nat.cast_one] at hp
      rw [intervalIntegral.integral_const_mul, hp]; ring
    simp only [h_eval] at hlc; rw [hlc]
    set U : ℝ := a / K'; have hU_pos : 0 < U := div_pos ha_pos hK'_pos
    have h1_nn : ∀ u ≤ U, 0 ≤ a - K' * u := fun u huU ↦ by
      nlinarith [mul_div_cancel₀ a hK'_pos.ne', mul_le_mul_of_nonneg_left huU hK'_pos.le]
    have hcont : Continuous (fun u : ℝ ↦ (a - K' * u) * (2 * u)) := by fun_prop
    have hnn_on : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 U)] fun u ↦ (a - K' * u) * (2 * u) :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun u ⟨_, huU⟩ ↦ mul_nonneg (h1_nn u huU) (by linarith))
    have h_poly : ∫ u in (0 : ℝ)..U, (a - K' * u) * (2 * u) = a ^ 3 / (3 * K' ^ 2) := by
      have hderiv : ∀ u ∈ Set.uIcc 0 U,
          HasDerivAt (fun v : ℝ ↦ a * v ^ 2 - 2 * K' * v ^ 3 / 3) ((a - K' * u) * (2 * u)) u :=
        fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul a).congr_deriv
          (show a * (2 * u ^ (2 - 1)) = 2 * a * u by ring) |>.sub
            ((((hasDerivAt_pow 3 u).const_mul (2 * K')).div_const 3).congr_deriv
              (show 2 * K' * (3 * u ^ (3 - 1)) / 3 = 2 * K' * u ^ 2 by ring))).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 U)]
      dsimp only [U]; field_simp [hK'_pos.ne']; ring
    rw [← h_poly, intervalIntegral.integral_of_le hU_pos.le,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn_on]
    refine (setLIntegral_mono' measurableSet_Ioc fun u ⟨hu0, huU⟩ ↦ ?_).trans
      (lintegral_mono_set Set.Ioc_subset_Ioi_self)
    rw [ENNReal.ofReal_mul (h1_nn u huU)]
    exact mul_le_mul' ((ENNReal.ofReal_le_ofReal (htail u hu0 huU)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top ν _))) le_rfl
  simp_rw [sq_abs] at hlow
  have hsin_int : Integrable (fun z : ℝ ↦ Real.sin (t * z / 2) ^ 2) ν :=
    Integrable.of_bound hsin_cont.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_le_one (t * z / 2)])
  rw [← ofReal_integral_eq_lintegral_ofReal hsin_int (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlow
  refine (le_of_eq ?_).trans
    ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlow)
  dsimp only [a, K']; field_simp [hM_pos.ne', hγ.ne', hB.ne', ht_pos.ne']; ring

private lemma norm_charFun_le_exp_neg_integral_sin_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    ‖charFun μ t‖ ≤
      Real.exp (-(∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ))) := by
  have hprod_eq : ((‖charFun μ t‖ : ℂ) ^ 2) =
      ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
    have hconj : starRingEnd ℂ (charFun μ t) =
        ∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ := by
      rw [← charFun_neg, charFun_apply_real]; congr 1 with y; push_cast; ring_nf
    calc ((‖charFun μ t‖ : ℂ) ^ 2)
        = charFun μ t * starRingEnd ℂ (charFun μ t) := (Complex.mul_conj' (charFun μ t)).symm
      _ = (∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ) *
            (∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ) := by
          rw [hconj, charFun_apply_real]; congr 2 with x; push_cast; ring_nf
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * p.1 : ℝ) * Complex.I) *
            Complex.exp ((-(t * p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := (integral_prod_mul _ _).symm
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
          congr 1 with p; rw [← Complex.exp_add]; push_cast; ring_nf
  have hint_diff : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hint_sin : Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * (p.1 - p.2) / 2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_le_one (t * (p.1 - p.2) / 2)])
  have hre : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    have h1 := congrArg RCLike.re hprod_eq
    rw [show RCLike.re ((‖charFun μ t‖ : ℂ) ^ 2) = ‖charFun μ t‖ ^ 2 by
        rw [← Complex.ofReal_pow]; rfl, ← integral_re hint_diff] at h1
    rw [h1]; congr 1 with p; exact Complex.exp_ofReal_mul_I_re (t * (p.1 - p.2))
  have hchar_sq : ‖charFun μ t‖ ^ 2 =
      1 - 2 * ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
    rw [hre]; simp_rw [fun p : ℝ × ℝ ↦ show Real.cos (t * (p.1 - p.2)) =
        1 - 2 * Real.sin (t * (p.1 - p.2) / 2) ^ 2 by
      rw [show t * (p.1 - p.2) = 2 * (t * (p.1 - p.2) / 2) by ring, Real.cos_two_mul',
        Real.cos_sq']; ring]
    rw [integral_sub (integrable_const 1) (hint_sin.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  set I : ℝ := ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ)
  have hexp2 : ‖charFun μ t‖ ^ 2 ≤ Real.exp (-I) ^ 2 :=
    (by linarith : ‖charFun μ t‖ ^ 2 ≤ -2 * I + 1).trans
      ((Real.add_one_le_exp (-2 * I)).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring))
  exact le_of_sq_le_sq hexp2 (Real.exp_pos _).le

/-- Tightened Chebyshev–Statuljavičus exterior characteristic-function bound for `ε ∈ (0, 1]`,
yielding constant `435` in general and `192` when `3 ≤ M`. -/
theorem charFunSupAway_tight_statuljavicus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ : ℕ} {M ε : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    charFunSupAway (P.map X) ε ≤
      Real.exp (-(ε ^ 2 / ((if 3 ≤ M then 192 else 435) * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr hn₀_pos
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hM_low := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hX hvar hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_low
  let μ := (P.map X).convolutionPower n₀
  have : IsProbabilityMeasure μ := inferInstance
  have hμ_max := maxDensity_convPower_le_div_sqrt hX.aemeasurable hM
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hμ_max
  obtain ⟨hmem_μ, hvar_μ⟩ := convPower_memLp_variance hX hvar hn₀
  have hσ_eq : Real.sqrt (variance id μ) = Real.sqrt n₀ := by rw [hvar_μ]
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hI_lower : ∀ t : ℝ, ε ≤ |t| →
      ε ^ 2 / ((if 3 ≤ M then 192 else 435) * M ^ 2) ≤
        ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
    intro t ht
    have ht_pos : 0 < |t| := hε.trans_le ht
    have hsq3 : Real.sqrt 3 ≤ 1.7321 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq1 : (1 : ℝ) ≤ Real.sqrt n₀ := Real.one_le_sqrt.mpr (by exact_mod_cast hn₀)
    split_ifs with hM_ge
    · rcases le_or_gt (|t| * Real.sqrt n₀) 2.45 with hts | hts
      · set k : ℝ := 5.84 / (|t| * Real.sqrt n₀); set γ : ℝ := 101 / 100; set B : ℝ := 2
        have hk_nn : 0 < k := by dsimp [k]; positivity
        have hk_lo : (2.3836 : ℝ) ≤ k := by
          dsimp [k]; rw [le_div_iff₀ (by positivity)]; nlinarith only [hts, hs0, ht_pos]
        have hk2 : 2 < k ^ 2 := by
          have : (2.3836 : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by norm_num) hk_lo 2
          linarith [show (2 : ℝ) < (2.3836 : ℝ) ^ 2 by norm_num]
        have hK_min : (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) ≤ 0.21 := by
          have hden_lo : (12.12 : ℝ) / 2.45 ≤ 2 * (M / Real.sqrt n₀) * γ * B / |t| := by
            have h1 : 2 * (M / Real.sqrt n₀) * γ * B / |t| = 4 * M * γ / (|t| * Real.sqrt n₀) := by
              dsimp [B]; field_simp [hs0.ne', ht_pos.ne']; ring
            rw [h1]
            exact div_le_div₀ (by positivity) (by dsimp [γ]; nlinarith only [hM_ge])
              (by positivity) hts
          have h1k : 1 - 2 / k ^ 2 ≤ 1 :=
            by linarith [div_pos (zero_lt_two' ℝ) (sq_pos_of_pos hk_nn)]
          calc (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|)
              ≤ 1 / ((12.12 : ℝ) / 2.45) := div_le_div₀ zero_le_one h1k (by norm_num) hden_lo
            _ ≤ 0.21 := by norm_num
        have hsin_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
            u ≤ Real.sin (γ * u) := fun u hu0 hu_max ↦ by
          have hu21 : u ≤ 0.21 := hu_max.trans hK_min
          have hs := Real.sin_gt_sub_cube (x := γ * u) (by positivity)
          have hcubic : u ≤ γ * u - (γ * u) ^ 3 / 6 := by
            have hu2 : u ^ 2 ≤ 0.21 ^ 2 := pow_le_pow_left₀ hu0.le hu21 2
            have hid : γ * u - (γ * u) ^ 3 / 6 - u = u * (0.01 - 1.01 ^ 3 / 6 * u ^ 2) := by
              dsimp [γ]; ring
            nlinarith only [hu0, hu2, hid]
          exact hcubic.trans hs.le
        have hvol_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
            volume {v : ℝ | v ∈ Set.Icc (-(k / 2 * Real.sqrt (variance id μ) * |t|))
                (k / 2 * Real.sqrt (variance id μ) * |t|) ∧ |Real.sin v| ≤ Real.sin (γ * u)} ≤
              ENNReal.ofReal (B * (γ * u)) := fun u hu0 hu_max ↦ by
          rw [hσ_eq]
          have hL_eq : k / 2 * Real.sqrt n₀ * |t| = 2.92 := by
            dsimp [k]; field_simp [hs0.ne', ht_pos.ne']; norm_num
          rw [hL_eq]
          have hu21 : u ≤ 0.21 := hu_max.trans hK_min
          refine volume_Icc_sub_pi_abs_sin_le (by norm_num) (by positivity) ?_ ?_
          · dsimp [γ]; linarith
          · dsimp [γ]; linarith
        have hlow := integral_sin_sq_lower_param hac hrn hmem_μ (abs_pos.mp ht_pos) hk2
          hk_nn (by norm_num) (by norm_num) hsin_ok hvol_ok
        refine le_trans ?_ hlow
        have hnum_k : (1 - 2 / (2.3836 : ℝ) ^ 2) ≤ 1 - 2 / k ^ 2 := by
          have : (2.3836 : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by norm_num) hk_lo 2
          gcongr
        have hnum_k3 : (1 - 2 / (2.3836 : ℝ) ^ 2) ^ 3 ≤ (1 - 2 / k ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hnum_k 3
        have hden_le : 12 * (M / Real.sqrt n₀) ^ 2 * γ ^ 2 * B ^ 2 ≤ 48 * γ ^ 2 * M ^ 2 := by
          have hn0_1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
          have hM_div : (M / Real.sqrt n₀) ^ 2 ≤ M ^ 2 := by
            rw [div_pow, Real.sq_sqrt hn₀_pos.le]
            exact div_le_self (sq_nonneg M) hn0_1
          calc 12 * (M / Real.sqrt n₀) ^ 2 * γ ^ 2 * B ^ 2
              ≤ 12 * M ^ 2 * γ ^ 2 * 2 ^ 2 := by dsimp [B]; gcongr
            _ = 48 * γ ^ 2 * M ^ 2 := by ring
        have hconst : (48 * γ ^ 2 : ℝ) ≤ 192 * (1 - 2 / (2.3836 : ℝ) ^ 2) ^ 3 := by
          dsimp [γ]; norm_num
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc ε ^ 2 * (12 * (M / Real.sqrt n₀) ^ 2 * γ ^ 2 * B ^ 2)
            ≤ |t| ^ 2 * (48 * γ ^ 2 * M ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ hε.le ht 2) hden_le (by positivity) (by positivity)
          _ = (48 * γ ^ 2) * (|t| ^ 2 * M ^ 2) := by ring
          _ ≤ (192 * (1 - 2 / (2.3836 : ℝ) ^ 2) ^ 3) * (|t| ^ 2 * M ^ 2) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ ≤ (192 * (1 - 2 / k ^ 2) ^ 3) * (|t| ^ 2 * M ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_k3 (by norm_num))
                (by positivity)
          _ = (1 - 2 / k ^ 2) ^ 3 * |t| ^ 2 * (192 * M ^ 2) := by ring
      · set k : ℝ := 16 / 5; set γ : ℝ := 101 / 100
        set B : ℝ := 2 * (k * Real.sqrt n₀ * |t| + Real.pi) / Real.pi
        have hk2 : 2 < k ^ 2 := by dsimp [k]; norm_num
        have hB_pos : 0 < B := by dsimp [B]; positivity
        have hK_min : (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) ≤ 0.09 := by
          have hB_lo : 2 * k * Real.sqrt n₀ * |t| / Real.pi ≤ B := by
            dsimp [B]; rw [div_le_div_iff_of_pos_right Real.pi_pos]; nlinarith only [Real.pi_pos]
          have hK_lo : 12 * γ * k / Real.pi ≤ 2 * (M / Real.sqrt n₀) * γ * B / |t| := by
            calc 12 * γ * k / Real.pi
                = 2 * (3 / Real.sqrt n₀) * γ * (2 * k * Real.sqrt n₀ * |t| / Real.pi) / |t| := by
                  field_simp [hs0.ne', ht_pos.ne', Real.pi_ne_zero]; ring
              _ ≤ 2 * (M / Real.sqrt n₀) * γ * B / |t| := by gcongr
          have hden_lo : (1 - 2 / k ^ 2) / (12 * γ * k / Real.pi) ≤ 0.09 := by
            rw [div_le_iff₀ (by positivity)]
            have h0 : (1 - 2 / (16 / 5 : ℝ) ^ 2) * 3.1416 ≤
                0.09 * (12 * (101 / 100) * (16 / 5)) := by norm_num
            calc 1 - 2 / k ^ 2 ≤ 0.09 * (12 * γ * k) / 3.1416 := by
                  rw [le_div_iff₀ (by norm_num)]; exact h0
              _ ≤ 0.09 * (12 * γ * k) / Real.pi :=
                  div_le_div_of_nonneg_left (by positivity) Real.pi_pos hpi_hi.le
              _ = 0.09 * (12 * γ * k / Real.pi) := by ring
          exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_lo).trans hden_lo
        have hsin_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
            u ≤ Real.sin (γ * u) := fun u hu0 hu_max ↦ by
          have hu09 : u ≤ 0.09 := hu_max.trans hK_min
          have hs := Real.sin_gt_sub_cube (x := γ * u) (by positivity)
          have hcubic : u ≤ γ * u - (γ * u) ^ 3 / 6 := by
            have hu2 : u ^ 2 ≤ 0.09 ^ 2 := pow_le_pow_left₀ hu0.le hu09 2
            have hid : γ * u - (γ * u) ^ 3 / 6 - u = u * (0.01 - 1.01 ^ 3 / 6 * u ^ 2) := by
              dsimp [γ]; ring
            nlinarith only [hu0, hu2, hid]
          exact hcubic.trans hs.le
        have hvol_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
            volume {v : ℝ | v ∈ Set.Icc (-(k / 2 * Real.sqrt (variance id μ) * |t|))
                (k / 2 * Real.sqrt (variance id μ) * |t|) ∧ |Real.sin v| ≤ Real.sin (γ * u)} ≤
              ENNReal.ofReal (B * (γ * u)) := fun u hu0 _ ↦ by
          rw [hσ_eq]
          refine (volume_Icc_symm_abs_sin_le_tight (by positivity) (by positivity)).trans_eq ?_
          congr 1; dsimp [B]; ring
        have hlow := integral_sin_sq_lower_param hac hrn hmem_μ (abs_pos.mp ht_pos) hk2
          (by norm_num) (by norm_num) hB_pos hsin_ok hvol_ok
        refine le_trans ?_ hlow
        have hden_eq : 12 * (M / Real.sqrt n₀) ^ 2 * γ ^ 2 * B ^ 2 =
            48 * γ ^ 2 / Real.pi ^ 2 * M ^ 2 * (k * |t| + Real.pi / Real.sqrt n₀) ^ 2 := by
          dsimp [B]; field_simp [hs0.ne', Real.pi_ne_zero]; ring
        rw [hden_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hinv_le : 1 / Real.sqrt n₀ ≤ |t| / 2.45 := by
          rw [div_le_div_iff₀ hs0 (by norm_num)]; linarith
        have hprod_le : ε * (k * |t| + Real.pi / Real.sqrt n₀) ≤ (3.2 + 3.1416 / 2.45) * |t| := by
          have h1 : k * |t| + Real.pi / Real.sqrt n₀ ≤ (3.2 + 3.1416 / 2.45) * |t| := by
            have hpi_div : Real.pi / Real.sqrt n₀ ≤ 3.1416 * (|t| / 2.45) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul hpi_hi.le (by simpa [one_div] using hinv_le)
                (by positivity) (by norm_num)
            linarith [show k * |t| = 3.2 * |t| by dsimp [k]; ring,
              show 3.1416 * (|t| / 2.45) = (3.1416 / 2.45) * |t| by ring]
          exact (mul_le_mul_of_nonneg_right hε1 (by positivity)).trans (by linarith)
        have hsq_le : (ε * (k * |t| + Real.pi / Real.sqrt n₀)) ^ 2 ≤
            (3.2 + 3.1416 / 2.45) ^ 2 * |t| ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hprod_le 2).trans_eq (by ring)
        have hnum_c : 48 * (101 / 100 : ℝ) ^ 2 * (3.2 + 3.1416 / 2.45) ^ 2 ≤
            192 * (1 - 2 / (16 / 5 : ℝ) ^ 2) ^ 3 * (3.1415 : ℝ) ^ 2 := by norm_num
        have hpi2 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
        calc ε ^ 2 * (48 * γ ^ 2 / Real.pi ^ 2 * M ^ 2 * (k * |t| + Real.pi / Real.sqrt n₀) ^ 2)
            = (48 * γ ^ 2 / Real.pi ^ 2) *
                (ε * (k * |t| + Real.pi / Real.sqrt n₀)) ^ 2 * M ^ 2 := by ring
          _ ≤ (48 * γ ^ 2 / Real.pi ^ 2) * ((3.2 + 3.1416 / 2.45) ^ 2 * |t| ^ 2) * M ^ 2 := by
              gcongr
          _ = (48 * γ ^ 2 * (3.2 + 3.1416 / 2.45) ^ 2) / Real.pi ^ 2 * (|t| ^ 2 * M ^ 2) := by ring
          _ ≤ (192 * (1 - 2 / k ^ 2) ^ 3 * Real.pi ^ 2) / Real.pi ^ 2 * (|t| ^ 2 * M ^ 2) := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
                (by positivity)
              dsimp [k, γ]
              exact hnum_c.trans (mul_le_mul_of_nonneg_left hpi2 (by positivity))
          _ = (1 - 2 / k ^ 2) ^ 3 * |t| ^ 2 * (192 * M ^ 2) := by
              field_simp [Real.pi_ne_zero]
    · set k : ℝ := 18 / 5; set γ : ℝ := 109 / 100
      set B : ℝ := 2 * (k * Real.sqrt n₀ * |t| + Real.pi) / Real.pi
      have hk2 : 2 < k ^ 2 := by dsimp [k]; norm_num
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hK_min : (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) ≤ 0.6 := by
        have hM_s : 1 / (2 * Real.sqrt 3) ≤ (M / Real.sqrt n₀) * Real.sqrt n₀ := by
          rwa [div_mul_cancel₀ _ hs0.ne']
        have hK_lo : 2 * γ * k / (Real.sqrt 3 * Real.pi) ≤
            2 * (M / Real.sqrt n₀) * γ * B / |t| := by
          have hB_lo : 2 * k * Real.sqrt n₀ * |t| / Real.pi ≤ B := by
            dsimp [B]; rw [div_le_div_iff_of_pos_right Real.pi_pos]; nlinarith only [Real.pi_pos]
          calc 2 * γ * k / (Real.sqrt 3 * Real.pi)
              = 2 * (1 / (2 * Real.sqrt 3)) * γ * (2 * k / Real.pi) := by
                field_simp [Real.pi_ne_zero]
            _ ≤ 2 * ((M / Real.sqrt n₀) * Real.sqrt n₀) * γ * (2 * k / Real.pi) := by gcongr
            _ = 2 * (M / Real.sqrt n₀) * γ * (2 * k * Real.sqrt n₀ * |t| / Real.pi) / |t| := by
                field_simp [ht_pos.ne', Real.pi_ne_zero]
            _ ≤ 2 * (M / Real.sqrt n₀) * γ * B / |t| := by gcongr
        have hden_lo : (1 - 2 / k ^ 2) / (2 * γ * k / (Real.sqrt 3 * Real.pi)) ≤ 0.6 := by
          rw [div_le_iff₀ (by positivity)]
          have h0 : (1 - 2 / (18 / 5 : ℝ) ^ 2) * (1.7321 * 3.1416) ≤
              0.6 * (2 * (109 / 100) * (18 / 5)) := by norm_num
          have h1 : Real.sqrt 3 * Real.pi ≤ 1.7321 * 3.1416 :=
            mul_le_mul hsq3 hpi_hi.le Real.pi_pos.le (by norm_num)
          calc 1 - 2 / k ^ 2 ≤ 0.6 * (2 * γ * k) / (1.7321 * 3.1416) := by
                rw [le_div_iff₀ (by norm_num)]; exact h0
            _ ≤ 0.6 * (2 * γ * k) / (Real.sqrt 3 * Real.pi) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            _ = 0.6 * (2 * γ * k / (Real.sqrt 3 * Real.pi)) := by ring
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_lo).trans hden_lo
      have hsin_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
          u ≤ Real.sin (γ * u) := fun u hu0 hu_max ↦ by
        have hu6 : u ≤ 0.6 := hu_max.trans hK_min
        have hs := Real.sin_gt_sub_cube (x := γ * u) (by positivity)
        have hcubic : u ≤ γ * u - (γ * u) ^ 3 / 6 := by
          have hu2 : u ^ 2 ≤ 0.36 := by
            have := pow_le_pow_left₀ hu0.le hu6 2; linarith
          have hid : γ * u - (γ * u) ^ 3 / 6 - u = u * (0.09 - 1.09 ^ 3 / 6 * u ^ 2) := by
            dsimp [γ]; ring
          nlinarith only [hu0, hu2, hid]
        exact hcubic.trans hs.le
      have hvol_ok : ∀ u, 0 < u → u ≤ (1 - 2 / k ^ 2) / (2 * (M / Real.sqrt n₀) * γ * B / |t|) →
          volume {v : ℝ | v ∈ Set.Icc (-(k / 2 * Real.sqrt (variance id μ) * |t|))
              (k / 2 * Real.sqrt (variance id μ) * |t|) ∧ |Real.sin v| ≤ Real.sin (γ * u)} ≤
            ENNReal.ofReal (B * (γ * u)) := fun u hu0 _ ↦ by
        rw [hσ_eq]
        refine (volume_Icc_symm_abs_sin_le_tight (by positivity) (by positivity)).trans_eq ?_
        congr 1; dsimp [B]; ring
      have hlow := integral_sin_sq_lower_param hac hrn hmem_μ (abs_pos.mp ht_pos) hk2
        (by norm_num) (by norm_num) hB_pos hsin_ok hvol_ok
      refine le_trans ?_ hlow
      have hden_eq : 12 * (M / Real.sqrt n₀) ^ 2 * γ ^ 2 * B ^ 2 =
          48 * γ ^ 2 / Real.pi ^ 2 * M ^ 2 * (k * |t| + Real.pi / Real.sqrt n₀) ^ 2 := by
        dsimp [B]; field_simp [hs0.ne', Real.pi_ne_zero]; ring
      rw [hden_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod_le : ε * (k * |t| + Real.pi / Real.sqrt n₀) ≤ (3.6 + 3.1416) * |t| := by
        have h1 : ε * (k * |t|) ≤ 3.6 * |t| := by
          calc ε * (k * |t|) ≤ 1 * (k * |t|) := mul_le_mul_of_nonneg_right hε1 (by positivity)
            _ = 3.6 * |t| := by dsimp [k]; ring
        have h2 : ε * (Real.pi / Real.sqrt n₀) ≤ 3.1416 * |t| := by
          have hdiv : Real.pi / Real.sqrt n₀ ≤ 3.1416 := by
            exact (div_le_self Real.pi_pos.le hsq1).trans hpi_hi.le
          calc ε * (Real.pi / Real.sqrt n₀) ≤ |t| * 3.1416 :=
                mul_le_mul ht hdiv (by positivity) (by positivity)
            _ = 3.1416 * |t| := by ring
        linarith [show ε * (k * |t| + Real.pi / Real.sqrt n₀) =
          ε * (k * |t|) + ε * (Real.pi / Real.sqrt n₀) by ring]
      have hsq_le : (ε * (k * |t| + Real.pi / Real.sqrt n₀)) ^ 2 ≤ (3.6 + 3.1416) ^ 2 * |t| ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hprod_le 2).trans_eq (by ring)
      have hnum_c : 48 * (109 / 100 : ℝ) ^ 2 * (3.6 + 3.1416) ^ 2 ≤
          435 * (1 - 2 / (18 / 5 : ℝ) ^ 2) ^ 3 * (3.1415 : ℝ) ^ 2 := by norm_num
      have hpi2 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
      calc ε ^ 2 * (48 * γ ^ 2 / Real.pi ^ 2 * M ^ 2 * (k * |t| + Real.pi / Real.sqrt n₀) ^ 2)
          = (48 * γ ^ 2 / Real.pi ^ 2) *
              (ε * (k * |t| + Real.pi / Real.sqrt n₀)) ^ 2 * M ^ 2 := by ring
        _ ≤ (48 * γ ^ 2 / Real.pi ^ 2) * ((3.6 + 3.1416) ^ 2 * |t| ^ 2) * M ^ 2 := by gcongr
        _ = (48 * γ ^ 2 * (3.6 + 3.1416) ^ 2) / Real.pi ^ 2 * (|t| ^ 2 * M ^ 2) := by ring
        _ ≤ (435 * (1 - 2 / k ^ 2) ^ 3 * Real.pi ^ 2) / Real.pi ^ 2 * (|t| ^ 2 * M ^ 2) := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
              (by positivity)
            dsimp [k, γ]
            exact hnum_c.trans (mul_le_mul_of_nonneg_left hpi2 (by positivity))
        _ = (1 - 2 / k ^ 2) ^ 3 * |t| ^ 2 * (435 * M ^ 2) := by
            field_simp [Real.pi_ne_zero]
  refine charFunSupAway_le_iff.mpr fun t ht ↦ ?_
  have hpow : ‖charFun (P.map X) t‖ ^ n₀ ≤ ‖charFun μ t‖ := by
    rw [Measure.charFun_convolutionPower, norm_pow]
  have hle_exp : ‖charFun μ t‖ ≤
      Real.exp (-(ε ^ 2 / ((if 3 ≤ M then 192 else 435) * M ^ 2))) :=
    (norm_charFun_le_exp_neg_integral_sin_sq μ t).trans
      (Real.exp_le_exp.mpr (neg_le_neg (hI_lower t ht)))
  have hpow_rpow : ‖charFun (P.map X) t‖ = (‖charFun (P.map X) t‖ ^ n₀) ^ ((n₀ : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn₀.ne'), Real.rpow_one]
  rw [hpow_rpow]
  refine (Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hpow.trans hle_exp)
    (by positivity)).trans_eq ?_
  rw [← Real.exp_mul]; congr 1; field_simp [hn₀.ne']

end Papers.arxiv_2208_09534
