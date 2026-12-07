module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2204_04436.BoundedVariationSmoothness
public import Papers.arxiv_2204_04436.PolynomialUnitInterval

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Polynomial Projection Rates on `[0, 1]` for `X^s([0, 1])`

This module formalizes the polynomial `L₂`-projection error bounds (both shifted Chebyshev and
shifted Legendre, for both real- and complex-valued functions in `X^s([0, 1])`) from Felix Bartel,
*Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v3`, Subsection 4.2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.chebyshev01Coeff`,
  `Papers.arxiv_2204_04436.chebyshev01Coeff_eq_sub`,
  `Papers.arxiv_2204_04436.norm_chebyshev01Coeff_le_of_memXSDeriv`: shifted Chebyshev
  coefficients on `[0, 1]`, their exact integral recurrence, and `O(V / (2^s k⋯(k-s)))` decay.
* `Papers.arxiv_2204_04436.shiftedChebyshevCoeff`,
  `Papers.arxiv_2204_04436.shiftedChebyshevProj`,
  `Papers.arxiv_2204_04436.integral_sub_shiftedChebyshevProj_norm_sq_le`: shifted Chebyshev
  projection rate in `L₂((0, 1), μ_cheb)` for both `ℝ`- and `ℂ`-valued functions in `X^s`.
* `Papers.arxiv_2204_04436.integral_sub_legendreProj_sq_le_of_memXSDeriv`,
  `Papers.arxiv_2204_04436.legendreProjComplex`,
  `Papers.arxiv_2204_04436.integral_sub_legendreProjComplex_sq_le_of_memXSDeriv`: repaired
  Legendre projection rate `\eqref{eq:legbound}` (`V → V²`) in `L₂((0, 1), dx)` for both `ℝ`-
  and `ℂ`-valued functions.

## Source correspondence

* `paper_expand.tex`: Subsection 4.2 (Legendre and Chebyshev
  projection rates `\eqref{eq:legbound}`, lines 812–845).

## Formalization Notes

* Line 822 (`\eqref{eq:legbound}`): the squared `L₂` projection bound scales quadratically in the
  total variation `V = Var_{[0,1]}(f^{(s)})`, i.e. `2 V² / (π (s + 1/2) (m - s)^{2s+1})`, rather
  than linearly in `V`.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real Polynomial

local instance instFactOneLeTwoENNRealRates : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-! ### Shifted Chebyshev Coefficients on `[0, 1]` and Derivative Recurrence -/

/-- The `k`-th Chebyshev cosine coefficient of `f : ℝ → E` on `[0, 1]`:
`c_k(f) = (2 / π) ∫_0^π cos(k θ) • f((cos θ + 1) / 2) dθ`. -/
noncomputable def chebyshev01Coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℕ) : E :=
  (2 / Real.pi) • ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • f ((Real.cos θ + 1) / 2)

theorem chebyshev01Coeff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℕ) :
    chebyshev01Coeff f k =
      (2 / Real.pi) •
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • f ((Real.cos θ + 1) / 2) := by
  unfold chebyshev01Coeff; rfl

theorem chebyshev01Coeff_apply_real (f : ℝ → ℝ) (k : ℕ) :
    chebyshev01Coeff f k =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) * f ((Real.cos θ + 1) / 2) := by
  unfold chebyshev01Coeff; simp [smul_eq_mul]

theorem chebyshev01Coeff_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {f : ℝ → E}
    (hf : IntervalIntegrable (fun θ ↦ f ((Real.cos θ + 1) / 2)) volume 0 Real.pi) (k : ℕ) :
    T (chebyshev01Coeff f k) = chebyshev01Coeff (fun x ↦ T (f x)) k := by
  have hint : IntervalIntegrable
      (fun θ ↦ Real.cos ((k : ℝ) * θ) • f ((Real.cos θ + 1) / 2)) volume 0 Real.pi :=
    hf.continuousOn_smul (by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).continuousOn
  rw [chebyshev01Coeff_def, chebyshev01Coeff_def, map_smul, ← T.intervalIntegral_comp_comm hint]
  congr 2; ext θ; exact map_smul T _ _

private noncomputable def chebHalf (θ : ℝ) : ℝ := (Real.cos θ + 1) / 2

private lemma hasDerivAt_chebHalf (θ : ℝ) :
    HasDerivAt chebHalf (-(1 / 2 : ℝ) * Real.sin θ) θ :=
  (((Real.hasDerivAt_cos θ).add_const (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)

private lemma chebHalf_mem_Icc (θ : ℝ) : chebHalf θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by dsimp only [chebHalf]; linarith [Real.neg_one_le_cos θ],
   by dsimp only [chebHalf]; linarith [Real.cos_le_one θ]⟩

/-- **Shifted Chebyshev derivative recurrence on `[0, 1]`**: if `u` is the integral primitive of
`u'` on `[0, 1]` and `u' ∘ chebHalf` is integrable on `[0, π]`, then for all `k ≥ 1`,
`c_k(u) = (1 / (4 k)) • (c_{k - 1}(u') - c_{k + 1}(u'))`. -/
theorem chebyshev01Coeff_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u u' : ℝ → E} (hu'_int : IntervalIntegrable u' volume 0 1)
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 + ∫ x in (0 : ℝ)..t, u' x)
    (hu'_cheb : IntervalIntegrable (fun θ ↦ u' ((Real.cos θ + 1) / 2)) volume 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) :
    chebyshev01Coeff u k =
      ((1 : ℝ) / (4 * (k : ℝ))) • (chebyshev01Coeff u' (k - 1) - chebyshev01Coeff u' (k + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let w : ℝ → E := fun α ↦ ((1 / 2 : ℝ) * Real.sin α) • u' (chebHalf α)
  have hw_int : IntervalIntegrable w volume 0 Real.pi := by
    have hnonpos : IntervalIntegrable (fun α ↦ (-(1 / 2 : ℝ) * Real.sin α) • u' (chebHalf α))
        volume 0 Real.pi := by
      refine (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos (f := chebHalf)
        (f' := fun α ↦ -(1 / 2 : ℝ) * Real.sin α) (g := u')
        ((Real.continuous_cos.add continuous_const).div_const 2).continuousOn
        (fun α _ ↦ hasDerivAt_chebHalf α) (fun α hα ↦ ?_)).mpr ?_
      · rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hα
        linarith [(Real.sin_pos_of_mem_Ioo hα).le]
      · rw [show chebHalf 0 = 1 by simp [chebHalf], show chebHalf Real.pi = 0 by simp [chebHalf]]
        exact hu'_int.symm
    exact hnonpos.neg.congr fun α _ ↦ by simp [w, neg_smul, neg_mul]
  have hu_prim : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      u (chebHalf θ) = u 1 - ∫ α in (0 : ℝ)..θ, w α := fun θ hθ ↦ by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (f := chebHalf)
      (f' := fun α ↦ -(1 / 2 : ℝ) * Real.sin α) (g := u') (a := 0) (b := θ)
      ((Real.continuous_cos.add continuous_const).div_const 2).continuousOn
      (fun α _ ↦ hasDerivAt_chebHalf α) (fun α hα ↦ by
        rw [min_eq_left hθ.1, max_eq_right hθ.1] at hα
        linarith [(Real.sin_pos_of_mem_Ioo ⟨hα.1, hα.2.trans_le hθ.2⟩).le])
    rw [show chebHalf 0 = 1 by simp [chebHalf]] at hsub
    dsimp only [Function.comp_def] at hsub
    have hm := chebHalf_mem_Icc θ
    have hsplit : (∫ x in (0 : ℝ)..1, u' x) =
        (∫ x in (0 : ℝ)..chebHalf θ, u' x) + ∫ x in chebHalf θ..1, u' x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hu'_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hm.1]
          exact Set.Icc_subset_Icc le_rfl hm.2))
        (hu'_int.mono_set (by
          rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hm.2]
          exact Set.Icc_subset_Icc hm.1 le_rfl))).symm
    have hneg : ∫ α in (0 : ℝ)..θ, w α = -∫ α in (0 : ℝ)..θ,
        (-(1 / 2 : ℝ) * Real.sin α) • u' (chebHalf α) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun α _ ↦ by simp [w, neg_smul, neg_mul]
    rw [hu_eq (chebHalf θ) hm, hu_eq 1 ⟨zero_le_one, le_rfl⟩, hneg, hsub,
      intervalIntegral.integral_symm (chebHalf θ) 1, neg_neg, hsplit]
    abel
  let φ : ℝ → ℝ := fun θ ↦ Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (k : ℝ)
  have hφ_deriv (θ : ℝ) : HasDerivAt φ (Real.cos ((k : ℝ) * θ)) θ :=
    (((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv
      (by field_simp [hk_pos.ne'])
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
    Real.pi_pos.le hφ_cd hw_int
  simp_rw [fun θ ↦ (hφ_deriv θ).deriv] at hibp
  rw [show φ Real.pi = 0 by simp [φ, Real.sin_nat_mul_pi], zero_smul, zero_sub] at hibp
  have hint_const : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • u 1 = 0 := by
    have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hφ_deriv θ)
        ((by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).intervalIntegrable 0 Real.pi)]
      simp [φ, Real.sin_nat_mul_pi]
    rw [intervalIntegral.integral_smul_const, h0, zero_smul]
  have hint_u : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • u (chebHalf θ) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos ((k : ℝ) * θ) • u 1 - Real.cos ((k : ℝ) * θ) • ∫ α in (0 : ℝ)..θ, w α) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; rw [hu_prim θ hθ, smul_sub]
  have hint_p : IntervalIntegrable
      (fun θ ↦ Real.cos ((k : ℝ) * θ) • ∫ α in (0 : ℝ)..θ, w α) volume 0 Real.pi := by
    have hc : ContinuousOn (fun θ ↦ ∫ α in (0 : ℝ)..θ, w α) (Set.Icc 0 Real.pi) := by
      simpa only [Set.uIcc_of_le Real.pi_pos.le] using
        intervalIntegral.continuousOn_primitive_interval' hw_int (by simp [Real.pi_pos.le])
    exact (hc.intervalIntegrable_of_Icc Real.pi_pos.le).continuousOn_smul
      (by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).continuousOn
  have htrig (θ : ℝ) : φ θ • w θ = ((1 : ℝ) / (4 * (k : ℝ))) •
      (Real.cos (((k - 1 : ℕ) : ℝ) * θ) • u' (chebHalf θ) -
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) • u' (chebHalf θ)) := by
    have hcos_sub := Real.cos_sub ((k : ℝ) * θ) θ
    have hcos_add := Real.cos_add ((k : ℝ) * θ) θ
    rw [show (k : ℝ) * θ - θ = ((k - 1 : ℕ) : ℝ) * θ by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring] at hcos_sub
    rw [show (k : ℝ) * θ + θ = ((k + 1 : ℕ) : ℝ) * θ by push_cast; ring] at hcos_add
    dsimp only [φ, w]; rw [← sub_smul, smul_smul, smul_smul]; congr 1
    calc Real.sin ((k : ℝ) * θ) / (k : ℝ) * ((1 / 2 : ℝ) * Real.sin θ)
        = (1 / (4 * (k : ℝ))) * (2 * (Real.sin ((k : ℝ) * θ) * Real.sin θ)) := by
            field_simp [hk_pos.ne']; ring
      _ = (1 / (4 * (k : ℝ))) *
          (Real.cos (((k - 1 : ℕ) : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
            congr 1; linarith [hcos_sub, hcos_add]
  have hint_cos (m : ℕ) : IntervalIntegrable
      (fun θ ↦ Real.cos ((m : ℝ) * θ) • u' (chebHalf θ)) volume 0 Real.pi :=
    hu'_cheb.continuousOn_smul
      (by fun_prop : Continuous fun θ ↦ Real.cos ((m : ℝ) * θ)).continuousOn
  rw [chebyshev01Coeff_def]
  change (2 / Real.pi) • ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • u (chebHalf θ) = _
  rw [hint_u, intervalIntegral.integral_sub (intervalIntegrable_const.continuousOn_smul
      (by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).continuousOn) hint_p,
    hint_const, zero_sub, hibp, neg_neg]
  simp_rw [htrig]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_sub (hint_cos (k - 1)) (hint_cos (k + 1)),
    chebyshev01Coeff_def, chebyshev01Coeff_def, ← smul_sub, smul_comm]; rfl

private lemma intervalIntegrable_cheb_of_boundedVariationOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun θ ↦ f ((Real.cos θ + 1) / 2)) volume 0 Real.pi := by
  have hbv : BoundedVariationOn (fun θ ↦ f (chebHalf θ)) (Set.Icc 0 Real.pi) :=
    ne_top_of_le_ne_top hf <| eVariationOn.comp_le_of_antitoneOn f chebHalf
      (fun a ha b hb hab ↦ by
        dsimp only [chebHalf]; linarith [Real.strictAntiOn_cos.antitoneOn ha hb hab])
      (fun θ _ ↦ chebHalf_mem_Icc θ)
  exact hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.pi_pos.le])

private lemma norm_integral_cos_mul_le_of_boundedVariationOn {𝕜 : Type*} [RCLike 𝕜]
    {h : ℝ → 𝕜} (hh : BoundedVariationOn h (Set.Icc (0 : ℝ) Real.pi)) {k : ℕ} (hk : 1 ≤ k) :
    ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • h θ‖ ≤
      (eVariationOn h (Set.Icc (0 : ℝ) Real.pi)).toReal / (k : ℝ) := by
  set I : 𝕜 := ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • h θ
  by_cases hI0 : I = 0
  · rw [hI0, norm_zero]; positivity
  have hI_pos : 0 < ‖I‖ := norm_pos_iff.mpr hI0
  set u : 𝕜 := starRingEnd 𝕜 I / (‖I‖ : 𝕜)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hI_pos, div_self hI_pos.ne']
  have hu_re : RCLike.re (u * I) = ‖I‖ := by
    rw [div_mul_eq_mul_div, RCLike.conj_mul, show ((‖I‖ : 𝕜) ^ 2) / (‖I‖ : 𝕜) = (‖I‖ : 𝕜) by
      have hn : (‖I‖ : 𝕜) ≠ 0 := by exact_mod_cast hI_pos.ne'
      field_simp [hn], RCLike.ofReal_re]
  let L : 𝕜 →L[ℝ] ℝ := RCLike.reCLM.comp (ContinuousLinearMap.mul ℝ 𝕜 u)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, RCLike.reCLM_apply,
      ContinuousLinearMap.mul_apply', Real.norm_eq_abs, one_mul]
    exact (RCLike.abs_re_le_norm _).trans ((norm_mul_le _ _).trans (by rw [hu_norm, one_mul]))
  have hint_cos : IntervalIntegrable
      (fun θ ↦ Real.cos ((k : ℝ) * θ) • h θ) volume 0 Real.pi :=
    (hh.intervalIntegrable (by rw [Set.uIcc_of_le Real.pi_pos.le])).continuousOn_smul
      (by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).continuousOn
  have hL_int : L I = ∫ θ in (0 : ℝ)..Real.pi, L (h θ) * Real.cos ((k : ℝ) * θ) := by
    dsimp only [I]; rw [← L.intervalIntegral_comp_comm hint_cos]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hL_eq : ‖I‖ = |∫ θ in (0 : ℝ)..Real.pi, L (h θ) * Real.cos ((k : ℝ) * θ)| := by
    rw [← hL_int, show L I = RCLike.re (u * I) from rfl, hu_re, abs_of_pos hI_pos]
  have hL_bv : BoundedVariationOn (fun θ ↦ L (h θ)) (Set.Icc (0 : ℝ) Real.pi) :=
    L.lipschitzWith.comp_boundedVariationOn hh
  have hL_var : eVariationOn (fun θ ↦ L (h θ)) (Set.Icc (0 : ℝ) Real.pi) ≤
      eVariationOn h (Set.Icc (0 : ℝ) Real.pi) := by
    have h1 := LipschitzOnWith.comp_eVariationOn_le (L.lipschitzWith.lipschitzOnWith)
      (g := h) (s := Set.Icc (0 : ℝ) Real.pi) (Set.mapsTo_univ _ _)
    have hle1 : (‖L‖₊ : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hL_norm)
    exact h1.trans ((mul_le_mul_of_nonneg_right hle1 bot_le).trans_eq (one_mul _))
  have hosc := Polynomial.Chebyshev.abs_integral_mul_cos_le_of_boundedVariationOn
    (a := 0) (b := Real.pi) (ω := (k : ℝ)) Real.pi_pos.le (Nat.cast_pos.mpr hk) hL_bv
  rw [mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, mul_zero, mul_zero, sub_self, abs_zero,
    zero_add, mul_zero, zero_add, one_mul] at hosc
  rw [hL_eq]
  exact hosc.trans (div_le_div_of_nonneg_right (ENNReal.toReal_mono hh hL_var) (Nat.cast_nonneg k))

private lemma fallingProd_pos {k r : ℕ} (h : r ≤ k) :
    0 < ∏ i ∈ Finset.range r, ((k - i : ℕ) : ℝ) :=
  Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)

private lemma fallingProd_succ_left (k r : ℕ) :
    (∏ i ∈ Finset.range (r + 1), ((k - i : ℕ) : ℝ)) =
      (k : ℝ) * ∏ i ∈ Finset.range r, (((k - 1) - i : ℕ) : ℝ) := by
  rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by congr 1; omega

private lemma fallingProd_mono_left {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    (∏ i ∈ Finset.range r, ((a - i : ℕ) : ℝ)) ≤ ∏ i ∈ Finset.range r, ((b - i : ℕ) : ℝ) := by
  gcongr

/-- Decay of shifted Chebyshev coefficients on `[0, 1]` for functions in `X^s([0, 1])`:
`‖chebyshev01Coeff f k‖ ≤ (2 V / π) / (2^s k (k - 1) ⋯ (k - s))` for all `k > s`. -/
theorem norm_chebyshev01Coeff_le_of_memXSDeriv {𝕜 : Type*} [RCLike 𝕜] :
    ∀ {s : ℕ} {f g : ℝ → 𝕜} {V : ℝ}, 0 ≤ V →
      MemXSDeriv s f g → eVariationOn g (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V →
      ∀ {k : ℕ}, s < k →
        ‖chebyshev01Coeff f k‖ ≤
          (2 * V / Real.pi) / ((2 : ℝ) ^ s * ∏ i ∈ Finset.range (s + 1), ((k - i : ℕ) : ℝ))
  | 0, f, g, V, hV, hmem, hvar, k, hk => by
    rw [memXSDeriv_zero_iff] at hmem
    have hcomp_var : eVariationOn (fun θ ↦ f (chebHalf θ)) (Set.Icc 0 Real.pi) ≤
        ENNReal.ofReal V := by
      rw [eVariationOn.congr (fun θ _ ↦ hmem.1 (chebHalf_mem_Icc θ))]
      exact (eVariationOn.comp_le_of_antitoneOn g chebHalf
        (fun a ha b hb hab ↦ by
          dsimp only [chebHalf]; linarith [Real.strictAntiOn_cos.antitoneOn ha hb hab])
        (fun θ _ ↦ chebHalf_mem_Icc θ)).trans hvar
    have hcomp_bv : BoundedVariationOn (fun θ ↦ f (chebHalf θ)) (Set.Icc 0 Real.pi) :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcomp_var
    have hosc := norm_integral_cos_mul_le_of_boundedVariationOn hcomp_bv hk
    have htoReal : (eVariationOn (fun θ ↦ f (chebHalf θ)) (Set.Icc 0 Real.pi)).toReal ≤ V :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_var).trans_eq (ENNReal.toReal_ofReal hV)
    rw [chebyshev01Coeff_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 / Real.pi), pow_zero, one_mul,
      show (∏ i ∈ Finset.range 1, ((k - i : ℕ) : ℝ)) = (k : ℝ) by simp]
    calc (2 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) • f (chebHalf θ)‖
        ≤ (2 / Real.pi) *
            ((eVariationOn (fun θ ↦ f (chebHalf θ)) (Set.Icc 0 Real.pi)).toReal / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hosc (by positivity)
      _ ≤ (2 / Real.pi) * (V / (k : ℝ)) := by gcongr
      _ = (2 * V / Real.pi) / (k : ℝ) := by ring
  | s + 1, f, g, V, hV, hmem, hvar, k, hk => by
    rw [memXSDeriv_succ_iff] at hmem; rcases hmem with ⟨u, hu_int, hu_eq, hu_mem⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hu_cheb : IntervalIntegrable (fun θ ↦ u ((Real.cos θ + 1) / 2)) volume 0 Real.pi :=
      intervalIntegrable_cheb_of_boundedVariationOn hu_mem.boundedVariationOn
    rw [chebyshev01Coeff_eq_sub hu_int hu_eq hu_cheb hk1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (1 : ℝ) / (4 * (k : ℝ)))]
    have hb1 := norm_chebyshev01Coeff_le_of_memXSDeriv hV hu_mem hvar (k := k - 1) (by omega)
    have hb2 := norm_chebyshev01Coeff_le_of_memXSDeriv hV hu_mem hvar (k := k + 1) (by omega)
    have hfp_lo : 0 < ∏ i ∈ Finset.range (s + 1), (((k - 1) - i : ℕ) : ℝ) :=
      fallingProd_pos (by omega)
    have hfp_mono := fallingProd_mono_left (by omega : k - 1 ≤ k + 1) (s + 1)
    have hb2' : ‖chebyshev01Coeff u (k + 1)‖ ≤ (2 * V / Real.pi) /
        ((2 : ℝ) ^ s * ∏ i ∈ Finset.range (s + 1), (((k - 1) - i : ℕ) : ℝ)) :=
      hb2.trans (by gcongr)
    have htri : ‖chebyshev01Coeff u (k - 1) - chebyshev01Coeff u (k + 1)‖ ≤ 2 * ((2 * V / Real.pi) /
        ((2 : ℝ) ^ s * ∏ i ∈ Finset.range (s + 1), (((k - 1) - i : ℕ) : ℝ))) :=
      (norm_sub_le _ _).trans ((add_le_add hb1 hb2').trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
    rw [fallingProd_succ_left k (s + 1), pow_succ]
    field_simp [Real.pi_ne_zero, hk_pos.ne', hfp_lo.ne']; ring

/-! ### Shifted Chebyshev and Legendre Projection Rates (`ℝ`- and `ℂ`-valued) -/

/-- The `k`-th `L₂(μ_cheb)`-orthonormal shifted Chebyshev coefficient of `f : ℝ → E`. -/
noncomputable def shiftedChebyshevCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℕ) : E :=
  ∫ x, shiftedChebyshevOrthonormal k x • f x ∂shiftedChebyshevMeasure

theorem shiftedChebyshevCoeff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℕ) :
    shiftedChebyshevCoeff f k =
      ∫ x, shiftedChebyshevOrthonormal k x • f x ∂shiftedChebyshevMeasure := by
  unfold shiftedChebyshevCoeff; rfl

/-- Degree-`< m` shifted Chebyshev `L₂(μ_cheb)`-orthogonal projection of `f : ℝ → E`. -/
noncomputable def shiftedChebyshevProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ k ∈ Finset.range m, shiftedChebyshevOrthonormal k x • shiftedChebyshevCoeff f k

theorem shiftedChebyshevProj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℝ → E) :
    shiftedChebyshevProj m f =
      fun x ↦ ∑ k ∈ Finset.range m,
        shiftedChebyshevOrthonormal k x • shiftedChebyshevCoeff f k := by
  unfold shiftedChebyshevProj; rfl

@[simp]
theorem shiftedChebyshevProj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : ℝ → E) (x : ℝ) :
    shiftedChebyshevProj m f x =
      ∑ k ∈ Finset.range m, shiftedChebyshevOrthonormal k x • shiftedChebyshevCoeff f k := by
  unfold shiftedChebyshevProj; rfl

private lemma ae_mem_Icc_shiftedChebyshevRates :
    ∀ᵐ x ∂shiftedChebyshevMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [shiftedChebyshevMeasure_eq_half_map, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0), ← ae_iff]
  change ∀ᵐ x ∂(Polynomial.Chebyshev.measureT.map fun t ↦ (t + 1) / 2), x ∈ Set.Icc (0 : ℝ) 1
  refine (ae_map_iff ((measurable_id.add_const 1).div_const 2).aemeasurable
    measurableSet_Icc).mpr ?_
  filter_upwards [TauCeti.ae_mem_Icc_measureT] with t ht
  dsimp; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma integrable_shiftedChebyshevOrthonormal_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopologyEither ℝ E] {f : ℝ → E}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    Integrable (fun x ↦ shiftedChebyshevOrthonormal k x • f x) shiftedChebyshevMeasure := by
  have hf_int : Integrable f shiftedChebyshevMeasure :=
    (memLp_of_boundedVariationOn_Icc hf shiftedChebyshevMeasure
      ae_mem_Icc_shiftedChebyshevRates).integrable one_le_two
  refine (hf_int.norm.const_mul (2 / Real.sqrt Real.pi)).mono'
    ((continuous_shiftedChebyshevOrthonormal k).aestronglyMeasurable.smul
      hf_int.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_Icc_shiftedChebyshevRates] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_shiftedChebyshevOrthonormal_le k hx) (norm_nonneg _)

private lemma shiftedChebyshevCoeff_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopologyEither ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {f : ℝ → E} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    T (shiftedChebyshevCoeff f k) = shiftedChebyshevCoeff (fun x ↦ T (f x)) k := by
  rw [shiftedChebyshevCoeff_def, shiftedChebyshevCoeff_def,
    ← T.integral_comp_comm (integrable_shiftedChebyshevOrthonormal_smul hf k)]
  congr 1; ext x; exact map_smul T _ _

private lemma shiftedChebyshevProj_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopologyEither ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {f : ℝ → E} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (m : ℕ)
    (x : ℝ) :
    T (shiftedChebyshevProj m f x) = shiftedChebyshevProj m (fun t ↦ T (f t)) x := by
  simp only [shiftedChebyshevProj_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [shiftedChebyshevCoeff_clm_comp T hf k]

private lemma integrable_sub_shiftedChebyshevProj_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopologyEither ℝ E] {f : ℝ → E}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    Integrable (fun x ↦ ‖f x - shiftedChebyshevProj m f x‖ ^ 2) shiftedChebyshevMeasure := by
  have hf_mem := memLp_of_boundedVariationOn_Icc hf shiftedChebyshevMeasure
    ae_mem_Icc_shiftedChebyshevRates
  have hterm (k : ℕ) : MemLp (fun x ↦ shiftedChebyshevOrthonormal k x • shiftedChebyshevCoeff f k)
      2 shiftedChebyshevMeasure := by
    refine MemLp.of_bound
      ((continuous_shiftedChebyshevOrthonormal k).smul continuous_const).aestronglyMeasurable
      ((2 / Real.sqrt Real.pi) * ‖shiftedChebyshevCoeff f k‖) ?_
    filter_upwards [ae_mem_Icc_shiftedChebyshevRates] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_shiftedChebyshevOrthonormal_le k hx) (norm_nonneg _)
  have hp_mem : MemLp (shiftedChebyshevProj m f) 2 shiftedChebyshevMeasure := by
    change MemLp (fun x ↦ ∑ k ∈ Finset.range m,
      shiftedChebyshevOrthonormal k x • shiftedChebyshevCoeff f k) 2 shiftedChebyshevMeasure
    induction m with
    | zero => simp
    | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hterm m)
  exact (hf_mem.sub hp_mem).norm.integrable_sq

private lemma shiftedChebyshevCoeff_eq_real {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {k : ℕ} (hk : 1 ≤ k) :
    shiftedChebyshevCoeff f k = (Real.sqrt Real.pi / 2) * chebyshev01Coeff f k := by
  let φ : ℝ → ℝ := fun x ↦ (Set.projIcc 0 1 zero_le_one x : ℝ)
  have hf_ext_bv : BoundedVariationOn (f ∘ φ) Set.univ :=
    ne_top_of_le_ne_top hf <| eVariationOn.comp_le_of_monotoneOn f φ
      (Monotone.monotoneOn
        (fun _ _ hab ↦ Subtype.coe_le_coe.mpr
          (monotone_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hab)) _)
      fun x _ ↦ (Set.projIcc 0 1 zero_le_one x).prop
  have hae : (fun x ↦ shiftedChebyshevOrthonormal k x * f x) =ᵐ[shiftedChebyshevMeasure]
      fun x ↦ shiftedChebyshevOrthonormal k x * (f ∘ φ) x := by
    filter_upwards [ae_mem_Icc_shiftedChebyshevRates] with x hx
    simp [φ, Set.projIcc_of_mem zero_le_one hx]
  rw [shiftedChebyshevCoeff_def]
  change (∫ x, shiftedChebyshevOrthonormal k x * f x ∂shiftedChebyshevMeasure) = _
  rw [integral_congr_ae hae, shiftedChebyshevMeasure_eq_half_map, integral_smul_measure]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  have hm_int : AEStronglyMeasurable (fun x ↦ shiftedChebyshevOrthonormal k x * (f ∘ φ) x)
      (Polynomial.Chebyshev.measureT.map fun t ↦ (t + 1) / 2) :=
    (continuous_shiftedChebyshevOrthonormal k).aestronglyMeasurable.mul
      hf_ext_bv.stronglyMeasurable.aestronglyMeasurable
  change (1 / 2 : ℝ) * ∫ x, shiftedChebyshevOrthonormal k x * (f ∘ φ) x
      ∂(Polynomial.Chebyshev.measureT.map fun t ↦ (t + 1) / 2) = _
  rw [integral_map (by fun_prop : Measurable fun t : ℝ ↦ (t + 1) / 2).aemeasurable hm_int,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  have heq (θ : ℝ) :
      shiftedChebyshevOrthonormal k ((Real.cos θ + 1) / 2) * (f ∘ φ) ((Real.cos θ + 1) / 2) =
        (2 / Real.sqrt Real.pi) * (Real.cos ((k : ℝ) * θ) * f ((Real.cos θ + 1) / 2)) := by
    dsimp only [Function.comp_def, φ]
    have hm : (Real.cos θ + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := chebHalf_mem_Icc θ
    rw [Set.projIcc_of_mem zero_le_one hm,
      shiftedChebyshevOrthonormal_def, TauCeti.normalizedChebyshevT_def,
      TauCeti.chebyshevTNormSq_of_ne_zero (by omega),
      show 2 * ((Real.cos θ + 1) / 2) - 1 = Real.cos θ by ring,
      Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    have hsq : Real.sqrt 2 * (1 / Real.sqrt (Real.pi / 2)) = 2 / Real.sqrt Real.pi := by
      rw [Real.sqrt_div Real.pi_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos,
        Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sq_sqrt (by norm_num)]
    calc Real.sqrt 2 * (Real.cos ((k : ℝ) * θ) / Real.sqrt (Real.pi / 2)) *
          f ((Real.cos θ + 1) / 2)
        = (Real.sqrt 2 * (1 / Real.sqrt (Real.pi / 2))) *
            (Real.cos ((k : ℝ) * θ) * f ((Real.cos θ + 1) / 2)) := by ring
      _ = _ := by rw [hsq]
  simp_rw [heq, intervalIntegral.integral_const_mul, chebyshev01Coeff_apply_real]
  field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma norm_shiftedChebyshevCoeff_eq {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {k : ℕ} (hk : 1 ≤ k) :
    ‖shiftedChebyshevCoeff f k‖ = (Real.sqrt Real.pi / 2) * ‖chebyshev01Coeff f k‖ := by
  have hint_cos : IntervalIntegrable
      (fun θ ↦ Real.cos ((k : ℝ) * θ) • f ((Real.cos θ + 1) / 2)) volume 0 Real.pi :=
    (intervalIntegrable_cheb_of_boundedVariationOn hf).continuousOn_smul
      (by fun_prop : Continuous fun θ ↦ Real.cos ((k : ℝ) * θ)).continuousOn
  have hL (L : 𝕜 →L[ℝ] ℝ) :
      L (shiftedChebyshevCoeff f k) = (Real.sqrt Real.pi / 2) * L (chebyshev01Coeff f k) := by
    have hL_bv : BoundedVariationOn (fun x ↦ L (f x)) (Set.Icc (0 : ℝ) 1) :=
      L.lipschitzWith.comp_boundedVariationOn hf
    rw [shiftedChebyshevCoeff_clm_comp L hf k, shiftedChebyshevCoeff_eq_real hL_bv hk,
      chebyshev01Coeff_def, chebyshev01Coeff_def, map_smul,
      ← L.intervalIntegral_comp_comm hint_cos,
      show (fun θ ↦ L (Real.cos ((k : ℝ) * θ) • f ((Real.cos θ + 1) / 2))) =
        fun θ ↦ Real.cos ((k : ℝ) * θ) • L (f ((Real.cos θ + 1) / 2)) by
        ext θ; exact map_smul L _ _]
  have heq : shiftedChebyshevCoeff f k = (Real.sqrt Real.pi / 2) • chebyshev01Coeff f k := by
    apply RCLike.ext
    · rw [← RCLike.reCLM_apply, hL RCLike.reCLM, RCLike.reCLM_apply, RCLike.smul_re]
    · rw [← RCLike.imCLM_apply, hL RCLike.imCLM, RCLike.imCLM_apply, RCLike.smul_im]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma hasSum_parseval_shiftedChebyshev_real {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (shiftedChebyshevCoeff f (k + m)) ^ 2)
      (∫ x, (f x - shiftedChebyshevProj m f x) ^ 2 ∂shiftedChebyshevMeasure) := by
  have hf_mem := memLp_of_boundedVariationOn_Icc hf shiftedChebyshevMeasure
    ae_mem_Icc_shiftedChebyshevRates
  let b := shiftedChebyshevHilbertBasisL2; let u := hf_mem.toLp f
  have hinner (k : ℕ) : ⟪b k, u⟫_ℝ = shiftedChebyshevCoeff f k := by
    rw [L2.inner_def, shiftedChebyshevCoeff_def]; refine integral_congr_ae ?_
    filter_upwards
      [show (b k : ℝ → ℝ) =ᵐ[shiftedChebyshevMeasure] shiftedChebyshevOrthonormal k from
        by rw [coe_shiftedChebyshevHilbertBasisL2]; exact shiftedChebyshevLp_coeFn k,
      hf_mem.coeFn_toLp] with x hbx hx
    rw [hbx, hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      smul_eq_mul, mul_comm]
  let v := u - ∑ k ∈ Finset.range m, ⟪b k, u⟫_ℝ • b k
  have hv_ae : (v : ℝ → ℝ) =ᵐ[shiftedChebyshevMeasure]
      fun x ↦ f x - shiftedChebyshevProj m f x := by
    have hind (n : ℕ) :
        ((∑ k ∈ Finset.range n, ⟪b k, u⟫_ℝ • b k : Lp ℝ 2 shiftedChebyshevMeasure) : ℝ → ℝ) =ᵐ[
          shiftedChebyshevMeasure] fun x ↦ ∑ k ∈ Finset.range n,
            shiftedChebyshevOrthonormal k x * shiftedChebyshevCoeff f k := by
      induction n with
      | zero => filter_upwards [Lp.coeFn_zero ℝ 2 shiftedChebyshevMeasure] with x hx; simpa using hx
      | succ n ih =>
        rw [Finset.sum_range_succ]
        filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range n, ⟪b k, u⟫_ℝ • b k) (⟪b n, u⟫_ℝ • b n),
          ih, Lp.coeFn_smul (⟪b n, u⟫_ℝ) (b n),
          show (b n : ℝ → ℝ) =ᵐ[shiftedChebyshevMeasure] shiftedChebyshevOrthonormal n from
            by rw [coe_shiftedChebyshevHilbertBasisL2]; exact shiftedChebyshevLp_coeFn n]
          with x hadd hih hsmul hbn
        rw [hadd, Pi.add_apply, hih, hsmul, Pi.smul_apply, smul_eq_mul, hbn, hinner n,
          Finset.sum_range_succ, mul_comm (shiftedChebyshevCoeff f n)]
    filter_upwards [Lp.coeFn_sub u (∑ k ∈ Finset.range m, ⟪b k, u⟫_ℝ • b k),
      hf_mem.coeFn_toLp, hind m] with x hsub hfu hproj
    rw [hsub, Pi.sub_apply, hfu, hproj, shiftedChebyshevProj_apply]; simp [smul_eq_mul]
  have hnorm_v :
      ‖v‖ ^ 2 = ∫ x, (f x - shiftedChebyshevProj m f x) ^ 2 ∂shiftedChebyshevMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hv_orth (i : ℕ) : ⟪b i, v⟫_ℝ = if i < m then 0 else shiftedChebyshevCoeff f i := by
    dsimp only [v]; rw [inner_sub_right, inner_sum]
    have hsum_eq : (∑ k ∈ Finset.range m, ⟪b i, ⟪b k, u⟫_ℝ • b k⟫_ℝ) =
        if i < m then ⟪b i, u⟫_ℝ else 0 := by
      simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i]
      split_ifs with him
      · rw [Finset.sum_eq_single i (fun _ _ hik ↦ by simp [Ne.symm hik])
          (fun hi ↦ absurd (Finset.mem_range.mpr him) hi)]; simp
      · exact Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; simp [show i ≠ k by omega]
    rw [hsum_eq, hinner i]; split_ifs <;> simp
  have htail := (hasSum_nat_add_iff' m).mpr (b.hasSum_inner_mul_inner v v)
  have hzero : ∑ i ∈ Finset.range m, ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [hv_orth i, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h, mul_zero]
  rw [hzero, sub_zero, real_inner_self_eq_norm_sq, hnorm_v] at htail
  exact htail.congr_fun fun k ↦ by
    rw [real_inner_comm (b (k + m)) v, hv_orth (k + m),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sq]

private lemma parseval_shiftedChebyshev {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    (∫ x, ‖f x - shiftedChebyshevProj m f x‖ ^ 2 ∂shiftedChebyshevMeasure) =
      ∑' k : ℕ, ‖shiftedChebyshevCoeff f (k + m)‖ ^ 2 := by
  let f_re : ℝ → ℝ := fun x ↦ RCLike.reCLM (f x)
  let f_im : ℝ → ℝ := fun x ↦ RCLike.imCLM (f x)
  have h_bv (L : 𝕜 →L[ℝ] ℝ) : BoundedVariationOn (fun x ↦ L (f x)) (Set.Icc (0 : ℝ) 1) :=
    L.lipschitzWith.comp_boundedVariationOn hf
  have hf_re := h_bv RCLike.reCLM; have hf_im := h_bv RCLike.imCLM
  have hint_re : Integrable (fun x ↦ (f_re x - shiftedChebyshevProj m f_re x) ^ 2)
      shiftedChebyshevMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_sub_shiftedChebyshevProj_sq hf_re m
  have hint_im : Integrable (fun x ↦ (f_im x - shiftedChebyshevProj m f_im x) ^ 2)
      shiftedChebyshevMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_sub_shiftedChebyshevProj_sq hf_im m
  have hnorm_pt (x : ℝ) : ‖f x - shiftedChebyshevProj m f x‖ ^ 2 =
      (f_re x - shiftedChebyshevProj m f_re x) ^ 2 +
        (f_im x - shiftedChebyshevProj m f_im x) ^ 2 := by
    rw [RCLike.norm_sq_eq_def, map_sub, map_sub, ← RCLike.reCLM_apply, ← RCLike.imCLM_apply,
      shiftedChebyshevProj_clm_comp RCLike.reCLM hf m x,
      shiftedChebyshevProj_clm_comp RCLike.imCLM hf m x]
    simp [f_re, f_im, sq]
  have hcoeff_pt (k : ℕ) : ‖shiftedChebyshevCoeff f (k + m)‖ ^ 2 =
      (shiftedChebyshevCoeff f_re (k + m)) ^ 2 + (shiftedChebyshevCoeff f_im (k + m)) ^ 2 := by
    rw [RCLike.norm_sq_eq_def, ← RCLike.reCLM_apply, ← RCLike.imCLM_apply,
      shiftedChebyshevCoeff_clm_comp RCLike.reCLM hf (k + m),
      shiftedChebyshevCoeff_clm_comp RCLike.imCLM hf (k + m)]
    simp [f_re, f_im, sq]
  simp_rw [hnorm_pt, hcoeff_pt]
  rw [integral_add hint_re hint_im,
    ((hasSum_parseval_shiftedChebyshev_real hf_re m).add
      (hasSum_parseval_shiftedChebyshev_real hf_im m)).tsum_eq]

private lemma tsum_inv_add_pow_le {M p : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p) :
    ∑' n : ℕ, (1 : ℝ) / ((n + M : ℕ) : ℝ) ^ (p + 1) ≤ (p + 1 : ℝ) / ((p : ℝ) * (M : ℝ) ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep (a : ℕ) (ha : 1 ≤ a) : (1 : ℝ) / ((a + 1 : ℕ) : ℝ) ^ (p + 1) ≤
      (1 / (p : ℝ)) * (1 / (a : ℝ) ^ p - 1 / ((a + 1 : ℕ) : ℝ) ^ p) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hbern : 1 + (p : ℝ) / (a : ℝ) ≤ (1 + 1 / (a : ℝ)) ^ p := by
      have hpos1 : (-2 : ℝ) ≤ 1 / (a : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (a : ℝ) by positivity]
      calc 1 + (p : ℝ) / (a : ℝ) = 1 + (p : ℝ) * (1 / (a : ℝ)) := by rw [mul_one_div]
        _ ≤ (1 + 1 / (a : ℝ)) ^ p := one_add_mul_le_pow hpos1 p
    have hpow : (p : ℝ) * (a : ℝ) ^ (p - 1) ≤ ((a : ℝ) + 1) ^ p - (a : ℝ) ^ p := by
      have h1 := mul_le_mul_of_nonneg_left hbern (pow_nonneg ha_pos.le p)
      have h2 : (a : ℝ) ^ p * (1 + 1 / (a : ℝ)) ^ p = ((a : ℝ) + 1) ^ p := by
        rw [← mul_pow]; congr 1; field_simp [ha_pos.ne']
      have hp_eq : (a : ℝ) ^ p = (a : ℝ) ^ (p - 1) * (a : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      have h3 : (a : ℝ) ^ p * (1 + (p : ℝ) / (a : ℝ)) =
          (a : ℝ) ^ p + (p : ℝ) * (a : ℝ) ^ (p - 1) := by
        rw [mul_add, mul_one, mul_div_assoc', hp_eq, mul_comm ((a : ℝ) ^ (p - 1)) (a : ℝ),
          mul_assoc, mul_div_cancel_left₀ _ ha_pos.ne']; ring
      linarith
    have hmul : (p : ℝ) * (a : ℝ) ^ p ≤ ((a : ℝ) + 1) * (((a : ℝ) + 1) ^ p - (a : ℝ) ^ p) := by
      calc (p : ℝ) * (a : ℝ) ^ p = (a : ℝ) * ((p : ℝ) * (a : ℝ) ^ (p - 1)) := by
              rw [← mul_assoc, mul_comm (a : ℝ) (p : ℝ), mul_assoc, ← pow_succ',
                Nat.sub_add_cancel hp]
        _ ≤ ((a : ℝ) + 1) * ((p : ℝ) * (a : ℝ) ^ (p - 1)) := by gcongr; linarith
        _ ≤ ((a : ℝ) + 1) * (((a : ℝ) + 1) ^ p - (a : ℝ) ^ p) := by gcongr
    have hsub : 1 / (a : ℝ) ^ p - 1 / ((a : ℝ) + 1) ^ p =
        (((a : ℝ) + 1) ^ p - (a : ℝ) ^ p) / ((a : ℝ) ^ p * ((a : ℝ) + 1) ^ p) := by
      rw [div_sub_div _ _ (pow_pos ha_pos p).ne' (by positivity), one_mul, mul_one]
    rw [Nat.cast_add, Nat.cast_one, hsub, one_div_mul_eq_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * ((a : ℝ) ^ p * ((a : ℝ) + 1) ^ p * (p : ℝ))
        = (p : ℝ) * (a : ℝ) ^ p * ((a : ℝ) + 1) ^ p := by ring
      _ ≤ (((a : ℝ) + 1) * (((a : ℝ) + 1) ^ p - (a : ℝ) ^ p)) * ((a : ℝ) + 1) ^ p := by gcongr
      _ = (((a : ℝ) + 1) ^ p - (a : ℝ) ^ p) * ((a : ℝ) + 1) ^ (p + 1) := by rw [pow_succ]; ring
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  cases N with
  | zero => rw [Finset.sum_range_zero]; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    have htele : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 + M : ℕ) : ℝ) ^ (p + 1) ≤
        (1 / (p : ℝ)) * (1 / (M : ℝ) ^ p) := by
      have hstep' (j : ℕ) : (1 : ℝ) / ((j + 1 + M : ℕ) : ℝ) ^ (p + 1) ≤
          (1 / (p : ℝ)) * (1 / ((j + M : ℕ) : ℝ) ^ p - 1 / ((j + 1 + M : ℕ) : ℝ) ^ p) := by
        simpa only [show j + 1 + M = j + M + 1 by omega] using hstep (j + M) (by omega)
      have hle := Finset.sum_le_sum (s := Finset.range N) fun j _ ↦ hstep' j
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ (1 : ℝ) / ((j + M : ℕ) : ℝ) ^ p),
        zero_add] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
    have h0 : (1 : ℝ) / ((0 + M : ℕ) : ℝ) ^ (p + 1) ≤ 1 / (M : ℝ) ^ p := by
      rw [zero_add, pow_succ]
      exact one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM))
    calc (∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 + M : ℕ) : ℝ) ^ (p + 1)) +
            (1 : ℝ) / ((0 + M : ℕ) : ℝ) ^ (p + 1)
        ≤ (1 / (p : ℝ)) * (1 / (M : ℝ) ^ p) + 1 / (M : ℝ) ^ p := add_le_add htele h0
      _ = (p + 1 : ℝ) / ((p : ℝ) * (M : ℝ) ^ p) := by
          field_simp [hp_pos.ne', (pow_pos hM_pos p).ne']; ring

private lemma two_mul_add_two_le_four_mul_four_pow :
    ∀ s : ℕ, 2 * (s : ℝ) + 2 ≤ 4 * (4 : ℝ) ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := two_mul_add_two_le_four_mul_four_pow s
    rw [pow_succ]; push_cast
    linarith [show (1 : ℝ) ≤ (4 : ℝ) ^ s from one_le_pow₀ (by norm_num)]

/-- **Chebyshev `L₂(μ_cheb)` projection rate** for both real- and complex-valued functions in
`X^s([0, 1])`: for any `m > s`,
`∫₀¹ ‖f(x) - T_m f(x)‖² dμ_cheb(x) ≤ 2 V² / (π (s + 1/2) (m - s)^{2s + 1})`. -/
theorem integral_sub_shiftedChebyshevProj_norm_sq_le {𝕜 : Type*} [RCLike 𝕜]
    {s m : ℕ} (hsm : s < m) {f g : ℝ → 𝕜} {V : ℝ} (hV : 0 ≤ V)
    (hf : MemXSDeriv s f g) (hvar : eVariationOn g (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V) :
    (∫ x, ‖f x - shiftedChebyshevProj m f x‖ ^ 2 ∂shiftedChebyshevMeasure) ≤
      2 * V ^ 2 / (Real.pi * ((s : ℝ) + 1 / 2) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)) := by
  rw [parseval_shiftedChebyshev hf.boundedVariationOn m]
  have hterm (n : ℕ) : ‖shiftedChebyshevCoeff f (n + m)‖ ^ 2 ≤
      (V ^ 2 / (Real.pi * (4 : ℝ) ^ s)) * ((1 : ℝ) / ((n + (m - s) : ℕ) : ℝ) ^ (2 * s + 2)) := by
    have hcoeff := norm_chebyshev01Coeff_le_of_memXSDeriv hV hf hvar (k := n + m) (by omega)
    have hfp_nat : (n + (m - s)) ^ (s + 1) ≤ ∏ i ∈ Finset.range (s + 1), (n + m - i) := by
      rw [show (n + (m - s)) ^ (s + 1) = ∏ _i ∈ Finset.range (s + 1), (n + (m - s)) by
        rw [Finset.prod_const, Finset.card_range]]
      exact Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
    have hfp_ge : ((n + (m - s) : ℕ) : ℝ) ^ (s + 1) ≤
        ∏ i ∈ Finset.range (s + 1), (((n + m) - i : ℕ) : ℝ) := by
      simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hfp_nat
    have hfp_pos : 0 < ∏ i ∈ Finset.range (s + 1), (((n + m) - i : ℕ) : ℝ) :=
      fallingProd_pos (by omega)
    have hnms_pos : 0 < ((n + (m - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcoeff 2
    rw [norm_shiftedChebyshevCoeff_eq hf.boundedVariationOn (by omega), mul_pow]
    calc (Real.sqrt Real.pi / 2) ^ 2 * ‖chebyshev01Coeff f (n + m)‖ ^ 2
        ≤ (Real.pi / 4) * ((2 * V / Real.pi) /
            ((2 : ℝ) ^ s * ∏ i ∈ Finset.range (s + 1), (((n + m) - i : ℕ) : ℝ))) ^ 2 := by
            rw [div_pow, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = V ^ 2 / (Real.pi * (4 : ℝ) ^ s *
            (∏ i ∈ Finset.range (s + 1), (((n + m) - i : ℕ) : ℝ)) ^ 2) := by
            rw [div_pow, div_pow, mul_pow, mul_pow,
              show ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s by
                rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num,
              show (2 : ℝ) ^ 2 = 4 by norm_num]
            field_simp [Real.pi_ne_zero, hfp_pos.ne']
      _ ≤ V ^ 2 / (Real.pi * (4 : ℝ) ^ s * (((n + (m - s) : ℕ) : ℝ) ^ (s + 1)) ^ 2) := by
            refine div_le_div_of_nonneg_left (sq_nonneg V) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfp_ge 2)
              (by positivity)
      _ = (V ^ 2 / (Real.pi * (4 : ℝ) ^ s)) *
            ((1 : ℝ) / ((n + (m - s) : ℕ) : ℝ) ^ (2 * s + 2)) := by
            rw [← pow_mul, show (s + 1) * 2 = 2 * s + 2 by ring]; ring
  have hsum_tail : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + (m - s) : ℕ) : ℝ) ^ (2 * s + 2) :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * s + 2)).comp_injective
      (fun a b (hab : a + (m - s) = b + (m - s)) ↦ by omega)
  have htsum_le := Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hsum_tail.mul_left _))
    (hsum_tail.mul_left _)
  rw [tsum_mul_left] at htsum_le
  have htail_bd' : ∑' n : ℕ, (1 : ℝ) / ((n + (m - s) : ℕ) : ℝ) ^ (2 * s + 2) ≤
      (2 * (s : ℝ) + 2) / ((2 * (s : ℝ) + 1) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)) := by
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
      tsum_inv_add_pow_le (M := m - s) (p := 2 * s + 1) (by omega) (by omega)
  have h4 := two_mul_add_two_le_four_mul_four_pow s
  have hm_s : ((m - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 0 < (2 * (s : ℝ) + 1) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1) := by
    have : 0 < ((m - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  refine htsum_le.trans ((mul_le_mul_of_nonneg_left htail_bd' (by positivity)).trans ?_)
  calc (V ^ 2 / (Real.pi * (4 : ℝ) ^ s)) *
        ((2 * (s : ℝ) + 2) / ((2 * (s : ℝ) + 1) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)))
      ≤ (V ^ 2 / (Real.pi * (4 : ℝ) ^ s)) *
          ((4 * (4 : ℝ) ^ s) / ((2 * (s : ℝ) + 1) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1))) := by gcongr
    _ = 2 * V ^ 2 / (Real.pi * ((s : ℝ) + 1 / 2) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)) := by
          field_simp [Real.pi_ne_zero, hm_s]; ring

private lemma unitIntervalMeasure_le_shiftedChebyshevMeasure :
    unitIntervalMeasure ≤ shiftedChebyshevMeasure := by
  rw [Measure.le_iff]; intro s hs
  rw [unitIntervalMeasure_def, shiftedChebyshevMeasure_def, withDensity_apply _ hs]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      1 ≤ ENNReal.ofReal (shiftedChebyshevWeight x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [shiftedChebyshevWeight_def]
    have hpos : 0 < 1 - (2 * x - 1) ^ 2 := by nlinarith [hx.1, hx.2]
    have hle1 : Real.sqrt (1 - (2 * x - 1) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (2 * x - 1)])
    simpa using ENNReal.ofReal_le_ofReal ((one_le_div (Real.sqrt_pos.mpr hpos)).mpr hle1)
  calc volume.restrict (Set.Ioo (0 : ℝ) 1) s
      = ∫⁻ _ in s, 1 ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (shiftedChebyshevWeight x)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := lintegral_mono_ae (ae_restrict_of_ae hae)

private lemma integral_unit_le_shiftedChebyshev {h : ℝ → ℝ} (hh_nn : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h shiftedChebyshevMeasure) :
    (∫ x in (0 : ℝ)..1, h x) ≤ ∫ x, h x ∂shiftedChebyshevMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← unitIntervalMeasure_def]
  exact integral_mono_measure unitIntervalMeasure_le_shiftedChebyshevMeasure
    (Eventually.of_forall hh_nn) hh_int

private lemma exists_poly_shiftedChebyshevProj (m : ℕ) (f : ℝ → ℝ) :
    ∃ p : ℝ[X], p.degree < (m : WithBot ℕ) ∧ ∀ x : ℝ, p.eval x = shiftedChebyshevProj m f x := by
  refine ⟨∑ k ∈ Finset.range m, Polynomial.C (shiftedChebyshevCoeff f k *
        (Real.sqrt 2 / Real.sqrt (TauCeti.chebyshevTNormSq k))) *
      (Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C 2 * Polynomial.X - 1), ?_, fun x ↦ ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k hk ↦ ?_
    have hdeg_lin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree = 1 := by
      rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_sub_C,
        Polynomial.natDegree_C_mul_X _ two_ne_zero]
    refine (le_trans (Polynomial.degree_mul_le _ _)
      (add_le_of_nonpos_left Polynomial.degree_C_le)).trans_lt ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by
      rw [Polynomial.natDegree_comp, hdeg_lin, mul_one, Polynomial.Chebyshev.natDegree_T]
      exact Finset.mem_range.mp hk))
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      shiftedChebyshevProj_apply, smul_eq_mul, shiftedChebyshevOrthonormal_def,
      TauCeti.normalizedChebyshevT_def]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Repaired Legendre `L₂(0, 1)` projection rate (`\eqref{eq:legbound}`, real-valued)**:
for any `f : ℝ → ℝ` in `X^s([0, 1])` with `s`-th derivative total variation `≤ V` and any `m > s`,
`∫₀¹ (f(x) - P_m f(x))² dx ≤ 2 V² / (π (s + 1/2) (m - s)^{2s + 1})`. -/
theorem integral_sub_legendreProj_sq_le_of_memXSDeriv {s m : ℕ} (hsm : s < m)
    {f g : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) (hf : MemXSDeriv s f g)
    (hvar : eVariationOn g (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V) :
    (∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj m f x) ^ 2) ≤
      2 * V ^ 2 / (Real.pi * ((s : ℝ) + 1 / 2) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)) := by
  obtain ⟨p, hp_deg, hp_eval⟩ := exists_poly_shiftedChebyshevProj m f
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hf.boundedVariationOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  have hf2_int : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      intervalIntegrable_sq_of_boundedVariationOn hf.boundedVariationOn
  have hbest := Polynomial.integral_sub_legendreProj_sq_le_of_degree_lt hf_int hf2_int hp_deg
  simp_rw [hp_eval] at hbest
  have hcheb_int : Integrable (fun x ↦ (f x - shiftedChebyshevProj m f x) ^ 2)
      shiftedChebyshevMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_sub_shiftedChebyshevProj_sq hf.boundedVariationOn m
  have hcheb_bd := integral_sub_shiftedChebyshevProj_norm_sq_le hsm hV hf hvar
  simp only [Real.norm_eq_abs, sq_abs] at hcheb_bd
  have hmono := integral_unit_le_shiftedChebyshev (fun x ↦ sq_nonneg _) hcheb_int
  exact hbest.trans (hmono.trans hcheb_bd)

/-- Degree-`< m` `L₂((0, 1))`-orthogonal Legendre projection for complex-valued functions
`f : ℝ → ℂ`. -/
noncomputable def legendreProjComplex (m : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Polynomial.legendreProj m (fun t ↦ (f t).re) x : ℂ) +
    Complex.I * (Polynomial.legendreProj m (fun t ↦ (f t).im) x : ℂ)

theorem legendreProjComplex_def (m : ℕ) (f : ℝ → ℂ) :
    legendreProjComplex m f = fun x ↦
      (Polynomial.legendreProj m (fun t ↦ (f t).re) x : ℂ) +
        Complex.I * (Polynomial.legendreProj m (fun t ↦ (f t).im) x : ℂ) := by
  unfold legendreProjComplex; rfl

@[simp]
theorem legendreProjComplex_apply (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    legendreProjComplex m f x =
      (Polynomial.legendreProj m (fun t ↦ (f t).re) x : ℂ) +
        Complex.I * (Polynomial.legendreProj m (fun t ↦ (f t).im) x : ℂ) := by
  unfold legendreProjComplex; rfl

theorem legendreProjComplex_eq_sum (m : ℕ) {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (x : ℝ) :
    legendreProjComplex m f x = ∑ k ∈ Finset.range m,
      (∫ t in (0 : ℝ)..1, (Polynomial.shiftedLegendreOrthonormal k t : ℂ) * f t) *
        (Polynomial.shiftedLegendreOrthonormal k x : ℂ) := by
  have hint (k : ℕ) : IntervalIntegrable
      (fun t ↦ (Polynomial.shiftedLegendreOrthonormal k t : ℂ) * f t) volume 0 1 := by
    have heq : (fun t ↦ (Polynomial.shiftedLegendreOrthonormal k t : ℂ) * f t) =
        fun t ↦ Polynomial.shiftedLegendreOrthonormal k t • f t := by
      ext t; simp [Complex.real_smul]
    rw [heq]; exact hf.continuousOn_smul
      (Polynomial.continuous_shiftedLegendreOrthonormal k).continuousOn
  have hre (k : ℕ) :
      (∫ t in (0 : ℝ)..1, (Polynomial.shiftedLegendreOrthonormal k t : ℂ) * f t).re =
        Polynomial.legendreCoeff (fun t ↦ (f t).re) k := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hint k),
      Polynomial.legendreCoeff_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [mul_comm]
  have him (k : ℕ) :
      (∫ t in (0 : ℝ)..1, (Polynomial.shiftedLegendreOrthonormal k t : ℂ) * f t).im =
        Polynomial.legendreCoeff (fun t ↦ (f t).im) k := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (hint k),
      Polynomial.legendreCoeff_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [mul_comm]
  apply Complex.ext
  · simp [Polynomial.legendreProj_apply, Complex.re_sum, hre]
  · simp [Polynomial.legendreProj_apply, Complex.im_sum, him]

private lemma intervalIntegrable_sub_continuous_sq {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 1)
    (hg : Continuous g) :
    IntervalIntegrable (fun x ↦ (f x - g x) ^ 2) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x ↦ f x ^ 2 - 2 * (f x * g x) + g x ^ 2) volume 0 1 :=
    (hf2.sub ((hf.mul_continuousOn hg.continuousOn).const_mul 2)).add
      ((hg.pow 2).intervalIntegrable 0 1)
  exact h1.congr fun x _ ↦ by ring

/-- Best `L₂((0, 1))`-approximation property of `legendreProjComplex` among complex polynomials of
degree `< m`. -/
theorem integral_sub_legendreProjComplex_sq_le_of_degree_lt {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1)
    {m : ℕ} {p : ℂ[X]} (hp : p.degree < (m : WithBot ℕ)) :
    (∫ x in (0 : ℝ)..1, ‖f x - legendreProjComplex m f x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ‖f x - p.eval (x : ℂ)‖ ^ 2 := by
  have hre_int : IntervalIntegrable (fun x ↦ (f x).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
  have him_int : IntervalIntegrable (fun x ↦ (f x).im) volume 0 1 :=
    ⟨Complex.imCLM.integrable_comp hf.1, Complex.imCLM.integrable_comp hf.2⟩
  have hre2_int : IntervalIntegrable (fun x ↦ (f x).re ^ 2) volume 0 1 :=
    hf2.mono_fun ((continuous_pow 2).comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable
        (by rw [Set.uIoc_of_le zero_le_one]; exact hf.aestronglyMeasurable)))
      (Eventually.of_forall fun x ↦ by
        simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have him2_int : IntervalIntegrable (fun x ↦ (f x).im ^ 2) volume 0 1 :=
    hf2.mono_fun ((continuous_pow 2).comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable
        (by rw [Set.uIoc_of_le zero_le_one]; exact hf.aestronglyMeasurable)))
      (Eventually.of_forall fun x ↦ by
        simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
  have hex : ∃ p_re p_im : ℝ[X], p_re.degree < (m : WithBot ℕ) ∧ p_im.degree < (m : WithBot ℕ) ∧
      (∀ x : ℝ, p_re.eval x = (p.eval (x : ℂ)).re) ∧
      (∀ x : ℝ, p_im.eval x = (p.eval (x : ℂ)).im) := by
    by_cases hp0 : p = 0
    · subst hp0; exact ⟨0, 0, WithBot.bot_lt_coe m, WithBot.bot_lt_coe m,
        fun _ ↦ by simp only [Polynomial.eval_zero, Complex.zero_re],
        fun _ ↦ by simp only [Polynomial.eval_zero, Complex.zero_im]⟩
    · have hdeg_q (q : ℕ → ℝ) :
          (∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (q i) * Polynomial.X ^ i).degree <
            (m : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦ ?_
        have hcm : (Polynomial.C (q i) * Polynomial.X ^ i).degree ≤
            (Polynomial.X ^ i : ℝ[X]).degree :=
          le_trans (Polynomial.degree_mul_le _ _) (add_le_of_nonpos_left Polynomial.degree_C_le)
        refine hcm.trans_lt (lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr ?_))
        rw [Polynomial.natDegree_X_pow]
        have hpn := hp; rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hpn
        have hi' := Finset.mem_range.mp hi; omega
      refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i).re * Polynomial.X ^ i,
        ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i).im * Polynomial.X ^ i,
        hdeg_q _, hdeg_q _, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Polynomial.eval_eq_sum_range (p := p) (x : ℂ), Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
      · rw [Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [Polynomial.eval_eq_sum_range (p := p) (x : ℂ), Complex.im_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [← Complex.ofReal_pow]
  rcases hex with ⟨p_re, p_im, hdeg_re, hdeg_im, hev_re, hev_im⟩
  have hbest_re := Polynomial.integral_sub_legendreProj_sq_le_of_degree_lt hre_int hre2_int hdeg_re
  have hbest_im := Polynomial.integral_sub_legendreProj_sq_le_of_degree_lt him_int him2_int hdeg_im
  have hlhs : (∫ x in (0 : ℝ)..1, ‖f x - legendreProjComplex m f x‖ ^ 2) =
      (∫ x in (0 : ℝ)..1, ((f x).re - Polynomial.legendreProj m (fun t ↦ (f t).re) x) ^ 2) +
        (∫ x in (0 : ℝ)..1, ((f x).im - Polynomial.legendreProj m (fun t ↦ (f t).im) x) ^ 2) := by
    have hpt (x : ℝ) : ‖f x - legendreProjComplex m f x‖ ^ 2 =
        ((f x).re - Polynomial.legendreProj m (fun t ↦ (f t).re) x) ^ 2 +
          ((f x).im - Polynomial.legendreProj m (fun t ↦ (f t).im) x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [legendreProjComplex_apply, sq]
    simp_rw [hpt]
    exact intervalIntegral.integral_add
      (intervalIntegrable_sub_continuous_sq hre_int hre2_int
        (Polynomial.continuous_legendreProj _ _))
      (intervalIntegrable_sub_continuous_sq him_int him2_int
        (Polynomial.continuous_legendreProj _ _))
  have hrhs : (∫ x in (0 : ℝ)..1, ‖f x - p.eval (x : ℂ)‖ ^ 2) =
      (∫ x in (0 : ℝ)..1, ((f x).re - p_re.eval x) ^ 2) +
        (∫ x in (0 : ℝ)..1, ((f x).im - p_im.eval x) ^ 2) := by
    have hpt (x : ℝ) : ‖f x - p.eval (x : ℂ)‖ ^ 2 =
        ((f x).re - p_re.eval x) ^ 2 + ((f x).im - p_im.eval x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hev_re, hev_im]; simp [sq]
    simp_rw [hpt]
    exact intervalIntegral.integral_add
      (intervalIntegrable_sub_continuous_sq hre_int hre2_int p_re.continuous)
      (intervalIntegrable_sub_continuous_sq him_int him2_int p_im.continuous)
  rw [hlhs, hrhs]; exact add_le_add hbest_re hbest_im

/-- **Repaired Legendre `L₂(0, 1)` projection rate (`\eqref{eq:legbound}`, complex-valued)**:
for any `f : ℝ → ℂ` in `X^s([0, 1])` with `s`-th derivative total variation `≤ V` and any `m > s`,
`∫₀¹ ‖f(x) - P_m f(x)‖² dx ≤ 2 V² / (π (s + 1/2) (m - s)^{2s + 1})`. -/
theorem integral_sub_legendreProjComplex_sq_le_of_memXSDeriv {s m : ℕ} (hsm : s < m)
    {f g : ℝ → ℂ} {V : ℝ} (hV : 0 ≤ V) (hf : MemXSDeriv s f g)
    (hvar : eVariationOn g (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal V) :
    (∫ x in (0 : ℝ)..1, ‖f x - legendreProjComplex m f x‖ ^ 2) ≤
      2 * V ^ 2 / (Real.pi * ((s : ℝ) + 1 / 2) * ((m - s : ℕ) : ℝ) ^ (2 * s + 1)) := by
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hf.boundedVariationOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  have hf2_int := intervalIntegrable_sq_of_boundedVariationOn hf.boundedVariationOn
  obtain ⟨p_re, hdeg_re, hev_re⟩ := exists_poly_shiftedChebyshevProj m (fun x ↦ (f x).re)
  obtain ⟨p_im, hdeg_im, hev_im⟩ := exists_poly_shiftedChebyshevProj m (fun x ↦ (f x).im)
  let p : ℂ[X] := p_re.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * p_im.map (algebraMap ℝ ℂ)
  have hdeg_p : p.degree < (m : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt (max_lt
    (Polynomial.degree_map_le.trans_lt hdeg_re)
    ((le_trans (Polynomial.degree_mul_le _ _)
      (add_le_of_nonpos_left Polynomial.degree_C_le)).trans_lt
      (Polynomial.degree_map_le.trans_lt hdeg_im)))
  have hp_eval (x : ℝ) : p.eval (x : ℂ) = shiftedChebyshevProj m f x := by
    have hev : p.eval (x : ℂ) =
        ((p_re.eval x : ℝ) : ℂ) + Complex.I * ((p_im.eval x : ℝ) : ℂ) := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_map]
      rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval₂_hom, Polynomial.eval₂_hom]
      rfl
    rw [hev, hev_re x, hev_im x]; simp_rw [← Complex.reCLM_apply, ← Complex.imCLM_apply]
    rw [← shiftedChebyshevProj_clm_comp Complex.reCLM hf.boundedVariationOn,
      ← shiftedChebyshevProj_clm_comp Complex.imCLM hf.boundedVariationOn,
      Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I _]
    exact Complex.re_add_im _
  have hbest := integral_sub_legendreProjComplex_sq_le_of_degree_lt hf_int hf2_int hdeg_p
  simp_rw [hp_eval] at hbest
  exact hbest.trans ((integral_unit_le_shiftedChebyshev (fun x ↦ sq_nonneg _)
    (integrable_sub_shiftedChebyshevProj_sq hf.boundedVariationOn m)).trans
    (integral_sub_shiftedChebyshevProj_norm_sq_le hsm hV hf hvar))

end Papers.arxiv_2204_04436
