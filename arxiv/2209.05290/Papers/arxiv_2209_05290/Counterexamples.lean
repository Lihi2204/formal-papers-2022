module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moacir Aloisio, Silas L. de Carvalho,
   César R. de Oliveira, Edson Souza, "On spectral measures and convergence rates in von Neumann's
   Ergodic Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2022-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeakOrbit
public import Papers.arxiv_2209_05290.LacunaryDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2209_05290.TypicalRates
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Separable Hilbert Counterexamples to Three Unamended Source Statements

Formal counterexamples on separable complex Hilbert spaces refuting three unamended statements in
Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, and Edson Souza, *On spectral measures
and convergence rates in von Neumann's Ergodic Theorem* (`sn-article.tex`, `arXiv:2209.05290`),
proved under standard Lean axioms.

## Main declarations

- Separable weak-orbit norm-bound counterexample:
  `counterexample_weak_orbit_unsquared_norm_bound`.
- Lacunary dyadic upper ergodic-rate counterexample:
  `norm_sq_ergodicAvgOp_lacunaryCounterexampleVec_ge`,
  `limsup_ergodicRate_lacunaryCounterexampleVec_le_one`,
  `counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne`.
- Un-squared fast-subsequence set non-density counterexample:
  `unsquared_lowerFastSet_mulZUnitary_eq_singleton_zero`,
  `counterexample_unsquared_lowerFastSet_not_dense`.

## Source correspondence

Section 1 (lines 131–135), Theorem 4 (Eq. (4), lines 196–203), Theorem 8 (lines 454–456), and
Section 3.2 Claim (lines 505 and 511) of `sn-article.tex`:
- Theorem 8 (lines 454–456): `counterexample_weak_orbit_unsquared_norm_bound`.
- Theorem 4 (Eq. (4), lines 196–203):
  `counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne`.
- Section 3.2 Claim (lines 505 and 511): `counterexample_unsquared_lowerFastSet_not_dense`.

## Formalization notes

Three statement discrepancies in `sn-article.tex` are witnessed by
compiling counterexamples on separable complex Hilbert spaces:
1. **Theorem 8 (lines 454–456)**: the quoted Badea–Müller norm bound omits the
   square root on `sup_j a_j`, asserting `‖η‖ < sup_j a_j + δ` instead of
   `‖η‖ < (sup_j a_j)^(1/2) + δ`. On `ℓ²(ℕ, ℂ)` with `ContinuousLinearMap.weakOrbitDiag`,
   `a_j = 1 / (4 (j + 1))`, and `δ = 1 / 8`, all hypotheses hold while no `η` satisfies both
   `‖η‖ < (sup_j a_j) + δ` and `∀ j, a_j < Re ⟨L^j η, η⟩`
   (`counterexample_weak_orbit_unsquared_norm_bound`).
2. **Theorem 4 (Eq. (4), lines 196–203)**: asserts
   `limsup_{K → ∞} ln ‖A_K ψ - ψ^*‖^2 / (-ln K) = d^+_{μ_{ψ - ψ^*}^U}(1)` under
   `d^+_{μ_{ψ - ψ^*}^U}(1) ≤ 2`. On `L²(Circle, Circle.haarCircle)` with `U = Circle.mulZUnitary`
   and the nonzero lacunary dyadic vector `ψ = lacunaryCounterexampleVec`, one has
   `d^-_{μ_{ψ - ψ^*}^U}(1) = 1 / 2`, `d^+_{μ_{ψ - ψ^*}^U}(1) = 3 / 2 ≤ 2`, and
   `‖A_K ψ - ψ^*‖^2 ≥ 1 / (3 π^2 K)` for every `K ≥ 12288`, so the ergodic upper rate satisfies
   `limsup ≤ 1 < 3 / 2 = d^+_{μ_{ψ - ψ^*}^U}(1)`
   (`counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne`).
3. **Section 3.2 Claim (`sn-article.tex`, lines 505 and 511)**: in line 505, `G^-(ε)` is printed
   without the exponent `2` on the norm (`liminf_{K → ∞} K^{2 - ε} ‖A_K ψ - ψ^*‖ = 0`), whereas
   lines 237, 521, and 574 use `‖A_K ψ - ψ^*‖^2`. For every `0 < ε ≤ 1`, on
   `L²(Circle, Circle.haarCircle)` with `U = Circle.mulZUnitary`, all standing hypotheses of
   Theorem 5 hold and the squared set is dense, whereas the literal un-squared set equals `{0}`
   and is not dense (`counterexample_unsquared_lowerFastSet_not_dense`).
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### Part 1: Separable Counterexample to the Un-Square-Rooted Weak-Orbit Norm Bound -/

private lemma separableSpace_lp_nat_two :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top

/-- On the separable Hilbert space `ℓ²(ℕ, ℂ)`, `ContinuousLinearMap.weakOrbitDiag` has powers
converging weakly to `0` and `1` in its spectrum, yet for `a j = 1 / (4 * (j + 1))` and
`δ = 1 / 8` no vector `η` satisfies both `‖η‖ < (⨆ j, a j) + δ` and
`∀ j, a j < (⟪(L ^ j) η, η⟫_ℂ).re`. -/
theorem counterexample_weak_orbit_unsquared_norm_bound :
    let a : ℕ → ℝ := fun j ↦ 1 / (4 * ((j : ℝ) + 1))
    let δ : ℝ := 1 / 8
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      (∀ ψ φ : lp (fun _ : ℕ ↦ ℂ) 2,
        Tendsto (fun j : ℕ ↦ ⟪(ContinuousLinearMap.weakOrbitDiag ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0)) ∧
      (1 : ℂ) ∈ spectrum ℂ ContinuousLinearMap.weakOrbitDiag ∧
      (∀ j : ℕ, 0 < a j) ∧
      Tendsto a atTop (𝓝 0) ∧
      0 < δ ∧
      ¬ ∃ η : lp (fun _ : ℕ ↦ ℂ) 2,
        ‖η‖ < (⨆ j : ℕ, a j) + δ ∧
          ∀ j : ℕ, a j < (⟪(ContinuousLinearMap.weakOrbitDiag ^ j) η, η⟫_ℂ).re := by
  dsimp only
  obtain ⟨ha_pos, ha_zero, hno⟩ :=
    ContinuousLinearMap.badea_muller_sharpness_quarter_inv_succ ContinuousLinearMap.weakOrbitDiag
  refine ⟨separableSpace_lp_nat_two, fun ψ φ ↦ ?_,
    ContinuousLinearMap.one_mem_spectrum_weakOrbitDiag, ha_pos, ha_zero, by norm_num, hno⟩
  have hconj :
      Tendsto (fun j : ℕ ↦ (starRingEnd ℂ) ⟪φ, (ContinuousLinearMap.weakOrbitDiag ^ j) ψ⟫_ℂ)
        atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using
      (Complex.continuous_conj.tendsto 0).comp
        (ContinuousLinearMap.tendsto_inner_pow_weakOrbitDiag_zero ψ φ)
  exact hconj.congr fun j ↦ inner_conj_symm _ _

/-! ### Part 2: Ergodic-Average Lower Bound and Refutation of the Upper-Rate Equality -/

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (by positivity : 0 < Real.pi / 6)
  rw [Real.sin_pi_div_six] at h; linarith

private lemma div_pi_le_sin_of_mem_Icc_two {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    u / Real.pi ≤ Real.sin u := by
  rcases le_or_gt u (Real.pi / 2) with hle | hgt
  · have h1 := Real.mul_le_sin hu0 hle
    have h2 : u / Real.pi ≤ 2 / Real.pi * u := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]; linarith
    exact h2.trans h1
  · have hsub0 : 0 ≤ Real.pi - u := by linarith [three_lt_pi]
    have hsubpi : Real.pi - u ≤ Real.pi / 2 := by linarith
    have h1 : 2 / Real.pi * (Real.pi - u) ≤ Real.sin u := by
      rw [← Real.sin_pi_sub]; exact Real.mul_le_sin hsub0 hsubpi
    have h2 : u / Real.pi ≤ 2 / Real.pi * (Real.pi - u) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
      linarith [three_lt_pi]
    exact h2.trans h1

private lemma integrable_sin_quotient_lacunary (K : ℕ) :
    Integrable (fun θ : ℝ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2)
      (argPullbackMeasure lacunarySpecMeas) := by
  let ν := argPullbackMeasure lacunarySpecMeas
  have hmeas : Measurable (fun θ : ℝ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2) := by
    fun_prop
  have hν_zero : ν {0} = 0 := by
    dsimp only [ν]
    rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg (measurableSet_singleton 0),
      show (fun z : Circle ↦ (z : ℂ).arg) ⁻¹' {0} = {1} by ext z; simp [Circle.arg_eq_zero],
      lacunarySpecMeas_eq_withDensity, withDensity_apply _ (measurableSet_singleton 1),
      setLIntegral_measure_zero _ _ (Circle.haarCircle_singleton 1)]
  have hae : ∀ᵐ θ ∂ν, θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0} := by
    rw [ae_iff]
    have hsub : {θ : ℝ | ¬ θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0}} ⊆
        (Set.Ioc (-Real.pi) Real.pi)ᶜ ∪ {0} := fun θ hθ ↦ by
      by_cases h0 : θ = 0
      · exact Or.inr h0
      · exact Or.inl fun hpi ↦ hθ ⟨hpi, h0⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
    rw [argPullbackMeasure_compl_Ioc_pi, hν_zero, add_zero]
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((K : ℝ) ^ 2) ?_
  filter_upwards [hae] with θ hθ
  rw [Real.norm_of_nonneg (sq_nonneg _), ← norm_sq_exp_pow_sub_one_div hθ K]
  have hne : (Circle.exp θ : ℂ) ≠ 1 := fun h1 ↦ hθ.2 (by
    rw [← Circle.arg_exp hθ.1.1 hθ.1.2, h1, Complex.arg_one]; rfl)
  rw [← geom_sum_eq hne K]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    ‖∑ j ∈ Finset.range K, (Circle.exp θ : ℂ) ^ j‖
        ≤ ∑ j ∈ Finset.range K, ‖(Circle.exp θ : ℂ) ^ j‖ := norm_sum_le _ _
    _ = (K : ℝ) := by simp

private lemma ergodic_lower_bound_small_block {K n : ℕ} (hK : 1 ≤ K)
    (hKr : (K : ℝ) * lacunaryRadius n < 3) :
    lacunaryMass n / (3 * Real.pi ^ 2) ≤
      ‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
        invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
          lacunaryCounterexampleVec‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hr_pos := lacunaryRadius_pos n
  have hw_pos := lacunaryMass_pos n
  let S : Set ℝ := Set.Ioc (lacunaryRadius n) ((4 / 3 : ℝ) * lacunaryRadius n)
  have hS_sub : S ⊆ lacunaryBlock n := fun θ hθ ↦ by
    rw [lacunaryBlock_def]
    exact ⟨hθ.1, hθ.2.trans (by linarith)⟩
  have hpw : ∀ θ ∈ S, ((K : ℝ) / Real.pi) ^ 2 ≤
      |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 := fun θ hθ ↦ by
    have hθ₀ : 0 < θ := hr_pos.trans hθ.1
    have hu0 : 0 ≤ θ * (K : ℝ) / 2 := by positivity
    have hu2 : θ * (K : ℝ) / 2 ≤ 2 := by
      have : θ * (K : ℝ) ≤ (4 / 3 : ℝ) * ((K : ℝ) * lacunaryRadius n) := by
        nlinarith [hθ.2]
      linarith
    have hsin_num : (θ * (K : ℝ) / 2) / Real.pi ≤ Real.sin (θ * (K : ℝ) / 2) :=
      div_pi_le_sin_of_mem_Icc_two hu0 hu2
    have hsin_den_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith [hθ.2, lacunaryRadius_le_zero n, three_lt_pi])
    have hsin_den_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by positivity)
    have hq : (K : ℝ) / Real.pi ≤ Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2) := by
      calc
        (K : ℝ) / Real.pi = ((θ * (K : ℝ) / 2) / Real.pi) / (θ / 2) := by
          field_simp [hθ₀.ne', Real.pi_pos.ne']
        _ ≤ Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2) :=
          div_le_div₀ ((by positivity : 0 ≤ (θ * (K : ℝ) / 2) / Real.pi).trans hsin_num)
            hsin_num hsin_den_pos hsin_den_le
    refine pow_le_pow_left₀ (by positivity) (hq.trans (le_abs_self _)) 2
  rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin _ _ _ hK,
    restrict_Ioc_pi_argPullbackMeasure, ← lacunarySpecMeas_def]
  have hint_mono : ∫ θ in S, ((K : ℝ) / Real.pi) ^ 2 ∂(argPullbackMeasure lacunarySpecMeas) ≤
      ∫ θ : ℝ, |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
        ∂(argPullbackMeasure lacunarySpecMeas) := by
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (integrable_sin_quotient_lacunary K).integrableOn measurableSet_Ioc hpw).trans ?_
    exact setIntegral_le_integral (integrable_sin_quotient_lacunary K)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hint_S : ∫ θ in S, ((K : ℝ) / Real.pi) ^ 2 ∂(argPullbackMeasure lacunarySpecMeas) =
      (lacunaryMass n / 3) * ((K : ℝ) / Real.pi) ^ 2 := by
    rw [restrict_argPullbackMeasure_lacunary_of_subset_block measurableSet_Ioc hS_sub,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    field_simp [hr_pos.ne']; ring
  calc
    lacunaryMass n / (3 * Real.pi ^ 2)
        = (1 / (K : ℝ) ^ 2) * ((lacunaryMass n / 3) * ((K : ℝ) / Real.pi) ^ 2) := by
          field_simp [hK_pos.ne', Real.pi_pos.ne']
    _ ≤ (1 / (K : ℝ) ^ 2) *
          ∫ θ : ℝ, |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
            ∂(argPullbackMeasure lacunarySpecMeas) := by
          rw [← hint_S]; exact mul_le_mul_of_nonneg_left hint_mono (by positivity)

private lemma intervalIntegral_sin_sq_block_ge {K n : ℕ} (hK : 1 ≤ K)
    (hKr : 3 ≤ (K : ℝ) * lacunaryRadius n) :
    lacunaryRadius n / 6 ≤
      ∫ θ in lacunaryRadius n..(2 * lacunaryRadius n), Real.sin (θ * (K : ℝ) / 2) ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let c : ℝ := (K : ℝ) / 2
  have hc_pos : 0 < c := by positivity
  have hrew : (fun θ : ℝ ↦ Real.sin (θ * (K : ℝ) / 2) ^ 2) = fun θ : ℝ ↦ Real.sin (c * θ) ^ 2 := by
    ext θ; congr 2; dsimp [c]; ring
  rw [hrew, intervalIntegral.integral_comp_mul_left (f := fun x : ℝ ↦ Real.sin x ^ 2) hc_pos.ne',
    smul_eq_mul, integral_sin_sq]
  let a : ℝ := c * lacunaryRadius n
  let b : ℝ := c * (2 * lacunaryRadius n)
  have hsin_a : -(1 / 2 : ℝ) ≤ Real.sin a * Real.cos a := by
    have h := Real.neg_one_le_sin (2 * a)
    rw [Real.sin_two_mul] at h; linarith
  have hsin_b : Real.sin b * Real.cos b ≤ 1 / 2 := by
    have h := Real.sin_le_one (2 * b)
    rw [Real.sin_two_mul] at h; linarith
  have hdiff : b - a = (K : ℝ) * lacunaryRadius n / 2 := by dsimp [a, b, c]; ring
  have hinner : ((K : ℝ) * lacunaryRadius n / 2 - 1) / 2 ≤
      (Real.sin a * Real.cos a - Real.sin b * Real.cos b + b - a) / 2 := by linarith
  have hmul : c⁻¹ * (((K : ℝ) * lacunaryRadius n / 2 - 1) / 2) ≤
      c⁻¹ * ((Real.sin a * Real.cos a - Real.sin b * Real.cos b + b - a) / 2) :=
    mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hc_pos.le)
  have hsimp : c⁻¹ * (((K : ℝ) * lacunaryRadius n / 2 - 1) / 2) =
      lacunaryRadius n / 2 - 1 / (K : ℝ) := by
    dsimp [c]; field_simp [hK_pos.ne']
  have hinvK : 1 / (K : ℝ) ≤ lacunaryRadius n / 3 := by
    rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith
  linarith

private lemma ergodic_lower_bound_large_block {K n : ℕ} (hK : 1 ≤ K)
    (hKr : 3 ≤ (K : ℝ) * lacunaryRadius n) :
    1 / (6 * (K : ℝ) ^ 2 * lacunaryMass n ^ 3) ≤
      ‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
        invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
          lacunaryCounterexampleVec‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hr_pos := lacunaryRadius_pos n
  have hw_pos := lacunaryMass_pos n
  have hpw : ∀ θ ∈ lacunaryBlock n,
      Real.sin (θ * (K : ℝ) / 2) ^ 2 / lacunaryRadius n ^ 2 ≤
        |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 := fun θ hθ ↦ by
    rw [lacunaryBlock_def] at hθ
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, two_mul_lacunaryRadius_lt_pi n])
    have hsin_le : Real.sin (θ / 2) ≤ lacunaryRadius n :=
      (Real.sin_le (by linarith [hθ.1])).trans (by linarith [hθ.2])
    rw [abs_div, div_pow, sq_abs, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hsin_pos 2)
      (pow_le_pow_left₀ hsin_pos.le hsin_le 2)
  have hcont_sin : Continuous (fun θ : ℝ ↦ Real.sin (θ * (K : ℝ) / 2) ^ 2 / lacunaryRadius n ^ 2) :=
    by fun_prop
  have hint_block :
      ∫ θ in lacunaryBlock n, Real.sin (θ * (K : ℝ) / 2) ^ 2 / lacunaryRadius n ^ 2
        ∂(argPullbackMeasure lacunarySpecMeas) ≤
      ∫ θ : ℝ, |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
        ∂(argPullbackMeasure lacunarySpecMeas) := by
    have hint_lhs : IntegrableOn
        (fun θ : ℝ ↦ Real.sin (θ * (K : ℝ) / 2) ^ 2 / lacunaryRadius n ^ 2)
        (lacunaryBlock n) (argPullbackMeasure lacunarySpecMeas) := by
      rw [lacunaryBlock_def]
      exact (hcont_sin.integrableOn_Icc (μ := argPullbackMeasure lacunarySpecMeas)).mono_set
        Set.Ioc_subset_Icc_self
    refine (setIntegral_mono_on hint_lhs (integrable_sin_quotient_lacunary K).integrableOn
      (measurableSet_lacunaryBlock n) hpw).trans ?_
    exact setIntegral_le_integral (integrable_sin_quotient_lacunary K)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hint_eval :
      lacunaryMass n / (6 * lacunaryRadius n ^ 2) ≤
        ∫ θ in lacunaryBlock n, Real.sin (θ * (K : ℝ) / 2) ^ 2 / lacunaryRadius n ^ 2
          ∂(argPullbackMeasure lacunarySpecMeas) := by
    rw [restrict_argPullbackMeasure_lacunary_of_subset_block (measurableSet_lacunaryBlock n)
        Subset.rfl,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      lacunaryBlock_def, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_div]
    have hge := intervalIntegral_sin_sq_block_ge hK hKr
    calc
      lacunaryMass n / (6 * lacunaryRadius n ^ 2)
          = (lacunaryMass n / lacunaryRadius n) *
              ((lacunaryRadius n / 6) / lacunaryRadius n ^ 2) := by
            field_simp [hr_pos.ne']
      _ ≤ (lacunaryMass n / lacunaryRadius n) *
            ((∫ θ in lacunaryRadius n..(2 * lacunaryRadius n),
              Real.sin (θ * (K : ℝ) / 2) ^ 2) / lacunaryRadius n ^ 2) := by
            gcongr
  rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin _ _ _ hK,
    restrict_Ioc_pi_argPullbackMeasure, ← lacunarySpecMeas_def]
  calc
    1 / (6 * (K : ℝ) ^ 2 * lacunaryMass n ^ 3)
        = (1 / (K : ℝ) ^ 2) * (lacunaryMass n / (6 * lacunaryRadius n ^ 2)) := by
          rw [← lacunaryMass_sq n]; field_simp [hK_pos.ne', hw_pos.ne']
    _ ≤ (1 / (K : ℝ) ^ 2) *
          ∫ θ : ℝ, |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
            ∂(argPullbackMeasure lacunarySpecMeas) :=
          mul_le_mul_of_nonneg_left (hint_eval.trans hint_block) (by positivity)

/-- For every `K ≥ 12288`, the squared ergodic-average error of `lacunaryCounterexampleVec` under
`Circle.mulZUnitary` is bounded below by `1 / (3 π^2 K)`. -/
theorem norm_sq_ergodicAvgOp_lacunaryCounterexampleVec_ge {K : ℕ} (hK : 12288 ≤ K) :
    1 / (3 * Real.pi ^ 2 * (K : ℝ)) ≤
      ‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
        invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
          lacunaryCounterexampleVec‖ ^ 2 := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge : (12288 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h3divK_le_r0 : 3 / (K : ℝ) ≤ lacunaryRadius 0 := by
    rw [lacunaryRadius_zero, div_le_div_iff₀ hK_pos (by norm_num)]; linarith
  have hex : ∃ m : ℕ, lacunaryRadius m < 3 / (K : ℝ) :=
    (tendsto_lacunaryRadius_zero.eventually (Iio_mem_nhds (by positivity : 0 < 3 / (K : ℝ)))).exists
  classical
  have hk_ne : Nat.find hex ≠ 0 := by
    intro hk0
    have hk0_lt := Nat.find_spec hex
    rw [hk0] at hk0_lt; linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hk_lt : lacunaryRadius (n + 1) < 3 / (K : ℝ) := by
    have h := Nat.find_spec hex; rwa [hn] at h
  have hrn_ge : 3 / (K : ℝ) ≤ lacunaryRadius n :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have hKr_small : (K : ℝ) * lacunaryRadius (n + 1) < 3 := by
    have := (lt_div_iff₀ hK_pos).1 hk_lt; linarith
  have hKr_large : 3 ≤ (K : ℝ) * lacunaryRadius n := by
    have := (div_le_iff₀ hK_pos).1 hrn_ge; linarith
  have hb₁ := ergodic_lower_bound_small_block hK1 hKr_small
  have hb₂ := ergodic_lower_bound_large_block hK1 hKr_large
  rw [lacunaryMass_succ n] at hb₁
  rcases le_or_gt (1 / (K : ℝ)) (lacunaryMass n ^ 3) with hge | hlt
  · refine le_trans ?_ hb₁
    calc
      1 / (3 * Real.pi ^ 2 * (K : ℝ))
          = (1 / (K : ℝ)) / (3 * Real.pi ^ 2) := by field_simp [hK_pos.ne', Real.pi_pos.ne']
      _ ≤ lacunaryMass n ^ 3 / (3 * Real.pi ^ 2) := by gcongr
  · refine le_trans ?_ hb₂
    have hw_pos := lacunaryMass_pos n
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpi_sq : (6 : ℝ) ≤ 3 * Real.pi ^ 2 := by nlinarith [three_lt_pi]
    calc
      6 * (K : ℝ) ^ 2 * lacunaryMass n ^ 3
          ≤ 6 * (K : ℝ) ^ 2 * (1 / (K : ℝ)) := by gcongr
      _ = 6 * (K : ℝ) := by field_simp [hK_pos.ne']
      _ ≤ 3 * Real.pi ^ 2 * (K : ℝ) := by gcongr

/-- The upper power-law ergodic convergence rate of `lacunaryCounterexampleVec` under
`Circle.mulZUnitary` is at most `1`. -/
theorem limsup_ergodicRate_lacunaryCounterexampleVec_le_one :
    Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
          invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
            lacunaryCounterexampleVec‖ ^ 2) / (-Real.log (K : ℝ))) : EReal)) atTop ≤ 1 := by
  have hlog_atTop : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_rhs :
      Tendsto (fun K : ℕ ↦ ((1 + Real.log (3 * Real.pi ^ 2) / Real.log (K : ℝ) : ℝ) : EReal))
        atTop (𝓝 (1 : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have h0 : Tendsto (fun K : ℕ ↦ Real.log (3 * Real.pi ^ 2) / Real.log (K : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  rw [← hlim_rhs.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 12288] with K hK
  rw [← EReal.coe_neg, ← EReal.coe_div, EReal.coe_le_coe_iff]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hge := norm_sq_ergodicAvgOp_lacunaryCounterexampleVec_ge hK
  have hlog_ge : -Real.log (3 * Real.pi ^ 2) - Real.log (K : ℝ) ≤
      Real.log (‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
        invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
          lacunaryCounterexampleVec‖ ^ 2) := by
    have h1 := Real.log_le_log (by positivity : 0 < 1 / (3 * Real.pi ^ 2 * (K : ℝ))) hge
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hK_pos.ne'] at h1
    linarith
  rw [div_le_iff_of_neg (neg_lt_zero.2 hlogK_pos)]
  have hcancel : (1 + Real.log (3 * Real.pi ^ 2) / Real.log (K : ℝ)) * (-Real.log (K : ℝ)) =
      -Real.log (K : ℝ) - Real.log (3 * Real.pi ^ 2) := by field_simp [hlogK_pos.ne']; ring
  linarith

/-- On the separable Hilbert space `Lp ℂ 2 Circle.haarCircle`, the unitary operator
`Circle.mulZUnitary` and nonzero vector `lacunaryCounterexampleVec` satisfy
`d^- = 1 / 2` and `d^+ = 3 / 2 ≤ 2`, yet the upper ergodic convergence rate is at most `1` and
therefore strictly smaller than `d^+`. -/
theorem counterexample_upper_ergodic_rate_eq_upperPointwiseExpAtOne :
    let H := Lp ℂ 2 Circle.haarCircle
    let U : H →L[ℂ] H := Circle.mulZUnitary
    let hU : U ∈ unitary (H →L[ℂ] H) := Circle.mulZUnitary_mem_unitary
    let ψ : H := lacunaryCounterexampleVec
    let μ : Measure Circle := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
    TopologicalSpace.SeparableSpace H ∧
      U ∈ unitary (H →L[ℂ] H) ∧
      ψ ≠ 0 ∧
      lowerPointwiseExpAtOne μ = ((1 / 2 : ℝ) : EReal) ∧
      upperPointwiseExpAtOne μ = ((3 / 2 : ℝ) : EReal) ∧
      upperPointwiseExpAtOne μ ≤ 2 ∧
      Filter.limsup (fun K : ℕ ↦
        ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
          (-Real.log (K : ℝ))) : EReal)) atTop ≤ 1 ∧
      Filter.limsup (fun K : ℕ ↦
        ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
          (-Real.log (K : ℝ))) : EReal)) atTop ≠ upperPointwiseExpAtOne μ := by
  dsimp only
  rw [← lacunarySpecMeas_def]
  have hlow := lowerPointwiseExpAtOne_lacunaryCounterexampleVec
  have hupp := upperPointwiseExpAtOne_lacunaryCounterexampleVec
  have hlim := limsup_ergodicRate_lacunaryCounterexampleVec_le_one
  have hupp_le2 : upperPointwiseExpAtOne lacunarySpecMeas ≤ 2 := by
    rw [hupp]; exact EReal.coe_le_coe_iff.2 (by norm_num)
  have hne : Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp Circle.mulZUnitary K lacunaryCounterexampleVec -
          invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
            lacunaryCounterexampleVec‖ ^ 2) / (-Real.log (K : ℝ))) : EReal)) atTop ≠
      upperPointwiseExpAtOne lacunarySpecMeas := by
    intro heq
    have hlt : ((1 : ℝ) : EReal) < ((3 / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by norm_num)
    rw [heq, hupp] at hlim
    exact not_lt_of_ge hlim hlt
  exact ⟨separableSpace_lp_two_haarCircle, Circle.mulZUnitary_mem_unitary,
    lacunaryCounterexampleVec_ne_zero, hlow, hupp, hupp_le2, hlim, hne⟩

/-! ### Part 3: Separable Counterexample to Density of the Un-Squared Fast-Subsequence Set -/

private lemma norm_apply_of_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (x : H) : ‖U x‖ = ‖x‖ := by
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
      (Unitary.mem_iff.1 hU).1, one_apply_eq_self,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq.ge)

private lemma norm_pow_sub_le_two_mul_ergodicAvgOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    ‖(U ^ K) ψ - ψ‖ ≤ 2 * ((K : ℝ) * ‖ergodicAvgOp U K ψ‖) := by
  have hK₀ : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hK)
  let v : H := (K : ℂ) • ergodicAvgOp U K ψ
  have hv_sum : v = ∑ j ∈ Finset.range K, (U ^ j) ψ := by
    dsimp only [v]
    rw [ergodicAvgOp_apply, smul_smul, mul_inv_cancel₀ hK₀, one_smul]
  have htele : U v - v = (U ^ K) ψ - ψ := by
    rw [hv_sum, map_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range K,
        U ((U ^ j) ψ) - (U ^ j) ψ = (U ^ (j + 1)) ψ - (U ^ j) ψ := fun j _ ↦ by
      rw [pow_succ', mul_apply_eq_comp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ (U ^ j) ψ) K,
      pow_zero, one_apply_eq_self]
  calc
    ‖(U ^ K) ψ - ψ‖ = ‖U v - v‖ := by rw [htele]
    _ ≤ ‖U v‖ + ‖v‖ := norm_sub_le _ _
    _ = 2 * ‖v‖ := by rw [norm_apply_of_mem_unitary hU v]; ring
    _ = 2 * ((K : ℝ) * ‖ergodicAvgOp U K ψ‖) := by
      dsimp only [v]; rw [norm_smul, Complex.norm_natCast]

private lemma tendsto_norm_pow_mulZUnitary_sub_sq (ψ : Lp ℂ 2 Circle.haarCircle) :
    Tendsto (fun K : ℕ ↦ ‖(Circle.mulZUnitary ^ K) ψ - ψ‖ ^ 2) atTop (𝓝 (2 * ‖ψ‖ ^ 2)) := by
  have hre : Tendsto (fun K : ℕ ↦ RCLike.re ⟪ψ, (Circle.mulZUnitary ^ K) ψ⟫_ℂ) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using
      ((RCLike.continuous_re (K := ℂ)).tendsto 0).comp
        (Circle.tendsto_inner_pow_mulZUnitary_zero ψ ψ)
  have hlim : Tendsto (fun K : ℕ ↦
      ‖ψ‖ ^ 2 - 2 * RCLike.re ⟪ψ, (Circle.mulZUnitary ^ K) ψ⟫_ℂ + ‖ψ‖ ^ 2)
      atTop (𝓝 (2 * ‖ψ‖ ^ 2)) := by
    rw [show 2 * ‖ψ‖ ^ 2 = (‖ψ‖ ^ 2 - 2 * 0) + ‖ψ‖ ^ 2 by ring]
    exact ((tendsto_const_nhds (x := ‖ψ‖ ^ 2)).sub (hre.const_mul 2)).add
      (tendsto_const_nhds (x := ‖ψ‖ ^ 2))
  refine hlim.congr fun K ↦ ?_
  have hpow_u : Circle.mulZUnitary ^ K ∈
      unitary (Lp ℂ 2 Circle.haarCircle →L[ℂ] Lp ℂ 2 Circle.haarCircle) :=
    pow_mem Circle.mulZUnitary_mem_unitary K
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_apply_of_mem_unitary hpow_u ψ]

/-- For every `ε ≤ 1`, the un-squared fast-subsequence set of `Circle.mulZUnitary` on
`Lp ℂ 2 Circle.haarCircle` collapses to `{0}`. -/
theorem unsquared_lowerFastSet_mulZUnitary_eq_singleton_zero {ε : ℝ} (hε₁ : ε ≤ 1) :
    {ψ : Lp ℂ 2 Circle.haarCircle | Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - ε) *
        ‖ergodicAvgOp Circle.mulZUnitary K ψ -
          invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ : ℝ) : EReal))
      atTop = 0} = ({0} : Set (Lp ℂ 2 Circle.haarCircle)) := by
  ext ψ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hlim ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hψ
    have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
    have hsq_lt : ‖ψ‖ ^ 2 < 2 * ‖ψ‖ ^ 2 := by nlinarith [pow_pos hnorm_pos 2]
    have hev_sq : ∀ᶠ K : ℕ in atTop, ‖ψ‖ ^ 2 < ‖(Circle.mulZUnitary ^ K) ψ - ψ‖ ^ 2 :=
      (tendsto_norm_pow_mulZUnitary_sub_sq ψ).eventually (Ioi_mem_nhds hsq_lt)
    have hev_lb : ∀ᶠ K : ℕ in atTop,
        ‖ψ‖ / 2 ≤ (K : ℝ) ^ (2 - ε) *
          ‖ergodicAvgOp Circle.mulZUnitary K ψ -
            invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ := by
      filter_upwards [eventually_ge_atTop 1, hev_sq] with K hK hsq
      have hdiff : ‖ψ‖ ≤ ‖(Circle.mulZUnitary ^ K) ψ - ψ‖ :=
        ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq).le
      have htele := norm_pow_sub_le_two_mul_ergodicAvgOp Circle.mulZUnitary_mem_unitary ψ hK
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
      have hrpow : (K : ℝ) ≤ (K : ℝ) ^ (2 - ε) := by
        conv_lhs => rw [← Real.rpow_one (K : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)
      rw [invariantProj_mulZUnitary_apply, sub_zero]
      have hmul : (K : ℝ) * ‖ergodicAvgOp Circle.mulZUnitary K ψ‖ ≤
          (K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp Circle.mulZUnitary K ψ‖ :=
        mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
      linarith
    have hlim_ge : ((‖ψ‖ / 2 : ℝ) : EReal) ≤ Filter.liminf (fun K : ℕ ↦
        (((K : ℝ) ^ (2 - ε) *
          ‖ergodicAvgOp Circle.mulZUnitary K ψ -
            invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ : ℝ) : EReal))
        atTop := by
      rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (b := ((‖ψ‖ / 2 : ℝ) : EReal))]
      exact Filter.liminf_le_liminf (hev_lb.mono fun _ h ↦ EReal.coe_le_coe_iff.2 h)
    have hpos : (0 : EReal) < ((‖ψ‖ / 2 : ℝ) : EReal) := EReal.coe_pos.2 (by positivity)
    exact (hpos.trans_le (hlim ▸ hlim_ge)).false
  · subst h0
    simp [Filter.liminf_const]

/-- For every `0 < ε ≤ 1`, on the separable Hilbert space `Lp ℂ 2 Circle.haarCircle` with
`U = Circle.mulZUnitary`, all standing hypotheses of the fluctuating-rate theorem hold and the
squared fast-subsequence set is dense, whereas the literal un-squared set equals `{0}` and is not
dense. -/
theorem counterexample_unsquared_lowerFastSet_not_dense {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    let H := Lp ℂ 2 Circle.haarCircle
    let U : H →L[ℂ] H := Circle.mulZUnitary
    let hU : U ∈ unitary (H →L[ℂ] H) := Circle.mulZUnitary_mem_unitary
    let S : Set H := {ψ : H | Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ : ℝ) : EReal))
      atTop = 0}
    TopologicalSpace.SeparableSpace H ∧
      U ∈ unitary (H →L[ℂ] H) ∧
      AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)) ∧
      (∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0)) ∧
      Dense {ψ : H | Filter.liminf (fun K : ℕ ↦
        (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
        atTop = 0} ∧
      S = ({0} : Set H) ∧
      ¬ Dense S := by
  dsimp only
  let H := Lp ℂ 2 Circle.haarCircle
  let U : H →L[ℂ] H := Circle.mulZUnitary
  let hU : U ∈ unitary (H →L[ℂ] H) := Circle.mulZUnitary_mem_unitary
  have hwot : ∀ ψ φ : H,
      Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0) :=
    tendsto_wot_reducedUnitary_of_ac_compl_one U hU fun ψ ↦ by
      rw [Circle.circleSpectralPVM_diag_mulZUnitary]
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
        (withDensity_absolutelyContinuous _ _)
  have hdense_sq : Dense {ψ : H | Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop = 0} := by
    rw [← lowerFastSet_def U hU ε]
    exact dense_lowerFastSet U hU hε₀
  have hS_eq := unsquared_lowerFastSet_mulZUnitary_eq_singleton_zero hε₁
  have hnot_dense : ¬ Dense ({0} : Set H) := by
    intro hdense
    have huniv : ({0} : Set H) = Set.univ := by
      rw [← isClosed_singleton.closure_eq, hdense.closure_eq]
    have h1_zero : (Circle.constOneLp : H) = 0 :=
      Set.mem_singleton_iff.1 (huniv.symm ▸ Set.mem_univ Circle.constOneLp)
    have hmeas1 : ((U.circleSpectralPVM hU).diag Circle.constOneLp) Set.univ = 1 := by
      rw [Circle.circleSpectralPVM_diag_mulZUnitary_constOneLp, measure_univ]
    rw [h1_zero, TauCeti.ProjValMeasure.diag_univ] at hmeas1
    simp at hmeas1
  refine ⟨separableSpace_lp_two_haarCircle, Circle.mulZUnitary_mem_unitary,
    Circle.accPt_one_spectrum_mulZUnitary, hwot, hdense_sq, hS_eq, ?_⟩
  rwa [hS_eq]

end Papers.arxiv_2209_05290
