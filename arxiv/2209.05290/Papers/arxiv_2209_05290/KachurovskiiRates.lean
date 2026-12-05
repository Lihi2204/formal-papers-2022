module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05290.SpectralErgodic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kachurovskii Power-Law Ergodic Convergence Rates

For a unitary operator `U` on a complex Hilbert space `H` and `ψ : H`, this module develops
small-angle sine-kernel lower bounds, shrinking-arc annulus telescoping, the Kachurovskii
equivalence between `ε ^ α` scaling of `(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)`
near `1` and `K ^ (-α)` decay of `‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2` for
`0 < α < 2`, and exact Haar arc/exponent evaluations on `Circle`, all under standard Lean
axioms.

## Main declarations

- Shrinking arcs `S_K` and small-angle bounds: `piDivArc`, `piDivArc_def`,
  `measurableSet_piDivArc`, `piDivArc_one`, `piDivArc_antitone`,
  `argPullbackMeasure_singleton_zero`, `measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp`,
  `measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp_of_le_inv`,
  `norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top`,
  `sub_invariantProj_ne_zero_of_upperPointwiseExpAtOne_lt_top`,
  `ne_zero_of_upperPointwiseExpAtOne_lt_top`.
- Annulus telescoping, Kachurovskii equivalence, and Haar benchmark on `Circle`:
  `integral_sin_quotient_le_sum_piDivArc`,
  `norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc`,
  `exists_measure_halfOpenArc_le_rpow_of_lt_lowerPointwiseExpAtOne`,
  `exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le`,
  `exists_measure_halfOpenArc_le_rpow_of_norm_sq_ergodicAvgOp_le`,
  `exists_measure_halfOpenArc_le_rpow_iff_exists_norm_sq_ergodicAvgOp_le`,
  `haarCircle_real_halfOpenArc`, `invariantProj_mulZUnitary_eq_zero`,
  `invariantProj_mulZUnitary_constOneLp`, `lowerPointwiseExpAtOne_haarCircle`,
  `upperPointwiseExpAtOne_haarCircle`.

## Source correspondence

Corresponds to M. Aloisio, S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral
measures and convergence rates in von Neumann's Ergodic Theorem*
(`sn-article.tex`, `arXiv:2209.05290`):
- `S_K` (Section 3.1, line 344): `piDivArc`.
- Small-angle lower bound (Section 3.1, line 363):
  `measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp`,
  `measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp_of_le_inv`.
- Lemma 2 (`\label{mainlemma1}`, lines 348–352):
  `integral_sin_quotient_le_sum_piDivArc`,
  `norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc`.
- Theorem 2 (`\label{russiantheorem}`, lines 173–185):
  `exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le`,
  `exists_measure_halfOpenArc_le_rpow_of_norm_sq_ergodicAvgOp_le`,
  `exists_measure_halfOpenArc_le_rpow_iff_exists_norm_sq_ergodicAvgOp_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### Shrinking arcs `S_K` and elementary sine-kernel bounds -/

/-- Half-open arc `S_K = halfOpenArc (π / K)` of half-angle `π / K` centered at `1 : Circle`. -/
noncomputable def piDivArc (K : ℕ) : Set Circle := halfOpenArc (Real.pi / (K : ℝ))

/-- Definitional characterization of `piDivArc`. -/
theorem piDivArc_def (K : ℕ) : piDivArc K = halfOpenArc (Real.pi / (K : ℝ)) := (rfl)

/-- Every arc `piDivArc K` is Borel measurable on `Circle`. -/
theorem measurableSet_piDivArc (K : ℕ) : MeasurableSet (piDivArc K) :=
  piDivArc_def K ▸ measurableSet_halfOpenArc _

/-- At `K = 1`, `piDivArc 1` covers all of `Circle`. -/
@[simp] theorem piDivArc_one : piDivArc 1 = Set.univ := by
  rw [piDivArc_def, Nat.cast_one, div_one, halfOpenArc_pi]

/-- For `1 ≤ j ≤ k`, `piDivArc k ⊆ piDivArc j`. -/
theorem piDivArc_antitone {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : piDivArc k ⊆ piDivArc j := by
  rw [piDivArc_def, piDivArc_def]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  exact halfOpenArc_mono (div_le_div_of_nonneg_left Real.pi_pos.le hj_pos (Nat.cast_le.2 hjk))

/-- The angle pullback of a Borel measure `μ` on `Circle` gives `{0}` the mass `μ {1}`. -/
theorem argPullbackMeasure_singleton_zero (μ : Measure Circle) :
    argPullbackMeasure μ {0} = μ {1} := by
  rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg (measurableSet_singleton 0)]
  exact congrArg (⇑μ) (Set.ext fun z ↦ by simp [Circle.arg_eq_zero])

private lemma argPullbackMeasure_Ioc_pi_div {K : ℕ} (hK : 1 ≤ K) (μ : Measure Circle) :
    argPullbackMeasure μ (Set.Ioc (-(Real.pi / (K : ℝ))) (Real.pi / (K : ℝ))) = μ (piDivArc K) :=
  (argPullbackMeasure_Ioc (div_le_self Real.pi_pos.le (Nat.one_le_cast.2 hK)) μ).trans
    (congrArg (⇑μ) (piDivArc_def K).symm)

private lemma abs_sin_eq_sin_abs_of_abs_le_pi {x : ℝ} (hx : |x| ≤ Real.pi) :
    |Real.sin x| = Real.sin |x| := by
  have hnn : 0 ≤ Real.sin |x| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) hx
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hnn ⊢; exact abs_of_nonneg hnn
  · rw [abs_of_neg h0] at hnn ⊢; rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]

private lemma two_div_pi_mul_abs_le_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    (2 / Real.pi) * |x| ≤ |Real.sin x| := by
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans (half_le_self Real.pi_pos.le))]
  exact Real.mul_le_sin (abs_nonneg x) hx

private lemma sin_quotient_sq_le_sq {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0}) (K : ℕ) :
    |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 ≤ (K : ℝ) ^ 2 := by
  rw [← norm_sq_exp_pow_sub_one_div hθ K]
  have hne : (Circle.exp θ : ℂ) ≠ 1 := by
    intro heq
    have harg := Circle.arg_exp hθ.1.1 hθ.1.2
    rw [heq, Complex.arg_one] at harg
    exact hθ.2 harg.symm
  rw [← geom_sum_eq hne K]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    ‖∑ m ∈ Finset.range K, (Circle.exp θ : ℂ) ^ m‖
        ≤ ∑ m ∈ Finset.range K, ‖(Circle.exp θ : ℂ) ^ m‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.range K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_pow, Circle.norm_coe, one_pow]
    _ = (K : ℝ) := by simp

private lemma sin_quotient_sq_ge_of_small_angle {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε : ε ≤ Real.pi / (K : ℝ)) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-ε) ε \ {0}) :
    (K : ℝ) ^ 2 / 4 ≤ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have habs_θ : |θ| ≤ ε := abs_le.2 ⟨hθ.1.1.le, hθ.1.2⟩
  have hθ_pos : 0 < |θ| := abs_pos.2 hθ.2
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have hargK : |θ * (K : ℝ) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hK_pos, abs_of_pos h2_pos]
    have hmul : |θ| * (K : ℝ) ≤ Real.pi :=
      (mul_le_mul_of_nonneg_right (habs_θ.trans hε) hK_pos.le).trans_eq
        (div_mul_cancel₀ Real.pi hK_pos.ne')
    linarith
  have hnum : (1 / 2 : ℝ) * (|θ| * (K : ℝ) / 2) ≤ |Real.sin (θ * (K : ℝ) / 2)| := by
    have h1 := two_div_pi_mul_abs_le_abs_sin hargK
    have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ h2_pos Real.pi_pos]; linarith [Real.pi_le_four]
    have hrew : |θ * (K : ℝ) / 2| = |θ| * (K : ℝ) / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hK_pos, abs_of_pos h2_pos]
    rw [hrew] at h1
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
  have hden_pos : 0 < |Real.sin (θ / 2)| := by
    have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos h2_pos]
      have hε_pi : ε ≤ Real.pi := hε.trans (div_le_self Real.pi_pos.le (Nat.one_le_cast.2 hK))
      linarith
    have hlb := two_div_pi_mul_abs_le_abs_sin hhalf_le
    have hpos : 0 < (2 / Real.pi) * |θ / 2| := by
      rw [abs_div, abs_of_pos h2_pos]; positivity
    exact hpos.trans_le hlb
  have hden_le : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    simpa [abs_div, abs_of_pos h2_pos] using Real.abs_sin_le_abs (x := θ / 2)
  have hratio : (K : ℝ) / 2 ≤ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| := by
    rw [abs_div, le_div_iff₀ hden_pos]
    calc
      (K : ℝ) / 2 * |Real.sin (θ / 2)| ≤ (K : ℝ) / 2 * (|θ| / 2) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (1 / 2 : ℝ) * (|θ| * (K : ℝ) / 2) := by ring
      _ ≤ |Real.sin (θ * (K : ℝ) / 2)| := hnum
  calc
    (K : ℝ) ^ 2 / 4 = ((K : ℝ) / 2) ^ 2 := by ring
    _ ≤ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2

private lemma sin_quotient_sq_le_on_annulus (K : ℕ) {j : ℕ} (hj : 1 ≤ j) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-(Real.pi / (j : ℝ))) (Real.pi / (j : ℝ)) \
      Set.Ioc (-(Real.pi / ((j + 1 : ℕ) : ℝ))) (Real.pi / ((j + 1 : ℕ) : ℝ))) :
    |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have habs_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos h2_pos]
    have h1 : |θ| ≤ Real.pi / (j : ℝ) := abs_le.2 ⟨hθ.1.1.le, hθ.1.2⟩
    have h2 : Real.pi / (j : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (Nat.one_le_cast.2 hj)
    linarith
  have habs_ge : Real.pi / (2 * ((j : ℝ) + 1)) ≤ |θ / 2| := by
    rw [abs_div, abs_of_pos h2_pos]
    have hnot : ¬ (-(Real.pi / ((j : ℝ) + 1)) < θ ∧ θ ≤ Real.pi / ((j : ℝ) + 1)) := by
      simpa [Set.mem_Ioc, Nat.cast_add, Nat.cast_one] using hθ.2
    have hge : Real.pi / ((j : ℝ) + 1) ≤ |θ| := by
      rcases le_or_gt θ (-(Real.pi / ((j : ℝ) + 1))) with hle | hgt
      · rw [abs_of_neg (hle.trans_lt (neg_lt_zero.2 (by positivity)))]; linarith
      · have hgt' : Real.pi / ((j : ℝ) + 1) < θ := lt_of_not_ge fun hc ↦ hnot ⟨hgt, hc⟩
        rw [abs_of_pos ((by positivity : (0 : ℝ) < Real.pi / ((j : ℝ) + 1)).trans hgt')]
        exact hgt'.le
    have hrew : Real.pi / (2 * ((j : ℝ) + 1)) = (Real.pi / ((j : ℝ) + 1)) / 2 := by
      field_simp [hj1_pos.ne']
    rw [hrew]; linarith
  have hden : 1 / ((j : ℝ) + 1) ≤ |Real.sin (θ / 2)| := by
    calc
      1 / ((j : ℝ) + 1) = (2 / Real.pi) * (Real.pi / (2 * ((j : ℝ) + 1))) := by
        field_simp [Real.pi_pos.ne', hj1_pos.ne']
      _ ≤ (2 / Real.pi) * |θ / 2| := mul_le_mul_of_nonneg_left habs_ge (by positivity)
      _ ≤ |Real.sin (θ / 2)| := two_div_pi_mul_abs_le_abs_sin habs_le
  have hden_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (by positivity) hden
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; rw [abs_div]
  exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hden).trans_eq
    (one_div_one_div _)

private lemma integrable_sin_quotient_sq (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ1 : μ {1} = 0) (K : ℕ) :
    Integrable (fun θ : ℝ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2)
      (argPullbackMeasure μ) := by
  let ν := argPullbackMeasure μ
  have hae_mem : ∀ᵐ θ ∂ν, θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0} := by
    have h1 : ∀ᵐ θ ∂ν, θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ae_iff.2 (argPullbackMeasure_compl_Ioc_pi μ)
    have h2 : ∀ᵐ θ ∂ν, θ ≠ 0 := by
      rw [ae_iff, show {θ : ℝ | ¬ θ ≠ 0} = {0} by ext θ; simp,
        argPullbackMeasure_singleton_zero, hμ1]
    exact h1.and h2
  refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable ((K : ℝ) ^ 2) ?_
  filter_upwards [hae_mem] with θ hθ
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sin_quotient_sq_le_sq hθ K

/-! ### Small-angle lower bound and `Real.log` positivity guards -/

section SpectralRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Small-angle lower bound: for any unitary `U`, vector `ψ : H`, `K ≥ 1`, and `ε ≤ π / K`,
the spectral mass of `halfOpenArc ε` divided by `4` bounds
`‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2` from below. -/
theorem measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε : ε ≤ Real.pi / (K : ℝ)) :
    ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) / 4 ≤
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  change μ.real (halfOpenArc ε) / 4 ≤ ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2
  let ν := argPullbackMeasure μ
  let g : ℝ → ℝ := fun θ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hε_pi : ε ≤ Real.pi := hε.trans (div_le_self Real.pi_pos.le (Nat.one_le_cast.2 hK))
  have hg_int : Integrable g ν :=
    integrable_sin_quotient_sq μ (circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ) K
  have hae_ne : ∀ᵐ θ ∂ν, θ ≠ 0 := by
    rw [ae_iff, show {θ : ℝ | ¬ θ ≠ 0} = {0} by ext θ; simp, argPullbackMeasure_singleton_zero,
      circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ]
  have hconst_le :
      ∫ _θ in Set.Ioc (-ε) ε, ((K : ℝ) ^ 2 / 4) ∂ν ≤ ∫ θ in Set.Ioc (-ε) ε, g θ ∂ν := by
    refine setIntegral_mono_ae_restrict (integrable_const _).integrableOn hg_int.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with θ hθ hne
    exact sin_quotient_sq_ge_of_small_angle hK hε ⟨hθ, hne⟩
  have hsub_le : ∫ θ in Set.Ioc (-ε) ε, g θ ∂ν ≤ ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ ∂ν :=
    setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc (neg_le_neg hε_pi) hε_pi))
  have h_arc : ν.real (Set.Ioc (-ε) ε) = μ.real (halfOpenArc ε) := by
    simp [measureReal_def, ν, argPullbackMeasure_Ioc hε_pi μ]
  rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin U hU ψ hK]
  have hval : ∫ _θ in Set.Ioc (-ε) ε, ((K : ℝ) ^ 2 / 4) ∂ν =
      μ.real (halfOpenArc ε) * ((K : ℝ) ^ 2 / 4) := by rw [setIntegral_const, smul_eq_mul, h_arc]
  have hcomb : μ.real (halfOpenArc ε) * ((K : ℝ) ^ 2 / 4) ≤
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ ∂ν := hval ▸ hconst_le.trans hsub_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (K : ℝ) ^ 2)
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hK_pos.ne'
  exact (le_of_eq (by field_simp [hK2])).trans hmul

/-- Small-angle lower bound on the scale `ε ≤ 1 / K`. -/
theorem measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp_of_le_inv (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε : ε ≤ 1 / (K : ℝ)) :
    ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) / 4 ≤
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  exact measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp U hU ψ hK
    (hε.trans (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) hK_pos.le))

/-- If `upperPointwiseExpAtOne` of the deflated spectral measure is finite, then
`‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ > 0` for every `K ≥ 1` (guarding `Real.log` against
evaluating at `0`). -/
theorem norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H}
    (h : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) < ⊤)
    {K : ℕ} (hK : 1 ≤ K) :
    0 < ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hpos := measureReal_halfOpenArc_pos_of_upperPointwiseExpAtOne_lt_top h
    (by positivity : 0 < Real.pi / (K : ℝ))
  have hsq : 0 < ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 :=
    lt_of_lt_of_le (by positivity)
      (measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp U hU ψ hK le_rfl)
  exact lt_of_not_ge fun hle ↦ not_lt_of_ge (by
    rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero]) hsq

/-- If `upperPointwiseExpAtOne` of the deflated spectral measure is finite, then
`ψ - invariantProj U hU ψ ≠ 0`. -/
theorem sub_invariantProj_ne_zero_of_upperPointwiseExpAtOne_lt_top (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H}
    (h : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) < ⊤) :
    ψ - invariantProj U hU ψ ≠ 0 := by
  have hpos := norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top
    U hU h le_rfl
  have h1 : ergodicAvgOp U 1 ψ = ψ := by simp [ergodicAvgOp_apply]
  rw [h1] at hpos
  exact norm_pos_iff.1 hpos

/-- If `upperPointwiseExpAtOne` of the deflated spectral measure is finite, then `ψ ≠ 0`. -/
theorem ne_zero_of_upperPointwiseExpAtOne_lt_top (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {ψ : H}
    (h : upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) < ⊤) :
    ψ ≠ 0 := by
  have hpos := norm_pos_iff.2 (sub_invariantProj_ne_zero_of_upperPointwiseExpAtOne_lt_top U hU h)
  exact norm_pos_iff.1 (hpos.trans_le (norm_sub_invariantProj_le U hU ψ))

/-! ### Annulus telescoping bound and Kachurovskii power-law equivalence -/

private lemma sum_Ico_telescoping_sq (a : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ 2 * a K + ∑ j ∈ Finset.Ico 1 K, ((j : ℝ) + 1) ^ 2 * (a j - a (j + 1)) =
      a 1 + ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * a j := by
  refine Nat.le_induction ?_ ?_ K hK
  · simp
  · intro m hm ih
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    push_cast
    linarith [ih]

private lemma sum_Ico_diff_eq (F : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    F 1 = F K + ∑ j ∈ Finset.Ico 1 K, (F j - F (j + 1)) := by
  refine Nat.le_induction ?_ ?_ K hK
  · simp
  · intro m hm ih
    rw [Finset.sum_Ico_succ_top hm]
    linarith [ih]

/-- Annulus decomposition bound for the sine-kernel spectral integral over `(-π, π]` against the
angle pullback of `(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)`. -/
theorem integral_sin_quotient_le_sum_piDivArc (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ) ^ 2) *
        ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
            ∂(argPullbackMeasure ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ))) ≤
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc 1) / (K : ℝ) ^ 2 +
        (1 / (K : ℝ) ^ 2) *
          ∑ j ∈ Finset.Ico 1 K,
            (2 * (j : ℝ) + 1) *
              ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc j) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  let ν := argPullbackMeasure μ
  let g : ℝ → ℝ := fun θ ↦ |Real.sin (θ * (K : ℝ) / 2) / Real.sin (θ / 2)| ^ 2
  let I : ℕ → Set ℝ := fun m ↦ Set.Ioc (-(Real.pi / (m : ℝ))) (Real.pi / (m : ℝ))
  let F : ℕ → ℝ := fun m ↦ ∫ θ in I m, g θ ∂ν
  have hμ1 : μ {1} = 0 := circleSpectralPVM_diag_sub_invariantProj_singleton_one U hU ψ
  have hg_int : Integrable g ν := integrable_sin_quotient_sq μ hμ1 K
  have hI1 : I 1 = Set.Ioc (-Real.pi) Real.pi := by simp [I]
  have hνI (m : ℕ) (hm : 1 ≤ m) : ν.real (I m) = μ.real (piDivArc m) := by
    simp [measureReal_def, ν, I, argPullbackMeasure_Ioc_pi_div hm μ]
  have hFK : F K ≤ (K : ℝ) ^ 2 * μ.real (piDivArc K) := by
    have hae : ∀ᵐ θ ∂ν, θ ∈ Set.Ioc (-Real.pi) Real.pi \ {0} := by
      have h1 : ∀ᵐ θ ∂ν, θ ∈ Set.Ioc (-Real.pi) Real.pi :=
        ae_iff.2 (argPullbackMeasure_compl_Ioc_pi μ)
      have h2 : ∀ᵐ θ ∂ν, θ ≠ 0 := by
        rw [ae_iff, show {θ : ℝ | ¬ θ ≠ 0} = {0} by ext θ; simp,
          argPullbackMeasure_singleton_zero, hμ1]
      exact h1.and h2
    calc
      F K ≤ ∫ _θ in I K, (K : ℝ) ^ 2 ∂ν :=
        setIntegral_mono_ae_restrict hg_int.integrableOn (integrable_const _).integrableOn
          ((ae_restrict_of_ae hae).mono fun θ hθ ↦ sin_quotient_sq_le_sq hθ K)
      _ = (K : ℝ) ^ 2 * μ.real (piDivArc K) := by
        rw [setIntegral_const, smul_eq_mul, hνI K hK, mul_comm]
  have hFj (j : ℕ) (hj : 1 ≤ j) :
      F j - F (j + 1) ≤
        ((j : ℝ) + 1) ^ 2 * (μ.real (piDivArc j) - μ.real (piDivArc (j + 1))) := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
    have hsub : I (j + 1) ⊆ I j := by
      have hle : Real.pi / ((j + 1 : ℕ) : ℝ) ≤ Real.pi / (j : ℝ) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hj_pos (Nat.cast_le.2 (Nat.le_succ j))
      exact Set.Ioc_subset_Ioc (neg_le_neg hle) hle
    have hunion : I j = I (j + 1) ∪ (I j \ I (j + 1)) := (Set.union_sdiff_cancel hsub).symm
    have hdiff_int : F j - F (j + 1) = ∫ θ in (I j \ I (j + 1)), g θ ∂ν := by
      have hadd : F j = F (j + 1) + ∫ θ in (I j \ I (j + 1)), g θ ∂ν := by
        dsimp only [F]
        conv_lhs => rw [hunion]
        exact setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Ioc.diff measurableSet_Ioc) hg_int.integrableOn hg_int.integrableOn
      linarith
    have hmeas_diff : ν.real (I j \ I (j + 1)) =
        μ.real (piDivArc j) - μ.real (piDivArc (j + 1)) := by
      have hmeas_add : ν (I j) = ν (I (j + 1)) + ν (I j \ I (j + 1)) := by
        conv_lhs => rw [hunion]
        exact measure_union disjoint_sdiff_self_right (measurableSet_Ioc.diff measurableSet_Ioc)
      have hreal_add : ν.real (I j) = ν.real (I (j + 1)) + ν.real (I j \ I (j + 1)) := by
        simp only [measureReal_def]
        rw [hmeas_add, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      linarith [hreal_add, hνI j hj, hνI (j + 1) (Nat.le_succ_of_le hj)]
    rw [hdiff_int]
    calc
      ∫ θ in (I j \ I (j + 1)), g θ ∂ν
          ≤ ∫ _θ in (I j \ I (j + 1)), ((j : ℝ) + 1) ^ 2 ∂ν := by
        refine setIntegral_mono_ae_restrict
          hg_int.integrableOn (integrable_const _).integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.diff measurableSet_Ioc)] with θ hθ
        exact sin_quotient_sq_le_on_annulus K hj hθ
      _ = ((j : ℝ) + 1) ^ 2 * (μ.real (piDivArc j) - μ.real (piDivArc (j + 1))) := by
        rw [setIntegral_const, smul_eq_mul, hmeas_diff, mul_comm]
  have hF1_le : F 1 ≤ μ.real (piDivArc 1) +
      ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) := by
    rw [sum_Ico_diff_eq F hK, ← sum_Ico_telescoping_sq (fun m ↦ μ.real (piDivArc m)) hK]
    exact add_le_add hFK (Finset.sum_le_sum fun j hj ↦ hFj j (Finset.mem_Ico.1 hj).1)
  have hmul := mul_le_mul_of_nonneg_left hF1_le (by positivity : 0 ≤ 1 / (K : ℝ) ^ 2)
  rw [show F 1 = ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ ∂ν from by simp [F, hI1]] at hmul
  exact hmul.trans_eq (by ring)

/-- Ergodic average square-norm upper bound in terms of the shrinking-arc spectral masses
`μ.real (piDivArc j)`. -/
theorem norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {K : ℕ} (hK : 1 ≤ K) :
    ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc 1) / (K : ℝ) ^ 2 +
        (1 / (K : ℝ) ^ 2) *
          ∑ j ∈ Finset.Ico 1 K,
            (2 * (j : ℝ) + 1) *
              ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (piDivArc j) := by
  rw [norm_sq_ergodicAvgOp_sub_invariantProj_eq_integral_sin U hU ψ hK]
  exact integral_sin_quotient_le_sum_piDivArc U hU ψ hK

private lemma sum_Ico_rpow_one_sub_le {α : ℝ} (hα₂ : α < 2) {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Ico 1 K, (j : ℝ) ^ (1 - α) ≤ (K : ℝ) ^ (2 - α) / (2 - α) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (2 - α) / (2 - α)
  have h2α : 0 < 2 - α := sub_pos.2 hα₂
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (x ^ (1 - α)) x := fun x hx ↦ by
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 2 - α) (Or.inl hx.ne')
    have h2 := h1.div_const (2 - α)
    convert h2 using 1
    rw [show (2 - α) - 1 = 1 - α by ring, mul_div_cancel_left₀ _ h2α.ne']
  have hg_cont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := fun a b ha ↦
    ContinuousOn.div_const
      (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Set.Icc a b) ↦
        Or.inl (ha.trans_le hx.1).ne') (2 - α)
  rcases le_or_gt α 1 with hα1 | hα1
  · have hstep : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ (1 - α) ≤ g (j + 1) - g j := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
      have hlt : (j : ℝ) < (j : ℝ) + 1 := lt_add_one _
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (1 - α)) hlt
        (hg_cont (j : ℝ) ((j : ℝ) + 1) hj_pos)
        (fun x hx ↦ hg_deriv x (hj_pos.trans hx.1))
      have hdiff : g ((j : ℝ) + 1) - g (j : ℝ) = c ^ (1 - α) := by
        rw [hslope, add_sub_cancel_left, div_one]
      rw [hdiff]
      exact Real.rpow_le_rpow hj_pos.le hc.1.le (sub_nonneg.2 hα1)
    have hind : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Ico 1 m, (j : ℝ) ^ (1 - α) ≤ g m - g 1 := by
      intro m hm
      refine Nat.le_induction ?_ ?_ m hm
      · simp
      · intro n hn ih
        rw [Finset.sum_Ico_succ_top hn]
        have hsn := hstep n hn
        push_cast at hsn ⊢
        linarith
    have hg1 : 0 ≤ g 1 := by dsimp only [g]; positivity
    exact (hind K hK).trans (by linarith)
  · have hstep : ∀ j : ℕ, 2 ≤ j → (j : ℝ) ^ (1 - α) ≤ g j - g ((j : ℝ) - 1) := fun j hj ↦ by
      have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.2 hj
        linarith
      have hlt : (j : ℝ) - 1 < (j : ℝ) := sub_one_lt _
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (1 - α)) hlt
        (hg_cont ((j : ℝ) - 1) (j : ℝ) hj1_pos)
        (fun x hx ↦ hg_deriv x (hj1_pos.trans hx.1))
      have hdiff : g (j : ℝ) - g ((j : ℝ) - 1) = c ^ (1 - α) := by
        rw [hslope, sub_sub_cancel, div_one]
      rw [hdiff]
      exact Real.rpow_le_rpow_of_nonpos (hj1_pos.trans hc.1) hc.2.le (by linarith)
    have hg1 : (1 : ℝ) ≤ g 1 := by
      dsimp only [g]
      rw [Real.one_rpow, one_le_div h2α]
      linarith
    have hind : ∀ m : ℕ, 2 ≤ m →
        ∑ j ∈ Finset.Ico 1 m, (j : ℝ) ^ (1 - α) ≤ g ((m : ℝ) - 1) := by
      intro m hm
      refine Nat.le_induction ?_ ?_ m hm
      · simp only [Nat.cast_ofNat, Finset.sum_Ico_succ_top le_rfl,
          Finset.Ico_self, Finset.sum_empty, zero_add, Nat.cast_one, Real.one_rpow]
        rwa [show (2 : ℝ) - 1 = 1 by norm_num]
      · intro n hn ih
        rw [Finset.sum_Ico_succ_top (le_trans (by decide : 1 ≤ 2) hn)]
        have hsn := hstep n hn
        push_cast at hsn ⊢
        rw [add_sub_cancel_right]
        linarith
    rcases eq_or_lt_of_le hK with rfl | hK2
    · simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, Real.one_rpow]
      positivity
    · refine (hind K hK2).trans ?_
      dsimp only [g]
      refine div_le_div_of_nonneg_right ?_ h2α.le
      exact Real.rpow_le_rpow (by
        have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.2 hK2
        linarith) (sub_le_self _ zero_le_one) h2α.le

/-- If `α ≥ 0` is strictly smaller than `lowerPointwiseExpAtOne μ` for a finite Borel measure `μ`
on `Circle`, then `μ.real (halfOpenArc ε) ≤ C * ε ^ α` holds uniformly on `(0, π]`. -/
theorem exists_measure_halfOpenArc_le_rpow_of_lt_lowerPointwiseExpAtOne {μ : Measure Circle}
    [IsFiniteMeasure μ] {α : ℝ} (hα₀ : 0 ≤ α) (hα : (α : EReal) < lowerPointwiseExpAtOne μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc 0 Real.pi, μ.real (halfOpenArc ε) ≤ C * ε ^ α := by
  classical
  have hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → μ.real (halfOpenArc ε) ≤ ε ^ α := by
    by_cases hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < μ (halfOpenArc ε)
    · rw [lowerPointwiseExpAtOne_of_eventually_pos hev] at hα
      have hlt := Filter.eventually_lt_of_lt_liminf hα
      have hcomb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < μ (halfOpenArc ε) ∧ ε < 1 ∧
            α < Real.log (μ.real (halfOpenArc ε)) / Real.log ε :=
        hev.and (((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).mono
          fun _ h ↦ h.2).and (hlt.mono fun _ h ↦ EReal.coe_lt_coe_iff.1 h))
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcomb
      refine ⟨δ, hδ, fun ε hε₀ hεδ ↦ ?_⟩
      obtain ⟨hμ_pos, hε1, hquot⟩ := hsub ⟨hε₀, hεδ⟩
      have hlog_neg : Real.log ε < 0 := Real.log_neg hε₀ hε1
      have hμ_real_pos : 0 < μ.real (halfOpenArc ε) :=
        ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
      have hlog_lt : Real.log (μ.real (halfOpenArc ε)) < Real.log (ε ^ α) := by
        rw [Real.log_rpow hε₀]
        have := (lt_div_iff_of_neg hlog_neg).1 hquot
        linarith
      exact (Real.log_lt_log_iff hμ_real_pos (Real.rpow_pos_of_pos hε₀ α)).1 hlog_lt |>.le
    · have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ¬ (0 < μ (halfOpenArc ε)) :=
        Filter.not_eventually.1 hev
      obtain ⟨δ, hδ_mem, hδ_zero⟩ :=
        (Filter.frequently_iff.1 hfreq (Ioo_mem_nhdsGT zero_lt_one))
      have hμδ : μ (halfOpenArc δ) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hδ_zero)
      refine ⟨δ, hδ_mem.1, fun ε hε₀ hεδ ↦ ?_⟩
      have hμ_zero : μ (halfOpenArc ε) = 0 :=
        le_antisymm ((measure_mono (halfOpenArc_mono hεδ.le)).trans hμδ.le) zero_le
      rw [measureReal_def, hμ_zero, ENNReal.toReal_zero]
      exact Real.rpow_nonneg hε₀.le α
  obtain ⟨δ, hδ₀, hδ_bound⟩ := hsmall
  let C : ℝ := max 1 (μ.real Set.univ / δ ^ α)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ε hε ↦ ?_⟩
  rcases lt_or_ge ε δ with hlt | hge
  · calc
      μ.real (halfOpenArc ε) ≤ 1 * ε ^ α := by rw [one_mul]; exact hδ_bound ε hε.1 hlt
      _ ≤ C * ε ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le α)
  · have hpow_le : δ ^ α ≤ ε ^ α := Real.rpow_le_rpow hδ₀.le hge hα₀
    have hδ_pow : 0 < δ ^ α := Real.rpow_pos_of_pos hδ₀ α
    calc
      μ.real (halfOpenArc ε) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = (μ.real Set.univ / δ ^ α) * δ ^ α := (div_mul_cancel₀ _ hδ_pow.ne').symm
      _ ≤ C * δ ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pow.le
      _ ≤ C * ε ^ α := mul_le_mul_of_nonneg_left hpow_le
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le

/-- Forward Kachurovskii power-law bound: for `α < 2`, a spectral measure upper bound
`μ.real (halfOpenArc ε) ≤ C * ε ^ α` on `(0, π]` implies
`‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C' / K ^ α` for all `K ≥ 1`. -/
theorem exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {α : ℝ} (hα₂ : α < 2)
    (h : ∃ C > 0, ∀ ε ∈ Set.Ioc 0 Real.pi,
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) ≤
        C * ε ^ α) :
    ∃ C' > 0, ∀ K : ℕ, 1 ≤ K →
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C' / (K : ℝ) ^ α := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  obtain ⟨C, hC₀, hC⟩ := h
  have h2α : 0 < 2 - α := sub_pos.2 hα₂
  let C' : ℝ := C * Real.pi ^ α * (1 + 3 / (2 - α))
  refine ⟨C', by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
  have hfirst : μ.real (piDivArc 1) / (K : ℝ) ^ 2 ≤ C * Real.pi ^ α / (K : ℝ) ^ α := by
    have hμ1 : μ.real (piDivArc 1) ≤ C * Real.pi ^ α := by
      have h1 : piDivArc 1 = halfOpenArc Real.pi := by rw [piDivArc_def, Nat.cast_one, div_one]
      rw [h1]
      exact hC Real.pi ⟨Real.pi_pos, le_rfl⟩
    have hK_pow : (K : ℝ) ^ α ≤ (K : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 hα₂.le
    rw [Real.rpow_two] at hK_pow
    exact div_le_div₀ (by positivity) hμ1 (Real.rpow_pos_of_pos hK_pos α) hK_pow
  have hsum : ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤
      3 * C * Real.pi ^ α * ((K : ℝ) ^ (2 - α) / (2 - α)) := by
    have hterm : ∀ j ∈ Finset.Ico 1 K,
        (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤ 3 * C * Real.pi ^ α * (j : ℝ) ^ (1 - α) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)
      have h2j : 2 * (j : ℝ) + 1 ≤ 3 * (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.2 hj1
        linarith
      have hmem : Real.pi / (j : ℝ) ∈ Set.Ioc 0 Real.pi :=
        ⟨by positivity, div_le_self Real.pi_pos.le (Nat.one_le_cast.2 hj1)⟩
      have hμj : μ.real (piDivArc j) ≤ C * (Real.pi / (j : ℝ)) ^ α := by
        rw [piDivArc_def]
        exact hC (Real.pi / (j : ℝ)) hmem
      calc
        (2 * (j : ℝ) + 1) * μ.real (piDivArc j)
            ≤ (3 * (j : ℝ)) * (C * (Real.pi / (j : ℝ)) ^ α) :=
          mul_le_mul h2j hμj measureReal_nonneg (by positivity)
        _ = 3 * C * Real.pi ^ α * ((j : ℝ) / (j : ℝ) ^ α) := by
          rw [Real.div_rpow Real.pi_pos.le hj_pos.le]; ring
        _ = 3 * C * Real.pi ^ α * (j : ℝ) ^ (1 - α) := by
          rw [Real.rpow_sub hj_pos, Real.rpow_one]
    calc
      ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j)
          ≤ ∑ j ∈ Finset.Ico 1 K, 3 * C * Real.pi ^ α * (j : ℝ) ^ (1 - α) :=
        Finset.sum_le_sum hterm
      _ = 3 * C * Real.pi ^ α * ∑ j ∈ Finset.Ico 1 K, (j : ℝ) ^ (1 - α) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * C * Real.pi ^ α * ((K : ℝ) ^ (2 - α) / (2 - α)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_rpow_one_sub_le hα₂ hK) (by positivity)
  have hsecond : (1 / (K : ℝ) ^ 2) *
      ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) ≤
        (3 * C * Real.pi ^ α / (2 - α)) / (K : ℝ) ^ α := by
    calc
      (1 / (K : ℝ) ^ 2) * ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j)
          ≤ (1 / (K : ℝ) ^ 2) * (3 * C * Real.pi ^ α * ((K : ℝ) ^ (2 - α) / (2 - α))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (3 * C * Real.pi ^ α / (2 - α)) * ((K : ℝ) ^ (2 - α) / (K : ℝ) ^ 2) := by ring
      _ = (3 * C * Real.pi ^ α / (2 - α)) / (K : ℝ) ^ α := by
        rw [Real.rpow_sub hK_pos, Real.rpow_two]
        have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hK_pos.ne'
        field_simp [hK2]
  calc
    ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2
        ≤ μ.real (piDivArc 1) / (K : ℝ) ^ 2 +
          (1 / (K : ℝ) ^ 2) * ∑ j ∈ Finset.Ico 1 K, (2 * (j : ℝ) + 1) * μ.real (piDivArc j) :=
      norm_sq_ergodicAvgOp_sub_invariantProj_le_sum_piDivArc U hU ψ hK
    _ ≤ C * Real.pi ^ α / (K : ℝ) ^ α + (3 * C * Real.pi ^ α / (2 - α)) / (K : ℝ) ^ α :=
      add_le_add hfirst hsecond
    _ = C' / (K : ℝ) ^ α := by dsimp only [C']; ring

/-- Converse Kachurovskii power-law bound: for `0 < α`, a power-law decay rate
`‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C / K ^ α` for all `K ≥ 1` implies
`μ.real (halfOpenArc ε) ≤ C' * ε ^ α` on `(0, π]`. -/
theorem exists_measure_halfOpenArc_le_rpow_of_norm_sq_ergodicAvgOp_le (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {α : ℝ} (hα₀ : 0 < α)
    (h : ∃ C > 0, ∀ K : ℕ, 1 ≤ K →
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C / (K : ℝ) ^ α) :
    ∃ C' > 0, ∀ ε ∈ Set.Ioc 0 Real.pi,
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) ≤
        C' * ε ^ α := by
  obtain ⟨C, hC₀, hC⟩ := h
  let C' : ℝ := 4 * C * (2 / Real.pi) ^ α
  refine ⟨C', by positivity, fun ε hε ↦ ?_⟩
  have hε₀ : 0 < ε := hε.1
  let K : ℕ := Nat.floor (Real.pi / ε)
  have h1_le_ratio : (1 : ℝ) ≤ Real.pi / ε := (one_le_div hε₀).2 hε.2
  have hK : 1 ≤ K := Nat.le_floor (by exact_mod_cast h1_le_ratio)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hε_le : ε ≤ Real.pi / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos, mul_comm]
    exact (le_div_iff₀ hε₀).1 (Nat.floor_le (by positivity))
  have hK_ge : Real.pi / (2 * ε) ≤ (K : ℝ) := by
    have hlt : Real.pi / ε < (K : ℝ) + 1 := Nat.lt_floor_add_one (Real.pi / ε)
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
    have h2K : Real.pi / ε ≤ 2 * (K : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hε₀).1 h2K
    linarith
  have hlow := measureReal_halfOpenArc_div_four_le_norm_sq_ergodicAvgOp U hU ψ hK hε_le
  have hup := hC K hK
  have hpow : (Real.pi / (2 * ε)) ^ α ≤ (K : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hK_ge hα₀.le
  have hcomb : ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) ≤
      4 * (C / (Real.pi / (2 * ε)) ^ α) := by
    have hdiv : C / (K : ℝ) ^ α ≤ C / (Real.pi / (2 * ε)) ^ α :=
      div_le_div_of_nonneg_left hC₀.le (Real.rpow_pos_of_pos (by positivity) α) hpow
    linarith [hlow.trans (hup.trans hdiv)]
  refine hcomb.trans_eq ?_
  have hrpow : (Real.pi / (2 * ε)) ^ α = (Real.pi / 2) ^ α / ε ^ α := by
    rw [show Real.pi / (2 * ε) = (Real.pi / 2) / ε by ring,
      Real.div_rpow (by positivity) hε₀.le]
  have hinv : (2 / Real.pi) ^ α = ((Real.pi / 2) ^ α)⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  dsimp only [C']
  rw [hrpow, hinv]
  have hne : (Real.pi / 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  field_simp [hne]

/-- Kachurovskii equivalence for `0 < α < 2`: local `ε ^ α` scaling of the deflated spectral
measure at `1` is equivalent to `K ^ (-α)` power-law decay of the squared ergodic error. -/
theorem exists_measure_halfOpenArc_le_rpow_iff_exists_norm_sq_ergodicAvgOp_le (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (∃ C > 0, ∀ ε ∈ Set.Ioc 0 Real.pi,
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)).real (halfOpenArc ε) ≤
        C * ε ^ α) ↔
    (∃ C' > 0, ∀ K : ℕ, 1 ≤ K →
      ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 ≤ C' / (K : ℝ) ^ α) :=
  ⟨exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le U hU ψ hα₂,
    exists_measure_halfOpenArc_le_rpow_of_norm_sq_ergodicAvgOp_le U hU ψ hα₀⟩

end SpectralRates

/-! ### Normalized Haar arc mass and pointwise scaling exponents on `Circle` -/

/-- Exact normalized Haar mass of `halfOpenArc ε` on `Circle` for `0 < ε ≤ π`. -/
theorem haarCircle_real_halfOpenArc {ε : ℝ} (hε₀ : 0 < ε) (hεπ : ε ≤ Real.pi) :
    Circle.haarCircle.real (halfOpenArc ε) = ε / Real.pi := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1) := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  have hmp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) (-(1 / 2 : ℝ))
  have hmeas_pre : MeasurableSet (AddCircle.toCircle (T := (1 : ℝ)) ⁻¹' halfOpenArc ε) :=
    AddCircle.continuous_toCircle.measurable (measurableSet_halfOpenArc ε)
  have hpre_eq :
      (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹'
        (AddCircle.toCircle (T := (1 : ℝ)) ⁻¹' halfOpenArc ε)) ∩
        Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) =
      Set.Ioc (-(ε / (2 * Real.pi))) (ε / (2 * Real.pi)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, AddCircle.toCircle_apply_mk, div_one,
      mem_halfOpenArc_iff hεπ, Set.mem_Ioc]
    have h2π : 0 < 2 * Real.pi := by positivity
    refine ⟨fun ⟨harg, hx1, hx2⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rw [Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at harg
      exact ⟨by rw [← neg_div, div_lt_iff₀ h2π]; linarith [harg.1],
        by rw [le_div_iff₀ h2π]; linarith [harg.2]⟩
    · have hmul1 : -ε < 2 * Real.pi * x := by
        linarith [(div_lt_iff₀ h2π).1 (by rwa [neg_div] : -ε / (2 * Real.pi) < x)]
      have hmul2 : 2 * Real.pi * x ≤ ε := by linarith [(le_div_iff₀ h2π).1 hx2]
      refine ⟨by rw [Circle.arg_exp (by linarith) (by linarith)]; exact ⟨hmul1, hmul2⟩,
        (neg_le_neg_iff.2 ((div_le_div_iff₀ h2π zero_lt_two).2 (by linarith))).trans_lt hx1, ?_⟩
      refine hx2.trans ?_
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, div_le_div_iff₀ h2π zero_lt_two]; linarith
  have hmeas : Circle.haarCircle (halfOpenArc ε) = ENNReal.ofReal (ε / Real.pi) := by
    rw [Circle.haarCircle_def, Measure.map_apply AddCircle.continuous_toCircle.measurable
        (measurableSet_halfOpenArc ε), ← hvol_eq,
      ← hmp.measure_preimage hmeas_pre.nullMeasurableSet,
      Measure.restrict_apply (hmp.measurable hmeas_pre), hpre_eq, Real.volume_Ioc]
    congr 1; ring
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by positivity)]

/-- Fixed-point spectral projection of `Circle.mulZUnitary` vanishes identically on
`Lp ℂ 2 Circle.haarCircle`. -/
theorem invariantProj_mulZUnitary_eq_zero (ψ : Lp ℂ 2 Circle.haarCircle) :
    invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ = 0 := by
  have hsq : ‖invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ ^ 2 = 0 := by
    rw [invariantProj_def, TauCeti.ProjValMeasure.norm_sq_proj_apply,
      Circle.circleSpectralPVM_diag_mulZUnitary, withDensity_apply _ (measurableSet_singleton 1),
      Measure.restrict_eq_zero.2 (Circle.haarCircle_singleton 1), lintegral_zero_measure,
      ENNReal.toReal_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- Fixed-point spectral projection of `Circle.mulZUnitary` annihilating `Circle.constOneLp`. -/
theorem invariantProj_mulZUnitary_constOneLp :
    invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary Circle.constOneLp = 0 :=
  invariantProj_mulZUnitary_eq_zero Circle.constOneLp

private lemma tendsto_log_haarCircle_halfOpenArc :
    Tendsto (fun ε : ℝ ↦
      ((Real.log (Circle.haarCircle.real (halfOpenArc ε)) / Real.log ε : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : EReal)) := by
  refine EReal.tendsto_coe.2 ?_
  have h0 : Tendsto (fun ε : ℝ ↦ Real.log Real.pi / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have hquot : Tendsto (fun ε : ℝ ↦ 1 - Real.log Real.pi / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε₀, hε₁⟩
  rw [haarCircle_real_halfOpenArc hε₀ (hε₁.le.trans (by linarith [Real.two_le_pi])),
    Real.log_div hε₀.ne' Real.pi_pos.ne', sub_div, div_self (Real.log_neg hε₀ hε₁).ne]

private lemma eventually_haarCircle_halfOpenArc_pos :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Circle.haarCircle (halfOpenArc ε) := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε₀, hεπ⟩
  exact (ENNReal.toReal_pos_iff.1
    (by rw [← measureReal_def, haarCircle_real_halfOpenArc hε₀ hεπ.le]; positivity)).1

/-- The lower pointwise scaling exponent of `Circle.haarCircle` at `1` equals `1`. -/
theorem lowerPointwiseExpAtOne_haarCircle : lowerPointwiseExpAtOne Circle.haarCircle = 1 := by
  rw [lowerPointwiseExpAtOne_of_eventually_pos eventually_haarCircle_halfOpenArc_pos]
  exact tendsto_log_haarCircle_halfOpenArc.liminf_eq

/-- The upper pointwise scaling exponent of `Circle.haarCircle` at `1` equals `1`. -/
theorem upperPointwiseExpAtOne_haarCircle : upperPointwiseExpAtOne Circle.haarCircle = 1 := by
  rw [upperPointwiseExpAtOne_of_eventually_pos eventually_haarCircle_halfOpenArc_pos]
  exact tendsto_log_haarCircle_halfOpenArc.limsup_eq

end Papers.arxiv_2209_05290
