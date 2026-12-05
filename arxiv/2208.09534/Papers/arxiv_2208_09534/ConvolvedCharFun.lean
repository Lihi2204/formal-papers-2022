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

public import Papers.arxiv_2208_09534.CharFunInterpolation
public import Papers.arxiv_2208_09534.TightStatuljavicus

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exterior $L^n$ Characteristic-Function Decay (Corollary 3.3)

Assembles the split Section 2/3 estimates (`NormalizedSumDensity`, `ConvolvedMaxDensity`,
`SymmCharFunNorm`, `CharFunInterpolation`, and `TightStatuljavicus`) to prove Corollary 3.3
(Equation (3.4)) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit theorem,
its refinement, and related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `setIntegral_norm_charFun_pow_le_of_ge`: Proposition 3.1 exterior $L^n$ bound in terms of
  `charFunSupAway` for `2 * m * n₀ ≤ n`.
- `charFunSupAway_map_le_of_normalizedSumLaw`: simplified Statuljavičus decay bound for
  `charFun (P.map X)`.
- `setIntegral_norm_charFun_pow_le`: Corollary 3.3 (Equation (3.4)) with exact prefactor
  `4 * π * M / √(2 * n)` and exact constant `C = 5200` for all `0 < ε ≤ 1` and `4 * n₀ ≤ n`.

## Source correspondence

- `main.tex`, Section 3, Corollary 3.3 & Equation (3.4)
  (lines 641–687): `setIntegral_norm_charFun_pow_le_of_ge`,
  `charFunSupAway_map_le_of_normalizedSumLaw`, and `setIntegral_norm_charFun_pow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

section Corollary33

/-- Exterior $L^n$ bound in terms of `charFunSupAway` (`main.tex` line 657): for `1 ≤ m` and
`2 * m * n₀ ≤ n`,
`∫ t in {t | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤ (2 * π * M / √(m * n₀)) * δ_f(ε)^{n - 2mn₀}`.
-/
theorem setIntegral_norm_charFun_pow_le_of_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n m : ℕ} {M ε : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hm : 1 ≤ m)
    (hmn : 2 * m * n₀ ≤ n) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
      (2 * Real.pi * M / Real.sqrt ((m : ℝ) * n₀)) *
        charFunSupAway (P.map X) ε ^ (n - 2 * m * n₀) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hint_n := (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM (by nlinarith)).1
  have hint_2m := (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM
    (show 2 * n₀ ≤ 2 * m * n₀ by nlinarith)).1
  set δ : ℝ := charFunSupAway (P.map X) ε
  have hδ_nn : 0 ≤ δ := charFunSupAway_nonneg _ _
  have hpt : ∀ t ∈ {t : ℝ | ε ≤ |t|},
      ‖charFun (P.map X) t‖ ^ n ≤ δ ^ (n - 2 * m * n₀) * ‖charFun (P.map X) t‖ ^ (2 * m * n₀) := by
    intro t ht
    have hsplit : n = (n - 2 * m * n₀) + 2 * m * n₀ := by omega
    conv_lhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_charFunSupAway ht) _) (by positivity)
  have hμ_max := maxDensity_convPower_le_div_sqrt hX hM
  have hprop := integral_norm_charFun_pow_two_mul_le hμ_max hm
  have h2m_int : ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ (2 * m * n₀) ≤
      2 * Real.pi * M / Real.sqrt ((m : ℝ) * n₀) := by
    have heq : ∫ t : ℝ, ‖charFun ((P.map X).convolutionPower n₀) t‖ ^ (2 * m) =
        ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ (2 * m * n₀) := by
      congr 1 with t; rw [Measure.charFun_convolutionPower, norm_pow, ← pow_mul, mul_comm n₀]
    rw [heq] at hprop
    have hmul := mul_le_mul_of_nonneg_left hprop (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    refine hmul.trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg m)]
    field_simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < m)),
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)]
  calc ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n
      ≤ ∫ t in {t : ℝ | ε ≤ |t|},
          δ ^ (n - 2 * m * n₀) * ‖charFun (P.map X) t‖ ^ (2 * m * n₀) :=
        setIntegral_mono_on hint_n.integrableOn (hint_2m.const_mul _).integrableOn
          (measurableSet_le measurable_const (by fun_prop)) hpt
    _ = δ ^ (n - 2 * m * n₀) * ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ (2 * m * n₀) :=
        integral_const_mul _ _
    _ ≤ δ ^ (n - 2 * m * n₀) * ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ (2 * m * n₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ_nn _)
        conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
        exact setIntegral_mono_set hint_2m.integrableOn (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall (Set.subset_univ _))
    _ ≤ δ ^ (n - 2 * m * n₀) * (2 * Real.pi * M / Real.sqrt ((m : ℝ) * n₀)) :=
        mul_le_mul_of_nonneg_left h2m_int (pow_nonneg hδ_nn _)
    _ = _ := mul_comm _ _

/-- Simplified Statuljavičus tail bound for `charFun (P.map X)` (`main.tex` line 673):
when `Var(X) = 1`, `MemLp X 2 P`, `(normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M`,
and `0 < ε ≤ 1`,
`charFunSupAway (P.map X) ε ≤ Real.exp (-(ε ^ 2 / (96 * (2 + π) ^ 2 * n₀ * M ^ 2)))`. -/
theorem charFunSupAway_map_le_of_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ : ℕ} {M ε : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    charFunSupAway (P.map X) ε ≤
      Real.exp (-(ε ^ 2 / (96 * (2 + Real.pi) ^ 2 * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hX hvar hM)
  let μ := (P.map X).convolutionPower n₀
  have hμ_max := maxDensity_convPower_le_div_sqrt hX.aemeasurable hM
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hμ_max
  obtain ⟨hmem_μ, hvar_μ⟩ := convPower_memLp_variance hX hvar hn₀
  have hstat := charFunSupAway_le_exp_statuljavicus_of_rnDeriv_ae_le hac hrn hmem_μ hε
  rw [hvar_μ] at hstat
  refine charFunSupAway_le_iff.mpr fun t ht ↦ ?_
  have hpow : ‖charFun (P.map X) t‖ ^ n₀ ≤ charFunSupAway μ ε := by
    simpa [μ, Measure.charFun_convolutionPower, norm_pow] using
      norm_charFun_le_charFunSupAway (μ := μ) ht
  have hle_exp : ‖charFun (P.map X) t‖ ^ n₀ ≤
      Real.exp (-(ε ^ 2 / (96 * (2 + Real.pi) ^ 2 * M ^ 2))) := by
    refine hpow.trans (hstat.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    have hden : 96 * (M / Real.sqrt n₀) ^ 2 * (2 * Real.sqrt n₀ * ε + Real.pi) ^ 2 ≤
        96 * (2 + Real.pi) ^ 2 * M ^ 2 := by
      have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
      have h1 : (M / Real.sqrt n₀) * (2 * Real.sqrt n₀ * ε + Real.pi) =
          M * (2 * ε + Real.pi / Real.sqrt n₀) := by field_simp [hs0.ne']
      have hsq1 : (1 : ℝ) ≤ Real.sqrt n₀ := Real.one_le_sqrt.mpr (by exact_mod_cast hn₀)
      have h2 : 2 * ε + Real.pi / Real.sqrt n₀ ≤ 2 + Real.pi := by
        nlinarith [div_le_self Real.pi_pos.le hsq1]
      calc 96 * (M / Real.sqrt n₀) ^ 2 * (2 * Real.sqrt n₀ * ε + Real.pi) ^ 2
          = 96 * ((M / Real.sqrt n₀) * (2 * Real.sqrt n₀ * ε + Real.pi)) ^ 2 := by ring
        _ = 96 * (M * (2 * ε + Real.pi / Real.sqrt n₀)) ^ 2 := by rw [h1]
        _ ≤ 96 * (M * (2 + Real.pi)) ^ 2 := by
            have hnn : 0 ≤ M * (2 * ε + Real.pi / Real.sqrt n₀) := by positivity
            have := pow_le_pow_left₀ hnn (mul_le_mul_of_nonneg_left h2 hM_pos.le) 2; linarith
        _ = 96 * (2 + Real.pi) ^ 2 * M ^ 2 := by ring
    exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden
  have hpow_rpow : ‖charFun (P.map X) t‖ = (‖charFun (P.map X) t‖ ^ n₀) ^ ((n₀ : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn₀.ne'), Real.rpow_one]
  rw [hpow_rpow]
  refine (Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hle_exp (by positivity)).trans_eq ?_
  rw [← Real.exp_mul]; congr 1; field_simp [hn₀.ne']

private lemma setIntegral_ext_le_full_sub_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M ε : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 4 * n₀ ≤ n) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n =
      (∫ t : ℝ, ‖charFun (P.map X) t‖ ^ n) -
        ∫ t in {t : ℝ | |t| < ε}, ‖charFun (P.map X) t‖ ^ n := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hint := (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM (by omega : 2 * n₀ ≤ n)).1
  have hm : MeasurableSet {t : ℝ | |t| < ε} := measurableSet_lt (by fun_prop) measurable_const
  have hc : {t : ℝ | |t| < ε}ᶜ = {t : ℝ | ε ≤ |t|} := by ext t; simp [not_lt]
  have hadd := integral_add_compl hm hint
  rw [hc] at hadd; linarith

private lemma setIntegral_ext_le_stepC_stepA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ n k : ℕ} {M ε : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hk16 : 16 * n₀ ≤ k) (hkn : k ≤ n) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
      (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * (4 * Real.pi * M / Real.sqrt (2 * n)) *
        Real.exp (-((n - k : ℕ) * ε ^ 2 /
          ((if 3 ≤ M then (192 : ℝ) else 435) * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hX hvar hM)
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hint_n :=
    (integrable_norm_charFun_pow_of_normalizedSumLaw hX.aemeasurable hM (n := n) (by omega)).1
  have hint_k :=
    (integrable_norm_charFun_pow_of_normalizedSumLaw hX.aemeasurable hM (n := k) (by omega)).1
  set δ : ℝ := charFunSupAway (P.map X) ε
  have hδ_nn : 0 ≤ δ := charFunSupAway_nonneg _ _
  have hpt : ∀ t ∈ {t : ℝ | ε ≤ |t|},
      ‖charFun (P.map X) t‖ ^ n ≤ δ ^ (n - k) * ‖charFun (P.map X) t‖ ^ k := fun t ht ↦ by
    conv_lhs => rw [show n = (n - k) + k by omega, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_charFunSupAway ht) _) (by positivity)
  have hstepA := integral_norm_charFun_rpow_stepA hX.aemeasurable hM (by omega : 4 * n₀ ≤ k)
  simp only [not_lt.mpr hk16, ↓reduceIte] at hstepA
  have hstat := charFunSupAway_tight_statuljavicus hX hvar hM hε hε1
  have hδ_pow : δ ^ (n - k) ≤ Real.exp (-((n - k : ℕ) * ε ^ 2 /
      ((if 3 ≤ M then (192 : ℝ) else 435) * (n₀ : ℝ) * M ^ 2))) := by
    refine (pow_le_pow_left₀ hδ_nn hstat (n - k)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hk_eq : (0.9790 : ℝ) * (4 * Real.pi * M / Real.sqrt (2 * k)) =
      (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * (4 * Real.pi * M / Real.sqrt (2 * n)) := by
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [hk_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
  have hfull : ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
      δ ^ (n - k) * ((0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) *
        (4 * Real.pi * M / Real.sqrt (2 * n))) := by
    calc ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n
        ≤ ∫ t in {t : ℝ | ε ≤ |t|}, δ ^ (n - k) * ‖charFun (P.map X) t‖ ^ k :=
          setIntegral_mono_on hint_n.integrableOn (hint_k.const_mul _).integrableOn
            (measurableSet_le measurable_const (by fun_prop)) hpt
      _ = δ ^ (n - k) * ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ k :=
          integral_const_mul _ _
      _ ≤ δ ^ (n - k) * ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ_nn _)
          conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
          exact setIntegral_mono_set hint_k.integrableOn (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall (Set.subset_univ _))
      _ ≤ δ ^ (n - k) * ((0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) *
            (4 * Real.pi * M / Real.sqrt (2 * n))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ_nn _)
          simpa only [← hk_eq] using hstepA
  refine hfull.trans ?_
  exact (mul_le_mul_of_nonneg_right hδ_pow (by positivity)).trans_eq (mul_comm _ _)

/-- **Corollary 3.3 (`main.tex` line 684, Equation (3.4))**:
if `Var(X) = 1`, `MemLp X 2 P`, `(normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M`,
`0 < ε ≤ 1`, and `n ≥ 4 * n₀`, then
`∫ t in {t | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤`
`(4 * π * M / √(2 * n)) * exp (-(n * ε^2 / (5200 * n₀ * M^2)))`. -/
theorem setIntegral_norm_charFun_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ n : ℕ} {M ε : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 4 * n₀ ≤ n) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
      (4 * Real.pi * M / Real.sqrt (2 * n)) *
        Real.exp (-((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2))) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_low := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hX hvar hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_low
  have hM2_low : 1 / 12 ≤ M ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hM_low 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hint_n :=
    (integrable_norm_charFun_pow_of_normalizedSumLaw hX.aemeasurable hM (n := n) (by omega)).1
  set P0 : ℝ := 4 * Real.pi * M / Real.sqrt (2 * n)
  have hP0_pos : 0 < P0 := by positivity
  set u : ℝ := (n : ℝ) * ε ^ 2 / ((n₀ : ℝ) * M ^ 2)
  have hu_pos : 0 < u := by positivity
  have hexp_eq : -((n : ℝ) * ε ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)) = -(u / 5200) := by
    dsimp only [u]; ring
  rw [hexp_eq]
  have hext_le_full : ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
      ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ n := by
    conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
    exact setIntegral_mono_set hint_n.integrableOn (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall (Set.subset_univ _))
  by_cases hu26 : u ≤ 26
  · have hstepA := integral_norm_charFun_rpow_stepA hX.aemeasurable hM hn
    have hcoeff : (if n < 16 * n₀ then (0.995 : ℝ) else 0.9790) ≤ 0.995 := by
      split_ifs <;> norm_num
    have hexp_lo : (0.995 : ℝ) ≤ Real.exp (-(u / 5200)) :=
      (by linarith : (0.995 : ℝ) ≤ -(u / 5200) + 1).trans (Real.add_one_le_exp _)
    exact hext_le_full.trans (hstepA.trans (((mul_le_mul_of_nonneg_right hcoeff
      hP0_pos.le).trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hexp_lo hP0_pos.le)))
  · push Not at hu26
    have hnε2 : 1 < (n : ℝ) * ε ^ 2 := by
      have hu_mul : 26 * ((n₀ : ℝ) * M ^ 2) < (n : ℝ) * ε ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp hu26
      have hn01 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
      nlinarith only [hu_mul, hM2_low, hn01]
    have hinv_lt_ε : 1 / Real.sqrt n < ε := by
      have hsq1 : (1 / Real.sqrt n) ^ 2 < ε ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, div_lt_iff₀ hn_pos]; linarith
      nlinarith only [hsq1, hε, Real.sqrt_pos.mpr hn_pos]
    have hmin_eq : min ε (1 / Real.sqrt n) = 1 / Real.sqrt n := min_eq_right hinv_lt_ε.le
    have hstepB := setIntegral_norm_charFun_rpow_ball_ge hX hvar hM hε hn
    rw [hmin_eq] at hstepB
    have hball_eq : (5 / 3 : ℝ) * (1 / Real.sqrt n) =
        (5 * Real.sqrt 2 / (12 * Real.pi * M)) * P0 := by
      dsimp only [P0]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      calc (5 / 3 : ℝ) * (1 / Real.sqrt n)
          = (5 * Real.sqrt 2 / (12 * Real.pi * M)) *
              (4 * Real.pi * M / (Real.sqrt 2 * Real.sqrt n)) := by
            field_simp [hM_pos.ne', Real.pi_ne_zero, hsq2.ne', hsqn.ne']; norm_num
        _ = (5 * Real.sqrt 2 / (12 * Real.pi * M)) * (4 * Real.pi * M / Real.sqrt (2 * n)) := by
            rw [Real.sqrt_mul zero_le_two]
    have hstepA_sub_B : ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map X) t‖ ^ n ≤
        ((if n < 16 * n₀ then (0.995 : ℝ) else 0.9790) -
          5 * Real.sqrt 2 / (12 * Real.pi * M)) * P0 := by
      rw [setIntegral_ext_le_full_sub_ball hX.aemeasurable hM hn]
      have hstepA := integral_norm_charFun_rpow_stepA hX.aemeasurable hM hn
      linarith only [hstepA, hstepB, hball_eq]
    by_cases hn16 : n < 16 * n₀
    · simp only [hn16, ↓reduceIte] at hstepA_sub_B
      have hu_ub : u ≤ 16 / M ^ 2 := by
        have hn_lt : (n : ℝ) ≤ 16 * n₀ := by exact_mod_cast hn16.le
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
        dsimp only [u]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (n : ℝ) * ε ^ 2 * M ^ 2 ≤ 16 * n₀ * 1 * M ^ 2 := by gcongr
          _ = 16 * ((n₀ : ℝ) * M ^ 2) := by ring
      have hexp_lo : 1 - 1 / (325 * M ^ 2) ≤ Real.exp (-(u / 5200)) := by
        have h1 : 1 - 1 / (325 * M ^ 2) ≤ -(u / 5200) + 1 := by
          have : u / 5200 ≤ 1 / (325 * M ^ 2) := by
            calc u / 5200 ≤ (16 / M ^ 2) / 5200 := by gcongr
              _ = 1 / (325 * M ^ 2) := by ring
          linarith
        exact h1.trans (Real.add_one_le_exp _)
      have hcmp : 0.995 - 5 * Real.sqrt 2 / (12 * Real.pi * M) ≤ 1 - 1 / (325 * M ^ 2) := by
        have h1 : 1 / (325 * M ^ 2) ≤ 5 * Real.sqrt 2 / (12 * Real.pi * M) := by
          have hsq2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
          have hpi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
          have hsq3 : Real.sqrt 3 ≤ 1.7321 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hM_num : (0.2886 : ℝ) ≤ M := by
            have hinv : (0.2886 : ℝ) ≤ 1 / (2 * Real.sqrt 3) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith only [hsq3]
            exact hinv.trans hM_low
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hnum : (12 : ℝ) * 3.1416 ≤ 325 * (5 * 1.414) * 0.2886 := by norm_num
          nlinarith only [hnum, hsq2, hpi, hM_num, Real.pi_pos]
        linarith
      exact hstepA_sub_B.trans ((mul_le_mul_of_nonneg_right (hcmp.trans hexp_lo)
        hP0_pos.le).trans_eq (mul_comm _ _))
    · simp only [hn16, ↓reduceIte] at hstepA_sub_B
      by_cases hM3 : M < 3
      · by_cases hu440 : u ≤ 440
        · have hsub_le : 0.9790 - 5 * Real.sqrt 2 / (12 * Real.pi * M) ≤ 0.9166 := by
            have hsq2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
            have hpi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
            have hlo : (0.0624 : ℝ) ≤ 5 * Real.sqrt 2 / (12 * Real.pi * M) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : (0.0624 : ℝ) * (12 * 3.1416 * 3) ≤ 5 * 1.414 := by norm_num
              have h2 : 12 * Real.pi * M ≤ 12 * 3.1416 * 3 := by
                have := mul_le_mul hpi hM3.le hM_pos.le (by norm_num); nlinarith
              nlinarith only [h1, h2, hsq2]
            linarith
          have hexp_lo : (0.9166 : ℝ) ≤ Real.exp (-(u / 5200)) := by
            have hu_le : u / 5200 ≤ 11 / 130 := by linarith
            have heb := Real.exp_bound (x := (11 / 130 : ℝ))
              (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 2) (by norm_num)
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 130)] at heb
            norm_num [Finset.sum_range_succ, Nat.factorial] at heb
            have hexp_up : Real.exp (11 / 130) ≤ (0.9166 : ℝ)⁻¹ := by
              have hle := (abs_sub_le_iff.mp heb).1
              linarith
            have hinv : (0.9166 : ℝ) ≤ (Real.exp (11 / 130))⁻¹ :=
              (le_inv_comm₀ (by positivity) (Real.exp_pos _)).mpr hexp_up
            rw [← Real.exp_neg] at hinv
            exact hinv.trans (Real.exp_le_exp.mpr (by linarith))
          exact hstepA_sub_B.trans ((mul_le_mul_of_nonneg_right (hsub_le.trans hexp_lo)
            hP0_pos.le).trans_eq (mul_comm _ _))
        · push Not at hu440
          have hn110 : 110 * n₀ < 3 * n := by
            have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
            have hu_gt : 440 * ((n₀ : ℝ) * M ^ 2) < (n : ℝ) * ε ^ 2 :=
              (lt_div_iff₀ (by positivity)).mp hu440
            have hn_gt : (110 : ℝ) * n₀ < 3 * n := by nlinarith only [hu_gt, hε2, hM2_low, hn₀_pos]
            exact_mod_cast hn_gt
          let k : ℕ := (7 * n) / 10
          have hk16 : 16 * n₀ ≤ k := by dsimp only [k]; omega
          have hkn : k ≤ n := by dsimp only [k]; omega
          have hstepC := setIntegral_ext_le_stepC_stepA hX hvar hM hε hε1 hk16 hkn
          simp only [not_le.mpr hM3, ↓reduceIte] at hstepC
          have hk_ge : (67 : ℝ) * n ≤ 100 * k := by
            have hnat : 67 * n ≤ 100 * k := by dsimp only [k]; omega
            exact_mod_cast hnat
          have hnk_ge : (3 : ℝ) * n ≤ 10 * ((n - k : ℕ) : ℝ) := by
            have hnat : 3 * n ≤ 10 * (n - k) := by dsimp only [k]; omega
            exact_mod_cast hnat
          have hnk_real : ((n - k : ℕ) : ℝ) * ε ^ 2 / (435 * (n₀ : ℝ) * M ^ 2) ≥
              (0.3 : ℝ) / 435 * u := by
            have h3 : (0.3 : ℝ) * n ≤ ((n - k : ℕ) : ℝ) := by linarith
            dsimp only [u]
            calc (0.3 : ℝ) / 435 * ((n : ℝ) * ε ^ 2 / ((n₀ : ℝ) * M ^ 2))
                = ((0.3 : ℝ) * n) * ε ^ 2 / (435 * (n₀ : ℝ) * M ^ 2) := by ring
              _ ≤ ((n - k : ℕ) : ℝ) * ε ^ 2 / (435 * (n₀ : ℝ) * M ^ 2) := by gcongr
          have hpref : (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) ≤
              Real.exp (((0.3 : ℝ) / 435 - 1 / 5200) * u) := by
            set y : ℝ := ((0.3 : ℝ) / 435 - 1 / 5200) * u
            have hy_lo : (0.3 / 435 - 1 / 5200) * 440 ≤ y := by
              dsimp only [y]; nlinarith only [hu440]
            have hexp_ge : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            have hnk_rat : (n : ℝ) / k ≤ 100 / 67 := by
              rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
            have hsq_cmp : (0.9790 * Real.sqrt ((n : ℝ) / k)) ^ 2 ≤ (1 + y) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have hnum1 : (0.9790 : ℝ) ^ 2 * (100 / 67) ≤
                  (1 + (0.3 / 435 - 1 / 5200 : ℝ) * 440) ^ 2 := by norm_num
              have hnum2 : (1 + (0.3 / 435 - 1 / 5200 : ℝ) * 440) ^ 2 ≤ (1 + y) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 2
              exact (mul_le_mul_of_nonneg_left hnk_rat (by positivity)).trans (hnum1.trans hnum2)
            exact (le_of_sq_le_sq hsq_cmp (by positivity)).trans hexp_ge
          refine hstepC.trans ?_
          change (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
            Real.exp (-(((n - k : ℕ) : ℝ) * ε ^ 2 / (435 * (n₀ : ℝ) * M ^ 2))) ≤
            P0 * Real.exp (-(u / 5200))
          calc (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
                Real.exp (-(((n - k : ℕ) : ℝ) * ε ^ 2 / (435 * (n₀ : ℝ) * M ^ 2)))
              ≤ (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
                  Real.exp (-((0.3 : ℝ) / 435 * u)) := by
                gcongr
            _ = P0 * ((0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) *
                  Real.exp (-((0.3 : ℝ) / 435 * u))) := by ring
            _ ≤ P0 * (Real.exp (((0.3 : ℝ) / 435 - 1 / 5200) * u) *
                  Real.exp (-((0.3 : ℝ) / 435 * u))) := by gcongr
            _ = P0 * Real.exp (-(u / 5200)) := by
                rw [← Real.exp_add]; congr 2; ring
      · push Not at hM3
        by_cases hu108 : u ≤ 108
        · have hstepA := integral_norm_charFun_rpow_stepA hX.aemeasurable hM hn
          simp only [hn16, ↓reduceIte] at hstepA
          have hexp_lo : (0.9790 : ℝ) ≤ Real.exp (-(u / 5200)) := by
            have hu_le : u / 5200 ≤ 27 / 1300 := by linarith
            have heb := Real.exp_bound_div_one_sub_of_interval (x := (27 / 1300 : ℝ))
              (by norm_num) (by norm_num)
            have hinv : (0.9790 : ℝ) ≤ (Real.exp (27 / 1300))⁻¹ := by
              rw [le_inv_comm₀ (by positivity) (Real.exp_pos _)]
              exact heb.trans (by norm_num)
            rw [← Real.exp_neg] at hinv
            exact hinv.trans (Real.exp_le_exp.mpr (by linarith))
          exact hext_le_full.trans (hstepA.trans ((mul_le_mul_of_nonneg_left hexp_lo
            hP0_pos.le).trans_eq' (by dsimp only [P0]; ring)))
        · push Not at hu108
          have hn972 : 972 * n₀ < n := by
            have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
            have hM2_9 : 9 ≤ M ^ 2 := by nlinarith only [hM3]
            have hu_gt : 108 * ((n₀ : ℝ) * M ^ 2) < (n : ℝ) * ε ^ 2 :=
              (lt_div_iff₀ (by positivity)).mp hu108
            have hn_gt : (972 : ℝ) * n₀ < n := by nlinarith only [hu_gt, hε2, hM2_9, hn₀_pos]
            exact_mod_cast hn_gt
          let k : ℕ := (88 * n) / 100
          have hk16 : 16 * n₀ ≤ k := by dsimp only [k]; omega
          have hkn : k ≤ n := by dsimp only [k]; omega
          have hstepC := setIntegral_ext_le_stepC_stepA hX hvar hM hε hε1 hk16 hkn
          simp only [hM3, ↓reduceIte] at hstepC
          have hk_ge : (878 : ℝ) * n ≤ 1000 * k := by
            have hnat : 878 * n ≤ 1000 * k := by dsimp only [k]; omega
            exact_mod_cast hnat
          have hnk_ge : (12 : ℝ) * n ≤ 100 * ((n - k : ℕ) : ℝ) := by
            have hnat : 12 * n ≤ 100 * (n - k) := by dsimp only [k]; omega
            exact_mod_cast hnat
          have hnk_real : ((n - k : ℕ) : ℝ) * ε ^ 2 / (192 * (n₀ : ℝ) * M ^ 2) ≥
              (0.12 : ℝ) / 192 * u := by
            have h12 : (0.12 : ℝ) * n ≤ ((n - k : ℕ) : ℝ) := by linarith
            dsimp only [u]
            calc (0.12 : ℝ) / 192 * ((n : ℝ) * ε ^ 2 / ((n₀ : ℝ) * M ^ 2))
                = ((0.12 : ℝ) * n) * ε ^ 2 / (192 * (n₀ : ℝ) * M ^ 2) := by ring
              _ ≤ ((n - k : ℕ) : ℝ) * ε ^ 2 / (192 * (n₀ : ℝ) * M ^ 2) := by gcongr
          have hpref : (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) ≤
              Real.exp (((0.12 : ℝ) / 192 - 1 / 5200) * u) := by
            set y : ℝ := ((0.12 : ℝ) / 192 - 1 / 5200) * u
            set y₀ : ℝ := ((0.12 : ℝ) / 192 - 1 / 5200) * 108
            have hy_lo : y₀ ≤ y := by dsimp only [y, y₀]; nlinarith only [hu108]
            have hy0 : 0 ≤ y₀ := by dsimp only [y₀]; norm_num
            have hexp_ge : 1 + y₀ + y₀ ^ 2 / 2 ≤ Real.exp y := by
              have hs := Real.sum_le_exp_of_nonneg hy0 3
              norm_num [Finset.sum_range_succ, Nat.factorial, y₀] at hs
              have hnum_y : 1 + y₀ + y₀ ^ 2 / 2 ≤ (56666249 / 54080000 : ℝ) := by
                dsimp only [y₀]; norm_num
              have hexp_mono := Real.exp_le_exp.mpr hy_lo
              dsimp only [y₀] at hs hexp_mono; linarith
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            have hnk_rat : (n : ℝ) / k ≤ 1000 / 878 := by
              rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
            have hsq_cmp : (0.9790 * Real.sqrt ((n : ℝ) / k)) ^ 2 ≤
                (1 + y₀ + y₀ ^ 2 / 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have hnum1 : (0.9790 : ℝ) ^ 2 * (1000 / 878) ≤
                  (1 + y₀ + y₀ ^ 2 / 2) ^ 2 := by dsimp only [y₀]; norm_num
              exact (mul_le_mul_of_nonneg_left hnk_rat (by positivity)).trans hnum1
            exact (le_of_sq_le_sq hsq_cmp (by positivity)).trans hexp_ge
          refine hstepC.trans ?_
          change (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
            Real.exp (-(((n - k : ℕ) : ℝ) * ε ^ 2 / (192 * (n₀ : ℝ) * M ^ 2))) ≤
            P0 * Real.exp (-(u / 5200))
          calc (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
                Real.exp (-(((n - k : ℕ) : ℝ) * ε ^ 2 / (192 * (n₀ : ℝ) * M ^ 2)))
              ≤ (0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) * P0 *
                  Real.exp (-((0.12 : ℝ) / 192 * u)) := by
                gcongr
            _ = P0 * ((0.9790 : ℝ) * Real.sqrt ((n : ℝ) / k) *
                  Real.exp (-((0.12 : ℝ) / 192 * u))) := by ring
            _ ≤ P0 * (Real.exp (((0.12 : ℝ) / 192 - 1 / 5200) * u) *
                  Real.exp (-((0.12 : ℝ) / 192 * u))) := by gcongr
            _ = P0 * Real.exp (-(u / 5200)) := by
                rw [← Real.exp_add]; congr 2; ring

end Corollary33

end Papers.arxiv_2208_09534
