module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2201_09861.ExtremalCharFun

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.Compact

/-!
# Lattice Local Central Limit Theorem and Interval Asymptotics for `T_1(α) + ⋯ + T_n(α)`

This module establishes the unit-span lattice local central limit theorem for sums of independent
identically distributed Juškevičius extremal distributions `T_i(α)` when `1 / α ∉ ℕ`, the shifted
lattice local central limit theorem for the half-step rescaled arithmetic-progression laws when
`α = 1 / k` (`2 ≤ k`), and the unified centered-interval asymptotic
`√(2π n Var(T(α))) · P(T_1(α) + ⋯ + T_n(α) ∈ (-ℓ, ℓ]) → 2ℓ` for every `α ∈ (0, 1)` and `1 ≤ ℓ`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09861.satisfiesLatticeLocalCLTWith_juskeviciusIntMeasure_of_ne_inv_nat`:
  unit-span lattice local central limit theorem for non-reciprocal `α ∈ (0, 1)`.
* `Papers.arxiv_2201_09861.cexp_mul_charFun_map_add_div_two_arithProgIntMeasure`,
  `Papers.arxiv_2201_09861.tendsto_iSup_abs_sqrt_mul_arithProgIntMeasure_rescaled_sub_gaussian`:
  characteristic-function phase relation and uniform local central limit theorem for half-step
  rescaled arithmetic-progression laws `ν^k` (`2 ≤ k`).
* `Papers.arxiv_2201_09861.tendsto_sqrt_two_pi_variance_mul_juskeviciusMeasure_pi_sum_Ioc`:
  unified centered `(-ℓ, ℓ]` asymptotic `→ 2ℓ` across all `α ∈ (0, 1)` and `1 ≤ ℓ`.
* `Papers.arxiv_2201_09861.satisfiesLatticeLocalCLTWith_two_thirds_and_interval_limits`:
  concrete non-vacuity witness at `α = 1 / 2` and `α = 2 / 3` (`ℓ = 1`).

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 156–162, 321: Local Limit Theorem step for `T_1(α) + ⋯ + T_n(α)` both when `1 / α ∉ ℕ`
  and when `1 / α ∈ ℕ` via rescaled integer lattice variables.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology symmDiff

namespace Papers.arxiv_2201_09861

private lemma tendsto_setIntegral_tail_exp_neg_mul_sq_local {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) atTop (𝓝 0) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(a * s ^ 2))) :=
    (integrable_exp_neg_mul_sq ha).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hmeas : ∀ M : ℝ, MeasurableSet {s : ℝ | M ≤ |s|} := fun M ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hrewrite : (fun M : ℝ ↦ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(a * s ^ 2))) =
      fun M : ℝ ↦ ∫ s : ℝ, ({s : ℝ | M ≤ |s|}).indicator (fun s ↦ Real.exp (-(a * s ^ 2))) s := by
    ext M; exact (integral_indicator (hmeas M)).symm
  rw [hrewrite, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ Real.exp (-(a * s ^ 2)))
      (Filter.Eventually.of_forall fun M ↦ hint.aestronglyMeasurable.indicator (hmeas M))
      (Filter.Eventually.of_forall fun M ↦ ae_of_all _ fun s ↦ ?_) hint
      (ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s)]
    exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s
  · filter_upwards [eventually_gt_atTop |s|] with M hM
    exact (Set.indicator_of_notMem (show s ∉ {s : ℝ | M ≤ |s|} from not_le.mpr hM) _).symm

private lemma eventually_setIntegral_norm_charFun_pow_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ₀ c : ℝ} (hδ₀ : 0 < δ₀) (hc : 0 < c)
    (henv : ∀ t : ℝ, |t| ≤ δ₀ → ‖charFun ν t‖ ≤ Real.exp (-(c * t ^ 2)))
    (hstrict : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, t ≠ 0 → ‖charFun ν t‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) |
          M ≤ |s|},
        ‖charFun ν (s / Real.sqrt (n : ℝ))‖ ^ n ≤ ε := by
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos Real.pi_pos)
  have hδ_lt_pi : δ < Real.pi :=
    (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  set K : Set ℝ := Set.Icc (-Real.pi) (-δ) ∪ Set.Icc δ Real.pi
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨Real.pi, Or.inr ⟨hδ_lt_pi.le, le_rfl⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_charFun (μ := ν)).norm.continuousOn
  have ht₀_Icc : t₀ ∈ Set.Icc (-Real.pi) Real.pi := by
    rcases ht₀_mem with h1 | h2
    · exact ⟨h1.1, h1.2.trans (by linarith)⟩
    · exact ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩
  have ht₀_ne : t₀ ≠ 0 := by
    rcases ht₀_mem with h1 | h2
    · linarith [h1.2]
    · linarith [h2.1]
  set ρ : ℝ := ‖charFun ν t₀‖
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have hρ_lt_one : ρ < 1 := hstrict t₀ ht₀_Icc ht₀_ne
  obtain ⟨M₀, hM₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_setIntegral_tail_exp_neg_mul_sq_local hc))
      (ε / 2) (half_pos hε)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_gauss : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(c * s ^ 2)) ≤ ε / 2 := by
    have hdist := hM₀ M (le_max_left M₀ 1)
    rw [Real.dist_eq, sub_zero] at hdist
    exact ((le_abs_self _).trans_lt hdist).le
  have hhigh_zero :
      Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) ^ (1 : ℕ) * ρ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ_nonneg hρ_lt_one).const_mul
      (2 * Real.pi)
  have hhigh_small : ∀ᶠ n : ℕ in atTop, 2 * Real.pi * ((n : ℝ) * ρ ^ n) < ε / 2 := by
    simpa [pow_one] using hhigh_zero.eventually (gt_mem_nhds (half_pos hε))
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hhigh_small] with n hn hhigh_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set r : ℝ := Real.sqrt (n : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  have hr_le_n : r ≤ (n : ℝ) := by
    have hsq : r ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; nlinarith
    nlinarith [hr_pos]
  set B : Set ℝ := {s ∈ Set.Icc (-Real.pi * r) (Real.pi * r) | M ≤ |s|}
  set B₁ : Set ℝ := {s ∈ B | |s| ≤ δ * r}
  set B₂ : Set ℝ := {s ∈ B | δ * r < |s|}
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hB₂_meas : MeasurableSet B₂ :=
    hB_meas.inter (measurableSet_lt measurable_const continuous_abs.measurable)
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt.mpr hs1.2 hs2.2
  have hunion : B₁ ∪ B₂ = B := by
    ext s; simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ (le_or_gt |s| (δ * r)).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩)⟩
  let g : ℝ → ℝ := fun s ↦ ‖charFun ν (s / r)‖ ^ n
  have hg_cont : Continuous g :=
    ((continuous_charFun.comp (continuous_id.div_const r)).norm).pow n
  have hg_intB : IntegrableOn g B :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set fun _ (hs : _ ∈ B) ↦ hs.1
  have hsplit : ∫ s in B, g s = (∫ s in B₁, g s) + ∫ s in B₂, g s := by
    rw [← hunion, setIntegral_union hdisj hB₂_meas
      (hg_intB.mono_set fun _ (hs : _ ∈ B₁) ↦ hs.1) (hg_intB.mono_set fun _ (hs : _ ∈ B₂) ↦ hs.1)]
  have hB₁_bound : ∫ s in B₁, g s ≤ ε / 2 := by
    have hB₁_meas : MeasurableSet B₁ :=
      hB_meas.inter (measurableSet_le continuous_abs.measurable measurable_const)
    have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-(c * s ^ 2))) :=
      (integrable_exp_neg_mul_sq hc).congr (ae_of_all _ fun s ↦ by ring_nf)
    have hpt : ∀ s ∈ B₁, g s ≤ Real.exp (-(c * s ^ 2)) := fun s hs ↦ by
      have hsr : |s / r| ≤ δ₀ := by
        rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        exact hs.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le)
      calc ‖charFun ν (s / r)‖ ^ n
          ≤ (Real.exp (-(c * (s / r) ^ 2))) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (henv (s / r) hsr) n
        _ = Real.exp ((n : ℝ) * -(c * (s / r) ^ 2)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(c * s ^ 2)) := by
            congr 1; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    have hm1 := setIntegral_mono_on (hg_intB.mono_set fun _ (hs : _ ∈ B₁) ↦ hs.1)
      hexp_int.integrableOn hB₁_meas hpt
    have hm2 : ∫ s in B₁, Real.exp (-(c * s ^ 2)) ≤
        ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-(c * s ^ 2)) :=
      setIntegral_mono_set hexp_int.integrableOn (ae_of_all _ fun s ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ (hs : _ ∈ B₁) ↦ hs.1.2)
    exact (hm1.trans hm2).trans hM_gauss
  have hB₂_bound : ∫ s in B₂, g s ≤ ε / 2 := by
    have hpt : ∀ s ∈ B₂, g s ≤ ρ ^ n := fun s hs ↦ by
      have hmemK : s / r ∈ K := by
        have hlo : -Real.pi ≤ s / r := (le_div_iff₀ hr_pos).mpr hs.1.1.1
        have hhi : s / r ≤ Real.pi := (div_le_iff₀ hr_pos).mpr hs.1.1.2
        have habs : δ < |s / r| := by
          rw [abs_div, abs_of_pos hr_pos, lt_div_iff₀ hr_pos]
          exact hs.2
        rcases le_or_gt 0 (s / r) with hpos | hneg_sr
        · rw [abs_of_nonneg hpos] at habs
          exact Or.inr ⟨habs.le, hhi⟩
        · rw [abs_of_neg hneg_sr] at habs
          exact Or.inl ⟨hlo, by linarith⟩
      exact pow_le_pow_left₀ (norm_nonneg (charFun ν (s / r)))
        (isMaxOn_iff.mp ht₀_max (s / r) hmemK) n
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ρ ^ n) (Set.Icc (-Real.pi * r) (Real.pi * r)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hm1 := setIntegral_mono_on (hg_intB.mono_set fun _ (hs : _ ∈ B₂) ↦ hs.1)
      (hconst_int.mono_set fun _ (hs : _ ∈ B₂) ↦ hs.1.1) hB₂_meas hpt
    have hm2 : ∫ _ in B₂, ρ ^ n ≤
        ∫ _ in Set.Icc (-Real.pi * r) (Real.pi * r), ρ ^ n :=
      setIntegral_mono_set hconst_int (ae_of_all _ fun _ ↦ pow_nonneg hρ_nonneg n)
        (Filter.Eventually.of_forall fun _ (hs : _ ∈ B₂) ↦ hs.1.1)
    have hval : ∫ _ in Set.Icc (-Real.pi * r) (Real.pi * r), ρ ^ n =
        (2 * Real.pi * r) * ρ ^ n := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by nlinarith [Real.pi_pos, hr_pos]),
        smul_eq_mul]
      ring
    have hle_n : (2 * Real.pi * r) * ρ ^ n ≤ 2 * Real.pi * ((n : ℝ) * ρ ^ n) := by
      calc (2 * Real.pi * r) * ρ ^ n ≤ (2 * Real.pi * (n : ℝ)) * ρ ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_le_n (by positivity)) (pow_nonneg hρ_nonneg n)
        _ = 2 * Real.pi * ((n : ℝ) * ρ ^ n) := by ring
    exact ((hm1.trans hm2).trans_eq hval).trans (hle_n.trans hhigh_n.le)
  linarith

private lemma charFun_infinitePi_sum_range {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (n : ℕ) (t : ℝ) :
    charFun
        ((Measure.infinitePi (fun _ : ℕ ↦ μ)).map
          (fun ω : ℕ → ℤ ↦ ((∑ j ∈ Finset.range n, ω j : ℤ) : ℝ))) t =
      charFun (μ.map (Int.cast : ℤ → ℝ)) t ^ n := by
  set P : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → ℤ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hX_meas : ∀ j : ℕ, Measurable (X j) := fun j ↦
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_pi_apply j)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (z : ℤ) ↦ (z : ℝ))
      (fun _ ↦ measurable_of_countable _)
  have hfun_eq :
      (fun ω : ℕ → ℤ ↦ ((∑ j ∈ Finset.range n, ω j : ℤ) : ℝ)) =
        fun ω ↦ ∑ j ∈ Finset.range n, X j ω := by
    ext ω; simp [X, Int.cast_sum]
  rw [hfun_eq, congrFun ((hindep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun j _ ↦ (hX_meas j).aemeasurable)) t, Finset.prod_apply]
  have hterm : ∀ j ∈ Finset.range n,
      charFun (P.map (X j)) t = charFun (μ.map (Int.cast : ℤ → ℝ)) t := fun j _ ↦ by
    have hmap : P.map (X j) = μ.map (Int.cast : ℤ → ℝ) := by
      calc P.map (X j)
          = (P.map (fun ω : ℕ → ℤ ↦ ω j)).map (Int.cast : ℤ → ℝ) :=
            (Measure.map_map (measurable_of_countable _) (measurable_pi_apply j)).symm
        _ = μ.map (Int.cast : ℤ → ℝ) := by
            rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) j]
    rw [hmap]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- **Lattice Local Central Limit Theorem for non-reciprocal `T(α)`**: for every `α ∈ (0, 1)` not
of the form `1 / k` (`k ≥ 1`), the i.i.d. partial sums `S_n = ∑_{j < n} ω_j` under
`Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure α)` satisfy the unit-span lattice local
central limit theorem with variance `variance id (juskeviciusMeasure α)`. -/
theorem satisfiesLatticeLocalCLTWith_juskeviciusIntMeasure_of_ne_inv_nat {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hne : ∀ k : ℕ, 1 ≤ k → α ≠ 1 / (k : ℝ)) :
    SatisfiesLatticeLocalCLTWith
      (Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure α))
      (fun n (ω : ℕ → ℤ) ↦ ∑ j ∈ Finset.range n, ω j)
      (variance id (juskeviciusMeasure α)) := by
  have : IsProbabilityMeasure (juskeviciusIntMeasure α) :=
    isProbabilityMeasure_juskeviciusIntMeasure hα.1
  have : IsProbabilityMeasure (juskeviciusMeasure α) :=
    isProbabilityMeasure_juskeviciusMeasure hα.1
  have hv : 0 < variance id (juskeviciusMeasure α) :=
    (variance_juskeviciusMeasure_pos_iff ⟨hα.1, hα.2.le⟩).mpr hα
  obtain ⟨B, hB⟩ := ae_abs_le_juskeviciusMeasure ⟨hα.1, hα.2.le⟩
  obtain ⟨δ₀, hδ₀, henv⟩ :=
    exists_pos_norm_charFun_le_exp_neg_variance_div_four
      (map_neg_juskeviciusMeasure α) hB hv
  have hS_meas : ∀ n : ℕ, Measurable (fun ω : ℕ → ℤ ↦ ∑ j ∈ Finset.range n, ω j) :=
    fun n ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  refine satisfiesLatticeLocalCLTWith_of_charFun_and_tail hS_meas hv ?_ ?_
  · intro s
    refine (tendsto_charFun_pow_div_sqrt (map_neg_juskeviciusMeasure α) hB hv s).congr fun n ↦ ?_
    rw [charFun_infinitePi_sum_range, juskeviciusMeasure_def]
  · intro ε hε
    have henv' : ∀ t : ℝ, |t| ≤ δ₀ →
        ‖charFun (juskeviciusMeasure α) t‖ ≤
          Real.exp (-((variance id (juskeviciusMeasure α) / 4) * t ^ 2)) := by
      intro t ht
      simpa [neg_mul] using henv t ht
    obtain ⟨M, hM_pos, htail⟩ :=
      eventually_setIntegral_norm_charFun_pow_le hδ₀ (by positivity) henv'
        (fun t ht ht0 ↦ norm_charFun_juskeviciusMeasure_lt_one_of_ne_inv_nat hα hne ht ht0) hε
    refine ⟨M, hM_pos, htail.mono fun n hn ↦ ?_⟩
    refine (le_of_eq ?_).trans hn
    refine setIntegral_congr_fun
      (measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable))
      fun s _ ↦ ?_
    rw [charFun_infinitePi_sum_range, norm_pow, juskeviciusMeasure_def]

/-- Exact phase-shift relation between the half-step rescaled arithmetic-progression law
`Y = (Z + (k - 1)) / 2` and the centered law `arithProgMeasure k` (`1 ≤ k`):
`exp (-i t (k - 1) / 2) * charFun Y t = charFun (arithProgMeasure k) (t / 2)`. -/
theorem cexp_mul_charFun_map_add_div_two_arithProgIntMeasure {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) * (((k : ℝ) - 1) / 2 : ℂ)) *
        charFun (((arithProgIntMeasure k).map (fun z : ℤ ↦ (z + ((k : ℤ) - 1)) / 2)).map
          (Int.cast : ℤ → ℝ)) t =
      charFun (arithProgMeasure k) (t / 2) := by
  have : IsProbabilityMeasure (arithProgIntMeasure k) :=
    isProbabilityMeasure_arithProgIntMeasure hk
  let step : ℤ → ℤ := fun z ↦ (z + ((k : ℤ) - 1)) / 2
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable step),
    charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    ← integral_const_mul, arithProgMeasure_def, charFun_apply_real,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hae : ∀ᵐ z ∂arithProgIntMeasure k, z ∈ arithProgSupport k := by
    rw [ae_iff]; exact arithProgIntMeasure_compl_support k
  refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
  obtain ⟨_, _, hdvd⟩ := mem_arithProgSupport_iff_bounds_and_dvd.mp hz
  have hdiv_eq : 2 * step z = z + ((k : ℤ) - 1) := by
    dsimp only [step]
    have hdvd' : 2 ∣ (z + ((k : ℤ) - 1)) := by
      simpa [add_sub_assoc] using hdvd
    exact Int.mul_ediv_cancel' hdvd'
  have hcast : ((step z : ℝ) : ℂ) = (((z : ℝ) + ((k : ℝ) - 1)) / 2 : ℂ) := by
    have hreal : 2 * (step z : ℝ) = (z : ℝ) + ((k : ℝ) - 1) := by exact_mod_cast hdiv_eq
    have hreal' : (step z : ℝ) = ((z : ℝ) + ((k : ℝ) - 1)) / 2 := by linarith
    exact_mod_cast hreal'
  dsimp only [Function.comp_def]
  rw [hcast, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Uniform shifted lattice local central limit theorem for the half-step rescaled sums
`Y_n = ∑_{j < n} (ω_j + (k - 1)) / 2` under
`Measure.infinitePi (fun _ : ℕ ↦ arithProgIntMeasure k)` (`2 ≤ k`), with mean
`n * (k - 1) / 2` and variance `variance id (arithProgMeasure k) / 4`. -/
theorem tendsto_iSup_abs_sqrt_mul_arithProgIntMeasure_rescaled_sub_gaussian {k : ℕ} (hk : 2 ≤ k) :
    let P : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ arithProgIntMeasure k)
    let Y : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ ∑ j ∈ Finset.range n, (ω j + ((k : ℤ) - 1)) / 2
    let v : ℝ := variance id (arithProgMeasure k)
    Tendsto (fun n : ℕ ↦ ⨆ y : ℤ,
      |Real.sqrt (n : ℝ) * P.real {ω | Y n ω = y} -
        (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4)))|)
      atTop (𝓝 0) := by
  intro P Y v
  have hk1 : 1 ≤ k := by omega
  have : IsProbabilityMeasure (arithProgIntMeasure k) :=
    isProbabilityMeasure_arithProgIntMeasure hk1
  have : IsProbabilityMeasure (arithProgMeasure k) :=
    isProbabilityMeasure_arithProgMeasure hk1
  have : IsProbabilityMeasure P := inferInstance
  let step : ℤ → ℤ := fun z ↦ (z + ((k : ℤ) - 1)) / 2
  let μ_step : Measure ℤ := (arithProgIntMeasure k).map step
  have : IsProbabilityMeasure μ_step :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable step).aemeasurable).mpr
      inferInstance
  let ν_step : Measure ℝ := μ_step.map (Int.cast : ℤ → ℝ)
  have : IsProbabilityMeasure ν_step :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  have hv_pos : 0 < v := by
    dsimp only [v]
    rw [variance_id_arithProgMeasure hk1]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hv4_pos : 0 < v / 4 := by positivity
  have hα_mem : 1 / (k : ℝ) ∈ Set.Ioo 0 1 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    exact ⟨by positivity, (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))⟩
  obtain ⟨B, hB⟩ := ae_abs_le_juskeviciusMeasure ⟨hα_mem.1, hα_mem.2.le⟩
  rw [juskeviciusMeasure_inv_nat hk1] at hB
  obtain ⟨δ₀, hδ₀, henv₀⟩ :=
    exists_pos_norm_charFun_le_exp_neg_variance_div_four
      (map_neg_arithProgMeasure k) hB hv_pos
  have hnorm_step : ∀ t : ℝ, ‖charFun ν_step t‖ = ‖charFun (arithProgMeasure k) (t / 2)‖ := by
    intro t
    have hphase := cexp_mul_charFun_map_add_div_two_arithProgIntMeasure hk1 t
    have hunit : ‖Complex.exp (-Complex.I * (t : ℂ) * (((k : ℝ) - 1) / 2 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) * (((k : ℝ) - 1) / 2 : ℂ) =
          ((-(t * (((k : ℝ) - 1) / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hn := congrArg norm hphase
    rwa [norm_mul, hunit, one_mul] at hn
  have henv_step : ∀ t : ℝ, |t| ≤ 2 * δ₀ →
      ‖charFun ν_step t‖ ≤ Real.exp (-((v / 16) * t ^ 2)) := fun t ht ↦ by
    rw [hnorm_step t]
    have ht2 : |t / 2| ≤ δ₀ := by rw [abs_div, abs_two]; linarith
    refine (henv₀ (t / 2) ht2).trans_eq ?_
    congr 1; dsimp only [v]; ring
  have hchar_Y : ∀ (n : ℕ) (t : ℝ),
      charFun (P.map (fun ω ↦ (Y n ω : ℝ))) t = charFun ν_step t ^ n := by
    intro n t
    have hmap_inf :
        P.map (fun (ω : ℕ → ℤ) (j : ℕ) ↦ step (ω j)) =
          Measure.infinitePi (fun _ : ℕ ↦ μ_step) :=
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ arithProgIntMeasure k)
        (fun _ ↦ measurable_of_countable step)
    have hcomp :
        P.map (fun ω : ℕ → ℤ ↦ (Y n ω : ℝ)) =
          (Measure.infinitePi (fun _ : ℕ ↦ μ_step)).map
            (fun η : ℕ → ℤ ↦ ((∑ j ∈ Finset.range n, η j : ℤ) : ℝ)) := by
      rw [← hmap_inf]
      exact (Measure.map_map
        ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))
        (measurable_pi_iff.mpr fun j ↦
          (measurable_of_countable step).comp (measurable_pi_apply j))).symm
    rw [hcomp, charFun_infinitePi_sum_range]
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_of_countable step).comp (measurable_pi_apply j)
  -- Pointwise-uniform error bound for `n ≥ 1` and all `y : ℤ`
  have herr_bound : ∀ {n : ℕ}, 1 ≤ n → ∀ y : ℤ,
      |Real.sqrt (n : ℝ) * P.real {ω | Y n ω = y} -
          (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
            Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
              (2 * (n : ℝ) * (v / 4)))| ≤
        (2 * Real.pi)⁻¹ *
          (∫ s in Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)),
            ‖charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ)) ^ n -
              Complex.exp (-(((v / 4) * s ^ 2 / 2 : ℝ) : ℂ))‖) +
        (2 * Real.pi)⁻¹ *
          ∫ s in (Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))ᶜ,
            Real.exp (-((v / 4) * s ^ 2 / 2)) := by
    intro n hn y
    set r : ℝ := Real.sqrt (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
    set u : ℝ := ((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) / r
    set e : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))
    set ψ : ℝ → ℂ := fun s ↦ charFun (arithProgMeasure k) ((s / 2) / r) ^ n
    set g : ℝ → ℂ := fun s ↦ Complex.exp (-(((v / 4) * s ^ 2 / 2 : ℝ) : ℂ))
    have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s ↦ by
      dsimp only [e]
      rw [show -Complex.I * (s : ℂ) * (u : ℂ) = (((-(s * u)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-((v / 4) * s ^ 2 / 2)) := fun s ↦ by
      dsimp only [g]
      rw [show -(((v / 4) * s ^ 2 / 2 : ℝ) : ℂ) = (((-((v / 4) * s ^ 2 / 2)) : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.norm_exp_ofReal]
    have hLHS : ((r * P.real {ω | Y n ω = y} : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ s in I, e s * ψ s := by
      have hcomp := intervalIntegral.integral_comp_div
        (f := fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
          charFun (P.map (fun ω ↦ (Y n ω : ℝ))) t)
        (a := -Real.pi * r) (b := Real.pi * r) (c := r) hr_ne
      rw [mul_div_cancel_right₀ _ hr_ne, mul_div_cancel_right₀ _ hr_ne] at hcomp
      have hinv := ofReal_measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun P (hY_meas n) y
      have hmul : ((r * P.real {ω | Y n ω = y} : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            (r • ∫ t in (-Real.pi)..Real.pi,
              Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
                charFun (P.map (fun ω ↦ (Y n ω : ℝ))) t) := by
        rw [Complex.ofReal_mul, hinv, Complex.real_smul]; ring
      rw [hmul, ← hcomp, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hr_pos]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [hchar_Y n (s / r)]
      have hph := congrArg (· ^ n)
        (cexp_mul_charFun_map_add_div_two_arithProgIntMeasure hk1 (s / r))
      rw [mul_pow, ← Complex.exp_nat_mul] at hph
      dsimp only [e, u, ψ]
      rw [show (s / 2) / r = (s / r) / 2 by ring, ← hph, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp [hr_ne]
      ring
    have hRHS :
        (((1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4))) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, e s * g s := by
      have hu_sq : -u ^ 2 / (2 * (v / 4)) =
          -((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 / (2 * (n : ℝ) * (v / 4)) := by
        dsimp only [u]; rw [div_pow, hr_sq]; field_simp [hn_pos.ne', hv4_pos.ne']
      rw [← hu_sq]
      exact ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hv4_pos u
    have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-((v / 4) * s ^ 2 / 2))) :=
      (integrable_exp_neg_mul_sq (half_pos hv4_pos)).congr
        (ae_of_all _ fun s ↦ by ring_nf)
    have heg_int : Integrable (fun s : ℝ ↦ e s * g s) := by
      refine hexp_int.mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
      rw [norm_mul, he_norm, one_mul, hg_norm]
    have heψ_intOn : IntegrableOn (fun s : ℝ ↦ e s * ψ s) I :=
      ((by fun_prop : Continuous e).mul
        (((continuous_charFun.comp ((continuous_id.div_const 2).div_const r)).pow
          n))).continuousOn.integrableOn_Icc
    have hsplit : ∫ s : ℝ, e s * g s = (∫ s in I, e s * g s) + ∫ s in Iᶜ, e s * g s :=
      (MeasureTheory.integral_add_compl measurableSet_Icc heg_int).symm
    have hdiff :
        ((r * P.real {ω | Y n ω = y} -
          (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
            Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
              (2 * (n : ℝ) * (v / 4))) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ((∫ s in I, e s * (ψ s - g s)) - ∫ s in Iᶜ, e s * g s) := by
      rw [Complex.ofReal_sub, hLHS, hRHS, hsplit, ← mul_sub]
      congr 1
      rw [sub_add_eq_sub_sub, ← integral_sub heψ_intOn heg_int.integrableOn]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring
    have hnorm_eq :
        |r * P.real {ω | Y n ω = y} -
          (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
            Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
              (2 * (n : ℝ) * (v / 4)))| =
          ‖((r * P.real {ω | Y n ω = y} -
            (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
              Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (v / 4))) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖∫ s in I, e s * (ψ s - g s)‖ ≤ ∫ s in I, ‖ψ s - g s‖ :=
      (norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by rw [norm_mul, he_norm, one_mul])
    have h2 : ‖∫ s in Iᶜ, e s * g s‖ ≤ ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2)) :=
      (norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun measurableSet_Icc.compl fun s _ ↦ by
          rw [norm_mul, he_norm, one_mul, hg_norm])
    have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by simp [abs_of_pos Real.pi_pos]
    calc |r * P.real {ω | Y n ω = y} -
            (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
              Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (v / 4)))|
        = (2 * Real.pi)⁻¹ * ‖(∫ s in I, e s * (ψ s - g s)) - ∫ s in Iᶜ, e s * g s‖ := by
          rw [hnorm_eq, hdiff, norm_mul, hpref]
      _ ≤ (2 * Real.pi)⁻¹ *
            ((∫ s in I, ‖ψ s - g s‖) + ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
      _ = (2 * Real.pi)⁻¹ * (∫ s in I, ‖ψ s - g s‖) +
            (2 * Real.pi)⁻¹ * ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2)) := by ring
  -- Now show the `y`-independent upper bound tends to `0`
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε
  have hpiε_pos : 0 < Real.pi * ε' := mul_pos Real.pi_pos hε'_pos
  obtain ⟨M₁, hM₁_pos, hM₁_tail⟩ :=
    eventually_setIntegral_norm_charFun_pow_le (mul_pos zero_lt_two hδ₀) (by positivity)
      henv_step (fun t ht ht0 ↦ norm_charFun_map_add_div_two_arithProgIntMeasure_lt_one hk ht ht0)
      (ε := Real.pi * ε' / 2) (half_pos hpiε_pos)
  obtain ⟨M₂, hM₂⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_setIntegral_tail_exp_neg_mul_sq_local (half_pos hv4_pos)))
      (Real.pi * ε' / 4) (by positivity)
  set M : ℝ := max M₁ M₂
  have hM_gauss : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-((v / 4) * s ^ 2 / 2)) <
      Real.pi * ε' / 4 := by
    have hdist := hM₂ M (le_max_right M₁ M₂)
    rw [Real.dist_eq, sub_zero] at hdist
    have hrew : (fun s : ℝ ↦ Real.exp (-((v / 4) * s ^ 2 / 2))) =
        fun s : ℝ ↦ Real.exp (-((v / 4 / 2) * s ^ 2)) := by ext s; congr 1; ring
    rw [hrew]; exact (le_abs_self _).trans_lt hdist
  set g : ℝ → ℂ := fun s ↦ Complex.exp (-(((v / 4) * s ^ 2 / 2 : ℝ) : ℂ))
  have hg_norm : ∀ s : ℝ, ‖g s‖ = Real.exp (-((v / 4) * s ^ 2 / 2)) := fun s ↦ by
    dsimp only [g]
    rw [show -(((v / 4) * s ^ 2 / 2 : ℝ) : ℂ) = (((-((v / 4) * s ^ 2 / 2)) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ s in Set.Icc (-M) M,
        ‖charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ)) ^ n - g s‖)
      atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Icc (-M) M))]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ)) ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_
    · intro n
      exact ((((continuous_charFun.comp ((continuous_id.div_const 2).div_const _)).pow n).sub
        (by fun_prop)).norm).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ))‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
      have h2 : ‖g s‖ ≤ 1 := by
        rw [hg_norm]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, hv4_pos])
      linarith [
        norm_sub_le (charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ)) ^ n) (g s),
        norm_pow (charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ))) n]
    · refine ae_of_all _ fun s ↦ ?_
      have hlim := tendsto_charFun_pow_div_sqrt (map_neg_arithProgMeasure k) hB hv_pos (s / 2)
      have heq_g : Complex.exp (-((variance id (arithProgMeasure k) * (s / 2) ^ 2 / 2 : ℝ) : ℂ)) =
          g s := by
        dsimp only [g, v]; congr 1; push_cast; ring
      rw [heq_g] at hlim
      simpa using (hlim.sub (tendsto_const_nhds (x := g s))).norm
  have hmid_small : ∀ᶠ n : ℕ in atTop,
      ∫ s in Set.Icc (-M) M,
        ‖charFun (arithProgMeasure k) ((s / 2) / Real.sqrt (n : ℝ)) ^ n - g s‖ <
        Real.pi * ε' / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdct) (Real.pi * ε' / 2) (half_pos hpiε_pos)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hpi_sqrt_ge : ∀ᶠ n : ℕ in atTop, M ≤ Real.pi * Real.sqrt (n : ℝ) :=
    (Tendsto.const_mul_atTop Real.pi_pos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and (hM₁_tail.and (hmid_small.and hpi_sqrt_ge)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htail_n, hmid_n, hMR_n⟩ := hN n hn
  set r : ℝ := Real.sqrt (n : ℝ)
  set I : Set ℝ := Set.Icc (-Real.pi * r) (Real.pi * r)
  set ψ : ℝ → ℂ := fun s ↦ charFun (arithProgMeasure k) ((s / 2) / r) ^ n
  have hpt_all : ∀ y : ℤ,
      |r * P.real {ω | Y n ω = y} -
        (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4)))| < ε' := by
    intro y
    set A : Set ℝ := {s ∈ I | |s| < M}
    set B_set : Set ℝ := {s ∈ I | M ≤ |s|}
    have hB_meas : MeasurableSet B_set :=
      measurableSet_Icc.inter (measurableSet_le measurable_const continuous_abs.measurable)
    have hAB_disj : Disjoint A B_set :=
      Set.disjoint_left.mpr fun s hsA hsB ↦ not_le.mpr hsA.2 hsB.2
    have hAB_union : A ∪ B_set = I := by
      ext s; simp only [A, B_set, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
        fun h ↦ (lt_or_ge |s| M).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩)⟩
    have hdiff_cont : Continuous (fun s : ℝ ↦ ‖ψ s - g s‖) :=
      ((((continuous_charFun.comp ((continuous_id.div_const 2).div_const r)).pow n).sub
        (by fun_prop)).norm)
    have hψ_cont : Continuous (fun s : ℝ ↦ ‖ψ s‖) :=
      (((continuous_charFun.comp ((continuous_id.div_const 2).div_const r)).pow n)).norm
    have hdiff_intI : IntegrableOn (fun s : ℝ ↦ ‖ψ s - g s‖) I :=
      hdiff_cont.continuousOn.integrableOn_Icc
    have hsplit_I : ∫ s in I, ‖ψ s - g s‖ =
        (∫ s in A, ‖ψ s - g s‖) + ∫ s in B_set, ‖ψ s - g s‖ := by
      rw [← hAB_union, setIntegral_union hAB_disj hB_meas
        (hdiff_intI.mono_set fun _ (hs : _ ∈ A) ↦ hs.1)
        (hdiff_intI.mono_set fun _ (hs : _ ∈ B_set) ↦ hs.1)]
    have hA_le : ∫ s in A, ‖ψ s - g s‖ ≤ ∫ s in Set.Icc (-M) M, ‖ψ s - g s‖ :=
      setIntegral_mono_set hdiff_cont.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ (hs : _ ∈ A) ↦ abs_le.mp hs.2.le)
    have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (-((v / 4) * s ^ 2 / 2))) :=
      (integrable_exp_neg_mul_sq (half_pos hv4_pos)).congr (ae_of_all _ fun s ↦ by ring_nf)
    have hB_tri : ∫ s in B_set, ‖ψ s - g s‖ ≤
        (∫ s in B_set, ‖ψ s‖) + ∫ s in B_set, Real.exp (-((v / 4) * s ^ 2 / 2)) := by
      have h1 : IntegrableOn (fun s : ℝ ↦ ‖ψ s‖) B_set :=
        hψ_cont.continuousOn.integrableOn_Icc.mono_set fun _ (hs : _ ∈ B_set) ↦ hs.1
      calc ∫ s in B_set, ‖ψ s - g s‖
          ≤ ∫ s in B_set, (‖ψ s‖ + Real.exp (-((v / 4) * s ^ 2 / 2))) :=
            setIntegral_mono_on (hdiff_intI.mono_set fun _ (hs : _ ∈ B_set) ↦ hs.1)
              (h1.add hexp_int.integrableOn) hB_meas fun s _ ↦ by
                rw [← hg_norm s]; exact norm_sub_le (ψ s) (g s)
        _ = (∫ s in B_set, ‖ψ s‖) + ∫ s in B_set, Real.exp (-((v / 4) * s ^ 2 / 2)) :=
            integral_add h1 hexp_int.integrableOn
    have hB_ψ : ∫ s in B_set, ‖ψ s‖ ≤ Real.pi * ε' / 2 := by
      have hcongr : ∀ s : ℝ, ‖ψ s‖ = ‖charFun ν_step (s / r)‖ ^ n := fun s ↦ by
        dsimp only [ψ]
        rw [norm_pow, show (s / 2) / r = (s / r) / 2 by ring, ← hnorm_step (s / r)]
      simp_rw [hcongr]
      have hsub : B_set ⊆ {s ∈ I | M₁ ≤ |s|} := fun s hs ↦ ⟨hs.1, (le_max_left M₁ M₂).trans hs.2⟩
      have hint1 : IntegrableOn (fun s : ℝ ↦ ‖charFun ν_step (s / r)‖ ^ n) {s ∈ I | M₁ ≤ |s|} :=
        (((continuous_charFun.comp (continuous_id.div_const r)).norm).pow
          n).continuousOn.integrableOn_Icc.mono_set fun _ (hs : _ ∈ {s ∈ I | M₁ ≤ |s|}) ↦ hs.1
      exact (setIntegral_mono_set hint1 (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) n)
        (Filter.Eventually.of_forall hsub)).trans htail_n
    have hB_gauss : ∫ s in B_set, Real.exp (-((v / 4) * s ^ 2 / 2)) < Real.pi * ε' / 4 :=
      (setIntegral_mono_set hexp_int.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ (hs : _ ∈ B_set) ↦ hs.2)).trans_lt hM_gauss
    have hIc_sub : Iᶜ ⊆ {s : ℝ | M ≤ |s|} := fun s hs ↦ by
      simp only [I, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt
      · have hpir_nonneg : 0 ≤ Real.pi * r := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg (n : ℝ))
        have : Real.pi * r < |s| := by
          rw [abs_of_neg (by linarith)]; linarith
        exact hMR_n.trans this.le
      · exact hMR_n.trans (hgt.le.trans (le_abs_self s))
    have hIc_gauss : ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2)) < Real.pi * ε' / 4 :=
      (setIntegral_mono_set hexp_int.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hIc_sub)).trans_lt hM_gauss
    have hsum_lt : (∫ s in I, ‖ψ s - g s‖) + ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2)) <
        2 * Real.pi * ε' := by
      linarith [hsplit_I, hA_le, hmid_n, hB_tri, hB_ψ, hB_gauss, hIc_gauss, hpiε_pos]
    calc |r * P.real {ω | Y n ω = y} -
            (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
              Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (v / 4)))|
        ≤ (2 * Real.pi)⁻¹ *
            ((∫ s in I, ‖ψ s - g s‖) + ∫ s in Iᶜ, Real.exp (-((v / 4) * s ^ 2 / 2))) := by
          linarith [herr_bound hn1 y]
      _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε') := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ε' := by field_simp [Real.pi_ne_zero]
  have hbdd_sup : BddAbove (Set.range fun y : ℤ ↦
      |r * P.real {ω | Y n ω = y} -
        (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4)))|) :=
    ⟨ε', by rintro _ ⟨y, rfl⟩; exact (hpt_all y).le⟩
  have hsup_nonneg : 0 ≤ ⨆ y : ℤ,
      |r * P.real {ω | Y n ω = y} -
        (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4)))| :=
    le_ciSup_of_le hbdd_sup 0 (abs_nonneg _)
  have hsup_le : (⨆ y : ℤ,
      |r * P.real {ω | Y n ω = y} -
        (1 / Real.sqrt (2 * Real.pi * (v / 4))) *
          Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
            (2 * (n : ℝ) * (v / 4)))|) ≤ ε' :=
    ciSup_le fun y ↦ (hpt_all y).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith [show ε' = ε / 2 from rfl]

private lemma card_Ioc_filter_two_dvd_add (ℓ : ℕ) (c : ℤ) :
    ((Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ)).filter (fun z : ℤ ↦ 2 ∣ (z + c))).card = ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hIoc : Finset.Ioc (-((ℓ + 1 : ℕ) : ℤ)) ((ℓ + 1 : ℕ) : ℤ) =
        insert (-(ℓ : ℤ)) (insert ((ℓ : ℤ) + 1) (Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ))) := by
      ext z
      simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnot1 : -(ℓ : ℤ) ∉ insert ((ℓ : ℤ) + 1) (Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    have hnot2 : (ℓ : ℤ) + 1 ∉ Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.filter_insert, Finset.filter_insert]
    rcases Int.even_or_odd (-(ℓ : ℤ) + c) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : 2 ∣ (-(ℓ : ℤ) + c) := ⟨m, by omega⟩
      have h2 : ¬ 2 ∣ ((ℓ : ℤ) + 1 + c) := fun ⟨q, hq⟩ ↦ by omega
      simp only [h1, ↓reduceIte, h2]
      rw [Finset.card_insert_of_notMem (by simp), ih]
    · have h1 : ¬ 2 ∣ (-(ℓ : ℤ) + c) := fun ⟨q, hq⟩ ↦ by omega
      have h2 : 2 ∣ ((ℓ : ℤ) + 1 + c) := ⟨m + (ℓ : ℤ) + 1, by omega⟩
      simp only [h1, ↓reduceIte, h2]
      rw [Finset.card_insert_of_notMem (by simp [hnot2]), ih]

private lemma pi_juskeviciusMeasure_sum_Ioc_eq_sum_infinitePi {α : ℝ} (hα : 0 < α)
    (n ℓ : ℕ) :
    (Measure.pi fun _ : Fin n ↦ juskeviciusMeasure α).real
        {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} =
      ∑ z ∈ Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ),
        (Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure α)).real
          {ω : ℕ → ℤ | ∑ j ∈ Finset.range n, ω j = z} := by
  have : IsProbabilityMeasure (juskeviciusIntMeasure α) :=
    isProbabilityMeasure_juskeviciusIntMeasure hα
  set P : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure α)
  rw [juskeviciusMeasure_pi_sum_mem_eq_intMeasure _ measurableSet_Ioc]
  let X : Fin n → (ℕ → ℤ) → ℤ := fun i ω ↦ ω i.1
  have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦ measurable_pi_apply i.1
  have hindep_nat : iIndepFun (fun (j : ℕ) (ω : ℕ → ℤ) ↦ ω j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ juskeviciusIntMeasure α)
      (X := fun _ (z : ℤ) ↦ z) (fun _ ↦ measurable_id)
  have hindep_fin : iIndepFun X P := hindep_nat.precomp Fin.val_injective
  have hmap_pi : P.map (fun ω (i : Fin n) ↦ ω i.1) =
      Measure.pi (fun _ : Fin n ↦ juskeviciusIntMeasure α) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hindep_fin]
    congr 1; ext i : 1
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ juskeviciusIntMeasure α) i.1
  have hm_target : MeasurableSet
      {z : Fin n → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} :=
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)) measurableSet_Ioc
  rw [← hmap_pi, map_measureReal_apply (measurable_pi_iff.mpr hX_meas) hm_target]
  let S : (ℕ → ℤ) → ℤ := fun ω ↦ ∑ j ∈ Finset.range n, ω j
  have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hsum_fin : ∀ ω : ℕ → ℤ, (∑ i : Fin n, ω i.1) = S ω := fun ω ↦
    Finset.sum_bij (fun (i : Fin n) _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun i _ j _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpre :
      (fun ω (i : Fin n) ↦ ω i.1) ⁻¹'
          {z : Fin n → ℤ | ((∑ i, z i : ℤ) : ℝ) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} =
        S ⁻¹' ((Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ) : Finset ℤ) : Set ℤ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsum_fin ω, Set.mem_Ioc, Finset.mem_coe,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hpre, ← map_measureReal_apply hS_meas (Finset.Ioc _ _).measurableSet]
  have hfinset_sum : ∀ T : Finset ℤ,
      (P.map S).real (T : Set ℤ) = ∑ z ∈ T, P.real {ω | S ω = z} := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) s.measurableSet,
        Finset.sum_insert ha, ih,
        map_measureReal_apply hS_meas (measurableSet_singleton a)]
      rfl
  exact hfinset_sum (Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ))

/-- **Unified Local Limit Asymptotic for `T_1(α) + ⋯ + T_n(α)`**: for every `α ∈ (0, 1)` and
every integer `1 ≤ ℓ`,
`√(2π n Var(T(α))) · P(T_1(α) + ⋯ + T_n(α) ∈ (-ℓ, ℓ]) → 2ℓ` as `n → ∞`. -/
theorem tendsto_sqrt_two_pi_variance_mul_juskeviciusMeasure_pi_sum_Ioc {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (2 * Real.pi * (n : ℝ) * variance id (juskeviciusMeasure α)) *
          (Measure.pi (fun _ : Fin n ↦ juskeviciusMeasure α)).real
            {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)})
      atTop (𝓝 (2 * (ℓ : ℝ))) := by
  set v : ℝ := variance id (juskeviciusMeasure α)
  have hv_pos : 0 < v := (variance_juskeviciusMeasure_pos_iff ⟨hα.1, hα.2.le⟩).mpr hα
  have h2piv_pos : 0 < 2 * Real.pi * v := by positivity
  set c_v : ℝ := Real.sqrt (2 * Real.pi * v)
  have hcv_pos : 0 < c_v := Real.sqrt_pos.mpr h2piv_pos
  set P : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure α)
  have : IsProbabilityMeasure (juskeviciusIntMeasure α) :=
    isProbabilityMeasure_juskeviciusIntMeasure hα.1
  let S : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ ∑ j ∈ Finset.range n, ω j
  have hrew : ∀ n : ℕ,
      Real.sqrt (2 * Real.pi * (n : ℝ) * v) *
          (Measure.pi (fun _ : Fin n ↦ juskeviciusMeasure α)).real
            {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} =
        ∑ z ∈ Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ),
          c_v * (Real.sqrt (n : ℝ) * P.real {ω | S n ω = z}) := fun n ↦ by
    have hsqrt : Real.sqrt (2 * Real.pi * (n : ℝ) * v) = c_v * Real.sqrt (n : ℝ) := by
      rw [show 2 * Real.pi * (n : ℝ) * v = (2 * Real.pi * v) * (n : ℝ) by ring,
        Real.sqrt_mul h2piv_pos.le]
    rw [hsqrt, pi_juskeviciusMeasure_sum_Ioc_eq_sum_infinitePi hα.1 n ℓ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  simp_rw [hrew]
  by_cases hrec : ∃ k : ℕ, 1 ≤ k ∧ α = 1 / (k : ℝ)
  · -- Unit-fraction lattice-span-2 case: `α = 1 / k` with `2 ≤ k`
    obtain ⟨k, hk1, hα_eq⟩ := hrec
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hkeq : k = 1 := by omega
      subst hkeq
      norm_num [hα_eq] at hα
    let Pk : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ ↦ arithProgIntMeasure k)
    have : IsProbabilityMeasure (arithProgIntMeasure k) :=
      isProbabilityMeasure_arithProgIntMeasure hk1
    let Y : ℕ → (ℕ → ℤ) → ℤ := fun n ω ↦ ∑ j ∈ Finset.range n, (ω j + ((k : ℤ) - 1)) / 2
    have hP_eq : P = Pk := by
      dsimp only [P, Pk]; rw [hα_eq, juskeviciusIntMeasure_inv_nat hk1]
    have hv_eq : v = variance id (arithProgMeasure k) := by
      dsimp only [v]; rw [hα_eq, juskeviciusMeasure_inv_nat hk1]
    -- Parity relation between `S n ω = z` and `Y n ω = (z + n * (k - 1)) / 2`
    have hparity : ∀ (n : ℕ) (z : ℤ),
        Pk.real {ω | S n ω = z} =
          if 2 ∣ (z + (n : ℤ) * ((k : ℤ) - 1)) then
            Pk.real {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}
          else 0 := by
      intro n z
      let G : Set (ℕ → ℤ) := {ω | ∀ j ∈ Finset.range n, ω j ∈ arithProgSupport k}
      have hGc_null : Pk Gᶜ = 0 := by
        have hsub : Gᶜ ⊆ ⋃ j ∈ Finset.range n, {ω : ℕ → ℤ | ω j ∉ arithProgSupport k} := by
          intro ω hω
          simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
          obtain ⟨j, hj, hnot⟩ := hω
          exact Set.mem_biUnion hj hnot
        refine measure_mono_null hsub (nonpos_iff_eq_zero.mp
          ((measure_biUnion_finset_le (Finset.range n)
            (fun j ↦ {ω : ℕ → ℤ | ω j ∉ arithProgSupport k})).trans_eq ?_))
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmp : Pk.map (fun ω : ℕ → ℤ ↦ ω j) = arithProgIntMeasure k :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ arithProgIntMeasure k) j
        have hmeas_compl : MeasurableSet ((arithProgSupport k : Set ℤ)ᶜ) :=
          (arithProgSupport k).measurableSet.compl
        rw [show {ω : ℕ → ℤ | ω j ∉ arithProgSupport k} =
            (fun ω : ℕ → ℤ ↦ ω j) ⁻¹' (arithProgSupport k : Set ℤ)ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply j) hmeas_compl, hmp]
        exact arithProgIntMeasure_compl_support k
      have h2Y_on_G : ∀ ω ∈ G, 2 * Y n ω = S n ω + (n : ℤ) * ((k : ℤ) - 1) := fun ω hω ↦ by
        dsimp only [Y, S]
        rw [Finset.mul_sum]
        have hterm : ∀ j ∈ Finset.range n,
            2 * ((ω j + ((k : ℤ) - 1)) / 2) = ω j + ((k : ℤ) - 1) := fun j hj ↦ by
          obtain ⟨_, _, hdvd⟩ := mem_arithProgSupport_iff_bounds_and_dvd.mp (hω j hj)
          have hdvd' : 2 ∣ (ω j + ((k : ℤ) - 1)) := by simpa [add_sub_assoc] using hdvd
          exact Int.mul_ediv_cancel' hdvd'
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      split_ifs with hdvd
      · have hsymm : Pk ({ω | S n ω = z} ∆ {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}) =
            0 := by
          refine measure_mono_null ?_ hGc_null
          intro ω hω hωG
          have hrel := h2Y_on_G ω hωG
          have hdiv := Int.mul_ediv_cancel' hdvd
          rcases hω with ⟨hS, hY⟩ | ⟨hY, hS⟩
          · apply hY; simp only [Set.mem_ofPred_eq] at hS ⊢; omega
          · apply hS; simp only [Set.mem_ofPred_eq] at hY ⊢; omega
        rw [measureReal_def, measureReal_def,
          measure_congr (measure_symmDiff_eq_zero_iff.mp hsymm)]
      · have hnull : Pk {ω | S n ω = z} = 0 := by
          refine measure_mono_null ?_ hGc_null
          intro ω hω hωG
          have hrel := h2Y_on_G ω hωG
          simp only [Set.mem_ofPred_eq] at hω
          exact hdvd ⟨Y n ω, by omega⟩
        simp [measureReal_def, hnull]
    have hllt := tendsto_iSup_abs_sqrt_mul_arithProgIntMeasure_rescaled_sub_gaussian hk2
    rw [Metric.tendsto_atTop] at hllt ⊢
    intro ε hε
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨N₁, hN₁⟩ := hllt (ε / (2 * (ℓ : ℝ) * c_v)) (by positivity)
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((ℓ : ℝ) ^ 2) / (2 * (n : ℝ) * v)))
          atTop (𝓝 2) := by
      have h0 : Tendsto (fun n : ℕ ↦ -((ℓ : ℝ) ^ 2) / (2 * (n : ℝ) * v)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (-((ℓ : ℝ) ^ 2) / (2 * v)) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        exact h1.congr fun n ↦ by ring
      simpa using ((Real.continuous_exp.tendsto 0).comp h0).const_mul 2
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hexp_lim) (ε / (2 * (ℓ : ℝ))) (by positivity)
    refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set I_ℓ : Finset ℤ := Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ)
    set I_ev : Finset ℤ := I_ℓ.filter fun z : ℤ ↦ 2 ∣ (z + (n : ℤ) * ((k : ℤ) - 1))
    have hcard_ev : I_ev.card = ℓ := card_Ioc_filter_two_dvd_add ℓ ((n : ℤ) * ((k : ℤ) - 1))
    have hsum_split :
        (∑ z ∈ I_ℓ, c_v * (Real.sqrt (n : ℝ) * P.real {ω | S n ω = z})) =
          ∑ z ∈ I_ev,
            c_v * (Real.sqrt (n : ℝ) *
              Pk.real {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}) := by
      rw [hP_eq, ← Finset.sum_filter_add_sum_filter_not I_ℓ
        (fun z : ℤ ↦ 2 ∣ (z + (n : ℤ) * ((k : ℤ) - 1)))]
      have hodd_zero :
          ∑ z ∈ I_ℓ.filter (fun z : ℤ ↦ ¬ 2 ∣ (z + (n : ℤ) * ((k : ℤ) - 1))),
              c_v * (Real.sqrt (n : ℝ) * Pk.real {ω | S n ω = z}) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          rw [hparity n z, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hz).2]
          ring
      rw [hodd_zero, add_zero]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hparity n z, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hz).2 h]
    have hterm_lt : ∀ z ∈ I_ev,
        |c_v * (Real.sqrt (n : ℝ) *
            Pk.real {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}) - 2| <
          ε / (ℓ : ℝ) := by
      intro z hz
      obtain ⟨hz_Ioc, hdvd⟩ := Finset.mem_filter.mp hz
      set y : ℤ := (z + (n : ℤ) * ((k : ℤ) - 1)) / 2
      have h2y : 2 * y = z + (n : ℤ) * ((k : ℤ) - 1) := Int.mul_ediv_cancel' hdvd
      have hy_shift : (y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2 = (z : ℝ) / 2 := by
        have hreal : 2 * (y : ℝ) = (z : ℝ) + (n : ℝ) * ((k : ℝ) - 1) := by exact_mod_cast h2y
        linarith
      have hgauss_simp :
          c_v * ((1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4))) *
              Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (variance id (arithProgMeasure k) / 4)))) =
            2 * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)) := by
        rw [← hv_eq, hy_shift]
        have hsq_quarter : Real.sqrt (2 * Real.pi * (v / 4)) = c_v / 2 := by
          rw [show 2 * Real.pi * (v / 4) = (2 * Real.pi * v) / 2 ^ 2 by ring,
            Real.sqrt_div h2piv_pos.le, Real.sqrt_sq zero_le_two]
        have hexp_arg :
            -((z : ℝ) / 2) ^ 2 / (2 * (n : ℝ) * (v / 4)) =
              -((z : ℝ) ^ 2) / (2 * (n : ℝ) * v) := by
          field_simp [hn_pos.ne', hv_pos.ne']; ring
        rw [hsq_quarter, hexp_arg]
        field_simp [hcv_pos.ne']
      have hsup_dist := hN₁ n hnN₁
      rw [Real.dist_eq, sub_zero] at hsup_dist
      have hbdd : BddAbove (Set.range fun w : ℤ ↦
          |Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = w} -
            (1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4))) *
              Real.exp (-((w : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (variance id (arithProgMeasure k) / 4)))|) := by
        refine ⟨Real.sqrt (n : ℝ) * Pk.real Set.univ +
            1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4)), ?_⟩
        rintro _ ⟨w, rfl⟩
        have h1 : |Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = w}| ≤
            Real.sqrt (n : ℝ) * Pk.real Set.univ := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity)
        have h2 :
            |(1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4))) *
              Real.exp (-((w : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (variance id (arithProgMeasure k) / 4)))| ≤
            1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4)) := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) <|
            Real.exp_le_one_iff.mpr <|
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                (by rw [← hv_eq]; positivity)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hy_err :
          |Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = y} -
            (1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4))) *
              Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                (2 * (n : ℝ) * (variance id (arithProgMeasure k) / 4)))| <
            ε / (2 * (ℓ : ℝ) * c_v) :=
        (le_ciSup hbdd y).trans_lt ((le_abs_self _).trans_lt hsup_dist)
      have herr1 :
          |c_v * (Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = y}) -
              2 * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v))| <
            ε / (2 * (ℓ : ℝ)) := by
        rw [← hgauss_simp, ← mul_sub, abs_mul, abs_of_pos hcv_pos]
        calc c_v * |Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = y} -
              (1 / Real.sqrt (2 * Real.pi * (variance id (arithProgMeasure k) / 4))) *
                Real.exp (-((y : ℝ) - (n : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 /
                  (2 * (n : ℝ) * (variance id (arithProgMeasure k) / 4)))|
            < c_v * (ε / (2 * (ℓ : ℝ) * c_v)) := mul_lt_mul_of_pos_left hy_err hcv_pos
          _ = ε / (2 * (ℓ : ℝ)) := by field_simp [hcv_pos.ne', hℓ_pos.ne']
      have hz_bounds := Finset.mem_Ioc.mp hz_Ioc
      have hz_sq_le : (z : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
        have habs : |(z : ℝ)| ≤ (ℓ : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast hz_bounds.1.le, by exact_mod_cast hz_bounds.2⟩
        have hp := pow_le_pow_left₀ (abs_nonneg (z : ℝ)) habs 2
        rwa [sq_abs] at hp
      have hexp_ge :
          Real.exp (-((ℓ : ℝ) ^ 2) / (2 * (n : ℝ) * v)) ≤
            Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)) :=
        Real.exp_le_exp.mpr <|
          div_le_div_of_nonneg_right (neg_le_neg hz_sq_le) (by positivity)
      have hexp_le : Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr <|
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have herr2 : |2 * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)) - 2| <
          ε / (2 * (ℓ : ℝ)) := by
        have hd := hN₂ n hnN₂
        rw [Real.dist_eq] at hd
        rw [abs_of_nonpos (by linarith)]
        linarith [(abs_lt.mp hd).1]
      have hhalf_sum : ε / (2 * (ℓ : ℝ)) + ε / (2 * (ℓ : ℝ)) = ε / (ℓ : ℝ) := by ring
      linarith [abs_sub_le (c_v * (Real.sqrt (n : ℝ) * Pk.real {ω | Y n ω = y}))
        (2 * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v))) 2, hhalf_sum]
    rw [Real.dist_eq, hsum_split]
    have h2ℓ_eq : (2 * (ℓ : ℝ)) = ∑ _ ∈ I_ev, (2 : ℝ) := by
      rw [Finset.sum_const, hcard_ev, nsmul_eq_mul, mul_comm]
    have hcard_pos : I_ev.Nonempty := Finset.card_pos.mp (by omega)
    rw [h2ℓ_eq, ← Finset.sum_sub_distrib]
    calc |∑ z ∈ I_ev,
            (c_v * (Real.sqrt (n : ℝ) *
              Pk.real {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}) - 2)|
        ≤ ∑ z ∈ I_ev,
            |c_v * (Real.sqrt (n : ℝ) *
              Pk.real {ω | Y n ω = (z + (n : ℤ) * ((k : ℤ) - 1)) / 2}) - 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ ∈ I_ev, (ε / (ℓ : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hcard_pos hterm_lt
      _ = ε := by
          rw [Finset.sum_const, hcard_ev, nsmul_eq_mul]
          field_simp [hℓ_pos.ne']
  · -- Non-reciprocal case: `∀ k ≥ 1, α ≠ 1 / k`
    push Not at hrec
    have hclt := satisfiesLatticeLocalCLTWith_juskeviciusIntMeasure_of_ne_inv_nat hα hrec
    have hterm_lim : ∀ z ∈ Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ),
        Tendsto (fun n : ℕ ↦ c_v * (Real.sqrt (n : ℝ) * P.real {ω | S n ω = z}))
          atTop (𝓝 1) := by
      intro z _
      have hdiff_zero :
          Tendsto
            (fun n : ℕ ↦
              Real.sqrt (n : ℝ) * P.real {ω | S n ω = z} -
                (1 / c_v) * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)))
            atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((satisfiesLatticeLocalCLTWith_iff_forall_eventually.mp hclt).2 ε hε)
        exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, c_v, v] using hN n hn z⟩
      have hgauss_lim :
          Tendsto (fun n : ℕ ↦ (1 / c_v) * Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)))
            atTop (𝓝 (1 / c_v)) := by
        have h0 : Tendsto (fun n : ℕ ↦ -((z : ℝ) ^ 2) / (2 * (n : ℝ) * v)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (-((z : ℝ) ^ 2) / (2 * v)) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          exact h1.congr fun n ↦ by ring
        simpa using ((Real.continuous_exp.tendsto 0).comp h0).const_mul (1 / c_v)
      have hpt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * P.real {ω | S n ω = z})
          atTop (𝓝 (1 / c_v)) := by
        simpa using hdiff_zero.add hgauss_lim
      have hmul := hpt.const_mul c_v
      rwa [mul_one_div_cancel hcv_pos.ne'] at hmul
    have hsum_lim := tendsto_finsetSum (Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ)) hterm_lim
    have hcard : (∑ _ ∈ Finset.Ioc (-(ℓ : ℤ)) (ℓ : ℤ), (1 : ℝ)) = 2 * (ℓ : ℝ) := by
      rw [Finset.sum_const, Int.card_Ioc, sub_neg_eq_add,
        show ((ℓ : ℤ) + (ℓ : ℤ)).toNat = 2 * ℓ by omega, nsmul_eq_mul, mul_one]
      push_cast; ring
    rwa [hcard] at hsum_lim

/-- Concrete non-vacuity witness instantiating the unit-span lattice local CLT at `α = 2 / 3`
(with variance `2 / 3`) and the unified centered-interval asymptotic at both `α = 1 / 2, ℓ = 1`
(reciprocal lattice-span-`2` case) and `α = 2 / 3, ℓ = 1` (non-reciprocal unit-span case). -/
theorem satisfiesLatticeLocalCLTWith_two_thirds_and_interval_limits :
    Nontrivial (ℕ → ℤ) ∧
    SatisfiesLatticeLocalCLTWith
      (Measure.infinitePi (fun _ : ℕ ↦ juskeviciusIntMeasure (2 / 3 : ℝ)))
      (fun n (ω : ℕ → ℤ) ↦ ∑ j ∈ Finset.range n, ω j)
      (2 / 3 : ℝ) ∧
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (2 * Real.pi * (n : ℝ)) *
          (Measure.pi (fun _ : Fin n ↦ juskeviciusMeasure (1 / 2 : ℝ))).real
            {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1})
      atTop (𝓝 2) ∧
    Tendsto
      (fun n : ℕ ↦
        Real.sqrt (2 * Real.pi * (n : ℝ) * (2 / 3 : ℝ)) *
          (Measure.pi (fun _ : Fin n ↦ juskeviciusMeasure (2 / 3 : ℝ))).real
            {z : Fin n → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1})
      atTop (𝓝 2) := by
  have h23_mem : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h23_ne : ∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) ≠ 1 / (k : ℝ) := by
    intro k hk heq
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : 2 * (k : ℝ) = 3 := by field_simp [hk_ne] at heq; linarith
    have hnat : 2 * k = 3 := by exact_mod_cast hmul
    omega
  have hvar23 : variance id (juskeviciusMeasure (2 / 3 : ℝ)) = 2 / 3 := by
    rw [variance_juskeviciusMeasure_of_mem_Icc_half_one (by constructor <;> norm_num)]
    norm_num
  have hclt := satisfiesLatticeLocalCLTWith_juskeviciusIntMeasure_of_ne_inv_nat h23_mem h23_ne
  rw [hvar23] at hclt
  have hlim12 :=
    tendsto_sqrt_two_pi_variance_mul_juskeviciusMeasure_pi_sum_Ioc
      (α := (1 / 2 : ℝ)) (by constructor <;> norm_num) (ℓ := 1) le_rfl
  rw [variance_juskeviciusMeasure_one_half] at hlim12
  have hlim23 :=
    tendsto_sqrt_two_pi_variance_mul_juskeviciusMeasure_pi_sum_Ioc h23_mem (ℓ := 1) le_rfl
  rw [hvar23] at hlim23
  exact ⟨inferInstance, hclt, by simpa using hlim12, by simpa using hlim23⟩

end Papers.arxiv_2201_09861
