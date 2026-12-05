module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08368.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2207_08368.LayerCake

/-!
# Carleson-to-Moment Decay Implications

This module proves that $s$-Carleson and vanishing $s$-Carleson finite positive Borel measures
on $[0, 1)$ ($s > 0$) satisfy the moment decay bounds $\mu_n = O(n^{-s})$ and $\mu_n = o(n^{-s})$,
respectively.

## Main declarations

* `Papers.arxiv_2207_08368.IsCarlesonMeasure.moment_isBigO`: implication $(i) \Rightarrow (ii)$
  for $s$-Carleson measures ($\mu_n = O(n^{-s})$).
* `Papers.arxiv_2207_08368.IsVanishingCarlesonMeasure.moment_isLittleO`: implication
  $(i) \Rightarrow (ii)$ for vanishing $s$-Carleson measures ($\mu_n = o(n^{-s})$).

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:166-176`, `266-267`): Carleson-to-moment implication $(i) \Rightarrow (ii)$
  in Theorems 2.2 and 2.3.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

private lemma integral_pow_mul_one_sub_rpow_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s ≤
      Real.Gamma (s + 1) / ((n : ℝ) - 1) ^ (s + 1) := by
  let m : ℝ := (n : ℝ) - 1
  have hm1 : 1 ≤ m := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [m]; linarith
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hcast : ((n - 1 : ℕ) : ℝ) = m := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_pow (n - 1)).continuousOn).mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hs.le)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(m * (1 - t))) * (1 - t) ^ s)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(m * (1 - t))) * (1 - t) ^ s)
        (Set.Icc (0 : ℝ) 1) := by
      refine (Continuous.continuousOn ?_).mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hs.le)
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hstep1 : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-(m * (1 - t))) * (1 - t) ^ s := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun t ht ↦ ?_
    have ht_le_exp : t ≤ Real.exp (-(1 - t)) := by
      have h := Real.add_one_le_exp (-(1 - t))
      linarith
    have hpow : t ^ (n - 1) ≤ Real.exp (-(m * (1 - t))) := by
      calc t ^ (n - 1)
          ≤ (Real.exp (-(1 - t))) ^ (n - 1) := pow_le_pow_left₀ ht.1.le ht_le_exp (n - 1)
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-(1 - t))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(m * (1 - t))) := by rw [hcast]; ring_nf
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith [ht.2]) s)
  have hstep2 : ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-(m * (1 - t))) * (1 - t) ^ s =
      (m ^ (s + 1))⁻¹ * ∫ u in Set.Ioc (0 : ℝ) m, Real.exp (-u) * u ^ s := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ ↦ Real.exp (-(m * x)) * x ^ s) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_self, sub_zero] at hsub
    rw [hsub]
    have hrewrite : ∫ x in (0 : ℝ)..1, Real.exp (-(m * x)) * x ^ s =
        m ^ (-s) * ∫ x in (0 : ℝ)..1, Real.exp (-(m * x)) * (m * x) ^ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx0 : 0 ≤ x := by
        rw [Set.uIcc_of_le zero_le_one] at hx; exact hx.1
      rw [Real.mul_rpow hm0.le hx0]
      have hcancel : m ^ (-s) * m ^ s = 1 := by
        rw [← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
      calc Real.exp (-(m * x)) * x ^ s
          = Real.exp (-(m * x)) * (1 * x ^ s) := by rw [one_mul]
        _ = Real.exp (-(m * x)) * ((m ^ (-s) * m ^ s) * x ^ s) := by rw [hcancel]
        _ = m ^ (-s) * (Real.exp (-(m * x)) * (m ^ s * x ^ s)) := by ring
    rw [hrewrite]
    have hmul := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ Real.exp (-u) * u ^ s) (a := (0 : ℝ)) (b := 1) hm0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    rw [hmul, intervalIntegral.integral_of_le hm0.le, ← mul_assoc]
    congr 1
    rw [Real.rpow_neg hm0.le, ← mul_inv, ← Real.rpow_add_one hm0.ne']
  have hstep3 : ∫ u in Set.Ioc (0 : ℝ) m, Real.exp (-u) * u ^ s ≤ Real.Gamma (s + 1) := by
    have hconv : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Set.Ioi (0 : ℝ)) volume := by
      simpa only [add_sub_cancel_right] using
        Real.GammaIntegral_convergent (s := s + 1) (by linarith)
    rw [Real.Gamma_eq_integral (by linarith : 0 < s + 1)]
    simp only [add_sub_cancel_right]
    exact setIntegral_mono_set hconv
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le s))
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  calc ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s
      ≤ (m ^ (s + 1))⁻¹ * ∫ u in Set.Ioc (0 : ℝ) m, Real.exp (-u) * u ^ s :=
        hstep2 ▸ hstep1
    _ ≤ (m ^ (s + 1))⁻¹ * Real.Gamma (s + 1) :=
        mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr (Real.rpow_nonneg hm0.le _))
    _ = Real.Gamma (s + 1) / m ^ (s + 1) := by rw [div_eq_inv_mul]

private lemma mul_integral_pow_mul_one_sub_rpow_le {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s ≤
      (2 ^ (s + 1) * Real.Gamma (s + 1)) * (n : ℝ) ^ (-s) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  have h1 := integral_pow_mul_one_sub_rpow_le hs hn
  have hpow : ((n : ℝ) / 2) ^ (s + 1) ≤ ((n : ℝ) - 1) ^ (s + 1) :=
    Real.rpow_le_rpow (by positivity) hm_ge (by linarith)
  have hG0 : 0 ≤ Real.Gamma (s + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hdiv : Real.Gamma (s + 1) / ((n : ℝ) - 1) ^ (s + 1) ≤
      Real.Gamma (s + 1) / ((n : ℝ) / 2) ^ (s + 1) :=
    div_le_div_of_nonneg_left hG0 (Real.rpow_pos_of_pos (by positivity) _) hpow
  calc (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s
      ≤ (n : ℝ) * (Real.Gamma (s + 1) / ((n : ℝ) / 2) ^ (s + 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans hdiv) hn0.le
    _ = (2 ^ (s + 1) * Real.Gamma (s + 1)) * (n : ℝ) ^ (-s) := by
        rw [Real.div_rpow hn0.le zero_le_two, div_div_eq_mul_div, Real.rpow_add_one hn0.ne',
          Real.rpow_neg hn0.le]
        field_simp [hn0.ne', (Real.rpow_pos_of_pos hn0 s).ne']

private lemma integrableOn_pow_mul_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * μ.real (Set.Ico t 1)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hanti : Antitone (fun s : ℝ ↦ μ.real (Set.Ico s 1)) := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ico_subset_Ico_left hab))
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ s ^ (n - 1) * μ.real (Set.Ico s 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((continuous_pow (n - 1)).measurable.mul hanti.measurable).aestronglyMeasurable
  refine Integrable.mono' (integrableOn_const (C := μ.real (Set.Ico (0 : ℝ) 1))
    (hs := by simp [Real.volume_Ioo])) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1.le _) measureReal_nonneg)]
  calc s ^ (n - 1) * μ.real (Set.Ico s 1)
      ≤ 1 * μ.real (Set.Ico s 1) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1.le hs.2.le) measureReal_nonneg
    _ = μ.real (Set.Ico s 1) := one_mul _
    _ ≤ μ.real (Set.Ico (0 : ℝ) 1) := hanti hs.1.le

/-- **Implication $(i) \Rightarrow (ii)$ (Carleson case)**: every $s$-Carleson finite positive
Borel measure on $[0, 1)$ ($s > 0$) has moments $\mu_n = O(n^{-s})$. -/
theorem IsCarlesonMeasure.moment_isBigO {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0 < s) (hμ : IsCarlesonMeasure μ s) :
    (fun n : ℕ ↦ moment μ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
  rw [isCarlesonMeasure_iff] at hμ
  obtain ⟨C, hC, hle⟩ := hμ
  refine Asymptotics.IsBigO.of_bound (C * (2 ^ (s + 1) * Real.Gamma (s + 1))) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_of_nonneg (moment_nonneg μ n),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (-s)),
    moment_eq_mul_integral_tail μ hn1]
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (C * (1 - t) ^ s))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * (C * (1 - t) ^ s))
        (Set.Icc (0 : ℝ) 1) :=
      ((continuous_pow (n - 1)).continuousOn).mul
        (continuousOn_const.mul
          ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hs.le))
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hmono : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
      C * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s := by
    calc ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1)
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (C * (1 - t) ^ s) :=
          setIntegral_mono_on (integrableOn_pow_mul_tail n) hint_rhs measurableSet_Ioo fun t ht ↦
            mul_le_mul_of_nonneg_left (hle t ⟨ht.1.le, ht.2⟩) (pow_nonneg ht.1.le _)
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, C * (t ^ (n - 1) * (1 - t) ^ s) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
      _ = C * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s := integral_const_mul _ _
  calc (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1)
      ≤ (n : ℝ) * (C * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s) :=
        mul_le_mul_of_nonneg_left hmono hn0.le
    _ = C * ((n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s) := by ring
    _ ≤ C * ((2 ^ (s + 1) * Real.Gamma (s + 1)) * (n : ℝ) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (mul_integral_pow_mul_one_sub_rpow_le hs hn) hC.le
    _ = C * (2 ^ (s + 1) * Real.Gamma (s + 1)) * (n : ℝ) ^ (-s) := by ring

private lemma tendsto_rpow_mul_pow_atTop {s δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * δ ^ n) atTop (𝓝 0) := by
  have hlog : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hδ0, hδ1⟩)
  have hcont := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (Real.log δ⁻¹) hlog
  refine (hcont.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  rw [Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hδ0]

/-- **Implication $(i) \Rightarrow (ii)$ (vanishing Carleson case)**: every vanishing $s$-Carleson
finite positive Borel measure on $[0, 1)$ ($s > 0$) has moments $\mu_n = o(n^{-s})$. -/
theorem IsVanishingCarlesonMeasure.moment_isLittleO {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0 < s) (hμ : IsVanishingCarlesonMeasure μ s) :
    (fun n : ℕ ↦ moment μ n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
  rw [isVanishingCarlesonMeasure_iff, Metric.tendsto_nhds] at hμ
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := 2 ^ (s + 1) * Real.Gamma (s + 1)
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by linarith))
  let η : ℝ := ε / (2 * K)
  have hη : 0 < η := div_pos hε (mul_pos zero_lt_two hK)
  have hev : {t : ℝ | dist (μ.real (Set.Ico t 1) / (1 - t) ^ s) 0 < η} ∈ 𝓝[<] (1 : ℝ) :=
    hμ η hη
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  let δ : ℝ := max (1 / 2) (1 - r / 2)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt (by norm_num) (by linarith)
  have htail_small : ∀ t ∈ Set.Ico δ 1, μ.real (Set.Ico t 1) ≤ η * (1 - t) ^ s := by
    intro t ht
    have hmem : t ∈ Metric.ball (1 : ℝ) r ∩ Set.Iio (1 : ℝ) := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1r : 1 - r / 2 ≤ δ := le_max_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have hlt : dist (μ.real (Set.Ico t 1) / (1 - t) ^ s) 0 < η := hball hmem
    have hpos : 0 < (1 - t) ^ s := Real.rpow_pos_of_pos (by linarith [ht.2]) s
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg hpos.le)] at hlt
    exact (div_le_iff₀ hpos).mp hlt.le
  have hlim : Tendsto (fun n : ℕ ↦ μ.real (Set.Ico (0 : ℝ) 1) * ((n : ℝ) ^ s * δ ^ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_pow_atTop (s := s) hδ0 hδ1).const_mul
      (μ.real (Set.Ico (0 : ℝ) 1))
  have hsmall : ∀ᶠ n : ℕ in atTop,
      μ.real (Set.Ico (0 : ℝ) 1) * ((n : ℝ) ^ s * δ ^ n) < ε / 2 :=
    hlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall] with n hn hsm
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_of_nonneg (moment_nonneg μ n),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (-s)),
    moment_eq_mul_integral_tail μ hn1]
  have hunion : Set.Ioo (0 : ℝ) δ ∪ Set.Ico δ 1 = Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_union_Ico_eq_Ioo hδ0 hδ1.le
  have hint_all : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * μ.real (Set.Ico t 1))
      (Set.Ioo (0 : ℝ) 1) volume := integrableOn_pow_mul_tail n
  have hsplit : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1) =
      (∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1)) +
      (∫ t in Set.Ico δ 1, t ^ (n - 1) * μ.real (Set.Ico t 1)) := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) δ) (Set.Ico δ 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le.mpr hx1.2 hx2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_all.mono_set (hunion ▸ Set.subset_union_left))
      (hint_all.mono_set (hunion ▸ Set.subset_union_right))]
  have hpart1 : (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
      (ε / 2) * (n : ℝ) ^ (-s) := by
    have hconst : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * μ.real (Set.Ico (0 : ℝ) 1))
        (Set.Ioo (0 : ℝ) δ) volume :=
      (((continuous_pow (n - 1)).mul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hle1 : ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
        μ.real (Set.Ico (0 : ℝ) 1) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) := by
      calc ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1)
          ≤ ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico (0 : ℝ) 1) := by
            refine setIntegral_mono_on (hint_all.mono_set (hunion ▸ Set.subset_union_left))
              hconst measurableSet_Ioo fun t ht ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1.le _)
            exact ENNReal.toReal_mono (measure_ne_top μ _)
              (measure_mono (Set.Ico_subset_Ico_left ht.1.le))
        _ = ∫ t in Set.Ioo (0 : ℝ) δ, μ.real (Set.Ico (0 : ℝ) 1) * t ^ (n - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _
        _ = μ.real (Set.Ico (0 : ℝ) 1) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) :=
            integral_const_mul _ _
    have hint_pow : (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) = δ ^ n := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ0.le,
        integral_pow]
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hsubR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
      rw [hsub, hsubR, zero_pow (by omega : n ≠ 0), sub_zero, mul_div_cancel₀ _ hn0.ne']
    have hbound1 : (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
        μ.real (Set.Ico (0 : ℝ) 1) * δ ^ n := by
      calc (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1) * μ.real (Set.Ico t 1)
          ≤ (n : ℝ) * (μ.real (Set.Ico (0 : ℝ) 1) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left hle1 hn0.le
        _ = μ.real (Set.Ico (0 : ℝ) 1) * ((n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) δ, t ^ (n - 1)) := by
            ring
        _ = μ.real (Set.Ico (0 : ℝ) 1) * δ ^ n := by rw [hint_pow]
    refine hbound1.trans ?_
    have hcancel : (n : ℝ) ^ s * (n : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    have hmul_le := mul_le_mul_of_nonneg_right hsm.le (Real.rpow_nonneg hn0.le (-s))
    calc μ.real (Set.Ico (0 : ℝ) 1) * δ ^ n
        = μ.real (Set.Ico (0 : ℝ) 1) * ((n : ℝ) ^ s * δ ^ n) * (n : ℝ) ^ (-s) := by
          calc μ.real (Set.Ico (0 : ℝ) 1) * δ ^ n
              = μ.real (Set.Ico (0 : ℝ) 1) * (1 * δ ^ n) := by rw [one_mul]
            _ = μ.real (Set.Ico (0 : ℝ) 1) * (((n : ℝ) ^ s * (n : ℝ) ^ (-s)) * δ ^ n) := by
                rw [hcancel]
            _ = μ.real (Set.Ico (0 : ℝ) 1) * ((n : ℝ) ^ s * δ ^ n) * (n : ℝ) ^ (-s) := by ring
      _ ≤ (ε / 2) * (n : ℝ) ^ (-s) := hmul_le
  have hpart2 : (n : ℝ) * ∫ t in Set.Ico δ 1, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
      (ε / 2) * (n : ℝ) ^ (-s) := by
    have hint_g : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (n - 1) * (1 - t) ^ s) (Set.Icc (0 : ℝ) 1) :=
        ((continuous_pow (n - 1)).continuousOn).mul
          ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hs.le)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hsub : Set.Ico δ 1 ⊆ Set.Ioo (0 : ℝ) 1 := hunion ▸ Set.subset_union_right
    have hint_rhs2 : IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * (η * (1 - t) ^ s))
        (Set.Ico δ 1) volume :=
      ((hint_g.mono_set hsub).const_mul η).congr (ae_of_all _ fun t ↦ by ring)
    have hle2 : ∫ t in Set.Ico δ 1, t ^ (n - 1) * μ.real (Set.Ico t 1) ≤
        η * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s := by
      calc ∫ t in Set.Ico δ 1, t ^ (n - 1) * μ.real (Set.Ico t 1)
          ≤ ∫ t in Set.Ico δ 1, t ^ (n - 1) * (η * (1 - t) ^ s) := by
            refine setIntegral_mono_on (hint_all.mono_set hsub) hint_rhs2
              measurableSet_Ico fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_left (htail_small t ht) (pow_nonneg (hδ0.le.trans ht.1) _)
        _ = ∫ t in Set.Ico δ 1, η * (t ^ (n - 1) * (1 - t) ^ s) := by
            refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by ring
        _ = η * ∫ t in Set.Ico δ 1, t ^ (n - 1) * (1 - t) ^ s := integral_const_mul _ _
        _ ≤ η * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            exact setIntegral_mono_set hint_g
              (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
                mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) s))
              (Eventually.of_forall hsub)
    calc (n : ℝ) * ∫ t in Set.Ico δ 1, t ^ (n - 1) * μ.real (Set.Ico t 1)
        ≤ (n : ℝ) * (η * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s) :=
          mul_le_mul_of_nonneg_left hle2 hn0.le
      _ = η * ((n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * (1 - t) ^ s) := by ring
      _ ≤ η * (K * (n : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (mul_integral_pow_mul_one_sub_rpow_le hs hn) hη.le
      _ = (ε / 2) * (n : ℝ) ^ (-s) := by
          dsimp only [η]
          field_simp [hK.ne']
  rw [hsplit, mul_add]
  linarith

end Papers.arxiv_2207_08368
