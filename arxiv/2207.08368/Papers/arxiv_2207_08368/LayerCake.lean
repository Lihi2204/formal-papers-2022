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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Layer-Cake Moment Identity for Finite Positive Borel Measures on $[0, 1)$

Proves the Fubini / layer-cake representation for the $n$-th moment $\mu_n = \int_{[0, 1)} t^n
\,d\mu(t)$ of a finite positive Borel measure $\mu$ on $[0, 1)$, expressing $\mu_n$ in terms of
the tail measure $\mu([t, 1))$ for $n \ge 1$.

## Main declarations

* `Papers.arxiv_2207_08368.moment_eq_mul_integral_tail`: layer-cake identity
  $\mu_n = n \int_0^1 t^{n-1} \mu([t, 1))\,dt$ for $n \ge 1$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:169`): layer-cake moment identity used in the proof of Theorem 2.2.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

/-- Layer-cake identity for moments of a finite positive Borel measure on $[0, 1)$:
for every $n \ge 1$,
$$\mu_n = n \int_0^1 t^{n-1} \mu([t, 1))\,dt.$$ -/
theorem moment_eq_mul_integral_tail (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
    moment μ n = (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal ((n : ℝ) * s ^ (n - 1)) * Set.indicator (Set.Iic t) 1 s
  have h_nn : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (t ^ n) = ∫⁻ s in Set.Ioo (0 : ℝ) 1, F t s := by
    intro t ht
    have h_ind : (fun s : ℝ ↦ F t s) =
        Set.indicator (Set.Iic t) (fun s : ℝ ↦ ENNReal.ofReal ((n : ℝ) * s ^ (n - 1))) := by
      ext s
      by_cases hs : s ≤ t <;> simp [F, Set.indicator, hs]
    rw [h_ind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hst, hs0, _⟩; exact ⟨hs0, hst⟩
      · rintro ⟨hs0, hst⟩; exact ⟨hst, hs0, lt_of_le_of_lt hst ht.2⟩
    rw [hinter]
    have hint : IntervalIntegrable (fun s : ℝ ↦ (n : ℝ) * s ^ (n - 1)) volume 0 t :=
      ((continuous_pow (n - 1)).const_mul (n : ℝ)).intervalIntegrable 0 t
    have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) t, 0 ≤ (n : ℝ) * s ^ (n - 1) := fun s hs ↦
      mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hs.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
      ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const_mul,
      integral_pow]
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hsubR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hsub
    rw [hsub, hsubR, zero_pow (by omega : n ≠ 0), sub_zero]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [mul_div_cancel₀ _ hne]
  have hmeas_prod : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((n : ℝ) * p.2 ^ (n - 1))) :=
      (((continuous_pow (n - 1)).comp continuous_snd).const_mul (n : ℝ)).measurable.ennreal_ofReal
    have h2 : Measurable (fun p : ℝ × ℝ ↦ Set.indicator (Set.Iic p.1) (1 : ℝ → ℝ≥0∞) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have heq : (fun p : ℝ × ℝ ↦ Set.indicator (Set.Iic p.1) (1 : ℝ → ℝ≥0∞) p.2) =
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨a, b⟩; simp [Set.indicator]
      rw [heq]
      exact measurable_const.indicator hset
    exact h1.mul h2
  have hlint : ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n : ℝ) * s ^ (n - 1)) * μ (Set.Ico s 1) := by
    calc ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ
        = ∫⁻ t in Set.Ico (0 : ℝ) 1, (∫⁻ s in Set.Ioo (0 : ℝ) 1, F t s) ∂μ :=
          setLIntegral_congr_fun (μ := μ) measurableSet_Ico h_nn
      _ = ∫⁻ s in Set.Ioo (0 : ℝ) 1, (∫⁻ t in Set.Ico (0 : ℝ) 1, F t s ∂μ) :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ = ∫⁻ s in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((n : ℝ) * s ^ (n - 1)) * μ (Set.Ico s 1) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have h_ind : ∀ t : ℝ, Set.indicator (Set.Iic t) (1 : ℝ → ℝ≥0∞) s =
              Set.indicator (Set.Ici s) (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by
            simp [Set.indicator]
          simp_rw [F, h_ind]
          rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Ici)]
          congr 1
          rw [lintegral_indicator measurableSet_Ici, lintegral_const, one_mul,
            Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ici]
          congr 1
          ext t
          simp only [mem_inter_iff, mem_Ici, mem_Ico]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hs.1.le.trans h1, h3⟩⟩
  have hanti : Antitone (fun s : ℝ ↦ μ.real (Set.Ico s 1)) := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ico_subset_Ico_left hab))
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * μ.real (Set.Ico s 1))
      (Set.Ioo (0 : ℝ) 1) volume := by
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
  have hlhs_eq : ENNReal.ofReal (moment μ n) =
      ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ := by
    rw [moment_def, ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_Ico μ n)
      (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ pow_nonneg ht.1 n)]
  have hrhs_eq : ENNReal.ofReal
      ((n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n : ℝ) * s ^ (n - 1)) * μ (Set.Ico s 1) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint_rhs.const_mul (n : ℝ))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (Nat.cast_nonneg n)
          (mul_nonneg (pow_nonneg hs.1.le _) measureReal_nonneg))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hs.1.le _)),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have h_ofReal : ENNReal.ofReal (moment μ n) =
      ENNReal.ofReal ((n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (n - 1) * μ.real (Set.Ico t 1)) := by
    rw [hlhs_eq, hlint, hrhs_eq]
  have hnonneg_rhs : 0 ≤ (n : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (n - 1) * μ.real (Set.Ico t 1) := by
    refine mul_nonneg (Nat.cast_nonneg n)
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    exact mul_nonneg (pow_nonneg hs.1.le _) measureReal_nonneg
  exact (ENNReal.ofReal_eq_ofReal_iff (moment_nonneg μ n) hnonneg_rhs).mp h_ofReal

end Papers.arxiv_2207_08368
