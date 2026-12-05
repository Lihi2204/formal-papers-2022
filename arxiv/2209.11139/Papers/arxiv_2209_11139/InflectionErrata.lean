module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_11139.InflectionCriteria

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# Moment-Domain Counterexamples to the Decreasing-Density and Inflection Criteria

Counterexamples showing `(interior (pMeanDomain μ)).Nonempty` is necessary in Propositions 1.11–1.12
(`\label{Kovchegov P2}`, lines 246–256), Theorem 2.17
(`\label{criteria}`, lines 427–436), and Corollary 2.18 (`\label{criteria 2}`, lines 438–442) of
Kovchegov, Negrón, Pertel, and Wang (`arXiv:2209.11139v1`, `SkewnessJournalARXIV.tex`), under
standard Lean axioms. Each density is proportional to $x^k / ((x + a)^{k + 1} (\log(x + a))^2)$
on $(0, \infty)$ ($a > 1$, $k \in \{0, 1, 2\}$), forcing $\mathcal{D}_\mu = \{1\}$.

## Main declarations

* `integrableOn_pow_div_log_sq`, `not_integrable_rpow_mul_log_sq`: integrability and $(p - 1)$-st
  moment divergence ($p > 1$) of $x^k / ((x + a)^{k + 1} (\log(x + a))^2)$ on $(0, \infty)$.
* `decHeavyDensity`, `decHeavyMeasure`, `not_isTrulyPositivelySkewed_decHeavyMeasure`:
  counterexample to Propositions 1.11–1.12.
* `cor218Const`, `cor218Density`, `cor218Measure`, `counterexample_cor218`:
  counterexample to Corollary 2.18.
* `thm217Const`, `thm217Density`, `thm217Measure`, `counterexample_thm217`:
  counterexample to Theorem 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2209_11139

/-! ### 1. Heavy-tailed log-squared kernels and shared infrastructure -/

private lemma hd_log_add {a x : ℝ} (hxa : x + a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t + a)) (x + a)⁻¹ x := by
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_log hxa).comp x ((hasDerivAt_id' x).add_const a)

private lemma integral_Ioi_inv_add_log_sq {a L : ℝ} (ha : 1 < a) (hL : 0 ≤ L) :
    IntegrableOn (fun x : ℝ ↦ 1 / ((x + a) * Real.log (x + a) ^ 2)) (Ioi L) volume ∧
      ∫ x in Ioi L, 1 / ((x + a) * Real.log (x + a) ^ 2) = (Real.log (L + a))⁻¹ := by
  have hd : ∀ x ∈ Ici L, HasDerivAt (fun t : ℝ ↦ -(Real.log (t + a))⁻¹)
      (1 / ((x + a) * Real.log (x + a) ^ 2)) x := fun x hx ↦ by
    have hxa : 1 < x + a := by linarith [hL.trans hx]
    have hl := (Real.log_pos hxa).ne'
    convert ((hd_log_add (by linarith)).inv hl).neg using 1
    field_simp
  have hnn : ∀ x ∈ Ioi L, 0 ≤ 1 / ((x + a) * Real.log (x + a) ^ 2) := fun x hx ↦ by
    have hxa : 0 < x + a := by linarith [hL.trans (mem_Ioi.mp hx).le]
    have : 0 < Real.log (x + a) := Real.log_pos (by linarith [hL.trans (mem_Ioi.mp hx).le])
    positivity
  have ht : Tendsto (fun t : ℝ ↦ -(Real.log (t + a))⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop a tendsto_id)).inv_tendsto_atTop.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn ht,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht, zero_sub, neg_neg]⟩

/-- For $a > 1$ and $k \in \mathbb{N}$, $x^k / ((x + a)^{k + 1} (\log(x + a))^2)$ is integrable
on $(0, \infty)$ with strictly positive integral. -/
theorem integrableOn_pow_div_log_sq {a : ℝ} (ha : 1 < a) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)) (Ioi 0)
        volume ∧
      0 < ∫ x in Ioi (0 : ℝ), x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2) := by
  obtain ⟨hint, _⟩ := integral_Ioi_inv_add_log_sq ha le_rfl
  have hk : IntegrableOn (fun x : ℝ ↦ x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2))
      (Ioi 0) volume := by
    refine hint.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hlog : 0 < Real.log (x + a) := Real.log_pos (by linarith)
    have hpow : x ^ k ≤ (x + a) ^ k := pow_le_pow_left₀ hx0.le (by linarith) k
    rw [Real.norm_of_nonneg (by positivity)]
    calc x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)
        ≤ (x + a) ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2) := by gcongr
      _ = 1 / ((x + a) * Real.log (x + a) ^ 2) := by rw [pow_succ', mul_assoc]; field_simp
  refine ⟨hk, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hk]
  · have hs : Function.support
        (fun x : ℝ ↦ x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)) ∩ Ioi 0 = Ioi 0 := by
      ext x; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hx; have hx0 : 0 < x := hx; have hlog := Real.log_pos (by linarith : 1 < x + a)
      positivity
    rw [hs, Real.volume_Ioi]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx; have hlog := Real.log_pos (by linarith : 1 < x + a); positivity

/-- For $a > 1$, $k \in \mathbb{N}$, and $p > 1$, the $(p - 1)$-st absolute moment of
$x^k / ((x + a)^{k + 1} (\log(x + a))^2)$ diverges on $(0, \infty)$. -/
theorem not_integrable_rpow_mul_log_sq {a : ℝ} (ha : 1 < a) (k : ℕ) {p : ℝ} (hp : 1 < p) :
    ¬ IntegrableOn
      (fun x : ℝ ↦ |x| ^ (p - 1) * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)))
      (Ioi 0) volume := by
  intro hint
  set M : ℝ := max a 2
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right a 2)
  have hint_M := hint.mono_set (Ioi_subset_Ioi (by linarith [le_max_right a 2] : 0 ≤ M))
  set α : ℝ := (p - 1) / 4
  have hα : 0 < α := by dsimp [α]; linarith
  set C : ℝ := 2 ^ (k + 1) * (2 ^ α / α) ^ 2
  have hC : 0 < C := by positivity
  have hlow : IntegrableOn (fun x : ℝ ↦ x ^ ((p - 1) / 2 - 1)) (Ioi M) volume := by
    refine (hint_M.const_mul C).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxa : a < x := lt_of_le_of_lt (le_max_left a 2) hx
    have hx2 : 2 < x := lt_of_le_of_lt (le_max_right a 2) hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log (x + a) := Real.log_pos (by linarith)
    have hle1 : Real.log (x + a) ≤ (2 ^ α / α) * x ^ α := by
      have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ x + a) hα
      have h2 := Real.rpow_le_rpow (by positivity) (by linarith : x + a ≤ 2 * x) hα.le
      rw [Real.mul_rpow (by norm_num) hx0.le] at h2
      linarith [div_le_div_of_nonneg_right h2 hα.le,
        show 2 ^ α * x ^ α / α = (2 ^ α / α) * x ^ α by ring]
    have hsq : Real.log (x + a) ^ 2 ≤ (2 ^ α / α) ^ 2 * x ^ ((p - 1) / 2) := by
      have h1 := pow_le_pow_left₀ hl.le hle1 2
      have h2 : (x ^ α) ^ 2 = x ^ ((p - 1) / 2) := by
        rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx0.le]; congr 1; dsimp [α]; ring
      rwa [mul_pow, h2] at h1
    have hpow : (x + a) ^ (k + 1) ≤ 2 ^ (k + 1) * x ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
    have hden : (x + a) ^ (k + 1) * Real.log (x + a) ^ 2 ≤
        C * (x ^ (k + 1) * x ^ ((p - 1) / 2)) := by
      calc (x + a) ^ (k + 1) * Real.log (x + a) ^ 2
          ≤ (2 ^ (k + 1) * x ^ (k + 1)) * ((2 ^ α / α) ^ 2 * x ^ ((p - 1) / 2)) :=
            mul_le_mul hpow hsq (sq_nonneg _) (by positivity)
        _ = C * (x ^ (k + 1) * x ^ ((p - 1) / 2)) := by dsimp [C]; ring
    have hid : x ^ ((p - 1) / 2 - 1) =
        x ^ (p - 1) * x ^ k / (x ^ (k + 1) * x ^ ((p - 1) / 2)) := by
      have h1 : x ^ ((p - 1) / 2 - 1) * (x * x ^ ((p - 1) / 2)) = x ^ (p - 1) := by
        calc x ^ ((p - 1) / 2 - 1) * (x * x ^ ((p - 1) / 2))
            = x ^ ((p - 1) / 2 - 1) * (x ^ (1 : ℝ) * x ^ ((p - 1) / 2)) := by rw [Real.rpow_one]
          _ = x ^ (((p - 1) / 2 - 1) + (1 + (p - 1) / 2)) := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          _ = x ^ (p - 1) := by congr 1; ring
      rw [pow_succ, eq_div_iff (by positivity)]
      calc x ^ ((p - 1) / 2 - 1) * (x ^ k * x * x ^ ((p - 1) / 2))
          = x ^ k * (x ^ ((p - 1) / 2 - 1) * (x * x ^ ((p - 1) / 2))) := by ring
        _ = x ^ (p - 1) * x ^ k := by rw [h1]; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), hid, abs_of_pos hx0]
    calc x ^ (p - 1) * x ^ k / (x ^ (k + 1) * x ^ ((p - 1) / 2))
        = C * (x ^ (p - 1) * x ^ k / (C * (x ^ (k + 1) * x ^ ((p - 1) / 2)))) := by field_simp
      _ ≤ C * (x ^ (p - 1) * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2))) := by
          rw [← mul_div_assoc']; gcongr
  linarith [(integrableOn_Ioi_rpow_iff hM).mp hlow]

private lemma heavyDensity_props {μ : Measure ℝ} {f : ℝ → ℝ} {a c : ℝ} {k : ℕ}
    (ha : 1 < a) (hc : 0 < c) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : Measurable f) (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_eq : ∀ x > 0, f x = c * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)))
    (hc_eq : c = (∫ x in Ioi (0 : ℝ),
      x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2))⁻¹) :
    IsProbabilityMeasure μ ∧ ContDiffOn ℝ 2 f (Ioi 0) ∧ pMeanDomain μ = {1} ∧
      ¬ IsTrulyPositivelySkewedOnDomain μ ∧ ∀ ν₀ : ℝ, ¬ IsTrulyPositivelySkewed μ ν₀ := by
  obtain ⟨hint, hint_pos⟩ := integrableOn_pow_div_log_sq ha k
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · exact (hf_out x hx).ge
    · have hl : 0 < Real.log (x + a) := Real.log_pos (by linarith)
      rw [hf_eq x hx]; positivity
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ]; refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)]
    have hIic : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (f x) = 0 := by
      rw [lintegral_eq_zero_iff' hfm.ennreal_ofReal.aemeasurable.restrict]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx; simp [hf_out x hx]
    have hf_int : IntegrableOn f (Ioi 0) volume :=
      IntegrableOn.congr_fun (hint.const_mul c) (fun x hx ↦ (hf_eq x hx).symm) measurableSet_Ioi
    have hf_one : ∫ x in Ioi (0 : ℝ), f x = 1 := by
      calc ∫ x in Ioi (0 : ℝ), f x
          = ∫ x in Ioi (0 : ℝ), c * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)) :=
            setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hf_eq x hx
        _ = c * ∫ x in Ioi (0 : ℝ), x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2) :=
            integral_const_mul _ _
        _ = 1 := by rw [hc_eq]; exact inv_mul_cancel₀ hint_pos.ne'
    rw [hIic, zero_add, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_ae hf_nn),
      hf_one, ENNReal.ofReal_one]
  have hc2 : ContDiffOn ℝ 2 f (Ioi 0) := by
    have hadd : ContDiffOn ℝ 2 (fun x : ℝ ↦ x + a) (Ioi 0) := contDiffOn_id.add contDiffOn_const
    have hlog : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log (x + a)) (Ioi 0) :=
      hadd.log fun x hx ↦ by linarith [mem_Ioi.mp hx]
    refine (contDiffOn_const.mul ((contDiffOn_id.pow k).div ((hadd.pow (k + 1)).mul (hlog.pow 2))
      fun x hx ↦ ?_)).congr fun x hx ↦ hf_eq x hx
    have hl : 0 < Real.log (x + a) := Real.log_pos (by linarith [mem_Ioi.mp hx])
    have hxa : 0 < x + a := by linarith [mem_Ioi.mp hx]
    positivity
  have hdom : pMeanDomain μ = {1} := by
    ext p; rw [mem_singleton_iff]; constructor
    · intro hp; obtain ⟨hp1, hi⟩ := mem_pMeanDomain_iff.mp hp
      refine le_antisymm (le_of_not_gt fun hpg ↦ ?_) hp1
      rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm.aemeasurable hf_nn] at hi
      have hI : IntegrableOn
          (fun x : ℝ ↦ |x| ^ (p - 1) * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2)))
          (Ioi 0) volume := by
        refine IntegrableOn.congr_fun (hi.integrableOn.const_mul c⁻¹) (fun x hx ↦ ?_)
          measurableSet_Ioi
        simp only [smul_eq_mul]; rw [hf_eq x hx]; field_simp [hc.ne']
      exact not_integrable_rpow_mul_log_sq ha k hpg hI
    · rintro rfl; exact one_mem_pMeanDomain μ
  have hnd : ¬ IsTrulyPositivelySkewedOnDomain μ := by
    rw [isTrulyPositivelySkewedOnDomain_iff, hdom, interior_singleton]
    rintro ⟨⟨p, hp⟩, _⟩; exact hp
  exact ⟨hprob, hc2, hdom, hnd, fun ν₀ h ↦ hnd (isTrulyPositivelySkewed_iff.mp h).1⟩

private lemma continuous_heavyDensity {a c : ℝ} {k : ℕ} (ha : 1 < a) (hk : 1 ≤ k) (f : ℝ → ℝ)
    (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_eq : ∀ x > 0, f x = c * (x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2))) :
    Continuous f := by
  have heq : f = fun x : ℝ ↦
      c * ((max x 0) ^ k / ((max x 0 + a) ^ (k + 1) * Real.log (max x 0 + a) ^ 2)) := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · rw [hf_out x hx, max_eq_right hx, zero_pow (by omega), zero_div, mul_zero]
    · rw [hf_eq x hx, max_eq_left hx.le]
  rw [heq]
  have hmax : Continuous fun x : ℝ ↦ max x 0 := continuous_id.max continuous_const
  have hadd : Continuous fun x : ℝ ↦ max x 0 + a := hmax.fun_add continuous_const
  refine continuous_const.mul ((hmax.pow k).div ((hadd.pow (k + 1)).mul
    ((hadd.log fun x ↦ by linarith [le_max_right x 0]).pow 2)) fun x ↦ ?_)
  have hl := Real.log_pos (by linarith [le_max_right x 0] : 1 < max x 0 + a)
  have hxa : 0 < max x 0 + a := by linarith [le_max_right x 0]
  positivity

private lemma lt_pMean_one_of_Ioc_lt_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hf_meas : Measurable f)
    (hf_out : ∀ x ≤ 0, f x = 0) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_eq : ∀ x > 0, f x = c * g x) (hg_int : IntegrableOn g (Ioi 0) volume)
    (hc_eq : c = (∫ x in Ioi (0 : ℝ), g x)⁻¹)
    (hlt : ∫ x in Ioc 0 B, g x < ∫ x in Ioi B, g x) : B < pMean μ 1 := by
  have hsplit : ∫ x in Ioi (0 : ℝ), g x = (∫ x in Ioc 0 B, g x) + ∫ x in Ioi B, g x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hB.le)),
      Ioc_union_Ioi_eq_Ioi hB.le]
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦
    (le_or_gt x 0).elim (fun h ↦ (hf_out x h).ge) fun h ↦ (hf_pos x h).le
  have hf_int := TauCeti.Probability.integrable_of_eq_withDensity hμ hf_meas.aemeasurable hf_nn
  have hcdf_B : cdf μ B = c * ∫ x in Ioc 0 B, g x := by
    rw [cdf_eq_real, hμ, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae hf_nn) measurableSet_Iic hf_meas.aemeasurable.restrict,
      ← Iic_union_Ioc_eq_Iic hB.le, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hf_out x hx, zero_add, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hf_eq x hx.1
  have hcdf_lt : cdf μ B < 1 / 2 := by
    have hgt0 : 0 < ∫ x in Ioi (0 : ℝ), g x := inv_pos.mp (hc_eq ▸ hc)
    rw [hcdf_B, hc_eq, inv_mul_lt_iff₀ hgt0]; linarith
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hf_meas.aemeasurable hf_out hf_pos
  rw [pMean_one_eq_of_hasUniqueMedian hm]
  by_contra hle; push Not at hle
  linarith [monotone_cdf μ hle, (hasUniqueMedian_iff.mp hm).1]

private lemma integral_Ioi_pow_div_log_sq_ge {a B : ℝ} (ha : 1 < a) (hB : 0 < B) (k : ℕ)
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2))
      (Ioi 0) volume) :
    (B / (B + a)) ^ k * (Real.log (B + a))⁻¹ ≤
      ∫ x in Ioi B, x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2) := by
  obtain ⟨hlog, heq⟩ := integral_Ioi_inv_add_log_sq ha hB.le
  rw [← heq, ← integral_const_mul]
  refine setIntegral_mono_on (hlog.const_mul _) (hint.mono_set (Ioi_subset_Ioi hB.le))
    measurableSet_Ioi fun x hx ↦ ?_
  have hxB : B < x := hx
  have hx0 : 0 < x := hB.trans hxB
  have hl : 0 < Real.log (x + a) := Real.log_pos (by linarith)
  have hrat : B / (B + a) ≤ x / (x + a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hk := pow_le_pow_left₀ (by positivity) hrat k
  calc (B / (B + a)) ^ k * (1 / ((x + a) * Real.log (x + a) ^ 2))
      ≤ (x / (x + a)) ^ k * (1 / ((x + a) * Real.log (x + a) ^ 2)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = x ^ k / ((x + a) ^ (k + 1) * Real.log (x + a) ^ 2) := by
        rw [div_pow, pow_succ' (x + a) k]; field_simp

private lemma modePoly_root {m a L R : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hL : 0 ≤ L) (hLR : L < R)
    (hlog : m + 2 ≤ Real.log a)
    (hposL : 0 < (m * a - L) * Real.log (L + a) - 2 * L)
    (hnegR : (m * a - R) * Real.log (R + a) - 2 * R < 0) :
    ∃ ν₀ ∈ Ioo L R,
      (∀ x ∈ Ioo 0 ν₀, 0 < (m * a - x) * Real.log (x + a) - 2 * x) ∧
      (∀ x > ν₀, (m * a - x) * Real.log (x + a) - 2 * x < 0) := by
  let P : ℝ → ℝ := fun x ↦ (m * a - x) * Real.log (x + a) - 2 * x
  have hcont : ContinuousOn P (Ici 0) := by
    fun_prop (disch := intro x (hx : 0 ≤ x); positivity)
  have hanti : StrictAntiOn P (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hL_ge := hlog.trans (Real.log_le_log ha (by linarith : a ≤ x + a))
    have hd := (((hasDerivAt_const x (m * a)).fun_sub (hasDerivAt_id' x)).fun_mul
      (hd_log_add (a := a) (by linarith))).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
    have hrat : (m * a - x) * (x + a)⁻¹ ≤ m := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; nlinarith [hx.le]
    change deriv P x < 0; rw [hd.deriv]; linarith
  obtain ⟨ν₀, hmem, h0⟩ := intermediate_value_Icc' hLR.le
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hL))) ⟨hnegR.le, hposL.le⟩
  have hgt : L < ν₀ := lt_of_le_of_ne hmem.1 fun h ↦ by subst h; linarith
  have hlt : ν₀ < R := lt_of_le_of_ne hmem.2 fun h ↦ by subst h; linarith
  exact ⟨ν₀, ⟨hgt, hlt⟩,
    fun x hx ↦ h0 ▸ hanti hx.1.le (hL.trans hmem.1) hx.2,
    fun x hx ↦ h0 ▸ hanti (hL.trans hmem.1) (hL.trans (hmem.1.trans hx.le)) hx⟩

private lemma isUniqueMode_of_deriv_sign {f : ℝ → ℝ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (hf_cont : ContinuousOn f (Ioi 0))
    (hpos : ∀ x ∈ Ioo 0 ν₀, 0 < deriv f x) (hneg : ∀ x > ν₀, deriv f x < 0) :
    (MonotoneOn f (Ioc 0 ν₀) ∧ AntitoneOn f (Ici ν₀)) ∧ IsUniqueMode f (Ioi 0) ν₀ := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioc 0 ν₀) (hf_cont.mono Ioc_subset_Ioi_self)
    fun x hx ↦ hpos x (by rwa [interior_Ioc] at hx)
  have hanti := strictAntiOn_of_deriv_neg (convex_Ici ν₀)
    (hf_cont.mono fun _ hx ↦ hν₀.trans_le hx) fun x hx ↦ hneg x (by rwa [interior_Ici] at hx)
  refine ⟨⟨hmono.monotoneOn, hanti.antitoneOn⟩, isUniqueMode_iff.mpr ⟨hν₀, fun x hx hne ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hx, hlt.le⟩ ⟨hν₀, le_rfl⟩ hlt
  · exact hanti le_rfl hgt.le hgt

private lemma hasExactInflectionPoints_of_one {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hneg : ∀ x ∈ Ioo 0 θ, deriv (deriv f) x < 0) (hzero : deriv (deriv f) θ = 0)
    (hpos : ∀ x > θ, 0 < deriv (deriv f) x) : HasExactInflectionPoints f {θ} := by
  rw [hasExactInflectionPoints_iff]
  refine ⟨fun x hx ↦ ?_, fun θ' hθ' ↦ ?_⟩
  · rw [Set.mem_sdiff, mem_Ioi, mem_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · exact (hneg x ⟨hx.1, hlt⟩).ne
    · exact (hpos x hgt).ne'
  · rw [mem_singleton_iff] at hθ'; rw [hθ']
    refine ⟨hθ, hzero, fun δ hδ ↦ ⟨⟨θ + δ / 2, ⟨⟨by linarith, by linarith⟩, by
      rw [mem_Ioi]; linarith⟩, hpos _ (by linarith)⟩, ?_⟩⟩
    set m := min (θ / 2) (δ / 2)
    have hm : 0 < m := lt_min (half_pos hθ) (half_pos hδ)
    exact ⟨θ - m, ⟨⟨by linarith [min_le_right (θ / 2) (δ / 2)], by linarith⟩,
      by rw [mem_Ioi]; linarith [min_le_left (θ / 2) (δ / 2)]⟩,
      hneg _ ⟨by linarith [min_le_left (θ / 2) (δ / 2)], by linarith⟩⟩

private lemma hasExactInflectionPoints_of_two {f : ℝ → ℝ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (h1 : ∀ x ∈ Ioo 0 θ₁, 0 < deriv (deriv f) x)
    (hz1 : deriv (deriv f) θ₁ = 0) (h2 : ∀ x ∈ Ioo θ₁ θ₂, deriv (deriv f) x < 0)
    (hz2 : deriv (deriv f) θ₂ = 0) (h3 : ∀ x > θ₂, 0 < deriv (deriv f) x) :
    HasExactInflectionPoints f {θ₁, θ₂} := by
  rw [hasExactInflectionPoints_iff]
  refine ⟨fun x hx ↦ ?_, fun θ hθ ↦ ?_⟩
  · simp only [Set.mem_sdiff, mem_Ioi, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases lt_or_gt_of_ne hx.2.1 with hlt1 | hgt1
    · exact (h1 x ⟨hx.1, hlt1⟩).ne'
    · rcases lt_or_gt_of_ne hx.2.2 with hlt2 | hgt2
      · exact (h2 x ⟨hgt1, hlt2⟩).ne
      · exact (h3 x hgt2).ne'
  · rcases mem_insert_iff.mp hθ with hθ_eq | hθ_eq
    · rw [hθ_eq]
      refine ⟨hθ₁, hz1, fun δ hδ ↦ ⟨?_, ?_⟩⟩
      · set r := min (θ₁ / 2) (δ / 2)
        have hr : 0 < r := lt_min (half_pos hθ₁) (half_pos hδ)
        exact ⟨θ₁ - r, ⟨⟨by linarith [min_le_right (θ₁ / 2) (δ / 2)], by linarith⟩,
          by rw [mem_Ioi]; linarith [min_le_left (θ₁ / 2) (δ / 2)]⟩,
          h1 _ ⟨by linarith [min_le_left (θ₁ / 2) (δ / 2)], by linarith⟩⟩
      · set r := min ((θ₂ - θ₁) / 2) (δ / 2)
        have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hθ₁₂)) (half_pos hδ)
        exact ⟨θ₁ + r, ⟨⟨by linarith, by linarith [min_le_right ((θ₂ - θ₁) / 2) (δ / 2)]⟩,
          by rw [mem_Ioi]; linarith⟩,
          h2 _ ⟨by linarith, by linarith [min_le_left ((θ₂ - θ₁) / 2) (δ / 2)]⟩⟩
    · rw [mem_singleton_iff] at hθ_eq; rw [hθ_eq]
      refine ⟨hθ₁.trans hθ₁₂, hz2, fun δ hδ ↦ ⟨⟨θ₂ + δ / 2, ⟨⟨by linarith, by linarith⟩, by
        rw [mem_Ioi]; linarith⟩, h3 _ (by linarith)⟩, ?_⟩⟩
      set r := min ((θ₂ - θ₁) / 2) (δ / 2)
      have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hθ₁₂)) (half_pos hδ)
      exact ⟨θ₂ - r, ⟨⟨by linarith [min_le_right ((θ₂ - θ₁) / 2) (δ / 2)], by linarith⟩,
        hθ₁.trans (by linarith [min_le_left ((θ₂ - θ₁) / 2) (δ / 2)])⟩,
        h2 _ ⟨by linarith [min_le_left ((θ₂ - θ₁) / 2) (δ / 2)], by linarith⟩⟩

private lemma strictConvexOn_two_roots_signs {g : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (hc : StrictConvexOn ℝ (Ici 0) g) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hz1 : g θ₁ = 0) (hz2 : g θ₂ = 0) :
    (∀ x ∈ Ioo 0 θ₁, 0 < g x) ∧ (∀ x ∈ Ioo θ₁ θ₂, g x < 0) ∧ (∀ x > θ₂, 0 < g x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < θ₂ - x := by linarith [hx.2]
    have hlt := hc.2 hx.1.le (hθ₁.trans hθ₁₂).le (by linarith [hx.2])
      (div_pos (sub_pos.mpr hθ₁₂) hpos) (div_pos (sub_pos.mpr hx.2) hpos)
      (by field_simp [hpos.ne']; ring)
    rw [show ((θ₂ - θ₁) / (θ₂ - x)) • x + ((θ₁ - x) / (θ₂ - x)) • θ₂ = θ₁ by
        simp only [smul_eq_mul]; field_simp [hpos.ne']; ring,
      hz1, hz2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hlt
    exact (mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hθ₁₂) hpos)).mp hlt
  · have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ₁₂
    have hlt := hc.2 hθ₁.le (hθ₁.trans hθ₁₂).le hθ₁₂.ne
      (div_pos (sub_pos.mpr hx.2) hpos) (div_pos (sub_pos.mpr hx.1) hpos)
      (by field_simp [hpos.ne']; ring)
    rw [show ((θ₂ - x) / (θ₂ - θ₁)) • θ₁ + ((x - θ₁) / (θ₂ - θ₁)) • θ₂ = x by
        simp only [smul_eq_mul]; field_simp [hpos.ne']; ring, hz1, hz2] at hlt
    simpa only [smul_eq_mul, mul_zero, add_zero] using hlt
  · have hpos : 0 < x - θ₁ := by linarith
    have hlt := hc.2 hθ₁.le (hθ₁.trans (hθ₁₂.trans hx)).le (by linarith)
      (div_pos (sub_pos.mpr hx) hpos) (div_pos (sub_pos.mpr hθ₁₂) hpos)
      (by field_simp [hpos.ne']; ring)
    rw [show ((x - θ₂) / (x - θ₁)) • θ₁ + ((θ₂ - θ₁) / (x - θ₁)) • x = θ₂ by
        simp only [smul_eq_mul]; field_simp [hpos.ne']; ring,
      hz1, hz2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hlt
    exact (mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hθ₁₂) hpos)).mp hlt

/-! ### 2. Propositions 1.11–1.12 counterexample (`decHeavyDensity`, `decHeavyMeasure`) -/

/-- Strictly decreasing density on $(0, \infty)$ with total mass $1$ and empty-interior moment
domain $\{1\}$, refuting the unbounded decreasing-density criterion without
`(interior (pMeanDomain μ)).Nonempty`. -/
def decHeavyDensity (x : ℝ) : ℝ :=
  if 0 < x then 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 2) else 0

/-- Defining formula for `decHeavyDensity`. -/
theorem decHeavyDensity_def : decHeavyDensity = fun x : ℝ ↦
    if 0 < x then 1 / ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 2) else 0 := by rfl

/-- Evaluation of `decHeavyDensity` in simp-normal form. -/
theorem decHeavyDensity_apply (x : ℝ) : decHeavyDensity x =
    if 0 < x then ((x + Real.exp 1) * Real.log (x + Real.exp 1) ^ 2)⁻¹ else 0 := by
  simp only [decHeavyDensity_def, one_div]

/-- For $x \le 0$, `decHeavyDensity x = 0`. -/
theorem decHeavyDensity_of_nonpos {x : ℝ} (hx : x ≤ 0) : decHeavyDensity x = 0 := by
  simp only [decHeavyDensity_apply, hx.not_gt, ↓reduceIte]

/-- For $x > 0$, `decHeavyDensity x` is strictly positive. -/
theorem decHeavyDensity_pos {x : ℝ} (hx : 0 < x) : 0 < decHeavyDensity x := by
  simp only [decHeavyDensity_apply, hx, ↓reduceIte]
  have hlog : 0 < Real.log (x + Real.exp 1) :=
    Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
  positivity

/-- Probability measure with density `decHeavyDensity` on $\mathbb{R}$. -/
def decHeavyMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (decHeavyDensity x)

/-- Defining formula for `decHeavyMeasure`. -/
theorem decHeavyMeasure_def :
    decHeavyMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (decHeavyDensity x) := by rfl

private lemma measurable_decHeavyDensity : Measurable decHeavyDensity := by
  rw [decHeavyDensity_def]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma decHeavy_props :
    IsProbabilityMeasure decHeavyMeasure ∧ pMeanDomain decHeavyMeasure = {1} ∧
      ¬ IsTrulyPositivelySkewedOnDomain decHeavyMeasure ∧
      ∀ ν₀ : ℝ, ¬ IsTrulyPositivelySkewed decHeavyMeasure ν₀ := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hc_eq : (1 : ℝ) = (∫ x in Ioi (0 : ℝ),
      x ^ 0 / ((x + Real.exp 1) ^ (0 + 1) * Real.log (x + Real.exp 1) ^ 2))⁻¹ := by
    have h1 := (integral_Ioi_inv_add_log_sq he le_rfl).2
    rw [zero_add, Real.log_exp, inv_one] at h1
    simp only [pow_zero, pow_one, zero_add]; rw [h1, inv_one]
  obtain ⟨hp, _, hd, hnd, hn⟩ := heavyDensity_props (k := 0) he zero_lt_one decHeavyMeasure_def
    measurable_decHeavyDensity (fun _ ↦ decHeavyDensity_of_nonpos)
    (fun x hx ↦ by
      simp only [decHeavyDensity_apply, hx, ↓reduceIte, pow_zero, zero_add, pow_one, one_mul,
        one_div]) hc_eq
  exact ⟨hp, hd, hnd, hn⟩

/-- `decHeavyMeasure` is a probability measure. -/
theorem isProbabilityMeasure_decHeavyMeasure : IsProbabilityMeasure decHeavyMeasure :=
  decHeavy_props.1

/-- `decHeavyDensity` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_decHeavyDensity_Ioi : StrictAntiOn decHeavyDensity (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog_x : 0 < Real.log (x + Real.exp 1) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (x + Real.exp 1) < Real.log (y + Real.exp 1) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hden := mul_lt_mul' (by linarith : x + Real.exp 1 ≤ y + Real.exp 1)
    (pow_lt_pow_left₀ hlog_lt hlog_x.le (by norm_num))
    (sq_nonneg _) (by linarith)
  simp only [decHeavyDensity_apply, hx0, (hx0.trans hxy), ↓reduceIte]
  exact inv_strictAnti₀ (mul_pos (by linarith) (sq_pos_of_pos hlog_x)) hden

/-- `decHeavyMeasure` has a unique positive median. -/
theorem hasUniqueMedian_decHeavyMeasure : ∃ m > 0, HasUniqueMedian decHeavyMeasure m := by
  have := isProbabilityMeasure_decHeavyMeasure
  exact hasUniqueMedian_of_withDensity_pos_Ioi decHeavyMeasure_def
    measurable_decHeavyDensity.aemeasurable (fun _ ↦ decHeavyDensity_of_nonpos)
    fun _ ↦ decHeavyDensity_pos

/-- The moment domain of `decHeavyMeasure` is $\{1\}$. -/
theorem pMeanDomain_decHeavyMeasure : pMeanDomain decHeavyMeasure = {1} := decHeavy_props.2.1

/-- Counterexample showing `(interior (pMeanDomain μ)).Nonempty` is necessary for the unbounded
half-line decreasing-density criteria: `decHeavyMeasure` has strictly decreasing positive density
on $(0, \infty)$ and unique median, yet $\mathcal{D}_\mu = \{1\}$ so it is neither truly positively
skewed on its domain nor with mode $0$. -/
theorem not_isTrulyPositivelySkewed_decHeavyMeasure :
    ¬ IsTrulyPositivelySkewed decHeavyMeasure 0 ∧
      ¬ IsTrulyPositivelySkewedOnDomain decHeavyMeasure :=
  ⟨decHeavy_props.2.2.2 0, decHeavy_props.2.2.1⟩

/-! ### 3. Corollary 2.18 counterexample (`cor218Density`, `cor218Measure`) -/

/-- Normalizing constant for the heavy-tailed one-inflection counterexample density. -/
def cor218Const : ℝ :=
  (∫ x in Ioi (0 : ℝ), x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))⁻¹

/-- Defining equation for `cor218Const`. -/
theorem cor218Const_def : cor218Const =
    (∫ x in Ioi (0 : ℝ), x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))⁻¹ := by rfl

private lemma cor218Kernel_integrable :
    IntegrableOn (fun x : ℝ ↦ x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))
        (Ioi 0) volume ∧
      0 < ∫ x in Ioi (0 : ℝ), x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2) := by
  simpa only [pow_one] using
    integrableOn_pow_div_log_sq (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)) 1

/-- Positivity of `cor218Const`. -/
theorem cor218Const_pos : 0 < cor218Const := by
  rw [cor218Const_def]; exact inv_pos.mpr cor218Kernel_integrable.2

/-- Continuous $C^2(0, \infty)$ unimodal density refuting the one-inflection-point criterion on
$(0, \infty)$ without `(interior (pMeanDomain μ)).Nonempty`. -/
def cor218Density (x : ℝ) : ℝ :=
  if 0 < x then cor218Const * (x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))
  else 0

/-- Defining equation for `cor218Density`. -/
theorem cor218Density_def : cor218Density = fun x : ℝ ↦
    if 0 < x then cor218Const * (x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))
    else 0 := by rfl

/-- Evaluation of `cor218Density` in simp-normal form. -/
theorem cor218Density_apply (x : ℝ) : cor218Density x =
    if 0 < x then cor218Const * (x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2))
    else 0 := by rfl

/-- For $x \le 0$, `cor218Density x = 0`. -/
theorem cor218Density_of_nonpos {x : ℝ} (hx : x ≤ 0) : cor218Density x = 0 := by
  simp only [cor218Density_apply, hx.not_gt, ↓reduceIte]

/-- For $x > 0$, `cor218Density x` is strictly positive. -/
theorem cor218Density_pos {x : ℝ} (hx : 0 < x) : 0 < cor218Density x := by
  simp only [cor218Density_apply, hx, ↓reduceIte]
  have hlog := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)] :
    1 < x + Real.exp 3)
  have hc := cor218Const_pos; positivity

/-- Probability measure with density `cor218Density` on $\mathbb{R}$. -/
def cor218Measure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cor218Density x)

/-- Defining formula for `cor218Measure`. -/
theorem cor218Measure_def :
    cor218Measure = volume.withDensity fun x ↦ ENNReal.ofReal (cor218Density x) := by rfl

/-- `cor218Density` is continuous on $\mathbb{R}$. -/
theorem continuous_cor218Density : Continuous cor218Density :=
  continuous_heavyDensity (c := cor218Const) (k := 1)
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)) le_rfl
    cor218Density (fun _ ↦ cor218Density_of_nonpos) fun x hx ↦ by
      simp only [cor218Density_apply, hx, ↓reduceIte, pow_one]

private lemma cor218_props :
    IsProbabilityMeasure cor218Measure ∧ ContDiffOn ℝ 2 cor218Density (Ioi 0) ∧
      pMeanDomain cor218Measure = {1} ∧ ∀ ν₀ : ℝ, ¬ IsTrulyPositivelySkewed cor218Measure ν₀ :=
  let h := heavyDensity_props (k := 1) (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3))
    cor218Const_pos cor218Measure_def continuous_cor218Density.measurable
    (fun _ ↦ cor218Density_of_nonpos)
    (fun x hx ↦ by simp only [cor218Density_apply, hx, ↓reduceIte, pow_one])
    (by rw [cor218Const_def]; simp only [pow_one])
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- `cor218Density` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_cor218Density : ContDiffOn ℝ 2 cor218Density (Ioi 0) := cor218_props.2.1

/-- `cor218Measure` is a probability measure. -/
theorem isProbabilityMeasure_cor218Measure : IsProbabilityMeasure cor218Measure := cor218_props.1

/-- The moment domain of `cor218Measure` is $\{1\}$. -/
theorem pMeanDomain_cor218Measure : pMeanDomain cor218Measure = {1} := cor218_props.2.2.1

private lemma deriv_cor218Density {x : ℝ} (hx : 0 < x) :
    deriv cor218Density x =
      cor218Const * ((Real.exp 3 - x) * Real.log (x + Real.exp 3) - 2 * x) /
        ((x + Real.exp 3) ^ 3 * Real.log (x + Real.exp 3) ^ 3) := by
  have ha1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)
  have hlog : 0 < Real.log (x + Real.exp 3) := Real.log_pos (by linarith)
  have hev : cor218Density =ᶠ[𝓝 x]
      fun t : ℝ ↦ cor218Const * (t / ((t + Real.exp 3) ^ 2 * Real.log (t + Real.exp 3) ^ 2)) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      simp only [cor218Density_apply, mem_Ioi.mp ht, ↓reduceIte]
  have hadd : HasDerivAt (fun t : ℝ ↦ t + Real.exp 3) 1 x := by
    simpa only [add_zero] using (hasDerivAt_id' x).add_const (Real.exp 3)
  have hd := (((hasDerivAt_id' x).fun_div
    ((hadd.fun_pow 2).fun_mul ((hd_log_add (by linarith)).fun_pow 2)) (by positivity)).const_mul
      cor218Const).congr_of_eventuallyEq hev
  rw [hd.deriv]; field_simp; ring

private lemma deriv2_cor218Density {x : ℝ} (hx : 0 < x) :
    deriv (deriv cor218Density) x = 2 * cor218Const *
        (x * (Real.log (x + Real.exp 3) ^ 2 + 3 * Real.log (x + Real.exp 3) + 3) -
          2 * Real.exp 3 * (Real.log (x + Real.exp 3) ^ 2 + Real.log (x + Real.exp 3))) /
        ((x + Real.exp 3) ^ 4 * Real.log (x + Real.exp 3) ^ 4) := by
  have ha1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)
  have hlog : 0 < Real.log (x + Real.exp 3) := Real.log_pos (by linarith)
  have hev : deriv cor218Density =ᶠ[𝓝 x] fun t : ℝ ↦ cor218Const *
      ((Real.exp 3 - t) * Real.log (t + Real.exp 3) - 2 * t) /
      ((t + Real.exp 3) ^ 3 * Real.log (t + Real.exp 3) ^ 3) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ deriv_cor218Density ht
  have hadd : HasDerivAt (fun t : ℝ ↦ t + Real.exp 3) 1 x := by
    simpa only [add_zero] using (hasDerivAt_id' x).add_const (Real.exp 3)
  have hL := hd_log_add (by linarith : x + Real.exp 3 ≠ 0)
  have ham : HasDerivAt (fun t : ℝ ↦ Real.exp 3 - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (Real.exp 3)).fun_sub (hasDerivAt_id' x)
  have hd := ((((ham.fun_mul hL).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))).const_mul
    cor218Const).fun_div ((hadd.fun_pow 3).fun_mul (hL.fun_pow 3))
    (by positivity)).congr_of_eventuallyEq hev
  rw [hd.deriv]; field_simp; ring

private lemma cor218_inflection_exists :
    ∃ θ ∈ Ioo (Real.exp 3) (2 * Real.exp 3), HasExactInflectionPoints cor218Density {θ} := by
  have ha1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)
  have ha0 : 0 < Real.exp 3 := by linarith
  let Q : ℝ → ℝ := fun x ↦
    x * (Real.log (x + Real.exp 3) ^ 2 + 3 * Real.log (x + Real.exp 3) + 3) -
      2 * Real.exp 3 * (Real.log (x + Real.exp 3) ^ 2 + Real.log (x + Real.exp 3))
  have hcont : ContinuousOn Q (Ici 0) := by
    fun_prop (disch := intro x (hx : 0 ≤ x); positivity)
  have hmono : StrictMonoOn Q (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := hx
    have hL_pos : 0 < Real.log (x + Real.exp 3) := Real.log_pos (by linarith)
    have hL := hd_log_add (by linarith : x + Real.exp 3 ≠ 0)
    have hq : 0 < Real.log (x + Real.exp 3) ^ 2 - Real.log (x + Real.exp 3) + 1 := by
      nlinarith [sq_nonneg (Real.log (x + Real.exp 3) - 1 / 2)]
    have hd : HasDerivAt Q
        ((x * (Real.log (x + Real.exp 3) ^ 2 + 5 * Real.log (x + Real.exp 3) + 6) +
          Real.exp 3 * (Real.log (x + Real.exp 3) ^ 2 - Real.log (x + Real.exp 3) + 1)) /
          (x + Real.exp 3)) x := by
      refine (((hasDerivAt_id' x).fun_mul (((hL.fun_pow 2).fun_add
        (hL.const_mul 3)).add_const 3)).fun_sub
        (((hL.fun_pow 2).fun_add hL).const_mul (2 * Real.exp 3))).congr_deriv ?_
      field_simp [show x + Real.exp 3 ≠ 0 by linarith]; ring
    change 0 < deriv Q x; rw [hd.deriv]; positivity
  have ha_neg : Q (Real.exp 3) < 0 := by
    have hL3 : 3 < Real.log (Real.exp 3 + Real.exp 3) := by
      simpa only [Real.log_exp] using Real.log_lt_log ha0 (by linarith : Real.exp 3 < _)
    have hid : Q (Real.exp 3) = Real.exp 3 * (3 - Real.log (Real.exp 3 + Real.exp 3) *
        (Real.log (Real.exp 3 + Real.exp 3) - 1)) := by dsimp [Q]; ring
    rw [hid]; exact mul_neg_of_pos_of_neg ha0 (by nlinarith)
  have h2a_pos : 0 < Q (2 * Real.exp 3) := by
    have hL0 : 0 < Real.log (2 * Real.exp 3 + Real.exp 3) := Real.log_pos (by linarith)
    have hid : Q (2 * Real.exp 3) =
        2 * Real.exp 3 * (2 * Real.log (2 * Real.exp 3 + Real.exp 3) + 3) := by dsimp [Q]; ring
    rw [hid]; positivity
  obtain ⟨θ, hθ_mem, hθ0⟩ := intermediate_value_Icc (by linarith : Real.exp 3 ≤ 2 * Real.exp 3)
    (hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0.le))) ⟨ha_neg.le, h2a_pos.le⟩
  have hgt : Real.exp 3 < θ := lt_of_le_of_ne hθ_mem.1 fun h ↦ by subst h; linarith
  have hlt : θ < 2 * Real.exp 3 := lt_of_le_of_ne hθ_mem.2 fun h ↦ by subst h; linarith
  have hc := cor218Const_pos
  refine ⟨θ, ⟨hgt, hlt⟩, hasExactInflectionPoints_of_one (ha0.trans hgt) (fun x hx ↦ ?_) ?_
    fun x hx ↦ ?_⟩
  · have hx0 : 0 < x := hx.1; have hlog := Real.log_pos (by linarith : 1 < x + Real.exp 3)
    have hneg : Q x < 0 := hθ0 ▸ hmono hx0.le (ha0.trans hgt).le hx.2
    rw [deriv2_cor218Density hx0]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) (by positivity)
  · rw [deriv2_cor218Density (ha0.trans hgt)]; change 2 * cor218Const * Q θ / _ = 0
    rw [hθ0, mul_zero, zero_div]
  · have hx0 : 0 < x := ha0.trans (hgt.trans hx)
    have hlog := Real.log_pos (by linarith : 1 < x + Real.exp 3)
    have hpos : 0 < Q x := hθ0 ▸ hmono (ha0.trans hgt).le hx0.le hx
    rw [deriv2_cor218Density hx0]; positivity

private lemma cor218_median_gt : (3 / 2 : ℝ) * Real.exp 3 < pMean cor218Measure 1 := by
  have := isProbabilityMeasure_cor218Measure
  set B : ℝ := (3 / 2 : ℝ) * Real.exp 3
  have ha1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)
  have ha0 : 0 < Real.exp 3 := by linarith
  have hB : 0 < B := by positivity
  have hIoc : ∫ x in Ioc 0 B,
      x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2) ≤ 1 / 24 := by
    have hm : ∫ x in Ioc 0 B, x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2) ≤
        ∫ _ in Ioc 0 B, (1 / (36 * Real.exp 3)) := by
      refine setIntegral_mono_on (cor218Kernel_integrable.1.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have hlog3 : 3 ≤ Real.log (x + Real.exp 3) := by
        simpa only [Real.log_exp] using Real.log_le_log ha0 (by linarith)
      have hlog_sq : 9 ≤ Real.log (x + Real.exp 3) ^ 2 := by nlinarith
      have hquad : 4 * Real.exp 3 * x ≤ (x + Real.exp 3) ^ 2 := by
        nlinarith [sq_nonneg (x - Real.exp 3)]
      have hden : 36 * Real.exp 3 * x ≤ (x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2 :=
        calc 36 * Real.exp 3 * x = 4 * Real.exp 3 * x * 9 := by ring
          _ ≤ (x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2 :=
            mul_le_mul hquad hlog_sq (by norm_num) (sq_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hB.le, sub_zero, smul_eq_mul] at hm
    calc _ ≤ B * (1 / (36 * Real.exp 3)) := hm
      _ = 1 / 24 := by dsimp [B]; field_simp [ha0.ne']; norm_num
  have hIoi : 3 / 20 < ∫ x in Ioi B,
      x / ((x + Real.exp 3) ^ 2 * Real.log (x + Real.exp 3) ^ 2) := by
    have hge := integral_Ioi_pow_div_log_sq_ge ha1 hB 1
      (by simpa only [pow_one] using cor218Kernel_integrable.1)
    have hlog_lt : Real.log (B + Real.exp 3) < 4 := by
      have hBa : B + Real.exp 3 = (5 / 2 : ℝ) * Real.exp 3 := by dsimp [B]; ring
      rw [hBa, Real.log_mul (by norm_num) ha0.ne', Real.log_exp]
      linarith [(Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 5 / 2)).mpr
        (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)]
    have hinv : 1 / 4 < (Real.log (B + Real.exp 3))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.log_pos (by linarith)) hlog_lt
    have hrat : (B / (B + Real.exp 3)) ^ 1 = 3 / 5 := by dsimp [B]; field_simp [ha0.ne']; norm_num
    rw [hrat] at hge; simp only [pow_one] at hge; linarith
  exact lt_pMean_one_of_Ioc_lt_Ioi cor218Const_pos hB cor218Measure_def
    continuous_cor218Density.measurable (fun _ ↦ cor218Density_of_nonpos)
    (fun _ ↦ cor218Density_pos) (fun x hx ↦ by simp only [cor218Density_apply, hx, ↓reduceIte])
    cor218Kernel_integrable.1 cor218Const_def (by linarith)

/-- Counterexample to the one-inflection-point criterion on $(0, \infty)$ without
`(interior (pMeanDomain μ)).Nonempty`: `cor218Measure` has continuous $C^2(0, \infty)$ unimodal
density with unique mode $\nu_0 \in (0, e^3)$, unique inflection point $\theta \in (e^3, 2 e^3)$,
and $(\nu_0 + \theta)/2 < \nu_1$, yet $\mathcal{D}_\mu = \{1\}$ so it is not truly positively
skewed. -/
theorem counterexample_cor218 :
    ∃ ν₀ θ : ℝ, 0 < ν₀ ∧ ν₀ < Real.exp 3 ∧ Real.exp 3 < θ ∧ θ < 2 * Real.exp 3 ∧
      IsUniqueMode cor218Density (Ioi 0) ν₀ ∧
      (MonotoneOn cor218Density (Ioc 0 ν₀) ∧ AntitoneOn cor218Density (Ici ν₀)) ∧
      HasExactInflectionPoints cor218Density {θ} ∧
      (ν₀ + θ) / 2 < pMean cor218Measure 1 ∧ pMeanDomain cor218Measure = {1} ∧
      ¬ IsTrulyPositivelySkewed cor218Measure ν₀ := by
  have ha1 : 1 < Real.exp 3 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 3)
  have ha0 : 0 < Real.exp 3 := by linarith
  obtain ⟨ν₀, hν₀_mem, hposP, hnegP⟩ := modePoly_root (m := 1) (L := 0) (R := Real.exp 3)
    zero_le_one ha0 le_rfl ha0 (by rw [Real.log_exp]; norm_num)
    (by rw [one_mul, zero_add, sub_zero, mul_zero, sub_zero, Real.log_exp]; linarith)
    (by rw [one_mul, sub_self, zero_mul, zero_sub]; linarith)
  have hc := cor218Const_pos
  have hpos : ∀ x ∈ Ioo 0 ν₀, 0 < deriv cor218Density x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1; have hlog := Real.log_pos (by linarith : 1 < x + Real.exp 3)
    rw [deriv_cor218Density hx0]; have := hposP x hx; rw [one_mul] at this; positivity
  have hneg : ∀ x > ν₀, deriv cor218Density x < 0 := fun x hx ↦ by
    have hx0 : 0 < x := hν₀_mem.1.trans hx
    have hlog := Real.log_pos (by linarith : 1 < x + Real.exp 3)
    rw [deriv_cor218Density hx0]; have hP := hnegP x hx; rw [one_mul] at hP
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hP) (by positivity)
  obtain ⟨θ, hθ_mem, hinf⟩ := cor218_inflection_exists
  obtain ⟨huni, hum⟩ := isUniqueMode_of_deriv_sign hν₀_mem.1
    continuous_cor218Density.continuousOn hpos hneg
  exact ⟨ν₀, θ, hν₀_mem.1, hν₀_mem.2, hθ_mem.1, hθ_mem.2, hum, huni, hinf,
    (by linarith [hν₀_mem.2, hθ_mem.2] : (ν₀ + θ) / 2 < (3 / 2 : ℝ) * Real.exp 3).trans
      cor218_median_gt,
    pMeanDomain_cor218Measure, cor218_props.2.2.2 ν₀⟩

/-! ### 4. Theorem 2.17 counterexample (`thm217Density`, `thm217Measure`) -/

/-- Normalizing constant for the heavy-tailed two-inflection counterexample density. -/
def thm217Const : ℝ :=
  (∫ x in Ioi (0 : ℝ), x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))⁻¹

/-- Defining equation for `thm217Const`. -/
theorem thm217Const_def : thm217Const =
    (∫ x in Ioi (0 : ℝ), x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))⁻¹ := by
  rfl

private lemma thm217Kernel_integrable :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))
        (Ioi 0) volume ∧
      0 < ∫ x in Ioi (0 : ℝ),
        x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2) :=
  integrableOn_pow_div_log_sq (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)) 2

/-- Positivity of `thm217Const`. -/
theorem thm217Const_pos : 0 < thm217Const := by
  rw [thm217Const_def]; exact inv_pos.mpr thm217Kernel_integrable.2

/-- Continuous $C^2(0, \infty)$ unimodal density refuting the two-inflection-point criterion on
$(0, \infty)$ without `(interior (pMeanDomain μ)).Nonempty`. -/
def thm217Density (x : ℝ) : ℝ :=
  if 0 < x then thm217Const * (x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))
  else 0

/-- Defining equation for `thm217Density`. -/
theorem thm217Density_def : thm217Density = fun x : ℝ ↦
    if 0 < x then thm217Const * (x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))
    else 0 := by rfl

/-- Evaluation of `thm217Density` in simp-normal form. -/
theorem thm217Density_apply (x : ℝ) : thm217Density x =
    if 0 < x then thm217Const * (x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2))
    else 0 := by rfl

/-- For $x \le 0$, `thm217Density x = 0`. -/
theorem thm217Density_of_nonpos {x : ℝ} (hx : x ≤ 0) : thm217Density x = 0 := by
  simp only [thm217Density_apply, hx.not_gt, ↓reduceIte]

/-- For $x > 0$, `thm217Density x` is strictly positive. -/
theorem thm217Density_pos {x : ℝ} (hx : 0 < x) : 0 < thm217Density x := by
  simp only [thm217Density_apply, hx, ↓reduceIte]
  have hlog := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)] :
    1 < x + Real.exp 4)
  have hc := thm217Const_pos; positivity

/-- Probability measure with density `thm217Density` on $\mathbb{R}$. -/
def thm217Measure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (thm217Density x)

/-- Defining formula for `thm217Measure`. -/
theorem thm217Measure_def :
    thm217Measure = volume.withDensity fun x ↦ ENNReal.ofReal (thm217Density x) := by rfl

/-- `thm217Density` is continuous on $\mathbb{R}$. -/
theorem continuous_thm217Density : Continuous thm217Density :=
  continuous_heavyDensity (c := thm217Const) (k := 2)
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4))
    (by omega) thm217Density (fun _ ↦ thm217Density_of_nonpos) fun x hx ↦ by
      simp only [thm217Density_apply, hx, ↓reduceIte]

private lemma thm217_props :
    IsProbabilityMeasure thm217Measure ∧ ContDiffOn ℝ 2 thm217Density (Ioi 0) ∧
      pMeanDomain thm217Measure = {1} ∧ ∀ ν₀ : ℝ, ¬ IsTrulyPositivelySkewed thm217Measure ν₀ :=
  let h := heavyDensity_props (k := 2) (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4))
    thm217Const_pos thm217Measure_def continuous_thm217Density.measurable
    (fun _ ↦ thm217Density_of_nonpos)
    (fun x hx ↦ by simp only [thm217Density_apply, hx, ↓reduceIte]) thm217Const_def
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- `thm217Density` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_thm217Density : ContDiffOn ℝ 2 thm217Density (Ioi 0) := thm217_props.2.1

/-- `thm217Measure` is a probability measure. -/
theorem isProbabilityMeasure_thm217Measure : IsProbabilityMeasure thm217Measure := thm217_props.1

/-- The moment domain of `thm217Measure` is $\{1\}$. -/
theorem pMeanDomain_thm217Measure : pMeanDomain thm217Measure = {1} := thm217_props.2.2.1

private def thm217InfPoly (x : ℝ) : ℝ :=
  let L := Real.log (x + Real.exp 4)
  x ^ 2 * (2 + 6 * L⁻¹ + 6 * L⁻¹ ^ 2) - x * Real.exp 4 * (8 + 8 * L⁻¹) + 2 * Real.exp 4 ^ 2

private lemma deriv_thm217Density {x : ℝ} (hx : 0 < x) :
    deriv thm217Density x =
      thm217Const * x * ((2 * Real.exp 4 - x) * Real.log (x + Real.exp 4) - 2 * x) /
        ((x + Real.exp 4) ^ 4 * Real.log (x + Real.exp 4) ^ 3) := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have hlog : 0 < Real.log (x + Real.exp 4) := Real.log_pos (by linarith)
  have hev : thm217Density =ᶠ[𝓝 x] fun t : ℝ ↦
      thm217Const * (t ^ 2 / ((t + Real.exp 4) ^ 3 * Real.log (t + Real.exp 4) ^ 2)) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      simp only [thm217Density_apply, mem_Ioi.mp ht, ↓reduceIte]
  have hadd : HasDerivAt (fun t : ℝ ↦ t + Real.exp 4) 1 x := by
    simpa only [add_zero] using (hasDerivAt_id' x).add_const (Real.exp 4)
  have hd := ((((hasDerivAt_id' x).fun_pow 2).fun_div
    ((hadd.fun_pow 3).fun_mul ((hd_log_add (by linarith)).fun_pow 2)) (by positivity)).const_mul
    thm217Const).congr_of_eventuallyEq hev
  rw [hd.deriv]; field_simp; ring

private lemma deriv2_thm217Density {x : ℝ} (hx : 0 < x) :
    deriv (deriv thm217Density) x = thm217Const * thm217InfPoly x /
      ((x + Real.exp 4) ^ 5 * Real.log (x + Real.exp 4) ^ 2) := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have hlog : 0 < Real.log (x + Real.exp 4) := Real.log_pos (by linarith)
  have hev : deriv thm217Density =ᶠ[𝓝 x] fun t : ℝ ↦ thm217Const * t *
      ((2 * Real.exp 4 - t) * Real.log (t + Real.exp 4) - 2 * t) /
      ((t + Real.exp 4) ^ 4 * Real.log (t + Real.exp 4) ^ 3) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ deriv_thm217Density ht
  have hadd : HasDerivAt (fun t : ℝ ↦ t + Real.exp 4) 1 x := by
    simpa only [add_zero] using (hasDerivAt_id' x).add_const (Real.exp 4)
  have hL := hd_log_add (by linarith : x + Real.exp 4 ≠ 0)
  have ham : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp 4 - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (2 * Real.exp 4)).fun_sub (hasDerivAt_id' x)
  have hd := ((((hasDerivAt_id' x).const_mul thm217Const).fun_mul ((ham.fun_mul hL).fun_sub
    ((hasDerivAt_id' x).const_mul (2 : ℝ)))).fun_div
    ((hadd.fun_pow 4).fun_mul (hL.fun_pow 3)) (by positivity)).congr_of_eventuallyEq hev
  rw [hd.deriv]; dsimp only [thm217InfPoly]; field_simp; ring

private lemma continuousOn_thm217InfPoly : ContinuousOn thm217InfPoly (Ici 0) := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have hadd : ContinuousOn (fun x : ℝ ↦ x + Real.exp 4) (Ici 0) :=
    continuousOn_id.add continuousOn_const
  have hL : ContinuousOn (fun x : ℝ ↦ (Real.log (x + Real.exp 4))⁻¹) (Ici 0) :=
    (hadd.log fun x hx ↦ by linarith [mem_Ici.mp hx]).inv₀
      fun x hx ↦ (Real.log_pos (by linarith [mem_Ici.mp hx])).ne'
  exact (((continuousOn_id.pow 2).mul
    ((continuousOn_const.add (continuousOn_const.mul hL)).add
      (continuousOn_const.mul (hL.pow 2)))).sub
    ((continuousOn_id.mul continuousOn_const).mul
      (continuousOn_const.add (continuousOn_const.mul hL)))).add continuousOn_const

private lemma thm217_inflection_convex : StrictConvexOn ℝ (Ici 0) thm217InfPoly := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have ha0 : 0 < Real.exp 4 := by linarith
  have hcont : ContinuousOn thm217InfPoly (Ici 0) := continuousOn_thm217InfPoly
  let g₁ : ℝ → ℝ := fun t ↦
    let L := Real.log (t + Real.exp 4)
    2 * t * (2 + 6 * L⁻¹ + 6 * L⁻¹ ^ 2) -
      t ^ 2 * (t + Real.exp 4)⁻¹ * (6 * L⁻¹ ^ 2 + 12 * L⁻¹ ^ 3) -
      Real.exp 4 * (8 + 8 * L⁻¹) + t * Real.exp 4 * (t + Real.exp 4)⁻¹ * (8 * L⁻¹ ^ 2)
  have hd₁ : ∀ x > (0 : ℝ), HasDerivAt thm217InfPoly (g₁ x) x := fun x hx ↦ by
    have hxa : 0 < x + Real.exp 4 := by linarith
    have hl : Real.log (x + Real.exp 4) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hLi := (hd_log_add hxa.ne').inv hl
    have hA := ((hLi.const_mul 6).const_add 2).fun_add ((hLi.fun_pow 2).const_mul 6)
    have hB := (hLi.const_mul 8).const_add 8
    have hfn : thm217InfPoly = fun t : ℝ ↦
        t ^ 2 * (2 + 6 * (Real.log (t + Real.exp 4))⁻¹ + 6 * (Real.log (t + Real.exp 4))⁻¹ ^ 2) -
          t * Real.exp 4 * (8 + 8 * (Real.log (t + Real.exp 4))⁻¹) + 2 * Real.exp 4 ^ 2 := rfl
    rw [hfn]
    refine (((((hasDerivAt_id' x).fun_pow 2).fun_mul hA).fun_sub
      (((hasDerivAt_id' x).mul_const (Real.exp 4)).fun_mul hB)).add_const _).congr_deriv ?_
    dsimp only [g₁]; simp only [Pi.inv_apply, Nat.reduceSub, pow_one]
    field_simp [hxa.ne', hl]; ring
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hx0 : 0 < x := hx; have hxa : 0 < x + Real.exp 4 := by linarith
  have hL4 : 4 ≤ Real.log (x + Real.exp 4) := by
    simpa only [Real.log_exp] using Real.log_le_log ha0 (by linarith)
  have hl : Real.log (x + Real.exp 4) ≠ 0 := (by linarith : 0 < Real.log (x + Real.exp 4)).ne'
  set u := x / (x + Real.exp 4)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hxa]; linarith
  have hev : deriv thm217InfPoly =ᶠ[𝓝 x] g₁ :=
    eventually_of_mem (Ioi_mem_nhds hx0) fun t ht ↦ (hd₁ t ht).deriv
  have hadd : HasDerivAt (fun t : ℝ ↦ t + Real.exp 4) 1 x := by
    simpa only [add_zero] using (hasDerivAt_id' x).add_const (Real.exp 4)
  have hLi := (hd_log_add hxa.ne').inv hl
  have hxi := hadd.inv hxa.ne'
  have hd₂ := (((((((hasDerivAt_id' x).const_mul (2 : ℝ)).fun_mul
    (((hLi.const_mul 6).const_add 2).fun_add ((hLi.fun_pow 2).const_mul 6))).fun_sub
    ((((hasDerivAt_id' x).fun_pow 2).fun_mul hxi).fun_mul
      (((hLi.fun_pow 2).const_mul 6).fun_add ((hLi.fun_pow 3).const_mul 12)))).fun_sub
    (((hLi.const_mul 8).const_add 8).const_mul (Real.exp 4))).fun_add
    ((((hasDerivAt_id' x).mul_const (Real.exp 4)).fun_mul hxi).fun_mul
      ((hLi.fun_pow 2).const_mul 8))).congr_of_eventuallyEq hev).deriv
  have heq₂ : deriv (deriv thm217InfPoly) x =
      4 + 12 / Real.log (x + Real.exp 4) +
        (14 * u ^ 2 - 48 * u + 28) / Real.log (x + Real.exp 4) ^ 2 +
        (40 * u ^ 2 - 64 * u) / Real.log (x + Real.exp 4) ^ 3 +
        36 * u ^ 2 / Real.log (x + Real.exp 4) ^ 4 := by
    rw [hd₂]; dsimp only [u]; simp only [Pi.inv_apply, Nat.reduceSub, pow_one]
    field_simp [hxa.ne', hl]; ring
  change 0 < deriv (deriv thm217InfPoly) x; rw [heq₂]
  have hL_pos : 0 < Real.log (x + Real.exp 4) := by linarith
  have h1 : 0 < 12 / Real.log (x + Real.exp 4) := by positivity
  have h2 : -(5 / 4 : ℝ) ≤ (14 * u ^ 2 - 48 * u + 28) / Real.log (x + Real.exp 4) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith [sq_nonneg u]
  have h3 : -(1 : ℝ) ≤ (40 * u ^ 2 - 64 * u) / Real.log (x + Real.exp 4) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hL_pos 3)]; nlinarith [sq_nonneg u]
  have h4 : 0 ≤ 36 * u ^ 2 / Real.log (x + Real.exp 4) ^ 4 := by positivity
  linarith

private lemma thm217_inflection_exists :
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ < Real.exp 4 / 3 ∧ 2 * Real.exp 4 < θ₂ ∧ θ₂ < 3 * Real.exp 4 ∧
      HasExactInflectionPoints thm217Density {θ₁, θ₂} := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have ha0 : 0 < Real.exp 4 := by linarith
  have h0 : 0 < thm217InfPoly 0 := by
    rw [show thm217InfPoly 0 = 2 * Real.exp 4 ^ 2 by dsimp [thm217InfPoly]; ring]; positivity
  have h_third : thm217InfPoly (Real.exp 4 / 3) < 0 := by
    have hL4 : 4 < Real.log (Real.exp 4 / 3 + Real.exp 4) := by
      simpa only [Real.log_exp] using Real.log_lt_log ha0 (by linarith : Real.exp 4 < _)
    have hid : thm217InfPoly (Real.exp 4 / 3) = Real.exp 4 ^ 2 *
        (-(4 / 9) - 2 / Real.log (Real.exp 4 / 3 + Real.exp 4) *
          (1 - 1 / (3 * Real.log (Real.exp 4 / 3 + Real.exp 4)))) := by
      dsimp [thm217InfPoly]; ring
    rw [hid]
    have h1 : 1 / (3 * Real.log (Real.exp 4 / 3 + Real.exp 4)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hfac : 0 < 2 / Real.log (Real.exp 4 / 3 + Real.exp 4) *
        (1 - 1 / (3 * Real.log (Real.exp 4 / 3 + Real.exp 4))) := by positivity
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ha0) (by linarith)
  have h2a : thm217InfPoly (2 * Real.exp 4) < 0 := by
    have hL4 : 4 < Real.log (2 * Real.exp 4 + Real.exp 4) := by
      simpa only [Real.log_exp] using Real.log_lt_log ha0 (by linarith : Real.exp 4 < _)
    have hid : thm217InfPoly (2 * Real.exp 4) = Real.exp 4 ^ 2 *
        (-6 + 8 / Real.log (2 * Real.exp 4 + Real.exp 4) +
          24 / Real.log (2 * Real.exp 4 + Real.exp 4) ^ 2) := by dsimp [thm217InfPoly]; ring
    rw [hid]
    have h8 : 8 / Real.log (2 * Real.exp 4 + Real.exp 4) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h24 : 24 / Real.log (2 * Real.exp 4 + Real.exp 4) ^ 2 < 3 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ha0) (by linarith)
  have h3a : 0 < thm217InfPoly (3 * Real.exp 4) := by
    have hL_pos : 0 < Real.log (3 * Real.exp 4 + Real.exp 4) := Real.log_pos (by linarith)
    have hL6 : Real.log (3 * Real.exp 4 + Real.exp 4) < 6 := by
      have he2 : (4 : ℝ) < Real.exp 2 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h2e.le h2e (by norm_num) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [show 3 * Real.exp 4 + Real.exp 4 = 4 * Real.exp 4 by ring,
        Real.log_mul (by norm_num) ha0.ne', Real.log_exp]
      linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr he2]
    have hid : thm217InfPoly (3 * Real.exp 4) = Real.exp 4 ^ 2 *
        (-4 + 30 / Real.log (3 * Real.exp 4 + Real.exp 4) +
          54 / Real.log (3 * Real.exp 4 + Real.exp 4) ^ 2) := by dsimp [thm217InfPoly]; ring
    rw [hid]
    have h30 : 5 < 30 / Real.log (3 * Real.exp 4 + Real.exp 4) := by
      rw [lt_div_iff₀ hL_pos]; linarith
    have h54 : 0 ≤ 54 / Real.log (3 * Real.exp 4 + Real.exp 4) ^ 2 := by positivity
    exact mul_pos (sq_pos_of_pos ha0) (by linarith)
  have hc := thm217_inflection_convex
  obtain ⟨θ₁, m1, z1⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ Real.exp 4 / 3)
    (continuousOn_thm217InfPoly.mono Icc_subset_Ici_self) ⟨h_third.le, h0.le⟩
  obtain ⟨θ₂, m2, z2⟩ := intermediate_value_Icc (by linarith : 2 * Real.exp 4 ≤ 3 * Real.exp 4)
    (continuousOn_thm217InfPoly.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))
    ⟨h2a.le, h3a.le⟩
  have h1p : 0 < θ₁ := lt_of_le_of_ne m1.1 fun h ↦ by subst h; linarith
  have h1l : θ₁ < Real.exp 4 / 3 := lt_of_le_of_ne m1.2 fun h ↦ by subst h; linarith
  have h2g : 2 * Real.exp 4 < θ₂ := lt_of_le_of_ne m2.1 fun h ↦ by subst h; linarith
  have h2l : θ₂ < 3 * Real.exp 4 := lt_of_le_of_ne m2.2 fun h ↦ by subst h; linarith
  have h12 : θ₁ < θ₂ := by linarith
  obtain ⟨hs1, hs2, hs3⟩ := strictConvexOn_two_roots_signs hc h1p h12 z1 z2
  have hct := thm217Const_pos
  refine ⟨θ₁, θ₂, h1p, h1l, h2g, h2l,
    hasExactInflectionPoints_of_two h1p h12 (fun x hx ↦ ?_) ?_ (fun x hx ↦ ?_) ?_ fun x hx ↦ ?_⟩
  · have hx0 : 0 < x := hx.1; have hl := Real.log_pos (by linarith : 1 < x + Real.exp 4)
    rw [deriv2_thm217Density hx0]; exact div_pos (mul_pos hct (hs1 x hx)) (by positivity)
  · rw [deriv2_thm217Density h1p, z1, mul_zero, zero_div]
  · have hx0 : 0 < x := h1p.trans hx.1
    have hl := Real.log_pos (by linarith : 1 < x + Real.exp 4)
    rw [deriv2_thm217Density hx0]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hct (hs2 x hx)) (by positivity)
  · rw [deriv2_thm217Density (h1p.trans h12), z2, mul_zero, zero_div]
  · have hx0 : 0 < x := h1p.trans (h12.trans hx)
    have hl := Real.log_pos (by linarith : 1 < x + Real.exp 4)
    rw [deriv2_thm217Density hx0]; exact div_pos (mul_pos hct (hs3 x hx)) (by positivity)

private lemma thm217_median_gt : (5 / 2 : ℝ) * Real.exp 4 < pMean thm217Measure 1 := by
  have := isProbabilityMeasure_thm217Measure
  set B : ℝ := (5 / 2 : ℝ) * Real.exp 4
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have ha0 : 0 < Real.exp 4 := by linarith
  have hB : 0 < B := by positivity
  have hIoc : ∫ x in Ioc 0 B,
      x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2) ≤ 5 / 216 := by
    have hm : ∫ x in Ioc 0 B, x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2) ≤
        ∫ _ in Ioc 0 B, (1 / (108 * Real.exp 4)) := by
      refine setIntegral_mono_on (thm217Kernel_integrable.1.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have hlog4 : 4 ≤ Real.log (x + Real.exp 4) := by
        simpa only [Real.log_exp] using Real.log_le_log ha0 (by linarith)
      have hlog_sq : 16 ≤ Real.log (x + Real.exp 4) ^ 2 := by nlinarith
      have hcub : 27 * Real.exp 4 * x ^ 2 ≤ 4 * (x + Real.exp 4) ^ 3 := by
        linarith [mul_nonneg (sq_nonneg (x - 2 * Real.exp 4))
          (by linarith : 0 ≤ 4 * x + Real.exp 4)]
      have hden : 108 * Real.exp 4 * x ^ 2 ≤
          (x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hlog_sq (by positivity : 0 ≤ (x + Real.exp 4) ^ 3)]
      rw [div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg x])]; nlinarith [sq_nonneg x]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hB.le, sub_zero, smul_eq_mul] at hm
    calc _ ≤ B * (1 / (108 * Real.exp 4)) := hm
      _ = 5 / 216 := by dsimp [B]; field_simp [ha0.ne']; norm_num
  have hIoi : 25 / 294 < ∫ x in Ioi B,
      x ^ 2 / ((x + Real.exp 4) ^ 3 * Real.log (x + Real.exp 4) ^ 2) := by
    have hge := integral_Ioi_pow_div_log_sq_ge ha1 hB 2 thm217Kernel_integrable.1
    have hlog_lt : Real.log (B + Real.exp 4) < 6 := by
      have he2 : (7 / 2 : ℝ) < Real.exp 2 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (7 / 2 : ℝ) < 2 * 2 := by norm_num
          _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h2e.le h2e (by norm_num) (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [show B + Real.exp 4 = (7 / 2 : ℝ) * Real.exp 4 by dsimp [B]; ring,
        Real.log_mul (by norm_num) ha0.ne', Real.log_exp]
      linarith [(Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 7 / 2)).mpr he2]
    have hinv : 1 / 6 < (Real.log (B + Real.exp 4))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.log_pos (by linarith)) hlog_lt
    have hrat : (B / (B + Real.exp 4)) ^ 2 = 25 / 49 := by
      dsimp [B]; field_simp [ha0.ne']; norm_num
    rw [hrat] at hge; linarith
  exact lt_pMean_one_of_Ioc_lt_Ioi thm217Const_pos hB thm217Measure_def
    continuous_thm217Density.measurable (fun _ ↦ thm217Density_of_nonpos)
    (fun _ ↦ thm217Density_pos) (fun x hx ↦ by simp only [thm217Density_apply, hx, ↓reduceIte])
    thm217Kernel_integrable.1 thm217Const_def (by linarith)

/-- Counterexample to the two-inflection-point criterion
(`isTrulyPositivelySkewed_of_two_inflectionPoints`) without `(interior (pMeanDomain μ)).Nonempty`:
`thm217Measure` satisfies every structural, regularity, inflection, log-derivative, and median
hypothesis on $(0, \infty)$ with $0 < \theta_1 < e^4 / 3 < \nu_0 < 2 e^4 < \theta_2 < 3 e^4$, yet
$\mathcal{D}_\mu = \{1\}$ so it is not truly positively skewed. -/
theorem counterexample_thm217 :
    ∃ ν₀ θ₁ θ₂ : ℝ,
      0 < θ₁ ∧ θ₁ < Real.exp 4 / 3 ∧ Real.exp 4 < ν₀ ∧ ν₀ < 2 * Real.exp 4 ∧
      2 * Real.exp 4 < θ₂ ∧ θ₂ < 3 * Real.exp 4 ∧
      IsUniqueMode thm217Density (Ioi 0) ν₀ ∧
      (MonotoneOn thm217Density (Ioc 0 ν₀) ∧ AntitoneOn thm217Density (Ici ν₀)) ∧
      HasExactInflectionPoints thm217Density {θ₁, θ₂} ∧
      (∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv thm217Density x / thm217Density x) ∧
      (∀ x > θ₂, -1 / ν₀ < deriv thm217Density x / thm217Density x) ∧
      (ν₀ + θ₂) / 2 < pMean thm217Measure 1 ∧ pMeanDomain thm217Measure = {1} ∧
      ¬ IsTrulyPositivelySkewed thm217Measure ν₀ := by
  have ha1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)
  have ha0 : 0 < Real.exp 4 := by linarith
  have hc := thm217Const_pos
  obtain ⟨ν₀, hν₀_mem, hposP, hnegP⟩ := modePoly_root (m := 2) (L := Real.exp 4)
    (R := 2 * Real.exp 4) (by norm_num) ha0 ha0.le (by linarith) (by rw [Real.log_exp]; norm_num)
    (by
      have hl4 : 4 < Real.log (Real.exp 4 + Real.exp 4) := by
        simpa only [Real.log_exp] using Real.log_lt_log ha0 (by linarith : Real.exp 4 < _)
      nlinarith)
    (by rw [sub_self, zero_mul, zero_sub]; linarith)
  have hpos : ∀ x ∈ Ioo 0 ν₀, 0 < deriv thm217Density x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1; have hl := Real.log_pos (by linarith : 1 < x + Real.exp 4)
    rw [deriv_thm217Density hx0]; have := hposP x hx; positivity
  have hneg : ∀ x > ν₀, deriv thm217Density x < 0 := fun x hx ↦ by
    have hx0 : 0 < x := (ha0.trans hν₀_mem.1).trans hx
    have hl := Real.log_pos (by linarith : 1 < x + Real.exp 4)
    rw [deriv_thm217Density hx0]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hc hx0) (hnegP x hx)) (by positivity)
  obtain ⟨θ₁, θ₂, hθ₁_pos, hθ₁_lt, hθ₂_gt, hθ₂_lt, hinf⟩ := thm217_inflection_exists
  obtain ⟨huni, hum⟩ := isUniqueMode_of_deriv_sign (ha0.trans hν₀_mem.1)
    continuous_thm217Density.continuousOn hpos hneg
  have hlogDeriv : ∀ x > (0 : ℝ),
      2 / x - (7 / 2) / (x + Real.exp 4) ≤ deriv thm217Density x / thm217Density x := fun x hx ↦ by
    have hl : 4 ≤ Real.log (x + Real.exp 4) := by
      simpa only [Real.log_exp] using Real.log_le_log ha0 (by linarith)
    have hlp : 0 < Real.log (x + Real.exp 4) := by linarith
    have hr : deriv thm217Density x / thm217Density x =
        2 / x - 3 / (x + Real.exp 4) - 2 / ((x + Real.exp 4) * Real.log (x + Real.exp 4)) := by
      rw [deriv_thm217Density hx]; simp only [thm217Density_apply, hx, ↓reduceIte]; field_simp; ring
    have h2L : 2 / ((x + Real.exp 4) * Real.log (x + Real.exp 4)) ≤ (1 / 2) / (x + Real.exp 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [show (7 / 2 : ℝ) / (x + Real.exp 4) =
      3 / (x + Real.exp 4) + (1 / 2) / (x + Real.exp 4) by ring]
  have hcond1 : ∀ x ∈ Ioo 0 θ₁, 1 / ν₀ < deriv thm217Density x / thm217Density x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1; have hlow := hlogDeriv x hx0
    have h2x : 6 / Real.exp 4 < 2 / x := by
      rw [div_lt_div_iff₀ ha0 hx0]; linarith [hx.2.trans hθ₁_lt]
    have h7x : (7 / 2 : ℝ) / (x + Real.exp 4) < (7 / 2) / Real.exp 4 :=
      div_lt_div_of_pos_left (by norm_num) ha0 (by linarith)
    have h1ν : 1 / ν₀ < 1 / Real.exp 4 := div_lt_div_of_pos_left zero_lt_one ha0 hν₀_mem.1
    linarith [show (1 : ℝ) / Real.exp 4 < 6 / Real.exp 4 - (7 / 2) / Real.exp 4 by
      rw [← sub_div, div_lt_div_iff₀ ha0 ha0]; linarith]
  have hcond2 : ∀ x > θ₂, -1 / ν₀ < deriv thm217Density x / thm217Density x := fun x hx ↦ by
    have hx0 : 0 < x := (by linarith : 0 < 2 * Real.exp 4).trans (hθ₂_gt.trans hx)
    have hlow := hlogDeriv x hx0
    have hp : 0 < 2 / x - (7 / 2) / (x + Real.exp 4) + 1 / (2 * Real.exp 4) := by
      rw [show 2 / x - (7 / 2) / (x + Real.exp 4) + 1 / (2 * Real.exp 4) =
        ((x - Real.exp 4) ^ 2 + 3 * Real.exp 4 ^ 2) / (2 * Real.exp 4 * x * (x + Real.exp 4)) by
        field_simp; ring]
      positivity
    have hneg_lt : -1 / ν₀ < -(1 / (2 * Real.exp 4)) := by
      rw [neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left zero_lt_one (ha0.trans hν₀_mem.1) hν₀_mem.2
    linarith
  exact ⟨ν₀, θ₁, θ₂, hθ₁_pos, hθ₁_lt, hν₀_mem.1, hν₀_mem.2, hθ₂_gt, hθ₂_lt, hum, huni, hinf,
    hcond1, hcond2,
    (by linarith [hν₀_mem.2, hθ₂_lt] : (ν₀ + θ₂) / 2 < (5 / 2 : ℝ) * Real.exp 4).trans
      thm217_median_gt,
    pMeanDomain_thm217Measure, thm217_props.2.2.2 ν₀⟩

end Papers.arxiv_2209_11139

end
