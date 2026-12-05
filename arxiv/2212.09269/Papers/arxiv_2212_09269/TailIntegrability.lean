module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.HeatDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Power-Tail and Polylogarithmic Decay, Uniform `L¹` Domination, and Counterexamples

Sharp `L¹` tail integrability infrastructure for Sections 1–2 of Li-Chang Hung, *"Generalization
of Completely Monotone Conjecture for Tsallis entropy"* (`arXiv:2212.09269v1`): the decay
hypothesis `HasAlphaHeatDecay α g` (automatic for all `α > 1`, requiring all polylogarithmic
moments `∫ (log (e + |y|))^k g(y) dy < ∞` at `α = 1`, and a finite `q`-th moment with
`q > (1 - α) / α` for `0 < α < 1`), uniform `L¹` domination of
`u(t, x)^α (√log(e + 1/u(t, x)))^K` and arbitrary log-derivative monomials on compact time
intervals `[t₀, t₁] ⊂ (0, ∞)`, the Cauchy heat-flow specialization of the `α → 1` Shannon
limit (`tendsto_tsallisDiffEntropy_heatSolution_one`), and explicit counterexamples at `α = 1/2`
(Cauchy density) and `α = 1` (`1 / (2 (e + |y|) (log (e + |y|))²)`).

## Main declarations

* `HasAlphaHeatDecay`, `hasAlphaHeatDecay_def`, `hasAlphaHeatDecay_of_one_lt`,
  `hasAlphaHeatDecay_one_of_rpow_moment`, `hasAlphaHeatDecay_of_hasFiniteSecondMoment`,
  `not_hasAlphaHeatDecay_cauchy_half`
* `exists_integrable_bound_rpow_mul_log_heatSolution`,
  `exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution`,
  `tendsto_tsallisDiffEntropy_heatSolution_one`
* `not_integrable_rpow_half_heatSolution_cauchy`,
  `not_integrable_mul_log_heatSolution_inv_log_sq`

## Source correspondence (`arXiv:2212.09269v1`)

* Section 1 (`main.tex:303-306`): `tendsto_tsallisDiffEntropy_heatSolution_one`.
* Section 1–2 (`main.tex:369, 437, 493-564`): repairs Theorem 2.2 (and Theorems 4.3, 5.3) for
  `α ∈ (0, 1)` and Shannon (`α = 1`) derivative results where bounded continuous density data alone
  can fail `u(t, ·)^α ∈ L¹(ℝ)` or `u(t, ·) log u(t, ·) ∈ L¹(ℝ)`.

## Formalization Notes

* `not_integrable_rpow_half_heatSolution_cauchy` constructs a concrete counterexample showing that
  the Cauchy probability density `g(y) = (π(1 + y^2))⁻¹` has `u(t, ·)^{1/2} ∉ L¹(ℝ)` for every
  `t > 0`, disproving the unguarded `α ∈ (0, 1)` integrability assumption
  (`README.md#formalization-notes`).
* `not_integrable_mul_log_heatSolution_inv_log_sq` constructs a concrete counterexample
  `g(y) = (2 (e + |y|) (log (e + |y|))²)⁻¹` satisfying all standing assumptions (`Continuous g`,
  uniform boundedness, `IsProbabilityDensity g`) with `u(t, ·) log u(t, ·) ∉ L¹(ℝ)` for all
  `t > 0` (so `shannonDiffEntropy (heatSolution g t) = 0` identically while Fisher information is
  positive).
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

section AlphaHeatDecay

/-- Sharp tail-decay condition ensuring `u(t, ·)^α (log(e + 1/u))^K ∈ L¹(ℝ)`:
* `1 < α`: automatic for all bounded probability densities;
* `α = 1`: all polylogarithmic moments `∫ (log (e + |y|))^k g(y) dy < ∞` (`k : ℕ`);
* `0 < α < 1`: a finite `q`-th power moment `∫ (1 + |y|)^q g(y) dy < ∞` with `q > (1 - α)/α`. -/
def HasAlphaHeatDecay (α : ℝ) (g : ℝ → ℝ) : Prop :=
  1 < α ∨
    (α = 1 ∧ ∀ k : ℕ, Integrable (fun y : ℝ ↦ (Real.log (Real.exp 1 + |y|)) ^ k * g y) volume) ∨
    (0 < α ∧ α < 1 ∧ ∃ q : ℝ, (1 - α) / α < q ∧
      Integrable (fun y : ℝ ↦ (1 + |y|) ^ q * g y) volume)

/-- Unfolding lemma for `HasAlphaHeatDecay`. -/
theorem hasAlphaHeatDecay_def (α : ℝ) (g : ℝ → ℝ) :
    HasAlphaHeatDecay α g ↔
      1 < α ∨
        (α = 1 ∧ ∀ k : ℕ,
          Integrable (fun y : ℝ ↦ (Real.log (Real.exp 1 + |y|)) ^ k * g y) volume) ∨
        (0 < α ∧ α < 1 ∧ ∃ q : ℝ, (1 - α) / α < q ∧
          Integrable (fun y : ℝ ↦ (1 + |y|) ^ q * g y) volume) := Iff.rfl

/-- Every density automatically satisfies `HasAlphaHeatDecay α g` when `α > 1`. -/
theorem hasAlphaHeatDecay_of_one_lt {α : ℝ} (hα : 1 < α) (g : ℝ → ℝ) :
    HasAlphaHeatDecay α g := Or.inl hα

/-- Any probability density with a finite positive fractional power moment `q > 0` satisfies
`HasAlphaHeatDecay 1 g`. -/
theorem hasAlphaHeatDecay_one_of_rpow_moment {g : ℝ → ℝ}
    (hg : InformationTheory.IsProbabilityDensity g) {q : ℝ} (hq : 0 < q)
    (hgq : Integrable (fun y : ℝ ↦ (1 + |y|) ^ q * g y) volume) :
    HasAlphaHeatDecay 1 g := by
  refine Or.inr (Or.inl ⟨rfl, fun k ↦ ?_⟩)
  have hmeas_log : Continuous fun y : ℝ ↦ (Real.log (Real.exp 1 + |y|)) ^ k :=
    ((continuous_const.add continuous_abs).log fun y ↦
      (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg y)).ne').pow k
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (Real.log (Real.exp 1 + |y|)) ^ k * g y) volume :=
    hmeas_log.aestronglyMeasurable.mul hg.integrable.aestronglyMeasurable
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
  · subst hk0
    simpa only [pow_zero, one_mul] using hg.integrable
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let δ : ℝ := q / k
  have hδ : 0 < δ := div_pos hq hk_real
  let C : ℝ := δ⁻¹ ^ k * (Real.exp 1) ^ q
  refine (hgq.const_mul C).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  have he_ge : Real.exp 1 ≤ Real.exp 1 + |y| := by linarith [abs_nonneg y]
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 + |y|) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_ge
  have hlog_bd : Real.log (Real.exp 1 + |y|) ≤ (Real.exp 1 + |y|) ^ δ / δ :=
    log_le_rpow_div hδ (by linarith [Real.one_le_exp zero_le_one, abs_nonneg y])
  have hpow_bd : (Real.log (Real.exp 1 + |y|)) ^ k ≤
      δ⁻¹ ^ k * (Real.exp 1 + |y|) ^ q := by
    have h1 : (Real.log (Real.exp 1 + |y|)) ^ k ≤
        (((Real.exp 1 + |y|) ^ δ) * δ⁻¹) ^ k := by
      refine pow_le_pow_left₀ (by linarith) ?_ k
      simpa only [div_eq_mul_inv] using hlog_bd
    have h2 : ((Real.exp 1 + |y|) ^ δ) ^ k = (Real.exp 1 + |y|) ^ q := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]
      congr 1; dsimp only [δ]; field_simp [hk_real.ne']
    calc (Real.log (Real.exp 1 + |y|)) ^ k
        ≤ (((Real.exp 1 + |y|) ^ δ) * δ⁻¹) ^ k := h1
      _ = δ⁻¹ ^ k * ((Real.exp 1 + |y|) ^ δ) ^ k := by rw [mul_pow, mul_comm]
      _ = δ⁻¹ ^ k * (Real.exp 1 + |y|) ^ q := by rw [h2]
  have he_prod : Real.exp 1 + |y| ≤ Real.exp 1 * (1 + |y|) := by
    have h1e : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [abs_nonneg y]
  have hpow_prod : (Real.exp 1 + |y|) ^ q ≤ (Real.exp 1) ^ q * (1 + |y|) ^ q := by
    calc (Real.exp 1 + |y|) ^ q ≤ (Real.exp 1 * (1 + |y|)) ^ q :=
          Real.rpow_le_rpow (by positivity) he_prod hq.le
      _ = (Real.exp 1) ^ q * (1 + |y|) ^ q :=
          Real.mul_rpow (Real.exp_pos 1).le (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) k),
    abs_of_nonneg (hg.nonneg y)]
  calc (Real.log (Real.exp 1 + |y|)) ^ k * g y
      ≤ (δ⁻¹ ^ k * (Real.exp 1 + |y|) ^ q) * g y :=
        mul_le_mul_of_nonneg_right hpow_bd (hg.nonneg y)
    _ ≤ (δ⁻¹ ^ k * ((Real.exp 1) ^ q * (1 + |y|) ^ q)) * g y := by
        gcongr; exact hg.nonneg y
    _ = C * ((1 + |y|) ^ q * g y) := by dsimp only [C]; ring

/-- Any probability density with finite second moment satisfies `HasAlphaHeatDecay α g` for every
`α > 1 / 3`. -/
theorem hasAlphaHeatDecay_of_hasFiniteSecondMoment {α : ℝ} (hα : 1 / 3 < α)
    {g : ℝ → ℝ} (hg : InformationTheory.HasFiniteSecondMoment g) :
    HasAlphaHeatDecay α g := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · refine Or.inr (Or.inr ⟨by linarith, hlt, 2, ?_, ?_⟩)
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · refine ((hg.1.integrable.const_mul 2).add (hg.2.const_mul 2)).mono'
        (((continuous_const.add continuous_abs).rpow_const
          fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable.mul
          hg.1.integrable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      have hy : (1 + |y|) ^ 2 ≤ 2 + 2 * ‖y‖ ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|y| - 1)]
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (hg.1.nonneg y)]
      dsimp only [Pi.add_apply]
      nlinarith [hg.1.nonneg y]
  · refine hasAlphaHeatDecay_one_of_rpow_moment hg.1 (by norm_num : (0 : ℝ) < 2) ?_
    refine ((hg.1.integrable.const_mul 2).add (hg.2.const_mul 2)).mono'
      (((continuous_const.add continuous_abs).rpow_const
        fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable.mul
        hg.1.integrable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    have hy : (1 + |y|) ^ 2 ≤ 2 + 2 * ‖y‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|y| - 1)]
    rw [Real.norm_eq_abs, abs_mul, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (hg.1.nonneg y)]
    dsimp only [Pi.add_apply]
    nlinarith [hg.1.nonneg y]
  · exact hasAlphaHeatDecay_of_one_lt hgt g

/-- The Cauchy density does not satisfy `HasAlphaHeatDecay (1 / 2)` (so `α = 1/2` fails
`u^α ∈ L¹`). -/
theorem not_hasAlphaHeatDecay_cauchy_half :
    ¬ HasAlphaHeatDecay (1 / 2 : ℝ) (fun y : ℝ ↦ (π * (1 + y ^ 2))⁻¹) := by
  rintro (h1 | ⟨h1, -⟩ | ⟨-, -, q, hq, hint⟩)
  · linarith
  · norm_num at h1
  have hq1 : 1 < q := by
    have : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    linarith
  have hnot : ¬ IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioi (1 : ℝ)) volume := by
    simpa only [Real.rpow_neg_one] using not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl
  apply hnot
  refine (hint.integrableOn.const_mul (2 * π)).mono'
    ((continuousOn_id.inv₀ fun y (hy : 1 < y) ↦ (zero_lt_one.trans hy).ne').aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h1y : y ≤ (1 + |y|) ^ q := by
    rw [abs_of_pos hy0]
    calc y ≤ 1 + y := by linarith
      _ = (1 + y) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + y) ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith) hq1.le
  have h2y : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy0)]
  have hg : (2 * π * y ^ 2)⁻¹ ≤ (π * (1 + y ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [h2y, Real.pi_pos])
  calc y⁻¹ = (2 * π) * (y * (2 * π * y ^ 2)⁻¹) := by field_simp [Real.pi_ne_zero, hy0.ne']
    _ ≤ (2 * π) * ((1 + |y|) ^ q * (π * (1 + y ^ 2))⁻¹) := by gcongr

private lemma integrable_one_add_abs_half_rpow_neg {r : ℝ} (hr : 1 < r) :
    Integrable (fun x : ℝ ↦ (1 + |x| / 2) ^ (-r)) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (1 + |x| / 2) ^ (-r)) (Ici (0 : ℝ)) volume := by
    have hneg : IntegrableOn (fun x : ℝ ↦ (x / 2 + 1) ^ (-r)) (Ioi (0 : ℝ)) volume := by
      have h0 : IntegrableOn (fun y : ℝ ↦ (y + 1) ^ (-r)) (Ioi (0 : ℝ)) volume :=
        integrableOn_add_rpow_Ioi_of_lt (by linarith : -r < -1) (by linarith : (-1 : ℝ) < 0)
      have hscale := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ (y + 1) ^ (-r)) 0
        (a := (1 / 2 : ℝ)) (by norm_num)).mpr (by simpa using h0)
      refine hscale.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp [div_eq_mul_inv, mul_comm]
    have h0' : IntegrableOn (fun x : ℝ ↦ (1 + |x| / 2) ^ (-r)) (Ioi (0 : ℝ)) volume := by
      refine hneg.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [abs_of_pos hx, add_comm]
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, hdom⟩
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ)) = Iic (0 : ℝ) := by
    ext x; simp
  have hcomp : IntegrableOn (fun x : ℝ ↦ (1 + |-x| / 2) ^ (-r)) (Iic (0 : ℝ)) volume := by
    have hi := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Ici (0 : ℝ)) (f := fun x : ℝ ↦ (1 + |x| / 2) ^ (-r))).mpr hdom
    rwa [hpre] at hi
  simpa only [abs_neg] using hcomp

private lemma integrable_heatKernel_mul {h : ℝ → ℝ} (hh_int : Integrable h volume)
    (hh_nn : ∀ y : ℝ, 0 ≤ h y) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y) * h y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) :=
    ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous).comp
      (continuous_const.sub continuous_id)
  refine (hh_int.const_mul ((2 * π * t) ^ (-(1 : ℝ) / 2))).mono'
    (hcont.aestronglyMeasurable.mul hh_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le,
    Real.norm_of_nonneg (hh_nn y), heatKernel_half_eq ht]
  have hexp : Real.exp (-(((x - y) / √t) ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(((x - y) / √t) ^ 2 / 2)) * h y
      ≤ (2 * π * t) ^ (-(1 : ℝ) / 2) * 1 * h y := by have hy := hh_nn y; gcongr
    _ = (2 * π * t) ^ (-(1 : ℝ) / 2) * h y := by ring

private lemma integral_heatKernel_mul (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, TauCeti.heatKernel (t / 2) (x - y) * h y) = heatSolution h t x := by
  rw [heatSolution_eq_densityConv h ht x, InformationTheory.densityConv_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [mul_comm, InformationTheory.isotropicGaussianPDF_of_pos ht]

private lemma heatSolution_le_sqrt_div_mul {g : ℝ → ℝ}
    (hg : InformationTheory.IsProbabilityDensity g)
    {t₀ t₁ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    heatSolution g t x ≤ √(t₁ / t₀) * heatSolution g t₁ x := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have ht₁ : 0 < t₁ := ht_pos.trans_le ht.2
  rw [← integral_heatKernel_mul g ht_pos x, ← integral_heatKernel_mul g ht₁ x,
    ← integral_const_mul]
  refine integral_mono (integrable_heatKernel_mul hg.integrable hg.nonneg ht_pos x)
    ((integrable_heatKernel_mul hg.integrable hg.nonneg ht₁ x).const_mul _) fun y ↦ ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg y)
  have hc := TauCeti.heatKernel_le_mul_heatKernel (E := ℝ) (half_pos ht_pos)
    (div_le_div_of_nonneg_right ht.2 (by norm_num)) (x - y)
  have hdiv : (t₁ / 2) / (t / 2) = t₁ / t := by field_simp
  have hroot : (t₁ / t) ^ ((1 : ℝ) / 2) ≤ √(t₁ / t₀) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ht₁.le ht₀ ht.1)
  rw [Module.finrank_self, Nat.cast_one, hdiv] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right hroot (TauCeti.heatKernel_pos (half_pos ht₁) _).le)

private lemma heatKernel_far_le {t₁ : ℝ} (ht₁ : 0 < t₁) {x y : ℝ} (hyx : |y| ≤ |x| / 2) :
    TauCeti.heatKernel (t₁ / 2) (x - y) ≤
      (2 * π * t₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (8 * t₁)) * x ^ 2) := by
  have hxy : |x| / 2 ≤ |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
  rw [heatKernel_half_eq ht₁ (x - y)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq4 : x ^ 2 ≤ 4 * (x - y) ^ 2 := by
    have h0 : 0 ≤ |x| / 2 := by positivity
    have hsq' : (|x| / 2) ^ 2 ≤ |x - y| ^ 2 := by nlinarith [h0, hxy]
    rw [div_pow, sq_abs, sq_abs] at hsq'
    linarith
  rw [div_pow, Real.sq_sqrt ht₁.le]
  have hle : (1 / (8 * t₁)) * x ^ 2 ≤ (x - y) ^ 2 / t₁ / 2 := by
    rw [div_div, mul_comm t₁ 2, one_div, inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsq4, ht₁]
  linarith

private lemma exists_integrable_heatSolution_rpow_on_Icc {g : ℝ → ℝ} {α : ℝ}
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α < 1) {q : ℝ} (hq : (1 - α) / α < q)
    (hgq : Integrable (fun y : ℝ ↦ (1 + |y|) ^ q * g y) volume)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, (heatSolution g t x) ^ α ≤ w x := by
  have ht₁ : 0 < t₁ := ht₀.trans_le ht₀₁
  have hq_pos : 0 < q := by
    have hnn : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.mpr hα₁.le) hα₀.le
    linarith
  let r : ℝ := q * α / (1 - α)
  have hr : 1 < r := by
    dsimp only [r]
    rw [lt_div_iff₀ (sub_pos.mpr hα₁)]
    rw [div_lt_iff₀ hα₀] at hq
    linarith
  let c₀ : ℝ := √(t₁ / t₀)
  let c₁ : ℝ := (2 * π * t₁) ^ (-(1 : ℝ) / 2)
  let h : ℝ → ℝ := fun y ↦ (1 + |y|) ^ q * g y
  have hh_nn : ∀ y : ℝ, 0 ≤ h y := fun y ↦ mul_nonneg (by positivity) (hg.nonneg y)
  let v : ℝ → ℝ := fun x ↦ heatSolution h t₁ x
  have hv_int : Integrable v volume := by
    have hveq : v =
        InformationTheory.densityConv h (InformationTheory.isotropicGaussianPDF t₁) :=
      funext fun x ↦ heatSolution_eq_densityConv h ht₁ x
    rw [hveq]
    exact InformationTheory.integrable_densityConv hgq
      (InformationTheory.integrable_isotropicGaussianPDF t₁)
  have hv_nn : ∀ x : ℝ, 0 ≤ v x := fun x ↦ nonneg_heatSolution hh_nn t₁ x
  let w : ℝ → ℝ := fun x ↦
    c₀ ^ α * (c₁ ^ α * Real.exp (-(α / (8 * t₁)) * x ^ 2) +
      (α * v x + (1 - α) * (1 + |x| / 2) ^ (-r)))
  have hw_int : Integrable w volume := by
    have h1 := (integrable_exp_neg_mul_sq (by positivity : 0 < α / (8 * t₁))).const_mul (c₁ ^ α)
    have h2 := (hv_int.const_mul α).add
      ((integrable_one_add_abs_half_rpow_neg hr).const_mul (1 - α))
    exact (h1.add h2).const_mul (c₀ ^ α)
  refine ⟨w, hw_int, fun t ht x ↦ ?_⟩
  have hu_le : heatSolution g t x ≤ c₀ * heatSolution g t₁ x :=
    heatSolution_le_sqrt_div_mul hg ht₀ ht x
  have hu₁_le : heatSolution g t₁ x ≤
      c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) + (1 + |x| / 2) ^ (-q) * v x := by
    let F1 : ℝ → ℝ := fun y ↦ TauCeti.heatKernel (t₁ / 2) (x - y) * g y
    let F2 : ℝ → ℝ := fun y ↦
      c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) * g y +
        (1 + |x| / 2) ^ (-q) * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y)
    have hF1_int : Integrable F1 volume := integrable_heatKernel_mul hg.integrable hg.nonneg ht₁ x
    have hK_h_int : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t₁ / 2) (x - y) * h y) volume :=
      integrable_heatKernel_mul hgq hh_nn ht₁ x
    have hF2_int : Integrable F2 volume :=
      (hg.integrable.const_mul (c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2))).add
        (hK_h_int.const_mul ((1 + |x| / 2) ^ (-q)))
    have hpt : ∀ y : ℝ, F1 y ≤ F2 y := fun y ↦ by
      have hgy := hg.nonneg y
      by_cases hyx : |y| ≤ |x| / 2
      · have h1 : F1 y ≤ c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) * g y :=
          mul_le_mul_of_nonneg_right (heatKernel_far_le ht₁ hyx) hgy
        have h2 : 0 ≤ (1 + |x| / 2) ^ (-q) * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y) :=
          mul_nonneg (by positivity)
            (mul_nonneg (TauCeti.heatKernel_pos (half_pos ht₁) _).le (hh_nn y))
        dsimp only [F2]; linarith
      · push Not at hyx
        have h1y : 1 ≤ (1 + |x| / 2) ^ (-q) * (1 + |y|) ^ q := by
          rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
        have h2 : F1 y ≤ (1 + |x| / 2) ^ (-q) * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y) := by
          dsimp only [F1, h]
          calc TauCeti.heatKernel (t₁ / 2) (x - y) * g y
              = 1 * (TauCeti.heatKernel (t₁ / 2) (x - y) * g y) := (one_mul _).symm
            _ ≤ ((1 + |x| / 2) ^ (-q) * (1 + |y|) ^ q) *
                  (TauCeti.heatKernel (t₁ / 2) (x - y) * g y) :=
                mul_le_mul_of_nonneg_right h1y
                  (mul_nonneg (TauCeti.heatKernel_pos (half_pos ht₁) _).le hgy)
            _ = (1 + |x| / 2) ^ (-q) *
                  (TauCeti.heatKernel (t₁ / 2) (x - y) * ((1 + |y|) ^ q * g y)) := by ring
        have h1 : 0 ≤ c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) * g y :=
          mul_nonneg (by positivity) hgy
        dsimp only [F2]; linarith
    have hF1_eq : (∫ y : ℝ, F1 y) = heatSolution g t₁ x := integral_heatKernel_mul g ht₁ x
    have hF2_eq : (∫ y : ℝ, F2 y) =
        c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) + (1 + |x| / 2) ^ (-q) * v x := by
      dsimp only [F2]
      rw [integral_add (hg.integrable.const_mul _) (hK_h_int.const_mul _),
        integral_const_mul, integral_const_mul, hg.integral_eq_one, mul_one,
        integral_heatKernel_mul h ht₁ x]
    rw [← hF1_eq, ← hF2_eq]
    exact integral_mono hF1_int hF2_int hpt
  have hsubadd : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ α ≤ A ^ α + B ^ α := by
    intro A B hA hB
    by_cases hA0 : A = 0
    · subst hA0; simp [Real.zero_rpow hα₀.ne']
    by_cases hB0 : B = 0
    · subst hB0; simp [Real.zero_rpow hα₀.ne']
    have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hAB : 0 < A + B := by linarith
    have h1 : (A / (A + B)) ^ (1 : ℝ) ≤ (A / (A + B)) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hA_pos hAB)
        (div_le_one_of_le₀ (by linarith) hAB.le) hα₁.le
    have h2 : (B / (A + B)) ^ (1 : ℝ) ≤ (B / (A + B)) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hB_pos hAB)
        (div_le_one_of_le₀ (by linarith) hAB.le) hα₁.le
    simp only [Real.rpow_one, Real.div_rpow hA hAB.le, Real.div_rpow hB hAB.le] at h1 h2
    have hsum : (A + B) / (A + B) ≤ A ^ α / (A + B) ^ α + B ^ α / (A + B) ^ α := by
      rw [add_div]; exact add_le_add h1 h2
    rw [div_self hAB.ne', ← add_div, one_le_div (Real.rpow_pos_of_pos hAB α)] at hsum
    exact hsum
  have hyoung : ((1 + |x| / 2) ^ (-q) * v x) ^ α ≤
      α * v x + (1 - α) * (1 + |x| / 2) ^ (-r) := by
    have hpq : (α⁻¹ : ℝ).HolderConjugate ((1 - α)⁻¹ : ℝ) := by
      rw [Real.holderConjugate_iff]
      exact ⟨(one_lt_inv₀ hα₀).mpr hα₁, by simp⟩
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (hv_nn x) α)
      (Real.rpow_nonneg (by positivity : 0 ≤ (1 + |x| / 2) ^ (-q)) α) hpq
    have hpow1 : ((v x) ^ α) ^ (α⁻¹ : ℝ) = v x := by
      rw [← Real.rpow_mul (hv_nn x), mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
    have hpow2 : (((1 + |x| / 2) ^ (-q)) ^ α) ^ ((1 - α)⁻¹ : ℝ) = (1 + |x| / 2) ^ (-r) := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; dsimp only [r]; ring
    rw [Real.mul_rpow (by positivity) (hv_nn x), mul_comm (((1 + |x| / 2) ^ (-q)) ^ α)]
    refine hy.trans_eq ?_
    rw [hpow1, hpow2, div_inv_eq_mul, div_inv_eq_mul, mul_comm (v x) α, mul_comm _ (1 - α)]
  have hexp_pow : (c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2)) ^ α =
      c₁ ^ α * Real.exp (-(α / (8 * t₁)) * x ^ 2) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  calc (heatSolution g t x) ^ α
      ≤ (c₀ * heatSolution g t₁ x) ^ α :=
        Real.rpow_le_rpow (nonneg_heatSolution hg.nonneg t x) hu_le hα₀.le
    _ = c₀ ^ α * (heatSolution g t₁ x) ^ α :=
        Real.mul_rpow (by positivity) (nonneg_heatSolution hg.nonneg t₁ x)
    _ ≤ c₀ ^ α * (c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) + (1 + |x| / 2) ^ (-q) * v x) ^ α := by
        gcongr; exact nonneg_heatSolution hg.nonneg t₁ x
    _ ≤ c₀ ^ α * ((c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2)) ^ α +
          ((1 + |x| / 2) ^ (-q) * v x) ^ α) := by
        gcongr; exact hsubadd _ _ (by positivity) (mul_nonneg (by positivity) (hv_nn x))
    _ ≤ w x := by
        dsimp only [w]
        rw [hexp_pow]
        gcongr

/-- Uniform `L¹` domination of `(heatSolution g t x)^α * (√(log(e + 1/u)))^K` on `[t₀, t₁]`
under `HasAlphaHeatDecay α g`. -/
theorem exists_integrable_bound_rpow_mul_log_heatSolution {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (K : ℕ) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
        |(heatSolution g t x) ^ α *
          (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K| ≤ w x := by
  have ht₁ : 0 < t₁ := ht₀.trans_le ht₀₁
  let c₀ : ℝ := √(t₁ / t₀)
  have hlog_dom : ∀ α' ∈ Ioo (0 : ℝ) α, ∃ C₀ > 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
      (heatSolution g t x) ^ α * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K ≤
        C₀ * (heatSolution g t x) ^ α' := by
    intro α' hα'
    have hdiff : 0 < α - α' := sub_pos.mpr hα'.2
    rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hK_pos
    · refine ⟨max 1 ((|M| + 1) ^ (α - α')), by positivity, fun t ht x ↦ ?_⟩
      have ht_pos := lt_of_lt_of_le ht₀ ht.1
      have hu_nn := nonneg_heatSolution hg.nonneg t x
      have hu_le : heatSolution g t x ≤ |M| + 1 :=
        (le_trans (le_abs_self _) (abs_heatSolution_le hM t x)).trans (by linarith [le_abs_self M])
      have hsub : (heatSolution g t x) ^ α =
          (heatSolution g t x) ^ (α - α') * (heatSolution g t x) ^ α' := by
        rw [← Real.rpow_add (pos_heatSolution hgc hg ht_pos x), sub_add_cancel]
      have hK_eq : K = 0 := hK0.symm
      rw [hK_eq, pow_zero, mul_one, hsub]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu_nn _)
      exact (Real.rpow_le_rpow hu_nn hu_le hdiff.le).trans (le_max_right _ _)
    · have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
      let δ : ℝ := (α - α') / K
      have hδ : 0 < δ := by positivity
      let B₀ : ℝ := max 1 |M|
      let C₀ : ℝ := (√δ)⁻¹ ^ K * ((B₀ * Real.exp 1 + 1) ^ ((α - α') / 2) * B₀ ^ ((α - α') / 2))
      refine ⟨C₀, by positivity, fun t ht x ↦ ?_⟩
      have ht_pos := lt_of_lt_of_le ht₀ ht.1
      have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht_pos x
      let u := heatSolution g t x
      have hu_le : u ≤ B₀ := (le_trans (le_abs_self _) (abs_heatSolution_le hM t x)).trans
        ((le_abs_self M).trans (le_max_right _ _))
      have hlog_le : Real.log (Real.exp 1 + u⁻¹) ≤ (Real.exp 1 + u⁻¹) ^ δ / δ :=
        log_le_rpow_div hδ (by linarith [Real.one_le_exp zero_le_one, inv_pos.mpr hu_pos])
      have hsqrt_le :
          √(Real.log (Real.exp 1 + u⁻¹)) ≤ (Real.exp 1 + u⁻¹) ^ (δ / 2) * (√δ)⁻¹ := by
        have h1 := Real.sqrt_le_sqrt hlog_le
        rw [Real.sqrt_div (Real.rpow_nonneg (by positivity) _), div_eq_mul_inv] at h1
        have hpow_half : √((Real.exp 1 + u⁻¹) ^ δ) = (Real.exp 1 + u⁻¹) ^ (δ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rwa [hpow_half] at h1
      have hpow_K : (√(Real.log (Real.exp 1 + u⁻¹))) ^ K ≤
          (√δ)⁻¹ ^ K * (Real.exp 1 + u⁻¹) ^ ((α - α') / 2) := by
        have hpow_k2 : ((Real.exp 1 + u⁻¹) ^ (δ / 2)) ^ K =
            (Real.exp 1 + u⁻¹) ^ ((α - α') / 2) := by
          rw [← Real.rpow_natCast _ K, ← Real.rpow_mul (by positivity)]
          congr 1; dsimp only [δ]; field_simp [hK_real.ne']
        calc (√(Real.log (Real.exp 1 + u⁻¹))) ^ K
            ≤ ((Real.exp 1 + u⁻¹) ^ (δ / 2) * (√δ)⁻¹) ^ K :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le K
          _ = (√δ)⁻¹ ^ K * ((Real.exp 1 + u⁻¹) ^ (δ / 2)) ^ K := by rw [mul_pow, mul_comm]
          _ = (√δ)⁻¹ ^ K * (Real.exp 1 + u⁻¹) ^ ((α - α') / 2) := by rw [hpow_k2]
      have hu_split : u ^ α = u ^ (α - α') * u ^ α' := by
        rw [← Real.rpow_add hu_pos, sub_add_cancel]
      have hu_half : u ^ (α - α') = u ^ ((α - α') / 2) * u ^ ((α - α') / 2) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      have hcombine : u ^ ((α - α') / 2) * (Real.exp 1 + u⁻¹) ^ ((α - α') / 2) =
          (u * Real.exp 1 + 1) ^ ((α - α') / 2) := by
        rw [← Real.mul_rpow hu_pos.le (by positivity), mul_add, mul_inv_cancel₀ hu_pos.ne']
      calc u ^ α * (√(Real.log (Real.exp 1 + u⁻¹))) ^ K
          ≤ u ^ α * ((√δ)⁻¹ ^ K * (Real.exp 1 + u⁻¹) ^ ((α - α') / 2)) :=
            mul_le_mul_of_nonneg_left hpow_K (Real.rpow_nonneg hu_pos.le _)
        _ = (√δ)⁻¹ ^ K * (u ^ ((α - α') / 2) * (Real.exp 1 + u⁻¹) ^ ((α - α') / 2)) *
              u ^ ((α - α') / 2) * u ^ α' := by
            rw [hu_split, hu_half]; ring
        _ = (√δ)⁻¹ ^ K * (u * Real.exp 1 + 1) ^ ((α - α') / 2) *
              u ^ ((α - α') / 2) * u ^ α' := by
            rw [hcombine]
        _ ≤ (√δ)⁻¹ ^ K * (B₀ * Real.exp 1 + 1) ^ ((α - α') / 2) * B₀ ^ ((α - α') / 2) *
              u ^ α' := by
            gcongr
        _ = C₀ * u ^ α' := by dsimp only [C₀]; ring
  by_cases hα1 : 1 < α
  · obtain ⟨C₀, hC₀, hdom⟩ := hlog_dom 1 ⟨zero_lt_one, hα1⟩
    have hK_g_t₁ : Integrable (fun x : ℝ ↦ (C₀ * c₀) * heatSolution g t₁ x) volume :=
      (isProbabilityDensity_heatSolution hg ht₁).integrable.const_mul (C₀ * c₀)
    refine ⟨_, hK_g_t₁, fun t ht x ↦ ?_⟩
    have hu_nn := nonneg_heatSolution hg.nonneg t x
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_nn _) (pow_nonneg (Real.sqrt_nonneg _) _))]
    have h1 := hdom t ht x
    rw [Real.rpow_one] at h1
    have hu_le : heatSolution g t x ≤ c₀ * heatSolution g t₁ x :=
      heatSolution_le_sqrt_div_mul hg ht₀ ht x
    calc (heatSolution g t x) ^ α * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K
        ≤ C₀ * heatSolution g t x := h1
      _ ≤ C₀ * (c₀ * heatSolution g t₁ x) := mul_le_mul_of_nonneg_left hu_le hC₀.le
      _ = (C₀ * c₀) * heatSolution g t₁ x := by ring
  · rcases hdec.resolve_left hα1 with ⟨rfl, hlogmom⟩ | ⟨-, hα_lt1, q, hq, hgq⟩
    · obtain ⟨C₀, hC₀, hdom⟩ := hlog_dom (3 / 4 : ℝ) ⟨by norm_num, by norm_num⟩
      have he_rpow : Integrable (fun x : ℝ ↦ (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ))) volume := by
        have h1e : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hdom_rpow := integrable_one_add_abs_half_rpow_neg (r := 3 / 2) (by norm_num)
        refine hdom_rpow.mono'
          (((continuous_const.add continuous_abs).rpow_const fun _ ↦ Or.inl
            (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg _)).ne').aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        linarith [abs_nonneg x]
      let h : ℝ → ℝ := fun y ↦ (Real.log (Real.exp 1 + |y|)) ^ K * g y
      have hh_nn : ∀ y : ℝ, 0 ≤ h y := fun y ↦ by
        have hlog_ge : 1 ≤ Real.log (Real.exp 1 + |y|) := by
          simpa only [Real.log_exp] using
            Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg y])
        exact mul_nonneg (pow_nonneg (by linarith) K) (hg.nonneg y)
      let v : ℝ → ℝ := fun x ↦ heatSolution h t₁ x
      have hv_int : Integrable v volume := by
        have hveq : v =
            InformationTheory.densityConv h (InformationTheory.isotropicGaussianPDF t₁) :=
          funext fun x ↦ heatSolution_eq_densityConv h ht₁ x
        rw [hveq]
        exact InformationTheory.integrable_densityConv (hlogmom K)
          (InformationTheory.integrable_isotropicGaussianPDF t₁)
      let c₁ : ℝ := (2 * π * t₁) ^ (-(1 : ℝ) / 2)
      let c₂ : ℝ := (√3) ^ K
      let c₃ : ℝ := (√2) ^ K
      obtain ⟨Ce, hCe, hexp⟩ := one_add_abs_pow_mul_exp_neg_le (a := (8 * t₁)⁻¹) (by positivity) K
      let w : ℝ → ℝ := fun x ↦
        C₀ * (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ)) +
          c₀ * c₂ * (c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) + c₃ * v x)
      have hw_int : Integrable w volume := by
        have hgauss := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (16 * t₁))).const_mul
          (c₁ * Ce)
        exact (he_rpow.const_mul C₀).add
          ((hgauss.add (hv_int.const_mul c₃)).const_mul (c₀ * c₂))
      refine ⟨w, hw_int, fun t ht x ↦ ?_⟩
      have ht_pos := lt_of_lt_of_le ht₀ ht.1
      have hu_pos := pos_heatSolution hgc hg ht_pos x
      let u := heatSolution g t x
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
        (pow_nonneg (Real.sqrt_nonneg _) _))]
      by_cases husmall : u ≤ (Real.exp 1 + |x|) ^ (-2 : ℝ)
      · have h1 := hdom t ht x
        rw [Real.rpow_one] at h1
        have hpow_le : u ^ (3 / 4 : ℝ) ≤ (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ)) := by
          calc u ^ (3 / 4 : ℝ) ≤ ((Real.exp 1 + |x|) ^ (-2 : ℝ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow hu_pos.le husmall (by norm_num)
            _ = (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ)) := by
                rw [← Real.rpow_mul (by positivity)]
                congr 1; norm_num
        have hterm1 : C₀ * u ^ (3 / 4 : ℝ) ≤ C₀ * (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le hC₀.le
        have hv_nn : 0 ≤ v x := nonneg_heatSolution hh_nn t₁ x
        have hterm2 : 0 ≤ c₀ * c₂ * (c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) + c₃ * v x) :=
          mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) hv_nn))
        dsimp only [w]
        have h1' : u * (√(Real.log (Real.exp 1 + u⁻¹))) ^ K ≤ C₀ * u ^ (3 / 4 : ℝ) := by
          simpa only [u, Real.rpow_one] using h1
        rw [Real.rpow_one]
        linarith
      · push Not at husmall
        have hex_gt2 : (2 : ℝ) < Real.exp 1 + |x| := by
          linarith [Real.exp_one_gt_two, abs_nonneg x]
        have hu_inv : u⁻¹ < (Real.exp 1 + |x|) ^ (2 : ℝ) := by
          have hinv : u⁻¹ < ((Real.exp 1 + |x|) ^ (-2 : ℝ))⁻¹ :=
            inv_strictAnti₀ (by positivity) husmall
          simpa only [← Real.rpow_neg (by positivity : 0 ≤ Real.exp 1 + |x|), neg_neg] using hinv
        have he_add : Real.exp 1 + u⁻¹ ≤ (Real.exp 1 + |x|) ^ (3 : ℕ) := by
          have hex_sq : Real.exp 1 ≤ (Real.exp 1 + |x|) ^ (2 : ℝ) := by
            calc Real.exp 1 ≤ Real.exp 1 + |x| := by linarith [abs_nonneg x]
              _ = (Real.exp 1 + |x|) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (Real.exp 1 + |x|) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have h2le : (2 : ℝ) * (Real.exp 1 + |x|) ^ (2 : ℝ) ≤ (Real.exp 1 + |x|) ^ (3 : ℕ) := by
            rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one, Real.rpow_two]
            exact mul_le_mul_of_nonneg_right hex_gt2.le (sq_nonneg _)
          linarith
        have hlog_le : Real.log (Real.exp 1 + u⁻¹) ≤ 3 * Real.log (Real.exp 1 + |x|) := by
          calc Real.log (Real.exp 1 + u⁻¹)
              ≤ Real.log ((Real.exp 1 + |x|) ^ (3 : ℕ)) :=
                Real.log_le_log (by positivity) he_add
            _ = 3 * Real.log (Real.exp 1 + |x|) := by rw [Real.log_pow]; norm_num
        have hsqrt_le : √(Real.log (Real.exp 1 + u⁻¹)) ≤
            √3 * √(Real.log (Real.exp 1 + |x|)) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt hlog_le
        have hpow_K : (√(Real.log (Real.exp 1 + u⁻¹))) ^ K ≤
            c₂ * (√(Real.log (Real.exp 1 + |x|))) ^ K := by
          calc (√(Real.log (Real.exp 1 + u⁻¹))) ^ K
              ≤ (√3 * √(Real.log (Real.exp 1 + |x|))) ^ K :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le K
            _ = c₂ * (√(Real.log (Real.exp 1 + |x|))) ^ K := mul_pow _ _ K
        have hlogx_ge : 1 ≤ Real.log (Real.exp 1 + |x|) := by
          simpa only [Real.log_exp] using
            Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg x])
        have hu_le : u ≤ c₀ * heatSolution g t₁ x :=
          heatSolution_le_sqrt_div_mul hg ht₀ ht x
        have hu₁_mul_le : heatSolution g t₁ x * (√(Real.log (Real.exp 1 + |x|))) ^ K ≤
            c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) + c₃ * v x := by
          let sKx : ℝ := (√(Real.log (Real.exp 1 + |x|))) ^ K
          let F1 : ℝ → ℝ := fun y ↦ sKx * (TauCeti.heatKernel (t₁ / 2) (x - y) * g y)
          let F2 : ℝ → ℝ := fun y ↦
            c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) * g y +
              c₃ * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y)
          have hK_g_int : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t₁ / 2) (x - y) * g y)
              volume := integrable_heatKernel_mul hg.integrable hg.nonneg ht₁ x
          have hK_h_int : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t₁ / 2) (x - y) * h y)
              volume := integrable_heatKernel_mul (hlogmom K) hh_nn ht₁ x
          have hF1_int : Integrable F1 volume := hK_g_int.const_mul sKx
          have hF2_int : Integrable F2 volume :=
            (hg.integrable.const_mul (c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2))).add
              (hK_h_int.const_mul c₃)
          have hpt : ∀ y : ℝ, F1 y ≤ F2 y := fun y ↦ by
            have hgy := hg.nonneg y
            by_cases hyx : |y| ≤ |x| / 2
            · have hsKx_bd : sKx ≤ (1 + |x|) ^ K := by
                have hsq1 : √(Real.log (Real.exp 1 + |x|)) ≤ Real.log (Real.exp 1 + |x|) := by
                  calc √(Real.log (Real.exp 1 + |x|))
                      ≤ √((Real.log (Real.exp 1 + |x|)) ^ 2) :=
                        Real.sqrt_le_sqrt (by nlinarith [hlogx_ge])
                    _ = Real.log (Real.exp 1 + |x|) := Real.sqrt_sq (by linarith)
                have hlog_bd : Real.log (Real.exp 1 + |x|) ≤ 1 + |x| := by
                  have hlin : Real.log (Real.exp 1 + |x|) =
                      1 + Real.log ((Real.exp 1 + |x|) / Real.exp 1) := by
                    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
                  have h2 := Real.log_le_sub_one_of_pos
                    (by positivity : 0 < (Real.exp 1 + |x|) / Real.exp 1)
                  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
                  have hdiv : (Real.exp 1 + |x|) / Real.exp 1 - 1 ≤ |x| := by
                    rw [sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos 1)]
                    nlinarith [abs_nonneg x]
                  linarith
                exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsq1.trans hlog_bd) K
              have hprod_exp : (1 + |x|) ^ K * Real.exp (-(1 / (8 * t₁)) * x ^ 2) ≤
                  Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) := by
                have h1 := hexp x
                have hexp_l : Real.exp (-(1 / (8 * t₁)) * x ^ 2) =
                    Real.exp (-((8 * t₁)⁻¹) * x ^ 2) := by congr 2; ring
                have hexp_r : Real.exp (-((8 * t₁)⁻¹ / 2) * x ^ 2) =
                    Real.exp (-(1 / (16 * t₁)) * x ^ 2) := by congr 2; ring
                rwa [← hexp_l, hexp_r] at h1
              have h1 : F1 y ≤ c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) * g y := by
                dsimp only [F1]
                calc sKx * (TauCeti.heatKernel (t₁ / 2) (x - y) * g y)
                    ≤ (1 + |x|) ^ K * (c₁ * Real.exp (-(1 / (8 * t₁)) * x ^ 2) * g y) :=
                      mul_le_mul hsKx_bd
                        (mul_le_mul_of_nonneg_right (heatKernel_far_le ht₁ hyx) hgy)
                        (mul_nonneg (TauCeti.heatKernel_pos (half_pos ht₁) _).le hgy)
                        (by positivity)
                  _ = c₁ * ((1 + |x|) ^ K * Real.exp (-(1 / (8 * t₁)) * x ^ 2)) * g y := by ring
                  _ ≤ c₁ * (Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2)) * g y := by gcongr
                  _ = c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) * g y := by ring
              have h2 : 0 ≤ c₃ * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y) :=
                mul_nonneg (by positivity)
                  (mul_nonneg (TauCeti.heatKernel_pos (half_pos ht₁) _).le (hh_nn y))
              dsimp only [F2]; linarith
            · push Not at hyx
              have he_le : Real.exp 1 + |x| ≤ (Real.exp 1 + |y|) ^ (2 : ℕ) := by
                have hex3 : Real.exp 1 < 3 := Real.exp_one_lt_three
                have hex2 : Real.exp 1 + |x| ≤ 2 * (Real.exp 1 + |y|) := by
                  linarith [Real.exp_one_gt_two]
                have h2le : 2 ≤ Real.exp 1 + |y| := by linarith [Real.exp_one_gt_two, abs_nonneg y]
                rw [pow_two]
                exact hex2.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
              have hlog_le2 : Real.log (Real.exp 1 + |x|) ≤
                  2 * Real.log (Real.exp 1 + |y|) := by
                calc Real.log (Real.exp 1 + |x|)
                    ≤ Real.log ((Real.exp 1 + |y|) ^ (2 : ℕ)) :=
                      Real.log_le_log (by positivity) he_le
                  _ = 2 * Real.log (Real.exp 1 + |y|) := by rw [Real.log_pow]; norm_num
              have hlogy_ge : 1 ≤ Real.log (Real.exp 1 + |y|) := by
                simpa only [Real.log_exp] using
                  Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg y])
              have hsqrt_le2 : √(Real.log (Real.exp 1 + |x|)) ≤
                  √2 * Real.log (Real.exp 1 + |y|) := by
                calc √(Real.log (Real.exp 1 + |x|))
                    ≤ √(2 * Real.log (Real.exp 1 + |y|)) := Real.sqrt_le_sqrt hlog_le2
                  _ = √2 * √(Real.log (Real.exp 1 + |y|)) := Real.sqrt_mul (by norm_num) _
                  _ ≤ √2 * Real.log (Real.exp 1 + |y|) := by
                      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                      calc √(Real.log (Real.exp 1 + |y|))
                          ≤ √((Real.log (Real.exp 1 + |y|)) ^ 2) :=
                            Real.sqrt_le_sqrt (by nlinarith [hlogy_ge])
                        _ = Real.log (Real.exp 1 + |y|) := Real.sqrt_sq (by linarith)
              have hsKx_le2 : sKx ≤ c₃ * (Real.log (Real.exp 1 + |y|)) ^ K := by
                dsimp only [sKx, c₃]
                calc (√(Real.log (Real.exp 1 + |x|))) ^ K
                    ≤ (√2 * Real.log (Real.exp 1 + |y|)) ^ K :=
                      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le2 K
                  _ = (√2) ^ K * (Real.log (Real.exp 1 + |y|)) ^ K := mul_pow _ _ K
              have h2 : F1 y ≤ c₃ * (TauCeti.heatKernel (t₁ / 2) (x - y) * h y) := by
                dsimp only [F1, h]
                calc sKx * (TauCeti.heatKernel (t₁ / 2) (x - y) * g y)
                    ≤ (c₃ * (Real.log (Real.exp 1 + |y|)) ^ K) *
                        (TauCeti.heatKernel (t₁ / 2) (x - y) * g y) :=
                      mul_le_mul_of_nonneg_right hsKx_le2
                        (mul_nonneg (TauCeti.heatKernel_pos (half_pos ht₁) _).le hgy)
                  _ = c₃ * (TauCeti.heatKernel (t₁ / 2) (x - y) *
                        ((Real.log (Real.exp 1 + |y|)) ^ K * g y)) := by ring
              have h1 : 0 ≤ c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) * g y :=
                mul_nonneg (by positivity) hgy
              dsimp only [F2]; linarith
          have hF1_eq : (∫ y : ℝ, F1 y) = heatSolution g t₁ x * sKx := by
            dsimp only [F1]
            rw [integral_const_mul, integral_heatKernel_mul g ht₁ x, mul_comm]
          have hF2_eq : (∫ y : ℝ, F2 y) =
              c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) + c₃ * v x := by
            dsimp only [F2]
            rw [integral_add (hg.integrable.const_mul _) (hK_h_int.const_mul _),
              integral_const_mul, integral_const_mul, hg.integral_eq_one, mul_one,
              integral_heatKernel_mul h ht₁ x]
          rw [← hF1_eq, ← hF2_eq]
          exact integral_mono hF1_int hF2_int hpt
        have hterm1_nn : 0 ≤ C₀ * (Real.exp 1 + |x|) ^ (-(3 / 2 : ℝ)) := by positivity
        rw [Real.rpow_one]
        calc u * (√(Real.log (Real.exp 1 + u⁻¹))) ^ K
            ≤ (c₀ * heatSolution g t₁ x) * (c₂ * (√(Real.log (Real.exp 1 + |x|))) ^ K) :=
              mul_le_mul hu_le hpow_K (pow_nonneg (Real.sqrt_nonneg _) K)
                (mul_nonneg (Real.sqrt_nonneg _) (nonneg_heatSolution hg.nonneg t₁ x))
          _ = c₀ * c₂ * (heatSolution g t₁ x * (√(Real.log (Real.exp 1 + |x|))) ^ K) := by ring
          _ ≤ c₀ * c₂ * (c₁ * Ce * Real.exp (-(1 / (16 * t₁)) * x ^ 2) + c₃ * v x) :=
              mul_le_mul_of_nonneg_left hu₁_mul_le (by positivity)
          _ ≤ w x := by dsimp only [w]; linarith
    · have hα_le : α ≤ 1 := hα_lt1.le
      have hq_pos : 0 < q := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hα_le) hα.le) hq
      have hinv_lt : (1 + q)⁻¹ < min α 1 := by
        refine lt_min ?_ (inv_lt_one_of_one_lt₀ (by linarith))
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        rw [div_lt_iff₀ hα] at hq
        linarith
      let α' : ℝ := ((1 + q)⁻¹ + min α 1) / 2
      have hα'_pos : 0 < α' := by positivity
      have hα'_lt1 : α' < 1 := by
        dsimp only [α']; linarith [min_le_right α 1, hinv_lt]
      have hα'_ltα : α' < α := by
        dsimp only [α']; linarith [min_le_left α 1, hinv_lt]
      have hq' : (1 - α') / α' < q := by
        rw [div_lt_iff₀ hα'_pos]
        have : (1 + q)⁻¹ < α' := by dsimp only [α']; linarith
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at this
        linarith
      obtain ⟨C₀, hC₀, hdom⟩ := hlog_dom α' ⟨hα'_pos, hα'_ltα⟩
      obtain ⟨w, hw_int, hw_le⟩ := exists_integrable_heatSolution_rpow_on_Icc hg hα'_pos hα'_lt1
        hq' hgq ht₀ ht₀₁
      refine ⟨fun x ↦ C₀ * w x, hw_int.const_mul C₀, fun t ht x ↦ ?_⟩
      have hu_nn := nonneg_heatSolution hg.nonneg t x
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_nn _) (pow_nonneg (Real.sqrt_nonneg _) _))]
      exact (hdom t ht x).trans (mul_le_mul_of_nonneg_left (hw_le t ht x) hC₀.le)

/-- Uniform `L¹` bound for arbitrary monomials `u(t, x)^α ∏ᵢ (u⁽ⁱ⁾(t, x) / u(t, x))^{pᵢ}` on
compact time intervals `[t₀, t₁] ⊂ (0, ∞)`. -/
theorem exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (s : Finset ℕ) (p : ℕ → ℕ) :
    ∃ w : ℝ → ℝ, Integrable w volume ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
        |(heatSolution g t x) ^ α *
          ∏ i ∈ s, (iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (p i)| ≤
          w x := by
  let K : ℕ := ∑ i ∈ s, i * p i
  have hcoeff : ∀ i : ℕ, ∃ Cᵢ > 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
      |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ≤
        Cᵢ * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ i := by
    intro i
    obtain ⟨Cᵢ, hCᵢ, hbi⟩ := exists_abs_iteratedDeriv_heatSolution_le_on_Icc hgc hM hg ht₀ ht₀₁ i
    refine ⟨Cᵢ, hCᵢ, fun t ht x ↦ ?_⟩
    have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg (lt_of_lt_of_le ht₀ ht.1) x
    rw [abs_div, abs_of_pos hu_pos, div_le_iff₀ hu_pos]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbi t ht x
  choose Cf hCf_pos hCf using hcoeff
  let C : ℝ := ∏ i ∈ s, (Cf i) ^ (p i)
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_bound_rpow_mul_log_heatSolution hgc hM hg hα hdec
    ht₀ ht₀₁ K
  refine ⟨fun x ↦ C * w x, hw_int.const_mul C, fun t ht x ↦ ?_⟩
  have ht_pos := lt_of_lt_of_le ht₀ ht.1
  have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht_pos x
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos α), Finset.abs_prod]
  have hprod : ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i) ≤
      C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K := by
    calc ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i)
        ≤ ∏ i ∈ s, (Cf i * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ i) ^ (p i) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hCf i t ht x) _
      _ = ∏ i ∈ s, ((Cf i) ^ (p i) *
            (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ (i * p i)) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul]
      _ = C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc (heatSolution g t x) ^ α *
        ∏ i ∈ s, |(iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (p i)|
      = (heatSolution g t x) ^ α *
          ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i) := by
        simp_rw [abs_pow]
    _ ≤ (heatSolution g t x) ^ α *
          (C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K) :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hu_pos.le _)
    _ = C * |(heatSolution g t x) ^ α *
          (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K| := by
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
          (pow_nonneg (Real.sqrt_nonneg _) _))]
        ring
    _ ≤ C * w x := mul_le_mul_of_nonneg_left (hw t ht x)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hCf_pos i).le _)

/-- Cauchy-density counterexample at `α = 1/2`: `g(x) = (π(1 + x^2))⁻¹` is a bounded continuous
probability density, yet `u(t, ·)^{1/2} ∉ L¹(ℝ)` for every `t > 0`. -/
theorem not_integrable_rpow_half_heatSolution_cauchy {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦
      (heatSolution (fun y : ℝ ↦ (π * (1 + y ^ 2))⁻¹) t x) ^ (1 / 2 : ℝ)) volume := by
  let g : ℝ → ℝ := fun y ↦ (π * (1 + y ^ 2))⁻¹
  have hg_pd : InformationTheory.IsProbabilityDensity g :=
    InformationTheory.isProbabilityDensity_cauchy_not_hasFiniteSecondMoment.1
  let c : ℝ := (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-1 / (2 * t))
  have hc : 0 < c := by positivity
  have hnot : ¬ IntegrableOn (fun x : ℝ ↦ √(c / (2 * π)) * x ^ (-1 : ℝ)) (Ioi (2 : ℝ)) volume := by
    intro h
    have hinv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi (2 : ℝ)) volume := by
      simpa [mul_assoc] using IntegrableOn.congr_fun (h.const_mul (√(c / (2 * π)))⁻¹)
        (fun x _ ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul])
        measurableSet_Ioi
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -1) le_rfl hinv
  intro hint
  apply hnot
  refine hint.integrableOn.mono' ?_ ?_
  · exact (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x (hx : 2 < x) ↦
        Or.inl (by dsimp; linarith))).aestronglyMeasurable
      measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 2 < x)
  have hx0 : 0 < x := by linarith
  have hlow : c * (π * (1 + x ^ 2))⁻¹ ≤ heatSolution g t x := by
    rw [heatSolution_eq_densityConv g ht x, InformationTheory.densityConv_apply]
    have hK_g_int : Integrable (fun y : ℝ ↦ g y * TauCeti.heatKernel (t / 2) (x - y)) volume := by
      have hcont : Continuous (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) :=
        ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous).comp
          (continuous_const.sub continuous_id)
      exact (hg_pd.integrable.const_mul ((2 * π * t) ^ (-(1 : ℝ) / 2))).mono'
        (hg_pd.integrable.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hg_pd.nonneg y),
            Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le, heatKernel_half_eq ht]
          have hexp : Real.exp (-(((x - y) / √t) ^ 2 / 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          calc g y * ((2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(((x - y) / √t) ^ 2 / 2)))
              ≤ g y * ((2 * π * t) ^ (-(1 : ℝ) / 2) * 1) := by
                have hy_nn := hg_pd.nonneg y; gcongr
            _ = (2 * π * t) ^ (-(1 : ℝ) / 2) * g y := by ring)
    have hnn : ∀ y : ℝ, 0 ≤ g y * TauCeti.heatKernel (t / 2) (x - y) := fun y ↦
      mul_nonneg (hg_pd.nonneg y) (TauCeti.heatKernel_pos (half_pos ht) _).le
    have hset : ∫ y in Icc (x - 1) x, g y * TauCeti.heatKernel (t / 2) (x - y) ≤
        ∫ y : ℝ, g y * TauCeti.heatKernel (t / 2) (x - y) :=
      setIntegral_le_integral hK_g_int (ae_of_all _ hnn)
    have hsub : c * (π * (1 + x ^ 2))⁻¹ =
        ∫ _ in Icc (x - 1) x, c * (π * (1 + x ^ 2))⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hpt : ∀ y ∈ Icc (x - 1) x,
        c * (π * (1 + x ^ 2))⁻¹ ≤ g y * TauCeti.heatKernel (t / 2) (x - y) := by
      intro y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hgy : (π * (1 + x ^ 2))⁻¹ ≤ g y := by
        refine inv_anti₀ (by positivity) ?_
        have : y ^ 2 ≤ x ^ 2 := by nlinarith [hy0, hy.2]
        nlinarith [Real.pi_pos]
      have hKy : c ≤ TauCeti.heatKernel (t / 2) (x - y) := by
        rw [heatKernel_half_eq ht (x - y)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : (x - y) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        rw [div_pow, Real.sq_sqrt ht.le]
        have : (x - y) ^ 2 / t / 2 ≤ 1 / (2 * t) := by
          rw [div_div, mul_comm t 2]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        rw [neg_div]
        linarith
      calc c * (π * (1 + x ^ 2))⁻¹ ≤ TauCeti.heatKernel (t / 2) (x - y) * g y :=
            mul_le_mul hKy hgy (by positivity) (TauCeti.heatKernel_pos (half_pos ht) _).le
        _ = g y * TauCeti.heatKernel (t / 2) (x - y) := mul_comm _ _
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hK_g_int.integrableOn measurableSet_Icc hpt
    have hconv : (∫ y : ℝ, g y * InformationTheory.isotropicGaussianPDF t (x - y)) =
        ∫ y : ℝ, g y * TauCeti.heatKernel (t / 2) (x - y) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [InformationTheory.isotropicGaussianPDF_of_pos ht])
    rw [hconv]
    linarith
  have hx_bd : √(c / (2 * π)) * x ^ (-1 : ℝ) ≤ (c * (π * (1 + x ^ 2))⁻¹) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
    have h1 : c / (2 * π * x ^ 2) ≤ c * (π * (1 + x ^ 2))⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by nlinarith [h1x, Real.pi_pos])) hc.le
    calc √(c / (2 * π)) * x ^ (-1 : ℝ) = √(c / (2 * π)) / x := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv (√(c / (2 * π)))]
      _ = √(c / (2 * π) / x ^ 2) := by
          conv_rhs => rw [Real.sqrt_div (by positivity), Real.sqrt_sq hx0.le]
      _ = √(c / (2 * π * x ^ 2)) := by rw [div_div]
      _ ≤ √(c * (π * (1 + x ^ 2))⁻¹) := Real.sqrt_le_sqrt h1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _))]
  exact hx_bd.trans (Real.rpow_le_rpow (by positivity) hlow (by norm_num))

/-- Heat-flow specialization of the `α → 1` Shannon limit: for any bounded continuous probability
density `g` with a finite `q₀`-th power moment `q₀ > 0` (`HasAlphaHeatDecay α₀ g` for some
`α₀ < 1`, or finite second moment), `tsallisDiffEntropy α (heatSolution g t) →
InformationTheory.shannonDiffEntropy (heatSolution g t)` as `α → 1`. -/
theorem tendsto_tsallisDiffEntropy_heatSolution_one {g : ℝ → ℝ} {M q₀ : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g) (hq₀ : 0 < q₀)
    (hgq : Integrable (fun y : ℝ ↦ (1 + |y|) ^ q₀ * g y) volume)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α : ℝ ↦ tsallisDiffEntropy α (heatSolution g t)) (𝓝[≠] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy (heatSolution g t))) := by
  let δ : ℝ := min (1 / 2) (q₀ / (2 * (1 + q₀)))
  have hδ₀ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlo_pos : 0 < 1 - δ := by linarith
  have hhi_gt : 1 < 1 + δ := by linarith
  have hq_lo : (1 - (1 - δ)) / (1 - δ) < q₀ := by
    have hδ_le : δ ≤ q₀ / (2 * (1 + q₀)) := min_le_right _ _
    have h1δ_ge : 1 / 2 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (q₀ / (2 * (1 + q₀)))]
    have hmul_le : δ * (2 * (1 + q₀)) ≤ q₀ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (1 + q₀))).mp hδ_le
    rw [sub_sub_cancel, div_lt_iff₀ hlo_pos]
    nlinarith
  have hdec_lo : HasAlphaHeatDecay (1 - δ) g :=
    Or.inr (Or.inr ⟨hlo_pos, by linarith, q₀, hq_lo, hgq⟩)
  have hdec_hi : HasAlphaHeatDecay (1 + δ) g := hasAlphaHeatDecay_of_one_lt hhi_gt g
  obtain ⟨w_lo, hw_lo_int, hw_lo⟩ := exists_integrable_bound_rpow_mul_log_heatSolution hgc hM hg
    hlo_pos hdec_lo ht le_rfl 0
  obtain ⟨w_hi, hw_hi_int, hw_hi⟩ := exists_integrable_bound_rpow_mul_log_heatSolution hgc hM hg
    (by linarith) hdec_hi ht le_rfl 0
  have hc0 : Continuous (heatSolution g t) :=
    (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
  have hint_lo : Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ (1 - δ)) volume := by
    refine hw_lo_int.mono' ((hc0.rpow_const fun x ↦ Or.inl
      (pos_heatSolution hgc hg ht x).ne').aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have h1 := hw_lo t ⟨le_rfl, le_rfl⟩ x
    simp only [pow_zero, mul_one] at h1
    simpa only [Real.norm_eq_abs] using h1
  have hint_hi : Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ (1 + δ)) volume := by
    refine hw_hi_int.mono' ((hc0.rpow_const fun x ↦ Or.inl
      (pos_heatSolution hgc hg ht x).ne').aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have h1 := hw_hi t ⟨le_rfl, le_rfl⟩ x
    simp only [pow_zero, mul_one] at h1
    simpa only [Real.norm_eq_abs] using h1
  exact tendsto_tsallisDiffEntropy_one (isProbabilityDensity_heatSolution hg ht) hδ₀ hδ₁
    hint_lo hint_hi

/-- Heavy-tailed bounded continuous probability density `y ↦ (2 * (e + |y|) * (log (e + |y|))²)⁻¹`,
serving as the `α = 1` counterexample in `README.md#formalization-notes`. -/
def invLogSqDensity (y : ℝ) : ℝ :=
  (2 * (Real.exp 1 + |y|) * (Real.log (Real.exp 1 + |y|)) ^ 2)⁻¹

theorem invLogSqDensity_def (y : ℝ) :
    invLogSqDensity y = (2 * (Real.exp 1 + |y|) * (Real.log (Real.exp 1 + |y|)) ^ 2)⁻¹ := rfl

/-- `invLogSqDensity` satisfies all standing assumptions (`Continuous`, `|g y| ≤ (2 e)⁻¹`, and
`IsProbabilityDensity`), while `heatSolution invLogSqDensity t * log (heatSolution invLogSqDensity
t)` fails to be integrable (with infinite `L¹`-norm integral `⊤`) for every `t > 0`. -/
theorem not_integrable_mul_log_heatSolution_inv_log_sq :
    Continuous invLogSqDensity ∧
      (∀ y : ℝ, |invLogSqDensity y| ≤ (2 * Real.exp 1)⁻¹) ∧
      InformationTheory.IsProbabilityDensity invLogSqDensity ∧
      ∀ {t : ℝ}, 0 < t →
        ¬ Integrable (fun x : ℝ ↦
          heatSolution invLogSqDensity t x * Real.log (heatSolution invLogSqDensity t x)) volume ∧
          (∫⁻ x : ℝ, ENNReal.ofReal
            |heatSolution invLogSqDensity t x *
              Real.log (heatSolution invLogSqDensity t x)|) = ⊤ := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_ge1 : ∀ y : ℝ, 1 ≤ Real.log (Real.exp 1 + |y|) := fun y ↦ by
    simpa only [Real.log_exp] using Real.log_le_log he_pos (by linarith [abs_nonneg y])
  have hden_pos : ∀ y : ℝ,
      0 < 2 * (Real.exp 1 + |y|) * (Real.log (Real.exp 1 + |y|)) ^ 2 := fun y ↦ by
    have := hlog_ge1 y; positivity
  have hgc : Continuous invLogSqDensity := by
    have hc1 : Continuous fun y : ℝ ↦ Real.exp 1 + |y| := continuous_const.add continuous_abs
    have hc2 : Continuous fun y : ℝ ↦ Real.log (Real.exp 1 + |y|) :=
      hc1.log fun y ↦ by positivity
    exact ((continuous_const.mul hc1).mul (hc2.pow 2)).inv₀ fun y ↦ (hden_pos y).ne'
  have hbd : ∀ y : ℝ, |invLogSqDensity y| ≤ (2 * Real.exp 1)⁻¹ := fun y ↦ by
    rw [invLogSqDensity_def, abs_of_pos (inv_pos.mpr (hden_pos y))]
    refine inv_anti₀ (by positivity) ?_
    have hl := hlog_ge1 y
    have h1 : 1 ≤ (Real.log (Real.exp 1 + |y|)) ^ 2 := by nlinarith
    have h2 : Real.exp 1 ≤ Real.exp 1 + |y| := by linarith [abs_nonneg y]
    nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]
  have hnn : ∀ y : ℝ, 0 ≤ invLogSqDensity y := fun y ↦ (inv_pos.mpr (hden_pos y)).le
  have hint_Ioi_tail : IntegrableOn (fun y : ℝ ↦ y⁻¹ / (Real.log y) ^ 2)
      (Ioi (Real.exp 1)) volume :=
    integrableOn_inv_div_log_sq_Ioi (by linarith [Real.exp_one_gt_two])
  have hint_shift : IntegrableOn (fun y : ℝ ↦ (y + Real.exp 1)⁻¹ / (Real.log (y + Real.exp 1)) ^ 2)
      (Ioi (0 : ℝ)) volume := by
    have hmp : MeasurePreserving (fun y : ℝ ↦ y + Real.exp 1) volume volume :=
      measurePreserving_add_right volume (Real.exp 1)
    have hpre : (fun y : ℝ ↦ y + Real.exp 1) ⁻¹' Ioi (Real.exp 1) = Ioi (0 : ℝ) := by
      ext y; simp
    have hcomp := (hmp.integrableOn_comp_preimage
      (Homeomorph.addRight (Real.exp 1)).measurableEmbedding
      (s := Ioi (Real.exp 1)) (f := fun z : ℝ ↦ z⁻¹ / (Real.log z) ^ 2)).mpr hint_Ioi_tail
    rwa [hpre] at hcomp
  have hint_pos : IntegrableOn invLogSqDensity (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hhalf_int : IntegrableOn
        (fun y : ℝ ↦ (1 / 2 : ℝ) * ((y + Real.exp 1)⁻¹ / (Real.log (y + Real.exp 1)) ^ 2))
        (Ioi (0 : ℝ)) volume := hint_shift.const_mul (1 / 2 : ℝ)
    refine hhalf_int.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    rw [invLogSqDensity_def, abs_of_pos hy, add_comm (Real.exp 1) y, div_eq_mul_inv,
      mul_assoc, mul_inv, mul_inv]
    ring
  have hint_univ : Integrable invLogSqDensity volume := by
    rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hint_pos⟩
    have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : ((fun y : ℝ ↦ -y) ⁻¹' Ici (0 : ℝ)) = Iic (0 : ℝ) := by ext y; simp
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Ici (0 : ℝ)) (f := invLogSqDensity)).mpr hint_pos
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
    simp [invLogSqDensity_def, abs_neg]
  have hint_Ioi_val : ∫ y in Ioi (0 : ℝ), invLogSqDensity y = 1 / 2 := by
    have hval : ∫ z in Ioi (Real.exp 1), z⁻¹ / (Real.log z) ^ 2 = (Real.log (Real.exp 1))⁻¹ :=
      integral_inv_div_log_sq_Ioi (by linarith [Real.exp_one_gt_two])
    rw [Real.log_exp, inv_one] at hval
    have hmp : MeasurePreserving (fun y : ℝ ↦ y + Real.exp 1) volume volume :=
      measurePreserving_add_right volume (Real.exp 1)
    have hpre : (fun y : ℝ ↦ y + Real.exp 1) ⁻¹' Ioi (Real.exp 1) = Ioi (0 : ℝ) := by
      ext y; simp
    have hshift_eq := hmp.setIntegral_preimage_emb
      (Homeomorph.addRight (Real.exp 1)).measurableEmbedding
      (fun z : ℝ ↦ z⁻¹ / (Real.log z) ^ 2) (Ioi (Real.exp 1))
    rw [hpre, hval] at hshift_eq
    have hhalf : ∫ y in Ioi (0 : ℝ), invLogSqDensity y =
        (1 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ), (y + Real.exp 1)⁻¹ / (Real.log (y + Real.exp 1)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [invLogSqDensity_def, abs_of_pos hy, add_comm (Real.exp 1) y, div_eq_mul_inv,
        mul_assoc, mul_inv, mul_inv]
      ring
    rw [hhalf, hshift_eq, mul_one]
  have hint_val : ∫ y : ℝ, invLogSqDensity y = 1 := by
    have heven : ∀ y : ℝ, invLogSqDensity (-y) = invLogSqDensity y := fun y ↦ by
      simp [invLogSqDensity_def, abs_neg]
    have hs1 : ∫ y in Ioi (0 : ℝ), invLogSqDensity y =
        ∫ y in Iio (0 : ℝ), invLogSqDensity y := by
      have hneg := integral_comp_neg_Iic (0 : ℝ) invLogSqDensity
      simp only [neg_zero, heven] at hneg
      rw [← hneg, setIntegral_congr_set Iio_ae_eq_Iic]
    have hs2 : ∫ y in Ici (0 : ℝ), invLogSqDensity y =
        ∫ y in Ioi (0 : ℝ), invLogSqDensity y :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    have hsplit := intervalIntegral.integral_Iio_add_Ici
      (hint_univ.integrableOn (s := Iio 0)) (hint_univ.integrableOn (s := Ici 0))
    linarith
  have hg_pd : InformationTheory.IsProbabilityDensity invLogSqDensity :=
    ⟨hnn, hint_univ, hint_val⟩
  refine ⟨hgc, hbd, hg_pd, fun {t} ht ↦ ?_⟩
  have hnot_log : ¬ Integrable (fun x : ℝ ↦
      heatSolution invLogSqDensity t x * Real.log (heatSolution invLogSqDensity t x)) volume := by
    intro hint_mul
    let c : ℝ := (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-1 / (2 * t))
    have hc : 0 < c := by positivity
    have hlow : ∀ x : ℝ, 2 ≤ x → c * invLogSqDensity x ≤ heatSolution invLogSqDensity t x := by
      intro x hx
      rw [heatSolution_eq_densityConv invLogSqDensity ht x, InformationTheory.densityConv_apply]
      have hK_g_int : Integrable (fun y : ℝ ↦
          invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y)) volume :=
        (integrable_heatKernel_mul hg_pd.integrable hg_pd.nonneg ht x).congr
          (ae_of_all _ fun y ↦ mul_comm _ _)
      have hnn_int : ∀ y : ℝ, 0 ≤ invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) :=
        fun y ↦ mul_nonneg (hg_pd.nonneg y) (TauCeti.heatKernel_pos (half_pos ht) _).le
      have hset : ∫ y in Icc (x - 1) x, invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) ≤
          ∫ y : ℝ, invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) :=
        setIntegral_le_integral hK_g_int (ae_of_all _ hnn_int)
      have hsub : c * invLogSqDensity x = ∫ _ in Icc (x - 1) x, c * invLogSqDensity x := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      have hpt : ∀ y ∈ Icc (x - 1) x,
          c * invLogSqDensity x ≤ invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) := by
        intro y hy
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have hgy : invLogSqDensity x ≤ invLogSqDensity y := by
          rw [invLogSqDensity_def, invLogSqDensity_def, abs_of_nonneg hy0,
            abs_of_nonneg (by linarith)]
          have hly := hlog_ge1 y
          rw [abs_of_nonneg hy0] at hly
          refine inv_anti₀ (by positivity) ?_
          have hxy_le : Real.exp 1 + y ≤ Real.exp 1 + x := by linarith [hy.2]
          have hlog_le : Real.log (Real.exp 1 + y) ≤ Real.log (Real.exp 1 + x) :=
            Real.log_le_log (by positivity) hxy_le
          have hlog_sq : (Real.log (Real.exp 1 + y)) ^ 2 ≤ (Real.log (Real.exp 1 + x)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlog_le 2
          exact mul_le_mul (by gcongr) hlog_sq (by positivity) (by positivity)
        have hKy : c ≤ TauCeti.heatKernel (t / 2) (x - y) := by
          rw [heatKernel_half_eq ht (x - y)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsq : (x - y) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          rw [div_pow, Real.sq_sqrt ht.le]
          have : (x - y) ^ 2 / t / 2 ≤ 1 / (2 * t) := by
            rw [div_div, mul_comm t 2]
            exact div_le_div_of_nonneg_right hsq (by positivity)
          rw [neg_div]
          linarith
        calc c * invLogSqDensity x ≤ TauCeti.heatKernel (t / 2) (x - y) * invLogSqDensity y :=
              mul_le_mul hKy hgy (hnn x) (TauCeti.heatKernel_pos (half_pos ht) _).le
          _ = invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) := mul_comm _ _
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hK_g_int.integrableOn measurableSet_Icc hpt
      have hconv : (∫ y : ℝ, invLogSqDensity y * InformationTheory.isotropicGaussianPDF t (x - y)) =
          ∫ y : ℝ, invLogSqDensity y * TauCeti.heatKernel (t / 2) (x - y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [InformationTheory.isotropicGaussianPDF_of_pos ht])
      rw [hconv]
      linarith
    have hu_tend := tendsto_heatSolution_cocompact hg_pd.integrable ht
    have hu_top : Tendsto (heatSolution invLogSqDensity t) atTop (𝓝 0) :=
      hu_tend.mono_left ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_right)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hu_top (gt_mem_nhds (Real.exp_pos (-1))))
    let R : ℝ := max (max R₀ 2) (Real.exp (c / 2 + 1))
    have hneg_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ Real.exp (-1) →
        -(a * Real.log a) ≤ -(b * Real.log b) := by
      intro a b ha hab hb
      have hmono : MonotoneOn Real.negMulLog (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          Real.continuous_negMulLog.continuousOn ?_ ?_
        · exact Real.differentiableOn_negMulLog.mono fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (ha.trans hz.1).ne'
        · intro z hz
          rw [interior_Icc] at hz
          have hz_pos : 0 < z := ha.trans hz.1
          rw [Real.deriv_negMulLog hz_pos.ne']
          have hlog_le : Real.log z ≤ -1 := by
            rw [← Real.log_exp (-1)]
            exact Real.log_le_log hz_pos (hz.2.le.trans hb)
          linarith
      simpa only [Real.negMulLog_def, neg_mul] using
        hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hnot_log_int : ¬ IntegrableOn
        (fun x : ℝ ↦ (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹) (Ioi R) volume := by
      intro hint_on
      have hsub : ∀ N : ℝ, R < N →
          Real.log (Real.log (Real.exp 1 + N)) - Real.log (Real.log (Real.exp 1 + R)) ≤
            ∫ x in Ioi R, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ := by
        intro N hRN
        have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.log (Real.exp 1 + x))) (Icc R N) := by
          refine (ContinuousOn.log ?_ fun x hx ↦ ?_)
          · exact (continuousOn_const.add continuousOn_id).log fun x hx ↦ by
              have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.1
              have hpos : 0 < Real.exp 1 + x := by linarith
              exact hpos.ne'
          · have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.1
            have := Real.log_le_log he_pos (by linarith : Real.exp 1 ≤ Real.exp 1 + x)
            rw [Real.log_exp] at this
            linarith
        have hderiv : ∀ x ∈ Ioo R N, HasDerivAt
            (fun y : ℝ ↦ Real.log (Real.log (Real.exp 1 + y)))
            ((Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹) x := by
          intro x hx
          have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.1.le
          have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 1 + y) 1 x := by
            simpa using (hasDerivAt_id x).const_add (Real.exp 1)
          have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp 1 + y)) (1 / (Real.exp 1 + x)) x :=
            h1.log (by linarith)
          have hlog_ge : 1 ≤ Real.log (Real.exp 1 + x) := by
            simpa only [Real.log_exp] using Real.log_le_log he_pos (by linarith)
          have h3 := h2.log (by linarith)
          refine h3.congr_deriv ?_
          rw [one_div, div_eq_mul_inv, mul_comm]
        have hint_int : IntervalIntegrable
            (fun x : ℝ ↦ (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹) volume R N :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hRN.le).mpr
            (hint_on.mono_set Ioc_subset_Ioi_self)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRN.le hcont
          (fun x hx ↦ hderiv x hx) hint_int
        have hioc : ∫ x in R..N, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ =
            ∫ x in Ioc R N, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ :=
          intervalIntegral.integral_of_le hRN.le
        rw [hioc] at hftc
        have hle_set : ∫ x in Ioc R N, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ ≤
            ∫ x in Ioi R, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ := by
          refine setIntegral_mono_set hint_on ?_ (Eventually.of_forall fun _ h ↦ h.1)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
          have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.le
          have h1 := hlog_ge1 x
          rw [abs_of_nonneg (by linarith)] at h1
          positivity
        linarith
      have htend_N : Tendsto (fun N : ℝ ↦ Real.log (Real.log (Real.exp 1 + N)) -
            Real.log (Real.log (Real.exp 1 + R))) atTop atTop := by
        have hlin : Tendsto (fun N : ℝ ↦ Real.exp 1 + N) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_id
        have hlog1 : Tendsto (fun N : ℝ ↦ Real.log (Real.exp 1 + N)) atTop atTop :=
          Real.tendsto_log_atTop.comp hlin
        refine tendsto_atTop.mpr fun b ↦ ?_
        filter_upwards [(Real.tendsto_log_atTop.comp hlog1).eventually_ge_atTop
          (b + Real.log (Real.log (Real.exp 1 + R)))] with N hN
        simp only [Function.comp_apply] at hN
        linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_N (Ioi_mem_atTop
        (∫ x in Ioi R, (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹)))
      let N' : ℝ := max N (R + 1)
      have hbd_N := hsub N' (by linarith [le_max_right N (R + 1)])
      have hgt_N := hN N' (le_max_left N (R + 1))
      rw [mem_Ioi] at hgt_N
      linarith
    apply hnot_log_int
    refine (hint_mul.integrableOn.neg.const_mul (2 * c⁻¹)).mono' ?_ ?_
    · refine ((continuousOn_const.add continuousOn_id).inv₀ fun x (hx : R < x) ↦ ?_).mul
        (((continuousOn_const.add continuousOn_id).log fun x (hx : R < x) ↦ ?_).inv₀
          fun x (hx : R < x) ↦ ?_) |>.aestronglyMeasurable measurableSet_Ioi
      · have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.le
        have hpos : 0 < Real.exp 1 + x := by linarith
        exact hpos.ne'
      · have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.le
        have hpos : 0 < Real.exp 1 + x := by linarith
        exact hpos.ne'
      · have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.le
        have h1 := hlog_ge1 x; rw [abs_of_nonneg (by linarith)] at h1
        have hpos : 0 < Real.log (Real.exp 1 + x) := by linarith
        exact hpos.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
      have hxR₀ : R₀ ≤ x := le_trans (le_trans (le_max_left R₀ 2) (le_max_left _ _)) hx.le
      have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right R₀ 2) (le_max_left _ _)) hx.le
      have hx_ex : Real.exp (c / 2 + 1) ≤ x := le_trans (le_max_right _ _) hx.le
      have hu_lt : heatSolution invLogSqDensity t x < Real.exp (-1) := hR₀ x hxR₀
      have hlow_x : c * invLogSqDensity x ≤ heatSolution invLogSqDensity t x := hlow x hx2
      have hcg_pos : 0 < c * invLogSqDensity x := mul_pos hc (inv_pos.mpr (hden_pos x))
      have hmono_x := hneg_mono hcg_pos hlow_x hu_lt.le
      have hl_ge : 1 ≤ Real.log (Real.exp 1 + x) := by
        simpa only [abs_of_nonneg (by linarith : 0 ≤ x)] using hlog_ge1 x
      have hl_c : c / 2 + 1 ≤ Real.log (Real.exp 1 + x) := by
        have h1 : Real.exp (c / 2 + 1) ≤ Real.exp 1 + x := by linarith [Real.exp_pos 1]
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hden_eq : (c * invLogSqDensity x)⁻¹ =
          (2 * c⁻¹) * (Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ 2 := by
        rw [invLogSqDensity_def, abs_of_nonneg (by linarith), mul_inv, inv_inv]
        ring
      have hlog_inv_ge : Real.log (Real.exp 1 + x) ≤ -(Real.log (c * invLogSqDensity x)) := by
        rw [← Real.log_inv, hden_eq]
        refine Real.log_le_log (by positivity) ?_
        have hl_half : c / 2 ≤ Real.log (Real.exp 1 + x) := by linarith
        have hc_mul : 1 ≤ 2 * c⁻¹ * (Real.log (Real.exp 1 + x)) ^ 2 := by
          have hcm : 1 ≤ 2 * c⁻¹ * (c / 2) := by field_simp [hc.ne']; exact le_rfl
          have hsq : c / 2 ≤ (Real.log (Real.exp 1 + x)) ^ 2 := by
            calc c / 2 ≤ Real.log (Real.exp 1 + x) := hl_half
              _ ≤ (Real.log (Real.exp 1 + x)) ^ 2 := by nlinarith [hl_ge]
          nlinarith [inv_pos.mpr hc]
        have he_nn : 0 ≤ Real.exp 1 + x := by linarith
        calc Real.exp 1 + x = 1 * (Real.exp 1 + x) := (one_mul _).symm
          _ ≤ (2 * c⁻¹ * (Real.log (Real.exp 1 + x)) ^ 2) * (Real.exp 1 + x) :=
              mul_le_mul_of_nonneg_right hc_mul he_nn
          _ = (2 * c⁻¹) * (Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ 2 := by ring
      have h1 : (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ =
          (2 * c⁻¹) * (c * invLogSqDensity x * Real.log (Real.exp 1 + x)) := by
        rw [invLogSqDensity_def, abs_of_nonneg (by linarith)]
        field_simp [hc.ne', (by positivity : Real.exp 1 + x ≠ 0),
          (by linarith : Real.log (Real.exp 1 + x) ≠ 0)]
      have hmul_lower : (Real.exp 1 + x)⁻¹ * (Real.log (Real.exp 1 + x))⁻¹ ≤
          (2 * c⁻¹) * (-(heatSolution invLogSqDensity t x *
            Real.log (heatSolution invLogSqDensity t x))) := by
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc c * invLogSqDensity x * Real.log (Real.exp 1 + x)
            ≤ c * invLogSqDensity x * (-(Real.log (c * invLogSqDensity x))) :=
              mul_le_mul_of_nonneg_left hlog_inv_ge hcg_pos.le
          _ = -(c * invLogSqDensity x * Real.log (c * invLogSqDensity x)) := by ring
          _ ≤ -(heatSolution invLogSqDensity t x *
                Real.log (heatSolution invLogSqDensity t x)) := hmono_x
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Pi.mul_apply, Pi.neg_apply, mul_neg] using hmul_lower
  refine ⟨hnot_log, ?_⟩
  by_contra hlt_top
  apply hnot_log
  have hc0 : Continuous (heatSolution invLogSqDensity t) :=
    (continuous_heatSolution hgc hbd).comp (continuous_const.prodMk continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ heatSolution invLogSqDensity t x *
        Real.log (heatSolution invLogSqDensity t x)) volume :=
    (hc0.mul (hc0.log fun x ↦ (pos_heatSolution hgc hg_pd ht x).ne')).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  exact lt_top_iff_ne_top.mpr hlt_top

end AlphaHeatDecay

end
end Papers.arxiv_2212_09269
