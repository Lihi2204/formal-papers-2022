module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.IsotonicRegression.Pava
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Papers.arxiv_2205_00336.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Extended Stein's Lemma, Piecewise-Constant Reduction, and PAVA Equivalence

Formalization under standard Lean axioms of the Lebesgue–Stieltjes calculus, repaired extended
Stein's lemma (`prop-extendedSL`), piecewise-constant reduction (`thrm-pwc-implementation`), and
corrected-sign penalty absorption / PAVA equivalence (`\eqref{eq-penaltyabsorption}`) for
`arXiv:2205.00336`.

## Main declarations

- `stieltjesPenalty_*`: Lebesgue–Stieltjes penalty calculus (linearity, monotonicity, TV bound,
  step indicators, absolutely continuous and Lebesgue-decomposition forms).
- `extended_stein_lemma_gaussianReal`, `extended_stein_lemma_stieltjes`,
  `extended_stein_lemma_no_singular_continuous`, `biasedRisk_eq_stein_form`: repaired extended
  Stein's lemma and Stein compound-risk identity.
- `pwcStepBasis`, `pwcFromVec`, `pwcApproximant`, `pwc_knot_minimizer`,
  `stieltjesPenalty_ge_sum_Ioc`, `pwc_implementation_strictMono`, `pwc_implementation`:
  piecewise-constant reduction on `classD0` / `classC0` to at most $n - 1$ KDE-minimizing knots.
- `pavaAbsorbedTarget`, `biasedRisk_pwc_eq_sq_dist_pavaAbsorbedTarget`,
  `isotoneStandardPava_pavaAbsorbedTarget_mem_range`,
  `pwcFromVec_isotoneStandardPava_isBiasedD0Minimizer`: corrected-sign penalty absorption and
  global optimality of standard isotonic PAVA over `classD0`.

## Source correspondence

Corresponds to `paper.tex` (`\ref{prop-extendedSL}`,
`\ref{thrm-pwc-implementation}`, `\eqref{eq-penaltyabsorption}`) and
`supplement.tex` (Appendix B, proofs of Proposition 2 and
Theorem 3).
-/

@[expose] public section

namespace Papers.arxiv_2205_00336

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. `stieltjesPenalty` Calculus API -/

section StieltjesCalculus

private lemma nhdsGT_neBot_real (x : ℝ) : (𝓝[>] x).NeBot :=
  nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_one x⟩

private lemma nhdsLT_neBot_real (x : ℝ) : (𝓝[<] x).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩

private lemma boundedVariationOn_const (c : ℝ) : BoundedVariationOn (fun _ : ℝ ↦ c) univ := by
  rw [BoundedVariationOn, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self c]
  exact ENNReal.zero_ne_top

private lemma boundedVariationOn_const_smul (c : ℝ) {d : ℝ → ℝ}
    (hd : BoundedVariationOn d univ) : BoundedVariationOn (c • d) univ :=
  (LipschitzWith.of_dist_le_mul (f := fun y : ℝ ↦ c • y) (K := ‖c‖₊) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, coe_nnNorm,
      Real.norm_eq_abs]).comp_boundedVariationOn hd

private lemma vectorMeasure_congr {f g : ℝ → ℝ} (hfg : f = g)
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) :
    hf.vectorMeasure = hg.vectorMeasure := by subst hfg; rfl

private lemma vectorMeasure_const (c : ℝ) : (boundedVariationOn_const c).vectorMeasure = 0 := by
  apply VectorMeasure.ext_of_Icc; intro a b hab
  have := nhdsGT_neBot_real b; have := nhdsLT_neBot_real a
  rw [(boundedVariationOn_const c).vectorMeasure_Icc hab,
    rightLim_eq_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] b) (𝓝 c)),
    leftLim_eq_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c) (𝓝[<] a) (𝓝 c)),
    sub_self, zero_apply]

private lemma vectorMeasure_add {d₁ d₂ : ℝ → ℝ} (hd₁ : BoundedVariationOn d₁ univ)
    (hd₂ : BoundedVariationOn d₂ univ) :
    (hd₁.add hd₂).vectorMeasure = hd₁.vectorMeasure + hd₂.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc; intro a b hab
  have := nhdsGT_neBot_real b; have := nhdsLT_neBot_real a
  have hr : (d₁ + d₂).rightLim b = d₁.rightLim b + d₂.rightLim b :=
    rightLim_eq_of_tendsto ((hd₁.tendsto_rightLim b).add (hd₂.tendsto_rightLim b))
  have hl : (d₁ + d₂).leftLim a = d₁.leftLim a + d₂.leftLim a :=
    leftLim_eq_of_tendsto ((hd₁.tendsto_leftLim a).add (hd₂.tendsto_leftLim a))
  rw [(hd₁.add hd₂).vectorMeasure_Icc hab, add_apply, hd₁.vectorMeasure_Icc hab,
    hd₂.vectorMeasure_Icc hab, hr, hl]; ring

private lemma vectorMeasure_smul (c : ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    (boundedVariationOn_const_smul c hd).vectorMeasure = c • hd.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc; intro a b hab
  have := nhdsGT_neBot_real b; have := nhdsLT_neBot_real a
  have hr : (c • d).rightLim b = c * d.rightLim b :=
    rightLim_eq_of_tendsto ((hd.tendsto_rightLim b).const_mul c)
  have hl : (c • d).leftLim a = c * d.leftLim a :=
    leftLim_eq_of_tendsto ((hd.tendsto_leftLim a).const_mul c)
  rw [(boundedVariationOn_const_smul c hd).vectorMeasure_Icc hab, smul_apply,
    hd.vectorMeasure_Icc hab, smul_eq_mul, hr, hl]; ring

private lemma vectorMeasure_sub {d₁ d₂ : ℝ → ℝ} (hd₁ : BoundedVariationOn d₁ univ)
    (hd₂ : BoundedVariationOn d₂ univ) :
    (hd₁.sub hd₂).vectorMeasure = hd₁.vectorMeasure - hd₂.vectorMeasure := by
  have heq : d₁ - d₂ = d₁ + (-1 : ℝ) • d₂ := funext fun _ ↦ by simp [sub_eq_add_neg]
  have hd₂' := boundedVariationOn_const_smul (-1) hd₂
  rw [vectorMeasure_congr heq (hd₁.sub hd₂) (hd₁.add hd₂'),
    vectorMeasure_add hd₁ hd₂', vectorMeasure_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma boundedVariationOn_abs_bound {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    ∃ C : ℝ, ∀ x : ℝ, |d x| ≤ C :=
  ⟨|d 0| + (eVariationOn d univ).toReal, fun x ↦ by
    have hdist := hd.dist_le (mem_univ x) (mem_univ 0)
    rw [Real.dist_eq] at hdist; linarith [abs_sub_abs_le_abs_sub (d x) (d 0)]⟩

private lemma rightLim_abs_bound {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    ∃ C : ℝ, ∀ x : ℝ, |d.rightLim x| ≤ C :=
  let ⟨C, hC⟩ := boundedVariationOn_abs_bound hd
  ⟨C, fun x ↦ have := nhdsGT_neBot_real x
    le_of_tendsto (hd.tendsto_rightLim x).abs (Eventually.of_forall hC)⟩

private lemma leftLim_abs_bound {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    ∃ C : ℝ, ∀ x : ℝ, |d.leftLim x| ≤ C :=
  let ⟨C, hC⟩ := boundedVariationOn_abs_bound hd
  ⟨C, fun x ↦ have := nhdsLT_neBot_real x
    le_of_tendsto (hd.tendsto_leftLim x).abs (Eventually.of_forall hC)⟩

private lemma monotone_rightLim {d : ℝ → ℝ} (hd_mono : Monotone d)
    (hd : BoundedVariationOn d univ) : Monotone d.rightLim := by
  intro x y hxy; rcases eq_or_lt_of_le hxy with rfl | hlt; · exact le_rfl
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m ≤ y := by dsimp [m]; linarith
  have h1 : d.rightLim x ≤ d m := have := nhdsGT_neBot_real x
    le_of_tendsto (hd.tendsto_rightLim x)
      (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hxm)) fun _ hu ↦ hd_mono hu.le)
  have h2 : d m ≤ d.rightLim y := have := nhdsGT_neBot_real y
    ge_of_tendsto (hd.tendsto_rightLim y)
      (Eventually.mono self_mem_nhdsWithin fun _ hu ↦ hd_mono (hmy.trans hu.le))
  exact h1.trans h2

private def stieltjesRightLim {d : ℝ → ℝ} (hd_mono : Monotone d)
    (hd : BoundedVariationOn d univ) : StieltjesFunction ℝ where
  toFun := d.rightLim
  mono' := monotone_rightLim hd_mono hd
  right_continuous' x := by
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    have h := hd.rightLim.tendsto_rightLim x
    rwa [rightLim_rightLim (hd.tendsto_rightLim x)] at h

private lemma isFiniteMeasure_stieltjesRightLim {d : ℝ → ℝ} (hd_mono : Monotone d)
    (hd : BoundedVariationOn d univ) : IsFiniteMeasure (stieltjesRightLim hd_mono hd).measure :=
  let ⟨_, hC⟩ := rightLim_abs_bound hd
  (stieltjesRightLim hd_mono hd).isFiniteMeasure_of_forall_abs_le hC

private lemma vectorMeasure_eq_toSignedMeasure_of_monotone {d : ℝ → ℝ} (hd_mono : Monotone d)
    (hd : BoundedVariationOn d univ) :
    @Measure.toSignedMeasure ℝ _ (stieltjesRightLim hd_mono hd).measure
        (isFiniteMeasure_stieltjesRightLim hd_mono hd) = hd.vectorMeasure := by
  have := isFiniteMeasure_stieltjesRightLim hd_mono hd
  apply VectorMeasure.ext_of_Icc; intro a b hab; have := nhdsLT_neBot_real a
  rw [Measure.toSignedMeasure_apply_measurable measurableSet_Icc, measureReal_def,
    StieltjesFunction.measure_Icc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr ((stieltjesRightLim hd_mono hd).mono.leftLim_le hab)),
    hd.vectorMeasure_Icc hab]
  simp only [stieltjesRightLim, leftLim_rightLim (hd.tendsto_leftLim a)]

private lemma integrable_vectorMeasure_of_bound {φ d : ℝ → ℝ} (hd : BoundedVariationOn d univ)
    (hφ_meas : AEStronglyMeasurable φ hd.vectorMeasure.variation) {M : ℝ}
    (hφ_bd : ∀ t, |φ t| ≤ M) : hd.vectorMeasure.Integrable φ :=
  Integrable.of_bound hφ_meas M (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hφ_bd t)

/-- The Lebesgue–Stieltjes penalty of any constant function is zero. -/
@[simp]
theorem stieltjesPenalty_const (φ : ℝ → ℝ) (c : ℝ) : stieltjesPenalty φ (fun _ ↦ c) = 0 := by
  rw [stieltjesPenalty_of_boundedVariationOn φ (boundedVariationOn_const c),
    vectorMeasure_const, VectorMeasure.integral_zero_vectorMeasure]

/-- Additivity of `stieltjesPenalty` in the integrator for bounded-variation functions. -/
theorem stieltjesPenalty_add {φ d₁ d₂ : ℝ → ℝ} (hd₁ : BoundedVariationOn d₁ univ)
    (hd₂ : BoundedVariationOn d₂ univ) (hφ₁ : hd₁.vectorMeasure.Integrable φ)
    (hφ₂ : hd₂.vectorMeasure.Integrable φ) :
    stieltjesPenalty φ (d₁ + d₂) = stieltjesPenalty φ d₁ + stieltjesPenalty φ d₂ := by
  rw [stieltjesPenalty_of_boundedVariationOn φ (hd₁.add hd₂),
    stieltjesPenalty_of_boundedVariationOn φ hd₁, stieltjesPenalty_of_boundedVariationOn φ hd₂,
    vectorMeasure_add hd₁ hd₂, VectorMeasure.integral_add_vectorMeasure hφ₁ hφ₂]

/-- Subtraction of `stieltjesPenalty` in the integrator for bounded-variation functions. -/
theorem stieltjesPenalty_sub {φ d₁ d₂ : ℝ → ℝ} (hd₁ : BoundedVariationOn d₁ univ)
    (hd₂ : BoundedVariationOn d₂ univ) (hφ₁ : hd₁.vectorMeasure.Integrable φ)
    (hφ₂ : hd₂.vectorMeasure.Integrable φ) :
    stieltjesPenalty φ (d₁ - d₂) = stieltjesPenalty φ d₁ - stieltjesPenalty φ d₂ := by
  rw [stieltjesPenalty_of_boundedVariationOn φ (hd₁.sub hd₂),
    stieltjesPenalty_of_boundedVariationOn φ hd₁, stieltjesPenalty_of_boundedVariationOn φ hd₂,
    vectorMeasure_sub hd₁ hd₂, VectorMeasure.integral_sub_vectorMeasure hφ₁ hφ₂]

/-- Scalar homogeneity of `stieltjesPenalty` in the integrator. -/
theorem stieltjesPenalty_smul (φ : ℝ → ℝ) (c : ℝ) {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    stieltjesPenalty φ (c • d) = c * stieltjesPenalty φ d := by
  rw [stieltjesPenalty_of_boundedVariationOn φ (boundedVariationOn_const_smul c hd),
    stieltjesPenalty_of_boundedVariationOn φ hd, vectorMeasure_smul c hd,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

/-- Nonnegativity of `stieltjesPenalty` for nonnegative test functions against monotone
bounded-variation integrators. -/
theorem stieltjesPenalty_nonneg_of_monotone {φ d : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t)
    (hd_mono : Monotone d) (hd : BoundedVariationOn d univ) : 0 ≤ stieltjesPenalty φ d := by
  have := isFiniteMeasure_stieltjesRightLim hd_mono hd
  rw [stieltjesPenalty_of_boundedVariationOn φ hd,
    ← vectorMeasure_eq_toSignedMeasure_of_monotone hd_mono hd,
    VectorMeasure.integral_mul_toSignedMeasure]
  exact integral_nonneg hφ

/-- Total-variation upper bound on `|stieltjesPenalty φ d|` for uniformly bounded `φ`. -/
theorem stieltjesPenalty_abs_le {φ d : ℝ → ℝ} {M : ℝ} (hd : BoundedVariationOn d univ)
    (hφ : ∀ t, |φ t| ≤ M) : |stieltjesPenalty φ d| ≤ M * (eVariationOn d univ).toReal := by
  rw [stieltjesPenalty_of_boundedVariationOn φ hd]
  have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := hd.vectorMeasure)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := φ) (C := M)
    (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hφ t)
  rw [Real.norm_eq_abs, ContinuousLinearMap.opNorm_mul, mul_one] at hnorm
  have hvar : hd.vectorMeasure.variation.real univ ≤ (eVariationOn d univ).toReal := by
    rw [measureReal_def]; exact ENNReal.toReal_mono hd hd.variation_vectorMeasure_univ_le
  exact hnorm.trans (mul_le_mul_of_nonneg_left hvar ((abs_nonneg (φ 0)).trans (hφ 0)))

private lemma vectorMeasure_indicator_halfline {t₀ : ℝ} {s : Set ℝ}
    (hs_mem : ∀ u, t₀ < u → u ∈ s) (hs_not : ∀ u, u < t₀ → u ∉ s)
    (hd : BoundedVariationOn (s.indicator (fun _ : ℝ ↦ (1 : ℝ))) univ) :
    hd.vectorMeasure = VectorMeasure.dirac t₀ (1 : ℝ) := by
  let g : ℝ → ℝ := s.indicator (fun _ ↦ 1)
  have hrL : ∀ x : ℝ, g.rightLim x = if t₀ ≤ x then 1 else 0 := fun x ↦ by
    have := nhdsGT_neBot_real x; by_cases hx : t₀ ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      exact rightLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
        (indicator_of_mem (hs_mem u (hx.trans_lt hu)) _).symm) tendsto_const_nhds)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact rightLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hx))) fun u hu ↦
        (indicator_of_notMem (hs_not u hu) _).symm) tendsto_const_nhds)
  have hlL : ∀ x : ℝ, g.leftLim x = if t₀ < x then 1 else 0 := fun x ↦ by
    have := nhdsLT_neBot_real x; by_cases hx : t₀ < x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      exact leftLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono
        (nhdsWithin_le_nhds (Ioi_mem_nhds hx)) fun u hu ↦
        (indicator_of_mem (hs_mem u hu) _).symm) tendsto_const_nhds)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact leftLim_eq_of_tendsto (Tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
        (indicator_of_notMem (hs_not u (hu.trans_le (not_lt.mp hx))) _).symm) tendsto_const_nhds)
  apply VectorMeasure.ext_of_Icc; intro a b hab
  rw [hd.vectorMeasure_Icc hab, hrL b, hlL a]
  by_cases ht : t₀ ∈ Icc a b
  · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Icc ht]
    rcases mem_Icc.mp ht with ⟨_, _⟩; split_ifs <;> linarith
  · rw [VectorMeasure.dirac_apply_of_notMem ht]
    rw [mem_Icc, not_and_or, not_le, not_le] at ht; rcases ht with h | h <;> split_ifs <;> linarith

private lemma boundedVariationOn_indicator_halfline {s : Set ℝ}
    (hs : ∀ ⦃a b : ℝ⦄, a ≤ b → a ∈ s → b ∈ s) :
    BoundedVariationOn (Set.indicator s (fun _ : ℝ ↦ (1 : ℝ))) univ := by classical
  have hm : MonotoneOn (Set.indicator s (fun _ : ℝ ↦ (1 : ℝ))) univ :=
    fun _ _ _ _ hab ↦ by
      simp only [indicator_apply]; split_ifs with ha hb hb <;>
        first | linarith | exact absurd (hs hab ha) hb
  exact hm.boundedVariationOn (C := 1) fun _ _ ↦ by
    simp only [indicator_apply]; split_ifs <;> norm_num

/-- Evaluating `stieltjesPenalty` against a closed-right step function `[t₀, ∞)`. -/
@[simp] theorem stieltjesPenalty_indicator_Ici (φ : ℝ → ℝ) (t₀ : ℝ) :
    stieltjesPenalty φ (Set.indicator (Ici t₀) (fun _ ↦ 1)) = φ t₀ := by
  have hd := boundedVariationOn_indicator_halfline (s := Ici t₀) fun _ _ h ha ↦ ha.trans h
  rw [stieltjesPenalty_of_boundedVariationOn φ hd,
    vectorMeasure_indicator_halfline (fun _ h ↦ h.le) (fun _ h ↦ not_le.mpr h) hd,
    VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one]

/-- Evaluating `stieltjesPenalty` against an open-right step function `(t₀, ∞)`. -/
@[simp] theorem stieltjesPenalty_indicator_Ioi (φ : ℝ → ℝ) (t₀ : ℝ) :
    stieltjesPenalty φ (Set.indicator (Ioi t₀) (fun _ ↦ 1)) = φ t₀ := by
  have hd := boundedVariationOn_indicator_halfline (s := Ioi t₀) fun _ _ h ha ↦ ha.trans_le h
  rw [stieltjesPenalty_of_boundedVariationOn φ hd,
    vectorMeasure_indicator_halfline (fun _ h ↦ h) (fun _ h ↦ not_lt.mpr h.le) hd,
    VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one]

private lemma vectorMeasure_eq_withDensityᵥ_deriv_of_absCont {d : ℝ → ℝ}
    (hd_ac : ∀ a c, AbsolutelyContinuousOnInterval d a c) (hd : BoundedVariationOn d univ)
    (hd_int : Integrable (deriv d) volume) : hd.vectorMeasure = volume.withDensityᵥ (deriv d) := by
  apply VectorMeasure.ext_of_Icc; intro a b hab
  have hcont : ContinuousOn d (Icc (a - 1) (b + 1)) := by
    have h := (hd_ac (a - 1) (b + 1)).continuousOn; rwa [uIcc_of_le (by linarith)] at h
  have ha_c : ContinuousAt d a := hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hb_c : ContinuousAt d b := hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rw [hd.vectorMeasure_Icc hab, hb_c.continuousWithinAt.rightLim_eq,
    ha_c.continuousWithinAt.leftLim_eq, withDensityᵥ_apply hd_int measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    (hd_ac a b).integral_deriv_eq_sub]

/-- For a locally absolutely continuous bounded-variation integrator `d` with integrable
derivative, `stieltjesPenalty φ d` reduces to `∫ t, φ t * deriv d t`. -/
theorem stieltjesPenalty_eq_integral_deriv_of_absCont (φ : ℝ → ℝ) {d : ℝ → ℝ}
    (hd_ac : ∀ a c, AbsolutelyContinuousOnInterval d a c) (hd : BoundedVariationOn d univ)
    (hd_int : Integrable (deriv d) volume) : stieltjesPenalty φ d = ∫ t, φ t * deriv d t := by
  rw [stieltjesPenalty_of_boundedVariationOn φ hd,
    vectorMeasure_eq_withDensityᵥ_deriv_of_absCont hd_ac hd hd_int,
    VectorMeasure.integral_mul_withDensityᵥ hd_int]

private lemma integral_jump_of_variation_compl_eq_zero {φ d : ℝ → ℝ}
    (hd : BoundedVariationOn d univ) {d' : ℝ → ℝ} (hd' : Integrable d' volume)
    {s_jump : VectorMeasure ℝ ℝ} (hJ : ∃ J : Set ℝ, J.Countable ∧ s_jump.variation Jᶜ = 0)
    (hdecomp : hd.vectorMeasure = volume.withDensityᵥ d' + s_jump)
    (hφ_int : s_jump.Integrable φ) :
    ∫ᵛ t, φ t ∂[ContinuousLinearMap.mul ℝ ℝ; s_jump] =
      ∑' t : ℝ, φ t * (Function.rightLim d t - Function.leftLim d t) := by
  obtain ⟨J, hJ_cnt, hJ_null⟩ := hJ
  have hs_eq : ∀ t : ℝ, s_jump {t} = Function.rightLim d t - Function.leftLim d t := fun t ↦ by
    have hwd : (volume.withDensityᵥ d') {t} = 0 := by
      rw [withDensityᵥ_apply hd' (measurableSet_singleton t),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
    have h := congrArg (fun μ : VectorMeasure ℝ ℝ ↦ μ {t}) hdecomp
    rw [hd.vectorMeasure_singleton, add_apply, hwd, zero_add] at h; exact h.symm
  have hs_zero : ∀ t ∉ J, Function.rightLim d t - Function.leftLim d t = 0 := fun t ht ↦ by
    rw [← hs_eq t]
    have hle := (VectorMeasure.eNorm_measure_le_variation s_jump {t}).trans
      (measure_mono (singleton_subset_iff.mpr (show t ∈ Jᶜ from ht)))
    rwa [hJ_null, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
  have hsplit := VectorMeasure.setIntegral_add_compl hJ_cnt.measurableSet hφ_int
    (B := ContinuousLinearMap.mul ℝ ℝ)
  rw [VectorMeasure.setIntegral_of_variation_apply_eq_zero φ hJ_null, add_zero] at hsplit
  have := hJ_cnt.to_subtype
  have hJ_eq : (⋃ t : J, ({t.1} : Set ℝ)) = J := by ext x; simp
  have hsum := VectorMeasure.hasSum_setIntegral_iUnion (μ := s_jump)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := φ) (s := fun t : J ↦ {t.1})
    (fun _ ↦ measurableSet_singleton _)
    (fun _ _ hne ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hne))
    (by rw [hJ_eq]; exact hφ_int.integrableOn)
  rw [hJ_eq, hsplit] at hsum
  have hsupp : Function.support (fun t : ℝ ↦ φ t * (Function.rightLim d t - Function.leftLim d t))
      ⊆ J := fun t ht ↦ by_contra fun hnt ↦ ht (by simp [hs_zero t hnt])
  exact ((hasSum_subtype_iff_of_support_subset hsupp).mp (hsum.congr_fun fun t ↦ by
    rw [VectorMeasure.integral_singleton, ContinuousLinearMap.mul_apply',
      hs_eq t.1]; rfl)).tsum_eq.symm

/-- Decomposition of `stieltjesPenalty φ d` into a Lebesgue integral and countable jump sum
whenever `hd.vectorMeasure` has no singular continuous component. -/
theorem stieltjesPenalty_eq_deriv_add_jump_of_eq_measure {φ d d' : ℝ → ℝ}
    (hd : BoundedVariationOn d univ) (hd' : Integrable d' volume) {s_jump : VectorMeasure ℝ ℝ}
    (hJ : ∃ J : Set ℝ, J.Countable ∧ s_jump.variation Jᶜ = 0)
    (hdecomp : hd.vectorMeasure = volume.withDensityᵥ d' + s_jump)
    (hφ_cont : Continuous φ) {M : ℝ} (hφ_bd : ∀ t, |φ t| ≤ M) :
    stieltjesPenalty φ d =
      (∫ t, φ t * d' t) + ∑' t : ℝ, φ t * (Function.rightLim d t - Function.leftLim d t) := by
  have hφ_wd : (volume.withDensityᵥ d').Integrable φ :=
    VectorMeasure.integrable_withDensityᵥ_of_bound hφ_cont.aestronglyMeasurable M
      (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hφ_bd t)
  have hφ_jmp : s_jump.Integrable φ := Integrable.of_bound hφ_cont.aestronglyMeasurable M
    (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hφ_bd t)
  rw [stieltjesPenalty_of_boundedVariationOn φ hd, hdecomp,
    VectorMeasure.integral_add_vectorMeasure hφ_wd hφ_jmp,
    VectorMeasure.integral_mul_withDensityᵥ hd',
    integral_jump_of_variation_compl_eq_zero hd hd' hJ hdecomp hφ_jmp]

end StieltjesCalculus

/-! ### 2. Repaired Extended Stein's Lemma and Stein Risk Identity -/

section ExtendedStein

private lemma phiSigma_shift_eq_gaussianPDFReal (μ σ t : ℝ) :
    phiSigma σ (t - μ) = gaussianPDFReal μ (sigmaSq σ) t := by
  rw [phiSigma_eq, gaussianPDFReal_def, coe_sigmaSq]

private lemma phiSigma_boundedVariationOn (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    BoundedVariationOn (fun t ↦ phiSigma σ (t - μ)) univ := by
  let φ : ℝ → ℝ := fun t ↦ phiSigma σ (t - μ)
  have hmono_left : MonotoneOn φ (Iic μ) := fun a ha b hb hab ↦ by
    have h1 := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 (sigmaSq σ)
      (sub_nonneg.mpr hb) (sub_nonneg.mpr ha) (sub_le_sub_left hab μ)
    dsimp [φ]; rw [← phiSigma_neg σ (a - μ), ← phiSigma_neg σ (b - μ), neg_sub, neg_sub]; exact h1
  have hanti_right : AntitoneOn φ (Ici μ) := fun a ha b hb hab ↦ by
    dsimp [φ]; rw [phiSigma_shift_eq_gaussianPDFReal, phiSigma_shift_eq_gaussianPDFReal]
    exact TauCeti.Probability.antitoneOn_gaussianPDFReal μ (sigmaSq σ) ha hb hab
  have hbd : ∀ t ∈ univ, |φ t| ≤ (√(2 * π * σ ^ 2))⁻¹ := fun t _ ↦ by
    rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hσ _
  have hbv_left := hmono_left.boundedVariationOn fun t _ ↦ hbd t (mem_univ t)
  have hbv_right : BoundedVariationOn φ (Ici μ) := by
    have hneg : BoundedVariationOn (-φ) (Ici μ) :=
      (hanti_right.neg : MonotoneOn (-φ) (Ici μ)).boundedVariationOn fun t _ ↦ by
        rw [abs_neg]; exact hbd t (mem_univ t)
    rwa [BoundedVariationOn, ← eVariationOn.neg (f := φ)]
  rw [← Iic_union_Ici (a := μ)]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩)
    (eVariationOn.union φ (s := Iic μ) (t := Ici μ) isGreatest_Iic isLeast_Ici).le

private lemma hasDerivAt_phiSigma_shift (μ : ℝ) {σ : ℝ} (t : ℝ) :
    HasDerivAt (fun u ↦ phiSigma σ (u - μ)) (-(t - μ) / σ ^ 2 * phiSigma σ (t - μ)) t := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal μ (sigmaSq σ) t
  rw [coe_sigmaSq] at h
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    phiSigma_shift_eq_gaussianPDFReal μ σ u)).congr_deriv ?_
  rw [phiSigma_shift_eq_gaussianPDFReal]

private lemma integrable_deriv_phiSigma_shift (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (deriv (fun u ↦ phiSigma σ (u - μ))) volume := by
  have hid : Integrable (fun t : ℝ ↦ t - μ) (gaussianReal μ (sigmaSq σ)) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sub (integrable_const μ)
  have hmul : Integrable (fun t ↦ gaussianPDFReal μ (sigmaSq σ) t * (t - μ)) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (sigmaSq_ne_zero_iff.mpr hσ.ne')).mp hid
  have hderiv : deriv (fun u ↦ phiSigma σ (u - μ)) =
      fun t ↦ -(σ ^ 2)⁻¹ * (gaussianPDFReal μ (sigmaSq σ) t * (t - μ)) := by
    ext t; rw [(hasDerivAt_phiSigma_shift μ t).deriv, phiSigma_shift_eq_gaussianPDFReal]; ring
  rw [hderiv]; exact hmul.const_mul _

private lemma tendsto_phiSigma_shift_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t ↦ phiSigma σ (t - μ)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - μ) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -μ))).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  have harg : Tendsto (fun t : ℝ ↦ -(t - μ) ^ 2 / (2 * σ ^ 2)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)).atBot_div_const
      (by positivity : 0 < 2 * σ ^ 2)
  have hexp := (Real.tendsto_exp_atBot.comp harg).const_mul (√(2 * π * σ ^ 2))⁻¹
  rw [mul_zero] at hexp
  exact hexp.congr fun t ↦ by dsimp [Function.comp_def]; exact (phiSigma_eq σ (t - μ)).symm

private lemma tendsto_phiSigma_shift_atBot (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t ↦ phiSigma σ (t - μ)) atBot (𝓝 0) := by
  have hsym : (fun t ↦ phiSigma σ (t - μ)) = fun t ↦ phiSigma σ ((-t) - (-μ)) := by
    ext t; rw [← phiSigma_neg σ (t - μ)]; congr 1; ring
  rw [hsym]; exact (tendsto_phiSigma_shift_atTop (-μ) hσ).comp tendsto_neg_atBot_atTop

private lemma tendsto_phiSigma_mul_bd {μ σ C : ℝ} {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ C)
    {g : ℕ → ℝ} (hg : Tendsto (fun N ↦ phiSigma σ (g N - μ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ phiSigma σ (g N - μ) * f (g N)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (hf (g N)) (abs_nonneg _))
    (by simpa only [abs_zero, zero_mul] using hg.abs.mul_const C))

private lemma tendsto_indicator_Icc_atTop (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (Icc (-(N : ℝ)) N).indicator f x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge |x|
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  exact (indicator_of_mem (mem_Icc.mpr (abs_le.mp (hN₀.trans (Nat.cast_le.mpr hN)))) f).symm

/-- **Extended Stein's Lemma** (Lebesgue–Stieltjes Gaussian measure form, repaired `prop-extendedSL`
for arbitrary bounded-variation `d : ℝ → ℝ`). -/
theorem extended_stein_lemma_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {d : ℝ → ℝ}
    (hd : BoundedVariationOn d univ) :
    ∫ t, (t - μ) * d t ∂(gaussianReal μ (sigmaSq σ)) =
      σ ^ 2 * stieltjesPenalty (fun t ↦ phiSigma σ (t - μ)) d := by
  let φ : ℝ → ℝ := fun t ↦ phiSigma σ (t - μ)
  have hφ := phiSigma_boundedVariationOn μ hσ
  have hφ_cont : Continuous φ := (continuous_phiSigma σ).comp (continuous_id.sub continuous_const)
  have hφ_deriv : ∀ t, deriv φ t = -(t - μ) / σ ^ 2 * φ t :=
    fun t ↦ (hasDerivAt_phiSigma_shift μ t).deriv
  have hφ_int : Integrable (deriv φ) volume := integrable_deriv_phiSigma_shift μ hσ
  have hφ_ac : ∀ a c, AbsolutelyContinuousOnInterval φ a c := fun _ _ ↦ by
    have hcd : ContDiff ℝ 1 φ := by
      rw [show φ = fun t ↦ (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) from
        funext fun t ↦ phiSigma_eq σ (t - μ)]
      exact contDiff_const.mul
        (ContDiff.exp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const _))
    exact hcd.contDiffOn.absolutelyContinuousOnInterval
  have hφ_vm := vectorMeasure_eq_withDensityᵥ_deriv_of_absCont hφ_ac hφ hφ_int
  have hφ_bd : ∀ t, |φ t| ≤ (√(2 * π * σ ^ 2))⁻¹ := fun t ↦ by
    rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hσ _
  obtain ⟨Cd, hCd⟩ := rightLim_abs_bound hd
  obtain ⟨CdL, hCdL⟩ := leftLim_abs_bound hd
  have hibp (N : ℕ) :
      ∫ᵛ x in Icc (-(N : ℝ)) N, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hd.vectorMeasure] =
        φ N * d.rightLim N - φ (-N) * d.leftLim (-N) -
          ∫ x in Icc (-(N : ℝ)) N, d.rightLim x * deriv φ x := by
    have h := hφ.setIntegral_Icc_leftLim_vectorMeasure_eq_sub hd
      (B := ContinuousLinearMap.mul ℝ ℝ) (a := -(N : ℝ)) (b := (N : ℝ)) (by linarith)
    rw [show φ.leftLim = φ from funext fun x ↦ hφ_cont.continuousAt.continuousWithinAt.leftLim_eq,
      hφ_cont.continuousAt.continuousWithinAt.rightLim_eq] at h
    have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by ext; simp
    have hint_eq : ∫ᵛ x in Icc (-(N : ℝ)) N, d.rightLim x
          ∂[ContinuousLinearMap.mul ℝ ℝ; hφ.vectorMeasure] =
        ∫ x in Icc (-(N : ℝ)) N, d.rightLim x * deriv φ x := by
      rw [hφ_vm, ← VectorMeasure.integral_indicator measurableSet_Icc,
        VectorMeasure.integral_mul_withDensityᵥ hφ_int,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Icc (-(N : ℝ)) N <;> simp [hx])
    simpa only [ContinuousLinearMap.mul_apply', hflip, hint_eq] using h
  have hlhs_tend : Tendsto (fun N : ℕ ↦
      ∫ᵛ x in Icc (-(N : ℝ)) N, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hd.vectorMeasure])
      atTop (𝓝 (stieltjesPenalty φ d)) := by
    rw [stieltjesPenalty_of_boundedVariationOn φ hd]
    simp_rw [← VectorMeasure.integral_indicator measurableSet_Icc]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (√(2 * π * σ ^ 2))⁻¹)
      (fun N ↦ (hφ_cont.aestronglyMeasurable.indicator measurableSet_Icc).mono_measure le_rfl)
      (integrable_const _) (fun N ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ tendsto_indicator_Icc_atTop φ x)
    rw [Real.norm_eq_abs, indicator_apply]; split_ifs <;>
      first | exact hφ_bd x | (rw [abs_zero]; positivity)
  have hrhs_tend : Tendsto (fun N : ℕ ↦ φ N * d.rightLim N - φ (-N) * d.leftLim (-N) -
      ∫ x in Icc (-(N : ℝ)) N, d.rightLim x * deriv φ x)
      atTop (𝓝 (0 - 0 - ∫ x, d.rightLim x * deriv φ x)) := by
    have hint_tend : Tendsto (fun N : ℕ ↦ ∫ x in Icc (-(N : ℝ)) N, d.rightLim x * deriv φ x)
        atTop (𝓝 (∫ x, d.rightLim x * deriv φ x)) := by
      simp_rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ Cd * |deriv φ x|)
        (fun N ↦ ((hd.rightLim.measurable.aestronglyMeasurable.mul
          hφ_int.aestronglyMeasurable).indicator measurableSet_Icc))
        (hφ_int.abs.const_mul Cd) (fun N ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ tendsto_indicator_Icc_atTop (fun y ↦ d.rightLim y * deriv φ y) x)
      rw [Real.norm_eq_abs, indicator_apply]; split_ifs
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCd x) (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg ((abs_nonneg _).trans (hCd x)) (abs_nonneg _)
    exact ((tendsto_phiSigma_mul_bd hCd
        ((tendsto_phiSigma_shift_atTop μ hσ).comp tendsto_natCast_atTop_atTop)).sub
      (tendsto_phiSigma_mul_bd hCdL ((tendsto_phiSigma_shift_atBot μ hσ).comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))).sub hint_tend
  have hid_pen : stieltjesPenalty φ d = -∫ x, d.rightLim x * deriv φ x := by
    linarith [tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun N ↦ (hibp N).symm)]
  have hae_rL : d.rightLim =ᵐ[volume] d :=
    (measure_eq_zero_iff_ae_notMem.mp (hd.countable_not_continuousAt.measure_zero _)).mono
      fun _ hx ↦ (not_not.mp hx).continuousWithinAt.rightLim_eq
  rw [integral_gaussianReal_eq_integral_smul (sigmaSq_ne_zero_iff.mpr hσ.ne'), hid_pen,
    ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (hae_rL.mono fun t ht ↦ ?_)
  dsimp only; rw [smul_eq_mul, ← phiSigma_shift_eq_gaussianPDFReal, hφ_deriv t, ht]
  have hσ0 : σ ≠ 0 := hσ.ne'; dsimp only [φ]; field_simp

/-- **Extended Stein's Lemma** for random variables `Z` with
`HasLaw Z (gaussianReal μ (sigmaSq σ)) P`. -/
theorem extended_stein_lemma_stieltjes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hlaw : HasLaw Z (gaussianReal μ (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d Set.univ) :
    ∫ ω, (Z ω - μ) * d (Z ω) ∂P = σ ^ 2 * stieltjesPenalty (fun t ↦ phiSigma σ (t - μ)) d :=
  (hlaw.integral_comp ((continuous_id.sub continuous_const).measurable.mul
    hd.measurable).aestronglyMeasurable).trans (extended_stein_lemma_gaussianReal μ hσ hd)

/-- Repaired `prop-extendedSL` (`g(Z)` rather than `g(Z - μ)`) when the derivative vector
measure `hd.vectorMeasure` has no singular continuous component. -/
theorem extended_stein_lemma_no_singular_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hlaw : HasLaw Z (gaussianReal μ (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) (hd_int : Integrable (deriv d) volume)
    {s_jump : VectorMeasure ℝ ℝ} (hJ : ∃ J : Set ℝ, J.Countable ∧ s_jump.variation Jᶜ = 0)
    (hdecomp : hd.vectorMeasure = volume.withDensityᵥ (deriv d) + s_jump) :
    (σ ^ 2)⁻¹ * ∫ ω, (Z ω - μ) * d (Z ω) ∂P =
      (∫ ω, deriv d (Z ω) ∂P) +
        ∑' t : ℝ, phiSigma σ (t - μ) * (Function.rightLim d t - Function.leftLim d t) := by
  have hpen := stieltjesPenalty_eq_deriv_add_jump_of_eq_measure (φ := fun t ↦ phiSigma σ (t - μ))
    hd hd_int hJ hdecomp ((continuous_phiSigma σ).comp (continuous_id.sub continuous_const))
    (fun t ↦ by rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hσ _)
  have hlaw_deriv : ∫ ω, deriv d (Z ω) ∂P = ∫ t, phiSigma σ (t - μ) * deriv d t := by
    have hac : gaussianReal μ (sigmaSq σ) ≪ volume := by
      rw [gaussianReal_of_var_ne_zero μ (sigmaSq_ne_zero_iff.mpr hσ.ne')]
      exact withDensity_absolutelyContinuous _ _
    rw [show (fun ω ↦ deriv d (Z ω)) = deriv d ∘ Z from rfl,
      hlaw.integral_comp (hd_int.aestronglyMeasurable.mono_ac hac),
      integral_gaussianReal_eq_integral_smul (sigmaSq_ne_zero_iff.mpr hσ.ne')]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul, phiSigma_shift_eq_gaussianPDFReal]
  rw [extended_stein_lemma_stieltjes hσ hlaw hd, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul, hpen, hlaw_deriv]

/-- Exact Stein representation of compound risk `seqRiskFixed P θ X d` for any
bounded-variation estimator `d`. -/
theorem biasedRisk_eq_stein_form {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : BoundedVariationOn d univ) :
    seqRiskFixed P θ X d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (X i ω - d (X i ω)) ^ 2 ∂P +
        2 * σ ^ 2 * stieltjesPenalty (mixtureDensity σ θ) d - σ ^ 2 := by
  obtain ⟨Cd, hCd⟩ := boundedVariationOn_abs_bound hd
  have hmem2 : ∀ i, MemLp (fun t : ℝ ↦ t) 2 (gaussianReal (θ i) (sigmaSq σ)) :=
    fun _ ↦ memLp_id_gaussianReal' 2 (by simp)
  have hint_sq_diff : ∀ i, Integrable (fun ω ↦ (θ i - d (X i ω)) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (f := fun t ↦ (θ i - d t) ^ 2) <|
      (integrable_const ((|θ i| + Cd) ^ 2)).mono'
        ((measurable_const.sub hd.measurable).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_sq]
          exact sq_le_sq' (by linarith [abs_le.mp (hCd t), neg_abs_le (θ i)])
            (by linarith [abs_le.mp (hCd t), le_abs_self (θ i)]))
  have hint_x_d : ∀ i, Integrable (fun ω ↦ (X i ω - d (X i ω)) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (f := fun t ↦ (t - d t) ^ 2) <| by
      simpa [abs_sq] using ((hmem2 i).sub
        (MemLp.of_bound hd.measurable.aestronglyMeasurable Cd (ae_of_all _ hCd))).integrable_sq
  have hint_lin : ∀ i, Integrable (fun ω ↦ (X i ω - θ i) * d (X i ω)) P := fun i ↦
    (hlaw i).integrable_comp (f := fun t ↦ (t - θ i) * d t) <|
      (((hmem2 i).integrable (by norm_num)).sub (integrable_const _)).abs.const_mul Cd |>.mono'
        (((continuous_id.sub continuous_const).measurable.mul hd.measurable).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hCd t) (abs_nonneg _))
  have hint_c1 : ∀ i, Integrable (fun ω ↦ X i ω - θ i) P := fun i ↦
    (hlaw i).integrable_comp (f := fun t ↦ t - θ i)
      (((hmem2 i).integrable (by norm_num)).sub (integrable_const _))
  have hint_c2 : ∀ i, Integrable (fun ω ↦ (X i ω - θ i) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (f := fun t ↦ (t - θ i) ^ 2)
      (((hmem2 i).sub (memLp_const _)).integrable_sq)
  have hterm : ∀ i : Fin n, ∫ ω, (θ i - d (X i ω)) ^ 2 ∂P =
      ∫ ω, (X i ω - d (X i ω)) ^ 2 ∂P +
        2 * σ ^ 2 * stieltjesPenalty (fun t ↦ phiSigma σ (t - θ i)) d - σ ^ 2 := fun i ↦ by
    have he1 : ∫ ω, X i ω - θ i ∂P = 0 := by
      rw [show (fun ω ↦ X i ω - θ i) = (fun t ↦ t - θ i) ∘ X i from rfl,
        (hlaw i).integral_comp (f := fun t ↦ t - θ i) (by fun_prop),
        integral_sub ((hmem2 i).integrable (by norm_num)) (integrable_const _),
        integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self]
    have he2 : ∫ ω, (X i ω - θ i) ^ 2 ∂P = σ ^ 2 := by
      rw [show (fun ω ↦ (X i ω - θ i) ^ 2) = (fun t ↦ (t - θ i) ^ 2) ∘ X i from rfl,
        (hlaw i).integral_comp (f := fun t ↦ (t - θ i) ^ 2) (by fun_prop)]
      simpa [coe_sigmaSq] using
        TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (θ i) (sigmaSq σ) 1
    have h12 : Integrable (fun ω ↦ (X i ω - d (X i ω)) ^ 2 +
        2 * ((X i ω - θ i) * d (X i ω))) P := (hint_x_d i).add ((hint_lin i).const_mul 2)
    have h123 : Integrable (fun ω ↦ (X i ω - d (X i ω)) ^ 2 +
        2 * ((X i ω - θ i) * d (X i ω)) - (X i ω - θ i) ^ 2) P := h12.sub (hint_c2 i)
    have hpt : (fun ω ↦ (θ i - d (X i ω)) ^ 2) =
        fun ω ↦ ((X i ω - d (X i ω)) ^ 2 + 2 * ((X i ω - θ i) * d (X i ω)) -
          (X i ω - θ i) ^ 2) - 2 * θ i * (X i ω - θ i) := funext fun ω ↦ by ring
    rw [hpt, integral_sub h123 ((hint_c1 i).const_mul (2 * θ i)),
      integral_sub h12 (hint_c2 i), integral_add (hint_x_d i) ((hint_lin i).const_mul 2),
      integral_const_mul, integral_const_mul, he1, he2,
      extended_stein_lemma_stieltjes hσ (hlaw i) hd]; ring
  have hpen_mix : stieltjesPenalty (mixtureDensity σ θ) d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, stieltjesPenalty (fun t ↦ phiSigma σ (t - θ i)) d := by
    rw [stieltjesPenalty_of_boundedVariationOn _ hd,
      show mixtureDensity σ θ = fun t ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, phiSigma σ (t - θ i) from
        funext fun t ↦ by rw [mixtureDensity_apply, smul_eq_mul],
      VectorMeasure.integral_fun_smul, smul_eq_mul,
      VectorMeasure.integral_finsetSum Finset.univ (f := fun i t ↦ phiSigma σ (t - θ i))
        (fun i _ ↦ integrable_vectorMeasure_of_bound hd
          ((continuous_phiSigma σ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          (fun t ↦ by rw [abs_of_nonneg (phiSigma_nonneg _ _)]; exact phiSigma_le_inv_sqrt hσ _))]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (stieltjesPenalty_of_boundedVariationOn _ hd).symm
  rw [seqRiskFixed_def]; simp_rw [oracleLoss_apply]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint_sq_diff i)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hpen_mix]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

end ExtendedStein

/-! ### 3. Piecewise-Constant Reduction (`thrm-pwc-implementation`) -/

section PwcImplementation

/-- Basis step indicator at knot `t k`: `(t k, ∞)` when `t k < x ⟨k.1 + 1, _⟩` and `[t k, ∞)`
otherwise, ensuring exact interpolation at every sample coordinate `x j`. -/
def pwcStepBasis {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (u : ℝ) : ℝ :=
  if t k < x ⟨k.1 + 1, by omega⟩ then Set.indicator (Ioi (t k)) (fun _ ↦ 1) u
  else Set.indicator (Ici (t k)) (fun _ ↦ 1) u

lemma pwcStepBasis_def {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (k : Fin (n - 1)) (u : ℝ) :
    pwcStepBasis x t k u = if t k < x ⟨k.1 + 1, by omega⟩ then
      Set.indicator (Ioi (t k)) (fun _ ↦ 1) u else Set.indicator (Ici (t k)) (fun _ ↦ 1) u := rfl

@[simp, grind =]
theorem pwcStepBasis_apply {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (k : Fin (n - 1))
    (u : ℝ) : pwcStepBasis x t k u = if t k < x ⟨k.1 + 1, by omega⟩ then
      Set.indicator (Ioi (t k)) (fun _ ↦ 1) u else Set.indicator (Ici (t k)) (fun _ ↦ 1) u := rfl

/-- Piecewise-constant function with knots `t` and nodal values `d_vec` at sorted `x`. -/
def pwcFromVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d_vec : Fin n → ℝ) (u : ℝ) : ℝ :=
  d_vec ⟨0, hn⟩ + ∑ k : Fin (n - 1),
    (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * pwcStepBasis x t k u

lemma pwcFromVec_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d_vec : Fin n → ℝ) (u : ℝ) : pwcFromVec hn x t d_vec u = d_vec ⟨0, hn⟩ + ∑ k : Fin (n - 1),
      (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * pwcStepBasis x t k u := rfl

@[simp, grind =]
theorem pwcFromVec_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d_vec : Fin n → ℝ) (u : ℝ) : pwcFromVec hn x t d_vec u = d_vec ⟨0, hn⟩ + ∑ k : Fin (n - 1),
      (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * pwcStepBasis x t k u := rfl

/-- Piecewise-constant approximant of `d : ℝ → ℝ` at sorted sample points `x` and knots `t`. -/
def pwcApproximant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d : ℝ → ℝ) (u : ℝ) : ℝ := pwcFromVec hn x t (d ∘ x) u

lemma pwcApproximant_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d : ℝ → ℝ) : pwcApproximant hn x t d = pwcFromVec hn x t (d ∘ x) := rfl

@[simp, grind =]
theorem pwcApproximant_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d : ℝ → ℝ) (u : ℝ) : pwcApproximant hn x t d u = pwcFromVec hn x t (d ∘ x) u := rfl

private lemma pwcStepBasis_monotone {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : Monotone (pwcStepBasis x t k) := fun _ _ _ ↦ by
  rw [pwcStepBasis_apply, pwcStepBasis_apply]
  split_ifs <;> simp only [indicator_apply, mem_Ioi, mem_Ici] <;> split_ifs <;> linarith

private lemma pwcStepBasis_zero_or_one {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) (u : ℝ) : pwcStepBasis x t k u = 0 ∨ pwcStepBasis x t k u = 1 := by
  rw [pwcStepBasis_apply]; split_ifs <;> simp only [indicator_apply] <;> split_ifs <;> simp

private lemma pwcStepBasis_antitone_idx {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (u : ℝ) {k₁ k₂ : Fin (n - 1)} (hk : k₁ ≤ k₂) :
    pwcStepBasis x t k₂ u ≤ pwcStepBasis x t k₁ u := by
  rcases eq_or_lt_of_le hk with rfl | hlt; · exact le_rfl
  rcases pwcStepBasis_zero_or_one x t k₂ u with h0 | h1
  · rw [h0]; rcases pwcStepBasis_zero_or_one x t k₁ u with h | h <;> linarith
  · have hsucc_le : x ⟨k₁.1 + 1, by omega⟩ ≤ x ⟨k₂.1, by omega⟩ := hx (Fin.mk_le_mk.mpr hlt)
    have htk₂_le : t k₂ ≤ u := by
      rw [pwcStepBasis_apply] at h1; by_contra hlt'; rw [not_le] at hlt'
      split_ifs at h1 <;> simp [not_lt.mpr hlt'.le, not_le.mpr hlt'] at h1
    have h1' : pwcStepBasis x t k₁ u = 1 := by
      rw [pwcStepBasis_apply]; split_ifs with hlt1
      · exact indicator_of_mem (hlt1.trans_le (hsucc_le.trans ((ht k₂).1.trans htk₂_le))) _
      · exact indicator_of_mem ((ht k₁).2.trans (hsucc_le.trans ((ht k₂).1.trans htk₂_le))) _
    rw [h1, h1']

private lemma sum_fin_prefix_sub {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (m : ℕ) (hm : m ≤ n - 1) :
    v ⟨0, hn⟩ + ∑ k : Fin (n - 1),
        (if k.1 < m then v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ else 0) =
      v ⟨m, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmk : m < n - 1 := by omega
    have hstep : ∀ k : Fin (n - 1),
        (if k.1 < m + 1 then v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ else 0) =
          (if k.1 < m then v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩ else 0) +
            (if k = ⟨m, hmk⟩ then v ⟨m + 1, by omega⟩ - v ⟨m, by omega⟩ else 0) := fun k ↦ by
      by_cases h1 : k.1 < m <;> by_cases h2 : k = ⟨m, hmk⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · simp [h1, Nat.lt_succ_of_lt h1, h2]
      · subst h2; simp
      · have hne : k.1 ≠ m := fun h ↦ h2 (Fin.ext h)
        simp [h1, h2, show ¬ k.1 < m + 1 by omega]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [ih (by omega)]

private noncomputable def pwcIdx {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (u : ℝ) : Fin n :=
  ⟨(let _ := Classical.propDecidable; Finset.univ.filter fun k : Fin (n - 1) ↦
      pwcStepBasis x t k u = 1).card,
    Nat.lt_of_le_of_lt ((Finset.card_filter_le (Finset.univ : Finset (Fin (n - 1))) _).trans
      (by simp)) (Nat.sub_lt hn one_pos)⟩

private lemma pwcIdx_val {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (u : ℝ)
    [inst : DecidablePred fun k : Fin (n - 1) ↦ pwcStepBasis x t k u = 1] :
    (pwcIdx hn x t u).1 =
      (Finset.univ.filter fun k : Fin (n - 1) ↦ pwcStepBasis x t k u = 1).card := by
  dsimp [pwcIdx]; congr 1
  exact @Finset.filter_congr_decidable _ Finset.univ _ (fun _ ↦ Classical.propDecidable _) inst

private lemma pwcIdx_monotone {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) :
    Monotone (pwcIdx hn x t) := fun u v huv ↦ by
  classical
  rw [Fin.le_def, pwcIdx_val, pwcIdx_val]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ k, ?_⟩
  have hle := pwcStepBasis_monotone x t k huv
  exact (pwcStepBasis_zero_or_one x t k v).resolve_left fun h0 ↦ by linarith [hk.2, hle, h0]

private lemma pwcFromVec_eq_apply_pwcIdx {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (d_vec : Fin n → ℝ) (u : ℝ) : pwcFromVec hn x t d_vec u = d_vec (pwcIdx hn x t u) := by
  classical
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦ pwcStepBasis x t k u = 1
  have hidx_val : (pwcIdx hn x t u).1 = S.card := pwcIdx_val hn x t u
  have hstep : ∀ k : Fin (n - 1), pwcStepBasis x t k u = if k.1 < S.card then 1 else 0 := fun k ↦ by
    by_cases hkS : k ∈ S
    · have hsub : (Finset.Iic k : Finset (Fin (n - 1))) ⊆ S := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (pwcStepBasis_zero_or_one x t j u).resolve_left fun h0 ↦ by
            linarith [pwcStepBasis_antitone_idx hx ht u (Finset.mem_Iic.mp hj),
              (Finset.mem_filter.mp hkS).2]⟩
      have hcard : k.1 + 1 ≤ S.card := by simpa [Fin.card_Iic] using Finset.card_le_card hsub
      rw [(Finset.mem_filter.mp hkS).2, ite_eq_left_iff.mpr fun h ↦ by omega]
    · have h0 := (pwcStepBasis_zero_or_one x t k u).resolve_right fun h1 ↦
        hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
      have hsub : S ⊆ Finset.Iio k := fun j hj ↦ Finset.mem_Iio.mpr <| by_contra fun hkj ↦ by
        linarith [pwcStepBasis_antitone_idx hx ht u (not_lt.mp hkj), (Finset.mem_filter.mp hj).2]
      have hcard : S.card ≤ k.1 := by simpa [Fin.card_Iio] using Finset.card_le_card hsub
      rw [h0, ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [pwcFromVec_apply]; simp_rw [hstep, mul_ite, mul_one, mul_zero]
  have hsum := sum_fin_prefix_sub hn d_vec S.card (by simpa using Finset.card_le_univ S)
  rwa [show (⟨S.card, by omega⟩ : Fin n) = pwcIdx hn x t u from Fin.ext hidx_val.symm] at hsum

/-- On any interval `[x ⟨k.1, _⟩, x ⟨k.1 + 1, _⟩]` for monotone `x`, `kdeEst h x` attains a
minimum. -/
theorem pwc_knot_minimizer {n : ℕ} (h : ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    (k : Fin (n - 1)) :
    ∃ t₀ ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩),
      IsMinOn (kdeEst h x) (Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)) t₀ :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hx (Fin.mk_le_mk.mpr (Nat.le_succ k.1))))
    (continuous_kdeEst h x).continuousOn

/-- Lower bound for `stieltjesPenalty` of a nonnegative integrable test function against a
monotone function in terms of the consecutive-interval minima. -/
theorem stieltjesPenalty_ge_sum_Ioc {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    {d : ℝ → ℝ} (hd_mono : Monotone d) (hd : BoundedVariationOn d univ)
    {φ : ℝ → ℝ} (hφ_nn : ∀ u, 0 ≤ φ u) (hφ_int : hd.vectorMeasure.Integrable φ)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), ∀ u ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩), φ (t k) ≤ φ u) :
    ∑ k : Fin (n - 1), φ (t k) * (d (x ⟨k.1 + 1, by omega⟩) - d (x ⟨k.1, by omega⟩)) ≤
      stieltjesPenalty φ d := by
  classical
  have := isFiniteMeasure_stieltjesRightLim hd_mono hd
  let ν : Measure ℝ := (stieltjesRightLim hd_mono hd).measure
  have hφ_intν : Integrable φ ν := by
    rwa [VectorMeasure.Integrable, ← vectorMeasure_eq_toSignedMeasure_of_monotone hd_mono hd,
      Measure.variation_toSignedMeasure] at hφ_int
  have hpen : stieltjesPenalty φ d = ∫ u, φ u ∂ν := by
    rw [stieltjesPenalty_of_boundedVariationOn φ hd,
      ← vectorMeasure_eq_toSignedMeasure_of_monotone hd_mono hd,
      VectorMeasure.integral_mul_toSignedMeasure]
  let a (k : Fin (n - 1)) := x ⟨k.1, by omega⟩
  let b (k : Fin (n - 1)) := x ⟨k.1 + 1, by omega⟩
  let K : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦ a k < b k
  let V : Finset ℝ := Finset.univ.image x
  have hK_ord : ∀ {k₁ k₂ : Fin (n - 1)}, k₁ < k₂ → b k₁ ≤ a k₂ :=
    fun h12 ↦ hx (Fin.mk_le_mk.mpr h12)
  have hK_eq : ∑ k : Fin (n - 1), φ (t k) * (d (b k) - d (a k)) =
      ∑ k ∈ K, φ (t k) * (d (b k) - d (a k)) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      have hle : a k ≤ b k := hx (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
      have hnot : ¬ a k < b k := fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
      rw [le_antisymm hle (le_of_not_gt hnot), sub_self, mul_zero]).symm
  have hK_disj : Set.Pairwise (K : Set (Fin (n - 1))) (Disjoint on fun k ↦ Ioo (a k) (b k)) :=
    fun k₁ _ k₂ _ hne ↦ disjoint_left.mpr fun _ hu1 hu2 ↦ by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · linarith [hu1.2, hu2.1, hK_ord h12]
      · linarith [hu2.2, hu1.1, hK_ord h21]
  have hVK_disj : Disjoint (⋃ u ∈ V, ({u} : Set ℝ)) (⋃ k ∈ K, Ioo (a k) (b k)) := by
    rw [disjoint_left]; intro u huV huK
    simp only [mem_iUnion, mem_singleton_iff, exists_prop] at huV huK
    obtain ⟨_, hv, rfl⟩ := huV; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k, _, hmem⟩ := huK
    rcases le_or_gt i.1 k.1 with hik | hki
    · exact absurd (hx (Fin.mk_le_mk.mpr hik)) (not_le.mpr hmem.1)
    · exact absurd (hx (Fin.mk_le_mk.mpr hki)) (not_le.mpr hmem.2)
  have hS_le : (∑ u ∈ V, ∫ y in ({u} : Set ℝ), φ y ∂ν) +
      (∑ k ∈ K, ∫ y in Ioo (a k) (b k), φ y ∂ν) ≤ stieltjesPenalty φ d := by
    have hV := integral_biUnion_finset V (fun _ _ ↦ measurableSet_singleton _)
      (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv) (fun _ _ ↦ hφ_intν.integrableOn) (f := φ)
    have hK := integral_biUnion_finset K (fun _ _ ↦ measurableSet_Ioo) hK_disj
      (fun _ _ ↦ hφ_intν.integrableOn) (s := fun k ↦ Ioo (a k) (b k)) (f := φ)
    have hU := setIntegral_le_integral hφ_intν (ae_of_all _ hφ_nn)
      (s := (⋃ u ∈ V, ({u} : Set ℝ)) ∪ (⋃ k ∈ K, Ioo (a k) (b k)))
    rwa [setIntegral_union hVK_disj (Finset.measurableSet_biUnion K fun _ _ ↦ measurableSet_Ioo)
      hφ_intν.integrableOn hφ_intν.integrableOn, hV, hK, ← hpen] at hU
  have hν_sing (u : ℝ) : ∫ y in ({u} : Set ℝ), φ y ∂ν = φ u * (d.rightLim u - d.leftLim u) := by
    rw [integral_singleton, smul_eq_mul, mul_comm]; congr 1
    rw [← Measure.toSignedMeasure_apply_measurable (measurableSet_singleton u),
      vectorMeasure_eq_toSignedMeasure_of_monotone hd_mono hd, hd.vectorMeasure_singleton]
  have hν_Ioo (k : Fin (n - 1)) (hk : k ∈ K) :
      φ (t k) * (d.leftLim (b k) - d.rightLim (a k)) ≤ ∫ y in Ioo (a k) (b k), φ y ∂ν := by
    have hmeas : ν.real (Ioo (a k) (b k)) = d.leftLim (b k) - d.rightLim (a k) := by
      rw [← Measure.toSignedMeasure_apply_measurable measurableSet_Ioo,
        vectorMeasure_eq_toSignedMeasure_of_monotone hd_mono hd,
        hd.vectorMeasure_Ioo (Finset.mem_filter.mp hk).2]
    rw [← show ∫ _ in Ioo (a k) (b k), φ (t k) ∂ν =
        φ (t k) * (d.leftLim (b k) - d.rightLim (a k)) by
      rw [setIntegral_const, smul_eq_mul, hmeas, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hφ_intν.integrableOn
      measurableSet_Ioo fun y hy ↦ ht k y ⟨hy.1.le, hy.2.le⟩
  let r : ℝ → ℝ := fun u ↦ d.rightLim u - d u
  let l : ℝ → ℝ := fun u ↦ d u - d.leftLim u
  have hr_nn : ∀ u, 0 ≤ r u := fun u ↦ have := nhdsGT_neBot_real u
    sub_nonneg.mpr (ge_of_tendsto (hd.tendsto_rightLim u)
      (Eventually.mono self_mem_nhdsWithin fun _ hy ↦ hd_mono hy.le))
  have hl_nn : ∀ u, 0 ≤ l u := fun u ↦ have := nhdsLT_neBot_real u
    sub_nonneg.mpr (le_of_tendsto (hd.tendsto_leftLim u)
      (Eventually.mono self_mem_nhdsWithin fun _ hy ↦ hd_mono hy.le))
  have hV_split : ∑ u ∈ V, ∫ y in ({u} : Set ℝ), φ y ∂ν =
      (∑ u ∈ V, φ u * r u) + (∑ u ∈ V, φ u * l u) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hν_sing u]; dsimp [r, l]; ring
  have hV_side : ∀ (g : Fin (n - 1) → ℝ), Set.InjOn g K → (∀ k, g k ∈ V) →
      ∀ {w : ℝ → ℝ}, (∀ u, 0 ≤ w u) → ∑ k ∈ K, φ (g k) * w (g k) ≤ ∑ u ∈ V, φ u * w u :=
    fun g hg_inj hg_mem {w} hw ↦ by
      rw [← Finset.sum_image (f := fun u ↦ φ u * w u) hg_inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact hg_mem k)
        fun u _ _ ↦ mul_nonneg (hφ_nn u) (hw u)
  have hV_r := hV_side a (fun k₁ hk₁ k₂ hk₂ heq ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · linarith [(Finset.mem_filter.mp hk₁).2, hK_ord h12, show a k₁ = a k₂ from heq]
    · linarith [(Finset.mem_filter.mp hk₂).2, hK_ord h21, show a k₁ = a k₂ from heq])
    (fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hr_nn
  have hV_l := hV_side b (fun k₁ hk₁ k₂ hk₂ heq ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · linarith [(Finset.mem_filter.mp hk₂).2, hK_ord h12, show b k₁ = b k₂ from heq]
    · linarith [(Finset.mem_filter.mp hk₁).2, hK_ord h21, show b k₁ = b k₂ from heq])
    (fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hl_nn
  have hK_comb : ∑ k ∈ K, φ (t k) * (d (b k) - d (a k)) ≤
      (∑ k ∈ K, φ (a k) * r (a k)) + (∑ k ∈ K, φ (b k) * l (b k)) +
        ∑ k ∈ K, ∫ y in Ioo (a k) (b k), φ y ∂ν := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hle : a k ≤ b k := (Finset.mem_filter.mp hk).2.le
    have h1 := mul_le_mul_of_nonneg_right (ht k _ (left_mem_Icc.mpr hle)) (hr_nn (a k))
    have h2 := mul_le_mul_of_nonneg_right (ht k _ (right_mem_Icc.mpr hle)) (hl_nn (b k))
    linarith [hν_Ioo k hk, show φ (t k) * (d (b k) - d (a k)) = φ (t k) * r (a k) +
      φ (t k) * l (b k) + φ (t k) * (d.leftLim (b k) - d.rightLim (a k)) from by
      dsimp [r, l]; ring]
  simpa only [a, b, ← hK_eq] using show ∑ k ∈ K, φ (t k) * (d (b k) - d (a k)) ≤
    stieltjesPenalty φ d by linarith

private lemma pwcFromVec_apply_sample_of_monotone {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Monotone x) {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    {d_vec : Fin n → ℝ} (hd : ∀ k : Fin (n - 1),
      x ⟨k.1, by omega⟩ = x ⟨k.1 + 1, by omega⟩ → d_vec ⟨k.1, by omega⟩ = d_vec ⟨k.1 + 1, by omega⟩)
    (i : Fin n) : pwcFromVec hn x t d_vec (x i) = d_vec i := by
  rw [pwcFromVec_apply]
  have hterm : ∀ k : Fin (n - 1),
      (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * pwcStepBasis x t k (x i) =
        if k.1 < i.1 then d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩ else 0 := fun k ↦ by
    rcases (hx (Fin.mk_le_mk.mpr (Nat.le_succ k.1))).eq_or_lt with heq | hlt_k
    · simp [hd k heq]
    · by_cases hki : k.1 < i.1
      · have hle : x ⟨k.1 + 1, by omega⟩ ≤ x i := hx (Fin.mk_le_mk.mpr hki)
        have hb : pwcStepBasis x t k (x i) = 1 := by
          rw [pwcStepBasis_apply]; split_ifs with htk
          · exact indicator_of_mem (htk.trans_le hle) _
          · exact indicator_of_mem ((ht k).2.trans hle) _
        rw [hb, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd hki h]
      · have hle : x i ≤ x ⟨k.1, by omega⟩ := hx (Fin.mk_le_mk.mpr (not_lt.mp hki))
        have hb : pwcStepBasis x t k (x i) = 0 := by
          rw [pwcStepBasis_apply]; split_ifs with htk
          · exact indicator_of_notMem (not_lt.mpr (hle.trans (ht k).1)) _
          · exact indicator_of_notMem (not_le.mpr ((hle.trans_lt hlt_k).trans_eq
              (le_antisymm (ht k).2 (le_of_not_gt htk)).symm)) _
        rw [hb, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hki]
  simp_rw [hterm]
  exact sum_fin_prefix_sub hn d_vec i.1 (Nat.le_sub_one_of_lt i.isLt)

/-- Exact interpolation `pwcFromVec hn x t d_vec (x i) = d_vec i` when `x` is strictly
increasing and knots lie in `[x k, x (k+1)]`. -/
theorem pwcFromVec_apply_sample {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (d_vec : Fin n → ℝ) (i : Fin n) : pwcFromVec hn x t d_vec (x i) = d_vec i :=
  pwcFromVec_apply_sample_of_monotone hn hx.monotone ht
    (fun k heq ↦ absurd heq (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))).ne) i

/-- Exact interpolation `pwcApproximant hn x t d (x i) = d (x i)` for any monotone `x` (even
with ties) and knots in `[x k, x (k+1)]`. -/
theorem pwcApproximant_apply_sample {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (d : ℝ → ℝ) (i : Fin n) : pwcApproximant hn x t d (x i) = d (x i) :=
  pwcFromVec_apply_sample_of_monotone hn hx ht (fun _ heq ↦ by simp [Function.comp_apply, heq]) i

/-- Monotonicity of `pwcFromVec` when `d_vec` is monotone. -/
theorem monotone_pwcFromVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    {d_vec : Fin n → ℝ} (hd : Monotone d_vec) : Monotone (pwcFromVec hn x t d_vec) := by
  intro _ _ huv; rw [pwcFromVec_apply, pwcFromVec_apply]; gcongr with k
  · exact sub_nonneg.mpr (hd (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
  · exact pwcStepBasis_monotone x t k huv

/-- Every value of `pwcFromVec hn x t d_vec` belongs to `Set.range d_vec`. -/
theorem pwcFromVec_mem_range {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (d_vec : Fin n → ℝ) (u : ℝ) : pwcFromVec hn x t d_vec u ∈ Set.range d_vec :=
  ⟨pwcIdx hn x t u, (pwcFromVec_eq_apply_pwcIdx hn hx ht d_vec u).symm⟩

/-- Membership of `pwcFromVec` in `classD0 hn b x` whenever `d_vec` is monotone and valued in
`[sampleMin hn x - b, sampleMax hn x + b]`. -/
theorem pwcFromVec_mem_classD0 {n : ℕ} (hn : 0 < n) (b : ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    {d_vec : Fin n → ℝ} (hd_mono : Monotone d_vec)
    (hd_bd : ∀ i : Fin n, d_vec i ∈ Icc (sampleMin hn x - b) (sampleMax hn x + b)) :
    pwcFromVec hn x t d_vec ∈ classD0 hn b x := by
  rw [mem_classD0_iff]; refine ⟨fun u ↦ ?_, monotone_pwcFromVec hn x t hd_mono⟩
  obtain ⟨i, hi⟩ := pwcFromVec_mem_range hn hx ht d_vec u; exact hi ▸ hd_bd i

/-- Membership of `pwcApproximant hn x t g` in `classD0 hn b x` for any `g ∈ classD0 hn b x`. -/
theorem pwcApproximant_mem_classD0 {n : ℕ} (hn : 0 < n) (b : ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    {g : ℝ → ℝ} (hg : g ∈ classD0 hn b x) : pwcApproximant hn x t g ∈ classD0 hn b x :=
  pwcFromVec_mem_classD0 hn b hx ht ((mem_classD0_iff.mp hg).2.comp hx)
    fun i ↦ (mem_classD0_iff.mp hg).1 (x i)

/-- Membership of `pwcApproximant hn x t g` in `classC0 hn b x` for any `g ∈ classC0 hn b x`. -/
theorem pwcApproximant_mem_classC0 {n : ℕ} (hn : 0 < n) (b : ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    {g : ℝ → ℝ} (hg : g ∈ classC0 hn b x) : pwcApproximant hn x t g ∈ classC0 hn b x := by
  rw [mem_classC0_iff] at hg ⊢; refine ⟨fun u ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := pwcFromVec_mem_range hn hx ht (g ∘ x) u
    rw [pwcApproximant_apply, ← hi]; exact hg.1 (x i)
  · rw [show pwcApproximant hn x t g = fun u ↦ g (x (pwcIdx hn x t u)) from
      funext fun u ↦ pwcFromVec_eq_apply_pwcIdx hn hx ht (g ∘ x) u]
    exact (eVariationOn.comp_le_of_monotoneOn g (fun u ↦ x (pwcIdx hn x t u))
      ((hx.comp (pwcIdx_monotone hn x t)).monotoneOn univ) (mapsTo_univ _ _)).trans hg.2

private lemma pwcStepBasis_eq_ite {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    pwcStepBasis x t k =
      if t k < x ⟨k.1 + 1, by omega⟩ then Set.indicator (Ioi (t k)) (fun _ ↦ 1)
      else Set.indicator (Ici (t k)) (fun _ ↦ 1) :=
  funext fun u ↦ by rw [pwcStepBasis_apply]; split_ifs <;> rfl

private lemma boundedVariationOn_pwcStepBasis {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : BoundedVariationOn (pwcStepBasis x t k) univ := by
  rw [pwcStepBasis_eq_ite]; split_ifs
  · exact boundedVariationOn_indicator_halfline fun _ _ h ha ↦ ha.trans_le h
  · exact boundedVariationOn_indicator_halfline fun _ _ h ha ↦ ha.trans h

private lemma vectorMeasure_pwcStepBasis {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) :
    (boundedVariationOn_pwcStepBasis x t k).vectorMeasure = VectorMeasure.dirac (t k) (1 : ℝ) := by
  by_cases hlt : t k < x ⟨k.1 + 1, by omega⟩
  · have hstep : pwcStepBasis x t k = Set.indicator (Ioi (t k)) (fun _ ↦ 1) := by
      rw [pwcStepBasis_eq_ite]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    exact (vectorMeasure_congr hstep _ _).trans (vectorMeasure_indicator_halfline
      (fun _ h ↦ h) (fun _ h ↦ not_lt.mpr h.le)
      (boundedVariationOn_indicator_halfline (s := Ioi (t k)) fun _ _ h ha ↦ ha.trans_le h))
  · have hstep : pwcStepBasis x t k = Set.indicator (Ici (t k)) (fun _ ↦ 1) := by
      rw [pwcStepBasis_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    exact (vectorMeasure_congr hstep _ _).trans (vectorMeasure_indicator_halfline
      (fun _ h ↦ h.le) (fun _ h ↦ not_le.mpr h)
      (boundedVariationOn_indicator_halfline (s := Ici (t k)) fun _ _ h ha ↦ ha.trans h))

private lemma integrable_dirac_vm (φ : ℝ → ℝ) (t₀ : ℝ) :
    (VectorMeasure.dirac t₀ (1 : ℝ)).Integrable φ := by
  rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac]
  exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.coe_ne_top

private lemma pwcFromVec_bv_vm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d_vec : Fin n → ℝ) :
    ∃ hbv : BoundedVariationOn (pwcFromVec hn x t d_vec) univ,
      hbv.vectorMeasure = ∑ k : Fin (n - 1),
        (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) •
          VectorMeasure.dirac (t k) (1 : ℝ) := by
  let c : Fin (n - 1) → ℝ := fun k ↦ d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩
  have hsum : ∀ s : Finset (Fin (n - 1)),
      ∃ hbv : BoundedVariationOn (fun u ↦ ∑ k ∈ s, c k * pwcStepBasis x t k u) univ,
        hbv.vectorMeasure = ∑ k ∈ s, c k • VectorMeasure.dirac (t k) (1 : ℝ) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun u ↦ ∑ k ∈ (∅ : Finset (Fin (n - 1))), c k * pwcStepBasis x t k u) =
          fun _ ↦ 0 := funext fun _ ↦ Finset.sum_empty
      exact ⟨h0.symm ▸ boundedVariationOn_const 0, (vectorMeasure_congr h0 _
        (boundedVariationOn_const 0)).trans (by rw [vectorMeasure_const, Finset.sum_empty])⟩
    | insert a s ha ih =>
      obtain ⟨hbv_s, hvm_s⟩ := ih
      have hbv_a := boundedVariationOn_const_smul (c a) (boundedVariationOn_pwcStepBasis x t a)
      have hfun : (fun u ↦ ∑ k ∈ insert a s, c k * pwcStepBasis x t k u) =
          (c a • pwcStepBasis x t a) + fun u ↦ ∑ k ∈ s, c k * pwcStepBasis x t k u := by
        ext u; simp [Finset.sum_insert ha]
      refine ⟨hfun.symm ▸ hbv_a.add hbv_s, ?_⟩
      rw [vectorMeasure_congr hfun _ (hbv_a.add hbv_s), vectorMeasure_add hbv_a hbv_s,
        vectorMeasure_smul (c a) (boundedVariationOn_pwcStepBasis x t a),
        vectorMeasure_pwcStepBasis, hvm_s, Finset.sum_insert ha]
  obtain ⟨hbv_sum, hvm_sum⟩ := hsum Finset.univ
  have hconst := boundedVariationOn_const (d_vec ⟨0, hn⟩)
  have heq : pwcFromVec hn x t d_vec = (fun _ ↦ d_vec ⟨0, hn⟩) +
      fun u ↦ ∑ k : Fin (n - 1), c k * pwcStepBasis x t k u :=
    funext fun _ ↦ pwcFromVec_apply hn x t d_vec _
  refine ⟨heq.symm ▸ hconst.add hbv_sum, ?_⟩
  rw [vectorMeasure_congr heq _ (hconst.add hbv_sum), vectorMeasure_add hconst hbv_sum,
    vectorMeasure_const, zero_add, hvm_sum]

/-- Every `pwcFromVec` function has global bounded variation on `ℝ`. -/
theorem boundedVariationOn_pwcFromVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (d_vec : Fin n → ℝ) : BoundedVariationOn (pwcFromVec hn x t d_vec) univ :=
  (pwcFromVec_bv_vm hn x t d_vec).1

/-- Exact evaluation of `stieltjesPenalty φ` on any `pwcFromVec` function. -/
theorem stieltjesPenalty_pwcFromVec (φ : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : Fin (n - 1) → ℝ) (d_vec : Fin n → ℝ) :
    stieltjesPenalty φ (pwcFromVec hn x t d_vec) =
      ∑ k : Fin (n - 1), (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * φ (t k) := by
  obtain ⟨hbv, hvm⟩ := pwcFromVec_bv_vm hn x t d_vec
  rw [stieltjesPenalty_of_boundedVariationOn φ hbv, hvm,
    VectorMeasure.integral_finsetSum_vectorMeasure fun k _ ↦
      (integrable_dirac_vm φ (t k)).smul_vectorMeasure _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_dirac,
    ContinuousLinearMap.mul_apply', smul_eq_mul, mul_one]

/-- `pwcFromVec` is locally constant off the knot range `Set.range t`. -/
theorem eventuallyEq_pwcFromVec_of_notMem_range {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : Fin (n - 1) → ℝ) (d_vec : Fin n → ℝ) {u : ℝ} (hu : u ∉ Set.range t) :
    ∀ᶠ v in 𝓝 u, pwcFromVec hn x t d_vec v = pwcFromVec hn x t d_vec u := by
  have hstep : ∀ k : Fin (n - 1),
      ∀ᶠ v in 𝓝 u, pwcStepBasis x t k v = pwcStepBasis x t k u := fun k ↦ by
    rcases lt_or_gt_of_ne (fun h ↦ hu ⟨k, h.symm⟩) with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with v hv
      rw [pwcStepBasis_apply, pwcStepBasis_apply]
      split_ifs <;> simp [not_lt.mpr hv.le, not_lt.mpr hlt.le, not_le.mpr hv, not_le.mpr hlt]
    · filter_upwards [Ioi_mem_nhds hgt] with v hv
      rw [pwcStepBasis_apply, pwcStepBasis_apply]; split_ifs <;> simp [hv, hgt, hv.le, hgt.le]
  filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun k _ ↦ hstep k] with v hv
  rw [pwcFromVec_apply, pwcFromVec_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hv k (Finset.mem_univ k)]

/-- `pwcFromVec` is continuous (and locally constant) away from `Set.range t`. -/
theorem continuousAt_pwcFromVec_of_notMem_range {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : Fin (n - 1) → ℝ) (d_vec : Fin n → ℝ) {u : ℝ} (hu : u ∉ Set.range t) :
    ContinuousAt (pwcFromVec hn x t d_vec) u :=
  ContinuousAt.congr continuousAt_const
    ((eventuallyEq_pwcFromVec_of_notMem_range hn x t d_vec hu).mono fun _ h ↦ h.symm)

/-- `biasedRisk` and `biasedRiskRaw` coincide on every `pwcFromVec` function. -/
theorem biasedRisk_pwcFromVec_eq_biasedRiskRaw (σ h : ℝ) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (d_vec : Fin n → ℝ) :
    biasedRisk σ h (pwcFromVec hn x t d_vec) x =
      biasedRiskRaw σ h (pwcFromVec hn x t d_vec) x := by
  rw [biasedRisk_def, biasedRiskRaw_def, stieltjesPenalty_pwcFromVec]
  have hint_zero : ∫ u, deriv (pwcFromVec hn x t d_vec) u * kdeEst h x u = 0 := by
    have hderiv_ae : (fun u ↦ deriv (pwcFromVec hn x t d_vec) u * kdeEst h x u) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        ((Set.finite_range t).countable.measure_zero _)] with u hu
      simp [((hasDerivAt_const u (pwcFromVec hn x t d_vec u)).congr_of_eventuallyEq
        (eventuallyEq_pwcFromVec_of_notMem_range hn x t d_vec hu)).deriv]
    rw [integral_congr_ae hderiv_ae, integral_zero]
  obtain ⟨hbv, hvm⟩ := pwcFromVec_bv_vm hn x t d_vec
  have hjump (u : ℝ) : Function.rightLim (pwcFromVec hn x t d_vec) u -
      Function.leftLim (pwcFromVec hn x t d_vec) u = ∑ k : Fin (n - 1),
        if u = t k then d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩ else 0 := by
    rw [← hbv.vectorMeasure_singleton, hvm, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    by_cases huk : u = t k
    · subst huk; rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _)
        (mem_singleton _), mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [VectorMeasure.dirac_apply_of_notMem (by simp [Ne.symm huk]), mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h huk]
  have htsum : ∑' u : ℝ, kdeEst h x u * (Function.rightLim (pwcFromVec hn x t d_vec) u -
      Function.leftLim (pwcFromVec hn x t d_vec) u) = ∑ k : Fin (n - 1),
        (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * kdeEst h x (t k) := by
    classical
    have hpt : (fun u ↦ kdeEst h x u * (Function.rightLim (pwcFromVec hn x t d_vec) u -
        Function.leftLim (pwcFromVec hn x t d_vec) u)) = fun u ↦ ∑ k : Fin (n - 1),
          if u = t k then (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) * kdeEst h x (t k)
          else 0 := funext fun u ↦ by
      rw [hjump u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases heq : u = t k <;> simp [heq, mul_comm]
    rw [hpt, Summable.tsum_finsetSum fun k _ ↦ (hasSum_ite_eq (t k) _).summable]
    exact Finset.sum_congr rfl fun k _ ↦ tsum_ite_eq (t k) (fun _ ↦ _)
  rw [hint_zero, zero_add, htsum]

/-- For any monotone `g ∈ classD0 hn b x` and monotone `x`, replacing `g` by `pwcApproximant`
never increases `biasedRisk`. -/
theorem biasedRisk_pwcApproximant_le {σ h b : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : Monotone x) {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1),
      t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) ∧
        IsMinOn (kdeEst h x) (Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)) (t k))
    {g : ℝ → ℝ} (hg : g ∈ classD0 hn b x) :
    biasedRisk σ h (pwcApproximant hn x t g) x ≤ biasedRisk σ h g x := by
  have hg_bv := boundedVariationOn_of_mem_classD0 hg
  have hkde_bd : ∀ u, |kdeEst h x u| ≤ (√(2 * π * h ^ 2))⁻¹ := fun u ↦ by
    rw [abs_of_nonneg (kdeEst_pos hn hh x u).le, kdeEst_eq_sum_phiSigma hh]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, phiSigma h (u - x i)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (√(2 * π * h ^ 2))⁻¹ := by
          gcongr with i _; exact phiSigma_le_inv_sqrt hh _
      _ = (√(2 * π * h ^ 2))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hkde_int := integrable_vectorMeasure_of_bound hg_bv
    (continuous_kdeEst h x).aestronglyMeasurable hkde_bd
  have hpen_le := stieltjesPenalty_ge_sum_Ioc hx (mem_classD0_iff.mp hg).2 hg_bv
    (fun u ↦ (kdeEst_pos hn hh x u).le) hkde_int fun k u hu ↦ (ht k).2 hu
  have hpen_pwc : stieltjesPenalty (kdeEst h x) (pwcApproximant hn x t g) =
      ∑ k : Fin (n - 1),
        kdeEst h x (t k) * (g (x ⟨k.1 + 1, by omega⟩) - g (x ⟨k.1, by omega⟩)) := by
    rw [pwcApproximant_def, stieltjesPenalty_pwcFromVec]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [biasedRisk_def, biasedRisk_def]
  simp_rw [fun i ↦ pwcApproximant_apply_sample hn hx (fun k ↦ (ht k).1) g i]
  rw [hpen_pwc]; gcongr

/-- **Theorem `thrm-pwc-implementation` (sorted sample)**: every `g ∈ classD0 hn b x` can be
replaced by a piecewise-constant `g_tilde ∈ classD0 hn b x` with at most `n - 1` knots at the
minima of `kdeEst h x` on `[x k, x (k+1)]`, matching `g` at every `x i`, with
`biasedRisk σ h g_tilde x ≤ biasedRisk σ h g x`. -/
theorem pwc_implementation_strictMono {n : ℕ} (hn : 0 < n) {σ h b : ℝ} (hh : 0 < h)
    {x : Fin n → ℝ} (hx : StrictMono x) {g : ℝ → ℝ} (hg : g ∈ classD0 hn b x) :
    ∃ (t : Fin (n - 1) → ℝ) (g_tilde : ℝ → ℝ),
      (∀ k : Fin (n - 1),
        t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) ∧
          IsMinOn (kdeEst h x) (Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)) (t k)) ∧
      g_tilde = pwcApproximant hn x t g ∧ g_tilde ∈ classD0 hn b x ∧
      (∀ i : Fin n, g_tilde (x i) = g (x i)) ∧
      (∀ u, u ∉ Set.range t → ContinuousAt g_tilde u) ∧
      biasedRisk σ h g_tilde x ≤ biasedRisk σ h g x := by
  choose t ht_mem ht_min using fun k : Fin (n - 1) ↦ pwc_knot_minimizer h hx.monotone k
  exact ⟨t, pwcApproximant hn x t g, fun k ↦ ⟨ht_mem k, ht_min k⟩, rfl,
    pwcApproximant_mem_classD0 hn b hx.monotone ht_mem hg,
    fun i ↦ pwcApproximant_apply_sample hn hx.monotone ht_mem g i,
    fun u hu ↦ continuousAt_pwcFromVec_of_notMem_range hn x t (g ∘ x) hu,
    biasedRisk_pwcApproximant_le hh hn hx.monotone (fun k ↦ ⟨ht_mem k, ht_min k⟩) hg⟩

private lemma sampleMin_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : sampleMin hn (x ∘ perm) = sampleMin hn x :=
  le_antisymm (Finset.le_inf' _ _ fun i _ ↦ by simpa using sampleMin_le hn (x ∘ perm) (perm.symm i))
    (Finset.le_inf' _ _ fun i _ ↦ sampleMin_le hn x (perm i))

private lemma sampleMax_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : sampleMax hn (x ∘ perm) = sampleMax hn x :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ le_sampleMax hn x (perm i))
    (Finset.sup'_le _ _ fun i _ ↦ by simpa using le_sampleMax hn (x ∘ perm) (perm.symm i))

private lemma classD0_comp_perm {n : ℕ} (hn : 0 < n) (b : ℝ) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : classD0 hn b (x ∘ perm) = classD0 hn b x := by
  ext d; simp only [mem_classD0_iff, sampleMin_comp_perm, sampleMax_comp_perm]

private lemma kdeEst_comp_perm {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : kdeEst h (x ∘ perm) = kdeEst h x := by
  ext u; rw [kdeEst_eq_sum_phiSigma hh, kdeEst_eq_sum_phiSigma hh]
  congr 1; exact Fintype.sum_equiv perm _ (fun i ↦ phiSigma h (u - x i)) fun _ ↦ rfl

private lemma biasedRisk_comp_perm {σ h : ℝ} (hh : 0 < h) {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n)) : biasedRisk σ h d (x ∘ perm) = biasedRisk σ h d x := by
  rw [biasedRisk_def, biasedRisk_def, kdeEst_comp_perm hh x perm]
  congr 2; congr 1; exact Fintype.sum_equiv perm _ (fun i ↦ (x i - d (x i)) ^ 2) fun _ ↦ rfl

/-- **Theorem `thrm-pwc-implementation` (general unsorted sample, including ties)**: every
`g ∈ classD0 hn b x` can be replaced by a piecewise-constant `g_tilde ∈ classD0 hn b x` with at
most `n - 1` knots between consecutive order statistics `x ∘ Tuple.sort x`, matching `g` at
every `x i`, with `biasedRisk σ h g_tilde x ≤ biasedRisk σ h g x`. -/
theorem pwc_implementation {n : ℕ} (hn : 0 < n) {σ h b : ℝ} (hh : 0 < h)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD0 hn b x) :
    ∃ (perm : Equiv.Perm (Fin n)) (t : Fin (n - 1) → ℝ) (g_tilde : ℝ → ℝ),
      Monotone (x ∘ perm) ∧
      (∀ k : Fin (n - 1),
        t k ∈ Icc (x (perm ⟨k.1, by omega⟩)) (x (perm ⟨k.1 + 1, by omega⟩)) ∧
          IsMinOn (kdeEst h x)
            (Icc (x (perm ⟨k.1, by omega⟩)) (x (perm ⟨k.1 + 1, by omega⟩))) (t k)) ∧
      g_tilde = pwcApproximant hn (x ∘ perm) t g ∧ g_tilde ∈ classD0 hn b x ∧
      (∀ i : Fin n, g_tilde (x i) = g (x i)) ∧
      (∀ u, u ∉ Set.range t → ContinuousAt g_tilde u) ∧
      biasedRisk σ h g_tilde x ≤ biasedRisk σ h g x := by
  let perm := Tuple.sort x
  have hmono : Monotone (x ∘ perm) := Tuple.monotone_sort x
  choose t ht_mem ht_min using fun k : Fin (n - 1) ↦ pwc_knot_minimizer h hmono k
  let g_tilde := pwcApproximant hn (x ∘ perm) t g
  have hkde_perm := kdeEst_comp_perm hh x perm
  have hg_perm : g ∈ classD0 hn b (x ∘ perm) := (classD0_comp_perm hn b x perm).symm ▸ hg
  refine ⟨perm, t, g_tilde, hmono, fun k ↦ ⟨ht_mem k, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [hkde_perm] using ht_min k
  · rw [← classD0_comp_perm hn b x perm]; exact pwcApproximant_mem_classD0 hn b hmono ht_mem hg_perm
  · intro i; simpa [g_tilde] using pwcApproximant_apply_sample hn hmono ht_mem g (perm.symm i)
  · exact fun u hu ↦ continuousAt_pwcFromVec_of_notMem_range hn (x ∘ perm) t (g ∘ x ∘ perm) hu
  · rw [← biasedRisk_comp_perm hh g_tilde x perm, ← biasedRisk_comp_perm hh g x perm]
    exact biasedRisk_pwcApproximant_le hh hn hmono (fun k ↦ ⟨ht_mem k, ht_min k⟩) hg_perm

end PwcImplementation

/-! ### 4. Corrected Penalty Absorption and Isotonic PAVA Equivalence -/

section PenaltyAbsorptionAndPava

/-- Corrected penalty-absorbed regression target `z = x + n σ² (-D^T f_h)` for
`\eqref{eq-penaltyabsorption}`:
`z_i = x_i + n σ² ((f_h i if i < n - 1 else 0) - (f_h (i - 1) if 0 < i else 0))`. -/
def pavaAbsorbedTarget (σ h : ℝ) {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  x i + (n : ℝ) * σ ^ 2 *
    ((if h₁ : i.1 < n - 1 then kdeEst h x (t ⟨i.1, h₁⟩) else 0) -
      (if h₀ : 0 < i.1 then kdeEst h x (t ⟨i.1 - 1, by omega⟩) else 0))

lemma pavaAbsorbedTarget_def (σ h : ℝ) {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (i : Fin n) : pavaAbsorbedTarget σ h x t i = x i + (n : ℝ) * σ ^ 2 *
      ((if h₁ : i.1 < n - 1 then kdeEst h x (t ⟨i.1, h₁⟩) else 0) -
        (if h₀ : 0 < i.1 then kdeEst h x (t ⟨i.1 - 1, by omega⟩) else 0)) := rfl

@[simp, grind =]
theorem pavaAbsorbedTarget_apply (σ h : ℝ) {n : ℕ} (x : Fin n → ℝ) (t : Fin (n - 1) → ℝ)
    (i : Fin n) : pavaAbsorbedTarget σ h x t i = x i + (n : ℝ) * σ ^ 2 *
      ((if h₁ : i.1 < n - 1 then kdeEst h x (t ⟨i.1, h₁⟩) else 0) -
        (if h₀ : 0 < i.1 then kdeEst h x (t ⟨i.1 - 1, by omega⟩) else 0)) := rfl

private lemma sum_penalty_adjoint {n : ℕ} (f : Fin (n - 1) → ℝ) (d_vec : Fin n → ℝ) :
    ∑ k : Fin (n - 1), f k * (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) =
      -∑ i : Fin n, ((if h₁ : i.1 < n - 1 then f ⟨i.1, h₁⟩ else 0) -
        (if h₀ : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0)) * d_vec i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have h1 : ∑ i : Fin (m + 1), (if h₁ : i.1 < m then f ⟨i.1, h₁⟩ else 0) * d_vec i =
      ∑ k : Fin m, f k * d_vec ⟨k.1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc, show (if h₁ : (Fin.last m).1 < m then
        f ⟨(Fin.last m).1, h₁⟩ else 0) * d_vec (Fin.last m) = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · exact congrArg₂ (· * ·) (congrArg f (Fin.ext rfl)) (congrArg d_vec (Fin.ext rfl))
    · exact absurd (by simp : k.castSucc.1 < m) h
  have h2 : ∑ i : Fin (m + 1), (if h₀ : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) * d_vec i =
      ∑ k : Fin m, f k * d_vec ⟨k.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ, show (if h₀ : 0 < (0 : Fin (m + 1)).1 then
        f ⟨(0 : Fin (m + 1)).1 - 1, by omega⟩ else 0) * d_vec 0 = 0 by simp, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · exact congrArg₂ (· * ·) (congrArg f (Fin.ext (by simp))) (congrArg d_vec (Fin.ext (by simp)))
    · exact absurd (by simp : 0 < k.succ.1) h
  change ∑ k : Fin m, f k * (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) =
    -∑ i : Fin (m + 1), ((if h₁ : i.1 < m then f ⟨i.1, h₁⟩ else 0) -
      (if h₀ : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0)) * d_vec i
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, neg_sub]

/-- Exact quadratic identity expressing `biasedRisk` of a piecewise-constant vector
`pwcFromVec hn x t d_vec` as `(n : ℝ)⁻¹` times the squared Euclidean distance from `d_vec` to
`pavaAbsorbedTarget σ h x t` plus an additive constant independent of `d_vec`. -/
theorem biasedRisk_pwc_eq_sq_dist_pavaAbsorbedTarget (σ h : ℝ) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : StrictMono x) {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1), t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩))
    (d_vec : Fin n → ℝ) :
    biasedRisk σ h (pwcFromVec hn x t d_vec) x =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (pavaAbsorbedTarget σ h x t i - d_vec i) ^ 2 +
        ∑ i : Fin n, (x i ^ 2 - pavaAbsorbedTarget σ h x t i ^ 2)) - σ ^ 2 := by
  let g : Fin n → ℝ := fun i ↦ (if h₁ : i.1 < n - 1 then kdeEst h x (t ⟨i.1, h₁⟩) else 0) -
    (if h₀ : 0 < i.1 then kdeEst h x (t ⟨i.1 - 1, by omega⟩) else 0)
  rw [biasedRisk_def, stieltjesPenalty_pwcFromVec]
  simp_rw [fun i ↦ pwcFromVec_apply_sample hn hx ht d_vec i]
  rw [show ∑ k : Fin (n - 1), (d_vec ⟨k.1 + 1, by omega⟩ - d_vec ⟨k.1, by omega⟩) *
      kdeEst h x (t k) = -∑ i : Fin n, g i * d_vec i by
    simpa [g, mul_comm] using sum_penalty_adjoint (fun k ↦ kdeEst h x (t k)) d_vec]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d_vec i) ^ 2 + 2 * σ ^ 2 * (-∑ i : Fin n,
      g i * d_vec i) = (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((x i - d_vec i) ^ 2 - 2 * (n : ℝ) * σ ^ 2 * (g i * d_vec i)) by
    rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]; field_simp; ring]
  simp_rw [show ∀ i : Fin n, (x i - d_vec i) ^ 2 - 2 * (n : ℝ) * σ ^ 2 * (g i * d_vec i) =
      (pavaAbsorbedTarget σ h x t i - d_vec i) ^ 2 +
        (x i ^ 2 - pavaAbsorbedTarget σ h x t i ^ 2) from fun i ↦ by
    rw [pavaAbsorbedTarget_apply]; dsimp [g]; ring, Finset.sum_add_distrib]

private lemma sum_finInterval_zero_delta {n b : ℕ} (hbn : b ≤ n) (f : Fin (n - 1) → ℝ) :
    ∑ j ∈ finInterval n 0 b, ((if h₁ : j.1 < n - 1 then f ⟨j.1, h₁⟩ else 0) -
      (if h₀ : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0)) =
      if 0 < b then if hb1 : b - 1 < n - 1 then f ⟨b - 1, hb1⟩ else 0 else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [finInterval_insert_succ (Nat.zero_le b) (by omega),
      Finset.sum_insert (fun h ↦ by have h1 := (mem_finInterval_iff.mp h).2; dsimp at h1; omega),
      ih (by omega)]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · have hlt : b - 1 < n - 1 := by omega
      dsimp only; by_cases hb1 : b < n - 1 <;> simp [hb0, hlt, hb1]

private lemma sum_finInterval_zero_delta_nonneg {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin (n - 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    0 ≤ ∑ j ∈ finInterval n 0 b, ((if h₁ : j.1 < n - 1 then f ⟨j.1, h₁⟩ else 0) -
      (if h₀ : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0)) := by
  rw [sum_finInterval_zero_delta hbn f]; split_ifs <;> first | exact hf _ | exact le_rfl

private lemma sum_finInterval_end_delta_nonpos {n a : ℕ} (hn : 0 < n) (han : a < n)
    (f : Fin (n - 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ j ∈ finInterval n a n, ((if h₁ : j.1 < n - 1 then f ⟨j.1, h₁⟩ else 0) -
      (if h₀ : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0)) ≤ 0 := by
  have hzero_n : ∑ j ∈ finInterval n 0 n, ((if h₁ : j.1 < n - 1 then f ⟨j.1, h₁⟩ else 0) -
      (if h₀ : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0)) = 0 := by
    rw [sum_finInterval_zero_delta le_rfl f]; simp [hn]
  rcases Nat.eq_zero_or_pos a with rfl | ha0; · exact hzero_n.le
  have hpart := Finset.sum_union (disjoint_finInterval (m := n) (a := 0) (b := a) (c := a) (d := n)
    le_rfl) (f := fun j : Fin n ↦ (if h₁ : j.1 < n - 1 then f ⟨j.1, h₁⟩ else 0) -
      (if h₀ : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0))
  rw [finInterval_union_finInterval (Nat.zero_le a) han.le, hzero_n] at hpart
  linarith [sum_finInterval_zero_delta_nonneg ha0 han.le f hf]

/-- **Range containment under corrected penalty absorption**: even though the absorbed target
`z := pavaAbsorbedTarget σ h x t` can exit `[x 0, x (n - 1)]`, its isotonic PAVA projection
`isotoneStandardPava (fun _ ↦ 1) z` always stays inside `[x 0, x (n - 1)]`. -/
theorem isotoneStandardPava_pavaAbsorbedTarget_mem_range (σ : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Monotone x) (t : Fin (n - 1) → ℝ) :
    ∀ i : Fin n,
      x ⟨0, hn⟩ ≤ isotoneStandardPava (fun _ ↦ (1 : ℝ)) (pavaAbsorbedTarget σ h x t) i ∧
        isotoneStandardPava (fun _ ↦ (1 : ℝ)) (pavaAbsorbedTarget σ h x t) i ≤
          x ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by
  let w : Fin n → ℝ := fun _ ↦ 1; let z := pavaAbsorbedTarget σ h x t
  let d_pava := isotoneStandardPava w z
  have hw : ∀ j, 0 < w j := fun _ ↦ one_pos
  have hkde_nn : ∀ k : Fin (n - 1), 0 ≤ kdeEst h x (t k) := fun k ↦ (kdeEst_pos hn hh x (t k)).le
  have hd_mono : Monotone d_pava := fun _ _ hij ↦
    (isotoneStandardPava_eq_isotoneLSE hw ▸ isotoneLSE_mem_isotoneCone id w z) hij
  have hstd := (isPavaStack_def w (-z) 0 n _).mp (isPavaStack_standardPavaStack hw)
  have hmean_of_mem : ∀ {A : PavaBlock} {j : Fin n}, A ∈ standardPavaStack w (-z) →
      j ∈ A.finset n → d_pava j = weightedMean w z (A.finset n) := fun {A j} hA hj ↦ by
    change -standardPava w (-z) j = weightedMean w z (A.finset n)
    rw [standardPava_apply, hstd.1.pavaEvalStack_eq_mean hA hj, (hstd.2.1 A hA).2.2.2.1,
      weightedMean_def, weightedMean_def]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div, neg_neg]
  have hwm (s : Finset (Fin n)) : setWeight w s = (s.card : ℝ) := by simp [setWeight_def, w]
  have hsum_z_block : ∀ a b : ℕ, ∑ j ∈ finInterval n a b, z j =
      ∑ j ∈ finInterval n a b, x j + (n : ℝ) * σ ^ 2 * ∑ j ∈ finInterval n a b,
        ((if h₁ : j.1 < n - 1 then kdeEst h x (t ⟨j.1, h₁⟩) else 0) -
          (if h₀ : 0 < j.1 then kdeEst h x (t ⟨j.1 - 1, by omega⟩) else 0)) := fun a b ↦ by
    simp only [z, pavaAbsorbedTarget_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlo : x ⟨0, hn⟩ ≤ d_pava ⟨0, hn⟩ := by
    obtain ⟨A, hA_mem, h0A⟩ := hstd.1.exists_mem_finset (j := ⟨0, hn⟩) (Nat.zero_le 0) hn
    have hA_sp := hstd.2.1 A hA_mem
    have hA_left : A.left = 0 := Nat.le_zero.mp (PavaBlock.mem_finset_iff.mp h0A).1
    have hsum_x : ((finInterval n 0 A.right).card : ℝ) * x ⟨0, hn⟩ ≤
        ∑ j ∈ finInterval n 0 A.right, x j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ ↦ hx (Nat.zero_le j.1)
    have hdelta := sum_finInterval_zero_delta_nonneg (hA_left ▸ hA_sp.1) hA_sp.2.1
      (fun k ↦ kdeEst h x (t k)) hkde_nn
    rw [hmean_of_mem hA_mem h0A, weightedMean_def, le_div_iff₀ (setWeight_pos hw ⟨⟨0, hn⟩, h0A⟩),
      hwm, A.finset_eq_finInterval, hA_left]
    simp only [w, one_mul]; rw [hsum_z_block 0 A.right]
    linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg σ)) hdelta]
  have hhi : d_pava ⟨n - 1, Nat.sub_lt hn one_pos⟩ ≤ x ⟨n - 1, Nat.sub_lt hn one_pos⟩ := by
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
    obtain ⟨A, hA_mem, hlA⟩ := hstd.1.exists_mem_finset (j := lastIdx) (Nat.zero_le _) lastIdx.isLt
    have hA_sp := hstd.2.1 A hA_mem
    have hA_right : A.right = n := by
      have h1 := (PavaBlock.mem_finset_iff.mp hlA).2; have h2 := hA_sp.2.1
      dsimp [lastIdx] at h1; omega
    have hsum_x : ∑ j ∈ finInterval n A.left n, x j ≤
        ((finInterval n A.left n).card : ℝ) * x lastIdx := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ ↦ hx (Nat.le_sub_one_of_lt j.isLt)
    have hdelta := sum_finInterval_end_delta_nonpos hn (hA_right ▸ hA_sp.1)
      (fun k ↦ kdeEst h x (t k)) hkde_nn
    rw [hmean_of_mem hA_mem hlA, weightedMean_def, div_le_iff₀ (setWeight_pos hw ⟨lastIdx, hlA⟩),
      hwm, A.finset_eq_finInterval, hA_right]
    simp only [w, one_mul]; rw [hsum_z_block A.left n]
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg σ)) hdelta]
  exact fun i ↦ ⟨hlo.trans (hd_mono (Nat.zero_le i.1)),
    (hd_mono (Nat.le_sub_one_of_lt i.isLt)).trans hhi⟩

/-- **Global optimality of isotonic PAVA under corrected penalty absorption**: for any strictly
increasing sample `x` and KDE-minimizing knots `t`, `pwcFromVec` evaluated on
`isotoneStandardPava (fun _ ↦ 1) (pavaAbsorbedTarget σ h x t)` is an exact global minimizer
of `biasedRisk σ h · x` over `classD0 hn b x`. -/
theorem pwcFromVec_isotoneStandardPava_isBiasedD0Minimizer {σ h b : ℝ} (hh : 0 < h)
    (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    {t : Fin (n - 1) → ℝ}
    (ht : ∀ k : Fin (n - 1),
      t k ∈ Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩) ∧
        IsMinOn (kdeEst h x) (Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)) (t k)) :
    IsBiasedD0Minimizer σ h hn b x
      (pwcFromVec hn x t
        (isotoneStandardPava (fun _ ↦ (1 : ℝ)) (pavaAbsorbedTarget σ h x t))) := by
  let w : Fin n → ℝ := fun _ ↦ 1; let z := pavaAbsorbedTarget σ h x t
  let d_pava := isotoneStandardPava w z
  have hw : ∀ j, 0 < w j := fun _ ↦ one_pos
  have hd_lse : d_pava = isotoneLSE (id : Fin n → Fin n) w z := isotoneStandardPava_eq_isotoneLSE hw
  have hd_mono : Monotone d_pava := fun _ _ hij ↦
    (hd_lse ▸ isotoneLSE_mem_isotoneCone (id : Fin n → Fin n) w z) hij
  have hrange := isotoneStandardPava_pavaAbsorbedTarget_mem_range σ hh hn hx.monotone t
  refine ⟨pwcFromVec_mem_classD0 hn b hx.monotone (fun k ↦ (ht k).1) hd_mono fun i ↦
    ⟨by linarith [sampleMin_le hn x ⟨0, hn⟩, (hrange i).1],
     by linarith [le_sampleMax hn x ⟨n - 1, Nat.sub_lt hn one_pos⟩, (hrange i).2]⟩, fun d hd ↦ ?_⟩
  have hlse_min : weightedSqLoss w z d_pava ≤ weightedSqLoss w z (d ∘ x) := by
    rw [hd_lse]
    exact isMinOn_weightedSqLoss_isotoneLSE hw z (mem_isotoneCone_iff_monotone.mpr
      ((mem_classD0_iff.mp hd).2.comp hx.monotone))
  rw [weightedSqLoss_def, weightedSqLoss_def] at hlse_min; simp only [w, one_mul] at hlse_min
  have hstep : biasedRisk σ h (pwcFromVec hn x t d_pava) x ≤
      biasedRisk σ h (pwcApproximant hn x t d) x := by
    rw [pwcApproximant_def, biasedRisk_pwc_eq_sq_dist_pavaAbsorbedTarget σ h hn hx
        (fun k ↦ (ht k).1) d_pava,
      biasedRisk_pwc_eq_sq_dist_pavaAbsorbedTarget σ h hn hx (fun k ↦ (ht k).1) (d ∘ x)]
    linarith [mul_le_mul_of_nonneg_left hlse_min (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact hstep.trans (biasedRisk_pwcApproximant_le (σ := σ) hh hn hx.monotone ht hd)

end PenaltyAbsorptionAndPava

end

end Papers.arxiv_2205_00336
