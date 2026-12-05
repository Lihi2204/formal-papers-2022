module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia Pedreira, "Stochastic comparisons
   of Tracy-Widom $\beta$ distributions", arXiv:2209.09386, https://arxiv.org/abs/2209.09386,
   DOI: https://doi.org/10.1007/s10959-024-01381-x. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.StochasticAiryBeta.Scaling
public import PaperLib.Probability.StochasticAiryBeta.RightTail
public import PaperLib.Probability.StochasticAiryBeta.LeftTail

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Probability.Cdf

/-!
# Stochastic Comparisons of Tracy--Widom β Distributions

Formalizes Sections 2 and 3 and Theorem 1 of Virginia Pedreira,
*Stochastic comparisons of Tracy--Widom β distributions* (`arXiv:2209.09386`), on canonical
`PaperLib` carriers `AiryFormSpace`, `betaAiryForm`, `rescaledBetaAiryForm`,
`betaAiryEigenvalue`, `twBetaLaw`, and `IsStochasticallyDominated`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 2 (SAO variational setup & Gram--Schmidt orthogonal projection)**:
  `Papers.arxiv_2209_09386.airyOperator`,
  `Papers.arxiv_2209_09386.airyOperator_def`,
  `Papers.arxiv_2209_09386.airyOperator_apply`,
  `Papers.arxiv_2209_09386.airyOperator_nonneg`,
  `Papers.arxiv_2209_09386.airyOperator_pos`,
  `Papers.arxiv_2209_09386.gramSchmidtProj`,
  `Papers.arxiv_2209_09386.gramSchmidtProj_def`,
  `Papers.arxiv_2209_09386.gramSchmidtProj_mem_airyOrthSubspace`,
  `Papers.arxiv_2209_09386.gramSchmidt_orth_approx_bound`,
  `Papers.arxiv_2209_09386.exists_gramSchmidt_orth_approx_counterexample`,
  `Papers.arxiv_2209_09386.not_gramSchmidt_orth_approx_bound_without_form_norm`.
* **Section 3 (Spatial Brownian scaling, Loewner order, whole-spectrum coupling,
  and tail necessity)**:
  `Papers.arxiv_2209_09386.isBrownianReal_spatialScale`,
  `Papers.arxiv_2209_09386.loewner_diff_betaAiryForm_one`,
  `Papers.arxiv_2209_09386.coupled_spectrum_comparison`,
  `Papers.arxiv_2209_09386.twBeta_stochasticallyDominated_of_bounds`,
  `Papers.arxiv_2209_09386.loewner_one_stochasticallyDominated`,
  `Papers.arxiv_2209_09386.le_rpow_two_thirds_of_twBeta_stochasticallyDominated`,
  `Papers.arxiv_2209_09386.rpow_one_third_le_of_twBeta_stochasticallyDominated`.
* **Theorem 1 and Section 1 comparisons**:
  `Papers.arxiv_2209_09386.twBeta_stochasticallyDominated_iff`,
  `Papers.arxiv_2209_09386.twBeta_one_two_stochasticallyDominated`,
  `Papers.arxiv_2209_09386.twBeta_two_four_stochasticallyDominated`,
  `Papers.arxiv_2209_09386.twBeta_one_four_stochasticallyDominated`,
  `Papers.arxiv_2209_09386.twBeta_stochasticallyDominated_non_vacuity`.

## Source correspondence

* `arXiv:2209.09386`
  (`Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex`):
  * Section 2, lines 264--268: `gramSchmidtProj`, `gramSchmidtProj_mem_airyOrthSubspace`,
    `gramSchmidt_orth_approx_bound`, `exists_gramSchmidt_orth_approx_counterexample`,
    `not_gramSchmidt_orth_approx_bound_without_form_norm`.
  * Section 2, lines 290--294: `airyOperator`, `airyOperator_nonneg`, `airyOperator_pos`.
  * Section 3, lines 304, 323--334, 341, 359--366: `isBrownianReal_spatialScale`,
    `loewner_diff_betaAiryForm_one`, `loewner_one_stochasticallyDominated`.
  * Section 3, lines 335--372: `coupled_spectrum_comparison`,
    `twBeta_stochasticallyDominated_of_bounds`.
  * Section 3, lines 374--387: `le_rpow_two_thirds_of_twBeta_stochasticallyDominated`,
    `rpow_one_third_le_of_twBeta_stochasticallyDominated`.
  * Section 1, lines 107--117: `twBeta_stochasticallyDominated_iff`,
    `twBeta_one_two_stochasticallyDominated`, `twBeta_two_four_stochasticallyDominated`,
    `twBeta_one_four_stochasticallyDominated`.

## Formalization notes

Line 266 of `Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex` asserts the
Gram--Schmidt projection estimate `‖u - g̃‖_{L*} ≤ (k + 1) ‖u - g‖_{L*}` for an
`L²`-orthonormal family `(f_i)_{i < k}` without including the `L*`-norms `‖f_i‖_{L*}` in the
right-hand side, implicitly treating `‖f_i‖_{L*} = 1` despite `‖f_i‖_{L²} = 1` forcing
`‖f_i‖_{L*} > 1`. Theorem `not_gramSchmidt_orth_approx_bound_without_form_norm` refutes this
omitted-factor bound explicitly at `k = 1`, and `gramSchmidt_orth_approx_bound` establishes the
sharp repaired inequality `‖u - g̃‖_{L*} ≤ (1 + ∑ i, ‖f_i‖_{L*}) * ‖u - g‖_{L*}`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2209_09386

/-! ### Section 2: Deterministic Airy Operator and Gram--Schmidt Projection Bound -/

section SectionTwo

/-- The deterministic Airy operator `A = -d²/dx² + x` as a continuous symmetric bilinear form on
`AiryFormSpace` (`L*`). -/
def airyOperator : AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  generalizedAiryForm 1 1

/-- Definitional expansion of `airyOperator`. -/
theorem airyOperator_def : airyOperator = generalizedAiryForm 1 1 := by rfl

/-- Integral evaluation of `airyOperator`. -/
theorem airyOperator_apply (u v : AiryFormSpace) :
    airyOperator u v =
      ⟪airyDeriv u, airyDeriv v⟫_ℝ + ∫ x, x * airyEval u x * airyEval v x ∂airyMeasure := by
  rw [airyOperator_def, generalizedAiryForm_apply, one_mul, one_mul]

/-- The deterministic Airy operator is positive semidefinite on `AiryFormSpace`. -/
theorem airyOperator_nonneg (u : AiryFormSpace) : 0 ≤ airyOperator u u :=
  (generalizedAiryForm_nonneg_iff 1 1).mpr ⟨zero_le_one, zero_le_one⟩ u

/-- The deterministic Airy operator is strictly positive definite on nonzero elements of
`AiryFormSpace`. -/
theorem airyOperator_pos {u : AiryFormSpace} (hu : u ≠ 0) : 0 < airyOperator u u :=
  (generalizedAiryForm_pos_iff 1 1).mpr ⟨zero_le_one, zero_le_one, Or.inl one_ne_zero⟩ u hu

/-- The Gram--Schmidt orthogonal projection `g̃ = g - ∑ i, ⟪g, f i⟫_{L²} f i` onto the `L²`
orthogonal complement of `f : Fin k → AiryFormSpace`. -/
def gramSchmidtProj {k : ℕ} (f : Fin k → AiryFormSpace) (g : AiryFormSpace) : AiryFormSpace :=
  g - ∑ i : Fin k, ⟪airyFormInclusion g, airyFormInclusion (f i)⟫_ℝ • f i

/-- Definitional unfolding of `gramSchmidtProj`. -/
theorem gramSchmidtProj_def {k : ℕ} (f : Fin k → AiryFormSpace) (g : AiryFormSpace) :
    gramSchmidtProj f g =
      g - ∑ i : Fin k, ⟪airyFormInclusion g, airyFormInclusion (f i)⟫_ℝ • f i := by rfl

/-- When `(airyFormInclusion (f i))_{i : Fin k}` is `L²`-orthonormal, `gramSchmidtProj f g` lies
in `airyOrthSubspace (fun i ↦ airyFormInclusion (f i))`. -/
theorem gramSchmidtProj_mem_airyOrthSubspace {k : ℕ} {f : Fin k → AiryFormSpace}
    (hf : Orthonormal ℝ (fun i ↦ airyFormInclusion (f i))) (g : AiryFormSpace) :
    gramSchmidtProj f g ∈ airyOrthSubspace (fun i ↦ airyFormInclusion (f i)) := by
  rw [mem_airyOrthSubspace_iff]
  intro j
  rw [gramSchmidtProj_def, map_sub, inner_sub_left, map_sum, sum_inner, Finset.sum_eq_single j]
  · rw [map_smul, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf.1 j,
      one_pow, mul_one, sub_self]
  · intro i _ hij
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, hf.2 hij, mul_zero]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- **Repaired Gram--Schmidt approximation bound**: for an `L²`-orthonormal family `f` and
`u ∈ airyOrthSubspace (fun i ↦ airyFormInclusion (f i))`,
`‖u - gramSchmidtProj f g‖ ≤ (1 + ∑ i, ‖f i‖) * ‖u - g‖`. -/
theorem gramSchmidt_orth_approx_bound {k : ℕ} {f : Fin k → AiryFormSpace}
    (hf : Orthonormal ℝ (fun i ↦ airyFormInclusion (f i))) {u : AiryFormSpace}
    (hu : u ∈ airyOrthSubspace (fun i ↦ airyFormInclusion (f i))) (g : AiryFormSpace) :
    ‖u - gramSchmidtProj f g‖ ≤ (1 + ∑ i : Fin k, ‖f i‖) * ‖u - g‖ := by
  rw [mem_airyOrthSubspace_iff] at hu
  have hdiff : u - gramSchmidtProj f g =
      (u - g) - ∑ i : Fin k, ⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ • f i := by
    rw [gramSchmidtProj_def]
    have hcoeff : ∀ i : Fin k,
        ⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ =
          -⟪airyFormInclusion g, airyFormInclusion (f i)⟫_ℝ := fun i ↦ by
      rw [map_sub, inner_sub_left, hu i, zero_sub]
    simp_rw [hcoeff, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
    abel
  have hsum_le :
      ‖∑ i : Fin k, ⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ • f i‖ ≤
        (∑ i : Fin k, ‖f i‖) * ‖u - g‖ := by
    calc ‖∑ i : Fin k, ⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ • f i‖
        ≤ ∑ i : Fin k, ‖⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ • f i‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin k, |⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ| * ‖f i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin k, ‖f i‖ * ‖u - g‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc |⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ|
              ≤ ‖airyFormInclusion (u - g)‖ * ‖airyFormInclusion (f i)‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖airyFormInclusion (u - g)‖ * 1 := by rw [hf.1 i]
            _ ≤ ‖u - g‖ := by rw [mul_one]; exact norm_airyFormInclusion_le (u - g)
      _ = (∑ i : Fin k, ‖f i‖) * ‖u - g‖ := by rw [Finset.sum_mul]
  calc ‖u - gramSchmidtProj f g‖
      ≤ ‖u - g‖ +
          ‖∑ i : Fin k, ⟪airyFormInclusion (u - g), airyFormInclusion (f i)⟫_ℝ • f i‖ := by
        rw [hdiff]; exact norm_sub_le _ _
    _ ≤ ‖u - g‖ + (∑ i : Fin k, ‖f i‖) * ‖u - g‖ := add_le_add le_rfl hsum_le
    _ = (1 + ∑ i : Fin k, ‖f i‖) * ‖u - g‖ := by ring

private def triDerivFun (a : ℝ) : ℝ → ℝ := fun t ↦
  Set.indicator (Ioc a (a + 1)) (fun _ ↦ (1 : ℝ)) t -
    Set.indicator (Ioc (a + 1) (a + 2)) (fun _ ↦ (1 : ℝ)) t

private lemma memLp_indicator_Ioc_one (a b : ℝ) :
    MemLp (Set.indicator (Ioc a b) (fun _ : ℝ ↦ (1 : ℝ))) 2 airyMeasure := by
  refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
  rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
  exact ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne

private def triDerivL2 (a : ℝ) : AiryL2 :=
  ((memLp_indicator_Ioc_one a (a + 1)).sub (memLp_indicator_Ioc_one (a + 1) (a + 2))).toLp
    (triDerivFun a)

private lemma triDerivL2_ae_eq (a : ℝ) :
    (triDerivL2 a : ℝ → ℝ) =ᵐ[airyMeasure] triDerivFun a :=
  MemLp.coeFn_toLp _

private lemma triDerivL2_integral {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (triDerivL2 a : ℝ → ℝ) t =
      max 0 (min x (a + 1) - a) - max 0 (min x (a + 2) - (a + 1)) := by
  have hae : (triDerivL2 a : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] triDerivFun a :=
    ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc 0 x) ↦ ht.1) (triDerivL2_ae_eq a)
  have hint (c d : ℝ) :
      IntegrableOn (Set.indicator (Ioc c d) (fun _ : ℝ ↦ (1 : ℝ))) (Ioc 0 x) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc]
    exact integrableOn_const (hs := ((measure_mono inter_subset_left).trans_lt
      (by simp [Real.volume_Ioc])).ne)
  have hcalc (c d : ℝ) (hc : 0 ≤ c) :
      ∫ t in Ioc (0 : ℝ) x, Set.indicator (Ioc c d) (fun _ : ℝ ↦ (1 : ℝ)) t =
        max 0 (min x d - c) := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, max_eq_left hc, min_comm d x, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc]
    rcases le_or_gt (min x d - c) 0 with hle | hgt
    · rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]
    · rw [max_eq_right hgt.le, ENNReal.toReal_ofReal hgt.le]
  rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae]
  dsimp only [triDerivFun]
  rw [integral_sub (hint a (a + 1)) (hint (a + 1) (a + 2)),
    hcalc a (a + 1) ha, hcalc (a + 1) (a + 2) (by linarith)]

private def triShape (a x : ℝ) : ℝ :=
  max 0 (min x (a + 1) - a) - max 0 (min x (a + 2) - (a + 1))

private lemma triShape_nonneg (a x : ℝ) : 0 ≤ triShape a x := by
  dsimp only [triShape]
  rcases le_or_gt x (a + 1) with hle | hgt
  · have : min x (a + 2) - (a + 1) ≤ 0 := by linarith [min_le_left x (a + 2)]
    rw [max_eq_left this, sub_zero]; exact le_max_left (0 : ℝ) _
  · have : min x (a + 1) = a + 1 := min_eq_right hgt.le
    rw [this, show a + 1 - a = 1 by ring, max_eq_right zero_le_one, sub_nonneg, max_le_iff]
    exact ⟨zero_le_one, by linarith [min_le_right x (a + 2)]⟩

private lemma triShape_eq_zero_of_notMem {a x : ℝ} (hx : x ∉ Ioo a (a + 2)) :
    triShape a x = 0 := by
  dsimp only [triShape]
  rcases le_or_gt x a with hle | hgt
  · have hm1 : min x (a + 1) - a ≤ 0 := by linarith [min_le_left x (a + 1)]
    have hm2 : min x (a + 2) - (a + 1) ≤ 0 := by linarith [min_le_left x (a + 2)]
    rw [max_eq_left hm1, max_eq_left hm2, sub_self]
  · have hge : a + 2 ≤ x := not_lt.mp fun hlt ↦ hx ⟨hgt, hlt⟩
    rw [min_eq_right (by linarith), min_eq_right hge]; norm_num

private lemma triShape_le_one (a x : ℝ) : triShape a x ≤ 1 := by
  dsimp only [triShape]
  have h1 : max 0 (min x (a + 1) - a) ≤ 1 :=
    max_le zero_le_one (by linarith [min_le_right x (a + 1)])
  linarith [le_max_left 0 (min x (a + 2) - (a + 1))]

private lemma memLp_triWeight {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (triDerivL2 a : ℝ → ℝ) t)
      2 airyMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (triDerivL2 a : ℝ → ℝ) t)
      airyMeasure := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (triDerivL2 a : ℝ → ℝ) t)
        (Ioi 0) :=
      ((continuous_const.max (continuous_id.min continuous_const |>.sub continuous_const)).sub
        (continuous_const.max
          (continuous_id.min continuous_const |>.sub continuous_const))).continuousOn.congr
        fun x (hx : 0 < x) ↦ triDerivL2_integral ha hx.le
    exact aestronglyMeasurable_airyMeasure_of_continuousOn
      ((Continuous.continuousOn (by fun_prop)).mul hcont)
  have hdom : MemLp (Set.indicator (Ioc a (a + 2)) (fun _ : ℝ ↦ Real.sqrt (a + 3)))
      2 airyMeasure := by
    refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
    rw [airyMeasure_def, Measure.restrict_apply measurableSet_Ioc]
    exact ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [triDerivL2_integral ha hx.le, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (1 + x) * |triShape a x| ≤ _
  rw [abs_of_nonneg (triShape_nonneg a x)]
  by_cases hmem : x ∈ Ioo a (a + 2)
  · rw [Set.indicator_of_mem (Ioo_subset_Ioc_self hmem)]
    exact (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hmem.2])) (triShape_le_one a x)
      (triShape_nonneg a x) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  · rw [triShape_eq_zero_of_notMem hmem, mul_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) x

private def triElement {a : ℝ} (ha : 0 ≤ a) : AiryFormSpace :=
  mkAiryFormSpace (triDerivL2 a) (memLp_triWeight ha)

private lemma airyEval_triElement {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (triElement ha) x = triShape a x := by
  rw [airyEval_def, triElement, airyDeriv_mkAiryFormSpace, triDerivL2_integral ha hx]; rfl

private lemma triElement_airyDeriv_sq {a : ℝ} (ha : 0 ≤ a) :
    ‖airyDeriv (triElement ha)‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(airyDeriv (triElement ha) : ℝ → ℝ) x,
      (airyDeriv (triElement ha) : ℝ → ℝ) x⟫_ℝ) =ᵐ[airyMeasure]
      Set.indicator (Ioc a (a + 2)) (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [triDerivL2_ae_eq a] with x hdx
    rw [RCLike.inner_apply, conj_trivial, triElement, airyDeriv_mkAiryFormSpace, hdx]
    dsimp only [triDerivFun]
    by_cases h1 : x ∈ Ioc a (a + 1)
    · have h2 : x ∉ Ioc (a + 1) (a + 2) := fun h ↦ not_lt.mpr h1.2 h.1
      have h3 : x ∈ Ioc a (a + 2) := ⟨h1.1, by linarith [h1.2]⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3]; norm_num
    · by_cases h2 : x ∈ Ioc (a + 1) (a + 2)
      · have h3 : x ∈ Ioc a (a + 2) := ⟨by linarith [h2.1], h2.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3]; norm_num
      · have hnot : x ∉ Ioc a (a + 2) := fun h ↦ (le_or_gt x (a + 1)).elim
          (fun hle ↦ h1 ⟨h.1, hle⟩) (fun hgt ↦ h2 ⟨hgt, h.2⟩)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem hnot]; norm_num
  have hsub : Ioc a (a + 2) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma triElement_norm_J_sq {a : ℝ} (ha : 0 ≤ a) :
    ‖airyFormInclusion (triElement ha)‖ ^ 2 = (2 / 3 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(airyFormInclusion (triElement ha) : ℝ → ℝ) x,
      (airyFormInclusion (triElement ha) : ℝ → ℝ) x⟫_ℝ) =ᵐ[airyMeasure]
      Set.indicator (Ioc a (a + 2)) (fun x ↦ triShape a x ^ 2) := by
    filter_upwards [ae_pos_airyMeasure, airyFormInclusion_ae_eq (triElement ha)]
      with x (hx : 0 < x) hj
    rw [RCLike.inner_apply, conj_trivial, hj, airyEval_triElement ha hx.le]
    by_cases hmem : x ∈ Ioo a (a + 2)
    · rw [Set.indicator_of_mem (Ioo_subset_Ioc_self hmem), sq]
    · by_cases hmem' : x ∈ Ioc a (a + 2)
      · rw [Set.indicator_of_mem hmem', triShape_eq_zero_of_notMem hmem, sq, mul_zero]
      · rw [Set.indicator_of_notMem hmem', triShape_eq_zero_of_notMem hmem, mul_zero]
  have hsub : Ioc a (a + 2) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := a + 1)]
  · have h1 : ∫ x in a..(a + 1), triShape a x ^ 2 = (1 / 3 : ℝ) := by
      have hcongr : EqOn (fun x ↦ triShape a x ^ 2) (fun x ↦ (x - a) ^ 2) (uIcc a (a + 1)) := by
        intro x hx; rw [uIcc_of_le (by linarith)] at hx
        dsimp only [triShape]
        rw [min_eq_left hx.2, max_eq_right (sub_nonneg.mpr hx.1),
          max_eq_left (by linarith [min_le_left x (a + 2), hx.2] : min x (a + 2) - (a + 1) ≤ 0),
          sub_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_right
        (fun y ↦ y ^ 2) a, sub_self, add_sub_cancel_left, integral_pow]; norm_num
    have h2 : ∫ x in (a + 1)..(a + 2), triShape a x ^ 2 = (1 / 3 : ℝ) := by
      have hcongr : EqOn (fun x ↦ triShape a x ^ 2) (fun x ↦ ((a + 2) - x) ^ 2)
          (uIcc (a + 1) (a + 2)) := by
        intro x hx; rw [uIcc_of_le (by linarith)] at hx
        dsimp only [triShape]
        rw [min_eq_right hx.1, show a + 1 - a = 1 by ring, max_eq_right zero_le_one,
          min_eq_left hx.2, max_eq_right (sub_nonneg.mpr hx.1)]
        ring_nf
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left
        (fun y ↦ y ^ 2) (a + 2), sub_self, show a + 2 - (a + 1) = (1 : ℝ) by ring,
        integral_pow]; norm_num
    rw [h1, h2]; norm_num
  · exact Continuous.intervalIntegrable (by unfold triShape; fun_prop) _ _
  · exact Continuous.intervalIntegrable (by unfold triShape; fun_prop) _ _

private lemma triElement_weight_le {a : ℝ} (ha : 0 ≤ a) :
    ‖airyWeight (triElement ha)‖ ^ 2 ≤ (1 + (a + 2)) * ‖airyFormInclusion (triElement ha)‖ ^ 2 := by
  have hint_w : Integrable (fun x ↦ (airyWeight (triElement ha) : ℝ → ℝ) x ^ 2) airyMeasure :=
    (Lp.memLp (airyWeight (triElement ha))).integrable_sq
  have hint_j : Integrable (fun x ↦ airyEval (triElement ha) x ^ 2) airyMeasure :=
    (Lp.memLp (airyFormInclusion (triElement ha))).integrable_sq.congr
      (by filter_upwards [airyFormInclusion_ae_eq (triElement ha)] with x hx; rw [hx])
  have hw_eq : ‖airyWeight (triElement ha)‖ ^ 2 =
      ∫ x, (airyWeight (triElement ha) : ℝ → ℝ) x ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hj_eq : ‖airyFormInclusion (triElement ha)‖ ^ 2 =
      ∫ x, airyEval (triElement ha) x ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [airyFormInclusion_ae_eq (triElement ha)] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, sq])
  rw [hw_eq, hj_eq, ← integral_const_mul]
  refine integral_mono_ae hint_w (hint_j.const_mul _) ?_
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq (triElement ha)] with x (hx : 0 < x) hwx
  rw [hwx, mul_pow, Real.sq_sqrt (by linarith), airyEval_triElement ha hx.le]
  by_cases hmem : x ∈ Ioo a (a + 2)
  · exact mul_le_mul_of_nonneg_right (by linarith [hmem.2]) (sq_nonneg _)
  · rw [triShape_eq_zero_of_notMem hmem, sq, mul_zero, mul_zero, mul_zero]

private lemma triElement_weight_ge {a : ℝ} (ha : 0 ≤ a) :
    (1 + a) * ‖airyFormInclusion (triElement ha)‖ ^ 2 ≤ ‖airyWeight (triElement ha)‖ ^ 2 := by
  have hint_w : Integrable (fun x ↦ (airyWeight (triElement ha) : ℝ → ℝ) x ^ 2) airyMeasure :=
    (Lp.memLp (airyWeight (triElement ha))).integrable_sq
  have hint_j : Integrable (fun x ↦ airyEval (triElement ha) x ^ 2) airyMeasure :=
    (Lp.memLp (airyFormInclusion (triElement ha))).integrable_sq.congr
      (by filter_upwards [airyFormInclusion_ae_eq (triElement ha)] with x hx; rw [hx])
  have hw_eq : ‖airyWeight (triElement ha)‖ ^ 2 =
      ∫ x, (airyWeight (triElement ha) : ℝ → ℝ) x ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hj_eq : ‖airyFormInclusion (triElement ha)‖ ^ 2 =
      ∫ x, airyEval (triElement ha) x ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [airyFormInclusion_ae_eq (triElement ha)] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, sq])
  rw [hw_eq, hj_eq, ← integral_const_mul]
  refine integral_mono_ae (hint_j.const_mul _) hint_w ?_
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq (triElement ha)] with x (hx : 0 < x) hwx
  rw [hwx, mul_pow, Real.sq_sqrt (by linarith), airyEval_triElement ha hx.le]
  by_cases hmem : x ∈ Ioo a (a + 2)
  · exact mul_le_mul_of_nonneg_right (by linarith [hmem.1]) (sq_nonneg _)
  · rw [triShape_eq_zero_of_notMem hmem, sq, mul_zero, mul_zero, mul_zero]

private lemma triElement_disjoint_orth {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsep : a₁ + 2 ≤ a₂) :
    ⟪airyFormInclusion (triElement ha₁), airyFormInclusion (triElement ha₂)⟫_ℝ = 0 ∧
      ⟪triElement ha₁, triElement ha₂⟫_ℝ = 0 := by
  have hd : ⟪airyDeriv (triElement ha₁), airyDeriv (triElement ha₂)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [triDerivL2_ae_eq a₁, triDerivL2_ae_eq a₂] with x h1 h2
    simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial, triElement,
      airyDeriv_mkAiryFormSpace, h1, h2]
    dsimp only [triDerivFun]
    by_cases hm : x ≤ a₁ + 2
    · have hna : x ∉ Ioc a₂ (a₂ + 1) := fun h ↦ not_lt.mpr (hm.trans hsep) h.1
      have hnb : x ∉ Ioc (a₂ + 1) (a₂ + 2) := fun h ↦ not_lt.mpr (hm.trans (by linarith)) h.1
      simp [Set.indicator_of_notMem hna, Set.indicator_of_notMem hnb]
    · have hgt : a₁ + 2 < x := not_le.mp hm
      have hna : x ∉ Ioc a₁ (a₁ + 1) := fun h ↦ not_lt.mpr (h.2.trans (by linarith)) hgt
      have hnb : x ∉ Ioc (a₁ + 1) (a₁ + 2) := fun h ↦ not_lt.mpr h.2 hgt
      simp [Set.indicator_of_notMem hna, Set.indicator_of_notMem hnb]
  have hj : ⟪airyFormInclusion (triElement ha₁), airyFormInclusion (triElement ha₂)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pos_airyMeasure, airyFormInclusion_ae_eq (triElement ha₁),
      airyFormInclusion_ae_eq (triElement ha₂)] with x (hx : 0 < x) h1 h2
    simp only [Pi.zero_apply]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, airyEval_triElement ha₁ hx.le,
      airyEval_triElement ha₂ hx.le]
    by_cases hm : x < a₂
    · rw [triShape_eq_zero_of_notMem (a := a₂) (fun h ↦ not_lt.mpr hm.le h.1), zero_mul]
    · have hxa₂ : a₂ ≤ x := not_lt.mp hm
      rw [triShape_eq_zero_of_notMem (a := a₁) (fun h ↦ by linarith [h.2]), mul_zero]
  have hw : ⟪airyWeight (triElement ha₁), airyWeight (triElement ha₂)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq (triElement ha₁),
      airyWeight_ae_eq (triElement ha₂)] with x (hx : 0 < x) h1 h2
    simp only [Pi.zero_apply]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, airyEval_triElement ha₁ hx.le,
      airyEval_triElement ha₂ hx.le]
    by_cases hm : x < a₂
    · rw [triShape_eq_zero_of_notMem (a := a₂) (fun h ↦ not_lt.mpr hm.le h.1), mul_zero,
        zero_mul]
    · have hxa₂ : a₂ ≤ x := not_lt.mp hm
      rw [triShape_eq_zero_of_notMem (a := a₁) (fun h ↦ by linarith [h.2]), mul_zero,
        mul_zero]
  refine ⟨hj, ?_⟩
  rw [airyFormSpace_inner_eq, hd, hw, add_zero]

/-- **Counterexample witness (`k = 1`, `.tex` line 266)**: explicit `L²`-unit element `f₀ ∈ L*`
for which the unscaled Gram--Schmidt estimate `‖u - g̃‖ ≤ (k + 1) ‖u - g‖` fails strictly. -/
theorem exists_gramSchmidt_orth_approx_counterexample :
    ∃ (f : Fin 1 → AiryFormSpace) (u g : AiryFormSpace),
      Orthonormal ℝ (fun i ↦ airyFormInclusion (f i)) ∧
      u ∈ airyOrthSubspace (fun i ↦ airyFormInclusion (f i)) ∧
      ((1 : ℝ) + 1) * ‖u - g‖ < ‖u - gramSchmidtProj f g‖ := by
  let c : ℝ := Real.sqrt (3 / 2)
  have hc_sq : c ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  let v₀ : AiryFormSpace := c • triElement (zero_le_one : (0 : ℝ) ≤ 1)
  let φ₀ : AiryFormSpace := c • triElement (by norm_num : (0 : ℝ) ≤ 200)
  obtain ⟨hJ_orth, hF_orth⟩ :=
    triElement_disjoint_orth (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 200)
      (by norm_num : (1 : ℝ) + 2 ≤ 200)
  have hv_J : ‖airyFormInclusion v₀‖ ^ 2 = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq,
      triElement_norm_J_sq zero_le_one]; norm_num
  have hφ_J : ‖airyFormInclusion φ₀‖ ^ 2 = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq,
      triElement_norm_J_sq (by norm_num)]; norm_num
  have hv_norm : ‖v₀‖ ^ 2 ≤ 7 := by
    have htri := triElement_weight_le zero_le_one
    rw [triElement_norm_J_sq zero_le_one] at htri
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq, airyFormSpace_norm_sq_eq,
      triElement_airyDeriv_sq zero_le_one]
    linarith
  have hφ_norm : 204 ≤ ‖φ₀‖ ^ 2 := by
    have htri := triElement_weight_ge (by norm_num : (0 : ℝ) ≤ 200)
    rw [triElement_norm_J_sq (by norm_num)] at htri
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq, airyFormSpace_norm_sq_eq,
      triElement_airyDeriv_sq (by norm_num)]
    linarith
  have hJvφ : ⟪airyFormInclusion v₀, airyFormInclusion φ₀⟫_ℝ = 0 := by
    dsimp only [v₀, φ₀]
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hJ_orth, mul_zero,
      mul_zero]
  have hJφv : ⟪airyFormInclusion φ₀, airyFormInclusion v₀⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hJvφ
  have hvφ : ⟪v₀, φ₀⟫_ℝ = 0 := by
    dsimp only [v₀, φ₀]
    rw [airyFormSpace_inner_eq, airyDeriv_smul, airyDeriv_smul, airyWeight_smul, airyWeight_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    rw [airyFormSpace_inner_eq] at hF_orth
    rw [← mul_add, ← mul_add, hF_orth, mul_zero, mul_zero]
  let f : Fin 1 → AiryFormSpace := fun _ ↦ (Real.sqrt 2)⁻¹ • (v₀ + φ₀)
  have hf_orth : Orthonormal ℝ (fun i ↦ airyFormInclusion (f i)) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    have hsq : ‖airyFormInclusion (f i)‖ ^ 2 = 1 := by
      dsimp only [f]
      rw [map_smul, map_add, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hJvφ, hJφv, hv_J, hφ_J,
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      norm_num
    nlinarith [norm_nonneg (airyFormInclusion (f i))]
  refine ⟨f, 0, -v₀, hf_orth, Submodule.zero_mem _, ?_⟩
  have h_in_neg : ⟪airyFormInclusion (-v₀), airyFormInclusion (f 0)⟫_ℝ = -(Real.sqrt 2)⁻¹ := by
    rw [map_neg, inner_neg_left]
    dsimp only [f]
    rw [map_smul airyFormInclusion (Real.sqrt 2)⁻¹ (v₀ + φ₀), map_add airyFormInclusion v₀ φ₀,
      real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hJvφ, hv_J, add_zero,
      mul_one]
  have hdiff_eq : (0 : AiryFormSpace) - gramSchmidtProj f (-v₀) =
      (1 / 2 : ℝ) • v₀ - (1 / 2 : ℝ) • φ₀ := by
    rw [zero_sub, gramSchmidtProj_def, Fin.sum_univ_one, h_in_neg, neg_smul, sub_neg_eq_add]
    dsimp only [f]
    rw [smul_smul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    module
  have hlhs_sq : 51 ≤ ‖(0 : AiryFormSpace) - gramSchmidtProj f (-v₀)‖ ^ 2 := by
    have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    have hdv : airyDeriv ((1 / 2 : ℝ) • v₀) = (1 / 2 : ℝ) • airyDeriv v₀ := airyDeriv_smul _ _
    have hdφ : airyDeriv ((1 / 2 : ℝ) • φ₀) = (1 / 2 : ℝ) • airyDeriv φ₀ := airyDeriv_smul _ _
    have hwv : airyWeight ((1 / 2 : ℝ) • v₀) = (1 / 2 : ℝ) • airyWeight v₀ := airyWeight_smul _ _
    have hwφ : airyWeight ((1 / 2 : ℝ) • φ₀) = (1 / 2 : ℝ) • airyWeight φ₀ := airyWeight_smul _ _
    have hd_in : ⟪airyDeriv ((1 / 2 : ℝ) • v₀), airyDeriv ((1 / 2 : ℝ) • φ₀)⟫_ℝ =
        (1 / 4 : ℝ) * ⟪airyDeriv v₀, airyDeriv φ₀⟫_ℝ := by
      rw [hdv, hdφ, real_inner_smul_left, real_inner_smul_right]; ring
    have hw_in : ⟪airyWeight ((1 / 2 : ℝ) • v₀), airyWeight ((1 / 2 : ℝ) • φ₀)⟫_ℝ =
        (1 / 4 : ℝ) * ⟪airyWeight v₀, airyWeight φ₀⟫_ℝ := by
      rw [hwv, hwφ, real_inner_smul_left, real_inner_smul_right]; ring
    have hdn_v : ‖airyDeriv ((1 / 2 : ℝ) • v₀)‖ ^ 2 = (1 / 4 : ℝ) * ‖airyDeriv v₀‖ ^ 2 := by
      rw [hdv, norm_smul, hhalf, mul_pow]; norm_num
    have hdn_φ : ‖airyDeriv ((1 / 2 : ℝ) • φ₀)‖ ^ 2 = (1 / 4 : ℝ) * ‖airyDeriv φ₀‖ ^ 2 := by
      rw [hdφ, norm_smul, hhalf, mul_pow]; norm_num
    have hwn_v : ‖airyWeight ((1 / 2 : ℝ) • v₀)‖ ^ 2 = (1 / 4 : ℝ) * ‖airyWeight v₀‖ ^ 2 := by
      rw [hwv, norm_smul, hhalf, mul_pow]; norm_num
    have hwn_φ : ‖airyWeight ((1 / 2 : ℝ) • φ₀)‖ ^ 2 = (1 / 4 : ℝ) * ‖airyWeight φ₀‖ ^ 2 := by
      rw [hwφ, norm_smul, hhalf, mul_pow]; norm_num
    rw [hdiff_eq, airyFormSpace_norm_sq_eq, airyDeriv_sub, airyWeight_sub, norm_sub_sq_real,
      norm_sub_sq_real, hd_in, hw_in, hdn_v, hdn_φ, hwn_v, hwn_φ]
    have hvφ' := hvφ
    rw [airyFormSpace_inner_eq] at hvφ'
    have hv_sq := airyFormSpace_norm_sq_eq v₀
    have hφ_sq := airyFormSpace_norm_sq_eq φ₀
    linarith [sq_nonneg ‖v₀‖]
  have h2_sq : ((1 : ℝ) + 1) ^ 2 = 4 := by norm_num
  have hrhs_sq : (((1 : ℝ) + 1) * ‖(0 : AiryFormSpace) - (-v₀)‖) ^ 2 ≤ 28 := by
    rw [sub_neg_eq_add, zero_add, mul_pow, h2_sq]
    linarith
  nlinarith [norm_nonneg ((0 : AiryFormSpace) - (-v₀)),
    norm_nonneg ((0 : AiryFormSpace) - gramSchmidtProj f (-v₀))]

/-- **Refutation of `.tex` line 266**: the omitted-`‖f_i‖_{L*}` bound `‖u - g̃‖ ≤ (k + 1) ‖u - g‖`
fails for `L²`-orthonormal `f : Fin k → AiryFormSpace`. -/
theorem not_gramSchmidt_orth_approx_bound_without_form_norm :
    ¬ ∀ (k : ℕ) (f : Fin k → AiryFormSpace) (u g : AiryFormSpace),
      Orthonormal ℝ (fun i ↦ airyFormInclusion (f i)) →
      u ∈ airyOrthSubspace (fun i ↦ airyFormInclusion (f i)) →
      ‖u - gramSchmidtProj f g‖ ≤ ((k : ℝ) + 1) * ‖u - g‖ := by
  intro hall
  obtain ⟨f, u, g, hf, hu, hgt⟩ := exists_gramSchmidt_orth_approx_counterexample
  have hle := hall 1 f u g hf hu
  rw [Nat.cast_one] at hle
  linarith

end SectionTwo

/-! ### Section 3: Spatial Brownian Scaling, Coupled Spectrum Ordering, and Tail Necessity -/

section SectionThree

/-- Brownian scaling: for any `IsBrownianReal B P` and `s > 0`, the spatially rescaled process
`t ↦ s^{-1/2} B(s t)` is also a real Brownian motion on `P`. -/
theorem isBrownianReal_spatialScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {s : ℝ} (hs : 0 < s) :
    IsBrownianReal (fun t ω ↦ (Real.sqrt s)⁻¹ * B (s.toNNReal * t) ω) P := by
  have hs_nn : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hsmul := hB.smul hs_nn
  have heq : (fun t ω ↦ (Real.sqrt (s.toNNReal : ℝ))⁻¹ * B (s.toNNReal * t) ω) =
      fun t ω ↦ (Real.sqrt s)⁻¹ * B (s.toNNReal * t) ω := by
    rw [Real.coe_toNNReal s hs.le]
  rwa [heq] at hsmul

/-- `s = 1` Loewner identity (specialized from `.tex` line 341; see line 304):
`√(β' / β) H_{β'}(B) - H_β(B) = (√(β' / β) - 1) A` on `AiryFormSpace`. -/
theorem loewner_diff_betaAiryForm_one (β : ℝ) {β' : ℝ} (hβ' : 0 < β') (B : ℝ → ℝ)
    {C : ℝ} (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    Real.sqrt (β' / β) * betaAiryForm β' B hB u v - betaAiryForm β B hB u v =
      (Real.sqrt (β' / β) - 1) * airyOperator u v := by
  have h := loewner_diff_betaAiryForm_rescaled 1 β hβ' B hB u v
  rw [rescaledBetaAiryForm_def, one_mul, inv_one, one_pow, sub_self, generalizedAiryForm_zero,
    add_apply, add_apply, zero_apply, zero_apply, add_zero] at h
  rw [h, airyOperator_def, ← generalizedAiryForm_smul (Real.sqrt (β' / β) - 1) 1 1 u v, mul_one]

private lemma rpow_three_cube_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_thirds_cube_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_scaling_range_of_alpha {β β' α : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hlo : (β' / β) ^ ((1 : ℝ) / 3) ≤ α) (hhi : α ≤ (β' / β) ^ ((2 : ℝ) / 3)) :
    let s : ℝ := α ^ 2 * β / β'
    0 < s ∧ (β / β') ^ ((1 : ℝ) / 3) ≤ s ∧ s ≤ (β' / β) ^ ((1 : ℝ) / 3) ∧
      s * Real.sqrt (β' / (s * β)) = α := by
  have hratio_pos : 0 < β' / β := div_pos hβ' hβ
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hratio_pos _) hlo
  intro s
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hα_cube_lo : β' / β ≤ α ^ 3 := by
    calc β' / β = ((β' / β) ^ ((1 : ℝ) / 3)) ^ 3 := (rpow_three_cube_eq hratio_pos.le).symm
      _ ≤ α ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hratio_pos.le _) hlo 3
  have hα_cube_hi : α ^ 3 ≤ (β' / β) ^ 2 := by
    calc α ^ 3 ≤ ((β' / β) ^ ((2 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hα_pos.le hhi 3
      _ = (β' / β) ^ 2 := rpow_two_thirds_cube_eq hratio_pos.le
  have hs_lo : (β / β') ^ ((1 : ℝ) / 3) ≤ s := by
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg (div_pos hβ hβ').le _) hs_pos.le
      (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
    rw [rpow_three_cube_eq (div_pos hβ hβ').le]
    have hα6 : (β' / β) ^ 2 ≤ α ^ 6 := by
      have hsq := pow_le_pow_left₀ hratio_pos.le hα_cube_lo 2
      rwa [← pow_mul] at hsq
    calc β / β' = (β' / β) ^ 2 * (β / β') ^ 3 := by field_simp [hβ.ne', hβ'.ne']
      _ ≤ α ^ 6 * (β / β') ^ 3 := mul_le_mul_of_nonneg_right hα6 (by positivity)
      _ = s ^ 3 := by dsimp only [s]; ring
  have hs_hi : s ≤ (β' / β) ^ ((1 : ℝ) / 3) := by
    refine (pow_le_pow_iff_left₀ hs_pos.le (Real.rpow_nonneg hratio_pos.le _)
      (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
    rw [rpow_three_cube_eq hratio_pos.le]
    have hα6 : α ^ 6 ≤ (β' / β) ^ 4 := by
      have hsq := pow_le_pow_left₀ (pow_nonneg hα_pos.le 3) hα_cube_hi 2
      calc α ^ 6 = (α ^ 3) ^ 2 := by ring
        _ ≤ ((β' / β) ^ 2) ^ 2 := hsq
        _ = (β' / β) ^ 4 := by ring
    calc s ^ 3 = α ^ 6 * (β / β') ^ 3 := by dsimp only [s]; ring
      _ ≤ (β' / β) ^ 4 * (β / β') ^ 3 := mul_le_mul_of_nonneg_right hα6 (by positivity)
      _ = β' / β := by field_simp [hβ.ne', hβ'.ne']
  have h_id : s * Real.sqrt (β' / (s * β)) = α := by
    have hrad : β' / (s * β) = (β' / (α * β)) ^ 2 := by
      dsimp only [s]; field_simp [hα_pos.ne', hβ.ne', hβ'.ne']
    rw [hrad, Real.sqrt_sq (by positivity)]
    dsimp only [s]; field_simp [hα_pos.ne', hβ.ne', hβ'.ne']
  exact ⟨hs_pos, hs_lo, hs_hi, h_id⟩

/-- **Whole-spectrum coupled comparison (`.tex` lines 368--372)**: for `0 < β`, `0 < β'`, and
`(β' / β)^{1/3} ≤ α ≤ (β' / β)^{2/3}`, there exist coupled spectral sequences `(X, Y)` on a
common probability space `(Ω, P)` with the laws of the SAO spectra at `β` and `β'` (and marginals
`-X · 0 ~ TW_β`, `-Y · 0 ~ TW_{β'}`) such that almost surely `X ω r ≤ α * Y ω r` for every `r`. -/
theorem coupled_spectrum_comparison {β β' α : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hlo : (β' / β) ^ ((1 : ℝ) / 3) ≤ α) (hhi : α ≤ (β' / β) ^ ((2 : ℝ) / 3)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ X Y : Ω → ℕ → ℝ,
        HasLaw (fun ω r ↦ -X ω r)
          (stdWienerInfinitePi.map (fun ω r ↦ -betaAiryPathEigenvalue β (airyWienerPath ω) r))
          P ∧
        HasLaw (fun ω r ↦ -Y ω r)
          (stdWienerInfinitePi.map (fun ω r ↦ -betaAiryPathEigenvalue β' (airyWienerPath ω) r))
          P ∧
        HasLaw (fun ω ↦ -X ω 0) (twBetaLaw β) P ∧
        HasLaw (fun ω ↦ -Y ω 0) (twBetaLaw β') P ∧
        ∀ᵐ ω ∂P, ∀ r : ℕ, X ω r ≤ α * Y ω r := by
  obtain ⟨hs_pos, hs_lo, hs_hi, hs_id⟩ := rpow_scaling_range_of_alpha hβ hβ' hlo hhi
  set s : ℝ := α ^ 2 * β / β'
  let P : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hB : IsBrownianReal B P := isBrownianReal_eval_canonicalWienerMeasure
  let Bs : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ (Real.sqrt s)⁻¹ * B (s.toNNReal * t) γ
  have hBs : IsBrownianReal Bs P := isBrownianReal_spatialScale hB hs_pos
  let X : C(ℝ≥0, ℝ) → ℕ → ℝ := fun γ r ↦ betaAiryPathEigenvalue β (fun x ↦ Bs x.toNNReal γ) r
  let Y : C(ℝ≥0, ℝ) → ℕ → ℝ := fun γ r ↦ betaAiryPathEigenvalue β' (fun x ↦ B x.toNNReal γ) r
  refine ⟨C(ℝ≥0, ℝ), inferInstance, P, inferInstance, X, Y,
    hBs.hasLaw_betaAiryPathEigenvalue_seq β, hB.hasLaw_betaAiryPathEigenvalue_seq β',
    hBs.hasLaw_neg_betaAiryPathEigenvalue_zero β, hB.hasLaw_neg_betaAiryPathEigenvalue_zero β', ?_⟩
  filter_upwards [ae_admissible_canonicalWienerMeasure] with γ ⟨C, hγ⟩ r
  have hcongr_Bs : EqOn (fun x : ℝ ↦ Bs x.toNNReal γ)
      (fun x : ℝ ↦ (Real.sqrt s)⁻¹ * γ (s * x).toNNReal) (Ici 0) := fun x _ ↦ by
    dsimp only [Bs, B]; rw [Real.toNNReal_mul hs_pos.le]
  have hX_eq : X γ r =
      s * rescaledBetaAiryEigenvalue s β (fun x ↦ γ x.toNNReal) hγ r := by
    dsimp only [X]
    rw [betaAiryPathEigenvalue_congr_Ici β hcongr_Bs r,
      betaAiryPathEigenvalue_of_admissible β (hγ.spatialScale hs_pos) r,
      rescaledBetaAiryEigenvalue_mul_eq hs_pos β _ hγ r]
  have hY_eq : Y γ r = betaAiryEigenvalue β' (fun x ↦ γ x.toNNReal) hγ r := by
    dsimp only [Y, B]; exact betaAiryPathEigenvalue_of_admissible β' hγ r
  rw [hX_eq, hY_eq]
  calc s * rescaledBetaAiryEigenvalue s β (fun x ↦ γ x.toNNReal) hγ r
      ≤ s * (Real.sqrt (β' / (s * β)) * betaAiryEigenvalue β' (fun x ↦ γ x.toNNReal) hγ r) :=
        mul_le_mul_of_nonneg_left
          (rescaledBetaAiryEigenvalue_le_mul_betaAiryEigenvalue hs_pos hβ hβ' hs_lo hs_hi _ hγ r)
          hs_pos.le
    _ = α * betaAiryEigenvalue β' (fun x ↦ γ x.toNNReal) hγ r := by rw [← mul_assoc, hs_id]

private lemma isStochasticallyDominated_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} {μ ν : Measure ℝ} (hA : HasLaw A μ P)
    (hB : HasLaw B ν P) (hle : ∀ᵐ ω ∂P, A ω ≤ B ω) : IsStochasticallyDominated μ ν := by
  have _ : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μ := hA.map_eq ▸ inferInstance
  have _ : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν := hB.map_eq ▸ inferInstance
  rw [isStochasticallyDominated_iff_Ioi_le]
  intro x
  rw [← hA.map_eq, ← hB.map_eq,
    Measure.map_apply_of_aemeasurable hA.aemeasurable measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hB.aemeasurable measurableSet_Ioi]
  exact measure_mono_ae (hle.mono fun ω hω (hx : x < A ω) ↦ hx.trans_le hω)

/-- **Sufficiency direction of Theorem 1**: if `0 < β`, `0 < β'`, and
`(β' / β)^{1/3} ≤ α ≤ (β' / β)^{2/3}`, then `TW_β ≥_{st} α TW_{β'}`. -/
theorem twBeta_stochasticallyDominated_of_bounds {β β' α : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (hlo : (β' / β) ^ ((1 : ℝ) / 3) ≤ α) (hhi : α ≤ (β' / β) ^ ((2 : ℝ) / 3)) :
    IsStochasticallyDominated ((twBetaLaw β').map (α * ·)) (twBetaLaw β) := by
  obtain ⟨Ω, _, P, _, X, Y, _, _, hX0, hY0, hle⟩ :=
    coupled_spectrum_comparison hβ hβ' hlo hhi
  have hαY : HasLaw (fun ω ↦ α * (-Y ω 0)) ((twBetaLaw β').map (α * ·)) P :=
    ⟨(measurable_const_mul α).aemeasurable.comp_aemeasurable hY0.aemeasurable, by
      change Measure.map ((α * ·) ∘ fun ω ↦ -Y ω 0) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul α).aemeasurable
        hY0.aemeasurable, hY0.map_eq]⟩
  have hle0 : ∀ᵐ ω ∂P, α * (-Y ω 0) ≤ -X ω 0 :=
    hle.mono fun ω hω ↦ by nlinarith [hω 0]
  exact isStochasticallyDominated_of_ae_le hαY hX0 hle0

/-- `s = 1` Loewner comparison corollary (`.tex` lines 304, 341, 359--366): for `0 < β ≤ β'`,
`TW_β ≥_{st} √(β' / β) TW_{β'}`. -/
theorem loewner_one_stochasticallyDominated {β β' : ℝ} (hβ : 0 < β) (hβ' : β ≤ β') :
    IsStochasticallyDominated ((twBetaLaw β').map (Real.sqrt (β' / β) * ·)) (twBetaLaw β) := by
  have hratio : 1 ≤ β' / β := (one_le_div hβ).mpr hβ'
  have hsqrt : Real.sqrt (β' / β) = (β' / β) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (β' / β)
  refine twBeta_stochasticallyDominated_of_bounds hβ (hβ.trans_le hβ') ?_ ?_
  · rw [hsqrt]; exact Real.rpow_le_rpow_of_exponent_le hratio (by norm_num)
  · rw [hsqrt]; exact Real.rpow_le_rpow_of_exponent_le hratio (by norm_num)

private lemma map_const_mul_Ioi {μ : Measure ℝ} {α a : ℝ} (hα : 0 < α) :
    (μ.map (α * ·)).real (Ioi a) = μ.real (Ioi (a / α)) := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_mul α) measurableSet_Ioi]
  congr 2; ext y; simp only [mem_preimage, mem_Ioi, div_lt_iff₀' hα]

private lemma map_const_mul_Iic {μ : Measure ℝ} {α b : ℝ} (hα : 0 < α) :
    (μ.map (α * ·)).real (Iic b) = μ.real (Iic (b / α)) := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_mul α) measurableSet_Iic]
  congr 2; ext y; simp only [mem_preimage, mem_Iic, le_div_iff₀' hα]

/-- **Upper-tail necessity direction (`.tex` lines 374--387)**: if `0 < β`, `0 < β'`, `0 < α`,
and `TW_β ≥_{st} α TW_{β'}`, then `α ≤ (β' / β)^{2/3}`. -/
theorem le_rpow_two_thirds_of_twBeta_stochasticallyDominated {β β' α : ℝ} (hβ : 0 < β)
    (hβ' : 0 < β') (hα : 0 < α)
    (hdom : IsStochasticallyDominated ((twBetaLaw β').map (α * ·)) (twBetaLaw β)) :
    α ≤ (β' / β) ^ ((2 : ℝ) / 3) := by
  have hIoi := (isStochasticallyDominated_iff_Ioi_le _ _).mp hdom
  have h_le : ∀ᶠ a : ℝ in atTop,
      α ^ (-(3 : ℝ) / 2) *
        ((a / α) ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β').real (Ioi (a / α)))) ≤
      a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have htail : (twBetaLaw β').real (Ioi (a / α)) ≤ (twBetaLaw β).real (Ioi a) := by
      rw [← map_const_mul_Ioi hα, measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hIoi a)
    have hlog := Real.log_le_log (twBetaLaw_Ioi_pos hβ' (a / α)) htail
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ha.le (-(3 : ℝ) / 2))
    have hrpow_div : a ^ (-(3 : ℝ) / 2) = α ^ (-(3 : ℝ) / 2) * (a / α) ^ (-(3 : ℝ) / 2) := by
      rw [Real.div_rpow ha.le hα.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα _).ne']
    conv_lhs at hmul => rw [hrpow_div, mul_assoc]
    exact hmul
  have hlim_L : Tendsto (fun a : ℝ ↦ α ^ (-(3 : ℝ) / 2) *
        ((a / α) ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β').real (Ioi (a / α)))))
      atTop (𝓝 (α ^ (-(3 : ℝ) / 2) * (-((2 / 3 : ℝ) * β')))) :=
    ((tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi hβ').comp
      (tendsto_id.atTop_div_const hα)).const_mul _
  have hlim_R := tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi hβ
  have h_ineq := le_of_tendsto_of_tendsto hlim_L hlim_R h_le
  have hβ_le : β ≤ α ^ (-(3 : ℝ) / 2) * β' := by linarith
  have hpow_pos : 0 < α ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hα _
  have hcancel : α ^ ((3 : ℝ) / 2) * α ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hα]; norm_num
  have hα_pow : α ^ ((3 : ℝ) / 2) ≤ β' / β := by
    rw [le_div_iff₀ hβ]
    calc α ^ ((3 : ℝ) / 2) * β
        ≤ α ^ ((3 : ℝ) / 2) * (α ^ (-(3 : ℝ) / 2) * β') :=
          mul_le_mul_of_nonneg_left hβ_le hpow_pos.le
      _ = β' := by rw [← mul_assoc, hcancel, one_mul]
  calc α = (α ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul hα.le]; norm_num
    _ ≤ (β' / β) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hpow_pos.le hα_pow (by norm_num)

/-- **Left-tail necessity direction (`.tex` lines 374--387)**: if `0 < β`, `0 < β'`, `0 < α`,
and `TW_β ≥_{st} α TW_{β'}`, then `(β' / β)^{1/3} ≤ α`. -/
theorem rpow_one_third_le_of_twBeta_stochasticallyDominated {β β' α : ℝ} (hβ : 0 < β)
    (hβ' : 0 < β') (hα : 0 < α)
    (hdom : IsStochasticallyDominated ((twBetaLaw β').map (α * ·)) (twBetaLaw β)) :
    (β' / β) ^ ((1 : ℝ) / 3) ≤ α := by
  have _ : IsProbabilityMeasure ((twBetaLaw β').map (α * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul α).aemeasurable).mpr inferInstance
  have hcdf := (isStochasticallyDominated_iff_cdf_le _ _).mp hdom
  have h_le : ∀ᶠ a : ℝ in atTop,
      a ^ (-3 : ℝ) * Real.log ((twBetaLaw β).real (Iic (-a))) ≤
      α ^ (-3 : ℝ) *
        ((a / α) ^ (-3 : ℝ) * Real.log ((twBetaLaw β').real (Iic (-(a / α))))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have htail : (twBetaLaw β).real (Iic (-a)) ≤ (twBetaLaw β').real (Iic (-(a / α))) := by
      have h1 := hcdf (-a)
      rw [cdf_eq_real, cdf_eq_real, map_const_mul_Iic hα, neg_div] at h1
      exact h1
    have hpos_tail : 0 < (twBetaLaw β).real (Iic (-a)) :=
      (twBetaLaw_Iio_pos hβ (-a)).trans_le (measureReal_mono Iio_subset_Iic_self)
    have hlog := Real.log_le_log hpos_tail htail
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ha.le (-3 : ℝ))
    have hrpow_div : a ^ (-3 : ℝ) = α ^ (-3 : ℝ) * (a / α) ^ (-3 : ℝ) := by
      rw [Real.div_rpow ha.le hα.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα _).ne']
    conv_rhs at hmul => rw [hrpow_div, mul_assoc]
    exact hmul
  have hlim_L := tendsto_rpow_neg_three_mul_log_twBetaLaw_Iic hβ
  have hlim_R : Tendsto (fun a : ℝ ↦ α ^ (-3 : ℝ) *
        ((a / α) ^ (-3 : ℝ) * Real.log ((twBetaLaw β').real (Iic (-(a / α))))))
      atTop (𝓝 (α ^ (-3 : ℝ) * (-((1 / 24 : ℝ) * β')))) :=
    ((tendsto_rpow_neg_three_mul_log_twBetaLaw_Iic hβ').comp
      (tendsto_id.atTop_div_const hα)).const_mul _
  have h_ineq := le_of_tendsto_of_tendsto hlim_L hlim_R h_le
  have hβ_le : α ^ (-3 : ℝ) * β' ≤ β := by linarith
  have hpow_pos : 0 < α ^ (3 : ℝ) := Real.rpow_pos_of_pos hα _
  have hcancel : α ^ (3 : ℝ) * α ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_add hα]; norm_num
  have hα_pow : β' / β ≤ α ^ (3 : ℝ) := by
    rw [div_le_iff₀ hβ]
    calc β' = α ^ (3 : ℝ) * (α ^ (-3 : ℝ) * β') := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ α ^ (3 : ℝ) * β := mul_le_mul_of_nonneg_left hβ_le hpow_pos.le
  calc (β' / β) ^ ((1 : ℝ) / 3)
      ≤ (α ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (div_pos hβ' hβ).le hα_pow (by norm_num)
    _ = α := by rw [← Real.rpow_mul hα.le]; norm_num

end SectionThree

/-! ### Main Theorem and Section 1 Comparisons -/

section MainResults

/-- **Theorem 1 (, `.tex` lines 114--117)**:
Let `β' > β > 0` and `α > 0`. Then `TW_β ≥_{st} α TW_{β'}` if and only if
`(β' / β)^{1/3} ≤ α ≤ (β' / β)^{2/3}`. -/
theorem twBeta_stochasticallyDominated_iff {β β' α : ℝ} (hβ : 0 < β) (hβ' : β < β')
    (hα : 0 < α) :
    IsStochasticallyDominated ((twBetaLaw β').map (α * ·)) (twBetaLaw β) ↔
      (β' / β) ^ ((1 : ℝ) / 3) ≤ α ∧ α ≤ (β' / β) ^ ((2 : ℝ) / 3) :=
  ⟨fun hdom ↦
    ⟨rpow_one_third_le_of_twBeta_stochasticallyDominated hβ (hβ.trans hβ') hα hdom,
      le_rpow_two_thirds_of_twBeta_stochasticallyDominated hβ (hβ.trans hβ') hα hdom⟩,
    fun ⟨hlo, hhi⟩ ↦ twBeta_stochasticallyDominated_of_bounds hβ (hβ.trans hβ') hlo hhi⟩

/-- Reversed-parameter impossibility: when `0 < β' < β`, no `α > 0` satisfies
`TW_β ≥_{st} α TW_{β'}`. -/
theorem not_twBeta_stochasticallyDominated_of_lt {β β' α : ℝ} (hβ' : 0 < β') (hlt : β' < β)
    (hα : 0 < α) :
    ¬ IsStochasticallyDominated ((twBetaLaw β').map (α * ·)) (twBetaLaw β) := by
  intro hdom
  have hlo := rpow_one_third_le_of_twBeta_stochasticallyDominated (hβ'.trans hlt) hβ' hα hdom
  have hhi := le_rpow_two_thirds_of_twBeta_stochasticallyDominated (hβ'.trans hlt) hβ' hα hdom
  have hratio_lt : β' / β < 1 := (div_lt_one (hβ'.trans hlt)).mpr hlt
  have hstrict : (β' / β) ^ ((2 : ℝ) / 3) < (β' / β) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow_of_exponent_gt (div_pos hβ' (hβ'.trans hlt)) hratio_lt (by norm_num)
  linarith

/-- Section 1 comparison (`TW_1 ≥_{st} 2^{2/3} TW_2`, `.tex` lines 102--109). -/
theorem twBeta_one_two_stochasticallyDominated :
    IsStochasticallyDominated ((twBetaLaw 2).map ((2 : ℝ) ^ ((2 : ℝ) / 3) * ·)) (twBetaLaw 1) := by
  refine (twBeta_stochasticallyDominated_iff zero_lt_one one_lt_two
    (Real.rpow_pos_of_pos zero_lt_two _)).mpr ?_
  rw [div_one]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num), le_rfl⟩

/-- Section 1 comparison (`TW_2 ≥_{st} 2^{2/3} TW_4`, `.tex` lines 94--109). -/
theorem twBeta_two_four_stochasticallyDominated :
    IsStochasticallyDominated ((twBetaLaw 4).map ((2 : ℝ) ^ ((2 : ℝ) / 3) * ·)) (twBetaLaw 2) := by
  refine (twBeta_stochasticallyDominated_iff zero_lt_two (by norm_num)
    (Real.rpow_pos_of_pos zero_lt_two _)).mpr ?_
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num), le_rfl⟩

/-- Section 1 comparison (`TW_1 ≥_{st} 2^{4/3} TW_4`, `.tex` lines 94--109 and Theorem 1). -/
theorem twBeta_one_four_stochasticallyDominated :
    IsStochasticallyDominated ((twBetaLaw 4).map ((2 : ℝ) ^ ((4 : ℝ) / 3) * ·)) (twBetaLaw 1) := by
  refine (twBeta_stochasticallyDominated_iff zero_lt_one (by norm_num)
    (Real.rpow_pos_of_pos zero_lt_two _)).mpr ?_
  have h4 : ((4 : ℝ) / 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
  norm_num

/-- **Non-vacuity witness**: `(β, β', α) = (1, 2, √2)` strictly satisfies the interior of the
Theorem 1 range `2^{1/3} < √2 < 2^{2/3}` and `TW_1 ≥_{st} √2 TW_2`, while `(β, β', α) = (1, 2, 2)`
lies outside the range and fails stochastic dominance. -/
theorem twBeta_stochasticallyDominated_non_vacuity :
    (0 < (1 : ℝ) ∧ (1 : ℝ) < 2 ∧ 0 < Real.sqrt 2 ∧
      ((2 : ℝ) / 1) ^ ((1 : ℝ) / 3) < Real.sqrt 2 ∧
      Real.sqrt 2 < ((2 : ℝ) / 1) ^ ((2 : ℝ) / 3) ∧
      IsStochasticallyDominated ((twBetaLaw 2).map (Real.sqrt 2 * ·)) (twBetaLaw 1)) ∧
    ¬ IsStochasticallyDominated ((twBetaLaw 2).map ((2 : ℝ) * ·)) (twBetaLaw 1) := by
  have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
  have h1 : ((2 : ℝ) / 1) ^ ((1 : ℝ) / 3) < Real.sqrt 2 := by
    rw [div_one, hsqrt]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < ((2 : ℝ) / 1) ^ ((2 : ℝ) / 3) := by
    rw [div_one, hsqrt]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨⟨zero_lt_one, one_lt_two, Real.sqrt_pos.mpr zero_lt_two, h1, h2,
    (twBeta_stochasticallyDominated_iff zero_lt_one one_lt_two
      (Real.sqrt_pos.mpr zero_lt_two)).mpr ⟨h1.le, h2.le⟩⟩, ?_⟩
  intro hdom
  have hle := ((twBeta_stochasticallyDominated_iff zero_lt_one one_lt_two zero_lt_two).mp hdom).2
  have hcube : (2 : ℝ) ^ 3 ≤ (((2 : ℝ) / 1) ^ ((2 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ zero_le_two hle 3
  rw [div_one, rpow_two_thirds_cube_eq zero_le_two] at hcube
  norm_num at hcube

end MainResults

end Papers.arxiv_2209_09386

