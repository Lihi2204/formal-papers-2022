module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import Papers.arxiv_2211_17155.EmpiricalChaining

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples to $\beta$-Independent Concentration for $\beta \in (1, 2)$

Formalizes finite discrete Polish counterexample spaces `PeelingSpace N` refuting the literal
statements of Theorems 1 and 2 (`\label{thm_fin_conv}` and `\label{thm_inf_conv}`) in
`Med-Mean-arXiv.tex:456-493` over the full claimed range
$\beta \in (0, 2)$ whenever the leading constant does not diverge as $\beta \uparrow 2$, under
standard Lean axioms.

## Main declarations

- `PeelingSpace`, `peelingMeasure`: finite discrete Polish metric space with probability measure
  having Fréchet standard deviation $1$ around `.star`.
- `not_thm_fin_conv_literal`: refutation of literal `\label{thm_fin_conv}` with leading constant
  `32 * (24 * √(A * D) + √(2 / Δ))` over $\beta \in (0, 2)$.
- `not_thm_fin_conv_beta_indep_const`: refutation of any $\beta$-independent constant in
  `\label{thm_fin_conv}`, both at fixed `A = 4, D = 1, Δ = 1 / 2` and universally in `(A, D, Δ)`.
- `not_thm_inf_conv_beta_indep_const`: refutation of any $\beta$-independent constant `C_{A, ζ}`
  in `\label{thm_inf_conv}` for both clipped (`curvatureRate`) and unclipped (`Real.log n / √n`)
  rates at `A = 4, ζ = 1` (even for `3 ≤ n`) and for the full piecewise theorem.
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Finite Discrete Polish Space `PeelingSpace` and Probability Measure -/

/-- Finite discrete Polish space with center `.star`, Boolean sample points `.sample a`, and
dyadic candidate points `.cand j` ($j \in \mathrm{Fin}\,N$). -/
inductive PeelingSpace (N : ℕ) : Type
  | star : PeelingSpace N
  | sample : (Fin N → Bool) → PeelingSpace N
  | cand : Fin N → PeelingSpace N
  deriving DecidableEq

/-- Finite cardinality structure on `PeelingSpace N`. -/
instance instFintypePeelingSpace (N : ℕ) : Fintype (PeelingSpace N) :=
  Fintype.ofEquiv (Unit ⊕ (Fin N → Bool) ⊕ Fin N)
    { toFun := fun
        | Sum.inl () => .star
        | Sum.inr (Sum.inl a) => .sample a
        | Sum.inr (Sum.inr j) => .cand j
      invFun := fun
        | .star => Sum.inl ()
        | .sample a => Sum.inr (Sum.inl a)
        | .cand j => Sum.inr (Sum.inr j)
      left_inv := fun x ↦ by rcases x with ⟨⟩ | a | j <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Nonemptiness of `PeelingSpace N` witnessed by `.star`. -/
instance instNonemptyPeelingSpace (N : ℕ) : Nonempty (PeelingSpace N) := ⟨.star⟩

/-- Discrete $0$-$1$ metric on `PeelingSpace N`. -/
instance instMetricSpacePeelingSpace (N : ℕ) : MetricSpace (PeelingSpace N) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; by_cases hxy : x = y <;> simp [hxy, eq_comm]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z <;> simp [hxz, hxy, hyz]
  eq_of_dist_eq_zero := fun h ↦ by by_contra hne; simp [hne] at h

/-- Pointwise formula for the discrete metric on `PeelingSpace N`. -/
theorem peelingSpace_dist (N : ℕ) (x y : PeelingSpace N) :
    dist x y = if x = y then 0 else 1 := rfl

/-- `PeelingSpace N` carries the discrete topology. -/
instance instDiscreteTopologyPeelingSpace (N : ℕ) : DiscreteTopology (PeelingSpace N) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x; rw [Metric.isOpen_singleton_iff]
  refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
  by_contra hne
  rw [peelingSpace_dist, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hy; norm_num at hy

/-- Borel measurable space on `PeelingSpace N`. -/
instance instMeasurableSpacePeelingSpace (N : ℕ) : MeasurableSpace (PeelingSpace N) :=
  borel (PeelingSpace N)

/-- `PeelingSpace N` is a Borel space. -/
instance instBorelSpacePeelingSpace (N : ℕ) : BorelSpace (PeelingSpace N) := ⟨rfl⟩

/-- Every subset of `PeelingSpace N` is Borel measurable. -/
instance instDiscreteMeasurableSpacePeelingSpace (N : ℕ) :
    DiscreteMeasurableSpace (PeelingSpace N) :=
  ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

private noncomputable def uniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBool := ⟨by
  simp only [uniformBool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [uniformBool, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBool = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hi (b : Bool) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformBool, integral_add_measure (hi true) (hi false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private noncomputable def bitsMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N ↦ uniformBool

private instance instIsProbabilityMeasureBitsMeasure (N : ℕ) :
    IsProbabilityMeasure (bitsMeasure N) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma bitsMeasure_singleton (N : ℕ) (a : Fin N → Bool) :
    bitsMeasure N {a} = (1 / 2 : ℝ≥0∞) ^ N := by
  have hpi : ({a} : Set (Fin N → Bool)) = Set.univ.pi fun j ↦ ({a j} : Set Bool) := by
    ext x; simp [funext_iff]
  rw [hpi, bitsMeasure, Measure.pi_pi]; simp [uniformBool_singleton]

/-- Pushforward probability measure on `PeelingSpace N` supported uniformly on `.sample a`. -/
noncomputable def peelingMeasure (N : ℕ) : Measure (PeelingSpace N) :=
  Measure.map PeelingSpace.sample (bitsMeasure N)

private lemma peelingMeasure_def (N : ℕ) :
    peelingMeasure N = Measure.map PeelingSpace.sample (bitsMeasure N) := rfl

/-- `peelingMeasure N` is a probability measure. -/
instance instIsProbabilityMeasurePeelingMeasure (N : ℕ) :
    IsProbabilityMeasure (peelingMeasure N) :=
  ⟨by rw [peelingMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma integral_peelingMeasure {N : ℕ} (f : PeelingSpace N → ℝ) :
    ∫ y, f y ∂(peelingMeasure N) = ∫ a, f (.sample a) ∂(bitsMeasure N) :=
  integral_map Measurable.of_discrete.aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable

private lemma peeling_frechetStdDev_eq_one (N : ℕ) :
    frechetStdDev (peelingMeasure N) .star = 1 := by
  rw [frechetStdDev_def, frechetVariance_def, integral_peelingMeasure]
  have h1 : (fun a : Fin N → Bool ↦ dist (PeelingSpace.star : PeelingSpace N) (.sample a) ^ 2) =
      fun _ ↦ (1 : ℝ) := by ext a; simp [peelingSpace_dist]
  rw [h1, integral_const, probReal_univ, one_smul, Real.sqrt_one]

private lemma peeling_integral_dist_ge_half {N : ℕ} (hN : 1 ≤ N) (y : PeelingSpace N) :
    (1 / 2 : ℝ) ≤ ∫ z, dist y z ∂(peelingMeasure N) := by
  rw [integral_peelingMeasure]
  cases y with
  | star =>
    have h1 : (fun a : Fin N → Bool ↦ dist (PeelingSpace.star : PeelingSpace N) (.sample a)) =
        fun _ ↦ (1 : ℝ) := by ext a; simp [peelingSpace_dist]
    rw [h1, integral_const, probReal_univ, one_smul]; norm_num
  | cand j =>
    have h1 : (fun a : Fin N → Bool ↦ dist (PeelingSpace.cand j) (.sample a)) =
        fun _ ↦ (1 : ℝ) := by ext a; simp [peelingSpace_dist]
    rw [h1, integral_const, probReal_univ, one_smul]; norm_num
  | sample a₀ =>
    have heq : (fun a : Fin N → Bool ↦ dist (PeelingSpace.sample a₀) (.sample a)) =
        fun a ↦ (1 : ℝ) - ({a₀} : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ)) a := by
      ext a; rw [peelingSpace_dist]
      by_cases h : a₀ = a
      · subst h; simp
      · have hne : (PeelingSpace.sample a₀ : PeelingSpace N) ≠ .sample a := fun hc ↦
          h (PeelingSpace.sample.inj hc)
        have hmem : a ∉ ({a₀} : Set (Fin N → Bool)) := by
          simp [Set.mem_singleton_iff, Ne.symm h]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, Set.indicator_of_notMem hmem, sub_zero]
    rw [heq, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_indicator_const _ (measurableSet_singleton a₀),
      smul_eq_mul, mul_one, measureReal_def, bitsMeasure_singleton, ENNReal.toReal_pow]
    have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by simp
    rw [hhalf]
    have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith [pow_one (1 / 2 : ℝ)]

/-! ### Loss, Growth Function, and Verification of (A1), (A2), (B1), (B2) -/

private noncomputable def peelingDelta (N : ℕ) (τ₀ : ℝ) (j : Fin N) : ℝ :=
  (2 : ℝ) ^ (j.1 + 1) * τ₀

private noncomputable def peelingLoss (N : ℕ) (β τ₀ : ℝ) :
    PeelingSpace N → PeelingSpace N → ℝ
  | .star, _ => 0
  | .sample _, _ => 1
  | .cand j, .sample a =>
      let d := peelingDelta N τ₀ j
      d - if a j then d ^ (β / 2) else -d ^ (β / 2)
  | .cand j, _ => peelingDelta N τ₀ j

private noncomputable def peelingG (N : ℕ) (β τ₀ : ℝ) : PeelingSpace N → ℝ
  | .star => 0
  | .sample _ => 1
  | .cand j => peelingDelta N τ₀ j ^ (β / 2)

private noncomputable def peelingGrowth (N : ℕ) (β τ₀ : ℝ) (x y : PeelingSpace N) : ℝ :=
  if x = y then 0 else peelingG N β τ₀ x + peelingG N β τ₀ y

private lemma peelingDelta_pos {N : ℕ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (j : Fin N) :
    0 < peelingDelta N τ₀ j := by dsimp only [peelingDelta]; positivity

private lemma peelingG_nonneg {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x : PeelingSpace N) :
    0 ≤ peelingG N β τ₀ x := by
  cases x with
  | star => simp [peelingG]
  | sample _ => simp [peelingG]
  | cand j => exact Real.rpow_nonneg (peelingDelta_pos hτ₀ j).le _

private lemma peelingG_pos_of_ne_star {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {x : PeelingSpace N} (hx : x ≠ .star) : 0 < peelingG N β τ₀ x := by
  cases x with
  | star => exact absurd rfl hx
  | sample _ => simp [peelingG]
  | cand j => exact Real.rpow_pos_of_pos (peelingDelta_pos hτ₀ j) _

private lemma abs_peelingLoss_sub_le {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (u p q : PeelingSpace N) :
    |peelingLoss N β τ₀ u p - peelingLoss N β τ₀ u q| ≤ 2 * peelingG N β τ₀ u := by
  cases u with
  | star => simp [peelingLoss, peelingG]
  | sample _ => simp [peelingLoss, peelingG]
  | cand j =>
    have hpt (r : PeelingSpace N) :
        |peelingLoss N β τ₀ (.cand j) r - peelingDelta N τ₀ j| ≤
          peelingDelta N τ₀ j ^ (β / 2) := by
      have hnn : 0 ≤ peelingDelta N τ₀ j ^ (β / 2) :=
        Real.rpow_nonneg (peelingDelta_pos hτ₀ j).le _
      cases r with
      | star => simp [peelingLoss, hnn]
      | cand _ => simp [peelingLoss, hnn]
      | sample a => simp only [peelingLoss]; cases a j <;> simp [abs_of_nonneg hnn]
    have heq : peelingLoss N β τ₀ (.cand j) p - peelingLoss N β τ₀ (.cand j) q =
        (peelingLoss N β τ₀ (.cand j) p - peelingDelta N τ₀ j) -
          (peelingLoss N β τ₀ (.cand j) q - peelingDelta N τ₀ j) := by ring
    rw [heq, peelingG]; exact (abs_sub _ _).trans (by linarith [hpt p, hpt q])

private lemma peeling_hasQuadrupleInequality {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    HasQuadrupleInequality (peelingLoss N β τ₀) (peelingGrowth N β τ₀) := by
  rw [hasQuadrupleInequality_iff]
  refine ⟨fun y z ↦ ?_, fun y z ↦ ?_, fun y z p q ↦ ?_⟩
  · dsimp only [peelingGrowth]; split_ifs
    · exact le_rfl
    · exact add_nonneg (peelingG_nonneg hτ₀ y) (peelingG_nonneg hτ₀ z)
  · dsimp only [peelingGrowth]; constructor
    · intro h; by_contra hne
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at h
      by_cases hy : y = .star
      · subst hy
        linarith [peelingG_pos_of_ne_star (β := β) hτ₀ (Ne.symm hne),
          peelingG_nonneg (N := N) (β := β) hτ₀ .star]
      · linarith [peelingG_pos_of_ne_star (β := β) hτ₀ hy, peelingG_nonneg (β := β) hτ₀ z]
    · rintro rfl; simp
  · by_cases hyz : y = z
    · subst hyz; simp [peelingGrowth]
    · by_cases hpq : p = q
      · subst hpq; simp
      · have hdist : dist p q = 1 := by
          rw [peelingSpace_dist, ite_eq_right_iff.mpr fun hc ↦ absurd hc hpq]
        have hl : peelingGrowth N β τ₀ y z = peelingG N β τ₀ y + peelingG N β τ₀ z := by
          dsimp only [peelingGrowth]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hyz]
        rw [hdist, mul_one, hl]
        linarith [le_abs_self (peelingLoss N β τ₀ y p - peelingLoss N β τ₀ y q),
          neg_le_abs (peelingLoss N β τ₀ z p - peelingLoss N β τ₀ z q),
          abs_peelingLoss_sub_le (β := β) hτ₀ y p q,
          abs_peelingLoss_sub_le (β := β) hτ₀ z p q]

private lemma peeling_integral_loss {N : ℕ} {β τ₀ : ℝ} (x : PeelingSpace N) :
    ∫ y, peelingLoss N β τ₀ x y ∂(peelingMeasure N) =
      match x with
      | .star => 0
      | .sample _ => 1
      | .cand j => peelingDelta N τ₀ j := by
  rw [integral_peelingMeasure]
  cases x with
  | star => simp [peelingLoss]
  | sample _ => simp [peelingLoss]
  | cand j =>
    simp only [peelingLoss]
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul]
    have hmp : MeasurePreserving (Function.eval j) (bitsMeasure N) uniformBool :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ uniformBool) j
    let f : Bool → ℝ := fun b ↦
      if b then peelingDelta N τ₀ j ^ (β / 2) else -(peelingDelta N τ₀ j ^ (β / 2))
    have hzero : ∫ a : Fin N → Bool, f (a j) ∂(bitsMeasure N) = 0 := by
      have heq : ∫ b, f b ∂uniformBool = ∫ a, f (a j) ∂(bitsMeasure N) := by
        rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
          StronglyMeasurable.of_discrete.aestronglyMeasurable]
      rw [← heq, integral_uniformBool]; simp [f]
    change peelingDelta N τ₀ j - ∫ a : Fin N → Bool, f (a j) ∂(bitsMeasure N) = _
    rw [hzero, sub_zero]

private lemma peeling_isGeneralFrechetMean {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    IsGeneralFrechetMean (peelingMeasure N) (peelingLoss N β τ₀) .star := by
  rw [isGeneralFrechetMean_iff]
  refine ⟨fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
  simp only [frechetObjective_apply, peeling_integral_loss]
  cases x with
  | star => exact le_rfl
  | sample _ => norm_num
  | cand j => exact (peelingDelta_pos hτ₀ j).le

private lemma peeling_hasVarianceInequality {N : ℕ} {β τ₀ : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hτ₀ : 0 < τ₀) :
    HasVarianceInequality (peelingMeasure N) (peelingLoss N β τ₀) (peelingGrowth N β τ₀)
      .star 1 β := by
  rw [hasVarianceInequality_iff]
  refine ⟨one_pos, hβ0, hβ2, fun x ↦ ?_⟩
  have hsub : ∫ y, (peelingLoss N β τ₀ x y - peelingLoss N β τ₀ .star y) ∂(peelingMeasure N) =
      ∫ y, peelingLoss N β τ₀ x y ∂(peelingMeasure N) := by simp [peelingLoss]
  rw [hsub, one_mul, peeling_integral_loss]
  cases x with
  | star => simp [peelingGrowth, Real.zero_rpow hβ0.ne']
  | sample _ => simp [peelingGrowth, peelingG]
  | cand j =>
    simp only [peelingGrowth, peelingG, reduceCtorEq, ↓reduceIte, add_zero]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (peelingDelta_pos hτ₀ j).le,
      show β / 2 * (2 : ℕ) = β by push_cast; ring]

private lemma peeling_abs_centeredDiff_le {N : ℕ} {β τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (j : Fin N) (y : PeelingSpace N) :
    |centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.cand j) y| ≤
      peelingDelta N τ₀ j ^ (β / 2) := by
  have hnn : 0 ≤ peelingDelta N τ₀ j ^ (β / 2) :=
    Real.rpow_nonneg (peelingDelta_pos hτ₀ j).le _
  simp only [centeredDiff_apply, centeredFunctional_apply, peeling_integral_loss]
  have hstar : peelingLoss N β τ₀ .star y = 0 := rfl
  rw [hstar, sub_zero, sub_zero]
  cases y with
  | star => simp [peelingLoss, hnn]
  | cand _ => simp [peelingLoss, hnn]
  | sample a =>
      simp only [peelingLoss, sub_sub_cancel_left, abs_neg]; cases a j <;> simp [abs_of_nonneg hnn]

private lemma peeling_centeredDiff_sample_eq_zero {N : ℕ} {β τ₀ : ℝ} (a : Fin N → Bool) :
    centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.sample a) = 0 := by
  ext y; simp [centeredDiff_apply, centeredFunctional_apply, peelingLoss]

private lemma peeling_envelope_empiricalL2_ge {N : ℕ} (hN : 1 ≤ N) {β δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) [NeZero n] (X : Fin n → PeelingSpace N) :
    δ ^ (β / 2) ≤ empiricalL2Dist X (frechetEnvelope (peelingMeasure N) 1 β δ) 0 := by
  have hnn : 0 ≤ δ ^ (β / 2) := Real.rpow_nonneg hδ.le _
  have hpt (y : PeelingSpace N) :
      δ ^ (β / 2) ≤ frechetEnvelope (peelingMeasure N) 1 β δ y := by
    rw [frechetEnvelope_apply, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le,
      show β * (1 / 2 : ℝ) = β / 2 by ring]
    nlinarith [peeling_integral_dist_ge_half hN y, hnn]
  rw [empiricalL2Dist_def, ← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hconst : empiricalExpectation X (fun _ : PeelingSpace N ↦ (δ ^ (β / 2)) ^ 2) =
      (δ ^ (β / 2)) ^ 2 := by
    rw [empiricalExpectation_def, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn]
  rw [← hconst]
  refine empiricalExpectation_mono fun i ↦ by
    simpa only [Pi.zero_apply, sub_zero] using pow_le_pow_left₀ hnn (hpt (X i)) 2

private lemma empiricalL2Dist_zero_le_of_abs_le {M : Type*} {n : ℕ} [NeZero n]
    (X : Fin n → M) {f : M → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y, |f y| ≤ c) :
    empiricalL2Dist X f 0 ≤ c := by
  rw [empiricalL2Dist_def, ← Real.sqrt_sq hc]
  refine Real.sqrt_le_sqrt ?_
  have hconst : empiricalExpectation X (fun _ : M ↦ c ^ 2) = c ^ 2 := by
    rw [empiricalExpectation_def, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn]
  rw [← hconst]
  refine empiricalExpectation_mono fun i ↦ by
    simp only [Pi.zero_apply, sub_zero]
    rw [← sq_abs (f (X i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hf (X i)) 2

private lemma add_two_sq_le_sixteen_mul_two_pow (K : ℕ) : (K + 2) ^ 2 ≤ 16 * 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      rw [pow_succ' 2 (m + 1)]
      have hsq : (m + 1 + 1 + 2) ^ 2 ≤ 2 * (m + 1 + 2) ^ 2 := by
        zify; nlinarith [Int.natCast_nonneg m]
      linarith

private lemma peeling_hasWeakVCEntropy {N : ℕ} (hN : 1 ≤ N) {β τ₀ : ℝ}
    (hβ1 : 1 ≤ β) (hτ₀ : 0 < τ₀) :
    HasWeakVCEntropy (peelingMeasure N) (peelingLoss N β τ₀) .star 1 β 4 1 := by
  rw [hasWeakVCEntropy_iff]
  refine ⟨by norm_num, one_pos, fun δ hδ n _ X τ hτ0 hτ1 ↦ ?_⟩
  rw [Real.rpow_one]
  set r : ℝ := τ * empiricalL2Dist X (frechetEnvelope (peelingMeasure N) 1 β δ) 0
  have hr_ge : τ * δ ^ (β / 2) ≤ r :=
    mul_le_mul_of_nonneg_left (peeling_envelope_empiricalL2_ge hN hδ n X) hτ0.le
  have hr_nn : 0 ≤ r := (mul_nonneg hτ0.le (Real.rpow_nonneg hδ.le _)).trans hr_ge
  let J : Finset (Fin N) := Finset.univ.filter fun j ↦ peelingDelta N τ₀ j ≤ δ
  have hmem_J : ∀ j : Fin N, PeelingSpace.cand j ∈
      frechetSublevel (peelingMeasure N) (peelingLoss N β τ₀) .star δ → j ∈ J := fun j hj ↦ by
    rw [mem_frechetSublevel] at hj
    have hsub : ∫ y, (peelingLoss N β τ₀ (.cand j) y - peelingLoss N β τ₀ .star y)
        ∂(peelingMeasure N) = peelingDelta N τ₀ j := by
      simpa [peelingLoss] using peeling_integral_loss (N := N) (β := β) (τ₀ := τ₀) (.cand j)
    rw [hsub] at hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hcover_bound : ∀ (C : Finset (EmpiricalL2 X)),
      (∀ u ∈ toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
          (peelingLoss N β τ₀) .star δ, ∃ c ∈ C, dist u c ≤ r) →
      (C.card : ℝ) ≤ 4 / τ →
      Metric.externalCoveringNumber (Real.toNNReal r)
          (toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
            (peelingLoss N β τ₀) .star δ) ≠ ⊤ ∧
        ((Metric.externalCoveringNumber (Real.toNNReal r)
            (toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
              (peelingLoss N β τ₀) .star δ)).toNat : ℝ) ≤ 4 / τ := fun C hcov hcard ↦ by
    have his : Metric.IsCover (Real.toNNReal r)
        (toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
          (peelingLoss N β τ₀) .star δ) (C : Set (EmpiricalL2 X)) := fun u hu ↦ by
      obtain ⟨c, hc, hdu⟩ := hcov u hu
      refine ⟨c, hc, ?_⟩
      change edist u c ≤ (Real.toNNReal r : ℝ≥0∞)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr_nn]
      exact ENNReal.ofReal_le_ofReal hdu
    have hle : Metric.externalCoveringNumber (Real.toNNReal r)
        (toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
          (peelingLoss N β τ₀) .star δ) ≤ (C.card : ℕ∞) :=
      his.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard C)
    obtain ⟨hne, htoNat⟩ := enat_ne_top_and_toNat_le_of_le hle (ENat.natCast_ne_top C.card)
    exact ⟨hne, htoNat.trans (by simpa using hcard)⟩
  have h4tau : (1 : ℝ) ≤ 4 / τ := by rw [one_le_div hτ0]; linarith
  by_cases hJ : J.Nonempty
  · let j_max : Fin N := J.max' hJ
    have hδ_max : peelingDelta N τ₀ j_max ≤ δ :=
      (Finset.mem_filter.mp (Finset.max'_mem J hJ)).2
    have htail_dist : ∀ j ∈ J, 1 / τ ^ 2 ≤ (2 : ℝ) ^ (j_max.1 - j.1) →
        dist (toEmpiricalL2 X
          (centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.cand j))) 0 ≤ r :=
      fun j hj h2k ↦ by
        have hle_max : j.1 ≤ j_max.1 := Finset.le_max' J j hj
        have hdelta_eq : peelingDelta N τ₀ j * (2 : ℝ) ^ (j_max.1 - j.1) =
            peelingDelta N τ₀ j_max := by
          simp only [peelingDelta]
          rw [show (2 : ℝ) ^ (j.1 + 1) * τ₀ * (2 : ℝ) ^ (j_max.1 - j.1) =
            (2 : ℝ) ^ (j.1 + 1) * (2 : ℝ) ^ (j_max.1 - j.1) * τ₀ by ring, ← pow_add,
            show j.1 + 1 + (j_max.1 - j.1) = j_max.1 + 1 by omega]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j_max.1 - j.1) := by positivity
        have hdelta_le : peelingDelta N τ₀ j ≤ δ / (2 : ℝ) ^ (j_max.1 - j.1) :=
          (le_div_iff₀ hpow_pos).mpr (hdelta_eq.le.trans hδ_max)
        have hsqrt_le : √((2 : ℝ) ^ (j_max.1 - j.1)) ≤
            ((2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
        have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2) ≤ τ := by
          have hτ_inv : 1 / τ ≤ √((2 : ℝ) ^ (j_max.1 - j.1)) := by
            rw [← Real.sqrt_sq (div_nonneg zero_le_one hτ0.le), div_pow, one_pow]
            exact Real.sqrt_le_sqrt h2k
          have h1 : 1 / τ ≤ ((2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2) := hτ_inv.trans hsqrt_le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hpow_pos _)]
          rw [div_le_iff₀ hτ0] at h1; linarith
        have hdist0 : dist (toEmpiricalL2 X
            (centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.cand j))) 0 ≤
            peelingDelta N τ₀ j ^ (β / 2) := by
          rw [← toEmpiricalL2_zero X, dist_toEmpiricalL2]
          exact empiricalL2Dist_zero_le_of_abs_le X
            (Real.rpow_nonneg (peelingDelta_pos hτ₀ j).le _)
            (peeling_abs_centeredDiff_le hτ₀ j)
        have hrpow_le : peelingDelta N τ₀ j ^ (β / 2) ≤ τ * δ ^ (β / 2) := by
          calc peelingDelta N τ₀ j ^ (β / 2)
              ≤ (δ / (2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2) :=
                Real.rpow_le_rpow (peelingDelta_pos hτ₀ j).le hdelta_le (by linarith)
            _ = δ ^ (β / 2) / ((2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2) :=
                Real.div_rpow hδ.le hpow_pos.le _
            _ = (1 / ((2 : ℝ) ^ (j_max.1 - j.1)) ^ (β / 2)) * δ ^ (β / 2) := by ring
            _ ≤ τ * δ ^ (β / 2) :=
                mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hδ.le _)
        exact hdist0.trans (hrpow_le.trans hr_ge)
    by_cases hτ_eq : τ = 1
    · refine hcover_bound {0} (fun u hu ↦ ?_) (by simp [hτ_eq])
      rcases hu with ⟨_, hf, rfl⟩
      rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, hx, rfl⟩
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      cases x with
      | star => simp [hr_nn]
      | sample a => simp [peeling_centeredDiff_sample_eq_zero, hr_nn]
      | cand j =>
        refine htail_dist j (hmem_J j hx) ?_
        rw [hτ_eq]; norm_num; exact one_le_pow₀ one_le_two
    · have hτ_lt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
      have hone_lt : (1 : ℝ) < 1 / τ ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hτ0)]; nlinarith
      have hex : ∃ k : ℕ, 1 / τ ^ 2 ≤ (2 : ℝ) ^ k := by
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / τ ^ 2)
        exact ⟨m, hm.le.trans (by exact_mod_cast (Nat.lt_pow_self one_lt_two).le)⟩
      classical
      let M_nat : ℕ := Nat.find hex
      have hM_spec : 1 / τ ^ 2 ≤ (2 : ℝ) ^ M_nat := Nat.find_spec hex
      have hM_pos : 1 ≤ M_nat := by
        by_contra h0
        have hM0 : M_nat = 0 := by omega
        rw [hM0, pow_zero] at hM_spec; linarith
      let K : ℕ := M_nat - 1
      have hK_lt : (2 : ℝ) ^ K < 1 / τ ^ 2 :=
        lt_of_not_ge (Nat.find_min hex (show K < M_nat by omega))
      let J_uncov : Finset (Fin N) := J.filter fun j ↦ (2 : ℝ) ^ (j_max.1 - j.1) < 1 / τ ^ 2
      let img : Finset (EmpiricalL2 X) := J_uncov.image fun j ↦
        toEmpiricalL2 X (centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.cand j))
      let C : Finset (EmpiricalL2 X) := insert 0 img
      have hJ_card : J_uncov.card ≤ K + 1 := by
        have hinj : Set.InjOn (fun j : Fin N ↦ j_max.1 - j.1) (J_uncov : Set (Fin N)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : j₁.1 ≤ j_max.1 := Finset.le_max' J j₁ (Finset.mem_filter.mp hj₁).1
          have h2 : j₂.1 ≤ j_max.1 := Finset.le_max' J j₂ (Finset.mem_filter.mp hj₂).1
          exact Fin.ext (by omega)
        have hmaps : Set.MapsTo (fun j : Fin N ↦ j_max.1 - j.1)
            (J_uncov : Set (Fin N)) (Finset.range (K + 1) : Set ℕ) := by
          intro j hj
          have hlt : (2 : ℝ) ^ (j_max.1 - j.1) < (2 : ℝ) ^ M_nat :=
            (Finset.mem_filter.mp hj).2.trans_le hM_spec
          have hnat : j_max.1 - j.1 < M_nat := by
            by_contra hge; push Not at hge
            exact not_le.mpr hlt (pow_le_pow_right₀ one_le_two hge)
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only [K]; omega))
        simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
      have hC_card : (C.card : ℝ) ≤ 4 / τ := by
        have hc1 : C.card ≤ K + 2 := by
          have h1 : C.card ≤ img.card + 1 := Finset.card_insert_le _ _
          have h2 : img.card ≤ J_uncov.card := Finset.card_image_le
          omega
        have hc_sq : ((K + 2 : ℕ) : ℝ) ^ 2 ≤ (4 / τ) ^ 2 := by
          have hnat : ((K + 2 : ℕ) : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ K := by
            exact_mod_cast add_two_sq_le_sixteen_mul_two_pow K
          have h16 : 16 * (2 : ℝ) ^ K < 16 / τ ^ 2 := by
            rw [show (16 : ℝ) / τ ^ 2 = 16 * (1 / τ ^ 2) by ring]; linarith
          rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]; linarith
        have hK2_le : ((K + 2 : ℕ) : ℝ) ≤ 4 / τ := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (K + 2 : ℕ)),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / τ)]
          exact Real.sqrt_le_sqrt hc_sq
        exact (Nat.cast_le.mpr hc1).trans hK2_le
      refine hcover_bound C (fun u hu ↦ ?_) hC_card
      rcases hu with ⟨_, hf, rfl⟩
      rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, hx, rfl⟩
      cases x with
      | star => exact ⟨0, Finset.mem_insert_self _ _, by simp [hr_nn]⟩
      | sample a =>
        exact ⟨0, Finset.mem_insert_self _ _, by simp [peeling_centeredDiff_sample_eq_zero, hr_nn]⟩
      | cand j =>
        have hj : j ∈ J := hmem_J j hx
        by_cases hju : j ∈ J_uncov
        · refine ⟨toEmpiricalL2 X
            (centeredDiff (peelingMeasure N) (peelingLoss N β τ₀) .star (.cand j)),
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hju), by simp [hr_nn]⟩
        · have hge : 1 / τ ^ 2 ≤ (2 : ℝ) ^ (j_max.1 - j.1) := by
            by_contra hlt; push Not at hlt
            exact hju (Finset.mem_filter.mpr ⟨hj, hlt⟩)
          exact ⟨0, Finset.mem_insert_self _ _, htail_dist j hj hge⟩
  · refine hcover_bound {0} (fun u hu ↦ ?_) (by simpa using h4tau)
    rcases hu with ⟨_, hf, rfl⟩
    rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, hx, rfl⟩
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    cases x with
    | star => simp [hr_nn]
    | sample a => simp [peeling_centeredDiff_sample_eq_zero, hr_nn]
    | cand j => exact absurd ⟨j, hmem_J j hx⟩ hJ

private lemma peeling_hasCurvatureEntropy {N : ℕ} (hN : 1 ≤ N) {β τ₀ : ℝ}
    (hβ1 : 1 ≤ β) (hτ₀ : 0 < τ₀) :
    HasCurvatureEntropy (peelingMeasure N) (peelingLoss N β τ₀) .star 1 β 4 1 := by
  have hB1 := hasWeakVCEntropy_iff.mp (peeling_hasWeakVCEntropy hN hβ1 hτ₀)
  rw [hasCurvatureEntropy_iff]
  refine ⟨by norm_num, one_pos, fun δ hδ n _ X τ hτ0 hτ1 ↦ ?_⟩
  obtain ⟨hne, hle⟩ := hB1.2.2 δ hδ n X τ hτ0 hτ1
  rw [Real.rpow_one] at hle
  refine ⟨hne, ?_⟩
  have hτ_pow : τ ^ (2 * (1 : ℝ)) ≤ τ := by rw [mul_one, Real.rpow_two]; nlinarith
  have hdiv : 4 / τ ≤ 4 / τ ^ (2 * (1 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hτ0 _) hτ_pow
  set c : ℕ := (Metric.externalCoveringNumber
    (Real.toNNReal (τ * empiricalL2Dist X (frechetEnvelope (peelingMeasure N) 1 β δ) 0))
    (toEmpiricalL2 X '' frechetFunctionClass (peelingMeasure N)
      (peelingLoss N β τ₀) .star δ)).toNat
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · rw [hc0, Nat.cast_zero, Real.log_zero]; positivity
  · exact ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hcpos)).trans (by linarith)).trans
      (hle.trans hdiv)

/-! ### Product-Measure Event Probability and Master Refutation Lemma -/

private lemma peeling_event_compl_measureReal (m : ℕ) :
    let N : ℕ := 2 ^ m
    let E : Set (Fin m → PeelingSpace N) :=
      {X | ∃ j : Fin N, ∀ i : Fin m, ∃ a : Fin N → Bool, X i = .sample a ∧ a j = true}
    (Measure.pi fun _ : Fin m ↦ peelingMeasure N).real Eᶜ = (1 - 1 / (N : ℝ)) ^ N := by
  intro N E
  let μ_m : Measure (Fin m → Fin N → Bool) := Measure.pi fun _ : Fin m ↦ bitsMeasure N
  let Φ : (Fin m → Fin N → Bool) → (Fin m → PeelingSpace N) := fun A i ↦ .sample (A i)
  have hΦ_map : Measure.map Φ μ_m = Measure.pi fun _ : Fin m ↦ peelingMeasure N := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi fun _ ↦
      MeasurableSet.of_discrete)]
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ PeelingSpace.sample ⁻¹' s i := by
      ext A; simp [Φ]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [peelingMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  let B_bad : Set (Fin m → Fin N → Bool) := {A | ∀ j : Fin N, ∃ i : Fin m, A i j = false}
  have hpre_compl : Φ ⁻¹' Eᶜ = B_bad := by
    ext A
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, E, B_bad, Φ]
    push Not
    refine forall_congr' fun j ↦ exists_congr fun i ↦ ?_
    constructor
    · intro h; exact Bool.eq_false_iff.mpr (h (A i) rfl)
    · intro h a ha; cases PeelingSpace.sample.inj ha; simp [h]
  let ν : Measure (Fin m → Bool) := Measure.pi fun _ : Fin m ↦ uniformBool
  let μ_N : Measure (Fin N → Fin m → Bool) := Measure.pi fun _ : Fin N ↦ ν
  let T : (Fin m → Fin N → Bool) ≃ (Fin N → Fin m → Bool) := Equiv.piComm _
  have hT_map : Measure.map T μ_m = μ_N := by
    refine Measure.ext_of_singleton fun M ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton M)]
    have hpreM : T ⁻¹' {M} = {T.symm M} := by
      ext A; simp [Set.mem_singleton_iff, Equiv.eq_symm_apply]
    rw [hpreM]
    have hm_sing : μ_m {T.symm M} = (1 / 2 : ℝ≥0∞) ^ (N * m) := by
      have hpi : ({T.symm M} : Set (Fin m → Fin N → Bool)) =
          Set.univ.pi fun i ↦ ({T.symm M i} : Set (Fin N → Bool)) := by ext A; simp [funext_iff]
      rw [hpi, Measure.pi_pi]; simp [bitsMeasure_singleton, pow_mul]
    have hN_sing : μ_N {M} = (1 / 2 : ℝ≥0∞) ^ (m * N) := by
      have hpi : ({M} : Set (Fin N → Fin m → Bool)) =
          Set.univ.pi fun j ↦ ({M j} : Set (Fin m → Bool)) := by ext B; simp [funext_iff]
      rw [hpi, Measure.pi_pi]
      have hν_sing (b : Fin m → Bool) : ν {b} = (1 / 2 : ℝ≥0∞) ^ m := by
        have hpi' : ({b} : Set (Fin m → Bool)) = Set.univ.pi fun i ↦ ({b i} : Set Bool) := by
          ext c; simp [funext_iff]
        rw [hpi', Measure.pi_pi]; simp [uniformBool_singleton]
      simp [hν_sing, pow_mul]
    rw [hm_sing, hN_sing, mul_comm]
  let S_bad : Set (Fin N → Fin m → Bool) :=
    Set.univ.pi fun _ : Fin N ↦ ({fun _ : Fin m ↦ true} : Set (Fin m → Bool))ᶜ
  have hT_pre : T ⁻¹' S_bad = B_bad := by
    ext A
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, S_bad, B_bad, T, Equiv.piComm_apply, funext_iff]
    push Not
    exact forall_congr' fun j ↦ exists_congr fun i ↦ Bool.eq_false_iff.symm
  have hν_true : ν {fun _ : Fin m ↦ true} = (1 / 2 : ℝ≥0∞) ^ m := by
    have hpi' : ({fun _ : Fin m ↦ true} : Set (Fin m → Bool)) =
        Set.univ.pi fun _ ↦ ({true} : Set Bool) := by ext c; simp [funext_iff]
    rw [hpi', Measure.pi_pi]; simp [uniformBool_singleton]
  have hν_compl : ν.real ({fun _ : Fin m ↦ true} : Set (Fin m → Bool))ᶜ = 1 - 1 / (N : ℝ) := by
    rw [measureReal_compl (measurableSet_singleton _), probReal_univ, measureReal_def, hν_true,
      ENNReal.toReal_pow]
    have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by simp
    rw [hhalf, div_pow, one_pow]; simp [N]
  have hmeas_eq : (Measure.pi fun _ : Fin m ↦ peelingMeasure N) Eᶜ = μ_N S_bad := by
    rw [← hΦ_map, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre_compl,
      ← hT_pre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hT_map]
  rw [measureReal_def, hmeas_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, hν_compl]

private lemma one_sub_inv_pow_lt_half {N : ℕ} (hN : 1 ≤ N) :
    (1 - 1 / (N : ℝ)) ^ N < 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 ≤ 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN); linarith
  have hpow : (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-1) := calc
    (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-(1 / (N : ℝ))) ^ N :=
      pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]) N
    _ = Real.exp ((N : ℝ) * -(1 / (N : ℝ))) := (Real.exp_nat_mul _ N).symm
    _ = Real.exp (-1) := by congr 1; field_simp [hNpos.ne']
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ zero_lt_two (by linarith [Real.exp_one_gt_d9])
  exact hpow.trans_lt hexp_lt

private lemma rpow_le_abs_rpow (x y : ℝ) : x ^ y ≤ |x| ^ y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg hx, ← Real.log_abs,
      ← Real.rpow_def_of_pos (abs_pos.mpr hx.ne) y]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg x) y) (Real.cos_le_one _)
  · simp
  · rw [abs_of_pos hx]

private lemma peeling_master {m : ℕ} (hm : 1 ≤ m) {B_val : ℝ} (hB0 : 0 < B_val)
    (hB4 : B_val ≤ 1 / 4) :
    let N : ℕ := 2 ^ m
    let β : ℝ := 2 - 1 / (N : ℝ)
    let τ₀ : ℝ := B_val ^ (2 * (N : ℝ))
    let P := peelingMeasure N
    let η := peelingLoss N β τ₀
    let l := peelingGrowth N β τ₀
    HasFiniteDistanceMoment 2 P ∧
      HasQuadrupleInequality η l ∧
      HasVarianceInequality P η l .star 1 β ∧
      IsGeneralFrechetMean P η .star ∧
      HasWeakVCEntropy P η .star 1 β 4 1 ∧
      HasCurvatureEntropy P η .star 1 β 4 1 ∧
      (∀ x : PeelingSpace N, Measurable (η x)) ∧
      frechetStdDev P .star = 1 ∧
      ∃ x_n : (Fin m → PeelingSpace N) → PeelingSpace N,
        (∀ X : Fin m → PeelingSpace N, IsEmpiricalFrechetMean X η (x_n X)) ∧
        (Measure.pi fun _ : Fin m ↦ P).real
          {X : Fin m → PeelingSpace N | l (x_n X) .star ≤ B_val ^ (β / (2 - β))} < 1 / 2 := by
  intro N β τ₀ P η l
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h2β : 2 - β = 1 / (N : ℝ) := by dsimp only [β]; ring
  have hβ1 : 1 ≤ β := by
    dsimp only [β]
    have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN1); linarith
  have hβ0 : 0 < β := by linarith
  have hβ2 : β < 2 := by dsimp only [β]; linarith [div_pos one_pos hNpos]
  have hτ₀ : 0 < τ₀ := Real.rpow_pos_of_pos hB0 _
  have hδ_lt_one : ∀ j : Fin N, peelingDelta N τ₀ j < 1 := fun j ↦ by
    have hpow_le : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt j.2)
    have hτ₀_le : τ₀ ≤ (1 / 4 : ℝ) ^ (2 * N) := by
      dsimp only [τ₀]
      rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact pow_le_pow_left₀ hB0.le hB4 _
    have h4 : (2 : ℝ) ^ N * (1 / 4 : ℝ) ^ (2 * N) < 1 := by
      rw [pow_mul, show (1 / 4 : ℝ) ^ 2 = (1 / 16 : ℝ) by norm_num, ← mul_pow,
        show (2 : ℝ) * (1 / 16 : ℝ) = 1 / 8 by norm_num]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    dsimp only [peelingDelta]
    exact (mul_le_mul hpow_le hτ₀_le hτ₀.le (by positivity)).trans_lt h4
  have hτ₀_rpow : τ₀ ^ (β / 2) = B_val ^ (β / (2 - β)) := by
    dsimp only [τ₀]; rw [← Real.rpow_mul hB0.le, h2β]; congr 1; field_simp [hNpos.ne']
  have hchoose : ∀ X : Fin m → PeelingSpace N,
      ∃ x : PeelingSpace N, IsEmpiricalFrechetMean X η x := fun X ↦ by
    obtain ⟨x, _, hmin⟩ := Finset.univ.exists_min_image (empiricalFrechetObjective X η)
      Finset.univ_nonempty
    exact ⟨x, isEmpiricalFrechetMean_iff.mpr fun y ↦ hmin y (Finset.mem_univ y)⟩
  let x_n : (Fin m → PeelingSpace N) → PeelingSpace N := fun X ↦ (hchoose X).choose
  have hx_n : ∀ X, IsEmpiricalFrechetMean X η (x_n X) := fun X ↦ (hchoose X).choose_spec
  let E : Set (Fin m → PeelingSpace N) :=
    {X | ∃ j : Fin N, ∀ i : Fin m, ∃ a : Fin N → Bool, X i = .sample a ∧ a j = true}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : {X : Fin m → PeelingSpace N | l (x_n X) .star ≤ B_val ^ (β / (2 - β))} ⊆ Eᶜ := by
    intro X hX hXE
    rcases hXE with ⟨j₀, hj₀⟩
    have hobj_star : empiricalFrechetObjective X η .star = 0 := by
      simp [empiricalFrechetObjective_apply, empiricalExpectation_def, η, peelingLoss]
    have hobj_sample : ∀ a, empiricalFrechetObjective X η (.sample a) = 1 := fun a ↦ by
      rw [empiricalFrechetObjective_apply, empiricalExpectation_def, Fintype.card_fin]
      simp only [η, peelingLoss, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hm_pos.ne'
    have hobj_j0 : empiricalFrechetObjective X η (.cand j₀) =
        peelingDelta N τ₀ j₀ - peelingDelta N τ₀ j₀ ^ (β / 2) := by
      rw [empiricalFrechetObjective_apply, empiricalExpectation_def, Fintype.card_fin]
      have hsum : ∑ i : Fin m, η (.cand j₀) (X i) =
          ∑ _i : Fin m, (peelingDelta N τ₀ j₀ - peelingDelta N τ₀ j₀ ^ (β / 2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨a, hXi, haj⟩ := hj₀ i
        simp [hXi, η, peelingLoss, haj]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hneg : empiricalFrechetObjective X η (.cand j₀) < 0 := by
      rw [hobj_j0]
      have hlt := Real.rpow_lt_rpow_of_exponent_gt (peelingDelta_pos hτ₀ j₀) (hδ_lt_one j₀)
        (show β / 2 < 1 by linarith)
      rw [Real.rpow_one] at hlt; linarith
    have hmin_lt : empiricalFrechetObjective X η (x_n X) < 0 :=
      ((isEmpiricalFrechetMean_iff.mp (hx_n X)) (.cand j₀)).trans_lt hneg
    cases hx : x_n X with
    | star => rw [hx, hobj_star] at hmin_lt; exact lt_irrefl 0 hmin_lt
    | sample a => rw [hx, hobj_sample a] at hmin_lt; linarith
    | cand k =>
      rw [Set.mem_ofPred_eq, hx] at hX
      have hl_val : l (.cand k) .star = peelingDelta N τ₀ k ^ (β / 2) := by
        simp [l, peelingGrowth, peelingG]
      rw [hl_val] at hX
      have hτ_lt_δ : τ₀ < peelingDelta N τ₀ k := by
        dsimp only [peelingDelta]
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (k.1 + 1) := by
          simpa using pow_le_pow_right₀ one_le_two (Nat.succ_pos k.1)
        nlinarith
      have hstrict : B_val ^ (β / (2 - β)) < peelingDelta N τ₀ k ^ (β / 2) := by
        rw [← hτ₀_rpow]; exact Real.rpow_lt_rpow hτ₀.le hτ_lt_δ (by linarith)
      linarith
  have hprob_lt : (Measure.pi fun _ : Fin m ↦ P).real
      {X : Fin m → PeelingSpace N | l (x_n X) .star ≤ B_val ^ (β / (2 - β))} < 1 / 2 := calc
    (Measure.pi fun _ : Fin m ↦ P).real
        {X : Fin m → PeelingSpace N | l (x_n X) .star ≤ B_val ^ (β / (2 - β))}
      ≤ (Measure.pi fun _ : Fin m ↦ P).real Eᶜ := measureReal_mono hsub
    _ = (1 - 1 / (N : ℝ)) ^ N := peeling_event_compl_measureReal m
    _ < 1 / 2 := one_sub_inv_pow_lt_half hN1
  exact ⟨hasFiniteDistanceMoment_iff.mpr ⟨.star, Integrable.of_finite⟩,
    peeling_hasQuadrupleInequality hτ₀, peeling_hasVarianceInequality hβ0 hβ2 hτ₀,
    peeling_isGeneralFrechetMean hτ₀, peeling_hasWeakVCEntropy hN1 hβ1 hτ₀,
    peeling_hasCurvatureEntropy hN1 hβ1 hτ₀, fun _ ↦ Measurable.of_discrete,
    peeling_frechetStdDev_eq_one N, x_n, hx_n, hprob_lt⟩

/-! ### Public Refutations of Literal Theorems 1 and 2 for $\beta \in (1, 2)$ -/

/-- Refutation of literal `\label{thm_fin_conv}` (`Med-Mean-arXiv.tex:456-467`) with leading
constant `32 * (24 * √(A * D) + √(2 / Δ))` over the full claimed range $\beta \in (0, 2)$. -/
theorem not_thm_fin_conv_literal :
    ¬ (∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {η l : M → M → ℝ} {xStar : M} {K β A D : ℝ}
        (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
        (_ : HasWeakVCEntropy P η xStar K β A D) (_ : ∀ x : M, Measurable (η x))
        (n : ℕ) [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * (32 * (24 * √(A * D) + √(2 / Δ))) ^ (β / (2 - β)) *
            (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))}) := by
  intro h
  let m : ℕ := 6400 ^ 2
  have hm : 1 ≤ m := by dsimp only [m]; norm_num
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hP2, hA1, hA2, hxStar, hB1, _, hmeas, hσ, x_n, hx_n, hlt⟩ :=
    peeling_master hm (B_val := 1 / 4) (by norm_num) le_rfl
  have hconc := h (peelingMeasure (2 ^ m)) hP2 hA1 hA2 hxStar hB1 hmeas m
    (Δ := 1 / 2) ⟨by norm_num, by norm_num⟩ x_n hx_n
  have hconst : (32 : ℝ) * (24 * √((4 : ℝ) * 1) + √(2 / (1 / 2 : ℝ))) = 1600 := by
    rw [mul_one, show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  have hsqrtm : √(m : ℝ) = 6400 := by
    rw [show (m : ℝ) = (6400 : ℝ) ^ 2 by dsimp only [m]; norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : (1 : ℝ) ^ (1 / (2 - (2 - 1 / ((2 ^ m : ℕ) : ℝ)))) *
      (32 * (24 * √((4 : ℝ) * 1) + √(2 / (1 / 2 : ℝ)))) ^
        ((2 - 1 / ((2 ^ m : ℕ) : ℝ)) / (2 - (2 - 1 / ((2 ^ m : ℕ) : ℝ)))) *
      (frechetStdDev (peelingMeasure (2 ^ m)) .star / √(m : ℝ)) ^
        ((2 - 1 / ((2 ^ m : ℕ) : ℝ)) / (2 - (2 - 1 / ((2 ^ m : ℕ) : ℝ)))) =
      (1 / 4 : ℝ) ^ ((2 - 1 / ((2 ^ m : ℕ) : ℝ)) / (2 - (2 - 1 / ((2 ^ m : ℕ) : ℝ)))) := by
    rw [Real.one_rpow, one_mul, hconst, hσ, hsqrtm,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (1600 : ℝ) * (1 / 6400) = 1 / 4 by norm_num]
  rw [hrhs] at hconc; linarith

/-- Refutation of any $\beta$-independent constant in `\label{thm_fin_conv}` over
$\beta \in (0, 2)$, both at fixed parameters `A = 4, D = 1, Δ = 1 / 2` and quantified over all
`(A, D, Δ)`. -/
theorem not_thm_fin_conv_beta_indep_const :
    ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
        (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
        (_ : HasWeakVCEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
        (n : ℕ) [NeZero n] (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * C ^ (β / (2 - β)) *
            (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))}) ∧
    ¬ (∀ {A D Δ : ℝ}, 0 < A → 0 < D → Δ ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
          [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
          {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
          (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
          (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
          (_ : HasWeakVCEntropy P η xStar K β A D) (_ : ∀ x : M, Measurable (η x))
          (n : ℕ) [NeZero n] (x_n : (Fin n → M) → M)
          (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
          1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
            K ^ (1 / (2 - β)) * C ^ (β / (2 - β)) *
              (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))}) := by
  have hfix : ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M]
      [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
      (P : Measure M) [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
      (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
      (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
      (_ : HasWeakVCEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
      (n : ℕ) [NeZero n] (x_n : (Fin n → M) → M)
      (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
      1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
        K ^ (1 / (2 - β)) * C ^ (β / (2 - β)) *
          (frechetStdDev P xStar / √(n : ℝ)) ^ (β / (2 - β))}) := by
    rintro ⟨C, h⟩
    let M₀ : ℝ := max |C| 1
    have hM₀ : 1 ≤ M₀ := le_max_right _ _
    let k : ℕ := Nat.ceil (4 * M₀)
    have hk_ge : 4 * M₀ ≤ (k : ℝ) := Nat.le_ceil _
    have hk1 : 1 ≤ k := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast hk1'
    let m : ℕ := k ^ 2
    have hm : 1 ≤ m := by dsimp only [m]; nlinarith
    have : NeZero m := ⟨by omega⟩
    let B_val : ℝ := M₀ / (k : ℝ)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hB0 : 0 < B_val := div_pos (by linarith) hk_pos
    have hB4 : B_val ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    obtain ⟨hP2, hA1, hA2, hxStar, hB1, _, hmeas, hσ, x_n, hx_n, hlt⟩ :=
      peeling_master hm hB0 hB4
    have hconc := h (peelingMeasure (2 ^ m)) hP2 hA1 hA2 hxStar hB1 hmeas m x_n hx_n
    set β : ℝ := 2 - 1 / ((2 ^ m : ℕ) : ℝ)
    have hβ0 : 0 < β := (hasVarianceInequality_iff.mp hA2).2.1
    have hβ2 : β < 2 := (hasVarianceInequality_iff.mp hA2).2.2.1
    have hexp_nn : 0 ≤ β / (2 - β) := div_nonneg hβ0.le (sub_pos.mpr hβ2).le
    have hsqrtm : √(m : ℝ) = (k : ℝ) := by
      rw [show (m : ℝ) = (k : ℝ) ^ 2 by simp [m], Real.sqrt_sq hk_pos.le]
    have hle_rhs : (1 : ℝ) ^ (1 / (2 - β)) * C ^ (β / (2 - β)) *
        (frechetStdDev (peelingMeasure (2 ^ m)) .star / √(m : ℝ)) ^ (β / (2 - β)) ≤
        B_val ^ (β / (2 - β)) := by
      rw [Real.one_rpow, one_mul, hσ, hsqrtm]
      calc C ^ (β / (2 - β)) * (1 / (k : ℝ)) ^ (β / (2 - β))
          ≤ |C| ^ (β / (2 - β)) * (1 / (k : ℝ)) ^ (β / (2 - β)) :=
            mul_le_mul_of_nonneg_right (rpow_le_abs_rpow C _)
              (Real.rpow_nonneg (by positivity) _)
        _ = (|C| / (k : ℝ)) ^ (β / (2 - β)) := by
            rw [← Real.mul_rpow (abs_nonneg C) (by positivity), mul_one_div]
        _ ≤ B_val ^ (β / (2 - β)) :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right (le_max_left |C| 1) hk_pos.le) hexp_nn
    have hmono : (Measure.pi fun _ : Fin m ↦ peelingMeasure (2 ^ m)).real
          {X : Fin m → PeelingSpace (2 ^ m) |
            peelingGrowth (2 ^ m) β (B_val ^ (2 * ((2 ^ m : ℕ) : ℝ))) (x_n X) .star ≤
              (1 : ℝ) ^ (1 / (2 - β)) * C ^ (β / (2 - β)) *
                (frechetStdDev (peelingMeasure (2 ^ m)) .star / √(m : ℝ)) ^ (β / (2 - β))} ≤
        (Measure.pi fun _ : Fin m ↦ peelingMeasure (2 ^ m)).real
          {X : Fin m → PeelingSpace (2 ^ m) |
            peelingGrowth (2 ^ m) β (B_val ^ (2 * ((2 ^ m : ℕ) : ℝ))) (x_n X) .star ≤
              B_val ^ (β / (2 - β))} :=
      measureReal_mono (fun X hX ↦ hX.trans hle_rhs)
    linarith [hconc.trans hmono]
  exact ⟨hfix, fun hall ↦ hfix (hall (A := 4) (D := 1) (Δ := 1 / 2)
    (by norm_num) one_pos ⟨by norm_num, by norm_num⟩)⟩

private lemma not_thm_inf_conv_zeta_one_ge_three :
    ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
        (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
        (_ : HasCurvatureEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
        {n : ℕ} (_ : 3 ≤ n) {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * (C * (Real.log (n : ℝ) / √(n : ℝ)) *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) := by
  rintro ⟨C, h⟩
  let M₀ : ℝ := max |C| 1
  have hM₀ : 1 ≤ M₀ := le_max_right _ _
  let k : ℕ := max 2 (Nat.ceil (32 * M₀))
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_ge : 32 * M₀ ≤ (k : ℝ) :=
    (Nat.le_ceil (32 * M₀)).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let m : ℕ := k ^ 4
  have hm3 : 3 ≤ m := by
    calc 3 ≤ 2 ^ 4 := by norm_num
      _ ≤ k ^ 4 := Nat.pow_le_pow_left hk2 4
  have hm1 : 1 ≤ m := by omega
  have hlogm_ge : 1 ≤ Real.log (m : ℝ) := by
    have hlt : Real.exp 1 ≤ (m : ℝ) :=
      Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) (by exact_mod_cast hm3 : (3 : ℝ) ≤ m))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlt
  have hlogm_le : Real.log (m : ℝ) ≤ 4 * (k : ℝ) := by
    rw [show (m : ℝ) = (k : ℝ) ^ (4 : ℕ) by simp [m], Real.log_pow]
    have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    push_cast; linarith
  have hsqrtm : √(m : ℝ) = (k : ℝ) ^ 2 := by
    rw [show (m : ℝ) = ((k : ℝ) ^ 2) ^ 2 by simp [m]; ring, Real.sqrt_sq (sq_nonneg _)]
  have hsqrt2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  let B_val : ℝ := M₀ * (Real.log (m : ℝ) / √(m : ℝ)) * √2
  have hB0 : 0 < B_val := by
    dsimp only [B_val]
    exact mul_pos (mul_pos (by linarith) (div_pos (by linarith)
      (by rw [hsqrtm]; positivity))) (Real.sqrt_pos.mpr zero_lt_two)
  have hB4 : B_val ≤ 1 / 4 := by
    have hrate : Real.log (m : ℝ) / √(m : ℝ) ≤ 4 / (k : ℝ) := by
      rw [hsqrtm, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith
    have h1 : B_val ≤ M₀ * (4 / (k : ℝ)) * 2 := by
      dsimp only [B_val]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrate (by linarith)) hsqrt2
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : M₀ * (4 / (k : ℝ)) * 2 ≤ 1 / 4 := by
      rw [show M₀ * (4 / (k : ℝ)) * 2 = (8 * M₀) / (k : ℝ) by ring,
        div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    exact h1.trans h2
  obtain ⟨hP2, hA1, hA2, hxStar, _, hB2, hmeas, hσ, x_n, hx_n, hlt⟩ :=
    peeling_master hm1 hB0 hB4
  have hconc := h (peelingMeasure (2 ^ m)) hP2 hA1 hA2 hxStar hB2 hmeas hm3
    (Δ := 1 / 2) ⟨by norm_num, by norm_num⟩ x_n hx_n
  set β : ℝ := 2 - 1 / ((2 ^ m : ℕ) : ℝ)
  have hβ0 : 0 < β := (hasVarianceInequality_iff.mp hA2).2.1
  have hβ2 : β < 2 := (hasVarianceInequality_iff.mp hA2).2.2.1
  have hexp_nn : 0 ≤ β / (2 - β) := div_nonneg hβ0.le (sub_pos.mpr hβ2).le
  have hinv_sqrt : (1 : ℝ) / √(1 / 2 : ℝ) = √2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  have hle_rhs : (1 : ℝ) ^ (1 / (2 - β)) *
      (C * (Real.log (m : ℝ) / √(m : ℝ)) *
        (frechetStdDev (peelingMeasure (2 ^ m)) .star / √(1 / 2 : ℝ))) ^ (β / (2 - β)) ≤
      B_val ^ (β / (2 - β)) := by
    rw [Real.one_rpow, one_mul, hσ, hinv_sqrt]
    have hfactor_nn : 0 ≤ (Real.log (m : ℝ) / √(m : ℝ)) * √2 :=
      mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc (C * (Real.log (m : ℝ) / √(m : ℝ)) * √2) ^ (β / (2 - β))
        ≤ |C * (Real.log (m : ℝ) / √(m : ℝ)) * √2| ^ (β / (2 - β)) := rpow_le_abs_rpow _ _
      _ = (|C| * ((Real.log (m : ℝ) / √(m : ℝ)) * √2)) ^ (β / (2 - β)) := by
          rw [mul_assoc, abs_mul, abs_of_nonneg hfactor_nn]
      _ ≤ B_val ^ (β / (2 - β)) := by
          refine Real.rpow_le_rpow (mul_nonneg (abs_nonneg C) hfactor_nn) ?_ hexp_nn
          dsimp only [B_val]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left |C| 1) hfactor_nn
  have hmono : (Measure.pi fun _ : Fin m ↦ peelingMeasure (2 ^ m)).real
        {X : Fin m → PeelingSpace (2 ^ m) |
          peelingGrowth (2 ^ m) β (B_val ^ (2 * ((2 ^ m : ℕ) : ℝ))) (x_n X) .star ≤
            (1 : ℝ) ^ (1 / (2 - β)) *
              (C * (Real.log (m : ℝ) / √(m : ℝ)) *
                (frechetStdDev (peelingMeasure (2 ^ m)) .star / √(1 / 2 : ℝ))) ^ (β / (2 - β))} ≤
      (Measure.pi fun _ : Fin m ↦ peelingMeasure (2 ^ m)).real
        {X : Fin m → PeelingSpace (2 ^ m) |
          peelingGrowth (2 ^ m) β (B_val ^ (2 * ((2 ^ m : ℕ) : ℝ))) (x_n X) .star ≤
            B_val ^ (β / (2 - β))} :=
    measureReal_mono (fun X hX ↦ hX.trans hle_rhs)
  linarith [hconc.trans hmono]

/-- Refutation of any $\beta$-independent constant `C_{A, ζ}` in `\label{thm_inf_conv}`
(`Med-Mean-arXiv.tex:478-493`) over $\beta \in (0, 2)$:
1. Clipped `curvatureRate 1 n` at `A = 4, ζ = 1`.
2. Unclipped `Real.log n / √n` at `A = 4, ζ = 1` even restricted to `3 ≤ n`.
3. Full piecewise clipped statement `∀ A > 0, ζ > 0, ∃ C, ...` with `curvatureRate ζ n`.
4. Full piecewise literal statement `∀ A > 0, ζ > 0, ∃ C, ...` from `Med-Mean-arXiv.tex:478-493`.
-/
theorem not_thm_inf_conv_beta_indep_const :
    ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
        (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
        (_ : HasCurvatureEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
        (n : ℕ) [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * (C * curvatureRate 1 n *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) ∧
    ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
        {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
        (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
        (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
        (_ : HasCurvatureEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
        {n : ℕ} (_ : 3 ≤ n) {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
        (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
        1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
          K ^ (1 / (2 - β)) * (C * (Real.log (n : ℝ) / √(n : ℝ)) *
            (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) ∧
    ¬ (∀ {A ζ : ℝ}, 0 < A → 0 < ζ →
        ∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
          [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
          {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
          (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
          (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
          (_ : HasCurvatureEntropy P η xStar K β A ζ) (_ : ∀ x : M, Measurable (η x))
          (n : ℕ) [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
          (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
          1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
            K ^ (1 / (2 - β)) * (C * curvatureRate ζ n *
              (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) ∧
    ¬ (∀ {A ζ : ℝ}, 0 < A → 0 < ζ →
        ∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
          [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
          {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
          (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
          (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
          (_ : HasCurvatureEntropy P η xStar K β A ζ) (_ : ∀ x : M, Measurable (η x))
          (n : ℕ) [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
          (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
          1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
            K ^ (1 / (2 - β)) *
              (C * (if ζ < 1 then (1 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
                    else if ζ = 1 then Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
                    else (1 : ℝ) / (n : ℝ) ^ (1 / (2 * ζ))) *
                (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) := by
  have hclip : ¬ (∃ C : ℝ, ∀ {M : Type} [MetricSpace M] [CompleteSpace M]
      [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
      (P : Measure M) [IsProbabilityMeasure P] {η l : M → M → ℝ} {xStar : M} {K β : ℝ}
      (_ : HasFiniteDistanceMoment 2 P) (_ : HasQuadrupleInequality η l)
      (_ : HasVarianceInequality P η l xStar K β) (_ : IsGeneralFrechetMean P η xStar)
      (_ : HasCurvatureEntropy P η xStar K β 4 1) (_ : ∀ x : M, Measurable (η x))
      (n : ℕ) [NeZero n] {Δ : ℝ} (_ : Δ ∈ Set.Ioo (0 : ℝ) 1) (x_n : (Fin n → M) → M)
      (_ : ∀ X : Fin n → M, IsEmpiricalFrechetMean X η (x_n X)),
      1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | l (x_n X) xStar ≤
        K ^ (1 / (2 - β)) * (C * curvatureRate 1 n *
          (frechetStdDev P xStar / √Δ)) ^ (β / (2 - β))}) := by
    rintro ⟨C, h⟩
    refine not_thm_inf_conv_zeta_one_ge_three ⟨C, ?_⟩
    intro M _ _ _ _ _ P _ η l xStar K β hP2 hA1 hA2 hxStar hB2 hm n hn3 Δ hΔ x_n hx_n
    have : NeZero n := ⟨by omega⟩
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      have hlt : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n))
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlt
    have hrate : curvatureRate 1 n = Real.log (n : ℝ) / √(n : ℝ) := by
      rw [curvatureRate_one, max_eq_right hlog1]
    simpa only [hrate] using h P hP2 hA1 hA2 hxStar hB2 hm n hΔ x_n hx_n
  refine ⟨hclip, not_thm_inf_conv_zeta_one_ge_three,
    fun hall ↦ hclip (hall (A := 4) (ζ := 1) (by norm_num) one_pos),
    fun hall ↦ ?_⟩
  obtain ⟨C, hC⟩ := hall (A := 4) (ζ := 1) (by norm_num) one_pos
  refine not_thm_inf_conv_zeta_one_ge_three ⟨C, ?_⟩
  intro M _ _ _ _ _ P _ η l xStar K β hP2 hA1 hA2 hxStar hB2 hm n hn3 Δ hΔ x_n hx_n
  have : NeZero n := ⟨by omega⟩
  have h1 : (if (1 : ℝ) < 1 then (1 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
      else if (1 : ℝ) = 1 then Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
      else (1 : ℝ) / (n : ℝ) ^ (1 / (2 * (1 : ℝ)))) =
      Real.log (n : ℝ) / √(n : ℝ) := by
    simp [Real.sqrt_eq_rpow]
  have hC' := hC P hP2 hA1 hA2 hxStar hB2 hm n hΔ x_n hx_n
  rw [h1] at hC'
  exact hC'

end Papers.arxiv_2211_17155
