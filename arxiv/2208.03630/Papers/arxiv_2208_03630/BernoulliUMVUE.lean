module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.Factorization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2208_03630.BernoulliAndNormalExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bernoulli Family UMVUE Optimality, Generalized-Estimator Membership, and Sufficiency

Continuation of Section 7.1 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and
Fisher Information Bounds* (split from `Papers.arxiv_2208_03630.BernoulliAndNormalExamples`):

- **Completeness and UMVUE uniqueness**: uniqueness of the extended Binomial MLE
  $\tilde{p}(y) = y / n$ and of the UMVUE $\tilde{\xi}(y) = \frac{y(y - 1)}{n(n - 1)}$ among
  unbiased estimators on $\{0, 1, \dots, n\}$.
- **Full-sample Lehmann–Scheffé optimality**: variance optimality over all full-sample
  estimators $T : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ under $n$ i.i.d.
  $\mathrm{Bernoulli}(p)$ trials (`bernoulli_umvue_of_eq_integral`,
  `extendedBernoulliMLE_umvue_pi`, `umvueSq_umvue_pi`).
- **Generalized-estimator membership**: `pointToGen` images of $u_1(y) = y$, $u_2(y) = y(y - 1)$,
  and $u_3(y) = y^2$ belong to $\mathcal{G}$ on $(0, 1)$.
- **Canonical sufficiency vs. $\Lambda$-inefficiency**: measure-theoretic sufficiency
  (`ProbabilityTheory.IsSufficientStatistic`) of $u_1$ and $u_3$ on the i.i.d. Bernoulli sample
  space, and the contrast between sufficiency and strict $\Lambda$-inefficiency of $u_3$
  (`u3_sufficient_not_lambdaEfficient`, `u3_sufficient_statistic_not_lambdaEfficient`).

## Main declarations

- `extendedBernoulliMLE_unique_unbiased`, `umvueSq_unique_unbiased`,
  `bernoulli_umvue_of_eq_integral`, `extendedBernoulliMLE_umvue_pi`, `umvueSq_umvue_pi`.
- `pointToGen_u1_isGenEstimator`, `pointToGen_u2_isGenEstimator`, `pointToGen_u3_isGenEstimator`.
- `isSufficientStatistic_u1_bernoulli`, `isSufficientStatistic_u3_bernoulli`,
  `u3_sufficient_not_lambdaEfficient`, `u3_sufficient_statistic_not_lambdaEfficient`.

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630, Section 7.1.2).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2208_03630

/-! ### Section 7.1.2: UMVUE Uniqueness and Full-Sample Lehmann–Scheffé Optimality -/

section BernoulliUMVUE

/-- Uniqueness of the extended Binomial MLE $\tilde{p}(y) = y / n$ among all unbiased
estimators of $p$ on $\{0, 1, \dots, n\}$ for $n > 0$, by completeness of the Binomial family
(`binomialRealMeasure_complete`). -/
theorem extendedBernoulliMLE_unique_unbiased {n : ℕ} (hn : 0 < n) {u : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∫ y, u y ∂(binomialRealMeasure n p) = p) :
    ∀ k ≤ n, u (k : ℝ) = extendedBernoulliMLE n (k : ℝ) := by
  have hzero : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y, (u y - extendedBernoulliMLE n y) ∂(binomialRealMeasure n p) = 0 := by
    intro p hp
    rw [integral_sub (integrable_binomialRealMeasure n p u)
      (integrable_binomialRealMeasure n p (extendedBernoulliMLE n)),
      hu p hp, integral_extendedBernoulliMLE hn ⟨hp.1.le, hp.2.le⟩, sub_self]
  intro k hk
  exact sub_eq_zero.mp (binomialRealMeasure_complete hzero k hk)

/-- Uniqueness of the UMVUE $\tilde{\xi}(y) = \frac{y(y - 1)}{n(n - 1)}$ among all unbiased
estimators of $p^2$ on $\{0, 1, \dots, n\}$ for $n \ge 2$, by completeness of the Binomial
family (`binomialRealMeasure_complete`). -/
theorem umvueSq_unique_unbiased {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∫ y, u y ∂(binomialRealMeasure n p) = p ^ 2) :
    ∀ k ≤ n, u (k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let g : ℝ → ℝ := fun y ↦ y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  have hzero : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y, (u y - g y) ∂(binomialRealMeasure n p) = 0 := by
    intro p hp
    rw [integral_sub (integrable_binomialRealMeasure n p u)
      (integrable_binomialRealMeasure n p g),
      hu p hp, integral_umvueSq hn ⟨hp.1.le, hp.2.le⟩, sub_self]
  intro k hk
  exact sub_eq_zero.mp (binomialRealMeasure_complete hzero k hk)

private def boolCount (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

private def boolSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then (1 : ℝ) else 0

private lemma boolSum_eq_natCast (n : ℕ) (x : Fin n → Bool) :
    boolSum n x = (boolCount n x : ℝ) := by
  simp only [boolSum, boolCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp

private lemma boolCount_le (n : ℕ) (x : Fin n → Bool) : boolCount n x ≤ n := by
  have hle : ∑ i : Fin n, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
    Finset.sum_le_sum fun i _ ↦ by cases x i <;> simp
  simpa [boolCount] using hle

private noncomputable def iidBernoulliMeasure (n : ℕ) (p : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p

private lemma iidBernoulliMeasure_real_singleton (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : Fin n → Bool) :
    (iidBernoulliMeasure n p).real {x} = p ^ (boolCount n x) * (1 - p) ^ (n - boolCount n x) := by
  have hprob1 := InformationTheory.isProbabilityMeasure_bernoulliParamMeasure hp
  rw [measureReal_def, iidBernoulliMeasure, Measure.pi_singleton]
  have hfac : ∀ i : Fin n,
      InformationTheory.bernoulliParamMeasure p {x i} =
        ENNReal.ofReal (if x i then p else 1 - p) := fun i ↦ by cases x i <;> simp
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ if x i then p else 1 - p := fun i _ ↦ by
    cases x i <;> [exact sub_nonneg.mpr hp.2; exact hp.1]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card = boolCount n x := by
    simp only [boolCount, Finset.card_filter]
  have hcard_not : (Finset.univ.filter (fun i : Fin n ↦ ¬(x i = true))).card =
      n - boolCount n x := by
    have hsum := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i ↦ x i = true)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hsum
    omega
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.prod_nonneg hnn),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard, hcard_not]

private def boolFiber (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x ↦ boolCount n x = k)

private def boolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i ↦ x i = true)
  invFun s := fun i ↦ decide (i ∈ s)
  left_inv x := by ext i; cases h : x i <;> simp [h]
  right_inv s := by ext i; simp

private lemma boolEquivFinset_card (n : ℕ) (x : Fin n → Bool) :
    (boolEquivFinset n x).card = boolCount n x := by
  change (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card =
    ∑ i : Fin n, if x i then (1 : ℕ) else 0
  simp only [Finset.card_filter]

private lemma card_boolFiber (n k : ℕ) : (boolFiber n k).card = n.choose k := by
  have hbij : (boolFiber n k).card = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ boolEquivFinset n x) ?_ (fun _ _ _ _ h ↦
      (boolEquivFinset n).injective h) ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (boolEquivFinset_card n x).trans (Finset.mem_filter.mp hx).2⟩
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨(boolEquivFinset n).symm s, ?_, (boolEquivFinset n).apply_symm_apply s⟩
      change (boolEquivFinset n).symm s ∈ Finset.univ.filter (fun x ↦ boolCount n x = k)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        have hc := boolEquivFinset_card n ((boolEquivFinset n).symm s)
        rwa [(boolEquivFinset n).apply_symm_apply s, hs.2, eq_comm] at hc⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def fiberAvg (n : ℕ) (T : (Fin n → Bool) → ℝ) (y : ℝ) : ℝ :=
  (∑ x ∈ boolFiber n (Nat.floor y), T x) / (n.choose (Nat.floor y) : ℝ)

private lemma fiberAvg_natCast (n : ℕ) (T : (Fin n → Bool) → ℝ) (k : ℕ) :
    fiberAvg n T (k : ℝ) = (∑ x ∈ boolFiber n k, T x) / (n.choose k : ℝ) := by
  simp only [fiberAvg, Nat.floor_natCast]

private lemma integral_iidBernoulliMeasure_eq_fiberAvg (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (T : (Fin n → Bool) → ℝ) :
    ∫ x, T x ∂(iidBernoulliMeasure n p) = ∫ y, fiberAvg n T y ∂(binomialRealMeasure n p) := by
  have hprob1 := InformationTheory.isProbabilityMeasure_bernoulliParamMeasure hp
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure n p) := by
    dsimp [iidBernoulliMeasure]; infer_instance
  rw [MeasureTheory.integral_fintype (Integrable.of_finite), integral_binomialRealMeasure n hp]
  simp_rw [smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun x (_ : x ∈ Finset.univ) ↦ Finset.mem_Iic.mpr (boolCount_le n x))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_Iic.mp hk)).ne'
  have hterm : ∀ x ∈ boolFiber n k,
      (iidBernoulliMeasure n p).real {x} * T x = (p ^ k * (1 - p) ^ (n - k)) * T x := fun x hx ↦ by
    rw [iidBernoulliMeasure_real_singleton n hp x, (Finset.mem_filter.mp hx).2]
  change ∑ x ∈ boolFiber n k, (iidBernoulliMeasure n p).real {x} * T x = _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fiberAvg_natCast]
  field_simp [hchoose_ne]

/-- **Lehmann–Scheffé UMVUE theorem for i.i.d. Bernoulli trials**: if `g : ℝ → ℝ` and
`T : (Fin n → Bool) → ℝ` have equal expectations for all $p \in (0, 1)$ under $n$ i.i.d.
$\mathrm{Bernoulli}(p)$ trials, then `fun x ↦ g (∑ i, if x i then 1 else 0)` agrees with the
conditional expectation of `T` given the sufficient count $Y = \sum_{i=1}^n X_i$ on
$\{0, 1, \dots, n\}$ and attains minimum variance at every $p \in [0, 1]$. -/
theorem bernoulli_umvue_of_eq_integral {n : ℕ} (g : ℝ → ℝ) {T : (Fin n → Bool) → ℝ}
    (heq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) =
        ∫ y, g y ∂(binomialRealMeasure n p))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance
        (fun x : Fin n → Bool ↦ g (∑ i : Fin n, if x i then (1 : ℝ) else 0))
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) ≤
      ProbabilityTheory.variance T
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) := by
  have hfg : ∀ k ≤ n, fiberAvg n T (k : ℝ) = g (k : ℝ) := by
    have hzero : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        ∫ y, (fiberAvg n T y - g y) ∂(binomialRealMeasure n q) = 0 := fun q hq ↦ by
      rw [integral_sub (integrable_binomialRealMeasure n q _)
        (integrable_binomialRealMeasure n q _),
        ← integral_iidBernoulliMeasure_eq_fiberAvg n ⟨hq.1.le, hq.2.le⟩ T]
      exact sub_eq_zero.mpr (heq q hq)
    exact fun k hk ↦ sub_eq_zero.mp (binomialRealMeasure_complete hzero k hk)
  have hprob1 := InformationTheory.isProbabilityMeasure_bernoulliParamMeasure hp
  let μ : Measure (Fin n → Bool) := iidBernoulliMeasure n p
  have hprob : IsProbabilityMeasure μ := by dsimp [μ, iidBernoulliMeasure]; infer_instance
  let G : (Fin n → Bool) → ℝ := fun x ↦ g (boolSum n x)
  change ProbabilityTheory.variance G μ ≤ ProbabilityTheory.variance T μ
  have hGx : ∀ x : Fin n → Bool, G x = fiberAvg n T (boolCount n x : ℝ) := fun x ↦ by
    dsimp [G]; rw [boolSum_eq_natCast]; exact (hfg (boolCount n x) (boolCount_le n x)).symm
  have hm_eq : ∫ x, T x ∂μ = ∫ x, G x ∂μ := by
    have hmap : ∫ x, G x ∂μ = ∫ y, g y ∂(binomialRealMeasure n p) := by
      rw [MeasureTheory.integral_fintype (Integrable.of_finite), integral_binomialRealMeasure n hp]
      simp_rw [smul_eq_mul]
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun x (_ : x ∈ Finset.univ) ↦ Finset.mem_Iic.mpr (boolCount_le n x))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : ∀ x ∈ boolFiber n k,
          μ.real {x} * G x = (p ^ k * (1 - p) ^ (n - k)) * g k := fun x hx ↦ by
        have hxk : boolCount n x = k := (Finset.mem_filter.mp hx).2
        have hμ : μ.real {x} = p ^ k * (1 - p) ^ (n - k) := by
          dsimp [μ]; rw [iidBernoulliMeasure_real_singleton n hp x, hxk]
        rw [hμ, show G x = g k from by dsimp [G]; rw [boolSum_eq_natCast, hxk]]
      change ∑ x ∈ boolFiber n k, μ.real {x} * G x = _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_boolFiber, nsmul_eq_mul]
      ring
    have hg_int : ∫ y, g y ∂(binomialRealMeasure n p) =
        ∫ y, fiberAvg n T y ∂(binomialRealMeasure n p) := by
      rw [integral_binomialRealMeasure n hp, integral_binomialRealMeasure n hp]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hfg k (Finset.mem_Iic.mp hk)]
    rw [hmap, hg_int]
    exact integral_iidBernoulliMeasure_eq_fiberAvg n hp T
  rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
    ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable]
  have hm_T : ∫ x, T x ∂μ = ∫ x, G x ∂μ := hm_eq
  rw [hm_T]
  set m : ℝ := ∫ x, G x ∂μ
  have hpyth : (fun x : Fin n → Bool ↦ (T x - m) ^ 2) =
      fun x ↦ ((G x - m) ^ 2 + (T x - G x) ^ 2) + 2 * ((G x - m) * (T x - G x)) := by
    ext x; ring
  have hcross : ∫ x, (G x - m) * (T x - G x) ∂μ = 0 := by
    rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
    simp_rw [smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun x (_ : x ∈ Finset.univ) ↦ Finset.mem_Iic.mpr (boolCount_le n x))]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_Iic.mp hk)).ne'
    have hterm : ∀ x ∈ boolFiber n k,
        μ.real {x} * ((G x - m) * (T x - G x)) =
          ((p ^ k * (1 - p) ^ (n - k)) * (fiberAvg n T (k : ℝ) - m)) *
            (T x - fiberAvg n T (k : ℝ)) := fun x hx ↦ by
      have hxk : boolCount n x = k := (Finset.mem_filter.mp hx).2
      have hμ : μ.real {x} = p ^ k * (1 - p) ^ (n - k) := by
        dsimp [μ]; rw [iidBernoulliMeasure_real_singleton n hp x, hxk]
      rw [hμ, show G x = fiberAvg n T (k : ℝ) from by rw [hGx x, hxk]]
      ring
    change ∑ x ∈ boolFiber n k, μ.real {x} * ((G x - m) * (T x - G x)) = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      card_boolFiber, nsmul_eq_mul, fiberAvg_natCast]
    have hsub0 : (∑ x ∈ boolFiber n k, T x) -
        (n.choose k : ℝ) * ((∑ x ∈ boolFiber n k, T x) / (n.choose k : ℝ)) = 0 := by
      field_simp [hchoose_ne]; ring
    rw [hsub0, mul_zero]
  have hadd1 : (∫ x, ((G x - m) ^ 2 + (T x - G x) ^ 2) + 2 * ((G x - m) * (T x - G x)) ∂μ) =
      (∫ x, (G x - m) ^ 2 + (T x - G x) ^ 2 ∂μ) + ∫ x, 2 * ((G x - m) * (T x - G x)) ∂μ :=
    integral_add (Integrable.of_finite.add Integrable.of_finite) (Integrable.of_finite.const_mul 2)
  have hadd2 : (∫ x, (G x - m) ^ 2 + (T x - G x) ^ 2 ∂μ) =
      (∫ x, (G x - m) ^ 2 ∂μ) + ∫ x, (T x - G x) ^ 2 ∂μ :=
    integral_add Integrable.of_finite Integrable.of_finite
  rw [hpyth, hadd1, hadd2, integral_const_mul, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg _)

/-- Full-sample Lehmann–Scheffé UMVUE optimality of the extended MLE $\tilde{p} = Y / n$:
for $n > 0$, among all estimators $T : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$
that are unbiased for $p$ on $(0, 1)$ under $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials,
$\tilde{p}(\sum_{i=1}^n X_i)$ achieves minimum variance at every $p \in [0, 1]$. -/
theorem extendedBernoulliMLE_umvue_pi {n : ℕ} (hn : 0 < n) {T : (Fin n → Bool) → ℝ}
    (hT : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) = p)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance
        (fun x : Fin n → Bool ↦
          extendedBernoulliMLE n (∑ i : Fin n, if x i then (1 : ℝ) else 0))
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) ≤
      ProbabilityTheory.variance T
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) := by
  refine bernoulli_umvue_of_eq_integral (extendedBernoulliMLE n) (fun q hq ↦ ?_) hp
  rw [hT q hq, integral_extendedBernoulliMLE hn ⟨hq.1.le, hq.2.le⟩]

/-- Full-sample Lehmann–Scheffé UMVUE optimality of $\tilde{\xi} = \frac{Y(Y - 1)}{n(n - 1)}$:
for $n \ge 2$, among all estimators $T : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$
that are unbiased for $p^2$ on $(0, 1)$ under $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials,
$\tilde{\xi}(\sum_{i=1}^n X_i)$ achieves minimum variance at every $p \in [0, 1]$. -/
theorem umvueSq_umvue_pi {n : ℕ} (hn : 2 ≤ n) {T : (Fin n → Bool) → ℝ}
    (hT : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) = p ^ 2)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance
        (fun x : Fin n → Bool ↦
          let y : ℝ := ∑ i : Fin n, if x i then (1 : ℝ) else 0
          y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1)))
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) ≤
      ProbabilityTheory.variance T
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p) := by
  refine bernoulli_umvue_of_eq_integral
    (fun y : ℝ ↦ y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1))) (fun q hq ↦ ?_) hp
  rw [hT q hq, integral_umvueSq hn ⟨hq.1.le, hq.2.le⟩]

/-! ### Generalized-Estimator Membership for $u_1, u_2, u_3$ and Canonical Sufficiency -/

private lemma continuousAt_integral_binomialRealMeasure (n : ℕ) (f : ℝ → ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun s ↦ ∫ y, f y ∂(binomialRealMeasure n s)) p := by
  have hev : (fun s ↦ ∫ y, f y ∂(binomialRealMeasure n s)) =ᶠ[𝓝 p]
      fun s ↦ ∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * s ^ k * (1 - s) ^ (n - k)) * f (k : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with s hs
    exact integral_binomialRealMeasure n ⟨hs.1.le, hs.2.le⟩ f
  refine ContinuousAt.congr ?_ hev.symm
  have hcont : Continuous
      (fun s : ℝ ↦ ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * s ^ k * (1 - s) ^ (n - k)) * f (k : ℝ)) := by
    fun_prop
  exact hcont.continuousAt

private lemma hasDerivAt_meanFunc_u1 (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z)) (n : ℝ) p := by
  have hev : meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * t := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    rw [meanFunc_apply]
    exact integral_binomialRealMeasure_id ⟨ht.1.le, ht.2.le⟩
  exact (((hasDerivAt_id' p).const_mul (n : ℝ)).congr_deriv (mul_one _)).congr_of_eventuallyEq hev

private lemma hasDerivAt_meanFunc_u2 (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z * (z - 1)))
      (2 * (n : ℝ) * ((n : ℝ) - 1) * p) p := by
  have hev : meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z * (z - 1)) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    rw [meanFunc_apply]
    exact integral_binomialRealMeasure_fallingTwo ⟨ht.1.le, ht.2.le⟩
  exact (((hasDerivAt_pow 2 p).const_mul ((n : ℝ) * ((n : ℝ) - 1))).congr_deriv
    (by ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_meanFunc_u3 (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z ^ 2))
      ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * p)) p := by
  have hev : meanFunc (binomialRealMeasure n) (fun z : ℝ ↦ z ^ 2) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    rw [meanFunc_apply]
    exact integral_binomialRealMeasure_sq ⟨ht.1.le, ht.2.le⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) p :=
    ((hasDerivAt_id' p).const_mul (n : ℝ)).congr_deriv (mul_one _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * t ^ 2)
      (2 * (n : ℝ) * ((n : ℝ) - 1) * p) p :=
    ((hasDerivAt_pow 2 p).const_mul ((n : ℝ) * ((n : ℝ) - 1))).congr_deriv (by ring)
  exact ((hd1.fun_add hd2).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- For $n > 0$, the generalized estimator induced by $u_1(y) = y$ belongs to $\mathcal{G}$ on
$(0, 1)$. -/
theorem pointToGen_u1_isGenEstimator {n : ℕ} (hn : 0 < n) :
    IsGenEstimator (binomialRealMeasure n) (Set.Ioo 0 1)
      (binomialScoreFun n) (pointToGen (binomialRealMeasure n) (fun z : ℝ ↦ z)) := by
  refine pointToGen_isGenEstimator isOpen_Ioo (binomialScore n)
    (fun _ hp ↦ hasScoreAt_binomialRealMeasure hn hp)
    (fun p _ ↦ (coeFn_binomialScore n p).symm)
    (by fun_prop)
    (fun _ _ ↦ Eventually.of_forall fun s ↦ memLp_binomialRealMeasure n s _)
    (fun _ hp ↦ continuousAt_integral_binomialRealMeasure n _ hp)
    (fun _ hp ↦ (hasDerivAt_meanFunc_u1 n hp).differentiableAt.differentiableWithinAt)
    (fun _ hp ↦ ?_)
  rw [(hasDerivAt_meanFunc_u1 n hp).deriv]
  exact Nat.cast_nonneg n

/-- For $n \ge 2$, the generalized estimator induced by $u_2(y) = y(y - 1)$ belongs to
$\mathcal{G}$ on $(0, 1)$. -/
theorem pointToGen_u2_isGenEstimator {n : ℕ} (hn : 2 ≤ n) :
    IsGenEstimator (binomialRealMeasure n) (Set.Ioo 0 1)
      (binomialScoreFun n) (pointToGen (binomialRealMeasure n) (fun z : ℝ ↦ z * (z - 1))) := by
  have hn_pos : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine pointToGen_isGenEstimator isOpen_Ioo (binomialScore n)
    (fun _ hp ↦ hasScoreAt_binomialRealMeasure hn_pos hp)
    (fun p _ ↦ (coeFn_binomialScore n p).symm)
    (by fun_prop)
    (fun _ _ ↦ Eventually.of_forall fun s ↦ memLp_binomialRealMeasure n s _)
    (fun _ hp ↦ continuousAt_integral_binomialRealMeasure n _ hp)
    (fun _ hp ↦ (hasDerivAt_meanFunc_u2 n hp).differentiableAt.differentiableWithinAt)
    (fun p hp ↦ ?_)
  rw [(hasDerivAt_meanFunc_u2 n hp).deriv]
  have h1 : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  exact mul_nonneg h1 hp.1.le

/-- For $n \ge 2$, the generalized estimator induced by $u_3(y) = y^2$ belongs to $\mathcal{G}$ on
$(0, 1)$. -/
theorem pointToGen_u3_isGenEstimator {n : ℕ} (hn : 2 ≤ n) :
    IsGenEstimator (binomialRealMeasure n) (Set.Ioo 0 1)
      (binomialScoreFun n) (pointToGen (binomialRealMeasure n) (fun z : ℝ ↦ z ^ 2)) := by
  have hn_pos : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine pointToGen_isGenEstimator isOpen_Ioo (binomialScore n)
    (fun _ hp ↦ hasScoreAt_binomialRealMeasure hn_pos hp)
    (fun p _ ↦ (coeFn_binomialScore n p).symm)
    (by fun_prop)
    (fun _ _ ↦ Eventually.of_forall fun s ↦ memLp_binomialRealMeasure n s _)
    (fun _ hp ↦ continuousAt_integral_binomialRealMeasure n _ hp)
    (fun _ hp ↦ (hasDerivAt_meanFunc_u3 n hp).differentiableAt.differentiableWithinAt)
    (fun p hp ↦ ?_)
  rw [(hasDerivAt_meanFunc_u3 n hp).deriv]
  have h1 : 0 ≤ 1 + 2 * ((n : ℝ) - 1) * p := by nlinarith [hp.1]
  exact mul_nonneg (Nat.cast_nonneg n) h1

/-- Canonical measure-theoretic sufficiency of $u_1(x) = \sum_{i=1}^n X_i$ for $n$ i.i.d.
$\mathrm{Bernoulli}(p)$ trials ($p \in (0, 1)$). -/
theorem isSufficientStatistic_u1_bernoulli (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Set.Ioo (0 : ℝ) 1 ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p.1)
      (fun x : Fin n → Bool ↦ ∑ i : Fin n, if x i then (1 : ℝ) else 0) :=
  isSufficientStatistic_boolSum_bernoulli n

/-- Canonical measure-theoretic sufficiency of $u_3(x) = (\sum_{i=1}^n X_i)^2$ for $n$ i.i.d.
$\mathrm{Bernoulli}(p)$ trials ($p \in (0, 1)$). -/
theorem isSufficientStatistic_u3_bernoulli (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Set.Ioo (0 : ℝ) 1 ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p.1)
      (fun x : Fin n → Bool ↦ (∑ i : Fin n, if x i then (1 : ℝ) else 0) ^ 2) :=
  isSufficientStatistic_boolSum_sq_bernoulli n

/-- Sufficiency vs. $\Lambda$-efficiency for $u_3(y) = y^2$: the map $k \mapsto k^2$ is
injective on $\mathbb{N}$ (so $y^2$ determines the sufficient count $y \in \{0, 1, \dots, n\}$
uniquely), whereas for $n \ge 2$ and every $p \in (0, 1)$, its $\Lambda$-efficiency is
strictly less than $1$. -/
theorem u3_sufficient_not_lambdaEfficient :
    Set.InjOn (fun k : ℕ ↦ (k : ℝ) ^ 2) Set.univ ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
        InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
          (fun y : ℝ ↦ y ^ 2) p < 1 := by
  refine ⟨fun a _ b _ hab ↦ ?_, fun {_} hn {_} hp ↦ ?_⟩
  · exact Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp hab)
  · have h := bernoulli_umvue_efficiency_ordering hn hp
    exact h.2.2.1.trans_eq h.2.2.2

/-- Measure-theoretic sufficiency vs. $\Lambda$-inefficiency for $u_3$: for $n \ge 2$ and every
$p \in (0, 1)$, the squared count $(\sum_{i=1}^n X_i)^2$ is a sufficient statistic for the i.i.d.
$\mathrm{Bernoulli}(p)$ family, yet its $\Lambda$-efficiency is strictly less than $1$. -/
theorem u3_sufficient_statistic_not_lambdaEfficient (n : ℕ) (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.IsSufficientStatistic
      (fun q : Set.Ioo (0 : ℝ) 1 ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure q.1)
      (fun x : Fin n → Bool ↦ (∑ i : Fin n, if x i then (1 : ℝ) else 0) ^ 2) ∧
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y ^ 2) p < 1 :=
  ⟨isSufficientStatistic_u3_bernoulli n, u3_sufficient_not_lambdaEfficient.2 hn hp⟩

end BernoulliUMVUE

end Papers.arxiv_2208_03630
