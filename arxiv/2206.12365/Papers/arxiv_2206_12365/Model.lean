module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pearce, Elena A. Erosheva, "On the
   validity of bootstrap uncertainty estimates in the Mallows-Binomial model", arXiv:2206.12365,
   https://arxiv.org/abs/2206.12365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Mallows
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Independence.InfinitePi

/-!
# Mallows--Binomial Consensus Ranking, Joint Distribution, and Log-Likelihood

Formalizes Sections 2.1--2.2 of Pearce and Erosheva (2022), *On the validity of bootstrap
uncertainty estimates in the Mallows-Binomial model*, `arXiv:2206.12365`, in Lean with standard
axioms.

## Main declarations

- `consensusRanking`, `strictMono_comp_consensusRanking_of_pairwise`, `consensusRanking_inv_lt_iff`,
  `exists_ball_consensusRanking_eq`: consensus ranking $\pi_p$ and local constancy.
- `MallowsBinomialSample`, `mallowsBinomialMeasure`, `mallowsBinomialSampleMeasure`,
  `mallowsBinomialInfiniteMeasure`: single-judge, finite-sample, and i.i.d. laws.
- `avgKendallDist`, `avgRating`, `fixedOrderLogLikCriterion`, `logLikCriterion`,
  `fixedOrderScaledLikelihood`, `scaledLikelihood`: sample averages, log-likelihood criterion
  $f_{(X,\Pi)_I}(p, 	heta)$, and boundary-regular scaled likelihood.

## Source correspondence

- `ms.tex`, §2.1 (lines 72--77) and §3.1 (lines 125--127):
  `consensusRanking` and `exists_ball_consensusRanking_eq`.
- `ms.tex`, §2.2 (lines 79--108): `mallowsBinomialMeasure`,
  `mallowsBinomialSampleMeasure`, `logLikCriterion`, and `scaledLikelihood`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_12365

/-! ### 1. Consensus Ranking and Local Constancy -/

section ConsensusRanking

/-- Consensus ranking $\pi_p \in \mathfrak{S}_J$ ordering items by nondecreasing quality. -/
noncomputable def consensusRanking {J : ℕ} (p : Fin J → ℝ) : Equiv.Perm (Fin J) :=
  Tuple.sort p

/-- Definitional unfolding of `consensusRanking`. -/
theorem consensusRanking_def {J : ℕ} (p : Fin J → ℝ) : consensusRanking p = Tuple.sort p := by
  rw [consensusRanking]

/-- The quality vector composed with its consensus ranking is monotone nondecreasing. -/
theorem monotone_comp_consensusRanking {J : ℕ} (p : Fin J → ℝ) :
    Monotone (p ∘ consensusRanking p) := Tuple.monotone_sort p

/-- When `p` has pairwise distinct entries, `p ∘ consensusRanking p` is strictly monotone. -/
theorem strictMono_comp_consensusRanking_of_pairwise {J : ℕ} {p : Fin J → ℝ}
    (hp : Pairwise fun j k ↦ p j ≠ p k) : StrictMono (p ∘ consensusRanking p) :=
  (monotone_comp_consensusRanking p).strictMono_of_injective
    (Function.Injective.comp (fun j k hjk ↦ by by_contra hne; exact hp hne hjk)
      (consensusRanking p).injective)

/-- For tie-free `p`, `(consensusRanking p)⁻¹ j < (consensusRanking p)⁻¹ k ↔ p j < p k`. -/
theorem consensusRanking_inv_lt_iff {J : ℕ} {p : Fin J → ℝ}
    (hp : Pairwise fun j k ↦ p j ≠ p k) (j k : Fin J) :
    (consensusRanking p)⁻¹ j < (consensusRanking p)⁻¹ k ↔ p j < p k := by
  simpa [Function.comp_apply] using ((strictMono_comp_consensusRanking_of_pairwise hp).lt_iff_lt
    (a := (consensusRanking p)⁻¹ j) (b := (consensusRanking p)⁻¹ k)).symm

/-- If `p` has pairwise distinct entries and `p ∘ σ` is monotone, then `consensusRanking p = σ`. -/
theorem consensusRanking_eq_of_monotone_of_pairwise {J : ℕ} {p : Fin J → ℝ}
    {σ : Equiv.Perm (Fin J)} (hp : Pairwise fun j k ↦ p j ≠ p k) (hmono : Monotone (p ∘ σ)) :
    consensusRanking p = σ := by
  have hinj : Function.Injective p := fun j k hjk ↦ by by_contra hne; exact hp hne hjk
  symm; rw [consensusRanking_def, Tuple.eq_sort_iff]
  exact ⟨hmono, fun _ _ _ hEq ↦ by rw [σ.injective (hinj hEq)]⟩

/-- Concrete example: for $p = [0.3, 0.2, 0.1]^T$, $\pi_p = \mathrm{rev}$. -/
theorem consensusRanking_example_fin3 :
    consensusRanking (![0.3, 0.2, 0.1] : Fin 3 → ℝ) = Fin.revPerm ∧
      consensusRanking (![0.3, 0.2, 0.1] : Fin 3 → ℝ) 0 = 2 ∧
      consensusRanking (![0.3, 0.2, 0.1] : Fin 3 → ℝ) 1 = 1 ∧
      consensusRanking (![0.3, 0.2, 0.1] : Fin 3 → ℝ) 2 = 0 := by
  have hp : Pairwise fun j k ↦
      (![0.3, 0.2, 0.1] : Fin 3 → ℝ) j ≠ (![0.3, 0.2, 0.1] : Fin 3 → ℝ) k := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num
  have hmono : Monotone ((![0.3, 0.2, 0.1] : Fin 3 → ℝ) ∘ (Fin.revPerm : Equiv.Perm (Fin 3))) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [Fin.revPerm]
  have hEq := consensusRanking_eq_of_monotone_of_pairwise hp hmono
  refine ⟨hEq, ?_, ?_, ?_⟩ <;> simp [hEq, Fin.revPerm]

/-- Local constancy of `consensusRanking` on an open ball around any tie-free vector `p₀`. -/
theorem exists_ball_consensusRanking_eq {J : ℕ} {p₀ : Fin J → ℝ}
    (hp₀ : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
      consensusRanking p = consensusRanking p₀ ∧ Pairwise fun j k ↦ p j ≠ p k := by
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ q : Fin J × Fin J, p₀ q.1 < p₀ q.2 → p q.1 < p q.2 := by
    rw [Filter.eventually_all]; intro q
    by_cases hlt : p₀ q.1 < p₀ q.2
    · filter_upwards [(continuous_apply q.1).continuousAt.eventually_lt
        (continuous_apply q.2).continuousAt hlt] with p hp _ using hp
    · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hlt
  obtain ⟨ε, hε_pos, hε⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  refine ⟨ε, hε_pos, fun p hp ↦ ?_⟩
  have hlt_pres : ∀ j k : Fin J, p₀ j < p₀ k → p j < p k := fun j k hjk ↦ hε hp (j, k) hjk
  have hpw : Pairwise fun j k ↦ p j ≠ p k := fun j k hjk ↦
    (lt_or_gt_of_ne (hp₀ hjk)).elim (fun h ↦ (hlt_pres j k h).ne) fun h ↦ (hlt_pres k j h).ne'
  have hmono : Monotone (p ∘ consensusRanking p₀) := fun a b hab ↦ hab.eq_or_lt.elim
    (fun h ↦ by rw [h]) fun h ↦
      (hlt_pres _ _ (strictMono_comp_consensusRanking_of_pairwise hp₀ h)).le
  exact ⟨consensusRanking_eq_of_monotone_of_pairwise hpw hmono, hpw⟩

end ConsensusRanking

/-! ### 2. Mallows--Binomial Joint Distribution and Likelihood -/

section MallowsBinomialModel

/-- A single judge's Mallows--Binomial observation: $J$ ratings and a ranking
$\pi \in \mathfrak{S}_J$. -/
abbrev MallowsBinomialSample (J : ℕ) := (Fin J → ℕ) × Equiv.Perm (Fin J)

/-- Clamp a real number onto `unitInterval = Set.Icc (0 : ℝ) 1`. -/
noncomputable def clampUnitInterval (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one t

/-- Definitional unfolding of `clampUnitInterval`. -/
theorem clampUnitInterval_def (t : ℝ) :
    clampUnitInterval t = Set.projIcc 0 1 zero_le_one t := by rw [clampUnitInterval]

/-- When `t ∈ Set.Icc (0 : ℝ) 1`, `(clampUnitInterval t : ℝ) = t`. -/
theorem clampUnitInterval_coe_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitInterval t : ℝ) = t := by
  rw [clampUnitInterval_def, Set.projIcc_of_mem zero_le_one ht]

/-- Single-judge Mallows--Binomial probability measure on `MallowsBinomialSample J`. -/
noncomputable def mallowsBinomialMeasure (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    Measure (MallowsBinomialSample J) :=
  (Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p j))).prod
    (mallowsMeasure J (consensusRanking p) θ)

/-- Definitional unfolding of `mallowsBinomialMeasure`. -/
theorem mallowsBinomialMeasure_def (J M : ℕ) [MeasurableSpace (Equiv.Perm (Fin J))]
    (p : Fin J → ℝ) (θ : ℝ) :
    mallowsBinomialMeasure J M p θ =
      (Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p j))).prod
        (mallowsMeasure J (consensusRanking p) θ) := by rw [mallowsBinomialMeasure]

instance instIsProbabilityMeasureMallowsBinomialMeasure (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    IsProbabilityMeasure (mallowsBinomialMeasure J M p θ) := by
  rw [mallowsBinomialMeasure_def]; infer_instance

/-- Finite i.i.d. sample measure for `I` judges under the Mallows--Binomial model. -/
noncomputable def mallowsBinomialSampleMeasure (I J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    Measure (Fin I → MallowsBinomialSample J) :=
  Measure.pi fun _ : Fin I ↦ mallowsBinomialMeasure J M p θ

/-- Definitional unfolding of `mallowsBinomialSampleMeasure`. -/
theorem mallowsBinomialSampleMeasure_def (I J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    mallowsBinomialSampleMeasure I J M p θ =
      Measure.pi fun _ : Fin I ↦ mallowsBinomialMeasure J M p θ := by
  rw [mallowsBinomialSampleMeasure]

instance instIsProbabilityMeasureMallowsBinomialSampleMeasure (I J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    IsProbabilityMeasure (mallowsBinomialSampleMeasure I J M p θ) := by
  rw [mallowsBinomialSampleMeasure_def]; infer_instance

/-- Infinite i.i.d. sequence measure on `ℕ → MallowsBinomialSample J`. -/
noncomputable def mallowsBinomialInfiniteMeasure (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    Measure (ℕ → MallowsBinomialSample J) :=
  Measure.infinitePi fun _ : ℕ ↦ mallowsBinomialMeasure J M p θ

/-- Definitional unfolding of `mallowsBinomialInfiniteMeasure`. -/
theorem mallowsBinomialInfiniteMeasure_def (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    mallowsBinomialInfiniteMeasure J M p θ =
      Measure.infinitePi fun _ : ℕ ↦ mallowsBinomialMeasure J M p θ := by
  rw [mallowsBinomialInfiniteMeasure]

instance instIsProbabilityMeasureMallowsBinomialInfiniteMeasure (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] (p : Fin J → ℝ) (θ : ℝ) :
    IsProbabilityMeasure (mallowsBinomialInfiniteMeasure J M p θ) := by
  rw [mallowsBinomialInfiniteMeasure_def]; infer_instance

/-- Almost surely under `mallowsBinomialMeasure`, every item rating lies in `{0, ..., M}`. -/
theorem ae_mallowsBinomialMeasure_le (J M : ℕ) [MeasurableSpace (Equiv.Perm (Fin J))]
    (p : Fin J → ℝ) (θ : ℝ) :
    ∀ᵐ z ∂mallowsBinomialMeasure J M p θ, ∀ j : Fin J, z.1 j ≤ M := by
  have hpi : ∀ᵐ x ∂(Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p j))),
      ∀ j : Fin J, x j ≤ M := ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun j : Fin J ↦ binomial M (clampUnitInterval (p j)))
        j).quasiMeasurePreserving.ae
      (ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial M (clampUnitInterval (p j)))))
  rw [mallowsBinomialMeasure_def]
  exact (MeasureTheory.measurePreserving_fst).quasiMeasurePreserving.ae hpi

/-- Almost surely under `mallowsBinomialInfiniteMeasure`, every rating lies in `{0, ..., M}`. -/
theorem ae_mallowsBinomialInfiniteMeasure_le (J M : ℕ) [MeasurableSpace (Equiv.Perm (Fin J))]
    (p : Fin J → ℝ) (θ : ℝ) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p θ, ∀ i : ℕ, ∀ j : Fin J, (ω i).1 j ≤ M :=
  ae_all_iff.mpr fun i ↦ by
    rw [mallowsBinomialInfiniteMeasure_def]
    exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ mallowsBinomialMeasure J M p θ) i).quasiMeasurePreserving.ae
      (ae_mallowsBinomialMeasure_le J M p θ)

private lemma singleton_eq_univ_pi {ι α : Type*} (x : ι → α) :
    ({x} : Set (ι → α)) = Set.pi Set.univ (fun i ↦ {x i}) := by ext y; simp [funext_iff]

/-- Single-judge Mallows--Binomial singleton probability formula when `p ∈ [0, 1]^J`. -/
theorem mallowsBinomialMeasure_real_singleton {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ)
    (z : MallowsBinomialSample J) :
    (mallowsBinomialMeasure J M p θ).real {z} =
      (Real.exp (-θ * (kendallTauDist z.2 (consensusRanking p) : ℝ)) / mallowsPsi J θ) *
        ∏ j : Fin J, (M.choose (z.1 j) : ℝ) * (p j) ^ (z.1 j) * (1 - p j) ^ (M - z.1 j) := by
  have hpair : ({z} : Set (MallowsBinomialSample J)) = {z.1} ×ˢ {z.2} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [measureReal_def, mallowsBinomialMeasure_def, hpair, Measure.prod_prod,
    singleton_eq_univ_pi z.1, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ← measureReal_def, mallowsMeasure_real_singleton, mul_comm]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
    rw [← measureReal_def, binomial_real_singleton, clampUnitInterval_coe_eq_of_mem (hp j)])

/-- $I$-judge Mallows--Binomial joint likelihood formula (product over judges and objects). -/
theorem mallowsBinomialSampleMeasure_real_singleton {I J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ)
    (s : Fin I → MallowsBinomialSample J) :
    (mallowsBinomialSampleMeasure I J M p θ).real {s} =
      ∏ i : Fin I,
        ((Real.exp (-θ * (kendallTauDist (s i).2 (consensusRanking p) : ℝ)) / mallowsPsi J θ) *
          ∏ j : Fin J, (M.choose ((s i).1 j) : ℝ) * (p j) ^ ((s i).1 j) *
            (1 - p j) ^ (M - (s i).1 j)) := by
  rw [measureReal_def, mallowsBinomialSampleMeasure_def, singleton_eq_univ_pi s, Measure.pi_pi,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← measureReal_def, mallowsBinomialMeasure_real_singleton hp θ (s i)]

/-- Factored $I$-judge Mallows--Binomial joint likelihood collecting rating sums when all ratings
satisfy $x_{ij} \le M$. -/
theorem mallowsBinomialSampleMeasure_real_singleton_eq {I J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ)
    {s : Fin I → MallowsBinomialSample J} (hs : ∀ i j, (s i).1 j ≤ M) :
    (mallowsBinomialSampleMeasure I J M p θ).real {s} =
      (Real.exp (-θ * ∑ i : Fin I, (kendallTauDist (s i).2 (consensusRanking p) : ℝ)) /
        (mallowsPsi J θ) ^ I) *
        ∏ j : Fin J,
          (∏ i : Fin I, (M.choose ((s i).1 j) : ℝ)) * (p j) ^ (∑ i : Fin I, (s i).1 j) *
            (1 - p j) ^ (I * M - ∑ i : Fin I, (s i).1 j) := by
  rw [mallowsBinomialSampleMeasure_real_singleton hp θ s, Finset.prod_mul_distrib]
  congr 1
  · simp only [div_eq_mul_inv, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsub : ∑ i : Fin I, (M - (s i).1 j) = I * M - ∑ i : Fin I, (s i).1 j := by
      have hadd : ∑ i : Fin I, (M - (s i).1 j) + ∑ i : Fin I, (s i).1 j = I * M := by
        rw [← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hs i j)).trans (by simp)
      omega
    rw [hsub]

/-- Explicit Fligner--Verducci form of `mallowsBinomialMeasure.real {z}` when `θ ≠ 0`. -/
theorem mallowsBinomialMeasure_real_singleton_of_ne_zero {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ≠ 0)
    (z : MallowsBinomialSample J) :
    (mallowsBinomialMeasure J M p θ).real {z} =
      (Real.exp (-θ * (kendallTauDist z.2 (consensusRanking p) : ℝ)) /
        ∏ j ∈ Finset.Icc 1 J, (1 - Real.exp (-(j : ℝ) * θ)) / (1 - Real.exp (-θ))) *
        ∏ j : Fin J, (M.choose (z.1 j) : ℝ) * (p j) ^ (z.1 j) * (1 - p j) ^ (M - z.1 j) := by
  rw [mallowsBinomialMeasure_real_singleton hp θ z, mallowsPsi_eq_prod_div J hθ]

/-- Explicit Fligner--Verducci form of `mallowsBinomialSampleMeasure.real {s}` when `θ ≠ 0`. -/
theorem mallowsBinomialSampleMeasure_real_singleton_of_ne_zero {I J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ≠ 0)
    {s : Fin I → MallowsBinomialSample J} (hs : ∀ i j, (s i).1 j ≤ M) :
    (mallowsBinomialSampleMeasure I J M p θ).real {s} =
      (Real.exp (-θ * ∑ i : Fin I, (kendallTauDist (s i).2 (consensusRanking p) : ℝ)) /
        (∏ j ∈ Finset.Icc 1 J, (1 - Real.exp (-(j : ℝ) * θ)) / (1 - Real.exp (-θ))) ^ I) *
        ∏ j : Fin J,
          (∏ i : Fin I, (M.choose ((s i).1 j) : ℝ)) * (p j) ^ (∑ i : Fin I, (s i).1 j) *
            (1 - p j) ^ (I * M - ∑ i : Fin I, (s i).1 j) := by
  rw [mallowsBinomialSampleMeasure_real_singleton_eq hp θ hs, mallowsPsi_eq_prod_div J hθ]

end MallowsBinomialModel

/-! ### 3. Sample Averages, Log-Likelihood Criterion, and Scaled Likelihood -/

section LikelihoodCriterion

private lemma inv_mul_sum_le_of_le (I : ℕ) (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i < I, f i ≤ C) : (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, f i ≤ C := by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa using hC
  · have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    calc (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, f i
        ≤ (I : ℝ)⁻¹ * ∑ _i ∈ Finset.range I, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_range.mp hi))
            (inv_nonneg.mpr hI_pos.le)
      _ = C := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hI_pos.ne', one_mul]

/-- Sample-average Kendall's $\tau$ distance $\bar{D}(\pi, \sigma)$. -/
noncomputable def avgKendallDist {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    (σ : Equiv.Perm (Fin J)) : ℝ :=
  (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, (kendallTauDist (s i).2 σ : ℝ)

/-- Definitional unfolding of `avgKendallDist`. -/
theorem avgKendallDist_def {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    (σ : Equiv.Perm (Fin J)) :
    avgKendallDist s I σ = (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, (kendallTauDist (s i).2 σ : ℝ) := by
  rw [avgKendallDist]

/-- Nonnegativity of `avgKendallDist`. -/
theorem avgKendallDist_nonneg {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    (σ : Equiv.Perm (Fin J)) : 0 ≤ avgKendallDist s I σ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Upper bound `avgKendallDist s I σ ≤ J.choose 2`. -/
theorem avgKendallDist_le_choose_two {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    (σ : Equiv.Perm (Fin J)) : avgKendallDist s I σ ≤ (J.choose 2 : ℝ) :=
  inv_mul_sum_le_of_le I _ (Nat.cast_nonneg _) fun i _ ↦ by
    exact_mod_cast kendallTauDist_le_choose_two (s i).2 σ

/-- Sample-average rating $\bar{x}_j$ for item $j$. -/
noncomputable def avgRating {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    (j : Fin J) : ℝ :=
  (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)

/-- Definitional unfolding of `avgRating`. -/
theorem avgRating_def {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ) (j : Fin J) :
    avgRating s I j = (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ) := by rw [avgRating]

/-- Nonnegativity of `avgRating`. -/
theorem avgRating_nonneg {J : ℕ} (s : ℕ → MallowsBinomialSample J) (I : ℕ) (j : Fin J) :
    0 ≤ avgRating s I j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Upper bound `avgRating s I j ≤ M` when all first `I` ratings satisfy `(s i).1 j ≤ M`. -/
theorem avgRating_le_of_le {J M : ℕ} {s : ℕ → MallowsBinomialSample J} {I : ℕ} {j : Fin J}
    (hs : ∀ i < I, (s i).1 j ≤ M) : avgRating s I j ≤ (M : ℝ) :=
  inv_mul_sum_le_of_le I _ (Nat.cast_nonneg _) fun i hi ↦ by exact_mod_cast hs i hi

/-- Fixed-order normalized log-likelihood criterion with fixed ranking permutation `σ`. -/
noncomputable def fixedOrderLogLikCriterion {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  -θ * avgKendallDist s I σ - Real.log (mallowsPsi J θ) +
    ∑ j : Fin J, (avgRating s I j * Real.log (p j) +
      ((M : ℝ) - avgRating s I j) * Real.log (1 - p j))

/-- Definitional unfolding of `fixedOrderLogLikCriterion`. -/
theorem fixedOrderLogLikCriterion_def {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (p : Fin J → ℝ) (θ : ℝ) :
    fixedOrderLogLikCriterion M s I σ p θ =
      -θ * avgKendallDist s I σ - Real.log (mallowsPsi J θ) +
        ∑ j : Fin J, (avgRating s I j * Real.log (p j) +
          ((M : ℝ) - avgRating s I j) * Real.log (1 - p j)) := by rw [fixedOrderLogLikCriterion]

/-- Normalized Mallows--Binomial log-likelihood criterion $f_{(X,\Pi)_I}(p, \theta)$. -/
noncomputable def logLikCriterion {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  fixedOrderLogLikCriterion M s I (consensusRanking p) p θ

/-- Definitional unfolding of `logLikCriterion`. -/
theorem logLikCriterion_def {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) :
    logLikCriterion M s I p θ = fixedOrderLogLikCriterion M s I (consensusRanking p) p θ := by
  rw [logLikCriterion]

/-- Exact connection between `I⁻¹ * log (L((X, Π)_I | p, θ))` and `logLikCriterion`. -/
theorem inv_mul_log_mallowsBinomialSampleMeasure_real_singleton {I J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (hI : 1 ≤ I) {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    {s : ℕ → MallowsBinomialSample J} (hs : ∀ i < I, ∀ j, (s i).1 j ≤ M) :
    (I : ℝ)⁻¹ * Real.log
        ((mallowsBinomialSampleMeasure I J M p θ).real {fun i : Fin I ↦ s i.1}) =
      logLikCriterion M s I p θ +
        (I : ℝ)⁻¹ * ∑ j : Fin J, ∑ i ∈ Finset.range I,
          Real.log (M.choose ((s i).1 j) : ℝ) := by
  have hs' : ∀ i : Fin I, ∀ j : Fin J, (s i.1).1 j ≤ M := fun i j ↦ hs i.1 i.2 j
  rw [mallowsBinomialSampleMeasure_real_singleton_eq (fun j ↦ ⟨(hp j).1.le, (hp j).2.le⟩) θ hs']
  have hI_ne : (I : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI).ne'
  have hch_ne : ∀ j : Fin J, ∏ i : Fin I, (M.choose ((s i.1).1 j) : ℝ) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (hs' i j)).ne'
  have hfac_ne : ∀ j ∈ (Finset.univ : Finset (Fin J)),
      (∏ i : Fin I, (M.choose ((s i.1).1 j) : ℝ)) * (p j) ^ (∑ i : Fin I, (s i.1).1 j) *
        (1 - p j) ^ (I * M - ∑ i : Fin I, (s i.1).1 j) ≠ 0 := fun j _ ↦
    mul_ne_zero (mul_ne_zero (hch_ne j) (pow_ne_zero _ (hp j).1.ne'))
      (pow_ne_zero _ (sub_pos.mpr (hp j).2).ne')
  rw [Real.log_mul (div_ne_zero (Real.exp_pos _).ne' (pow_ne_zero I (mallowsPsi_ne_zero J θ)))
      (Finset.prod_ne_zero_iff.mpr hfac_ne),
    Real.log_div (Real.exp_pos _).ne' (pow_ne_zero I (mallowsPsi_ne_zero J θ)),
    Real.log_exp, Real.log_pow, Real.log_prod hfac_ne]
  have hterm : ∀ j : Fin J, Real.log ((∏ i : Fin I, (M.choose ((s i).1 j) : ℝ)) *
        (p j) ^ (∑ i : Fin I, (s i.1).1 j) * (1 - p j) ^ (I * M - ∑ i : Fin I, (s i.1).1 j)) =
      (∑ i ∈ Finset.range I, Real.log (M.choose ((s i).1 j) : ℝ)) +
        ((∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
          ((I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
            Real.log (1 - p j)) := fun j ↦ by
    have hsum_le : ∑ i ∈ Finset.range I, (s i).1 j ≤ I * M :=
      (Finset.sum_le_sum fun i hi ↦ hs i (Finset.mem_range.mp hi) j).trans_eq (by simp)
    rw [Real.log_mul (mul_ne_zero (hch_ne j) (pow_ne_zero _ (hp j).1.ne'))
        (pow_ne_zero _ (sub_pos.mpr (hp j).2).ne'),
      Real.log_mul (hch_ne j) (pow_ne_zero _ (hp j).1.ne'),
      Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (hs' i j)).ne'),
      Real.log_pow, Real.log_pow,
      Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (M.choose ((s i).1 j) : ℝ)),
      show ((∑ i : Fin I, (s i.1).1 j : ℕ) : ℝ) = ∑ i ∈ Finset.range I, ((s i).1 j : ℝ) by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (s i).1 j), Nat.cast_sum],
      show ((I * M - ∑ i : Fin I, (s i.1).1 j : ℕ) : ℝ) =
          (I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ) by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (s i).1 j), Nat.cast_sub hsum_le,
          Nat.cast_mul, Nat.cast_sum]]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
    (fun i ↦ (kendallTauDist (s i).2 (consensusRanking p) : ℝ)),
    logLikCriterion_def, fixedOrderLogLikCriterion_def, avgKendallDist_def]
  simp_rw [avgRating_def]
  rw [mul_add, mul_sub, mul_add, ← show (I : ℝ)⁻¹ * ∑ j : Fin J,
      ((∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
        ((I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (1 - p j)) =
      ∑ j : Fin J, (((I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
        ((M : ℝ) - (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
          Real.log (1 - p j)) from
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hI_ne]]
  field_simp [hI_ne]; ring

/-- Unnormalized $I$-times log-likelihood identity when `1 ≤ I`. -/
theorem mul_logLikCriterion_eq {I J M : ℕ} (hI : 1 ≤ I) (s : ℕ → MallowsBinomialSample J)
    (p : Fin J → ℝ) (θ : ℝ) :
    (I : ℝ) * logLikCriterion M s I p θ =
      -θ * ∑ i ∈ Finset.range I, (kendallTauDist (s i).2 (consensusRanking p) : ℝ) -
        (I : ℝ) * Real.log (mallowsPsi J θ) +
        ∑ j : Fin J, ((∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
          ((I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
            Real.log (1 - p j)) := by
  have hI_ne : (I : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI).ne'
  rw [logLikCriterion_def, fixedOrderLogLikCriterion_def, avgKendallDist_def]
  simp_rw [avgRating_def, mul_add, mul_sub]
  rw [show (I : ℝ) * (-θ * ((I : ℝ)⁻¹ *
      ∑ i ∈ Finset.range I, (kendallTauDist (s i).2 (consensusRanking p) : ℝ))) =
      -θ * ∑ i ∈ Finset.range I, (kendallTauDist (s i).2 (consensusRanking p) : ℝ) by
        field_simp [hI_ne],
    show (I : ℝ) * ∑ j : Fin J,
      (((I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
        ((M : ℝ) - (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
          Real.log (1 - p j)) =
      ∑ j : Fin J, ((∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (p j) +
        ((I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
          Real.log (1 - p j)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hI_ne]]

/-- Boundary-safe scaled likelihood with fixed ranking permutation `σ`. -/
noncomputable def fixedOrderScaledLikelihood {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  (Real.exp (-θ * avgKendallDist s I σ) / mallowsPsi J θ) *
    ∏ j : Fin J, (p j) ^ (avgRating s I j) * (1 - p j) ^ ((M : ℝ) - avgRating s I j)

/-- Definitional unfolding of `fixedOrderScaledLikelihood`. -/
theorem fixedOrderScaledLikelihood_def {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (p : Fin J → ℝ) (θ : ℝ) :
    fixedOrderScaledLikelihood M s I σ p θ =
      (Real.exp (-θ * avgKendallDist s I σ) / mallowsPsi J θ) *
        ∏ j : Fin J, (p j) ^ (avgRating s I j) * (1 - p j) ^ ((M : ℝ) - avgRating s I j) := by
  rw [fixedOrderScaledLikelihood]

/-- Boundary-safe scaled likelihood $\exp(f_{(X,\Pi)_I}(p, \theta))$ on `(0, 1)^J × ℝ`. -/
noncomputable def scaledLikelihood {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  fixedOrderScaledLikelihood M s I (consensusRanking p) p θ

/-- Definitional unfolding of `scaledLikelihood`. -/
theorem scaledLikelihood_def {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) :
    scaledLikelihood M s I p θ = fixedOrderScaledLikelihood M s I (consensusRanking p) p θ := by
  rw [scaledLikelihood]

/-- Nonnegativity of `fixedOrderScaledLikelihood` when `p ∈ [0, 1]^J`. -/
theorem fixedOrderScaledLikelihood_nonneg {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    0 ≤ fixedOrderScaledLikelihood M s I σ p θ :=
  mul_nonneg (div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le)
    (Finset.prod_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hp j).1 _) (Real.rpow_nonneg (sub_nonneg.mpr (hp j).2) _))

/-- Nonnegativity of `scaledLikelihood` when `p ∈ [0, 1]^J`. -/
theorem scaledLikelihood_nonneg {J : ℕ} (M : ℕ) (s : ℕ → MallowsBinomialSample J) (I : ℕ)
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    0 ≤ scaledLikelihood M s I p θ :=
  fixedOrderScaledLikelihood_nonneg M s I (consensusRanking p) hp θ

/-- Continuity of `x ↦ fixedOrderScaledLikelihood M s I σ x.1 x.2` when `(s i).1 j ≤ M`. -/
theorem continuous_fixedOrderScaledLikelihood {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (hs : ∀ i < I, ∀ j, (s i).1 j ≤ M) :
    Continuous (fun x : (Fin J → ℝ) × ℝ ↦ fixedOrderScaledLikelihood M s I σ x.1 x.2) :=
  ((Real.continuous_exp.comp (continuous_snd.neg.mul continuous_const)).div
      ((contDiff_mallowsPsi J).continuous.comp continuous_snd)
      (fun x ↦ mallowsPsi_ne_zero J x.2)).mul
    (continuous_finsetProd Finset.univ fun j _ ↦ Continuous.mul
      ((Real.continuous_rpow_const (avgRating_nonneg s I j)).comp
        ((continuous_apply j).comp continuous_fst))
      ((Real.continuous_rpow_const (sub_nonneg.mpr (avgRating_le_of_le fun i hi ↦ hs i hi j))).comp
        (continuous_const.sub ((continuous_apply j).comp continuous_fst))))

/-- On `(0, 1)^J × ℝ`, `fixedOrderScaledLikelihood = Real.exp ∘ fixedOrderLogLikCriterion`. -/
theorem fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    fixedOrderScaledLikelihood M s I σ p θ = Real.exp (fixedOrderLogLikCriterion M s I σ p θ) := by
  rw [fixedOrderScaledLikelihood_def, fixedOrderLogLikCriterion_def, Real.exp_add, Real.exp_sub,
    Real.exp_log (mallowsPsi_pos J θ), Real.exp_sum]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Real.exp_add, Real.rpow_def_of_pos (hp j).1, Real.rpow_def_of_pos (sub_pos.mpr (hp j).2),
    mul_comm (avgRating s I j), mul_comm ((M : ℝ) - avgRating s I j)]

/-- On `(0, 1)^J × ℝ`, `scaledLikelihood = Real.exp ∘ logLikCriterion`. -/
theorem scaledLikelihood_eq_exp_logLikCriterion {J : ℕ} (M : ℕ) (s : ℕ → MallowsBinomialSample J)
    (I : ℕ) {p : Fin J → ℝ} (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    scaledLikelihood M s I p θ = Real.exp (logLikCriterion M s I p θ) :=
  fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion M s I (consensusRanking p) hp θ

end LikelihoodCriterion

end Papers.arxiv_2206_12365
