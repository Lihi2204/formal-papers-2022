module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, Alex Roitershtein, "On a
   characterization of exponential and double exponential distributions", arXiv:2203.10495,
   https://arxiv.org/abs/2203.10495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10495.Defs

import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Papers.arxiv_2203_10495.DerivativeRecurrence
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Moment Identities for Weighted Exponential Sums and Lemma 2.1

This module formalizes Lemma 2.1 (, lines 318–340) of `arXiv:2203.10495`, together
with its positive-coefficient specialization (line 266) and the odd-power non-degeneracy needed
for the Laplace characterization (Theorem 1.2, ):

* **Auxiliary i.i.d. unit-exponential product measure `stdExpPi n`**: for `Y_0, …, Y_{n-1}`
  i.i.d. `expMeasure 1` and `S = ∑_{k=0}^{n-1} μ_k Y_k`, equating the `m`-th moment computed via
  partial fractions (`E(S^m) = m! ∑_k θ_k μ_k^m`) with the multinomial expansion
  (`E(S^m) = m! ∑_{k ∈ W_{n,m}} ∏_j μ_j^{k_j}`) proves
  `∑_k expWeight μ k * μ_k^m = ∑_{k ∈ W_{n,m}} ∏_j μ_j^{k_j}`.
* **Lemma 2.1 (`lemma_2_1`)**: under `NonDegenerateWeights μ`,
  `∑_k expWeight μ k * μ_k^m ≠ ∑_k μ_k^m` for every integer `m ≥ 2`.
* **Positive weights and Laplace weights**: when `n ≥ 2` and `μ_0, …, μ_{n-1} > 0` are distinct,
  `NonDegenerateWeights μ` holds unconditionally (`nonDegenerateWeights_of_pos`), so
  `∑_k laplaceWeight μ k * μ_k^{2r} ≠ ∑_k μ_k^{2r}` for all `r ≥ 2`. Furthermore, differentiating
  the Laplace transform `E(e^{-s ∑_k μ_k^2 Y_k})` and applying Tonelli's theorem with
  `s^{-1/2}` yields `E((∑_k μ_k^2 Y_k)^{r + 1/2}) = Γ(r + 3/2) ∑_k laplaceWeight μ k * μ_k^{2r+1}`,
  giving `∑_k laplaceWeight μ k * μ_k^{2r+1} ≠ ∑_k μ_k^{2r+1}` for all `r ≥ 0` (`<` for `r = 0`
  and `>` for `r ≥ 1`).

## Main declarations

* `Papers.arxiv_2203_10495.stdExpPi`, `Papers.arxiv_2203_10495.weightedSum`.
* `Papers.arxiv_2203_10495.sum_expWeight_mul_pow_eq_sum_simplex`.
* `Papers.arxiv_2203_10495.lemma_2_1`.
* `Papers.arxiv_2203_10495.nonDegenerateWeights_of_pos`.
* `Papers.arxiv_2203_10495.sum_laplaceWeight_mul_even_pow_ne_sum_even_pow`.
* `Papers.arxiv_2203_10495.sum_laplaceWeight_mul_odd_pow_ne_sum_odd_pow`.

## Source correspondence

* `main.tex`:
  * Section 2 (`Lemma \ref{lama}`, `\eqref{wd}`, lines 318–340):
    `sum_expWeight_mul_pow_eq_sum_simplex`, `lemma_2_1`.
  * Section 1 (line 266, positive-coefficient remark): `nonDegenerateWeights_of_pos`.
  * Section 1 (line 298, analogue of Lemma 2.1 for Laplace distributions):
    `sum_laplaceWeight_mul_even_pow_ne_sum_even_pow`,
    `sum_laplaceWeight_mul_odd_pow_ne_sum_odd_pow`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2203_10495

/-- Canonical product probability measure `∏_{k : Fin n} expMeasure 1` on `Fin n → ℝ` modeling `n`
i.i.d. standard exponential random variables. -/
noncomputable def stdExpPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ expMeasure 1)

instance instIsProbabilityMeasureStdExpPi (n : ℕ) : IsProbabilityMeasure (stdExpPi n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp [stdExpPi]
  infer_instance

/-- Weighted linear combination `∑_{k : Fin n} μ k * ω k`. -/
def weightedSum {n : ℕ} (μ : Fin n → ℝ) (ω : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, μ k * ω k

private lemma ae_expMeasure_pos : ∀ᵐ x : ℝ ∂(expMeasure 1), 0 < x := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by
    ext x
    simp
  rw [hset]
  have hcdf : cdf (expMeasure 1) 0 = 0 := by
    rw [cdf_expMeasure_eq zero_lt_one 0]
    simp
  rw [cdf_eq_real, Measure.real_def, ENNReal.toReal_eq_zero_iff] at hcdf
  rcases hcdf with h0 | htop
  · exact h0
  · exact absurd htop (measure_ne_top _ _)

private lemma ae_stdExpPi_pos (n : ℕ) : ∀ᵐ ω : Fin n → ℝ ∂(stdExpPi n), ∀ k : Fin n, 0 < ω k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro k
  have heval : MeasurePreserving (Function.eval k) (stdExpPi n) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) k
  exact heval.quasiMeasurePreserving.ae ae_expMeasure_pos

private lemma integrable_sum_finset {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} {m : MeasurableSpace α}
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hcongr, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_id_of_integrable_even_pow {ν : Measure ℝ} [IsFiniteMeasure ν] {k : ℕ}
    (hpow : Integrable (fun x : ℝ ↦ x ^ (2 * k)) ν) : MemLp id k ν := by
  rcases k with _ | k
  · simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr (measurable_id (α := ℝ)).aestronglyMeasurable
  · have hne0 : (((2 * (k + 1) : ℕ) : ℝ≥0∞)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero k))
    have h2k : MemLp id ((2 * (k + 1) : ℕ) : ℝ≥0∞) ν := by
      refine (integrable_norm_rpow_iff aestronglyMeasurable_id hne0 ENNReal.coe_ne_top).1 ?_
      refine hpow.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs,
        even_two.mul_right (k + 1) |>.pow_abs]
    exact h2k.mono_exponent (by exact_mod_cast Nat.le_mul_of_pos_left (k + 1) two_pos)

private lemma charFun_map_weightedSum_stdExpPi {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (t : ℝ) :
    charFun ((stdExpPi n).map (weightedSum μ)) t =
      ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (expMeasure 1) (μ k * t) := by
  have hmeas : Measurable (weightedSum μ) := by
    unfold weightedSum
    fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp : (fun ω : Fin n → ℝ ↦
      Complex.exp ((t : ℂ) * (weightedSum μ ω : ℂ) * Complex.I)) =
      fun ω : Fin n → ℝ ↦ ∏ k : Fin n,
        Complex.exp (((μ k * t : ℝ) : ℂ) * (ω k : ℂ) * Complex.I) := by
    ext ω
    unfold weightedSum
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [hexp]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp [stdExpPi]
  rw [integral_fintype_prod_eq_prod
    (f := fun (k : Fin n) (x : ℝ) ↦ Complex.exp (((μ k * t : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hprod_eq : (∏ k : Fin n, ∫ x : ℝ,
      Complex.exp (((μ k * t : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂(expMeasure 1)) =
      ∏ k : Fin n, charFun (expMeasure 1) (μ k * t) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [charFun_apply_real]
  rw [hprod_eq, charFun_expMeasure_prod_eq_sum zero_lt_one hinj hμ t]

private lemma integral_weightedSum_pow_stdExpPi_eq_sum_expWeight {n : ℕ} [Nonempty (Fin n)]
    {μ : Fin n → ℝ} (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (m : ℕ) :
    ∫ ω : Fin n → ℝ, (weightedSum μ ω) ^ m ∂(stdExpPi n) =
      (m.factorial : ℝ) * ∑ k : Fin n, expWeight μ k * μ k ^ m := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hexp1_memLp : ∀ k : ℕ, MemLp id k (expMeasure 1) := fun k ↦
    memLp_id_of_integrable_even_pow
      (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one (2 * k))
  have hexp1_smooth : ContDiff ℝ (⊤ : ℕ∞) (charFun (expMeasure 1)) :=
    contDiff_charFun' (n := (⊤ : ℕ∞)) hexp1_memLp
  have hsum_smooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (expMeasure 1) (μ k * t)) 0 := by
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hk : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ charFun (expMeasure 1) (μ k * t)) :=
      hexp1_smooth.comp (contDiff_const.mul contDiff_id)
    exact contDiffAt_const.mul hk.contDiffAt
  have hcf_eq : charFun ((stdExpPi n).map (weightedSum μ)) =
      fun t : ℝ ↦ ∑ k : Fin n, (expWeight μ k : ℂ) * charFun (expMeasure 1) (μ k * t) :=
    funext (charFun_map_weightedSum_stdExpPi hinj hμ)
  have hmap_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun ((stdExpPi n).map (weightedSum μ))) 0 := by
    rw [hcf_eq]
    exact hsum_smooth
  have hmeas : Measurable (weightedSum μ) := by
    unfold weightedSum
    fun_prop
  have : IsProbabilityMeasure ((stdExpPi n).map (weightedSum μ)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hder_lhs :=
    PaperLib.MeasureTheory.iteratedDeriv_charFun_zero_of_contDiffAt_top hmap_smooth m
  rw [integral_map hmeas.aemeasurable (by fun_prop)] at hder_lhs
  have hder_rhs : iteratedDeriv m (charFun ((stdExpPi n).map (weightedSum μ))) 0 =
      Complex.I ^ m * ((m.factorial : ℂ) * ∑ k : Fin n, (expWeight μ k : ℂ) * (μ k : ℂ) ^ m) := by
    rw [hcf_eq]
    have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ (expWeight μ k : ℂ) *
          charFun (expMeasure 1) (μ k * t)) 0 := by
      intro k _
      have hk : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ charFun (expMeasure 1) (μ k * t)) :=
        hexp1_smooth.comp (contDiff_const.mul contDiff_id)
      exact (contDiffAt_const.mul hk.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hsum_fn : (fun t : ℝ ↦ ∑ k : Fin n, (expWeight μ k : ℂ) *
        charFun (expMeasure 1) (μ k * t)) =
        ∑ k : Fin n, fun t : ℝ ↦ (expWeight μ k : ℂ) * charFun (expMeasure 1) (μ k * t) := by
      ext t
      simp
    rw [hsum_fn, iteratedDeriv_sum hdiff]
    have hterm : ∀ k : Fin n,
        iteratedDeriv m (fun t : ℝ ↦ (expWeight μ k : ℂ) * charFun (expMeasure 1) (μ k * t)) 0 =
          (expWeight μ k : ℂ) * ((μ k : ℂ) ^ m * (Complex.I ^ m * (m.factorial : ℂ))) := by
      intro k
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_const_mul_zero
          (hexp1_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (μ k),
        iteratedDeriv_charFun_zero (hexp1_memLp m),
        TauCeti.Probability.integral_pow_expMeasure zero_lt_one m]
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hder_rhs] at hder_lhs
  have hI : (Complex.I : ℂ) ^ m ≠ 0 := pow_ne_zero m Complex.I_ne_zero
  have hcancel := mul_left_cancel₀ hI hder_lhs
  have hcast : (((m.factorial : ℝ) * ∑ k : Fin n, expWeight μ k * μ k ^ m : ℝ) : ℂ) =
      ((∫ ω : Fin n → ℝ, (weightedSum μ ω) ^ m ∂(stdExpPi n) : ℝ) : ℂ) := by
    push_cast
    exact hcancel
  exact (Complex.ofReal_injective hcast).symm

private lemma integral_weightedSum_pow_stdExpPi_eq_sum_simplex (n m : ℕ) (μ : Fin n → ℝ) :
    ∫ ω : Fin n → ℝ, (weightedSum μ ω) ^ m ∂(stdExpPi n) =
      (m.factorial : ℝ) * ∑ k ∈ indexSimplex n m, ∏ j : Fin n, μ j ^ (k j) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hexpand : ∀ ω : Fin n → ℝ,
      (weightedSum μ ω) ^ m =
        ∑ k ∈ indexSimplex n m,
          (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin n, (μ j * ω j) ^ (k j) := by
    intro ω
    rw [indexSimplex_def]
    unfold weightedSum
    rw [Finset.sum_pow_eq_sum_piAntidiag]
  simp_rw [hexpand]
  have hint_term : ∀ k ∈ indexSimplex n m,
      Integrable (fun ω : Fin n → ℝ ↦
        (Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin n, (μ j * ω j) ^ (k j)) (stdExpPi n) := by
    intro k _
    refine Integrable.const_mul ?_ _
    dsimp [stdExpPi]
    refine Integrable.fintype_prod (f := fun (j : Fin n) (x : ℝ) ↦ (μ j * x) ^ (k j)) fun j ↦ ?_
    have hp := (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one (k j)).const_mul
      (μ j ^ (k j))
    refine hp.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_pow]
  rw [integral_sum_finset _ hint_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  dsimp [stdExpPi]
  rw [integral_fintype_prod_eq_prod
    (f := fun (j : Fin n) (x : ℝ) ↦ (μ j * x) ^ (k j))]
  have hprod_eval : (∏ j : Fin n, ∫ x : ℝ, (μ j * x) ^ (k j) ∂(expMeasure 1)) =
      (∏ j : Fin n, μ j ^ (k j)) * ∏ j : Fin n, ((k j).factorial : ℝ) := by
    have heach : ∀ j : Fin n,
        ∫ x : ℝ, (μ j * x) ^ (k j) ∂(expMeasure 1) =
          μ j ^ (k j) * ((k j).factorial : ℝ) := by
      intro j
      simp_rw [mul_pow]
      rw [integral_const_mul, TauCeti.Probability.integral_pow_expMeasure zero_lt_one (k j),
        one_pow, div_one]
    simp_rw [heach, Finset.prod_mul_distrib]
  rw [hprod_eval, ← mul_assoc, mul_right_comm]
  congr 1
  have hmult : Nat.multinomial Finset.univ k * ∏ j : Fin n, (k j).factorial = m.factorial := by
    have h := Nat.multinomial_spec (s := Finset.univ) (f := k)
    have hsum : ∑ j ∈ Finset.univ, k j = m := (mem_indexSimplex_iff).mp ‹_›
    simpa [mul_comm, hsum] using h
  exact_mod_cast hmult

/-- Identity `(6)` in the proof of Lemma 2.1 (`\eqref{wd}`): for any `n ≥ 1` and distinct nonzero
real numbers `μ_0, …, μ_{n-1}`,
`∑_{k=0}^{n-1} θ_k μ_k^m = ∑_{(k_0, …, k_{n-1}) ∈ W_{n,m}} ∏_{j=0}^{n-1} μ_j^{k_j}`. -/
theorem sum_expWeight_mul_pow_eq_sum_simplex {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (m : ℕ) :
    ∑ k : Fin n, expWeight μ k * μ k ^ m =
      ∑ k ∈ indexSimplex n m, ∏ j : Fin n, μ j ^ (k j) := by
  have h1 := integral_weightedSum_pow_stdExpPi_eq_sum_expWeight hinj hμ m
  have h2 := integral_weightedSum_pow_stdExpPi_eq_sum_simplex n m μ
  rw [h2] at h1
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hfac h1.symm

/-- **Lemma 2.1** of `arXiv:2203.10495`: assuming `NonDegenerateWeights μ`,
`∑_{k=1}^n θ_k μ_k^m ≠ ∑_{k=1}^n μ_k^m` for every integer `m ≥ 2`. -/
theorem lemma_2_1 {n : ℕ} [Nonempty (Fin n)] {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hμ : ∀ k, μ k ≠ 0) (hnd : NonDegenerateWeights μ)
    {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin n, expWeight μ k * μ k ^ m ≠ ∑ k : Fin n, μ k ^ m := by
  rw [sum_expWeight_mul_pow_eq_sum_simplex hinj hμ m]
  exact (nonDegenerateWeights_iff μ).mp hnd m hm

/-- When `n ≥ 2` and all coefficients `μ_0, …, μ_{n-1}` are strictly positive, condition
`NonDegenerateWeights μ` holds automatically because the simplex sum strictly dominates the pure
power sum by positive mixed terms. -/
theorem nonDegenerateWeights_of_pos {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hpos : ∀ k : Fin n, 0 < μ k) :
    NonDegenerateWeights μ := by
  rw [nonDegenerateWeights_iff]
  intro m hm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let pure : Fin n → (Fin n → ℕ) := fun j ↦ Pi.single j m
  have hpure_mem : ∀ j : Fin n, pure j ∈ indexSimplex n m := by
    intro j
    rw [mem_indexSimplex_iff]
    simp [pure]
  have hpure_inj : Function.Injective pure := by
    intro a b hab
    have hval := congrFun hab a
    simp only [pure, Pi.single_eq_same] at hval
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hval
    omega
  let mix : Fin n → ℕ := Pi.single i0 (m - 1) + Pi.single i1 1
  have hmix_mem : mix ∈ indexSimplex n m := by
    rw [mem_indexSimplex_iff]
    have hs0 : ∑ j : Fin n, Pi.single i0 (m - 1) j = m - 1 := by simp
    have hs1 : ∑ j : Fin n, Pi.single i1 1 j = 1 := by simp
    simp only [mix, Pi.add_apply, Finset.sum_add_distrib, hs0, hs1]
    omega
  have hmix_not_pure : ∀ j : Fin n, mix ≠ pure j := by
    intro j hj
    have hv0 := congrFun hj i0
    have hv1 := congrFun hj i1
    simp only [mix, pure, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi01, Pi.single_eq_of_ne hi01.symm, add_zero, zero_add]
      at hv0 hv1
    by_cases hj0 : j = i0
    · subst hj0
      rw [Pi.single_eq_of_ne hi01.symm] at hv1
      omega
    · rw [Pi.single_eq_of_ne (Ne.symm hj0)] at hv0
      omega
  let sub : Finset (Fin n → ℕ) := insert mix (Finset.univ.image pure)
  have hsub : sub ⊆ indexSimplex n m := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmix_mem
    · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
      exact hpure_mem j
  have hmix_not_img : mix ∉ Finset.univ.image pure := by
    rw [Finset.mem_image]
    rintro ⟨j, _, hj⟩
    exact hmix_not_pure j hj.symm
  have hpure_val : ∀ j : Fin n, ∏ l : Fin n, μ l ^ (pure j l) = μ j ^ m := by
    intro j
    rw [Finset.prod_eq_single j]
    · simp [pure]
    · intro l _ hlj
      simp [pure, hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hmix_pos : 0 < ∏ l : Fin n, μ l ^ (mix l) :=
    Finset.prod_pos fun l _ ↦ pow_pos (hpos l) _
  have hle : ∑ x ∈ sub, ∏ l : Fin n, μ l ^ (x l) ≤
      ∑ x ∈ indexSimplex n m, ∏ l : Fin n, μ l ^ (x l) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
      Finset.prod_nonneg fun l _ ↦ pow_nonneg (hpos l).le _
  rw [Finset.sum_insert hmix_not_img, Finset.sum_image (fun a _ b _ hab ↦ hpure_inj hab)] at hle
  simp_rw [hpure_val] at hle
  linarith

/-- Even-order non-degeneracy for Laplace weights: when `n ≥ 2` and `μ_0, …, μ_{n-1} > 0` are
distinct, `∑_k laplaceWeight μ k * μ_k^{2r} ≠ ∑_k μ_k^{2r}` for all `r ≥ 2`. -/
theorem sum_laplaceWeight_mul_even_pow_ne_sum_even_pow {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hpos : ∀ k : Fin n, 0 < μ k) {r : ℕ} (hr : 2 ≤ r) :
    ∑ k : Fin n, laplaceWeight μ k * μ k ^ (2 * r) ≠ ∑ k : Fin n, μ k ^ (2 * r) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ν : Fin n → ℝ := fun k ↦ (μ k) ^ 2
  have hν_pos : ∀ k : Fin n, 0 < ν k := fun k ↦ sq_pos_of_pos (hpos k)
  have hν_inj : Function.Injective ν := by
    intro a b hab
    have hsub : (μ a - μ b) * (μ a + μ b) = 0 := by
      dsimp [ν] at hab
      linear_combination hab
    have hdiff := (mul_eq_zero.mp hsub).resolve_right (by linarith [hpos a, hpos b])
    exact hinj (sub_eq_zero.mp hdiff)
  have h := lemma_2_1 hν_inj (fun k ↦ (hν_pos k).ne') (nonDegenerateWeights_of_pos hn hν_pos) hr
  have hpow : ∀ k : Fin n, ν k ^ r = μ k ^ (2 * r) := fun k ↦ by
    dsimp [ν]
    rw [← pow_mul]
  simpa only [laplaceWeight_eq_expWeight_sq, hpow] using h

private lemma integral_pow_mul_exp_neg_expMeasure {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (a * x) ^ m * Real.exp (-s * (a * x))) (expMeasure 1) := by
  have hlt : -s * a < 1 := by nlinarith
  have hsub : -(s / 2) * a < 1 := by nlinarith
  have hdom : Integrable (fun x : ℝ ↦ (a ^ m * ((m.factorial : ℝ) / ((s / 2) * a) ^ m)) *
      Real.exp (-(s / 2) * a * x)) (expMeasure 1) :=
    ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).2 hsub).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_expMeasure_pos] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hux : 0 ≤ (s / 2) * a * x := by positivity
  have hterm : ((s / 2) * a * x) ^ m / (m.factorial : ℝ) ≤ Real.exp ((s / 2) * a * x) :=
    (Real.sum_le_exp_of_nonneg hux (m + 1)).trans'
      (Finset.single_le_sum (f := fun i : ℕ ↦ ((s / 2) * a * x) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hden : (0 : ℝ) < ((s / 2) * a) ^ m := by positivity
  have hexp_split : Real.exp (-s * (a * x)) =
      Real.exp (-((s / 2) * a * x)) * Real.exp (-(s / 2) * a * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul_one : Real.exp (-((s / 2) * a * x)) * Real.exp ((s / 2) * a * x) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    (a * x) ^ m * Real.exp (-s * (a * x))
        = (a ^ m * ((m.factorial : ℝ) / ((s / 2) * a) ^ m)) *
            (((s / 2) * a * x) ^ m / (m.factorial : ℝ)) *
            Real.exp (-((s / 2) * a * x)) * Real.exp (-(s / 2) * a * x) := by
          rw [hexp_split, mul_pow, mul_pow]
          field_simp [hfac.ne', hden.ne']
          ring
    _ ≤ (a ^ m * ((m.factorial : ℝ) / ((s / 2) * a) ^ m)) *
          Real.exp ((s / 2) * a * x) *
          Real.exp (-((s / 2) * a * x)) * Real.exp (-(s / 2) * a * x) := by
        gcongr
    _ = (a ^ m * ((m.factorial : ℝ) / ((s / 2) * a) ^ m)) * Real.exp (-(s / 2) * a * x) := by
        calc
          _ = (a ^ m * ((m.factorial : ℝ) / ((s / 2) * a) ^ m)) *
                (Real.exp (-((s / 2) * a * x)) * Real.exp ((s / 2) * a * x)) *
                Real.exp (-(s / 2) * a * x) := by ring
          _ = _ := by rw [hmul_one, mul_one]

private lemma integrable_weightedSum_pow_mul_exp_neg {n : ℕ} {ν : Fin n → ℝ}
    (hν : ∀ k, 0 < ν k) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ (weightedSum ν ω) ^ m * Real.exp (-s * weightedSum ν ω))
      (stdExpPi n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hexpand : ∀ ω : Fin n → ℝ,
      (weightedSum ν ω) ^ m * Real.exp (-s * weightedSum ν ω) =
        ∑ k ∈ indexSimplex n m,
          (Nat.multinomial Finset.univ k : ℝ) *
            ∏ j : Fin n, ((ν j * ω j) ^ (k j) * Real.exp (-s * (ν j * ω j))) := by
    intro ω
    rw [indexSimplex_def]
    unfold weightedSum
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum, Real.exp_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hexpand]
  refine integrable_sum_finset _ fun k _ ↦ ?_
  refine Integrable.const_mul ?_ _
  dsimp [stdExpPi]
  exact Integrable.fintype_prod
    (f := fun (j : Fin n) (x : ℝ) ↦ (ν j * x) ^ (k j) * Real.exp (-s * (ν j * x)))
    fun j ↦ integral_pow_mul_exp_neg_expMeasure (hν j) hs (k j)

private lemma integral_weightedSum_pow_mul_exp_neg_eq {n : ℕ} [Nonempty (Fin n)] {ν : Fin n → ℝ}
    (hinj : Function.Injective ν) (hν : ∀ k, 0 < ν k) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ m * Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) =
      ∑ k : Fin n, expWeight ν k *
        ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-s * (ν k * x)) ∂(expMeasure 1) := by
  induction m generalizing s with
  | zero =>
    simp only [pow_zero, one_mul]
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have hprod : (fun ω : Fin n → ℝ ↦ Real.exp (-s * weightedSum ν ω)) =
        fun ω : Fin n → ℝ ↦ ∏ k : Fin n, Real.exp (-s * (ν k * ω k)) := by
      ext ω
      unfold weightedSum
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod]
    dsimp [stdExpPi]
    rw [integral_fintype_prod_eq_prod
      (f := fun (k : Fin n) (x : ℝ) ↦ Real.exp (-s * (ν k * x)))]
    have hmgf : ∀ a : ℝ, 0 < a →
        ∫ x : ℝ, Real.exp (-s * (a * x)) ∂(expMeasure 1) = (1 + a * s)⁻¹ := by
      intro a ha
      have hlt : -a * s < 1 := by nlinarith
      have h1 := TauCeti.Probability.mgf_id_expMeasure zero_lt_one hlt
      dsimp [mgf] at h1
      have heq : (fun x : ℝ ↦ Real.exp (-s * (a * x))) = fun x : ℝ ↦ Real.exp (-a * s * x) := by
        ext x; ring_nf
      rw [heq, h1, one_div]
      congr 1
      ring
    simp_rw [fun k ↦ hmgf (ν k) (hν k)]
    have hc : (((∏ k : Fin n, (1 + ν k * s)⁻¹ : ℝ)) : ℂ) =
        ((∑ k : Fin n, expWeight ν k * (1 + ν k * s)⁻¹ : ℝ) : ℂ) := by
      push_cast
      have hpf := prod_inv_one_sub_mul_eq_sum_expWeight hinj (fun k ↦ (hν k).ne') (z := -s)
        fun k ↦ by
          have hp : (0 : ℝ) < 1 + ν k * s := by positivity [hν k]
          intro h0
          have hc0 : ((1 + ν k * s : ℝ) : ℂ) = 0 := by push_cast at h0 ⊢; linear_combination h0
          exact hp.ne' (Complex.ofReal_eq_zero.mp hc0)
      simpa [sub_eq_add_neg, mul_neg] using hpf
    exact Complex.ofReal_injective hc
  | succ m ih =>
    have hderiv_lhs : HasDerivAt
        (fun u : ℝ ↦ ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ m * Real.exp (-u * weightedSum ν ω)
          ∂(stdExpPi n))
        (-(∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (m + 1) * Real.exp (-s * weightedSum ν ω)
          ∂(stdExpPi n))) s := by
      let bound : (Fin n → ℝ) → ℝ := fun ω ↦
        |weightedSum ν ω| ^ (m + 1) * Real.exp (-(s / 2) * weightedSum ν ω)
      have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u ω ↦ (weightedSum ν ω) ^ m * Real.exp (-u * weightedSum ν ω))
        (F' := fun u ω ↦ -((weightedSum ν ω) ^ (m + 1) * Real.exp (-u * weightedSum ν ω)))
        (x₀ := s) (s := Set.Ioo (s / 2) (s + 1)) (bound := bound)
        (isOpen_Ioo.mem_nhds ⟨half_lt_self hs, lt_add_one s⟩)
        (by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
          exact (integrable_weightedSum_pow_mul_exp_neg hν hu m).aestronglyMeasurable)
        (integrable_weightedSum_pow_mul_exp_neg hν hs m)
        ((integrable_weightedSum_pow_mul_exp_neg hν hs (m + 1)).neg.aestronglyMeasurable)
        (by
          filter_upwards [ae_stdExpPi_pos n] with ω hω u hu
          have hS : 0 ≤ weightedSum ν ω :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν k).le (hω k).le
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          dsimp [bound]
          rw [abs_of_nonneg hS]
          gcongr
          linarith [hu.1])
        (integrable_weightedSum_pow_mul_exp_neg hν (half_pos hs) (m + 1) |>.congr (by
          filter_upwards [ae_stdExpPi_pos n] with ω hω
          have hS : 0 ≤ weightedSum ν ω :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν k).le (hω k).le
          dsimp [bound]
          rw [abs_of_nonneg hS]))
        (Eventually.of_forall fun ω u _ ↦ by
          have hd : HasDerivAt
              (fun v : ℝ ↦ (weightedSum ν ω) ^ m * Real.exp (-v * weightedSum ν ω))
              ((weightedSum ν ω) ^ m *
                (Real.exp (-u * weightedSum ν ω) * (-weightedSum ν ω))) u := by
            refine HasDerivAt.const_mul _ ((Real.hasDerivAt_exp _).comp u ?_)
            simpa using (hasDerivAt_id u).neg.mul_const (weightedSum ν ω)
          convert hd using 1
          rw [pow_succ]
          ring)
      rw [integral_neg] at hdiff
      exact hdiff.2
    have hderiv_term : ∀ k : Fin n, HasDerivAt
        (fun u : ℝ ↦ ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-u * (ν k * x)) ∂(expMeasure 1))
        (-(∫ x : ℝ, (ν k * x) ^ (m + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1))) s := by
      intro k
      let bound : ℝ → ℝ := fun x ↦
        |ν k * x| ^ (m + 1) * Real.exp (-(s / 2) * (ν k * x))
      have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u x ↦ (ν k * x) ^ m * Real.exp (-u * (ν k * x)))
        (F' := fun u x ↦ -((ν k * x) ^ (m + 1) * Real.exp (-u * (ν k * x))))
        (x₀ := s) (s := Set.Ioo (s / 2) (s + 1)) (bound := bound)
        (isOpen_Ioo.mem_nhds ⟨half_lt_self hs, lt_add_one s⟩)
        (by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
          exact (integral_pow_mul_exp_neg_expMeasure (hν k) hu m).aestronglyMeasurable)
        (integral_pow_mul_exp_neg_expMeasure (hν k) hs m)
        ((integral_pow_mul_exp_neg_expMeasure (hν k) hs (m + 1)).neg.aestronglyMeasurable)
        (by
          filter_upwards [ae_expMeasure_pos] with x hx u hu
          have hnx : 0 ≤ ν k * x := mul_nonneg (hν k).le hx.le
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          dsimp [bound]
          rw [abs_of_nonneg hnx]
          gcongr
          linarith [hu.1])
        (integral_pow_mul_exp_neg_expMeasure (hν k) (half_pos hs) (m + 1) |>.congr (by
          filter_upwards [ae_expMeasure_pos] with x hx
          have hnx : 0 ≤ ν k * x := mul_nonneg (hν k).le hx.le
          dsimp [bound]
          rw [abs_of_nonneg hnx]))
        (Eventually.of_forall fun x u _ ↦ by
          have hd : HasDerivAt (fun v : ℝ ↦ (ν k * x) ^ m * Real.exp (-v * (ν k * x)))
              ((ν k * x) ^ m * (Real.exp (-u * (ν k * x)) * (-(ν k * x)))) u := by
            refine HasDerivAt.const_mul _ ((Real.hasDerivAt_exp _).comp u ?_)
            simpa using (hasDerivAt_id u).neg.mul_const (ν k * x)
          convert hd using 1
          rw [pow_succ]
          ring)
      rw [integral_neg] at hdiff
      exact hdiff.2
    have hderiv_rhs : HasDerivAt
        (fun u : ℝ ↦ ∑ k : Fin n, expWeight ν k *
          ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-u * (ν k * x)) ∂(expMeasure 1))
        (-(∑ k : Fin n, expWeight ν k *
          ∫ x : ℝ, (ν k * x) ^ (m + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1))) s := by
      have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
        (hderiv_term k).const_mul (expWeight ν k)
      have hfn : (fun u : ℝ ↦ ∑ k : Fin n, expWeight ν k *
          ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-u * (ν k * x)) ∂(expMeasure 1)) =
          ∑ k : Fin n, fun u : ℝ ↦ expWeight ν k *
            ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-u * (ν k * x)) ∂(expMeasure 1) := by
        ext u
        simp
      rw [hfn]
      convert hsum using 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hev : (fun u : ℝ ↦ ∑ k : Fin n, expWeight ν k *
          ∫ x : ℝ, (ν k * x) ^ m * Real.exp (-u * (ν k * x)) ∂(expMeasure 1)) =ᶠ[𝓝 s]
        fun u : ℝ ↦ ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ m * Real.exp (-u * weightedSum ν ω)
          ∂(stdExpPi n) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      exact (ih hu).symm
    have heq_deriv := (hderiv_lhs.congr_of_eventuallyEq hev).unique hderiv_rhs
    linarith

private lemma lintegral_Ioi_pow_mul_exp_rpow {u : ℝ} (hu : 0 < u) (r : ℕ) :
    ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (r + 1) * Real.exp (-s * u) * s ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal (u ^ ((r : ℝ) + 1 / 2)) *
        ∫⁻ v : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) := by
  have hu_inv : 0 < u⁻¹ := inv_pos.mpr hu
  have hpre : (fun v : ℝ ↦ u⁻¹ * v) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v
    simp [mul_pos_iff_of_pos_left hu_inv]
  have hmap_vol : Measure.map (fun v : ℝ ↦ u⁻¹ * v) volume = ENNReal.ofReal u • volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hu.ne'), inv_inv, abs_of_pos hu]
  have hsmul_res : (ENNReal.ofReal u • (volume : Measure ℝ)).restrict (Set.Ioi (0 : ℝ)) =
      ENNReal.ofReal u • (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    ext s hs
    simp [Measure.restrict_apply hs]
  have hmap_res : Measure.map (fun v : ℝ ↦ u⁻¹ * v) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal u • volume.restrict (Set.Ioi (0 : ℝ)) := by
    calc
      Measure.map (fun v : ℝ ↦ u⁻¹ * v) (volume.restrict (Set.Ioi (0 : ℝ)))
          = Measure.map (fun v : ℝ ↦ u⁻¹ * v)
              (volume.restrict ((fun v : ℝ ↦ u⁻¹ * v) ⁻¹' Set.Ioi (0 : ℝ))) := by rw [hpre]
      _ = (Measure.map (fun v : ℝ ↦ u⁻¹ * v) volume).restrict (Set.Ioi (0 : ℝ)) :=
          (Measure.restrict_map (measurable_const_mul u⁻¹) measurableSet_Ioi).symm
      _ = ENNReal.ofReal u • volume.restrict (Set.Ioi (0 : ℝ)) := by
          rw [hmap_vol, hsmul_res]
  have hf_meas : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (u ^ (r + 1) * Real.exp (-s * u) * s ^ (-(1 / 2 : ℝ)))) := by
    fun_prop
  have hlint := lintegral_map hf_meas (measurable_const_mul u⁻¹)
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
  rw [hmap_res, lintegral_smul_measure, smul_eq_mul] at hlint
  have hcancel : ENNReal.ofReal u⁻¹ * ENNReal.ofReal u = 1 := by
    rw [← ENNReal.ofReal_mul hu_inv.le, inv_mul_cancel₀ hu.ne', ENNReal.ofReal_one]
  calc
    ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (r + 1) * Real.exp (-s * u) * s ^ (-(1 / 2 : ℝ)))
        = ENNReal.ofReal u⁻¹ * (ENNReal.ofReal u *
            ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (u ^ (r + 1) * Real.exp (-s * u) * s ^ (-(1 / 2 : ℝ)))) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ = ENNReal.ofReal u⁻¹ *
          ∫⁻ v : ℝ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (r + 1) * Real.exp (-(u⁻¹ * v) * u) *
              (u⁻¹ * v) ^ (-(1 / 2 : ℝ))) := by rw [← hlint]
    _ = ∫⁻ v : ℝ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal u⁻¹ *
            ENNReal.ofReal (u ^ (r + 1) * Real.exp (-(u⁻¹ * v) * u) *
              (u⁻¹ * v) ^ (-(1 / 2 : ℝ))) :=
          (lintegral_const_mul _ (hf_meas.comp (measurable_const_mul u⁻¹))).symm
    _ = ∫⁻ v : ℝ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ ((r : ℝ) + 1 / 2)) *
            ENNReal.ofReal (Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
          have hv_pos : 0 < v := hv
          rw [← ENNReal.ofReal_mul hu_inv.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
          congr 1
          have h1 : -(u⁻¹ * v) * u = -v := by field_simp [hu.ne']
          have h2 : (u⁻¹ * v) ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow hu_inv.le hv_pos.le, Real.inv_rpow hu.le, Real.rpow_neg hu.le,
              inv_inv]
          have h3 : u⁻¹ * u ^ (r + 1) * u ^ (1 / 2 : ℝ) = u ^ ((r : ℝ) + 1 / 2) := by
            rw [Real.rpow_add hu, ← Real.rpow_natCast u (r + 1), Nat.cast_add, Nat.cast_one,
              Real.rpow_add hu, Real.rpow_one]
            field_simp [hu.ne']
          rw [h1, h2]
          calc
            u⁻¹ * (u ^ (r + 1) * Real.exp (-v) * (u ^ (1 / 2 : ℝ) * v ^ (-(1 / 2 : ℝ))))
                = (u⁻¹ * u ^ (r + 1) * u ^ (1 / 2 : ℝ)) * (Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) := by
                  ring
            _ = u ^ ((r : ℝ) + 1 / 2) * (Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) := by rw [h3]
    _ = ENNReal.ofReal (u ^ ((r : ℝ) + 1 / 2)) *
          ∫⁻ v : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) :=
          lintegral_const_mul _ (by fun_prop)

private lemma rpow_half_sum_lt {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : ∀ k, 0 < a k) :
    (∑ k : Fin n, a k) ^ (1 / 2 : ℝ) < ∑ k : Fin n, (a k) ^ (1 / 2 : ℝ) := by
  have htwo : ∀ x y : ℝ, 0 < x → 0 < y →
      (x + y) ^ (1 / 2 : ℝ) < x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
    intro x y hx hy
    have h1 : 0 < (x + y) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hx' : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    have hy' : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
    have h2 : 0 < x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by linarith
    refine (sq_lt_sq₀ h1.le h2.le).mp ?_
    have hsq : ∀ z : ℝ, 0 ≤ z → ((z ^ (1 / 2 : ℝ)) ^ 2) = z := fun z hz ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      norm_num
    rw [hsq (x + y) (by linarith), add_sq, hsq x hx.le, hsq y hy.le]
    have hpos : 0 < 2 * x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by positivity
    linarith
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · omega
    · have hsum_pos : 0 < ∑ i : Fin (m' + 1), a i.castSucc :=
        Finset.sum_pos (fun i _ ↦ ha i.castSucc) Finset.univ_nonempty
      have hstep := htwo (∑ i : Fin (m' + 1), a i.castSucc) (a (Fin.last (m' + 1)))
        hsum_pos (ha _)
      rcases eq_or_lt_of_le (show 1 ≤ m' + 1 by omega) with hm1 | hm2
      · have hm0 : m' = 0 := by omega
        subst hm0
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simpa using hstep
      · have hih := ih (by omega) (fun i ↦ ha i.castSucc)
        calc
          (∑ k : Fin (m' + 1 + 1), a k) ^ (1 / 2 : ℝ)
              = (∑ i : Fin (m' + 1), a i.castSucc + a (Fin.last (m' + 1))) ^ (1 / 2 : ℝ) := by
                rw [Fin.sum_univ_castSucc]
          _ < (∑ i : Fin (m' + 1), a i.castSucc) ^ (1 / 2 : ℝ) +
                a (Fin.last (m' + 1)) ^ (1 / 2 : ℝ) := hstep
          _ < (∑ i : Fin (m' + 1), a i.castSucc ^ (1 / 2 : ℝ)) +
                a (Fin.last (m' + 1)) ^ (1 / 2 : ℝ) := by linarith
          _ = ∑ k : Fin (m' + 1 + 1), a k ^ (1 / 2 : ℝ) :=
                (Fin.sum_univ_castSucc (fun k : Fin (m' + 1 + 1) ↦ a k ^ (1 / 2 : ℝ))).symm

private lemma rpow_gt_one_sum_gt {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) {a : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) :
    ∑ k : Fin n, (a k) ^ p < (∑ k : Fin n, a k) ^ p := by
  have htwo : ∀ x y : ℝ, 0 < x → 0 < y → x ^ p + y ^ p < (x + y) ^ p := by
    intro x y hx hy
    have hxy : 0 < x + y := by linarith
    have hx_lt : x / (x + y) < 1 := (div_lt_one hxy).mpr (by linarith)
    have hy_lt : y / (x + y) < 1 := (div_lt_one hxy).mpr (by linarith)
    have hxp : (x / (x + y)) ^ p < x / (x + y) :=
      Real.rpow_lt_self_of_lt_one (div_pos hx hxy) hx_lt hp
    have hyp : (y / (x + y)) ^ p < y / (x + y) :=
      Real.rpow_lt_self_of_lt_one (div_pos hy hxy) hy_lt hp
    rw [Real.div_rpow hx.le hxy.le] at hxp
    rw [Real.div_rpow hy.le hxy.le] at hyp
    have hsum_lt : (x ^ p + y ^ p) / (x + y) ^ p < 1 := by
      rw [add_div]
      have h1 : x / (x + y) + y / (x + y) = 1 := by
        rw [← add_div, div_self hxy.ne']
      linarith
    exact (div_lt_one (Real.rpow_pos_of_pos hxy p)).mp hsum_lt
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · omega
    · have hsum_pos : 0 < ∑ i : Fin (m' + 1), a i.castSucc :=
        Finset.sum_pos (fun i _ ↦ ha i.castSucc) Finset.univ_nonempty
      have hstep := htwo (∑ i : Fin (m' + 1), a i.castSucc) (a (Fin.last (m' + 1)))
        hsum_pos (ha _)
      rcases eq_or_lt_of_le (show 1 ≤ m' + 1 by omega) with hm1 | hm2
      · have hm0 : m' = 0 := by omega
        subst hm0
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simpa using hstep
      · have hih := ih (by omega) (fun i ↦ ha i.castSucc)
        calc
          ∑ k : Fin (m' + 1 + 1), a k ^ p
              = ∑ i : Fin (m' + 1), a i.castSucc ^ p + a (Fin.last (m' + 1)) ^ p := by
                rw [Fin.sum_univ_castSucc]
          _ < (∑ i : Fin (m' + 1), a i.castSucc) ^ p + a (Fin.last (m' + 1)) ^ p := by linarith
          _ < (∑ i : Fin (m' + 1), a i.castSucc + a (Fin.last (m' + 1))) ^ p := hstep
          _ = (∑ k : Fin (m' + 1 + 1), a k) ^ p :=
                congrArg (· ^ p) (Fin.sum_univ_castSucc a).symm

/-- Odd-order non-degeneracy for Laplace weights: when `n ≥ 2` and `μ_0, …, μ_{n-1} > 0` are
distinct, `∑_k laplaceWeight μ k * μ_k^{2r+1} ≠ ∑_k μ_k^{2r+1}` for all `r : ℕ`
(strictly `<` for `r = 0` and strictly `>` for `r ≥ 1`). -/
theorem sum_laplaceWeight_mul_odd_pow_ne_sum_odd_pow {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hpos : ∀ k : Fin n, 0 < μ k) (r : ℕ) :
    ∑ k : Fin n, laplaceWeight μ k * μ k ^ (2 * r + 1) ≠ ∑ k : Fin n, μ k ^ (2 * r + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν : Fin n → ℝ := fun k ↦ (μ k) ^ 2
  have hν_pos : ∀ k : Fin n, 0 < ν k := fun k ↦ sq_pos_of_pos (hpos k)
  have hmeas_S : Measurable (weightedSum ν) := by
    unfold weightedSum
    fun_prop
  have hν_inj : Function.Injective ν := by
    intro a b hab
    have hsub : (μ a - μ b) * (μ a + μ b) = 0 := by
      dsimp [ν] at hab
      linear_combination hab
    have hdiff := (mul_eq_zero.mp hsub).resolve_right (by linarith [hpos a, hpos b])
    exact hinj (sub_eq_zero.mp hdiff)
  let p : ℝ := (r : ℝ) + 1 / 2
  have hp_pos : 0 < p := by positivity
  let C_half : ℝ≥0∞ :=
    ∫⁻ v : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (-(1 / 2 : ℝ)))
  have hChalf_eq : C_half = ENNReal.ofReal (Real.Gamma (1 / 2)) := by
    have hcongr :
        (fun v : ℝ ↦ Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) =
          fun v : ℝ ↦ v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * v)) := by
      ext v
      have hexp : (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) - 1 := by norm_num
      rw [hexp, one_mul, mul_comm]
    have hint_on :
        IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
      rw [hcongr]
      exact TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num) zero_lt_one
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun v : ℝ ↦ Real.exp (-v) * v ^ (-(1 / 2 : ℝ)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      positivity
    have heval : ∫ v : ℝ in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (-(1 / 2 : ℝ)) =
        Real.Gamma (1 / 2) := by
      rw [hcongr,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
      norm_num
    rw [← heval, ofReal_integral_eq_lintegral_ofReal hint_on hnn]
  have hGamma_half_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC0 : C_half ≠ 0 := by
    rw [hChalf_eq, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hCtop : C_half ≠ ⊤ := by
    rw [hChalf_eq]
    exact ENNReal.ofReal_ne_top
  have hsingle_mom : ∀ a : ℝ, 0 < a →
      ∫ x : ℝ, (a * x) ^ p ∂(expMeasure 1) = a ^ p * Real.Gamma (p + 1) := by
    intro a ha
    have hint_rpow := TauCeti.Probability.integral_rpow_expMeasure zero_lt_one (q := p)
      (by linarith)
    rw [one_rpow, div_one, add_comm] at hint_rpow
    have hcongr : (fun x : ℝ ↦ (a * x) ^ p) =ᵐ[expMeasure 1] fun x : ℝ ↦ a ^ p * x ^ p := by
      filter_upwards [ae_expMeasure_pos] with x hx
      exact Real.mul_rpow ha.le hx.le
    rw [integral_congr_ae hcongr, integral_const_mul, hint_rpow]
  have hsingle_lint : ∀ a : ℝ, 0 < a →
      ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ p) ∂(expMeasure 1) =
        ENNReal.ofReal (a ^ p * Real.Gamma (p + 1)) := by
    intro a ha
    have hint : Integrable (fun x : ℝ ↦ (a * x) ^ p) (expMeasure 1) := by
      have h1 := (TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one p).2
        (by linarith)
      refine (h1.const_mul (a ^ p)).congr ?_
      filter_upwards [ae_expMeasure_pos] with x hx
      exact (Real.mul_rpow ha.le hx.le).symm
    have hnn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ ↦ (a * x) ^ p := by
      filter_upwards [ae_expMeasure_pos] with x hx
      exact Real.rpow_nonneg (mul_nonneg ha.le hx.le) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hsingle_mom a ha]
  have hswap_lhs :
      (∫⁻ ω : Fin n → ℝ, ENNReal.ofReal ((weightedSum ν ω) ^ p) ∂(stdExpPi n)) * C_half =
        ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) *
            ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
              Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n)) := by
    have h1 :
        (∫⁻ ω : Fin n → ℝ, ENNReal.ofReal ((weightedSum ν ω) ^ p) ∂(stdExpPi n)) * C_half =
          ∫⁻ ω : Fin n → ℝ, (∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((weightedSum ν ω) ^ (r + 1) * Real.exp (-s * weightedSum ν ω) *
              s ^ (-(1 / 2 : ℝ)))) ∂(stdExpPi n) := by
      rw [← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      have hS : 0 < weightedSum ν ω :=
        Finset.sum_pos (fun k _ ↦ mul_pos (hν_pos k) (hω k)) Finset.univ_nonempty
      exact (lintegral_Ioi_pow_mul_exp_rpow hS r).symm
    have haemeas_swap : AEMeasurable (Function.uncurry fun (ω : Fin n → ℝ) (s : ℝ) ↦
        ENNReal.ofReal ((weightedSum ν ω) ^ (r + 1) * Real.exp (-s * weightedSum ν ω) *
          s ^ (-(1 / 2 : ℝ)))) ((stdExpPi n).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      fun_prop
    rw [h1, lintegral_lintegral_swap haemeas_swap]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ ?_
    have hs_pos : 0 < s := hs
    have hint_s := integrable_weightedSum_pow_mul_exp_neg hν_pos (s := s) hs_pos (r + 1)
    have hnn_s : 0 ≤ᵐ[stdExpPi n] fun ω : Fin n → ℝ ↦
        (weightedSum ν ω) ^ (r + 1) * Real.exp (-s * weightedSum ν ω) := by
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      have hS : 0 ≤ weightedSum ν ω :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
      positivity
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _),
      ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_stdExpPi_pos n] with ω hω
    have hS : 0 ≤ weightedSum ν ω :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
    congr 1
    ring
  have hk_lint : ∀ k : Fin n,
      ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)) =
      ENNReal.ofReal (ν k ^ p * Real.Gamma (p + 1)) * C_half := by
    intro k
    have h1 :
        ∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) *
            ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)) =
        ∫⁻ s : ℝ in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal ((ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) *
            s ^ (-(1 / 2 : ℝ))) ∂(expMeasure 1) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ ?_
      have hs_pos : 0 < s := hs
      have hint_s := integral_pow_mul_exp_neg_expMeasure (hν_pos k) hs_pos (r + 1)
      have hnn_s : 0 ≤ᵐ[expMeasure 1] fun x : ℝ ↦
          (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) := by
        filter_upwards [ae_expMeasure_pos] with x hx
        have hnx : 0 ≤ ν k * x := mul_nonneg (hν_pos k).le hx.le
        positivity
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _),
        ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_expMeasure_pos] with x hx
      have hnx : 0 ≤ ν k * x := mul_nonneg (hν_pos k).le hx.le
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
      congr 1
      ring
    rw [h1, ← lintegral_lintegral_swap (by fun_prop)]
    have h2 :
        (∫⁻ x : ℝ, (∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) *
            s ^ (-(1 / 2 : ℝ)))) ∂(expMeasure 1)) =
        ∫⁻ x : ℝ, ENNReal.ofReal ((ν k * x) ^ p) * C_half ∂(expMeasure 1) := by
      have hae : ∀ᵐ x : ℝ ∂(expMeasure 1),
          (∫⁻ s : ℝ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) *
              s ^ (-(1 / 2 : ℝ)))) =
          ENNReal.ofReal ((ν k * x) ^ p) * C_half := by
        filter_upwards [ae_expMeasure_pos] with x hx
        exact lintegral_Ioi_pow_mul_exp_rpow (mul_pos (hν_pos k) hx) r
      exact lintegral_congr_ae hae
    rw [h2, lintegral_mul_const _ (by fun_prop), hsingle_lint (ν k) (hν_pos k)]
  have hk_intOn : ∀ k : Fin n,
      IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) *
        ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1))
        (Set.Ioi (0 : ℝ)) := by
    intro k
    have hmeas_int : StronglyMeasurable (fun s : ℝ ↦
        ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)) :=
      (by fun_prop : StronglyMeasurable (fun q : ℝ × ℝ ↦
        (ν k * q.2) ^ (r + 1) * Real.exp (-q.1 * (ν k * q.2)))).integral_prod_right'
    refine ⟨((by fun_prop : StronglyMeasurable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))).mul
      hmeas_int).aestronglyMeasurable, ?_⟩
    have hcongr : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)‖ₑ =
        ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hs
      have hint_nonneg : 0 ≤ ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x))
          ∂(expMeasure 1) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_expMeasure_pos] with x hx
        have hnx : 0 ≤ ν k * x := mul_nonneg (hν_pos k).le hx.le
        positivity
      have hprod_nn : 0 ≤ s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1) := by
        positivity [Real.rpow_nonneg hs_pos.le (-(1 / 2 : ℝ))]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hprod_nn]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr, hk_lint k]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hCtop)
  have hk_bochner : ∀ k : Fin n,
      ∫ s : ℝ in Set.Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) *
        ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1) =
      ν k ^ p * Real.Gamma (p + 1) * C_half.toReal := by
    intro k
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ ↦
        s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hs
      have hint_nonneg : 0 ≤ ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x))
          ∂(expMeasure 1) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_expMeasure_pos] with x hx
        have hnx : 0 ≤ ν k * x := mul_nonneg (hν_pos k).le hx.le
        positivity
      positivity [Real.rpow_nonneg hs_pos.le (-(1 / 2 : ℝ))]
    have h1 := ofReal_integral_eq_lintegral_ofReal (hk_intOn k) hnn
    rw [hk_lint k, ← ENNReal.ofReal_toReal hCtop,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hν_pos k).le _)
        (Real.Gamma_pos_of_pos (by linarith)).le)] at h1
    exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hν_pos k).le _)
        (Real.Gamma_pos_of_pos (by linarith)).le) ENNReal.toReal_nonneg) |>.mp h1
  have hS_intOn :
      IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) *
        ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
          Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n)) (Set.Ioi (0 : ℝ)) := by
    have hsum_int : IntegrableOn (fun s : ℝ ↦ ∑ k : Fin n, expWeight ν k *
        (s ^ (-(1 / 2 : ℝ)) *
          ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)))
        (Set.Ioi (0 : ℝ)) := by
      rw [IntegrableOn]
      exact integrable_sum_finset _ fun k _ ↦ (hk_intOn k).const_mul _
    refine hsum_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    rw [integral_weightedSum_pow_mul_exp_neg_eq hν_inj hν_pos (r + 1) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_lint_lt :
      ∫⁻ ω : Fin n → ℝ, ENNReal.ofReal ((weightedSum ν ω) ^ p) ∂(stdExpPi n) < ⊤ := by
    have hnn_S : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ ↦
        s ^ (-(1 / 2 : ℝ)) *
          ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
            Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hs
      have hint_nn : 0 ≤ ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
          Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_stdExpPi_pos n] with ω hω
        have hS : 0 ≤ weightedSum ν ω :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
        positivity
      positivity [Real.rpow_nonneg hs_pos.le (-(1 / 2 : ℝ))]
    have hfin := ofReal_integral_eq_lintegral_ofReal hS_intOn hnn_S
    rw [← hswap_lhs] at hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hC0] at hfin
    exact ENNReal.ofReal_ne_top hfin
  have hS_int : Integrable (fun ω : Fin n → ℝ ↦ (weightedSum ν ω) ^ p) (stdExpPi n) := by
    refine ⟨by fun_prop, ?_⟩
    have hcongr : ∀ᵐ ω : Fin n → ℝ ∂(stdExpPi n),
        ‖(weightedSum ν ω) ^ p‖ₑ = ENNReal.ofReal ((weightedSum ν ω) ^ p) := by
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      have hS : 0 ≤ weightedSum ν ω :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hS _)]
    rw [HasFiniteIntegral, lintegral_congr_ae hcongr]
    exact hS_lint_lt
  have hS_mom_eq :
      ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ p ∂(stdExpPi n) =
        Real.Gamma (p + 1) * ∑ k : Fin n, laplaceWeight μ k * μ k ^ (2 * r + 1) := by
    have hnn_S_omega : 0 ≤ᵐ[stdExpPi n] fun ω : Fin n → ℝ ↦ (weightedSum ν ω) ^ p := by
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      have hS : 0 ≤ weightedSum ν ω :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
      exact Real.rpow_nonneg hS _
    have hnn_S_s : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s : ℝ ↦
        s ^ (-(1 / 2 : ℝ)) *
          ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
            Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := hs
      have hint_nn : 0 ≤ ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
          Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_stdExpPi_pos n] with ω hω
        have hS : 0 ≤ weightedSum ν ω :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_pos k).le (hω k).le
        positivity
      positivity [Real.rpow_nonneg hs_pos.le (-(1 / 2 : ℝ))]
    have h1 := ofReal_integral_eq_lintegral_ofReal hS_int hnn_S_omega
    have h2 := ofReal_integral_eq_lintegral_ofReal hS_intOn hnn_S_s
    have h3 : ENNReal.ofReal ((∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ p ∂(stdExpPi n)) *
        C_half.toReal) =
        ENNReal.ofReal (∫ s : ℝ in Set.Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) *
          ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
            Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n)) := by
      rw [ENNReal.ofReal_mul (integral_nonneg_of_ae hnn_S_omega), h1,
        ENNReal.ofReal_toReal hCtop, hswap_lhs, h2]
    have hreal_eq := ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (integral_nonneg_of_ae hnn_S_omega) ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae hnn_S_s) |>.mp h3
    have hboch_rhs :
        ∫ s : ℝ in Set.Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) *
          ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
            Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n) =
        (Real.Gamma (p + 1) * ∑ k : Fin n, laplaceWeight μ k * μ k ^ (2 * r + 1)) *
          C_half.toReal := by
      have hcongr_fn : Set.EqOn
          (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) *
            ∫ ω : Fin n → ℝ, (weightedSum ν ω) ^ (r + 1) *
              Real.exp (-s * weightedSum ν ω) ∂(stdExpPi n))
          (fun s : ℝ ↦ ∑ k : Fin n, expWeight ν k * (s ^ (-(1 / 2 : ℝ)) *
            ∫ x : ℝ, (ν k * x) ^ (r + 1) * Real.exp (-s * (ν k * x)) ∂(expMeasure 1)))
          (Set.Ioi (0 : ℝ)) := by
        intro s (hs : s ∈ Set.Ioi (0 : ℝ))
        dsimp only
        rw [integral_weightedSum_pow_mul_exp_neg_eq hν_inj hν_pos (r + 1) hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_fn,
        integral_sum_finset _ fun k _ ↦ (hk_intOn k).const_mul _]
      simp_rw [integral_const_mul, hk_bochner]
      have hpow_eq : ∀ k : Fin n, ν k ^ p = μ k ^ (2 * r + 1) := by
        intro k
        dsimp [ν, p]
        rw [← Real.rpow_natCast (μ k) 2, ← Real.rpow_mul (hpos k).le]
        have hexp : ((2 : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) = ((2 * r + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      simp_rw [laplaceWeight_eq_expWeight_sq, hpow_eq]
      dsimp [ν]
      symm
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hboch_rhs] at hreal_eq
    have hChalf_pos : 0 < C_half.toReal :=
      ENNReal.toReal_pos hC0 hCtop
    exact mul_right_cancel₀ hChalf_pos.ne' hreal_eq
  have hpure_mom :
      ∫ ω : Fin n → ℝ, (∑ k : Fin n, (ν k * ω k) ^ p) ∂(stdExpPi n) =
        Real.Gamma (p + 1) * ∑ k : Fin n, μ k ^ (2 * r + 1) := by
    have hint1 : ∀ k : Fin n, Integrable (fun x : ℝ ↦ (ν k * x) ^ p) (expMeasure 1) := by
      intro k
      have hbase := (TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one p).2
        (by linarith)
      refine (hbase.const_mul (ν k ^ p)).congr ?_
      filter_upwards [ae_expMeasure_pos] with x hx
      exact (Real.mul_rpow (hν_pos k).le hx.le).symm
    have hint_k : ∀ k : Fin n,
        Integrable (fun ω : Fin n → ℝ ↦ (ν k * ω k) ^ p) (stdExpPi n) := by
      intro k
      have heval := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) k
      have hmeval : Measurable (Function.eval k : (Fin n → ℝ) → ℝ) := measurable_pi_apply k
      have hg : Integrable (fun x : ℝ ↦ (ν k * x) ^ p) ((stdExpPi n).map (Function.eval k)) := by
        dsimp [stdExpPi]
        rw [heval.map_eq]
        exact hint1 k
      exact (integrable_map_measure hg.aestronglyMeasurable hmeval.aemeasurable).mp hg
    have hval_k : ∀ k : Fin n,
        ∫ ω : Fin n → ℝ, (ν k * ω k) ^ p ∂(stdExpPi n) =
          Real.Gamma (p + 1) * μ k ^ (2 * r + 1) := by
      intro k
      have heval := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) k
      have hmeval : Measurable (Function.eval k : (Fin n → ℝ) → ℝ) := measurable_pi_apply k
      have hg : AEStronglyMeasurable (fun x : ℝ ↦ (ν k * x) ^ p)
          ((stdExpPi n).map (Function.eval k)) := by
        dsimp [stdExpPi]
        rw [heval.map_eq]
        exact (hint1 k).aestronglyMeasurable
      have hcomp : ∫ ω : Fin n → ℝ, (ν k * ω k) ^ p ∂(stdExpPi n) =
          ∫ x : ℝ, (ν k * x) ^ p ∂(expMeasure 1) := by
        have hm := integral_map hmeval.aemeasurable hg
        dsimp [stdExpPi] at hm ⊢
        rw [heval.map_eq] at hm
        exact hm.symm
      have hcongr : ∫ x : ℝ, (ν k * x) ^ p ∂(expMeasure 1) =
          ∫ x : ℝ, ν k ^ p * x ^ p ∂(expMeasure 1) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_expMeasure_pos] with x hx
        exact Real.mul_rpow (hν_pos k).le hx.le
      rw [hcomp, hcongr, integral_const_mul,
        TauCeti.Probability.integral_rpow_expMeasure zero_lt_one (q := p) (by linarith),
        Real.one_rpow, div_one, add_comm 1 p]
      have hpow_eq : ν k ^ p = μ k ^ (2 * r + 1) := by
        dsimp [ν, p]
        rw [← Real.rpow_natCast (μ k) 2, ← Real.rpow_mul (hpos k).le]
        have hexp : ((2 : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) = ((2 * r + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      rw [hpow_eq, mul_comm]
    rw [integral_sum_finset _ fun k _ ↦ hint_k k]
    simp_rw [hval_k, ← Finset.mul_sum]
  have hint_pure_sum :
      Integrable (fun ω : Fin n → ℝ ↦ ∑ k : Fin n, (ν k * ω k) ^ p) (stdExpPi n) := by
    refine integrable_sum_finset _ fun k _ ↦ ?_
    have hint1 : Integrable (fun x : ℝ ↦ (ν k * x) ^ p) (expMeasure 1) := by
      have hbase := (TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one p).2
        (by linarith)
      refine (hbase.const_mul (ν k ^ p)).congr ?_
      filter_upwards [ae_expMeasure_pos] with x hx
      exact (Real.mul_rpow (hν_pos k).le hx.le).symm
    have heval := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) k
    have hmeval : Measurable (Function.eval k : (Fin n → ℝ) → ℝ) := measurable_pi_apply k
    have hg : Integrable (fun x : ℝ ↦ (ν k * x) ^ p) ((stdExpPi n).map (Function.eval k)) := by
      dsimp [stdExpPi]
      rw [heval.map_eq]
      exact hint1
    exact (integrable_map_measure hg.aestronglyMeasurable hmeval.aemeasurable).mp hg
  have hGamma_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  intro heq
  rcases r with _ | r'
  · have hp_half : p = 1 / 2 := by simp [p]
    have hae_lt : ∀ᵐ ω : Fin n → ℝ ∂(stdExpPi n),
        (weightedSum ν ω) ^ p < ∑ k : Fin n, (ν k * ω k) ^ p := by
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      rw [hp_half]
      exact rpow_half_sum_lt hn fun k ↦ mul_pos (hν_pos k) (hω k)
    have hdiff_nn : 0 ≤ᵐ[stdExpPi n]
        fun ω : Fin n → ℝ ↦ (∑ k : Fin n, (ν k * ω k) ^ p) - (weightedSum ν ω) ^ p := by
      filter_upwards [hae_lt] with ω hω
      simp only [Pi.zero_apply]
      linarith
    have hdiff_int0 :
        ∫ ω : Fin n → ℝ,
          ((∑ k : Fin n, (ν k * ω k) ^ p) - (weightedSum ν ω) ^ p) ∂(stdExpPi n) = 0 := by
      rw [integral_sub hint_pure_sum hS_int, hpure_mom, hS_mom_eq, heq, sub_self]
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
      (hint_pure_sum.sub hS_int)).1 hdiff_int0
    have hfalse : ∀ᵐ _ : Fin n → ℝ ∂(stdExpPi n), False := by
      filter_upwards [hae_lt, hae_zero] with ω h1 h2
      simp only [Pi.zero_apply] at h2
      linarith
    exact ae_iff.mp hfalse |> fun h0 ↦ by
      have huniv : (stdExpPi n) Set.univ = 0 := by
        simp only [not_false_eq_true, Set.ofPred_true] at h0
        exact h0
      simp at huniv
  · have hp_gt1 : 1 < p := by
      dsimp [p]
      push_cast
      linarith
    have hae_gt : ∀ᵐ ω : Fin n → ℝ ∂(stdExpPi n),
        ∑ k : Fin n, (ν k * ω k) ^ p < (weightedSum ν ω) ^ p := by
      filter_upwards [ae_stdExpPi_pos n] with ω hω
      exact rpow_gt_one_sum_gt hn hp_gt1 fun k ↦ mul_pos (hν_pos k) (hω k)
    have hdiff_nn : 0 ≤ᵐ[stdExpPi n]
        fun ω : Fin n → ℝ ↦ (weightedSum ν ω) ^ p - ∑ k : Fin n, (ν k * ω k) ^ p := by
      filter_upwards [hae_gt] with ω hω
      simp only [Pi.zero_apply]
      linarith
    have hdiff_int0 :
        ∫ ω : Fin n → ℝ,
          ((weightedSum ν ω) ^ p - ∑ k : Fin n, (ν k * ω k) ^ p) ∂(stdExpPi n) = 0 := by
      rw [integral_sub hS_int hint_pure_sum, hS_mom_eq, hpure_mom, heq, sub_self]
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
      (hS_int.sub hint_pure_sum)).1 hdiff_int0
    have hfalse : ∀ᵐ _ : Fin n → ℝ ∂(stdExpPi n), False := by
      filter_upwards [hae_gt, hae_zero] with ω h1 h2
      simp only [Pi.zero_apply] at h2
      linarith
    exact ae_iff.mp hfalse |> fun h0 ↦ by
      have huniv : (stdExpPi n) Set.univ = 0 := by
        simp only [not_false_eq_true, Set.ofPred_true] at h0
        exact h0
      simp at huniv

end Papers.arxiv_2203_10495
