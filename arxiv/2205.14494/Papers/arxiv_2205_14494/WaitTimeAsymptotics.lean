module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2205_14494.ExpectedWait

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Upper-Bound Sharpness and Large-`k` Asymptotics for `waitTimeConst`

This module formalizes the two-bin-regime upper-bound sharpness limit, the corrected spike-simplex
lower bound and positive-exponent counterexample, and the large-`k` strict lower bound and
asymptotic expansion of `waitTimeConst k` (`c_k`) from Section 5.1 of `arXiv:2205.14494`:

- **Spike-simplex sharpness and exponent-sign repair**: `Papers.«arxiv-2205.14494».spikeSimplex`,
  `Papers.«arxiv-2205.14494».loadNorm_pow_spikeSimplex`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_spikeSimplex`,
  `Papers.«arxiv-2205.14494».integral_waitTime_spikeSimplex_ge_corrected`,
  `Papers.«arxiv-2205.14494».tendsto_integral_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».prop_expected_wait_sharpness`, and
  `Papers.«arxiv-2205.14494».erratum_spikeSimplex_pos_exp_counterexample`.
- **Strict lower bound and corrected asymptotic expansion of `c_k`**:
  `Papers.«arxiv-2205.14494».div_exp_one_lt_waitTimeConst` (`k / e < c_k` for all `1 ≤ k`),
  `Papers.«arxiv-2205.14494».log_waitTimeConst_asymptotic` (`O(1 / k^2)` error for `log (e * c_k /
  k)`),
  `Papers.«arxiv-2205.14494».waitTimeConst_asymptotic_corrected` (`O((log k)^2 / k^2)` relative
  error),
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_tendsto_atTop`,
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_not_isBigO`,
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_unscaled_not_isBigO`, and
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_counterexample`.

## Main declarations

* `Papers.«arxiv-2205.14494».spikeSimplex`, `Papers.«arxiv-2205.14494».loadNorm_pow_spikeSimplex`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_spikeSimplex`
* `Papers.«arxiv-2205.14494».integral_waitTime_spikeSimplex_ge_corrected`,
  `Papers.«arxiv-2205.14494».tendsto_integral_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».prop_expected_wait_sharpness`
* `Papers.«arxiv-2205.14494».erratum_spikeSimplex_pos_exp_counterexample`
* `Papers.«arxiv-2205.14494».div_exp_one_lt_waitTimeConst`,
  `Papers.«arxiv-2205.14494».log_waitTimeConst_asymptotic`,
  `Papers.«arxiv-2205.14494».waitTimeConst_asymptotic_corrected`
* `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_tendsto_atTop`,
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_not_isBigO`,
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_unscaled_not_isBigO`,
  `Papers.«arxiv-2205.14494».erratum_waitTimeConst_asymptotic_counterexample`

## Source correspondence

Formalizes Section 5.1 (lines 556–572) of `arXiv:2205.14494`
(`max-loaded-bin_fin.tex`):

* Proposition (2) spike family, corrected integrand lower bound, and sharpness (lines 558,
  565–568): `Papers.«arxiv-2205.14494».spikeSimplex`,
  `Papers.«arxiv-2205.14494».loadNorm_pow_spikeSimplex`,
  `Papers.«arxiv-2205.14494».integral_waitTime_spikeSimplex_ge_corrected`,
  `Papers.«arxiv-2205.14494».tendsto_integral_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_spikeSimplex`,
  `Papers.«arxiv-2205.14494».prop_expected_wait_sharpness`.
* Lower bound `c_k > k / e` and asymptotic expansion (lines 569–572):
  `Papers.«arxiv-2205.14494».div_exp_one_lt_waitTimeConst`,
  `Papers.«arxiv-2205.14494».log_waitTimeConst_asymptotic`,
  `Papers.«arxiv-2205.14494».waitTimeConst_asymptotic_corrected`.

-/

@[expose] public section

noncomputable section

open Asymptotics Convexity Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2205_14494

/-! ### Spike distribution, Proposition (2) sharpness, and the line-566 erratum -/

section SpikeOptimality

/-- Two-regime spike distribution `spikeSimplex n hn a ha` on `Fin n` (`n ≥ 2`, `a ∈ (0, 1)`),
putting mass `a` on bin `0` and `(1 - a) / (n - 1)` on each remaining bin `1, ..., n - 1`. -/
def spikeSimplex (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Convexity.StdSimplex ℝ≥0 (Fin n) :=
  let aNN : ℝ≥0 := Real.toNNReal a
  let bNN : ℝ≥0 := Real.toNNReal ((1 - a) / ((n - 1 : ℕ) : ℝ))
  { weights := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ if i.1 = 0 then aNN else bNN
    nonneg := fun _ ↦ bot_le
    total := by
      classical
      rw [Finsupp.sum_fintype _ _ (by simp)]
      apply NNReal.coe_injective
      simp only [Finsupp.coe_equivFunOnFinite_symm, NNReal.coe_sum, NNReal.coe_one]
      let i0 : Fin n := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have ha0 : 0 ≤ a := (Set.mem_Ioo.mp ha).1.le
      have hb0 : 0 ≤ (1 - a) / ((n - 1 : ℕ) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Set.mem_Ioo.mp ha).2.le) (Nat.cast_nonneg (n - 1))
      have hi0 : ((if i0.1 = 0 then aNN else bNN : ℝ≥0) : ℝ) = a := by
        simp [i0, aNN, Real.coe_toNNReal a ha0]
      have hcard : (Finset.univ.erase i0 : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      have hrest : ∑ i ∈ Finset.univ.erase i0,
          ((if i.1 = 0 then aNN else bNN : ℝ≥0) : ℝ) = 1 - a := by
        have hcongr : ∑ i ∈ Finset.univ.erase i0,
            ((if i.1 = 0 then aNN else bNN : ℝ≥0) : ℝ) =
            ∑ _i ∈ Finset.univ.erase i0, (bNN : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne0 : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
          simp [hne0]
        rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
        have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [bNN]
        rw [Real.coe_toNNReal _ hb0]
        field_simp [hn1]
      rw [hi0, hrest]
      ring }

/-- Weight of bin `0` in `spikeSimplex n hn a ha` equals `a`. -/
@[simp, grind =]
theorem spikeSimplex_weights_zero (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ((spikeSimplex n hn a ha).weights ⟨0, by omega⟩ : ℝ) = a := by
  simp [spikeSimplex, Real.coe_toNNReal a (Set.mem_Ioo.mp ha).1.le]

/-- Weight of any nonzero bin `i` in `spikeSimplex n hn a ha` equals `(1 - a) / (n - 1)`. -/
theorem spikeSimplex_weights_ne_zero {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin n} (hi : i.1 ≠ 0) :
    ((spikeSimplex n hn a ha).weights i : ℝ) = (1 - a) / ((n - 1 : ℕ) : ℝ) := by
  have hb0 : 0 ≤ (1 - a) / ((n - 1 : ℕ) : ℝ) :=
    div_nonneg (sub_nonneg.mpr (Set.mem_Ioo.mp ha).2.le) (Nat.cast_nonneg (n - 1))
  simp [spikeSimplex, hi, Real.coe_toNNReal _ hb0]

/-- Explicit `k`-th power of the `k`-norm of `spikeSimplex n hn a ha`:
`‖spikeSimplex n hn a ha‖_k ^ k = a ^ k + (1 - a) ^ k / (n - 1) ^ (k - 1)`. -/
theorem loadNorm_pow_spikeSimplex (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    loadNorm (spikeSimplex n hn a ha) k ^ k =
      a ^ k + (1 - a) ^ k / ((n - 1 : ℕ) : ℝ) ^ (k - 1) := by
  classical
  rw [loadNorm_pow _ hk]
  let i0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : ((spikeSimplex n hn a ha).weights i0 : ℝ) ^ k = a ^ k := by
    rw [spikeSimplex_weights_zero]
  have hcard : (Finset.univ.erase i0 : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
  have hrest : ∑ i ∈ Finset.univ.erase i0,
      ((spikeSimplex n hn a ha).weights i : ℝ) ^ k =
      (1 - a) ^ k / ((n - 1 : ℕ) : ℝ) ^ (k - 1) := by
    have hcongr : ∑ i ∈ Finset.univ.erase i0, ((spikeSimplex n hn a ha).weights i : ℝ) ^ k =
        ∑ _i ∈ Finset.univ.erase i0, ((1 - a) / ((n - 1 : ℕ) : ℝ)) ^ k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne0 : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      rw [spikeSimplex_weights_ne_zero hn a ha hne0]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, div_pow]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_split : ((n - 1 : ℕ) : ℝ) ^ k = ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow_split]
    field_simp [hn1_ne]
  rw [hi0, hrest]

/-- As `n → ∞`, `loadNorm (spikeSimplex (n + 2) _ a ha) k → a` for `2 ≤ k`. -/
theorem tendsto_loadNorm_spikeSimplex (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ loadNorm (spikeSimplex (n + 2) (by omega) a ha) k) atTop (𝓝 a) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_sub_pos : 0 < k - 1 := by omega
  have hpow_base : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k - 1)) atTop atTop :=
    (tendsto_pow_atTop hk_sub_pos.ne').comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hterm0 : Tendsto (fun n : ℕ ↦ (1 - a) ^ k / ((n + 1 : ℕ) : ℝ) ^ (k - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow_base
  have hpow_tendsto :
      Tendsto (fun n : ℕ ↦ loadNorm (spikeSimplex (n + 2) (by omega) a ha) k ^ k)
        atTop (𝓝 (a ^ k)) := by
    have hfun : (fun n : ℕ ↦ loadNorm (spikeSimplex (n + 2) (by omega) a ha) k ^ k) =
        fun n ↦ a ^ k + (1 - a) ^ k / ((n + 1 : ℕ) : ℝ) ^ (k - 1) := by
      ext n
      simpa using loadNorm_pow_spikeSimplex (n + 2) (by omega) a ha hk1
    rw [hfun]
    simpa using tendsto_const_nhds.add hterm0
  have hroot := (Real.continuous_rpow_const (one_div_pos.mpr hk_pos).le).continuousAt.tendsto.comp
    hpow_tendsto
  have hrhs : (a ^ k) ^ (1 / (k : ℝ)) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.1.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rw [hrhs] at hroot
  refine hroot.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (loadNorm_nonneg _ _), mul_one_div_cancel hk_pos.ne',
    Real.rpow_one]

/-- Integral lower bound on the expected waiting time for `spikeSimplex n hn a ha`: for `n ≥ 2`,
`k ≥ 1`, `a ∈ (0, 1)`, and i.i.d. throws with distribution `spikeSimplex n hn a ha`,
`∫_0^∞ expTrunc k (a * t) * exp (-a * t) * exp (-(1 - a)^k * t^k / ((n - 1)^{k - 1} * k!)) dt ≤
E[waitTime X k]`. -/
theorem integral_waitTime_spikeSimplex_ge_corrected {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {P : Measure Ω} {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure (spikeSimplex n hn a ha)) P)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Set.Ioi (0 : ℝ),
        expTrunc k (a * t) * Real.exp (-(a * t)) *
          Real.exp (-((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))) ≤
      ∫ ω, (waitTime X k ω : ℝ) ∂P := by
  rw [integral_natCast_waitTime_eq_flajolet hind hX k]
  let g : ℝ → ℝ := fun t ↦
    expTrunc k (a * t) * Real.exp (-(a * t)) *
      Real.exp (-((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ))))
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ expTrunc k (a * t) * Real.exp (-(a * t)))
        (Set.Ioi (0 : ℝ)) := by
      simp_rw [expTrunc_def, Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hterm := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi j ha.1).const_mul
        (a ^ j / (j.factorial : ℝ))
      refine IntegrableOn.congr_fun hterm (fun t _ ↦ ?_) measurableSet_Ioi
      rw [mul_pow]
      ring
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous g := by
        dsimp only [g]
        fun_prop
      exact hcont.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_)
      rw [Set.mem_Ioi] at ht
      have htrunc_nn : 0 ≤ expTrunc k (a * t) := expTrunc_nonneg k (mul_nonneg ha.1.le ht.le)
      have hexp_le1 : Real.exp
          (-((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)) := by
          have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
          positivity
        linarith
      have hg_nn : 0 ≤ g t :=
        mul_nonneg (mul_nonneg htrunc_nn (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hg_nn]
      exact mul_le_of_le_one_right (mul_nonneg htrunc_nn (Real.exp_pos _).le) hexp_le1
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      g t ≤ ∏ i : Fin n,
        expTrunc k (((spikeSimplex n hn a ha).weights i : ℝ) * t) *
          Real.exp (-(((spikeSimplex n hn a ha).weights i : ℝ) * t)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    let i0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hi0 : expTrunc k (((spikeSimplex n hn a ha).weights i0 : ℝ) * t) *
        Real.exp (-(((spikeSimplex n hn a ha).weights i0 : ℝ) * t)) =
        expTrunc k (a * t) * Real.exp (-(a * t)) := by
      rw [spikeSimplex_weights_zero]
    have hcard : (Finset.univ.erase i0 : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    have hrest_ge : Real.exp (-((1 - a) ^ k * t ^ k /
        (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))) ≤
        ∏ i ∈ Finset.univ.erase i0,
          expTrunc k (((spikeSimplex n hn a ha).weights i : ℝ) * t) *
            Real.exp (-(((spikeSimplex n hn a ha).weights i : ℝ) * t)) := by
      have hterm_ge : ∀ i ∈ Finset.univ.erase i0,
          Real.exp (-(((1 - a) / ((n - 1 : ℕ) : ℝ) * t) ^ k / (k.factorial : ℝ))) ≤
            expTrunc k (((spikeSimplex n hn a ha).weights i : ℝ) * t) *
              Real.exp (-(((spikeSimplex n hn a ha).weights i : ℝ) * t)) := by
        intro i hi
        have hne0 : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        rw [spikeSimplex_weights_ne_zero hn a ha hne0]
        simpa only [neg_div] using exp_neg_div_factorial_le_expTrunc_mul_exp hk
          (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.2.le) (Nat.cast_nonneg (n - 1))) ht.le)
      have hprod_ge := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm_ge
      rw [Finset.prod_const, hcard, ← Real.exp_nat_mul] at hprod_ge
      refine hprod_ge.trans_eq' ?_
      congr 1
      have hpow_split : ((n - 1 : ℕ) : ℝ) ^ k =
          ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_pow, div_pow, hpow_split]
      field_simp [hn1_ne, hkfact_ne]
    rw [hi0]
    exact mul_le_mul_of_nonneg_left hrest_ge
      (mul_nonneg (expTrunc_nonneg k (mul_nonneg ha.1.le ht.le)) (Real.exp_pos _).le)
  exact setIntegral_mono_on hg_int (flajolet_integrableOn _ k) measurableSet_Ioi hpt

private lemma integral_expTrunc_mul_exp_Ioi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), expTrunc k (a * t) * Real.exp (-(a * t)) = (k : ℝ) / a := by
  simp_rw [expTrunc_def, Finset.sum_mul]
  have hint : ∀ j ∈ Finset.range k,
      IntegrableOn (fun t : ℝ ↦ (a * t) ^ j / (j.factorial : ℝ) * Real.exp (-(a * t)))
        (Set.Ioi (0 : ℝ)) := fun j _ ↦ by
    have h := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi j ha).const_mul
      (a ^ j / (j.factorial : ℝ))
    refine IntegrableOn.congr_fun h (fun t _ ↦ ?_) measurableSet_Ioi
    rw [mul_pow]
    ring
  rw [integral_finsetSum _ hint]
  have hsum_val : (∑ j ∈ Finset.range k,
      ∫ t in Set.Ioi (0 : ℝ), (a * t) ^ j / (j.factorial : ℝ) * Real.exp (-(a * t))) =
      ∑ _j ∈ Finset.range k, (1 / a) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : (fun t : ℝ ↦ (a * t) ^ j / (j.factorial : ℝ) * Real.exp (-(a * t))) =
        fun t : ℝ ↦ (a ^ j / (j.factorial : ℝ)) * (t ^ j * Real.exp (-(a * t))) := by
      ext t; rw [mul_pow]; ring
    rw [hcongr, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi j ha, pow_succ']
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [ha.ne', hj_ne]
  rw [hsum_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Limit of the expected waiting time for `spikeSimplex`: for `2 ≤ k` and `a ∈ (0, 1)`,
`E[waitTime X k] → k / a` as `n → ∞`. -/
theorem tendsto_integral_waitTime_spikeSimplex (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω : ℕ → Fin (n + 2), (waitTime (fun j x ↦ x j) k ω : ℝ)
          ∂canonicalBallsMeasure (spikeSimplex (n + 2) (by omega) a ha))
      atTop (𝓝 ((k : ℝ) / a)) := by
  have hk1 : 1 ≤ k := by omega
  let F : ℕ → ℝ → ℝ := fun n t ↦
    expTrunc k (a * t) * Real.exp (-(a * t)) *
      Real.exp (-((1 - a) ^ k * t ^ k / (((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ))))
  let bound : ℝ → ℝ := fun t ↦ expTrunc k (a * t) * Real.exp (-(a * t))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    simp_rw [bound, expTrunc_def, Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have h := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi j ha.1).const_mul
      (a ^ j / (j.factorial : ℝ))
    refine IntegrableOn.congr_fun h (fun t _ ↦ ?_) measurableSet_Ioi
    rw [mul_pow]; ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n ↦ by
      have hcont : Continuous (F n) := by dsimp only [F]; fun_prop
      exact hcont.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F n t‖ ≤ bound t :=
    fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ by
      rw [Set.mem_Ioi] at ht
      have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
      have hexp_le : Real.exp
          (-((1 - a) ^ k * t ^ k / (((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (1 - a) ^ k * t ^ k / (((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)) := by
          positivity
        linarith
      have htrunc_nn : 0 ≤ expTrunc k (a * t) := expTrunc_nonneg k (mul_nonneg ha.1.le ht.le)
      have hF_nn : 0 ≤ F n t :=
        mul_nonneg (mul_nonneg htrunc_nn (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hF_nn]
      exact mul_le_of_le_one_right (mul_nonneg htrunc_nn (Real.exp_pos _).le) hexp_le)
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n ↦ F n t) atTop (𝓝 (bound t)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t _ ↦ by
      have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ))
          atTop atTop :=
        Tendsto.atTop_mul_const (Nat.cast_pos.mpr (Nat.factorial_pos k))
          ((tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      have harg : Tendsto
          (fun n : ℕ ↦
            -((1 - a) ^ k * t ^ k / (((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ))))
          atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop hpow).neg.trans (by simp)
      have hexp_lim :
          Tendsto
            (fun n ↦
              Real.exp (-((1 - a) ^ k * t ^ k / (((n + 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))))
            atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp harg
      simpa [F, bound] using tendsto_const_nhds.mul hexp_lim)
  have hlim_lb : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F n t) atTop (𝓝 ((k : ℝ) / a)) := by
    rw [← integral_expTrunc_mul_exp_Ioi k ha.1]
    exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hlim_ub :
      Tendsto (fun n : ℕ ↦ (k : ℝ) / loadNorm (spikeSimplex (n + 2) (by omega) a ha) k)
        atTop (𝓝 ((k : ℝ) / a)) :=
    tendsto_const_nhds.div (tendsto_loadNorm_spikeSimplex a ha hk) ha.1.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lb hlim_ub (fun n ↦ ?_) (fun n ↦ ?_)
  · simpa [F] using integral_waitTime_spikeSimplex_ge_corrected (n := n + 2) (by omega) a ha
      (iIndepFun_eval_canonicalBallsMeasure _) (hasLaw_eval_canonicalBallsMeasure _) hk1
  · exact (cor_expected_wait (iIndepFun_eval_canonicalBallsMeasure _)
      (hasLaw_eval_canonicalBallsMeasure _) hk1).2

/-- Product limit for the spike distribution: for `2 ≤ k` and `a ∈ (0, 1)`,
`‖spikeSimplex (n + 2) _ a ha‖_k * E[waitTime X k] → k` as `n → ∞`. -/
theorem tendsto_loadNorm_mul_waitTime_spikeSimplex (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        loadNorm (spikeSimplex (n + 2) (by omega) a ha) k *
          ∫ ω : ℕ → Fin (n + 2), (waitTime (fun j x ↦ x j) k ω : ℝ)
            ∂canonicalBallsMeasure (spikeSimplex (n + 2) (by omega) a ha))
      atTop (𝓝 (k : ℝ)) := by
  have hprod := (tendsto_loadNorm_spikeSimplex a ha hk).mul
    (tendsto_integral_waitTime_spikeSimplex a ha hk)
  rwa [mul_div_cancel₀ _ ha.1.ne'] at hprod

/-- Best-possible sharpness of both bounds on `‖p‖_k * E[waitTime X k]`: for fixed `k ≥ 2`,
no universal lower bound `C > waitTimeConst k` and no universal upper bound `D < k` can hold across
all finite bin distributions `p`. -/
theorem prop_expected_wait_sharpness {k : ℕ} (hk : 2 ≤ k) :
    (∀ C : ℝ,
      (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (p : Convexity.StdSimplex ℝ≥0 ι),
        C ≤ loadNorm p k *
          ∫ ω : ℕ → ι, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p) →
      C ≤ waitTimeConst k) ∧
    (∀ D : ℝ,
      (∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (p : Convexity.StdSimplex ℝ≥0 ι),
        loadNorm p k *
          ∫ ω : ℕ → ι, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p ≤ D) →
      (k : ℝ) ≤ D) := by
  refine ⟨fun C hC ↦ waitTimeConst_best_possible hk
      fun n ↦ hC (Fin (n + 1)) (uniformSimplex (n + 1)), fun D hD ↦ ?_⟩
  have ha : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  exact le_of_tendsto (tendsto_loadNorm_mul_waitTime_spikeSimplex (1 / 2) ha hk)
    (Filter.Eventually.of_forall fun n ↦
      hD (Fin (n + 2)) (spikeSimplex (n + 2) (by omega) (1 / 2) ha))

/-- Counterexample showing that replacing `-` by `+` in the spike tail exponent fails to give an
integral lower bound: for every `n ≥ 2`, `k ≥ 2`, and `a ∈ (0, 1)` (in particular
`n = 2, k = 2, a = 1 / 2`), the positive-exponent integrand
`g_bad t := q_k(a t) * exp (-a t) * exp (+(1 - a)^k t^k / ((n - 1)^{k - 1} k!))` strictly exceeds
the Flajolet integrand pointwise on `(0, ∞)`, has infinite Lebesgue integral (`⊤`), and admits a
finite truncation `0 < T` on which `E[waitTime X k] < ∫ t in 0..T, g_bad t`. -/
theorem erratum_spikeSimplex_pos_exp_counterexample :
    (∀ {n : ℕ} (hn : 2 ≤ n) {k : ℕ}, 2 ≤ k → ∀ {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1),
      let p := spikeSimplex n hn a ha
      let E : ℝ := ∫ ω : ℕ → Fin n, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p
      let g_bad : ℝ → ℝ := fun t ↦
        expTrunc k (a * t) * Real.exp (-(a * t)) *
          Real.exp ((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))
      (∀ t ∈ Set.Ioi (0 : ℝ),
        (∏ i : Fin n, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) <
          g_bad t) ∧
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_bad t)) = ⊤ ∧
      (∃ T : ℝ, 0 < T ∧ E < ∫ t in (0 : ℝ)..T, g_bad t)) ∧
    (let p := spikeSimplex 2 (by decide) (1 / 2) (by norm_num)
     let E : ℝ := ∫ ω : ℕ → Fin 2, (waitTime (fun j x ↦ x j) 2 ω : ℝ) ∂canonicalBallsMeasure p
     let g_bad : ℝ → ℝ := fun t ↦
       expTrunc 2 (1 / 2 * t) * Real.exp (-(1 / 2 * t)) *
         Real.exp
           ((1 - 1 / 2 : ℝ) ^ 2 * t ^ 2 / (((2 - 1 : ℕ) : ℝ) ^ (2 - 1) * ((2).factorial : ℝ)))
     (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_bad t)) = ⊤ ∧
       ∃ T : ℝ, 0 < T ∧ E < ∫ t in (0 : ℝ)..T, g_bad t) := by
  have hgen :
      ∀ {n : ℕ} (hn : 2 ≤ n) {k : ℕ}, 2 ≤ k → ∀ {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1),
        let p := spikeSimplex n hn a ha
        let E : ℝ := ∫ ω : ℕ → Fin n, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p
        let g_bad : ℝ → ℝ := fun t ↦
          expTrunc k (a * t) * Real.exp (-(a * t)) *
            Real.exp ((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))
        (∀ t ∈ Set.Ioi (0 : ℝ),
          (∏ i : Fin n,
            expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) < g_bad t) ∧
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_bad t)) = ⊤ ∧
        (∃ T : ℝ, 0 < T ∧ E < ∫ t in (0 : ℝ)..T, g_bad t) := by
    intro n hn k hk a ha
    dsimp only
    set p := spikeSimplex n hn a ha
    set E : ℝ := ∫ ω : ℕ → Fin n, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p
    let g_bad : ℝ → ℝ := fun t ↦
      expTrunc k (a * t) * Real.exp (-(a * t)) *
        Real.exp ((1 - a) ^ k * t ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ)))
    have hk1 : 1 ≤ k := by omega
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha.2
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    set c : ℝ := (1 - a) ^ k / (((n - 1 : ℕ) : ℝ) ^ (k - 1) * (k.factorial : ℝ))
    have hc_pos : 0 < c := by positivity
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∏ i : Fin n, expTrunc k ((p.weights i : ℝ) * t) *
          Real.exp (-((p.weights i : ℝ) * t))) < g_bad t := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      let i0 : Fin n := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi0 : expTrunc k ((p.weights i0 : ℝ) * t) * Real.exp (-((p.weights i0 : ℝ) * t)) =
          expTrunc k (a * t) * Real.exp (-(a * t)) := by
        simp [p, i0]
      have hrest_le1 : ∏ i ∈ Finset.univ.erase i0,
          expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · exact mul_nonneg (expTrunc_nonneg k (mul_nonneg (p.weights i).coe_nonneg ht.le))
            (Real.exp_pos _).le
        · have hu : 0 ≤ (p.weights i : ℝ) * t := mul_nonneg (p.weights i).coe_nonneg ht.le
          exact (mul_le_mul_of_nonneg_right (expTrunc_le_exp k hu) (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      have hexp0_pos : 0 < expTrunc k (a * t) * Real.exp (-(a * t)) :=
        mul_pos (zero_lt_one.trans_le (one_le_expTrunc hk1 (mul_nonneg ha.1.le ht.le)))
          (Real.exp_pos _)
      have hpos_arg : 0 < c * t ^ k := by positivity
      have hexp_gt1 : 1 < Real.exp (c * t ^ k) := Real.one_lt_exp_iff.mpr hpos_arg
      calc
        expTrunc k ((p.weights i0 : ℝ) * t) * Real.exp (-((p.weights i0 : ℝ) * t)) *
            ∏ i ∈ Finset.univ.erase i0,
              expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))
            ≤ expTrunc k (a * t) * Real.exp (-(a * t)) * 1 := by
              rw [hi0]
              exact mul_le_mul_of_nonneg_left hrest_le1 hexp0_pos.le
        _ < expTrunc k (a * t) * Real.exp (-(a * t)) * Real.exp (c * t ^ k) :=
              mul_lt_mul_of_pos_left hexp_gt1 hexp0_pos
        _ = g_bad t := by
              dsimp only [g_bad, c]
              congr 2
              ring
    set R : ℝ := max 1 ((a + 1) / c)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hg_ge1 : ∀ t, R ≤ t → 1 ≤ g_bad t := by
      intro t ht
      have ht1 : 1 ≤ t := hR1.trans ht
      have htc : (a + 1) / c ≤ t := (le_max_right _ _).trans ht
      have hct : a + 1 ≤ c * t := by linarith [(div_le_iff₀ hc_pos).mp htc]
      have hpow_ge : t ^ 2 ≤ t ^ k := pow_le_pow_right₀ ht1 hk
      have harg_ge : 1 ≤ c * t ^ k - a * t := by
        have h1 : (a + 1) * t ≤ c * t ^ 2 := by nlinarith [ht1]
        have h2 : c * t ^ 2 ≤ c * t ^ k := mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
        nlinarith [ht1]
      have htrunc_ge1 : 1 ≤ expTrunc k (a * t) :=
        one_le_expTrunc hk1 (mul_nonneg ha.1.le (zero_le_one.trans ht1))
      have hexp_ge1 : 1 ≤ Real.exp (c * t ^ k - a * t) := Real.one_le_exp (by linarith)
      have hg_eq : g_bad t = expTrunc k (a * t) * Real.exp (c * t ^ k - a * t) := by
        dsimp only [g_bad, c]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hg_eq]
      nlinarith [htrunc_ge1, hexp_ge1]
    have hlint : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_bad t)) = ⊤ := by
      have hsub : Set.Ici R ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ hR_pos.trans_le ht
      have hle_lint : (∫⁻ _t in Set.Ici R, (1 : ℝ≥0∞)) ≤
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_bad t) := by
        refine (setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun t ht ↦ ?_)).trans
          (lintegral_mono_set hsub)
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hg_ge1 t ht)
      have htop_Ici : (∫⁻ _t in Set.Ici R, (1 : ℝ≥0∞)) = ⊤ := by
        simp [Real.volume_Ici]
      exact top_unique (htop_Ici ▸ hle_lint)
    have hcont_g : Continuous g_bad := by
      dsimp only [g_bad]
      fun_prop
    set T : ℝ := R + max 0 E + 1
    have hT_pos : 0 < T := by positivity
    have hRT : R ≤ T := by linarith [le_max_left (0 : ℝ) E]
    have hg_nn : ∀ t, 0 ≤ t → 0 ≤ g_bad t := fun t ht ↦
      mul_nonneg (mul_nonneg (expTrunc_nonneg k (mul_nonneg ha.1.le ht)) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have hint1 : ∫ t in (0 : ℝ)..R, g_bad t ≥ 0 :=
      intervalIntegral.integral_nonneg hR_pos.le fun t ht ↦ hg_nn t ht.1
    have hint2 : ∫ t in R..T, (1 : ℝ) ≤ ∫ t in R..T, g_bad t :=
      intervalIntegral.integral_mono_on hRT intervalIntegrable_const
        (hcont_g.intervalIntegrable R T) fun t ht ↦ hg_ge1 t ht.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_g.intervalIntegrable 0 R) (hcont_g.intervalIntegrable R T)
    have h1_val : ∫ t in R..T, (1 : ℝ) = max 0 E + 1 := by
      simp [T]
      ring
    have hET : E < ∫ t in (0 : ℝ)..T, g_bad t := by
      linarith [le_max_right (0 : ℝ) E]
    exact ⟨hpt, hlint, ⟨T, hT_pos, hET⟩⟩
  have hspec := hgen (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  exact ⟨hgen, hspec.2.1, hspec.2.2⟩

end SpikeOptimality

/-! ### Large-`k` asymptotics for `waitTimeConst` -/

section WaitTimeConstAsymptotics

private lemma log_mul_waitTimeConst_div_eq {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) =
      Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) +
        Real.log (Real.Gamma (1 + 1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrpow_pos : 0 < (k.factorial : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hfact_pos _
  have hgamma_pos : 0 < Real.Gamma (1 + 1 / (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  rw [waitTimeConst_eq_factorial_mul_gamma hk,
    Real.log_div (mul_pos (Real.exp_pos 1) (mul_pos hrpow_pos hgamma_pos)).ne' hk_pos.ne',
    Real.log_mul (Real.exp_pos 1).ne' (mul_pos hrpow_pos hgamma_pos).ne', Real.log_exp,
    Real.log_mul hrpow_pos.ne' hgamma_pos.ne', Real.log_rpow hfact_pos, one_div_mul_eq_div]
  ring

private lemma neg_eulerMascheroni_div_le_log_Gamma {k : ℕ} (hk : 1 ≤ k) :
    -(Real.eulerMascheroniConstant / (k : ℝ)) ≤ Real.log (Real.Gamma (1 + 1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hdiff_G1 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 :=
    Real.hasDerivAt_Gamma_one
  have hdiff_f1 : HasDerivAt f (-Real.eulerMascheroniConstant) 1 := by
    have h := hdiff_G1.log (by rw [Real.Gamma_one]; exact one_ne_zero)
    rw [Real.Gamma_one, div_one] at h
    exact h
  have hslope := ConvexOn.deriv_le_slope Real.convexOn_log_Gamma
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by positivity))
    (lt_add_of_pos_right 1 (one_div_pos.mpr hk_pos)) hdiff_f1.differentiableAt
  rw [hdiff_f1.deriv, slope_def_field] at hslope
  have hsub : (1 + 1 / (k : ℝ)) - 1 = 1 / (k : ℝ) := by ring
  have hf1 : (Real.log ∘ Real.Gamma) 1 = 0 := by simp
  rw [hsub, hf1, sub_zero] at hslope
  have hmul := mul_le_mul_of_nonneg_right hslope (one_div_pos.mpr hk_pos).le
  rw [div_mul_cancel₀ _ (one_div_pos.mpr hk_pos).ne'] at hmul
  dsimp only [Function.comp_def] at hmul
  rw [neg_mul, mul_one_div] at hmul
  linarith [hmul]

private lemma log_mul_waitTimeConst_div_ge {k : ℕ} (hk : 1 ≤ k) :
    (Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant) / (2 * (k : ℝ)) ≤
      Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hstirl := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hk)
  have hstirl_div := div_le_div_of_nonneg_right hstirl hk_pos.le
  have hstirl_rew : ((k : ℝ) * Real.log k - k + Real.log k / 2 + Real.log (2 * Real.pi) / 2) /
      (k : ℝ) = Real.log k - 1 + Real.log (2 * Real.pi * k) / (2 * k) := by
    rw [Real.log_mul Real.two_pi_pos.ne' hk_pos.ne']
    field_simp [hk_pos.ne']
    ring
  rw [hstirl_rew] at hstirl_div
  have hgam := neg_eulerMascheroni_div_le_log_Gamma hk
  rw [log_mul_waitTimeConst_div_eq hk]
  have hrhs : (Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant) /
      (2 * (k : ℝ)) = Real.log (2 * Real.pi * k) / (2 * k) - Real.eulerMascheroniConstant / k := by
    field_simp [hk_pos.ne']
  rw [hrhs]
  linarith

private lemma two_mul_eulerMascheroni_lt_log_two_pi :
    2 * Real.eulerMascheroniConstant < Real.log (2 * Real.pi) := by
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have he4 : Real.exp 4 < (2 * Real.pi) ^ 3 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow4 : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have he4_lt : Real.exp 4 < 81 := by
      rw [hpow4]
      exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans_le (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pi3 : (216 : ℝ) < (2 * Real.pi) ^ 3 := by
      have h1 : (6 : ℝ) ^ 3 < (2 * Real.pi) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
      norm_num at h1
      exact h1
    linarith
  have hlog : (4 : ℝ) < 3 * Real.log (2 * Real.pi) := by
    have h := Real.log_lt_log (Real.exp_pos 4) he4
    rw [Real.log_exp, Real.log_pow] at h
    exact_mod_cast h
  linarith

/-- Strict lower bound `k / e < waitTimeConst k` for every `1 ≤ k`. -/
theorem div_exp_one_lt_waitTimeConst {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / Real.exp 1 < waitTimeConst k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1R : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hlog_ge : Real.log (2 * Real.pi) ≤ Real.log (2 * Real.pi * (k : ℝ)) :=
    Real.log_le_log Real.two_pi_pos (le_mul_of_one_le_right Real.two_pi_pos.le hk1R)
  have hpos_num : 0 < Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant := by
    linarith [two_mul_eulerMascheroni_lt_log_two_pi, hlog_ge]
  have hlog_pos : 0 < Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) :=
    lt_of_lt_of_le (div_pos hpos_num (by positivity)) (log_mul_waitTimeConst_div_ge hk)
  have hratio_pos : 0 < Real.exp 1 * waitTimeConst k / (k : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) (waitTimeConst_pos hk)) hk_pos
  have hgt1 : 1 < Real.exp 1 * waitTimeConst k / (k : ℝ) :=
    (Real.log_pos_iff hratio_pos.le).mp hlog_pos
  rw [one_lt_div hk_pos] at hgt1
  exact (div_lt_iff₀' (Real.exp_pos 1)).mpr hgt1

private lemma log_stirling_remainder_bound {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
        Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) ∧
      Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
          Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) ≤
        1 / (12 * (k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hid :
      Real.log (Stirling.stirlingSeq k) - Real.log (√Real.pi) =
        Real.log (k.factorial : ℝ) -
          ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log (2 * Real.pi * (k : ℝ)) / 2) := by
    rw [Stirling.log_stirlingSeq_formula k, Real.log_div hk_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hk_pos.ne',
      Real.log_sqrt Real.pi_pos.le, Real.log_mul Real.two_pi_pos.ne' hk_pos.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
    ring
  have hdiff_le : Real.log (Stirling.stirlingSeq k) - Real.log (√Real.pi) ≤ 1 / (12 * (k : ℝ)) := by
    let f : ℕ → ℝ := fun m ↦ Real.log (Stirling.stirlingSeq (k + m))
    let g : ℕ → ℝ := fun m ↦ 1 / (12 * ((k + m : ℕ) : ℝ))
    have htele : ∀ N : ℕ, f 0 - f N ≤ g 0 - g N := fun N ↦ by
      have hstep : ∀ m ∈ Finset.range N, f m - f (m + 1) ≤ g m - g (m + 1) := fun m _ ↦ by
        have hm1 : 1 ≤ k + m := by omega
        have hm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
        have hsd := Stirling.log_stirlingSeq_sdiff_le (k + m)
        refine hsd.trans_eq ?_
        dsimp only [g]
        push_cast
        field_simp [hm_pos.ne']
        ring
      have hsum := Finset.sum_le_sum hstep
      rwa [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hN_le : ∀ N : ℕ, Real.log (Stirling.stirlingSeq k) ≤
        1 / (12 * (k : ℝ)) + Real.log (Stirling.stirlingSeq (k + N)) := fun N ↦ by
      have h1 := htele N
      have hg0 : g 0 = 1 / (12 * (k : ℝ)) := by simp [g]
      have hgN : 0 ≤ g N := by dsimp only [g]; positivity
      have hf0 : f 0 = Real.log (Stirling.stirlingSeq k) := by simp [f]
      linarith
    have hlim : Tendsto (fun N : ℕ ↦ 1 / (12 * (k : ℝ)) + Real.log (Stirling.stirlingSeq (k + N)))
        atTop (𝓝 (1 / (12 * (k : ℝ)) + Real.log (√Real.pi))) := by
      have hsq : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (k + N)) atTop (𝓝 (√Real.pi)) := by
        simpa only [Function.comp_def, add_comm k] using Stirling.tendsto_stirlingSeq_sqrt_pi.comp
          (tendsto_add_atTop_nat k)
      have hlog : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (k + N)))
          atTop (𝓝 (Real.log (√Real.pi))) :=
        (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hsq
      exact tendsto_const_nhds.add hlog
    have hle := ge_of_tendsto hlim (Filter.Eventually.of_forall hN_le)
    linarith
  have hstirl := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hk)
  have hdiv_ge : 0 ≤ Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
      Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hstirl hk_pos.le
    rw [Real.log_mul Real.two_pi_pos.ne' hk_pos.ne']
    have heq :
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log (k : ℝ) / 2 +
            Real.log (2 * Real.pi) / 2) / (k : ℝ) =
          Real.log (k : ℝ) - 1 + (Real.log (2 * Real.pi) + Real.log (k : ℝ)) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    linarith
  have hdiv_le : Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
      Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) ≤ 1 / (12 * (k : ℝ) ^ 2) := by
    have hraw : Real.log (k.factorial : ℝ) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log (2 * Real.pi * (k : ℝ)) / 2) ≤
        1 / (12 * (k : ℝ)) := hid ▸ hdiff_le
    have h1 := div_le_div_of_nonneg_right hraw hk_pos.le
    have hlhs_rew : (Real.log (k.factorial : ℝ) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log (2 * Real.pi * (k : ℝ)) / 2)) / (k : ℝ) =
        Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
          Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    have hrhs_rew : (1 / (12 * (k : ℝ))) / (k : ℝ) = 1 / (12 * (k : ℝ) ^ 2) := by ring
    linarith
  exact ⟨hdiv_ge, hdiv_le⟩

private lemma log_Gamma_one_add_asymptotic :
    (fun k : ℕ ↦
      Real.log (Real.Gamma (1 + 1 / (k : ℝ))) + Real.eulerMascheroniConstant / (k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz ↦ by
    refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hz_pos : 0 < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_contC : ContDiffOn ℂ 2 Complex.Gamma U := hΓ_diff.contDiffOn hU_open
  have hΓ_contR : ContDiffOn ℝ 2 Complex.Gamma U := hΓ_contC.restrict_scalars ℝ
  have hIcc_map : Set.MapsTo (fun x : ℝ ↦ (x : ℂ)) (Set.Icc (1 : ℝ) 2) U := fun x hx ↦ by
    change 0 < (x : ℂ).re
    rw [Complex.ofReal_re]
    linarith [hx.1]
  have hΓ_real : ContDiffOn ℝ 2 Real.Gamma (Set.Icc (1 : ℝ) 2) := by
    have hcomp : ContDiffOn ℝ 2 (fun x : ℝ ↦ Complex.reCLM (Complex.Gamma (Complex.ofRealCLM x)))
        (Set.Icc (1 : ℝ) 2) :=
      Complex.reCLM.contDiff.comp_contDiffOn
        (hΓ_contR.comp Complex.ofRealCLM.contDiff.contDiffOn hIcc_map)
    refine hcomp.congr fun x _ ↦ ?_
    simp [Complex.Gamma_ofReal]
  have hlogΓ : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log (Real.Gamma x)) (Set.Icc (1 : ℝ) 2) :=
    hΓ_real.log fun x hx ↦ (Real.Gamma_pos_of_pos (by linarith [hx.1])).ne'
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hlogΓ
  have hderiv1 : derivWithin (fun x : ℝ ↦ Real.log (Real.Gamma x)) (Set.Icc (1 : ℝ) 2) 1 =
      -Real.eulerMascheroniConstant := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma x))
        (-Real.eulerMascheroniConstant) 1 := by
      have h := Real.hasDerivAt_Gamma_one.log (by rw [Real.Gamma_one]; exact one_ne_zero)
      simpa [Real.Gamma_one] using h
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1
      (by norm_num))
  have htay : ∀ x : ℝ,
      taylorWithinEval (fun y : ℝ ↦ Real.log (Real.Gamma y)) 1 (Set.Icc 1 2) 1 x =
        -Real.eulerMascheroniConstant * (x - 1) := fun x ↦ by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, Real.Gamma_one, Real.log_one, zero_add,
      iteratedDerivWithin_one, hderiv1]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_mul, smul_eq_mul]
    ring
  refine Asymptotics.IsBigO.of_bound |C| (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1R : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hx_mem : 1 + 1 / (k : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    constructor
    · linarith [one_div_nonneg.mpr hk_pos.le]
    · have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1R hk_pos.le
      linarith
  have hrem := hC (1 + 1 / (k : ℝ)) hx_mem
  rw [htay (1 + 1 / (k : ℝ)),
    show 1 + 1 / (k : ℝ) - 1 = 1 / (k : ℝ) by ring,
    show Real.log (Real.Gamma (1 + 1 / (k : ℝ))) - -Real.eulerMascheroniConstant * (1 / (k : ℝ)) =
      Real.log (Real.Gamma (1 + 1 / (k : ℝ))) + Real.eulerMascheroniConstant / (k : ℝ) by ring]
    at hrem
  have hnorm_rhs : ‖1 / (k : ℝ) ^ 2‖ = (1 / (k : ℝ)) ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity), one_div_pow]
  rw [hnorm_rhs]
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- Logarithmic asymptotic expansion of `waitTimeConst k`:
`log (e * waitTimeConst k / k) - (log (2πk) / (2k) - γ / k) = O(1 / k^2)` as `k → ∞`. -/
theorem log_waitTimeConst_asymptotic :
    (fun k : ℕ ↦
      Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) -
        (Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
          Real.eulerMascheroniConstant / (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  have h1 :
      (fun k : ℕ ↦
        Real.log (k.factorial : ℝ) / (k : ℝ) + 1 - Real.log (k : ℝ) -
          Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ))) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (1 / 12) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hst := log_stirling_remainder_bound hk
    rw [Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
    exact hst.2.trans_eq (by ring)
  have hsum := h1.add log_Gamma_one_add_asymptotic
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) EventuallyEq.rfl
  dsimp only
  rw [log_mul_waitTimeConst_div_eq hk]
  ring

/-- Sharp relative asymptotic expansion of `waitTimeConst k`:
`e * waitTimeConst k / k - (1 + log (2πk) / (2k) - γ / k) = O((log k)^2 / k^2)` as `k → ∞`. -/
theorem waitTimeConst_asymptotic_corrected :
    (fun k : ℕ ↦
      Real.exp 1 * waitTimeConst k / (k : ℝ) -
        (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
          Real.eulerMascheroniConstant / (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  let y : ℕ → ℝ := fun k ↦
    Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) - Real.eulerMascheroniConstant / (k : ℝ)
  let r : ℕ → ℝ := fun k ↦ Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) - y k
  let x : ℕ → ℝ := fun k ↦ y k + r k
  have hr_bigO : r =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := log_waitTimeConst_asymptotic
  have hy_lim : Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)))
      atTop (𝓝 0) := by
    have hlog_add : ∀ᶠ k : ℕ in atTop,
        Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) =
          Real.log (2 * Real.pi) / (2 * (k : ℝ)) + (1 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [Real.log_mul Real.two_pi_pos.ne' hk_pos.ne']
      ring
    refine Tendsto.congr' (EventuallyEq.symm hlog_add) ?_
    have h1 : Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi) / (2 * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
      have hlog_x := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using tendsto_const_nhds.mul (hlog_x.comp tendsto_natCast_atTop_atTop)
    simpa using h1.add h2
  have hγ_lim : Tendsto (fun k : ℕ ↦ Real.eulerMascheroniConstant / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hy_lim0 : Tendsto y atTop (𝓝 0) := by simpa [y] using hy_lim.sub hγ_lim
  have hr_lim0 : Tendsto r atTop (𝓝 0) := by
    refine hr_bigO.trans_tendsto ?_
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hx_lim0 : Tendsto x atTop (𝓝 0) := by simpa [x] using hy_lim0.add hr_lim0
  have hx_le1 : ∀ᶠ k : ℕ in atTop, |x k| ≤ 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hx_lim0 1 one_pos)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hy_bigO : y =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (Real.log (2 * Real.pi) + 1 + Real.eulerMascheroniConstant)
      (eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk3 : (3 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
      have he1 : Real.exp 1 ≤ k := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hk3
      exact (Real.le_log_iff_exp_le hk_pos).mpr he1
    have h2pi_pos : 0 < Real.log (2 * Real.pi) := by
      linarith [two_mul_eulerMascheroni_lt_log_two_pi, Real.one_half_lt_eulerMascheroniConstant]
    have hγ_pos : 0 < Real.eulerMascheroniConstant :=
      lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    have hy_abs : |y k| ≤
        (Real.log (2 * Real.pi) + 1 + Real.eulerMascheroniConstant) *
          (Real.log (k : ℝ) / (k : ℝ)) := by
      dsimp only [y]
      rw [Real.log_mul Real.two_pi_pos.ne' hk_pos.ne']
      have h1 : |Real.log (2 * Real.pi) / (2 * (k : ℝ))| ≤
          Real.log (2 * Real.pi) * (Real.log (k : ℝ) / (k : ℝ)) := by
        rw [abs_of_nonneg (by positivity)]
        have hle1 : Real.log (2 * Real.pi) / (2 * (k : ℝ)) ≤ Real.log (2 * Real.pi) / (k : ℝ) :=
          div_le_div_of_nonneg_left h2pi_pos.le hk_pos (by linarith)
        have hle2 : Real.log (2 * Real.pi) / (k : ℝ) ≤
            Real.log (2 * Real.pi) * Real.log (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right h2pi_pos.le hlogk_ge1) hk_pos.le
        linarith [show Real.log (2 * Real.pi) * Real.log (k : ℝ) / (k : ℝ) =
            Real.log (2 * Real.pi) * (Real.log (k : ℝ) / (k : ℝ)) by ring]
      have h2 : |Real.log (k : ℝ) / (2 * (k : ℝ))| ≤ 1 * (Real.log (k : ℝ) / (k : ℝ)) := by
        rw [abs_of_nonneg (by positivity)]
        have : Real.log (k : ℝ) / (2 * (k : ℝ)) ≤ Real.log (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hk_pos (by linarith)
        linarith
      have h3 : |Real.eulerMascheroniConstant / (k : ℝ)| ≤
          Real.eulerMascheroniConstant * (Real.log (k : ℝ) / (k : ℝ)) := by
        rw [abs_of_nonneg (by positivity)]
        have : Real.eulerMascheroniConstant / (k : ℝ) ≤
            Real.eulerMascheroniConstant * Real.log (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right hγ_pos.le hlogk_ge1) hk_pos.le
        linarith [show Real.eulerMascheroniConstant * Real.log (k : ℝ) / (k : ℝ) =
            Real.eulerMascheroniConstant * (Real.log (k : ℝ) / (k : ℝ)) by ring]
      calc
        |(Real.log (2 * Real.pi) + Real.log (k : ℝ)) / (2 * (k : ℝ)) -
            Real.eulerMascheroniConstant / (k : ℝ)|
            = |Real.log (2 * Real.pi) / (2 * (k : ℝ)) + Real.log (k : ℝ) / (2 * (k : ℝ)) -
                Real.eulerMascheroniConstant / (k : ℝ)| := by ring_nf
        _ ≤ |Real.log (2 * Real.pi) / (2 * (k : ℝ)) + Real.log (k : ℝ) / (2 * (k : ℝ))| +
              |Real.eulerMascheroniConstant / (k : ℝ)| := abs_sub _ _
        _ ≤ |Real.log (2 * Real.pi) / (2 * (k : ℝ))| + |Real.log (k : ℝ) / (2 * (k : ℝ))| +
              |Real.eulerMascheroniConstant / (k : ℝ)| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hy_abs
  have hr_bigO_log : r =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) := by
    refine hr_bigO.trans (Asymptotics.IsBigO.of_bound 1 (eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk3 : (3 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    have hk1R : (1 : ℝ) ≤ k := by linarith
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) :=
      (Real.le_log_iff_exp_le hk_pos).mpr ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hk3)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    rw [pow_two, ← one_div_mul_one_div]
    calc
      1 / (k : ℝ) * (1 / (k : ℝ)) ≤ 1 * (Real.log (k : ℝ) / (k : ℝ)) := by
        have h1k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1R hk_pos.le
        have h2k : 1 / (k : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hlogk_ge1 hk_pos.le
        exact mul_le_mul h1k h2k (by positivity) zero_le_one
      _ = Real.log (k : ℝ) / (k : ℝ) := one_mul _
  have hx_bigO : x =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) := hy_bigO.add hr_bigO_log
  have hx2_bigO : (fun k : ℕ ↦ x k ^ 2) =O[atTop]
      (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    simpa only [pow_two, div_mul_div_comm] using hx_bigO.mul hx_bigO
  have hr_bigO_sq : r =O[atTop] (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    refine hr_bigO.trans (Asymptotics.IsBigO.of_bound 1 (eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk3 : (3 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) :=
      (Real.le_log_iff_exp_le hk_pos).mpr ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hk3)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hlogk_ge1) (by positivity)
  have hexp_rem : (fun k : ℕ ↦ Real.exp (x k) - 1 - x k) =O[atTop]
      (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
    have hle : (fun k : ℕ ↦ Real.exp (x k) - 1 - x k) =O[atTop] (fun k : ℕ ↦ x k ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hx_le1] with k hk
      simpa only [Real.norm_eq_abs, one_mul, abs_pow] using
        (Real.abs_exp_sub_one_sub_id_le hk).trans_eq (by rw [sq_abs])
    exact hle.trans hx2_bigO
  have htot := hexp_rem.add hr_bigO_sq
  refine htot.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) EventuallyEq.rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hratio_pos : 0 < Real.exp 1 * waitTimeConst k / (k : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) (waitTimeConst_pos hk)) hk_pos
  have hexp_x : Real.exp (x k) = Real.exp 1 * waitTimeConst k / (k : ℝ) := by
    dsimp only [x, r]
    rw [show y k + (Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) - y k) =
      Real.log (Real.exp 1 * waitTimeConst k / (k : ℝ)) by ring, Real.exp_log hratio_pos]
  dsimp only [y] at *
  linarith [hexp_x]

/-- Divergence at `k^2` rate of the quadratic remainder in the relative expansion of
`waitTimeConst k`: `k^2 * (e * waitTimeConst k / k - (1 + log (2πk) / (2k) - γ / k)) → +∞` as
`k → ∞`. -/
theorem erratum_waitTimeConst_asymptotic_tendsto_atTop :
    Tendsto
      (fun k : ℕ ↦
        (k : ℝ) ^ 2 *
          (Real.exp 1 * waitTimeConst k / (k : ℝ) -
            (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
              Real.eulerMascheroniConstant / (k : ℝ))))
      atTop atTop := by
  let L : ℕ → ℝ := fun k ↦
    (Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant) ^ 2 / 8
  have hL_tendsto : Tendsto L atTop atTop := by
    have hlog : Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi * (k : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos)
    have hsub :
        Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant)
          atTop atTop :=
      hlog.atTop_add tendsto_const_nhds
    exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hsub).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hL_tendsto
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1R : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let y : ℝ :=
    (Real.log (2 * Real.pi * (k : ℝ)) - 2 * Real.eulerMascheroniConstant) / (2 * (k : ℝ))
  have hlog_ge : Real.log (2 * Real.pi) ≤ Real.log (2 * Real.pi * (k : ℝ)) :=
    Real.log_le_log Real.two_pi_pos (le_mul_of_one_le_right Real.two_pi_pos.le hk1R)
  have hy_nn : 0 ≤ y := div_nonneg
    (by linarith [two_mul_eulerMascheroni_lt_log_two_pi, hlog_ge]) (by positivity)
  have hexp_ge_poly : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_nn 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hratio_pos : 0 < Real.exp 1 * waitTimeConst k / (k : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) (waitTimeConst_pos hk)) hk_pos
  have hexp_le_ratio : Real.exp y ≤ Real.exp 1 * waitTimeConst k / (k : ℝ) := by
    rw [← Real.exp_log hratio_pos]
    exact Real.exp_le_exp.mpr (log_mul_waitTimeConst_div_ge hk)
  have hy_eq :
      y = Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
        Real.eulerMascheroniConstant / (k : ℝ) := by
    dsimp only [y]
    field_simp [hk_pos.ne']
  have hrem_ge : y ^ 2 / 2 ≤
      Real.exp 1 * waitTimeConst k / (k : ℝ) -
        (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
          Real.eulerMascheroniConstant / (k : ℝ)) := by
    linarith [hexp_ge_poly, hexp_le_ratio, hy_eq]
  have hk2_y2 : (k : ℝ) ^ 2 * (y ^ 2 / 2) = L k := by
    dsimp only [y, L]
    field_simp [hk_pos.ne']
    ring
  nlinarith [sq_nonneg (k : ℝ), hrem_ge, hk2_y2]

/-- Disproof of an `O(1 / k^2)` relative error bound in the expansion of `waitTimeConst k`:
`e * waitTimeConst k / k - (1 + log (2πk) / (2k) - γ / k)` is not `O(1 / k^2)` as `k → ∞`. -/
theorem erratum_waitTimeConst_asymptotic_not_isBigO :
    ¬ (fun k : ℕ ↦
        Real.exp 1 * waitTimeConst k / (k : ℝ) -
          (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
            Real.eulerMascheroniConstant / (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  intro hbigO
  obtain ⟨C, hC⟩ := hbigO.bound
  have hbd : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ 2 *
        (Real.exp 1 * waitTimeConst k / (k : ℝ) -
          (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
            Real.eulerMascheroniConstant / (k : ℝ))) ≤ C := by
    filter_upwards [hC, eventually_ge_atTop 1] with k hk_bd hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)] at hk_bd
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk_bd) (sq_nonneg (k : ℝ))
    have hcancel : (k : ℝ) ^ 2 * (C * (1 / (k : ℝ) ^ 2)) = C := by
      field_simp [hk_pos.ne']
    linarith [hmul, hcancel]
  have hgt := erratum_waitTimeConst_asymptotic_tendsto_atTop.eventually (eventually_gt_atTop C)
  obtain ⟨k, hk1, hk2⟩ := (hbd.and hgt).exists
  linarith

/-- Disproof of an `O(1 / k)` unscaled error bound in the expansion of `waitTimeConst k`:
`waitTimeConst k - (k / e) * (1 + log (2πk) / (2k) - γ / k)` is not `O(1 / k)` as `k → ∞`. -/
theorem erratum_waitTimeConst_asymptotic_unscaled_not_isBigO :
    ¬ (fun k : ℕ ↦
        waitTimeConst k -
          ((k : ℝ) / Real.exp 1) *
            (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
              Real.eulerMascheroniConstant / (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  intro hbigO
  apply erratum_waitTimeConst_asymptotic_not_isBigO
  have hscale : (fun k : ℕ ↦ Real.exp 1 / (k : ℝ)) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨Real.exp 1, Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      ring_nf; rfl⟩
  have hprod := hscale.mul hbigO
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
  · ring

/-- Explicit threshold witness refuting an `O(1 / k^2)` remainder bound for `waitTimeConst k`:
for every `C : ℝ`, there exists `k ≥ 1` with
`k^2 * |e * waitTimeConst k / k - (1 + log(2πk)/(2k) - γ/k)| > C`. -/
theorem erratum_waitTimeConst_asymptotic_counterexample (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      C < (k : ℝ) ^ 2 *
        |Real.exp 1 * waitTimeConst k / (k : ℝ) -
          (1 + Real.log (2 * Real.pi * (k : ℝ)) / (2 * (k : ℝ)) -
            Real.eulerMascheroniConstant / (k : ℝ))| := by
  have hgt := (eventually_ge_atTop 1).and
    (erratum_waitTimeConst_asymptotic_tendsto_atTop.eventually (eventually_gt_atTop C))
  obtain ⟨k, hk1, hk_gt⟩ := hgt.exists
  exact ⟨k, hk1, hk_gt.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (k : ℝ)))⟩

end WaitTimeConstAsymptotics

end Papers.arxiv_2205_14494
