module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Papers.arxiv_2205_15932.DecoratedBinTree
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Generating Series and Tutte's Functional Equation for Fully Parked Trees

This module formalizes the formal and analytic generating series of car arrivals and fully parked
trees: the car-arrival generating series `G(y)` and its formal derivatives `G'(y)` and `G''(y)`,
Catalan and `4^n` bounds on fully parked tree counts, the zero-flux series `𝐅_0(x)`, the
bivariate series `F(x, y)` and `𝐅(x, y) = 1 + F(x, y)`, summability propagation across flux
slices `𝐅_p(x)`, and Tutte's formal and real-analytic functional equations.

## Main declarations

* `Papers.arxiv_2205_15932.pgfSeries`, `pgfVal`, `pgfDerivSeries`, `pgfDerivVal`,
  `pgfSecondDerivSeries`, `pgfSecondDerivVal`: formal power series and real evaluations of `G`,
  `G'`, and `G''`, bridged to `TauCeti.Probability.pgf`.
* `Papers.arxiv_2205_15932.summable_fptBoldCoeff`, `tsum_fptBoldCoeff_le_catalan`,
  `tsum_fptBoldCoeff_le_four_pow`: Catalan and `4^n` bounds on flux-summed tree weights.
* `Papers.arxiv_2205_15932.fptBoldZeroSeries`, `fptBoldZero`,
  `quarter_le_radius_fptBoldZeroSeries`, `fptSeries`, `fptBoldSeries`, `fptFluxSeries`,
  `fptFluxPowerSeries`, `summable_fptFluxSeries_of_zero`, `fptFluxSeries_succ_le`,
  `fptFluxPowerSeries_radius_pos`, `fptFluxPowerSeries_tutte_eq`,
  `fptBoldSeries_summable_of_lt_quarter`, `fptBoldSeries_eq_tsum_fptFluxSeries`,
  `analyticOnNhd_fptBoldSeries_right`, and `tutte_eq`.

## Source correspondence

From `ParkingBinary.tex` (arXiv:2205.15932):
* Introduction & Section `\label{def-fpt}`: `pgfSeries`, `pgfVal`, `fptSeries`, `fptBoldSeries`,
  `fptBoldZeroSeries`, `fptBoldZero`.
* Section `\label{sec:enumeration}`:
  `fptFluxPowerSeries_tutte_eq`, `tutte_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal PowerSeries Topology
open MeasureTheory

namespace Papers.arxiv_2205_15932

/-! ### Car Arrival Generating Series `G`, `G'`, and `G''` -/

private lemma tsum_measure_singleton_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' k : ℕ, μ {k} = 1 := by
  have h := measure_iUnion (μ := μ) (f := fun k : ℕ ↦ ({k} : Set ℕ))
    (fun i j hij ↦ by simp [hij]) (fun k ↦ measurableSet_singleton k)
  rw [Set.iUnion_of_singleton, measure_univ] at h; exact h.symm

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable fun k : ℕ ↦ μ.real {k} :=
  ENNReal.summable_toReal (by rw [tsum_measure_singleton_eq_one μ]; exact ENNReal.one_ne_top)

private lemma tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' k : ℕ, μ.real {k} = 1 := by
  rw [show (∑' k : ℕ, μ.real {k}) = (∑' k : ℕ, μ {k}).toReal from
    (ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top μ {k}).symm,
    tsum_measure_singleton_eq_one μ, ENNReal.toReal_one]

/-- Formal probability generating power series `G(X) = ∑_{k ≥ 0} μ({k}) X^k`. -/
noncomputable def pgfSeries (μ : Measure ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ μ.real {k}

theorem pgfSeries_def (μ : Measure ℕ) :
    pgfSeries μ = PowerSeries.mk fun k ↦ μ.real {k} := by rfl

@[simp]
theorem coeff_pgfSeries (μ : Measure ℕ) (k : ℕ) :
    PowerSeries.coeff k (pgfSeries μ) = μ.real {k} := by simp [pgfSeries_def]

/-- `pgfSeries μ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsPgfSeries (μ : Measure ℕ) :
    PowerSeries.HasNonnegCoeffs (pgfSeries μ) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun _ ↦ measureReal_nonneg

/-- First formal derivative `G'(X) = d⁄dX G(X)` of the car-arrival generating series. -/
noncomputable def pgfDerivSeries (μ : Measure ℕ) : ℝ⟦X⟧ :=
  d⁄dX (pgfSeries μ)

theorem pgfDerivSeries_def (μ : Measure ℕ) :
    pgfDerivSeries μ = d⁄dX (pgfSeries μ) := by rfl

@[simp]
theorem coeff_pgfDerivSeries (μ : Measure ℕ) (k : ℕ) :
    PowerSeries.coeff k (pgfDerivSeries μ) = μ.real {k + 1} * ((k : ℝ) + 1) := by
  rw [pgfDerivSeries_def, PowerSeries.coeff_derivative, coeff_pgfSeries]

/-- `pgfDerivSeries μ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsPgfDerivSeries (μ : Measure ℕ) :
    PowerSeries.HasNonnegCoeffs (pgfDerivSeries μ) := by
  rw [pgfDerivSeries_def]; infer_instance

/-- Second formal derivative `G''(X) = d⁄dX G'(X)` of the car-arrival generating series. -/
noncomputable def pgfSecondDerivSeries (μ : Measure ℕ) : ℝ⟦X⟧ :=
  d⁄dX (pgfDerivSeries μ)

theorem pgfSecondDerivSeries_def (μ : Measure ℕ) :
    pgfSecondDerivSeries μ = d⁄dX (pgfDerivSeries μ) := by rfl

@[simp]
theorem coeff_pgfSecondDerivSeries (μ : Measure ℕ) (k : ℕ) :
    PowerSeries.coeff k (pgfSecondDerivSeries μ) =
      μ.real {k + 2} * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
  rw [pgfSecondDerivSeries_def, PowerSeries.coeff_derivative, coeff_pgfDerivSeries]
  push_cast; ring

/-- `pgfSecondDerivSeries μ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsPgfSecondDerivSeries (μ : Measure ℕ) :
    PowerSeries.HasNonnegCoeffs (pgfSecondDerivSeries μ) := by
  rw [pgfSecondDerivSeries_def]; infer_instance

/-- Real evaluation `G(t) = ∑' k, μ({k}) t^k` of the car-arrival generating series. -/
noncomputable def pgfVal (μ : Measure ℕ) (t : ℝ) : ℝ :=
  (pgfSeries μ).evalAt t

theorem pgfVal_def (μ : Measure ℕ) (t : ℝ) :
    pgfVal μ t = (pgfSeries μ).evalAt t := by rfl

theorem pgfVal_eq_tsum (μ : Measure ℕ) (t : ℝ) :
    pgfVal μ t = ∑' k : ℕ, μ.real {k} * t ^ k := by
  rw [pgfVal_def, PowerSeries.evalAt_def]
  exact tsum_congr fun k ↦ by simp [smul_eq_mul]

@[simp]
theorem pgfVal_zero (μ : Measure ℕ) : pgfVal μ 0 = μ.real {0} := by
  rw [pgfVal_eq_tsum, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]; simp

@[simp]
theorem pgfVal_one (μ : Measure ℕ) [IsProbabilityMeasure μ] : pgfVal μ 1 = 1 := by
  rw [pgfVal_eq_tsum]; simpa using tsum_measureReal_singleton μ

/-- Agreement between `pgfVal μ t` and `TauCeti.Probability.pgf id μ t` on `[-1, 1]`. -/
theorem pgfVal_eq_pgf_of_abs_le_one (μ : Measure ℕ) [IsFiniteMeasure μ] {t : ℝ} (ht : |t| ≤ 1) :
    pgfVal μ t = TauCeti.Probability.pgf id μ t := by
  rw [pgfVal_eq_tsum, TauCeti.Probability.pgf_eq_tsum μ ht]

/-- Agreement between `pgfVal μ t` and `TauCeti.Probability.pgf id μ t` whenever `k ↦ t^k` is
`μ`-integrable. -/
theorem pgfVal_eq_pgf_of_integrable (μ : Measure ℕ) {t : ℝ}
    (ht : Integrable (fun k : ℕ ↦ t ^ k) μ) :
    pgfVal μ t = TauCeti.Probability.pgf id μ t := by
  rw [pgfVal_eq_tsum, ← (TauCeti.Probability.hasSum_pgf_of_integrable μ ht).tsum_eq]

/-- Real evaluation `G'(t)` of the formal first derivative `pgfDerivSeries μ`. -/
noncomputable def pgfDerivVal (μ : Measure ℕ) (t : ℝ) : ℝ :=
  (pgfDerivSeries μ).evalAt t

theorem pgfDerivVal_def (μ : Measure ℕ) (t : ℝ) :
    pgfDerivVal μ t = (pgfDerivSeries μ).evalAt t := by rfl

theorem pgfDerivVal_eq_tsum (μ : Measure ℕ) (t : ℝ) :
    pgfDerivVal μ t = ∑' k : ℕ, μ.real {k + 1} * ((k : ℝ) + 1) * t ^ k := by
  rw [pgfDerivVal_def, PowerSeries.evalAt_def]
  exact tsum_congr fun k ↦ by simp [smul_eq_mul]

@[simp]
theorem pgfDerivVal_zero (μ : Measure ℕ) : pgfDerivVal μ 0 = μ.real {1} := by
  rw [pgfDerivVal_def, PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_pgfDerivSeries]
  simp

/-- Real evaluation `G''(t)` of the formal second derivative `pgfSecondDerivSeries μ`. -/
noncomputable def pgfSecondDerivVal (μ : Measure ℕ) (t : ℝ) : ℝ :=
  (pgfSecondDerivSeries μ).evalAt t

theorem pgfSecondDerivVal_def (μ : Measure ℕ) (t : ℝ) :
    pgfSecondDerivVal μ t = (pgfSecondDerivSeries μ).evalAt t := by rfl

theorem pgfSecondDerivVal_eq_tsum (μ : Measure ℕ) (t : ℝ) :
    pgfSecondDerivVal μ t =
      ∑' k : ℕ, μ.real {k + 2} * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k := by
  rw [pgfSecondDerivVal_def, PowerSeries.evalAt_def]
  exact tsum_congr fun k ↦ by simp [smul_eq_mul]

@[simp]
theorem pgfSecondDerivVal_zero (μ : Measure ℕ) : pgfSecondDerivVal μ 0 = 2 * μ.real {2} := by
  rw [pgfSecondDerivVal_def, PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_pgfSecondDerivSeries]
  simp; ring

/-- The radius of convergence of `pgfSeries μ` for a probability measure is at least `1`. -/
theorem one_le_radius_pgfSeries (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (1 : ℝ≥0∞) ≤ (pgfSeries μ).radius := by
  refine PowerSeries.le_radius_of_bound 1 (r := 1) fun k ↦ ?_
  rw [coeff_pgfSeries, Real.norm_of_nonneg measureReal_nonneg, NNReal.coe_one, one_pow, mul_one]
  exact measureReal_le_one

/-- Summability of `d⁄dX f` at `t ≥ 0` implies summability of `f` at `t` for any formal power
series `f : ℝ⟦X⟧` with nonnegative coefficients. -/
theorem summable_of_summable_derivative {f : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs f] {t : ℝ}
    (ht : 0 ≤ t) (h : Summable fun k : ℕ ↦ PowerSeries.coeff k (d⁄dX f) * t ^ k) :
    Summable fun k : ℕ ↦ PowerSeries.coeff k f * t ^ k := by
  rw [← summable_nat_add_iff 1]
  refine (h.mul_right t).of_nonneg_of_le
    (fun k ↦ mul_nonneg (PowerSeries.coeff_nonneg f (k + 1)) (pow_nonneg ht (k + 1))) fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, pow_succ]
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have hnn : 0 ≤ PowerSeries.coeff (k + 1) f * t ^ k * t :=
    mul_nonneg (mul_nonneg (PowerSeries.coeff_nonneg f (k + 1)) (pow_nonneg ht k)) ht
  calc PowerSeries.coeff (k + 1) f * (t ^ k * t)
      = 1 * (PowerSeries.coeff (k + 1) f * t ^ k * t) := by ring
    _ ≤ ((k : ℝ) + 1) * (PowerSeries.coeff (k + 1) f * t ^ k * t) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = PowerSeries.coeff (k + 1) f * ((k : ℝ) + 1) * t ^ k * t := by ring

/-- Summability of `f` at `t ≥ 0` implies `ENNReal.ofReal t ≤ f.radius` for `HasNonnegCoeffs f`. -/
theorem ofReal_le_radius_of_summable {f : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs f] {t : ℝ}
    (ht : 0 ≤ t) (h : Summable fun k : ℕ ↦ PowerSeries.coeff k f * t ^ k) :
    ENNReal.ofReal t ≤ f.radius := by
  let r : ℝ≥0 := ⟨t, ht⟩
  rw [ENNReal.ofReal_eq_coe_nnreal ht]
  refine PowerSeries.le_radius_of_bound (∑' k : ℕ, PowerSeries.coeff k f * t ^ k)
    (r := r) fun k ↦ ?_
  rw [Real.norm_of_nonneg (PowerSeries.coeff_nonneg f k)]
  exact h.le_tsum k fun m _ ↦ mul_nonneg (PowerSeries.coeff_nonneg f m) (pow_nonneg ht m)

/-! ### Catalan and Exponential Bounds -/

private lemma summable_and_tsum_fptBoldCoeff_le_catalan (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) :
    Summable (fptBoldCoeff μ n) ∧ ∑' p : ℕ, fptBoldCoeff μ n p ≤ (catalan n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun p hp ↦ ?_, ?_⟩
      · cases p with
        | zero => exact absurd (Finset.mem_singleton_self 0) hp
        | succ k => exact fptBoldCoeff_zero_succ μ k
      · rw [tsum_eq_single 0 fun p hp ↦ by
          cases p with | zero => exact absurd rfl hp | succ k => exact fptBoldCoeff_zero_succ μ k]
        simp
    | succ m =>
      have hμ_norm : Summable fun k ↦ ‖μ.real {k}‖ :=
        (summable_measureReal_singleton μ).congr fun k ↦
          (Real.norm_of_nonneg measureReal_nonneg).symm
      let g : ℕ → ℕ → ℝ := fun n₁ q ↦ ∑ p₁ ∈ Finset.range (q + 1),
        fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)
      have hterm : ∀ n₁ ∈ Finset.range (m + 1),
          Summable (fun p : ℕ ↦ ∑ q ∈ Finset.range (p + 2), g n₁ q * μ.real {p + 1 - q}) ∧
          (∑' p : ℕ, ∑ q ∈ Finset.range (p + 2), g n₁ q * μ.real {p + 1 - q}) ≤
            (catalan n₁ : ℝ) * (catalan (m - n₁) : ℝ) := by
        intro n₁ hn₁
        have h1 := ih n₁ (Finset.mem_range.mp hn₁)
        have h2 := ih (m - n₁) (by have := Finset.mem_range.mp hn₁; omega)
        have h1_norm : Summable fun p ↦ ‖fptBoldCoeff μ n₁ p‖ :=
          h1.1.congr fun p ↦ (Real.norm_of_nonneg (fptBoldCoeff_nonneg μ n₁ p)).symm
        have h2_norm : Summable fun p ↦ ‖fptBoldCoeff μ (m - n₁) p‖ :=
          h2.1.congr fun p ↦ (Real.norm_of_nonneg (fptBoldCoeff_nonneg μ (m - n₁) p)).symm
        have hg_norm : Summable fun q ↦ ‖g n₁ q‖ :=
          summable_norm_sum_mul_range_of_summable_norm h1_norm h2_norm
        have hfull_sum : Summable fun r : ℕ ↦ ∑ q ∈ Finset.range (r + 1), g n₁ q * μ.real {r - q} :=
          (summable_norm_sum_mul_range_of_summable_norm hg_norm hμ_norm).of_norm
        refine ⟨(summable_nat_add_iff 1).mpr hfull_sum, ?_⟩
        have hshift_le : (∑' p : ℕ, ∑ q ∈ Finset.range (p + 2), g n₁ q * μ.real {p + 1 - q}) ≤
            ∑' r : ℕ, ∑ q ∈ Finset.range (r + 1), g n₁ q * μ.real {r - q} := by
          rw [hfull_sum.tsum_eq_zero_add]
          have h0 : 0 ≤ ∑ q ∈ Finset.range 1, g n₁ q * μ.real {0 - q} :=
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (fptBoldCoeff_nonneg _ _ _) (fptBoldCoeff_nonneg _ _ _)) measureReal_nonneg
          linarith
        refine hshift_le.trans ?_
        rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg_norm hμ_norm,
          tsum_measureReal_singleton μ, mul_one,
          ← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1_norm h2_norm]
        exact mul_le_mul h1.2 h2.2 (tsum_nonneg fun _ ↦ fptBoldCoeff_nonneg _ _ _)
          (Nat.cast_nonneg _)
      have hEq : fptBoldCoeff μ (m + 1) = fun p ↦
          ∑ n₁ ∈ Finset.range (m + 1),
            ∑ q ∈ Finset.range (p + 2), g n₁ q * μ.real {p + 1 - q} := by
        ext p; rw [fptBoldCoeff_succ, fptCoeff_tutte_recurrence μ (by omega) p]
        simp only [Nat.add_sub_cancel, g]
      rw [hEq]
      refine ⟨summable_sum fun n₁ hn₁ ↦ (hterm n₁ hn₁).1, ?_⟩
      rw [Summable.tsum_finsetSum fun n₁ hn₁ ↦ (hterm n₁ hn₁).1]
      calc ∑ n₁ ∈ Finset.range (m + 1),
              ∑' p : ℕ, ∑ q ∈ Finset.range (p + 2), g n₁ q * μ.real {p + 1 - q}
          ≤ ∑ n₁ ∈ Finset.range (m + 1), (catalan n₁ : ℝ) * (catalan (m - n₁) : ℝ) :=
            Finset.sum_le_sum fun n₁ hn₁ ↦ (hterm n₁ hn₁).2
        _ = (catalan (m + 1) : ℝ) := by rw [catalan_succ, Nat.cast_sum, Finset.sum_range]; simp

/-- For any probability measure `μ` and tree size `n`, the flux sequence `p ↦ 𝐜_{n, p}` is
summable. -/
theorem summable_fptBoldCoeff (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    Summable (fptBoldCoeff μ n) := (summable_and_tsum_fptBoldCoeff_le_catalan μ n).1

/-- For any probability measure `μ` and tree size `n`, `∑' p, 𝐜_{n, p} ≤ catalan n`. -/
theorem tsum_fptBoldCoeff_le_catalan (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑' p : ℕ, fptBoldCoeff μ n p ≤ (catalan n : ℝ) :=
  (summable_and_tsum_fptBoldCoeff_le_catalan μ n).2

/-- For any probability measure `μ` and tree size `n`, `∑' p, 𝐜_{n, p} ≤ 4 ^ n`. -/
theorem tsum_fptBoldCoeff_le_four_pow (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑' p : ℕ, fptBoldCoeff μ n p ≤ (4 : ℝ) ^ n := by
  refine (tsum_fptBoldCoeff_le_catalan μ n).trans ?_
  have hnat : catalan n ≤ 4 ^ n := by
    have h1 : catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [succ_mul_catalan_eq_centralBinom] at h1
    exact h1.trans (Nat.centralBinom_le_four_pow n)
  exact_mod_cast hnat

/-! ### Generating Series and Tutte's Functional Equation -/

/-- Formal univariate power series `𝐅_0(x) = ∑_{n ≥ 0} 𝐜_{n, 0} x^n` of zero-flux fully parked
trees. -/
noncomputable def fptBoldZeroSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ fptBoldCoeff μ n 0

theorem fptBoldZeroSeries_def (μ : Measure ℕ) :
    fptBoldZeroSeries μ = PowerSeries.mk fun n ↦ fptBoldCoeff μ n 0 := by rfl

@[simp]
theorem coeff_fptBoldZeroSeries (μ : Measure ℕ) (n : ℕ) :
    PowerSeries.coeff n (fptBoldZeroSeries μ) = fptBoldCoeff μ n 0 := by
  simp [fptBoldZeroSeries_def]

/-- `fptBoldZeroSeries μ` has nonnegative coefficients. -/
instance instHasNonnegCoeffsFptBoldZeroSeries (μ : Measure ℕ) :
    PowerSeries.HasNonnegCoeffs (fptBoldZeroSeries μ) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun n ↦ fptBoldCoeff_nonneg μ n 0

/-- Real evaluation `𝐅_0(x)` of `fptBoldZeroSeries μ`. -/
noncomputable def fptBoldZero (μ : Measure ℕ) (x : ℝ) : ℝ :=
  (fptBoldZeroSeries μ).evalAt x

theorem fptBoldZero_def (μ : Measure ℕ) (x : ℝ) :
    fptBoldZero μ x = (fptBoldZeroSeries μ).evalAt x := by rfl

theorem fptBoldZero_eq_tsum (μ : Measure ℕ) (x : ℝ) :
    fptBoldZero μ x = ∑' n : ℕ, fptBoldCoeff μ n 0 * x ^ n := by
  rw [fptBoldZero_def, PowerSeries.evalAt_def]
  exact tsum_congr fun n ↦ by simp [smul_eq_mul]

@[simp]
theorem fptBoldZero_zero (μ : Measure ℕ) : fptBoldZero μ 0 = 1 := by
  rw [fptBoldZero_eq_tsum, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]; simp

/-- The convergence radius of `𝐅_0(x)` is at least `1 / 4`. -/
theorem quarter_le_radius_fptBoldZeroSeries (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (1 / 4) ≤ (fptBoldZeroSeries μ).radius := by
  let r : ℝ≥0 := ⟨1 / 4, by positivity⟩
  have hr_val : (r : ℝ) = 1 / 4 := rfl
  rw [show ENNReal.ofReal (1 / 4) = (r : ℝ≥0∞) by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl]
  refine PowerSeries.le_radius_of_bound 1 fun n ↦ ?_
  rw [coeff_fptBoldZeroSeries, Real.norm_of_nonneg (fptBoldCoeff_nonneg μ n 0), hr_val]
  have hle : fptBoldCoeff μ n 0 ≤ (4 : ℝ) ^ n :=
    ((summable_fptBoldCoeff μ n).le_tsum 0 fun _ _ ↦ fptBoldCoeff_nonneg μ n _).trans
      (tsum_fptBoldCoeff_le_four_pow μ n)
  calc fptBoldCoeff μ n 0 * (1 / 4 : ℝ) ^ n ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by gcongr
    _ = (4 * (1 / 4 : ℝ)) ^ n := (mul_pow 4 (1 / 4) n).symm
    _ = 1 := by norm_num

/-- Bivariate generating series `F(x, y) = ∑_{n ≥ 0} (∑_{p ≥ 0} c_{n, p} y^p) x^n`. -/
noncomputable def fptSeries (μ : Measure ℕ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, (∑' p : ℕ, fptCoeff μ n p * y ^ p) * x ^ n

theorem fptSeries_def (μ : Measure ℕ) (x y : ℝ) :
    fptSeries μ x y = ∑' n : ℕ, (∑' p : ℕ, fptCoeff μ n p * y ^ p) * x ^ n := by rfl

/-- Augmented bivariate generating series `𝐅(x, y) = 1 + F(x, y)`. -/
noncomputable def fptBoldSeries (μ : Measure ℕ) (x y : ℝ) : ℝ := 1 + fptSeries μ x y

theorem fptBoldSeries_def (μ : Measure ℕ) (x y : ℝ) :
    fptBoldSeries μ x y = 1 + fptSeries μ x y := by rfl

/-- Flux-indexed slice `𝐅_p(x) = [y^p] 𝐅(x, y) = ∑_{n ≥ 0} 𝐜_{n, p} x^n`. -/
noncomputable def fptFluxSeries (μ : Measure ℕ) (x : ℝ) (p : ℕ) : ℝ :=
  ∑' n : ℕ, fptBoldCoeff μ n p * x ^ n

theorem fptFluxSeries_def (μ : Measure ℕ) (x : ℝ) (p : ℕ) :
    fptFluxSeries μ x p = ∑' n : ℕ, fptBoldCoeff μ n p * x ^ n := by rfl

/-- Formal power series in `y` whose `p`-th coefficient is `𝐅_p(x)`. -/
noncomputable def fptFluxPowerSeries (μ : Measure ℕ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fptFluxSeries μ x)

theorem fptFluxPowerSeries_def (μ : Measure ℕ) (x : ℝ) :
    fptFluxPowerSeries μ x = PowerSeries.mk (fptFluxSeries μ x) := by rfl

@[simp]
theorem coeff_fptFluxPowerSeries (μ : Measure ℕ) (x : ℝ) (p : ℕ) :
    PowerSeries.coeff p (fptFluxPowerSeries μ x) = fptFluxSeries μ x p := by
  simp [fptFluxPowerSeries_def]

/-- For `x ≥ 0`, `fptFluxPowerSeries μ x` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_fptFluxPowerSeries (μ : Measure ℕ) {x : ℝ} (hx : 0 ≤ x) :
    PowerSeries.HasNonnegCoeffs (fptFluxPowerSeries μ x) :=
  PowerSeries.hasNonnegCoeffs_mk_iff.mpr fun p ↦ by
    rw [fptFluxSeries_def]
    exact tsum_nonneg fun n ↦ mul_nonneg (fptBoldCoeff_nonneg μ n p) (pow_nonneg hx n)

@[simp]
theorem fptFluxSeries_zero (μ : Measure ℕ) (x : ℝ) : fptFluxSeries μ x 0 = fptBoldZero μ x := by
  rw [fptFluxSeries_def, fptBoldZero_eq_tsum]

/-- At `y = 0`, `𝐅(x, 0) = 𝐅_0(x)` whenever the zero-flux series is summable at `x`. -/
theorem fptBoldSeries_zero (μ : Measure ℕ) (x : ℝ)
    (hsum : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) :
    fptBoldSeries μ x 0 = fptBoldZero μ x := by
  rw [fptBoldSeries_def, fptSeries_def, fptBoldZero_eq_tsum, hsum.tsum_eq_zero_add]
  simp only [fptBoldCoeff_zero_zero, pow_zero, mul_one, fptBoldCoeff_succ]
  congr 1
  have hsum' : Summable fun n : ℕ ↦ (∑' p : ℕ, fptCoeff μ n p * (0 : ℝ) ^ p) * x ^ n := by
    have hcongr : (fun n : ℕ ↦ (∑' p : ℕ, fptCoeff μ n p * (0 : ℝ) ^ p) * x ^ n) =
        fun n : ℕ ↦ fptCoeff μ n 0 * x ^ n := by
      ext n; rw [tsum_eq_single 0 fun p hp ↦ by simp [zero_pow hp]]; simp
    rw [hcongr, ← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr hsum).congr fun n ↦ by simp
  rw [hsum'.tsum_eq_zero_add]
  simp only [fptCoeff_zero_left, zero_mul, tsum_zero, zero_add]
  exact tsum_congr fun n ↦ by rw [tsum_eq_single 0 fun p hp ↦ by simp [zero_pow hp]]; simp

private lemma cauchy_prod_pow {a b : ℕ → ℝ} {x : ℝ}
    (ha : Summable fun n ↦ ‖a n * x ^ n‖) (hb : Summable fun n ↦ ‖b n * x ^ n‖) :
    (∑' n : ℕ, a n * x ^ n) * (∑' n : ℕ, b n * x ^ n) =
      ∑' m : ℕ, (∑ k ∈ Finset.range (m + 1), a k * b (m - k)) * x ^ m ∧
    Summable fun m : ℕ ↦ ‖(∑ k ∈ Finset.range (m + 1), a k * b (m - k)) * x ^ m‖ := by
  have hterm : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (a k * x ^ k) * (b (m - k) * x ^ (m - k))) =
        (∑ k ∈ Finset.range (m + 1), a k * b (m - k)) * x ^ m := by
    intro m; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show a k * x ^ k * (b (m - k) * x ^ (m - k)) = a k * b (m - k) * (x ^ k * x ^ (m - k))
      by ring, ← pow_add, Nat.add_sub_of_le hk']
  exact ⟨by rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb]; exact tsum_congr hterm,
    (summable_norm_sum_mul_range_of_summable_norm ha hb).congr fun m ↦ by rw [hterm m]⟩

private lemma fptFluxSeries_tutte_coeff {μ : Measure ℕ} {x : ℝ}
    (hsum_n : ∀ p : ℕ, Summable fun n : ℕ ↦ ‖fptBoldCoeff μ n p * x ^ n‖) (p : ℕ) :
    x * (∑ q ∈ Finset.range (p + 2),
      (∑ p₁ ∈ Finset.range (q + 1), fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) *
        μ.real {p + 1 - q}) =
    fptFluxSeries μ x p - (if p = 0 then 1 else 0) := by
  have hprod := fun q p₁ ↦ cauchy_prod_pow (hsum_n p₁) (hsum_n (q - p₁))
  have h1 : ∀ q ∈ Finset.range (p + 2),
      (∑ p₁ ∈ Finset.range (q + 1), fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) *
          μ.real {p + 1 - q} =
        ∑' m : ℕ,
          (∑ p₁ ∈ Finset.range (q + 1), ∑ n₁ ∈ Finset.range (m + 1),
            fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)) *
          μ.real {p + 1 - q} * x ^ m := by
    intro q _; simp_rw [fptFluxSeries_def, (hprod q _).1]
    rw [← Summable.tsum_finsetSum (fun p₁ _ ↦ (hprod q p₁).2.of_norm), ← tsum_mul_right]
    exact tsum_congr fun m ↦ by rw [← Finset.sum_mul]; ring
  have hq_sum : ∀ q ∈ Finset.range (p + 2), Summable fun m : ℕ ↦
      (∑ p₁ ∈ Finset.range (q + 1), ∑ n₁ ∈ Finset.range (m + 1),
        fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)) *
      μ.real {p + 1 - q} * x ^ m := fun q _ ↦
    ((summable_sum fun p₁ (_ : p₁ ∈ Finset.range (q + 1)) ↦
      (hprod q p₁).2.of_norm).mul_right (μ.real {p + 1 - q})).congr fun m ↦ by
      rw [← Finset.sum_mul]; ring
  rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum hq_sum, ← tsum_mul_left]
  have htsum_eq : (∑' m : ℕ, x * ∑ q ∈ Finset.range (p + 2),
        (∑ p₁ ∈ Finset.range (q + 1), ∑ n₁ ∈ Finset.range (m + 1),
          fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)) *
        μ.real {p + 1 - q} * x ^ m) =
      ∑' m : ℕ, fptBoldCoeff μ (m + 1) p * x ^ (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    rw [fptBoldCoeff_succ, fptCoeff_tutte_recurrence μ (by omega) p]; simp only [Nat.add_sub_cancel]
    rw [Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range (p + 2)),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.range (q + 1)) (t := Finset.range (m + 1)),
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htsum_eq, fptFluxSeries_def, (hsum_n p).of_norm.tsum_eq_zero_add]
  cases p <;> simp

private lemma two_mul_conv_le_fptBoldCoeff (μ : Measure ℕ) (m p : ℕ) :
    2 * μ.real {0} *
        (∑ n₁ ∈ Finset.range (m + 1), fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1)) ≤
      fptBoldCoeff μ (m + 1) p := by
  rw [fptBoldCoeff_succ, fptCoeff_tutte_recurrence μ (by omega) p]; simp only [Nat.add_sub_cancel]
  have hstep : ∀ n₁ ∈ Finset.range (m + 1),
      (fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1) +
        fptBoldCoeff μ n₁ (p + 1) * fptBoldCoeff μ (m - n₁) 0) * μ.real {0} ≤
      ∑ q ∈ Finset.range (p + 2),
        (∑ p₁ ∈ Finset.range (q + 1),
          fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)) *
        μ.real {p + 1 - q} := by
    intro n₁ _
    have hq_le := Finset.single_le_sum (f := fun q ↦
        (∑ p₁ ∈ Finset.range (q + 1),
          fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (q - p₁)) *
        μ.real {p + 1 - q})
      (fun q _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (fptBoldCoeff_nonneg _ _ _) (fptBoldCoeff_nonneg _ _ _)) measureReal_nonneg)
      (Finset.mem_range.mpr (by omega : p + 1 < p + 2))
    rw [Nat.sub_self] at hq_le
    refine le_trans ?_ hq_le; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hpair : ({0, p + 1} : Finset ℕ) ⊆ Finset.range (p + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p₁ ↦ fptBoldCoeff μ n₁ p₁ * fptBoldCoeff μ (m - n₁) (p + 1 - p₁))
      hpair fun p₁ _ _ ↦ mul_nonneg (fptBoldCoeff_nonneg _ _ _) (fptBoldCoeff_nonneg _ _ _)
    rwa [Finset.sum_pair (by omega : 0 ≠ p + 1), Nat.sub_zero, Nat.sub_self] at hsum_pair
  have hsum_rev :
      ∑ n₁ ∈ Finset.range (m + 1), fptBoldCoeff μ n₁ (p + 1) * fptBoldCoeff μ (m - n₁) 0 =
        ∑ n₁ ∈ Finset.range (m + 1), fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    have hn₁' : n₁ < m + 1 := Finset.mem_range.mp hn₁
    rw [show m + 1 - 1 - n₁ = m - n₁ by omega, show m - (m - n₁) = n₁ by omega, mul_comm]
  calc 2 * μ.real {0} *
          ∑ n₁ ∈ Finset.range (m + 1), fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1)
      = ∑ n₁ ∈ Finset.range (m + 1),
          (fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1) +
            fptBoldCoeff μ n₁ (p + 1) * fptBoldCoeff μ (m - n₁) 0) * μ.real {0} := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, hsum_rev]; ring
    _ ≤ _ := Finset.sum_le_sum hstep

private lemma summable_and_step_fptFluxSeries {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (hμ0 : 0 < μ.real {0})
    (h0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) :
    ∀ p : ℕ,
      Summable (fun n : ℕ ↦ fptBoldCoeff μ n p * x ^ n) ∧
      2 * μ.real {0} * x * fptBoldZero μ x * fptFluxSeries μ x (p + 1) ≤ fptFluxSeries μ x p := by
  have hstep_from : ∀ p : ℕ,
      Summable (fun n : ℕ ↦ fptBoldCoeff μ n p * x ^ n) →
      Summable (fun n : ℕ ↦ fptBoldCoeff μ n (p + 1) * x ^ n) ∧
      2 * μ.real {0} * x * fptBoldZero μ x * fptFluxSeries μ x (p + 1) ≤ fptFluxSeries μ x p := by
    intro p hp
    have hcoeff_le : ∀ n : ℕ, 2 * μ.real {0} * x * (fptBoldCoeff μ n (p + 1) * x ^ n) ≤
        fptBoldCoeff μ (n + 1) p * x ^ (n + 1) := by
      intro n
      have h0_le : fptBoldCoeff μ 0 0 * fptBoldCoeff μ (n - 0) (p + 1) ≤
          ∑ n₁ ∈ Finset.range (n + 1), fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (n - n₁) (p + 1) :=
        Finset.single_le_sum
          (f := fun n₁ ↦ fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (n - n₁) (p + 1))
          (fun _ _ ↦ mul_nonneg (fptBoldCoeff_nonneg _ _ _) (fptBoldCoeff_nonneg _ _ _))
          (Finset.mem_range.mpr (Nat.succ_pos n))
      simp only [fptBoldCoeff_zero_zero, one_mul, Nat.sub_zero] at h0_le
      have h2 := (mul_le_mul_of_nonneg_left h0_le (by positivity)).trans
        (two_mul_conv_le_fptBoldCoeff μ n p)
      calc 2 * μ.real {0} * x * (fptBoldCoeff μ n (p + 1) * x ^ n)
          = (2 * μ.real {0} * fptBoldCoeff μ n (p + 1)) * x ^ (n + 1) := by rw [pow_succ]; ring
        _ ≤ fptBoldCoeff μ (n + 1) p * x ^ (n + 1) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hx.le _)
    have hp1 : Summable fun n : ℕ ↦ fptBoldCoeff μ n (p + 1) * x ^ n := by
      have hmul := ((summable_nat_add_iff 1).mpr hp).of_nonneg_of_le (fun n ↦ by
        have := fptBoldCoeff_nonneg μ n (p + 1); positivity) hcoeff_le
      have hc : 2 * μ.real {0} * x ≠ 0 := by positivity
      exact (hmul.mul_left (2 * μ.real {0} * x)⁻¹).congr fun n ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    refine ⟨hp1, ?_⟩
    have h0_norm : Summable fun n ↦ ‖fptBoldCoeff μ n 0 * x ^ n‖ :=
      h0.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (fptBoldCoeff_nonneg _ _ _)
        (pow_nonneg hx.le _))).symm
    have hp1_norm : Summable fun n ↦ ‖fptBoldCoeff μ n (p + 1) * x ^ n‖ :=
      hp1.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (fptBoldCoeff_nonneg _ _ _)
        (pow_nonneg hx.le _))).symm
    have ⟨hprod_eq, hconv_norm⟩ := cauchy_prod_pow h0_norm hp1_norm
    calc 2 * μ.real {0} * x * fptBoldZero μ x * fptFluxSeries μ x (p + 1)
        = ∑' m : ℕ, (2 * μ.real {0} * x) * ((∑ n₁ ∈ Finset.range (m + 1),
            fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1)) * x ^ m) := by
          rw [mul_assoc (2 * μ.real {0} * x), fptBoldZero_eq_tsum, fptFluxSeries_def,
            hprod_eq, ← tsum_mul_left]
      _ ≤ ∑' m : ℕ, fptBoldCoeff μ (m + 1) p * x ^ (m + 1) := by
          refine (hconv_norm.of_norm.mul_left (2 * μ.real {0} * x)).tsum_le_tsum (fun m ↦ ?_)
            ((summable_nat_add_iff 1).mpr hp)
          calc (2 * μ.real {0} * x) * ((∑ n₁ ∈ Finset.range (m + 1),
                  fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1)) * x ^ m)
              = (2 * μ.real {0} * ∑ n₁ ∈ Finset.range (m + 1),
                  fptBoldCoeff μ n₁ 0 * fptBoldCoeff μ (m - n₁) (p + 1)) * x ^ (m + 1) := by
                rw [pow_succ]; ring
            _ ≤ fptBoldCoeff μ (m + 1) p * x ^ (m + 1) :=
                mul_le_mul_of_nonneg_right (two_mul_conv_le_fptBoldCoeff μ m p)
                  (pow_nonneg hx.le _)
      _ ≤ fptFluxSeries μ x p := by
          rw [fptFluxSeries_def, hp.tsum_eq_zero_add]
          have h0_nn : 0 ≤ fptBoldCoeff μ 0 p * x ^ 0 :=
            mul_nonneg (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hx.le _)
          linarith
  intro p
  induction p with
  | zero => exact ⟨h0, (hstep_from 0 h0).2⟩
  | succ p ih => exact ⟨(hstep_from p ih.1).1, (hstep_from (p + 1) (hstep_from p ih.1).1).2⟩

/-- Summability at flux `0` (for `x > 0` and `μ({0}) > 0`) propagates to every flux `p`. -/
theorem summable_fptFluxSeries_of_zero {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (hμ0 : 0 < μ.real {0})
    (h0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) (p : ℕ) :
    Summable fun n : ℕ ↦ fptBoldCoeff μ n p * x ^ n :=
  (summable_and_step_fptFluxSeries hx hμ0 h0 p).1

/-- Exponential decay step bound between consecutive flux slices:
`2 * μ({0}) * x * 𝐅_0(x) * 𝐅_{p + 1}(x) ≤ 𝐅_p(x)`. -/
theorem fptFluxSeries_succ_le {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (hμ0 : 0 < μ.real {0})
    (h0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) (p : ℕ) :
    2 * μ.real {0} * x * fptBoldZero μ x * fptFluxSeries μ x (p + 1) ≤ fptFluxSeries μ x p :=
  (summable_and_step_fptFluxSeries hx hμ0 h0 p).2

/-- When `x > 0`, `μ({0}) > 0`, and `𝐅_0(x)` converges, the flux power series `∑_p 𝐅_p(x) y^p`
has strictly positive radius of convergence. -/
theorem fptFluxPowerSeries_radius_pos {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (hμ0 : 0 < μ.real {0})
    (h0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) :
    0 < (fptFluxPowerSeries μ x).radius := by
  have hF0_ge : 1 ≤ fptBoldZero μ x := by
    rw [fptBoldZero_eq_tsum]
    simpa using h0.le_tsum 0 fun n _ ↦ mul_nonneg (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hx.le _)
  let r : ℝ≥0 := ⟨2 * μ.real {0} * x * fptBoldZero μ x, by positivity⟩
  have hr_pos : 0 < (r : ℝ) := by
    change 0 < 2 * μ.real {0} * x * fptBoldZero μ x; positivity
  have hle : (r : ℝ≥0∞) ≤ (fptFluxPowerSeries μ x).radius := by
    refine PowerSeries.le_radius_of_bound (fptBoldZero μ x) fun p ↦ ?_
    have hnn : 0 ≤ fptFluxSeries μ x p := by
      rw [fptFluxSeries_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hx.le _)
    rw [coeff_fptFluxPowerSeries, Real.norm_of_nonneg hnn]; clear hnn
    induction p with
    | zero => simp
    | succ p ih =>
      calc fptFluxSeries μ x (p + 1) * (r : ℝ) ^ (p + 1)
          = ((r : ℝ) * fptFluxSeries μ x (p + 1)) * (r : ℝ) ^ p := by rw [pow_succ]; ring
        _ ≤ fptFluxSeries μ x p * (r : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right (fptFluxSeries_succ_le hx hμ0 h0 p) (pow_nonneg hr_pos.le _)
        _ ≤ fptBoldZero μ x := ih
  exact (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr_pos)).trans_le hle

/-- **Formal power series Tutte equation** in the catalytic variable `y`:
`y * (𝐅(x, y) - 1) = x * (𝐅(x, y)^2 * G(y) - 𝐅_0(x)^2 * μ({0}))`. -/
theorem fptFluxPowerSeries_tutte_eq {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (hμ0 : 0 < μ.real {0})
    (h0 : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) :
    PowerSeries.X * (fptFluxPowerSeries μ x - 1) =
      PowerSeries.C x *
        ((fptFluxPowerSeries μ x) ^ 2 * pgfSeries μ -
          PowerSeries.C ((fptBoldZero μ x) ^ 2 * μ.real {0})) := by
  have hsum_norm : ∀ p : ℕ, Summable fun n : ℕ ↦ ‖fptBoldCoeff μ n p * x ^ n‖ := fun p ↦
    (summable_fptFluxSeries_of_zero hx hμ0 h0 p).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (fptBoldCoeff_nonneg _ _ _) (pow_nonneg hx.le _))).symm
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_mul, PowerSeries.coeff_C, sq]
  | succ p =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_fptFluxPowerSeries, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    have hcoeff_prod : PowerSeries.coeff (p + 1)
        ((fptFluxPowerSeries μ x) ^ 2 * pgfSeries μ) =
        ∑ q ∈ Finset.range (p + 2),
          (∑ p₁ ∈ Finset.range (q + 1), fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) *
            μ.real {p + 1 - q} := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a ((fptFluxPowerSeries μ x) ^ 2) *
            PowerSeries.coeff b (pgfSeries μ)) (p + 1)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
          PowerSeries.coeff a (fptFluxPowerSeries μ x) *
            PowerSeries.coeff b (fptFluxPowerSeries μ x)) q]
      simp
    rw [hcoeff_prod, fptFluxSeries_tutte_coeff hsum_norm p]

private lemma summable_norm_prod_fptBoldCoeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| ≤ 1) :
    Summable fun np : ℕ × ℕ ↦ ‖fptBoldCoeff μ np.1 np.2 * y ^ np.2 * x ^ np.1‖ := by
  have houter : Summable fun n : ℕ ↦ (4 * |x|) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hterm_le : ∀ n p : ℕ,
      ‖fptBoldCoeff μ n p * y ^ p * x ^ n‖ ≤ fptBoldCoeff μ n p * |x| ^ n := fun n p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fptBoldCoeff_nonneg μ n p),
      abs_pow, abs_pow]
    have hnn := fptBoldCoeff_nonneg μ n p
    have hyp : |y| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
    calc fptBoldCoeff μ n p * |y| ^ p * |x| ^ n ≤ fptBoldCoeff μ n p * 1 * |x| ^ n := by gcongr
      _ = fptBoldCoeff μ n p * |x| ^ n := by ring
  have hinner : ∀ n : ℕ, Summable fun p : ℕ ↦ ‖fptBoldCoeff μ n p * y ^ p * x ^ n‖ := fun n ↦
    ((summable_fptBoldCoeff μ n).mul_right (|x| ^ n)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hterm_le n)
  have htsum_bound : Summable fun n : ℕ ↦ ∑' p : ℕ, ‖fptBoldCoeff μ n p * y ^ p * x ^ n‖ := by
    refine houter.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∑' p : ℕ, ‖fptBoldCoeff μ n p * y ^ p * x ^ n‖
        ≤ ∑' p : ℕ, fptBoldCoeff μ n p * |x| ^ n :=
          (hinner n).tsum_le_tsum (hterm_le n) ((summable_fptBoldCoeff μ n).mul_right (|x| ^ n))
      _ = (∑' p : ℕ, fptBoldCoeff μ n p) * |x| ^ n := tsum_mul_right
      _ ≤ (4 : ℝ) ^ n * |x| ^ n :=
          mul_le_mul_of_nonneg_right (tsum_fptBoldCoeff_le_four_pow μ n)
            (pow_nonneg (abs_nonneg x) n)
      _ = (4 * |x|) ^ n := (mul_pow 4 |x| n).symm
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hinner, htsum_bound⟩

private lemma summable_norm_fptBoldCoeff_x (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : ℝ} (hx : |x| < 1 / 4) (p : ℕ) :
    Summable fun n : ℕ ↦ ‖fptBoldCoeff μ n p * x ^ n‖ := by
  refine (summable_geometric_of_lt_one (by positivity) (by linarith : 4 * |x| < 1)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fptBoldCoeff_nonneg μ n p), abs_pow, mul_pow]
  have hle : fptBoldCoeff μ n p ≤ (4 : ℝ) ^ n :=
    ((summable_fptBoldCoeff μ n).le_tsum p fun _ _ ↦ fptBoldCoeff_nonneg μ n _).trans
      (tsum_fptBoldCoeff_le_four_pow μ n)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) n)

/-- For a probability measure `μ`, `|x| < 1/4`, and `|y| ≤ 1`, the outer `n`-sum defining
`fptSeries μ x y` and each inner `p`-sum converge. -/
theorem fptBoldSeries_summable_of_lt_quarter {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| ≤ 1) :
    (∀ n : ℕ, Summable fun p : ℕ ↦ fptBoldCoeff μ n p * y ^ p) ∧
    Summable fun n : ℕ ↦ (∑' p : ℕ, fptBoldCoeff μ n p * y ^ p) * x ^ n := by
  have hinner : ∀ n : ℕ, Summable fun p : ℕ ↦ fptBoldCoeff μ n p * y ^ p := fun n ↦
    Summable.of_norm ((summable_fptBoldCoeff μ n).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fptBoldCoeff_nonneg μ n p), abs_pow]
        have hnn := fptBoldCoeff_nonneg μ n p
        have hyp : |y| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
        calc fptBoldCoeff μ n p * |y| ^ p ≤ fptBoldCoeff μ n p * 1 := by gcongr
          _ = fptBoldCoeff μ n p := mul_one _)
  have hprod_norm := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_prod_fptBoldCoeff μ hx hy)
  refine ⟨hinner, Summable.of_norm (hprod_norm.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_)⟩
  intro n; rw [← tsum_mul_right]; exact norm_tsum_le_tsum_norm (hprod_norm.1 n)

/-- For `|x| < 1/4` and `|y| ≤ 1`, `𝐅(x, y)` equals the `y`-power series `∑' p, 𝐅_p(x) * y^p`. -/
theorem fptBoldSeries_eq_tsum_fptFluxSeries {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| ≤ 1) :
    fptBoldSeries μ x y = ∑' p : ℕ, fptFluxSeries μ x p * y ^ p := by
  have hprod : Summable (Function.uncurry fun n p : ℕ ↦ fptBoldCoeff μ n p * y ^ p * x ^ n) :=
    (summable_norm_prod_fptBoldCoeff μ hx hy).of_norm
  have hbold : fptBoldSeries μ x y =
      ∑' n : ℕ, (∑' p : ℕ, fptBoldCoeff μ n p * y ^ p) * x ^ n := by
    have houter := (fptBoldSeries_summable_of_lt_quarter (μ := μ) hx hy).2
    rw [houter.tsum_eq_zero_add]
    have h0 : (∑' p : ℕ, fptBoldCoeff μ 0 p * y ^ p) * x ^ 0 = 1 := by
      rw [tsum_eq_single 0 fun p hp ↦ by
        cases p with | zero => exact absurd rfl hp | succ k => simp]
      simp
    rw [h0, fptBoldSeries_def, fptSeries_def]; congr 1
    have hser_sum : Summable fun n : ℕ ↦ (∑' p : ℕ, fptCoeff μ n p * y ^ p) * x ^ n := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr houter).congr fun n ↦ by simp
    rw [hser_sum.tsum_eq_zero_add]
    simp only [fptCoeff_zero_left, zero_mul, tsum_zero, zero_add]
    exact tsum_congr fun n ↦ by simp only [fptBoldCoeff_succ]
  rw [hbold]
  calc ∑' n : ℕ, (∑' p : ℕ, fptBoldCoeff μ n p * y ^ p) * x ^ n
      = ∑' n : ℕ, ∑' p : ℕ, fptBoldCoeff μ n p * y ^ p * x ^ n :=
        tsum_congr fun n ↦ tsum_mul_right.symm
    _ = ∑' p : ℕ, ∑' n : ℕ, fptBoldCoeff μ n p * y ^ p * x ^ n :=
        Summable.tsum_comm ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod)
    _ = ∑' p : ℕ, fptFluxSeries μ x p * y ^ p := tsum_congr fun p ↦ by
        rw [fptFluxSeries_def, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring

/-- For `|x| < 1/4`, the bivariate generating series `y ↦ 𝐅(x, y)` is real-analytic on `(-1, 1)`. -/
theorem analyticOnNhd_fptBoldSeries_right {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x : ℝ} (hx : |x| < 1 / 4) :
    AnalyticOnNhd ℝ (fptBoldSeries μ x) (Set.Ioo (-1) 1) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fptFluxSeries μ x)
  have hbound : ∀ k : ℕ, ‖p k‖ * (1 : ℝ) ^ k ≤ (1 - 4 * |x|)⁻¹ := fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one, fptFluxSeries_def]
    have hsum_k := summable_norm_fptBoldCoeff_x μ hx k
    have hgeom : HasSum (fun n : ℕ ↦ (4 * |x|) ^ n) (1 - 4 * |x|)⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) (by linarith)
    refine (norm_tsum_le_tsum_norm hsum_k).trans (hgeom.tsum_eq ▸ hsum_k.tsum_le_tsum (fun n ↦ ?_)
      hgeom.summable)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fptBoldCoeff_nonneg μ n k), abs_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (((summable_fptBoldCoeff μ n).le_tsum k fun _ _ ↦ fptBoldCoeff_nonneg μ n _).trans
        (tsum_fptBoldCoeff_le_four_pow μ n)) (pow_nonneg (abs_nonneg x) n)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_bound (1 - 4 * |x|)⁻¹ (r := (1 : ℝ≥0)) hbound
  have han : AnalyticOnNhd ℝ p.sum (Metric.ball (0 : ℝ) 1) := by
    have hball : Metric.eball (0 : ℝ) 1 = Metric.ball (0 : ℝ) 1 := by
      simpa using Metric.eball_ofReal (x := (0 : ℝ)) (ε := (1 : ℝ))
    rw [← hball]
    exact ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono
      zero_lt_one hrad).analyticOnNhd
  intro y hy
  have hy_ball : y ∈ Metric.ball (0 : ℝ) 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using abs_lt.mpr hy
  have heq : fptBoldSeries μ x =ᶠ[𝓝 y] p.sum := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    rw [fptBoldSeries_eq_tsum_fptFluxSeries hx (abs_lt.mpr hz).le]
    change ∑' k : ℕ, fptFluxSeries μ x k * z ^ k =
      FormalMultilinearSeries.ofScalarsSum (fptFluxSeries μ x) z
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact tsum_congr fun k ↦ by rw [smul_eq_mul]
  exact (han y hy_ball).congr heq.symm

/-- **Tutte's analytic functional equation**: for any probability measure `μ`, `|x| < 1/4`, and
`|y| ≤ 1`,
`y + 𝐅(x, y)^2 * x * G(y) - y * 𝐅(x, y) - 𝐅_0(x)^2 * x * μ({0}) = 0`. -/
theorem tutte_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] {x y : ℝ}
    (hx : |x| < 1 / 4) (hy : |y| ≤ 1) :
    y + (fptBoldSeries μ x y) ^ 2 * x * pgfVal μ y -
      y * fptBoldSeries μ x y - (fptBoldZero μ x) ^ 2 * x * μ.real {0} = 0 := by
  rw [pgfVal_eq_tsum]
  have hsum_n := summable_norm_fptBoldCoeff_x μ hx
  have hsum_F_norm : Summable fun p : ℕ ↦ ‖fptFluxSeries μ x p * y ^ p‖ := by
    have hprod_swap : Summable fun pn : ℕ × ℕ ↦ ‖fptBoldCoeff μ pn.2 pn.1 * y ^ pn.1 * x ^ pn.2‖ :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_norm_prod_fptBoldCoeff μ hx hy)
    have houter := ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_swap).2
    refine houter.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [fptFluxSeries_def, ← tsum_mul_right]
    have hp_norm : Summable fun n : ℕ ↦ ‖fptBoldCoeff μ n p * x ^ n * y ^ p‖ :=
      ((hsum_n p).mul_right ‖y ^ p‖).congr fun n ↦ (norm_mul _ _).symm
    refine (norm_tsum_le_tsum_norm hp_norm).trans_eq (tsum_congr fun n ↦ ?_)
    rw [show fptBoldCoeff μ n p * x ^ n * y ^ p = fptBoldCoeff μ n p * y ^ p * x ^ n by ring]
  have hsum_G_norm : Summable fun k : ℕ ↦ ‖μ.real {k} * y ^ k‖ :=
    (summable_measureReal_singleton μ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow]
      calc μ.real {k} * |y| ^ k ≤ μ.real {k} * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy) measureReal_nonneg
        _ = μ.real {k} := mul_one _
  have ⟨hsq_eq_raw, hsq_norm⟩ := cauchy_prod_pow hsum_F_norm hsum_F_norm
  have hsq_eq : (fptBoldSeries μ x y) ^ 2 = ∑' q : ℕ, (∑ p₁ ∈ Finset.range (q + 1),
      fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) * y ^ q := by
    rw [fptBoldSeries_eq_tsum_fptFluxSeries hx hy, sq, hsq_eq_raw]
  have ⟨htriple_eq_raw, htriple_norm⟩ := cauchy_prod_pow hsq_norm hsum_G_norm
  have hmain : x * ((fptBoldSeries μ x y) ^ 2 * (∑' k : ℕ, μ.real {k} * y ^ k)) =
      (fptBoldZero μ x) ^ 2 * x * μ.real {0} + y * (fptBoldSeries μ x y - 1) := by
    rw [hsq_eq, htriple_eq_raw, htriple_norm.of_norm.tsum_eq_zero_add, mul_add]
    have h0 : x * ((∑ q ∈ Finset.range 1,
        (∑ p₁ ∈ Finset.range (q + 1), fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) *
          μ.real {0 - q}) * y ^ 0) = (fptBoldZero μ x) ^ 2 * x * μ.real {0} := by simp [sq]; ring
    rw [h0]; congr 1
    rw [← tsum_mul_left]
    have hshift :
        (∑' p : ℕ, x * ((∑ q ∈ Finset.range (p + 2),
          (∑ p₁ ∈ Finset.range (q + 1), fptFluxSeries μ x p₁ * fptFluxSeries μ x (q - p₁)) *
            μ.real {p + 1 - q}) * y ^ (p + 1))) =
        ∑' p : ℕ, (fptFluxSeries μ x p - (if p = 0 then 1 else 0)) * y ^ (p + 1) :=
      tsum_congr fun p ↦ by rw [← mul_assoc, fptFluxSeries_tutte_coeff hsum_n p]
    rw [hshift]
    have hsub_sum : Summable fun p : ℕ ↦ (if p = 0 then (1 : ℝ) else 0) * y ^ (p + 1) :=
      summable_of_ne_finset_zero (s := {0}) fun p hp ↦ by
        rw [Finset.mem_singleton] at hp; simp [hp]
    have hF_shift : Summable fun p : ℕ ↦ fptFluxSeries μ x p * y ^ (p + 1) :=
      (hsum_F_norm.of_norm.mul_left y).congr fun p ↦ by rw [pow_succ]; ring
    have hsub_eq : (∑' p : ℕ, (if p = 0 then (1 : ℝ) else 0) * y ^ (p + 1)) = y := by
      rw [tsum_eq_single 0 fun p hp ↦ by simp [hp]]; simp
    have hF_eq : (∑' p : ℕ, fptFluxSeries μ x p * y ^ (p + 1)) = y * fptBoldSeries μ x y := by
      rw [fptBoldSeries_eq_tsum_fptFluxSeries hx hy, ← tsum_mul_left]
      exact tsum_congr fun p ↦ by rw [pow_succ]; ring
    simp_rw [sub_mul]; rw [hF_shift.tsum_sub hsub_sum, hF_eq, hsub_eq]; ring
  linarith

end Papers.arxiv_2205_15932
