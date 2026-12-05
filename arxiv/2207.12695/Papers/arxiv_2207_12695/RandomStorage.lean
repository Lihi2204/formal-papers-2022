module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2207_12695.SingleBlockLST
public import Papers.arxiv_2207_12695.TwoBlockLST
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Random Storage Policy Order Picking Time Distributions and Moments

This module formalizes the single-block and 2-block random storage policies, the closed-form
per-aisle and total order picking time Laplace-Stieltjes transforms, the right-derivative of the
total order picking time Laplace-Stieltjes transform at `0`, the expected order picking time under
random storage, and the Section 4 exponential-pick-time specializations from Section 3.3 and
Section 4 of Engels, Adan, Boxma, and Resing, *Exact results for the order picking time
distribution under return routing*.

## Main declarations

* `Papers.arxiv_2207_12695.randomStoragePolicy`,
  `Papers.arxiv_2207_12695.randomStoragePolicy_locCDF_of_mem_Icc`,
  `Papers.arxiv_2207_12695.singleBlockAisleSubLST_randomStorage_congr`: single-block random
  storage policy ($p_i = 1 / k$, $F_i(x) = x$ on $[0, 1]$) and aisle-index invariance of
  $\psi_{T_i}(s)$.
* `Papers.arxiv_2207_12695.randomAisleSubLSTFormula`,
  `Papers.arxiv_2207_12695.singleBlockAisleSubLST_randomStorage`,
  `Papers.arxiv_2207_12695.singleBlockAisleSubLST_randomStorage_of_eq`: closed-form
  per-aisle transform component $\psi_{T_i}(s)$ under random storage and its removable-singularity
  value.
* `Papers.arxiv_2207_12695.lst_singleBlockTotalTime_randomStorage_sum`,
  `Papers.arxiv_2207_12695.lst_singleBlockTotalTime_randomStorage`,
  `Papers.arxiv_2207_12695.lst_singleBlockTotalTime_randomStorage_of_eq`: finite-sum and
  rational-exponential total order picking time LST under single-block random storage.
* `Papers.arxiv_2207_12695.hasDerivWithinAt_lst_singleBlockTotalTime_zero`,
  `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_randomStorage`,
  `Papers.arxiv_2207_12695.paperNoteExpectedTimeFormula`,
  `Papers.arxiv_2207_12695.laplaceStieltjes_expMeasure_one_fifth`,
  `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_ne_paperNoteFormula_section4`,
  `Papers.arxiv_2207_12695.expected_singleBlockTotalTime_ne_paperNoteFormula_zeroPickTime`:
  right-derivative of the LST at `0`, repaired first-moment formula under random storage,
  exponential pick-time LST, and counterexamples to the displayed Note formula.
* `Papers.arxiv_2207_12695.twoBlockRandomStoragePolicy`,
  `Papers.arxiv_2207_12695.twoBlockSubAisleLST_randomStorage_eq_singleBlock`,
  `Papers.arxiv_2207_12695.lst_twoBlockTotalTime_randomStorage`,
  `Papers.arxiv_2207_12695.twoBlockRandomAisleLST_gt_unscaledLength`,
  `Papers.arxiv_2207_12695.twoBlockRandomAisleLST_ne_unscaledLength_section4`: 2-block
  random storage policy, repaired $(k, w_a, l) \mapsto (2k, w_a / 2, l / 2)$ reduction, and
  strict-inequality / Section 4 counterexamples to omitting $l \mapsto l / 2$.

## Source correspondence

* Single-block random storage LST: , ,
  , .
* First-moment Note and 2-block random storage reduction: .
* Numerical benchmark parameters ($k = 15$, $l = 20$, $w_a = 2.5$, $v = 0.83$, $\lambda = 10$,
  $P \sim \mathrm{Exp}(1/5)$): .

## Formalization Notes

* **Section 3.3 Note formula for $\mathbb{E}[T]$**: Two statement discrepancies occur in the
  displayed expectation following the single-block random storage proof: the expected pick-time
  contribution $\lambda \mathbb{E}[P]$ is omitted, and the within-aisle vertical travel expectation
  is written as $+\frac{2 l k^2}{v \lambda}\bigl(1 - \exp(-\lambda / k)\bigr)$ rather than
  $\frac{2 l k}{v} - \frac{2 l k^2}{v \lambda}\bigl(1 - \exp(-\lambda / k)\bigr)$. Both the
  repaired expectation (`expected_singleBlockTotalTime_randomStorage`, matching the negative
  right-derivative of the LST at `0` in `hasDerivWithinAt_lst_singleBlockTotalTime_zero`) and
  concrete counterexamples (`expected_singleBlockTotalTime_ne_paperNoteFormula_section4` and
  `expected_singleBlockTotalTime_ne_paperNoteFormula_zeroPickTime`) are formalized below.
* **Section 3.3 2-block random storage substitution**: Expressing the 2-block random storage aisle
  factor $\psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$ as the square of the single-block expression requires
  replacing $l$ by $l / 2$ in addition to replacing $k$ by $2k$ and $w_a$ by $w_a / 2$ (consistent
  with the sub-aisle derivation in Section 3.2). Both the repaired identity
  (`twoBlockSubAisleLST_randomStorage_eq_singleBlock`, `lst_twoBlockTotalTime_randomStorage`) and
  counterexamples to leaving $l$ unscaled (`twoBlockRandomAisleLST_gt_unscaledLength`,
  `twoBlockRandomAisleLST_ne_unscaledLength_section4`) are formalized below.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Private analytic and algebraic helpers -/

section Helpers

private lemma uniformMeasure_zero_one_Icc :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Icc 0 1) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]
  norm_num

private lemma cdf_uniformMeasure_zero_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) x = x := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  rcases hx with ⟨hx0, hx1⟩
  split_ifs <;> linarith

private lemma intervalIntegral_exp_mul_zero_one (c : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.exp (c * x) =
      if c = 0 then 1 else (Real.exp c - 1) / c := by
  split_ifs with hc
  · simp [hc]
  · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
      convert hd1.exp.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma fin_card_Ioi_cast {k : ℕ} (i : Fin k) :
    ((Finset.Ioi i).card : ℝ) = (k : ℝ) - 1 - (i : ℝ) := by
  rw [Fin.card_Ioi, Nat.sub_sub, Nat.cast_sub (by omega : 1 + (i : ℕ) ≤ k),
    Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_uniform_geom {k : ℕ} (hk : 0 < k) (lam A ψ : ℝ) :
    ∑ i : Fin k, Real.exp (-lam * ∑ _m ∈ Finset.Ioi i, (1 / (k : ℝ))) *
        (A * ψ - Real.exp (-lam * (1 / (k : ℝ)))) *
        ∏ _m ∈ Finset.Iio i, ψ =
      (A * ψ - Real.exp (-lam / k)) * Real.exp (-lam * (k - 1) / k) *
        ∑ j ∈ Finset.range k, (Real.exp (lam / k) * ψ) ^ j := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hterm (i : Fin k) :
      Real.exp (-lam * ∑ _m ∈ Finset.Ioi i, (1 / (k : ℝ))) *
          (A * ψ - Real.exp (-lam * (1 / (k : ℝ)))) *
          ∏ _m ∈ Finset.Iio i, ψ =
        (A * ψ - Real.exp (-lam / k)) * Real.exp (-lam * (k - 1) / k) *
          (Real.exp (lam / k) * ψ) ^ (i : ℕ) := by
    rw [Finset.sum_const, nsmul_eq_mul, fin_card_Ioi_cast i, Finset.prod_const, Fin.card_Iio,
      mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (-lam * (((k : ℝ) - 1 - (i : ℝ)) * (1 / (k : ℝ)))) =
        Real.exp (-lam * ((k : ℝ) - 1) / k) * Real.exp ((i : ℝ) * (lam / k)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hk']; ring
    rw [hexp, show -lam * (1 / (k : ℝ)) = -lam / k by ring]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]

private lemma uniform_geom_closed_form {k : ℕ} (hk : 0 < k) (lam A ψ : ℝ)
    (h_geom : Real.exp (lam / k) * ψ ≠ 1) :
    Real.exp (-lam) +
        (A * ψ - Real.exp (-lam / k)) * Real.exp (-lam * (k - 1) / k) *
          ∑ j ∈ Finset.range k, (Real.exp (lam / k) * ψ) ^ j =
      Real.exp (-lam) *
        (1 + Real.exp (lam / k) * (A * ψ - Real.exp (-lam / k)) *
          ((1 - Real.exp lam * ψ ^ k) / (1 - Real.exp (lam / k) * ψ))) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : ∑ j ∈ Finset.range k, (Real.exp (lam / k) * ψ) ^ j =
      (1 - Real.exp lam * ψ ^ k) / (1 - Real.exp (lam / k) * ψ) := by
    rw [geom_sum_eq h_geom]
    have hpow : (Real.exp (lam / k) * ψ) ^ k = Real.exp lam * ψ ^ k := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk']
    have hden : Real.exp (lam / k) * ψ - 1 = -(1 - Real.exp (lam / k) * ψ) := by ring
    rw [hpow, hden, div_neg, ← neg_div, neg_sub]
  have hexp : Real.exp (-lam * ((k : ℝ) - 1) / k) =
      Real.exp (-lam) * Real.exp (lam / k) := by
    rw [← Real.exp_add]; congr 1; field_simp [hk']; ring
  rw [hsum, hexp]; ring

end Helpers

/-! ### Single-block random storage policy -/

section SingleBlockRandomPolicy

/-- Single-block random storage policy over `k` aisles (`0 < k`), assigning equal selection
probability $p_i = 1 / k$ and the standard uniform depth distribution on `(0, 1]` to every
aisle. -/
noncomputable def randomStoragePolicy (k : ℕ) (hk : 0 < k) : StoragePolicy (Fin k) where
  prob _ := 1 / (k : ℝ)
  locLaw _ := TauCeti.Probability.uniformMeasure 0 1
  prob_nonneg _ := by positivity
  sum_prob := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne')
  isProb_locLaw _ := inferInstance
  locLaw_Icc _ := uniformMeasure_zero_one_Icc

@[simp, grind =]
theorem randomStoragePolicy_prob (k : ℕ) (hk : 0 < k) (i : Fin k) :
    (randomStoragePolicy k hk).prob i = 1 / (k : ℝ) := by rfl

@[simp, grind =]
theorem randomStoragePolicy_locLaw (k : ℕ) (hk : 0 < k) (i : Fin k) :
    (randomStoragePolicy k hk).locLaw i = TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- On `[0, 1]`, the conditional pick-depth CDF of `randomStoragePolicy` satisfies
$F_i(x) = x$. -/
theorem randomStoragePolicy_locCDF_of_mem_Icc {k : ℕ} (hk : 0 < k) (i : Fin k) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    (randomStoragePolicy k hk).locCDF i x = x := by
  rw [StoragePolicy.locCDF_def, randomStoragePolicy_locLaw]
  exact cdf_uniformMeasure_zero_one_of_mem_Icc hx

/-- Under `randomStoragePolicy`, the per-aisle transform component `singleBlockAisleSubLST` takes
the same value for every aisle `i` and `j`. -/
theorem singleBlockAisleSubLST_randomStorage_congr {k : ℕ} (hk : 0 < k)
    (l w_a v lam : ℝ) (μP : Measure ℝ) (i j : Fin k) (s : ℝ) :
    singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP i s =
      singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP j s := by
  simp only [singleBlockAisleSubLST_def, randomStoragePolicy_prob, StoragePolicy.locCDF_def,
    randomStoragePolicy_locLaw]

end SingleBlockRandomPolicy

/-! ### Closed-form single-block LST under random storage -/

section SingleBlockRandomLST

/-- Closed-form rational-exponential expression for the per-aisle Laplace-Stieltjes transform
component $\psi_{T_i}(s)$ under single-block random storage away from the removable singularity
$\Phi_P(s)\lambda v = 2 l k s$. -/
noncomputable def randomAisleSubLSTFormula (k : ℕ) (l w_a v lam : ℝ)
    (μP : Measure ℝ) (s : ℝ) : ℝ :=
  Real.exp (-lam / k - 2 * w_a * s / v) *
    (1 + (laplaceStieltjes μP s * lam * v /
        (laplaceStieltjes μP s * lam * v - 2 * l * k * s)) *
      (Real.exp (lam / k * laplaceStieltjes μP s - 2 * l * s / v) - 1))

theorem randomAisleSubLSTFormula_def (k : ℕ) (l w_a v lam : ℝ) (μP : Measure ℝ) (s : ℝ) :
    randomAisleSubLSTFormula k l w_a v lam μP s =
      Real.exp (-lam / k - 2 * w_a * s / v) *
        (1 + (laplaceStieltjes μP s * lam * v /
            (laplaceStieltjes μP s * lam * v - 2 * l * k * s)) *
          (Real.exp (lam / k * laplaceStieltjes μP s - 2 * l * s / v) - 1)) := by rfl

/-- Closed-form evaluation of `singleBlockAisleSubLST` under `randomStoragePolicy` when
$\Phi_P(s)\lambda v \neq 2 l k s$. -/
theorem singleBlockAisleSubLST_randomStorage {k : ℕ} (hk : 0 < k)
    {l w_a v lam : ℝ} (hv : v ≠ 0) (μP : Measure ℝ) (i : Fin k) {s : ℝ}
    (h_denom : laplaceStieltjes μP s * lam * v ≠ 2 * l * k * s) :
    singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP i s =
      randomAisleSubLSTFormula k l w_a v lam μP s := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let c : ℝ := lam / k * laplaceStieltjes μP s - 2 * l * s / v
  have hc_eq : c = (laplaceStieltjes μP s * lam * v - 2 * l * k * s) / (k * v) := by
    dsimp [c]; field_simp [hk', hv]
  have hsub_ne : laplaceStieltjes μP s * lam * v - 2 * l * k * s ≠ 0 := sub_ne_zero.mpr h_denom
  have hc_ne : c ≠ 0 := by rw [hc_eq]; exact div_ne_zero hsub_ne (mul_ne_zero hk' hv)
  rw [singleBlockAisleSubLST_def, randomAisleSubLSTFormula_def, randomStoragePolicy_prob]
  have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (-(2 * l * s / v) * x +
        lam * (1 / (k : ℝ)) * laplaceStieltjes μP s * (randomStoragePolicy k hk).locCDF i x) =
      ∫ x in (0 : ℝ)..1, Real.exp (c * x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [randomStoragePolicy_locCDF_of_mem_Icc hk i hx]; congr 1; dsimp [c]; ring
  rw [hcongr, intervalIntegral_exp_mul_zero_one c, ite_eq_right hc_ne,
    show -lam * (1 / (k : ℝ)) - 2 * w_a * s / v = -lam / k - 2 * w_a * s / v by ring,
    show lam * (1 / (k : ℝ)) * laplaceStieltjes μP s - 2 * l * s / v = c by dsimp [c]; ring]
  congr 1; rw [hc_eq]; field_simp [hk', hv, hsub_ne]; ring

/-- Value of `singleBlockAisleSubLST` under `randomStoragePolicy` at the removable singularity
$\Phi_P(s)\lambda v = 2 l k s$. -/
theorem singleBlockAisleSubLST_randomStorage_of_eq {k : ℕ} (hk : 0 < k)
    {l w_a v lam : ℝ} (hv : v ≠ 0) (μP : Measure ℝ) (i : Fin k) {s : ℝ}
    (h_eq : laplaceStieltjes μP s * lam * v = 2 * l * k * s) :
    singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP i s =
      Real.exp (-lam / k - 2 * w_a * s / v) * (1 + 2 * l * s / v) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hc0 : lam * (1 / (k : ℝ)) * laplaceStieltjes μP s - 2 * l * s / v = 0 := by
    calc
      lam * (1 / (k : ℝ)) * laplaceStieltjes μP s - 2 * l * s / v
        = (laplaceStieltjes μP s * lam * v - 2 * l * k * s) / (k * v) := by field_simp [hk', hv]
      _ = 0 := by rw [h_eq, sub_self, zero_div]
  rw [singleBlockAisleSubLST_def, randomStoragePolicy_prob]
  have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (-(2 * l * s / v) * x +
        lam * (1 / (k : ℝ)) * laplaceStieltjes μP s * (randomStoragePolicy k hk).locCDF i x) =
      ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [randomStoragePolicy_locCDF_of_mem_Icc hk i hx,
        show -(2 * l * s / v) * x + lam * (1 / (k : ℝ)) * laplaceStieltjes μP s * x =
          (lam * (1 / (k : ℝ)) * laplaceStieltjes μP s - 2 * l * s / v) * x by ring,
        hc0, zero_mul, Real.exp_zero]
  rw [hcongr, intervalIntegral.integral_const, hc0, Real.exp_zero]
  simp only [sub_zero, smul_eq_mul, mul_one]; congr 1; congr 1; ring

section Process

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {μP : Measure ℝ}
  {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Finite-sum form of the total order picking time Laplace-Stieltjes transform in a single-block
warehouse under `randomStoragePolicy`. -/
theorem lst_singleBlockTotalTime_randomStorage_sum (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (randomStoragePolicy k hk) μP M aisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P s =
      Real.exp (-lam) +
        (Real.exp (2 * w_a * s / v) *
            singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s -
          Real.exp (-lam / k)) *
        Real.exp (-lam * (k - 1) / k) *
        ∑ j ∈ Finset.range k,
          (Real.exp (lam / k) *
            singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s) ^ j := by
  rw [lst_singleBlockTotalTime h hl hv hs]
  congr 1
  simp_rw [randomStoragePolicy_prob,
    fun m ↦ singleBlockAisleSubLST_randomStorage_congr hk l w_a v lam μP m ⟨0, hk⟩ s]
  exact sum_fin_uniform_geom hk lam (Real.exp (2 * w_a * s / v))
    (singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s)

/-- Rational-exponential Laplace-Stieltjes transform of `singleBlockTotalTime` under
`randomStoragePolicy` when $\exp(\lambda / k) \psi_{T_0}(s) \neq 1$. -/
theorem lst_singleBlockTotalTime_randomStorage (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (randomStoragePolicy k hk) μP M aisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (h_geom : Real.exp (lam / k) *
        singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s ≠ 1) :
    rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P s =
      Real.exp (-lam) *
        (1 + Real.exp (lam / k) *
          (Real.exp (2 * w_a * s / v) *
              singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s -
            Real.exp (-lam / k)) *
          ((1 - Real.exp lam *
              (singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s) ^ k) /
            (1 - Real.exp (lam / k) *
              singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s))) := by
  rw [lst_singleBlockTotalTime_randomStorage_sum hk h hl hv hs]
  exact uniform_geom_closed_form hk lam (Real.exp (2 * w_a * s / v))
    (singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s) h_geom

/-- Laplace-Stieltjes transform of `singleBlockTotalTime` under `randomStoragePolicy` at the
geometric-series removable singularity $\exp(\lambda / k) \psi_{T_0}(s) = 1$. -/
theorem lst_singleBlockTotalTime_randomStorage_of_eq (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (randomStoragePolicy k hk) μP M aisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (h_geom : Real.exp (lam / k) *
        singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s = 1) :
    rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P s =
      Real.exp (-lam) *
        (1 + (k : ℝ) * Real.exp (lam / k) *
          (Real.exp (2 * w_a * s / v) *
              singleBlockAisleSubLST l w_a v lam (randomStoragePolicy k hk) μP ⟨0, hk⟩ s -
            Real.exp (-lam / k))) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hexp : Real.exp (-lam * ((k : ℝ) - 1) / k) =
      Real.exp (-lam) * Real.exp (lam / k) := by
    rw [← Real.exp_add]; congr 1; field_simp [hk']; ring
  rw [lst_singleBlockTotalTime_randomStorage_sum hk h hl hv hs, h_geom, hexp]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

end Process

end SingleBlockRandomLST

/-! ### First moment, right-derivative of LST at `0`, and Section 3.3 Note counterexamples -/

section FirstMomentAndNoteErratum

private lemma hasDerivWithinAt_rvLST_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (hX0 : 0 ≤ᵐ[P] X) :
    HasDerivWithinAt (rvLST X P) (-∫ ω, X ω ∂P) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext s; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h0, hne⟩ ↦ lt_of_le_of_ne h0 (Ne.symm hne), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hset]
  let F : ℝ → Ω → ℝ := fun s ω ↦ (Real.exp (-s * X ω) - 1) / s
  have hslope_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (rvLST X P) 0 s = ∫ ω, F s ω ∂P := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [slope_def_field, sub_zero, rvLST_zero, rvLST_def]
    have hint_exp : Integrable (fun ω ↦ Real.exp (-s * X ω)) P :=
      integrable_exp_neg_mul_of_ae_nonneg hX.aemeasurable hX0 hs.le
    calc
      (∫ ω, Real.exp (-s * X ω) ∂P - 1) / s
        = (∫ ω, Real.exp (-s * X ω) ∂P - ∫ _ω, (1 : ℝ) ∂P) / s := by simp
      _ = (∫ ω, (Real.exp (-s * X ω) - 1) ∂P) / s := by
            rw [integral_sub hint_exp (integrable_const 1)]
      _ = ∫ ω, F s ω ∂P := by rw [← integral_div]
  refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
  rw [← integral_neg]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖X ω‖) ?_ ?_ hX.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact ((Real.measurable_exp.comp_aemeasurable (hX.aemeasurable.const_mul (-s))).sub_const
      1).div_const s |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [hX0] with ω (hω : 0 ≤ X ω)
    dsimp [F]
    have hupper : Real.exp (-s * X ω) - 1 ≤ 0 := by
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hω)]
    have hlower : -s * X ω ≤ Real.exp (-s * X ω) - 1 := by
      linarith [Real.add_one_le_exp (-s * X ω)]
    have hquot_nonpos : (Real.exp (-s * X ω) - 1) / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hupper hs.le
    have hquot_ge : -X ω ≤ (Real.exp (-s * X ω) - 1) / s := by rw [le_div_iff₀ hs]; linarith
    rw [abs_of_nonneg hω, abs_of_nonpos hquot_nonpos]; linarith
  · filter_upwards with ω
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * X ω)) (-X ω) 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s * X ω) (-X ω) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const (X ω)
      simpa using hd1.exp
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hs ↦ hs.ne'
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, F]

section GeneralPolicyDeriv

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy (Fin k)} {μP : Measure ℝ}
  {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Right-derivative of the total order picking time Laplace-Stieltjes transform at `s = 0`: for
any single-block storage policy `S` with integrable pick times, the right-derivative of
`rvLST (singleBlockTotalTime ...) P` on `[0, ∞)` at `0` equals $-\mathbb{E}[T]$. -/
theorem hasDerivWithinAt_lst_singleBlockTotalTime_zero
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 < v) (hμP : Integrable id μP) :
    HasDerivWithinAt (rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P)
      (-∫ ω, singleBlockTotalTime l w_a v M aisle depth pickTime ω ∂P) (Set.Ici 0) 0 := by
  have _ : IsProbabilityMeasure P := h.isProb
  exact hasDerivWithinAt_rvLST_zero_of_ae_nonneg
    (integrable_singleBlockTotalTime h hμP) (ae_singleBlockTotalTime_nonneg h hl hw hv.le)

/-- Right-derivative value `derivWithin` of `rvLST (singleBlockTotalTime ...) P` on `[0, ∞)` at
`0`. -/
theorem derivWithin_lst_singleBlockTotalTime_zero
    (h : IsOrderArrivalProcess lam S μP M aisle depth pickTime P)
    {l w_a v : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w_a) (hv : 0 < v) (hμP : Integrable id μP) :
    derivWithin (rvLST (singleBlockTotalTime l w_a v M aisle depth pickTime) P) (Set.Ici 0) 0 =
      -∫ ω, singleBlockTotalTime l w_a v M aisle depth pickTime ω ∂P :=
  (hasDerivWithinAt_lst_singleBlockTotalTime_zero h hl hw hv hμP).derivWithin
    (uniqueDiffWithinAt_Ici 0)

end GeneralPolicyDeriv

section RandomExpectation

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {μP : Measure ℝ}
  {M : Ω → ℕ} {aisle : ℕ → Ω → Fin k} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Repaired exact expected total order picking time $\mathbb{E}[T]$ in a single-block warehouse
under `randomStoragePolicy` for `0 < lam` and integrable single-item pick time `μP`:
$$\mathbb{E}[T]
  = \lambda \mathbb{E}[P] + \frac{2 l k}{v}
    - \frac{2 l k^2}{v \lambda}\bigl(1 - \exp(-\lambda / k)\bigr)
    + \frac{2 w_a}{v}\Bigl(k - \frac{1 - \exp(-\lambda)}{1 - \exp(-\lambda / k)}\Bigr).$$ -/
theorem expected_singleBlockTotalTime_randomStorage (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (randomStoragePolicy k hk) μP M aisle depth pickTime P)
    {l w_a v : ℝ} (hlam : 0 < lam) (hμP : Integrable id μP) :
    ∫ ω, singleBlockTotalTime l w_a v M aisle depth pickTime ω ∂P =
      lam * (∫ x, x ∂μP) +
        2 * l * k / v -
        (2 * l * (k : ℝ) ^ 2 / (v * lam)) * (1 - Real.exp (-lam / k)) +
        (2 * w_a / v) * (k - (1 - Real.exp (-lam)) / (1 - Real.exp (-lam / k))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk' : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hr_pos : 0 < lam / k := div_pos hlam hk_pos
  have hexp_lt : Real.exp (-lam / k) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr hr_pos)
  have hexp_ne : Real.exp (-lam / k) ≠ 1 := hexp_lt.ne
  rw [integral_singleBlockTotalTime h hμP]
  have hvert_i (i : Fin k) :
      ∫ x in (0 : ℝ)..1,
          (1 - Real.exp (-(lam * (randomStoragePolicy k hk).prob i) *
            (1 - (randomStoragePolicy k hk).locCDF i x))) =
        1 - (k : ℝ) / lam * (1 - Real.exp (-lam / k)) := by
    have hcongr : ∫ x in (0 : ℝ)..1,
          (1 - Real.exp (-(lam * (randomStoragePolicy k hk).prob i) *
            (1 - (randomStoragePolicy k hk).locCDF i x))) =
        ∫ x in (0 : ℝ)..1, (1 - Real.exp (-lam / k) * Real.exp ((lam / k) * x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [randomStoragePolicy_prob, randomStoragePolicy_locCDF_of_mem_Icc hk i hx, ← Real.exp_add]
      congr 2; ring
    have hint_rhs : IntervalIntegrable
        (fun x ↦ Real.exp (-lam / k) * Real.exp ((lam / k) * x)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint_rhs,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_mul_zero_one (lam / k), ite_eq_right hr_pos.ne']
    simp only [sub_zero, smul_eq_mul, mul_one]
    have hprod : Real.exp (-lam / k) * ((Real.exp (lam / k) - 1) / (lam / k)) =
        (1 - Real.exp (-lam / k)) / (lam / k) := by
      rw [← mul_div_assoc, mul_sub, ← Real.exp_add,
        show -lam / (k : ℝ) + lam / (k : ℝ) = 0 by ring, Real.exp_zero, mul_one]
    rw [hprod]; field_simp [hk', hlam_ne]
  have hvert_sum :
      (∑ i : Fin k, ∫ x in (0 : ℝ)..1,
        (1 - Real.exp (-(lam * (randomStoragePolicy k hk).prob i) *
          (1 - (randomStoragePolicy k hk).locCDF i x)))) =
        (k : ℝ) - (k : ℝ) ^ 2 / lam * (1 - Real.exp (-lam / k)) := by
    simp_rw [hvert_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hlam_ne]
  have hhoriz_sum :
      (∑ i : Fin k, (1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i,
          (randomStoragePolicy k hk).prob m))) =
        (k : ℝ) - (1 - Real.exp (-lam)) / (1 - Real.exp (-lam / k)) := by
    have hterm (i : Fin k) :
        1 - Real.exp (-lam * ∑ m ∈ Finset.Ioi i, (randomStoragePolicy k hk).prob m) =
          1 - (Real.exp (-lam / k)) ^ (k - 1 - (i : ℕ)) := by
      rw [Finset.sum_congr rfl fun m _ ↦ randomStoragePolicy_prob k hk m,
        Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (Real.exp (-lam / k)) ^ (k - 1 - j)),
      Finset.sum_range_reflect (fun j ↦ (Real.exp (-lam / k)) ^ j) k,
      geom_sum_eq hexp_ne, ← Real.exp_nat_mul]
    have hmul_k : (k : ℝ) * (-lam / k) = -lam := by field_simp [hk']
    have hden : Real.exp (-lam / k) - 1 = -(1 - Real.exp (-lam / k)) := by ring
    rw [hmul_k, hden, div_neg, ← neg_div, neg_sub]
  rw [hvert_sum, hhoriz_sum]
  have hvert_alg :
      (2 * l / v) * ((k : ℝ) - (k : ℝ) ^ 2 / lam * (1 - Real.exp (-lam / k))) =
        2 * l * k / v - (2 * l * (k : ℝ) ^ 2 / (v * lam)) * (1 - Real.exp (-lam / k)) := by
    rw [mul_sub, ← mul_assoc, div_mul_eq_mul_div, div_mul_div_comm]
  linarith [hvert_alg]

/-- Expression printed in the Section 3.3 Note for the expected picking time under single-block
random storage. -/
noncomputable def paperNoteExpectedTimeFormula (k : ℕ) (l w_a v lam : ℝ) : ℝ :=
  (2 * l * (k : ℝ) ^ 2 / (v * lam)) * (1 - Real.exp (-lam / k)) +
    (2 * w_a / v) * (k - (1 - Real.exp (-lam)) / (1 - Real.exp (-lam / k)))

theorem paperNoteExpectedTimeFormula_def (k : ℕ) (l w_a v lam : ℝ) :
    paperNoteExpectedTimeFormula k l w_a v lam =
      (2 * l * (k : ℝ) ^ 2 / (v * lam)) * (1 - Real.exp (-lam / k)) +
        (2 * w_a / v) * (k - (1 - Real.exp (-lam)) / (1 - Real.exp (-lam / k))) := by rfl

end RandomExpectation

end FirstMomentAndNoteErratum

/-! ### Exponential pick-time law and Section 4 Note counterexamples -/

section Section4NoteCounterexample

private lemma isProbabilityMeasure_expMeasure_one_fifth :
    IsProbabilityMeasure (expMeasure (1 / 5)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

private lemma expMeasure_Ici_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Set.Ici 0) = 1 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mp
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx ↦ hx.le)

private lemma expMeasure_one_fifth_Ici_zero : expMeasure (1 / 5) (Set.Ici 0) = 1 :=
  expMeasure_Ici_zero (by norm_num)

private lemma integral_expMeasure_one_fifth : ∫ x, x ∂(expMeasure (1 / 5)) = 5 := by
  rw [TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 1 / 5)]; norm_num

private lemma integrable_id_expMeasure_one_fifth : Integrable id (expMeasure (1 / 5)) := by
  change Integrable (fun x : ℝ ↦ x) (expMeasure (1 / 5))
  simpa only [pow_one] using
    TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 1 / 5) 1

/-- Laplace-Stieltjes transform of `expMeasure (1 / 5)` on `[0, ∞)`:
$\Phi_P(s) = 1 / (1 + 5 s)$. -/
theorem laplaceStieltjes_expMeasure_one_fifth {s : ℝ} (hs : 0 ≤ s) :
    laplaceStieltjes (expMeasure (1 / 5)) s = 1 / (1 + 5 * s) := by
  rw [laplaceStieltjes_eq_mgf,
    TauCeti.Probability.mgf_id_expMeasure (by norm_num : (0 : ℝ) < 1 / 5) (by linarith)]
  field_simp [show (1 : ℝ) / 5 - -s ≠ 0 by linarith, show (1 : ℝ) + 5 * s ≠ 0 by linarith]
  ring

private lemma exp_neg_two_thirds_le : Real.exp (-2 / 3 : ℝ) ≤ 9 / 17 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, zero_add] at hsum
  have h17 : (17 : ℝ) / 9 ≤ Real.exp (2 / 3) := by norm_num at hsum; exact hsum
  have hprod : Real.exp (-2 / 3 : ℝ) * Real.exp (2 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-2 / 3 : ℝ) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h17 hpos.le]

private lemma expected_ne_paperNoteFormula_of_integral_le (μP : Measure ℝ)
    [IsProbabilityMeasure μP] (hIci : μP (Set.Ici 0) = 1) (hint : Integrable id μP)
    (hmean : ∫ x, x ∂μP ≤ 5) :
    ∫ ω, singleBlockTotalTime 20 (5 / 2) (83 / 100)
        canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime ω
        ∂(canonicalOrderMeasure 10 (randomStoragePolicy 15 (by decide)) μP) ≠
      paperNoteExpectedTimeFormula 15 20 (5 / 2) (83 / 100) 10 := by
  let hk15 : 0 < 15 := by decide
  have hproc : IsOrderArrivalProcess 10 (randomStoragePolicy 15 hk15) μP
      canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime
      (canonicalOrderMeasure 10 (randomStoragePolicy 15 hk15) μP) :=
    isOrderArrivalProcess_canonical (by norm_num) _ _ hIci
  rw [expected_singleBlockTotalTime_randomStorage hk15 hproc (by norm_num) hint,
    paperNoteExpectedTimeFormula_def, show (-10 : ℝ) / (15 : ℕ) = -2 / 3 by norm_num]
  have hbound := exp_neg_two_thirds_le
  intro heq; norm_num at heq; linarith

/-- Counterexample on the Section 4 single-block benchmark ($k = 15$, $l = 20$, $w_a = 5 / 2$,
$v = 83 / 100$, $\lambda = 10$, $\mu_P = \mathrm{Exp}(1/5)$): the expected total order picking
time strictly disagrees with `paperNoteExpectedTimeFormula`. -/
theorem expected_singleBlockTotalTime_ne_paperNoteFormula_section4 :
    ∫ ω, singleBlockTotalTime 20 (5 / 2) (83 / 100)
        canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime ω
        ∂(canonicalOrderMeasure 10 (randomStoragePolicy 15 (by decide)) (expMeasure (1 / 5))) ≠
      paperNoteExpectedTimeFormula 15 20 (5 / 2) (83 / 100) 10 := by
  have _ := isProbabilityMeasure_expMeasure_one_fifth
  exact expected_ne_paperNoteFormula_of_integral_le (expMeasure (1 / 5))
    expMeasure_one_fifth_Ici_zero integrable_id_expMeasure_one_fifth
    (by rw [integral_expMeasure_one_fifth])

/-- Counterexample with deterministic zero pick times ($\mu_P = \delta_0$) under the Section 4
warehouse geometry ($k = 15$, $l = 20$, $w_a = 5 / 2$, $v = 83 / 100$, $\lambda = 10$): even when
$\mathbb{E}[P] = 0$, the expected total order picking time disagrees with
`paperNoteExpectedTimeFormula`. -/
theorem expected_singleBlockTotalTime_ne_paperNoteFormula_zeroPickTime :
    ∫ ω, singleBlockTotalTime 20 (5 / 2) (83 / 100)
        canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime ω
        ∂(canonicalOrderMeasure 10 (randomStoragePolicy 15 (by decide)) (Measure.dirac 0)) ≠
      paperNoteExpectedTimeFormula 15 20 (5 / 2) (83 / 100) 10 := by
  exact expected_ne_paperNoteFormula_of_integral_le (Measure.dirac 0) (by simp)
    (integrable_dirac (by simp)) (by simp)

end Section4NoteCounterexample

/-! ### 2-block random storage policy, repaired parameter scaling, and counterexamples -/

section TwoBlockRandomStorage

/-- 2-block random storage policy over `k` full aisles (`0 < k`), assigning equal selection
probability $p_{i,j} = 1 / (2k)$ and the standard uniform depth distribution on `(0, 1]` to every
sub-aisle `(i, j) : Fin k × Fin 2`. -/
noncomputable def twoBlockRandomStoragePolicy (k : ℕ) (hk : 0 < k) :
    StoragePolicy (Fin k × Fin 2) where
  prob _ := 1 / (2 * (k : ℝ))
  locLaw _ := TauCeti.Probability.uniformMeasure 0 1
  prob_nonneg _ := by positivity
  sum_prob := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (k : ℝ) * 2 = 2 * (k : ℝ) by ring]
    exact mul_one_div_cancel (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))
  isProb_locLaw _ := inferInstance
  locLaw_Icc _ := uniformMeasure_zero_one_Icc

@[simp, grind =]
theorem twoBlockRandomStoragePolicy_prob (k : ℕ) (hk : 0 < k) (z : Fin k × Fin 2) :
    (twoBlockRandomStoragePolicy k hk).prob z = 1 / (2 * (k : ℝ)) := by rfl

@[simp, grind =]
theorem twoBlockRandomStoragePolicy_locLaw (k : ℕ) (hk : 0 < k) (z : Fin k × Fin 2) :
    (twoBlockRandomStoragePolicy k hk).locLaw z = TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- On `[0, 1]`, the conditional pick-depth CDF of `twoBlockRandomStoragePolicy` satisfies
$F_{i,j}(x) = x$. -/
theorem twoBlockRandomStoragePolicy_locCDF_of_mem_Icc {k : ℕ} (hk : 0 < k)
    (z : Fin k × Fin 2) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (twoBlockRandomStoragePolicy k hk).locCDF z x = x := by
  rw [StoragePolicy.locCDF_def, twoBlockRandomStoragePolicy_locLaw]
  exact cdf_uniformMeasure_zero_one_of_mem_Icc hx

/-- Repaired parameter-substitution identity for 2-block random storage: each sub-aisle transform
`twoBlockSubAisleLST` equals `singleBlockAisleSubLST` with $k$ replaced by $2k$, $w_a$ replaced by
$w_a / 2$, and $l$ replaced by $l / 2$. -/
theorem twoBlockSubAisleLST_randomStorage_eq_singleBlock {k : ℕ} (hk : 0 < k)
    (l w_a v lam : ℝ) (μP : Measure ℝ) (i : Fin k) (j : Fin 2) (s : ℝ) :
    twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i j s =
      singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
        (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s := by
  simp_rw [twoBlockSubAisleLST_def, singleBlockAisleSubLST_def, twoBlockRandomStoragePolicy_prob,
    randomStoragePolicy_prob, StoragePolicy.locCDF_def, twoBlockRandomStoragePolicy_locLaw,
    randomStoragePolicy_locLaw, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : -lam * (1 / (2 * (k : ℝ))) - 2 * (w_a / 2) * s / v =
      -lam * (1 / (2 * (k : ℝ))) - w_a * s / v := by ring
  have h2 : lam * (1 / (2 * (k : ℝ))) * laplaceStieltjes μP s - 2 * (l / 2) * s / v =
      lam * (1 / (2 * (k : ℝ))) * laplaceStieltjes μP s - l * s / v := by ring
  have h3 : 2 * (l / 2) * s / v = l * s / v := by ring
  rw [h1, h2, h3]

/-- Consequently, in a 2-block warehouse under `twoBlockRandomStoragePolicy`, the full-aisle
transform product $\psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$ equals the square of the single-block
random storage aisle transform evaluated at $(2k, l / 2, w_a / 2)$. -/
theorem twoBlockRandomAisleLST_eq_sq {k : ℕ} (hk : 0 < k)
    (l w_a v lam : ℝ) (μP : Measure ℝ) (i : Fin k) (s : ℝ) :
    twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 0 s *
        twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 1 s =
      (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
        (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2 := by
  rw [twoBlockSubAisleLST_randomStorage_eq_singleBlock,
    twoBlockSubAisleLST_randomStorage_eq_singleBlock, sq]

section TwoBlockProcess

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {lam : ℝ} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → Fin k × Fin 2} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Finite-sum Laplace-Stieltjes transform of `twoBlockTotalTime` under
`twoBlockRandomStoragePolicy` in terms of the squared $(2k, l / 2, w_a / 2)$ single-block random
storage aisle factor. -/
theorem lst_twoBlockTotalTime_randomStorage_sum (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (twoBlockRandomStoragePolicy k hk)
      μP M subAisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s) :
    rvLST (twoBlockTotalTime l w_a v M subAisle depth pickTime) P s =
      Real.exp (-lam) +
        (Real.exp (2 * w_a * s / v) *
            (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
              (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2 -
          Real.exp (-lam / k)) *
        Real.exp (-lam * (k - 1) / k) *
        ∑ j ∈ Finset.range k,
          (Real.exp (lam / k) *
            (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
              (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2) ^ j := by
  rw [lst_twoBlockTotalTime h hl hv hs]
  congr 1
  have hp_pair (m : Fin k) :
      (twoBlockRandomStoragePolicy k hk).prob (m, 0) +
        (twoBlockRandomStoragePolicy k hk).prob (m, 1) = 1 / (k : ℝ) := by
    rw [twoBlockRandomStoragePolicy_prob, twoBlockRandomStoragePolicy_prob]; ring
  let Ψ := (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
    (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2
  have hterm (i : Fin k) :
      (Real.exp (2 * w_a * s / v) *
          twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 0 s *
          twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 1 s -
        Real.exp (-lam * ((twoBlockRandomStoragePolicy k hk).prob (i, 0) +
          (twoBlockRandomStoragePolicy k hk).prob (i, 1)))) *
        Real.exp (-lam * ∑ m ∈ Finset.Ioi i,
          ((twoBlockRandomStoragePolicy k hk).prob (m, 0) +
            (twoBlockRandomStoragePolicy k hk).prob (m, 1))) *
        ∏ m ∈ Finset.Iio i,
          (twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP m 0 s *
            twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP m 1 s) =
      Real.exp (-lam * ∑ _m ∈ Finset.Ioi i, (1 / (k : ℝ))) *
        (Real.exp (2 * w_a * s / v) * Ψ - Real.exp (-lam * (1 / (k : ℝ)))) *
        ∏ _m ∈ Finset.Iio i, Ψ := by
    simp_rw [hp_pair, mul_assoc (Real.exp (2 * w_a * s / v)),
      twoBlockRandomAisleLST_eq_sq hk l w_a v lam μP _ s]
    dsimp only [Ψ]; ring
  simp_rw [hterm]
  exact sum_fin_uniform_geom hk lam (Real.exp (2 * w_a * s / v)) Ψ

/-- Closed-form Laplace-Stieltjes transform of `twoBlockTotalTime` under
`twoBlockRandomStoragePolicy`, showing the single-block random-storage relation holds with the
squared $(2k, l / 2, w_a / 2)$ aisle transform away from $\exp(\lambda / k) \Psi(s) = 1$. -/
theorem lst_twoBlockTotalTime_randomStorage (hk : 0 < k)
    (h : IsOrderArrivalProcess lam (twoBlockRandomStoragePolicy k hk)
      μP M subAisle depth pickTime P)
    {l w_a v s : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (hs : 0 ≤ s)
    (h_geom : Real.exp (lam / k) *
        (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
          (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2 ≠ 1) :
    rvLST (twoBlockTotalTime l w_a v M subAisle depth pickTime) P s =
      Real.exp (-lam) *
        (1 + Real.exp (lam / k) *
          (Real.exp (2 * w_a * s / v) *
              (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
                (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2 -
            Real.exp (-lam / k)) *
          ((1 - Real.exp lam *
              ((singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
                (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2) ^ k) /
            (1 - Real.exp (lam / k) *
              (singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
                (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2))) := by
  rw [lst_twoBlockTotalTime_randomStorage_sum hk h hl hv hs]
  exact uniform_geom_closed_form hk lam (Real.exp (2 * w_a * s / v))
    ((singleBlockAisleSubLST (l / 2) (w_a / 2) v lam
      (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2) h_geom

end TwoBlockProcess

/-- Strict inequality refuting the unscaled-$l$ substitution in a 2-block warehouse under random
storage: for `0 < k`, `0 < l`, `0 < v`, `0 < lam`, `0 < s`, and any probability measure `μP`
supported on `[0, ∞)`, the square of the single-block transform with $(k, w_a) \mapsto (2k, w_a/2)$
but $l$ left unscaled is strictly smaller than $\psi_{T_{i,1}}(s)\psi_{T_{i,2}}(s)$. -/
theorem twoBlockRandomAisleLST_gt_unscaledLength {k : ℕ} (hk : 0 < k)
    {l w_a v lam s : ℝ} (hl : 0 < l) (hv : 0 < v) (hlam : 0 < lam) (hs : 0 < s)
    (μP : Measure ℝ) [IsProbabilityMeasure μP] (hP : μP (Set.Ici 0) = 1) (i : Fin k) :
    (singleBlockAisleSubLST l (w_a / 2) v lam
        (randomStoragePolicy (2 * k) (by omega)) μP ⟨0, by omega⟩ s) ^ 2 <
      twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 0 s *
        twoBlockSubAisleLST l w_a v lam (twoBlockRandomStoragePolicy k hk) μP i 1 s := by
  rw [twoBlockRandomAisleLST_eq_sq hk l w_a v lam μP i s]
  let hk2 : 0 < 2 * k := by omega
  let S' := randomStoragePolicy (2 * k) hk2
  let i₀ : Fin (2 * k) := ⟨0, hk2⟩
  let P' := canonicalOrderMeasure lam S' μP
  have hproc : IsOrderArrivalProcess lam S' μP canonicalOrderSize canonicalSubAisle
      canonicalDepth canonicalPickTime P' := isOrderArrivalProcess_canonical hlam.le S' μP hP
  let X (l' : ℝ) (ω : CanonicalOrderSpace (Fin (2 * k))) : ℝ :=
    subAislePickTimeSum canonicalOrderSize canonicalSubAisle canonicalPickTime i₀ ω +
      (2 * l' / v) * furthestPickLoc canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω +
      2 * (w_a / 2) / v
  have hX_meas (l' : ℝ) : AEMeasurable (X l') P' :=
    ((aemeasurable_subAislePickTimeSum hproc i₀).add
      ((aemeasurable_furthestPickLoc hproc i₀).const_mul (2 * l' / v))).add_const
      (2 * (w_a / 2) / v)
  have hf_int (l' : ℝ) (hl' : 0 ≤ l') : Integrable (fun ω ↦ Real.exp (-s * X l' ω)) P' := by
    refine Integrable.mono' (integrable_const (Real.exp (-s * (2 * (w_a / 2) / v))))
      (Real.measurable_exp.comp_aemeasurable ((hX_meas l').const_mul (-s))).aestronglyMeasurable ?_
    filter_upwards [ae_subAislePickTimeSum_nonneg hproc i₀] with ω hp0
    have hp0' : 0 ≤ subAislePickTimeSum canonicalOrderSize canonicalSubAisle canonicalPickTime
        i₀ ω := hp0
    have hd0 := mul_nonneg (div_nonneg (mul_nonneg zero_le_two hl') hv.le)
      (furthestPickLoc_nonneg canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]; dsimp [X]; nlinarith [hs.le]
  have hψ_eq (l' : ℝ) (hl' : 0 ≤ l') :
      singleBlockAisleSubLST l' (w_a / 2) v lam S' μP i₀ s = ∫ ω, Real.exp (-s * X l' ω) ∂P' := by
    rw [← rvLST_def]
    exact (rvLST_singleBlockFullAisleTime hproc i₀ hl' hv hs.le).symm
  have hψ_pos : 0 < singleBlockAisleSubLST l (w_a / 2) v lam S' μP i₀ s := by
    rw [hψ_eq l hl.le, integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (hf_int l hl.le),
      show Function.support (fun ω ↦ Real.exp (-s * X l ω)) = Set.univ by
        ext ω; simp [(Real.exp_pos _).ne'], measure_univ]
    exact zero_lt_one
  have hlv : 0 < l / v := div_pos hl hv
  have hdiff_nonneg : ∀ ω, 0 ≤ Real.exp (-s * X (l / 2) ω) - Real.exp (-s * X l ω) := fun ω ↦ by
    have hA0 := furthestPickLoc_nonneg canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω
    have hX_le : X (l / 2) ω ≤ X l ω := by
      dsimp [X]; rw [show 2 * (l / 2) / v = l / v by ring, show 2 * l / v = 2 * (l / v) by ring]
      nlinarith
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hψ_lt : singleBlockAisleSubLST l (w_a / 2) v lam S' μP i₀ s <
      singleBlockAisleSubLST (l / 2) (w_a / 2) v lam S' μP i₀ s := by
    rw [hψ_eq l hl.le, hψ_eq (l / 2) (half_pos hl).le, ← sub_pos,
      ← integral_sub (hf_int (l / 2) (half_pos hl).le) (hf_int l hl.le),
      integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hdiff_nonneg)
        ((hf_int (l / 2) (half_pos hl).le).sub (hf_int l hl.le))]
    let E : Set (CanonicalOrderSpace (Fin (2 * k))) :=
      {ω | 1 / 2 < furthestPickLoc canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω}
    have hsub : E ⊆ Function.support
        (fun ω ↦ Real.exp (-s * X (l / 2) ω) - Real.exp (-s * X l ω)) := fun ω hω ↦ by
      have hA_pos : 0 < furthestPickLoc canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω :=
        by dsimp [E] at hω; linarith
      have hX_lt : X (l / 2) ω < X l ω := by
        dsimp [X]; rw [show 2 * (l / 2) / v = l / v by ring, show 2 * l / v = 2 * (l / v) by ring]
        nlinarith
      exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [pos_iff_ne_zero]; intro hE0
    have hEc : Eᶜ =
        {ω | furthestPickLoc canonicalOrderSize canonicalSubAisle canonicalDepth i₀ ω ≤ 1 / 2} := by
      ext ω; simp [E]
    have h1 : (1 : ℝ≥0∞) ≤ P' Eᶜ + P' E := by
      simpa [Set.compl_union_self] using measure_union_le (μ := P') Eᶜ E
    have hprob1 : P' Eᶜ = 1 := le_antisymm MeasureTheory.prob_le_one (by simpa [hE0] using h1)
    have hreal1 : P'.real Eᶜ = 1 := by simp [measureReal_def, hprob1]
    rw [hEc, prob_furthestPickLoc_le hproc i₀ (1 / 2) (by norm_num)] at hreal1
    have hcdf : S'.locCDF i₀ (1 / 2) = 1 / 2 :=
      randomStoragePolicy_locCDF_of_mem_Icc hk2 i₀ ⟨by norm_num, by norm_num⟩
    have hp_pos : 0 < S'.prob i₀ := by rw [randomStoragePolicy_prob]; positivity
    have hexp_lt1 : Real.exp (-(lam * S'.prob i₀) * (1 - S'.locCDF i₀ (1 / 2))) < 1 := by
      rw [hcdf, Real.exp_lt_one_iff]; nlinarith
    linarith
  exact pow_lt_pow_left₀ hψ_lt hψ_pos.le (by decide)

/-- Specialization of `twoBlockRandomAisleLST_gt_unscaledLength` to the Section 4 benchmark
parameters ($k = 15$, $l = 20$, $w_a = 5 / 2$, $v = 83 / 100$, $\lambda = 10$,
$\mu_P = \mathrm{Exp}(1/5)$, $s = 1$). -/
theorem twoBlockRandomAisleLST_ne_unscaledLength_section4 (i : Fin 15) :
    twoBlockSubAisleLST 20 (5 / 2) (83 / 100) 10 (twoBlockRandomStoragePolicy 15 (by decide))
        (expMeasure (1 / 5)) i 0 1 *
      twoBlockSubAisleLST 20 (5 / 2) (83 / 100) 10 (twoBlockRandomStoragePolicy 15 (by decide))
        (expMeasure (1 / 5)) i 1 1 ≠
      (singleBlockAisleSubLST 20 ((5 / 2) / 2) (83 / 100) 10
        (randomStoragePolicy 30 (by decide)) (expMeasure (1 / 5)) ⟨0, by decide⟩ 1) ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure (1 / 5)) := isProbabilityMeasure_expMeasure_one_fifth
  exact ne_of_gt (twoBlockRandomAisleLST_gt_unscaledLength (k := 15) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (expMeasure (1 / 5))
    expMeasure_one_fifth_Ici_zero i)

end TwoBlockRandomStorage

end Papers.arxiv_2207_12695
