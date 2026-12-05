module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Madrid, Barry Simon, Daniel R. Wells,
   "Comparison of Ising Models Under Change of Apriori Measure", arXiv:2201.10128 (v1),
   https://arxiv.org/abs/2201.10128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2201_10128.Majorization
public import Papers.arxiv_2201_10128.TransitionBounds

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin-S Apriori Measures and Critical Temperature Bounds

Formalization of Section 5 and Theorem 3A.2 of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`):

- Unnormalized spin-$S$ measure $\mu_S$ on $\{-S, \dots, S\}$ and normalized measure
  $\tilde{\mu}_S$ on $[-1, 1]$ (`spinVal`, `spinMeasure`, `normSpinMeasure`), their symmetry,
  support, specializations at $S = 1/2$ and $S = 1$, and upper threshold $T_+(\tilde{\mu}_S) = 1$.
- $(2S+1)$-dimensional spin-$S$ matrices $\sigma_x, \sigma_y, \sigma_z$ (`spinMatX`, `spinMatY`,
  `spinMatZ`), the Casimir identity $\sigma_x^2 + \sigma_y^2 + \sigma_z^2 = S(S+1) I$ (`(5.3)`),
  normalized trace $\frac{1}{2S+1}\mathrm{Tr}(\sigma_z^2) = \frac{S(S+1)}{3}$ (`(5.4)`), and
  second moments $\langle x^2 \rangle_{\mu_S} = \frac{S(S+1)}{3}$ and
  $\langle x^2 \rangle_{\tilde{\mu}_S} = \frac{1}{3}\frac{S+1}{S}$
  (Theorem `T5.1`, `(5.1)`–`(5.2)`).
- Odd-moment positivity $\sum_{j=-S}^{S} (3 j^2 - S(S+1))^{2m+1} \ge 0$ for all $S \ne 1$ and
  sign reversal at $S = 1$ (Theorem `T5.2`, `(5.6)`, Appendix `(A.27)`–`(A.30)`).
- Canonicity of $T_-(\tilde{\mu}_S)$ for $S \ne 1$ (Corollary `C5.3`), critical temperature bounds
  $T_c(S) \ge (\frac{1}{3} + \frac{1}{3S}) T_c(1/2)$ for $S \ne 1$ and
  $T_c(1) \ge \frac{1}{2} T_c(1/2)$ (Corollary `C5.4`, `(5.5)`, `(5.7)`), and Griffiths' bounds
  $\frac{1}{4} T_c(1/2) \le T_c(S) \le T_c(1/2)$ with its half-odd-integer sharpening
  (Theorem `T3A.2`, `(3A.9)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_10128

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

/-! ### Spin-S Apriori Measures -/

section SpinMeasures

/-- The `r`-th unnormalized spin-$S$ eigenvalue `r - S` for `S = twoS / 2`. -/
def spinVal (twoS r : ℕ) : ℝ :=
  (r : ℝ) - (twoS : ℝ) / 2

/-- Definitional unfolding of `spinVal`. -/
theorem spinVal_def (twoS r : ℕ) : spinVal twoS r = (r : ℝ) - (twoS : ℝ) / 2 := rfl

/-- The lowest spin value (`r = 0`) equals `-S`. -/
@[simp]
theorem spinVal_zero (twoS : ℕ) : spinVal twoS 0 = -((twoS : ℝ) / 2) := by simp [spinVal]

/-- The highest spin value (`r = twoS`) equals `S`. -/
@[simp]
theorem spinVal_self (twoS : ℕ) : spinVal twoS twoS = (twoS : ℝ) / 2 := by simp [spinVal]; ring

/-- Reflection symmetry `spinVal twoS (twoS - r) = -spinVal twoS r` for `r ≤ twoS`. -/
theorem spinVal_sub {twoS r : ℕ} (hr : r ≤ twoS) :
    spinVal twoS (twoS - r) = -spinVal twoS r := by
  simp only [spinVal, Nat.cast_sub hr]; ring

/-- Every spin eigenvalue for `r ≤ twoS` has absolute value at most `S = twoS / 2`. -/
theorem abs_spinVal_le {twoS r : ℕ} (hr : r ≤ twoS) :
    |spinVal twoS r| ≤ (twoS : ℝ) / 2 := by
  have hr' : (r : ℝ) ≤ (twoS : ℝ) := Nat.cast_le.mpr hr
  rw [spinVal, abs_le]; constructor <;> linarith

/-- Unnormalized spin-$S$ apriori probability measure $\mu_S$ supported uniformly on the `2S + 1`
values `-S, -S + 1, ..., S`. -/
def spinMeasure (twoS : ℕ) : Measure ℝ :=
  ((twoS : ℝ≥0∞) + 1)⁻¹ • ∑ r ∈ Finset.range (twoS + 1), Measure.dirac (spinVal twoS r)

/-- Definitional unfolding of `spinMeasure`. -/
theorem spinMeasure_def (twoS : ℕ) :
    spinMeasure twoS =
      ((twoS : ℝ≥0∞) + 1)⁻¹ • ∑ r ∈ Finset.range (twoS + 1), Measure.dirac (spinVal twoS r) :=
  rfl

private lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι) (a : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ r ∈ s, Measure.dirac (a r)) = ∑ r ∈ s, f (a r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable f (Measure.dirac (a i)) := integrable_dirac (by simp)
    have h2 : Integrable f (∑ r ∈ s, Measure.dirac (a r)) := by
      clear hi ih; induction s using Finset.induction_on with
      | empty => exact integrable_zero_measure
      | @insert j t hj iht =>
        rw [Finset.sum_insert hj]; exact (integrable_dirac (by simp)).add_measure iht
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure h1 h2, integral_dirac, ih]

/-- Expectation of any real-valued function under `spinMeasure twoS`. -/
@[simp]
theorem integral_spinMeasure (twoS : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(spinMeasure twoS) =
      ((twoS : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (twoS + 1), f (spinVal twoS r) := by
  rw [spinMeasure_def, integral_smul_measure, integral_finset_sum_dirac]
  have hcast : (((twoS : ℝ≥0∞) + 1)⁻¹).toReal = ((twoS : ℝ) + 1)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top twoS) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [hcast, smul_eq_mul]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ r ∈ s, μ r) A = ∑ r ∈ s, μ r A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- `spinMeasure twoS` is a probability measure for every `twoS : ℕ`. -/
instance isProbabilityMeasure_spinMeasure (twoS : ℕ) :
    IsProbabilityMeasure (spinMeasure twoS) := by
  refine ⟨?_⟩
  rw [spinMeasure_def, smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  have hne0 : (twoS : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have hnetop : (twoS : ℝ≥0∞) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top twoS, ENNReal.one_ne_top⟩
  rw [Nat.cast_add, Nat.cast_one, ENNReal.inv_mul_cancel hne0 hnetop]

/-- `spinMeasure twoS` is an even measure on `ℝ`. -/
theorem isEvenMeasure_spinMeasure (twoS : ℕ) : IsEvenMeasure (spinMeasure twoS) := by
  have hmap_sum : ∀ s : Finset ℕ,
      Measure.map Neg.neg (∑ r ∈ s, Measure.dirac (spinVal twoS r)) =
        ∑ r ∈ s, Measure.dirac (-spinVal twoS r) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Measure.map_add _ _ (by fun_prop), ih, Measure.map_dirac' measurable_neg]
  rw [isEvenMeasure_def, spinMeasure_def, Measure.map_smul _ measurable_neg.aemeasurable,
    hmap_sum]
  congr 1
  exact Finset.sum_bij (fun r _ ↦ twoS - r)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_range] at hr₁ hr₂; omega)
    (fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      exact ⟨twoS - k, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr; rw [spinVal_sub (by omega)])

/-- `spinMeasure twoS` is supported on `[-S, S]`. -/
theorem spinMeasure_support_subset (twoS : ℕ) :
    spinMeasure twoS (Set.Icc (-((twoS : ℝ) / 2)) ((twoS : ℝ) / 2))ᶜ = 0 := by
  rw [spinMeasure_def, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  have hzero : ∑ r ∈ Finset.range (twoS + 1),
      Measure.dirac (spinVal twoS r) (Set.Icc (-((twoS : ℝ) / 2)) ((twoS : ℝ) / 2))ᶜ = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      have hmem : spinVal twoS r ∈ Set.Icc (-((twoS : ℝ) / 2)) ((twoS : ℝ) / 2) :=
        abs_le.mp (abs_spinVal_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      simp [hmem]
  rw [hzero, mul_zero]

/-- Normalized spin-$S$ apriori probability measure $\tilde{\mu}_S = \mu_S^{(1/S)}$ taking `2S + 1`
equally spaced values in `[-1, 1]`. -/
def normSpinMeasure (twoS : ℕ) : Measure ℝ :=
  scaleMeasure (spinMeasure twoS) (2 / (twoS : ℝ))

/-- Definitional unfolding of `normSpinMeasure`. -/
theorem normSpinMeasure_def (twoS : ℕ) :
    normSpinMeasure twoS = scaleMeasure (spinMeasure twoS) (2 / (twoS : ℝ)) := rfl

/-- `normSpinMeasure twoS` is a probability measure for every `twoS : ℕ`. -/
instance isProbabilityMeasure_normSpinMeasure (twoS : ℕ) :
    IsProbabilityMeasure (normSpinMeasure twoS) :=
  isProbabilityMeasure_scaleMeasure (spinMeasure twoS) (2 / (twoS : ℝ))

/-- `normSpinMeasure twoS` is an even measure on `ℝ`. -/
theorem isEvenMeasure_normSpinMeasure (twoS : ℕ) : IsEvenMeasure (normSpinMeasure twoS) :=
  isEvenMeasure_scaleMeasure (isEvenMeasure_spinMeasure twoS) (2 / (twoS : ℝ))

/-- Representation of `normSpinMeasure twoS` as a normalized sum of Dirac masses. -/
theorem normSpinMeasure_eq_sum (twoS : ℕ) :
    normSpinMeasure twoS =
      ((twoS : ℝ≥0∞) + 1)⁻¹ •
        ∑ r ∈ Finset.range (twoS + 1), Measure.dirac ((2 / (twoS : ℝ)) * spinVal twoS r) := by
  have hmap_sum : ∀ s : Finset ℕ,
      Measure.map (fun x : ℝ ↦ (2 / (twoS : ℝ)) * x) (∑ r ∈ s, Measure.dirac (spinVal twoS r)) =
        ∑ r ∈ s, Measure.dirac ((2 / (twoS : ℝ)) * spinVal twoS r) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Measure.map_add _ _ (by fun_prop), ih, Measure.map_dirac' (measurable_const_mul _)]
  rw [normSpinMeasure_def, scaleMeasure_def, spinMeasure_def,
    Measure.map_smul _ (measurable_const_mul _).aemeasurable, hmap_sum]

/-- Expectation of any real-valued function under `normSpinMeasure twoS`. -/
@[simp]
theorem integral_normSpinMeasure (twoS : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(normSpinMeasure twoS) =
      ((twoS : ℝ) + 1)⁻¹ *
        ∑ r ∈ Finset.range (twoS + 1), f ((2 / (twoS : ℝ)) * spinVal twoS r) := by
  rw [normSpinMeasure_eq_sum, integral_smul_measure, integral_finset_sum_dirac]
  have hcast : (((twoS : ℝ≥0∞) + 1)⁻¹).toReal = ((twoS : ℝ) + 1)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top twoS) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [hcast, smul_eq_mul]

/-- For `1 ≤ twoS`, `normSpinMeasure twoS` is supported on `[-1, 1]`. -/
theorem normSpinMeasure_support_subset {twoS : ℕ} (hS : 1 ≤ twoS) :
    normSpinMeasure twoS (Set.Icc (-1) 1)ᶜ = 0 := by
  have hne : (twoS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscaled : (2 / (twoS : ℝ)) * ((twoS : ℝ) / 2) = 1 := by field_simp [hne]
  have hsub := scaleMeasure_support_subset (by positivity : (0 : ℝ) ≤ 2 / (twoS : ℝ))
    (spinMeasure_support_subset twoS)
  rwa [hscaled] at hsub

private lemma normSpinMeasure_pos_of_one_mem {twoS : ℕ} (hS : 1 ≤ twoS) {U : Set ℝ}
    (h1U : (1 : ℝ) ∈ U) : 0 < normSpinMeasure twoS U := by
  have hne : (twoS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normSpinMeasure_eq_sum, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  have hterm : Measure.dirac ((2 / (twoS : ℝ)) * spinVal twoS twoS) U ≤
      ∑ r ∈ Finset.range (twoS + 1), Measure.dirac ((2 / (twoS : ℝ)) * spinVal twoS r) U :=
    Finset.single_le_sum
      (f := fun r : ℕ ↦ Measure.dirac ((2 / (twoS : ℝ)) * spinVal twoS r) U)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_self twoS))
  have hval : (2 / (twoS : ℝ)) * spinVal twoS twoS = 1 := by rw [spinVal_self]; field_simp [hne]
  rw [hval, Measure.dirac_apply_of_mem h1U] at hterm
  have hinv_pos : (0 : ℝ≥0∞) < ((twoS : ℝ≥0∞) + 1)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top twoS, ENNReal.one_ne_top⟩)
  exact ENNReal.mul_pos hinv_pos.ne' (lt_of_lt_of_le zero_lt_one hterm).ne'

/-- For `1 ≤ twoS`, `normSpinMeasure twoS` is not a point mass at `0`. -/
theorem normSpinMeasure_ne_dirac_zero {twoS : ℕ} (hS : 1 ≤ twoS) :
    normSpinMeasure twoS ≠ Measure.dirac 0 := by
  intro heq
  have h1 := congr_arg (fun m : Measure ℝ ↦ m {1}) heq
  rw [Measure.dirac_apply' (0 : ℝ) (MeasurableSet.singleton (1 : ℝ)),
    Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({1} : Set ℝ))] at h1
  have hpos := normSpinMeasure_pos_of_one_mem hS (Set.mem_singleton (1 : ℝ))
  rw [h1] at hpos; exact lt_irrefl 0 hpos

/-- For `S = 1/2` (`twoS = 1`), `normSpinMeasure 1` equals the symmetric Bernoulli measure `b_1`. -/
theorem normSpinMeasure_one : normSpinMeasure 1 = bernoulliMeasure 1 := by
  rw [normSpinMeasure_eq_sum, bernoulliMeasure_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (2 / ((1 : ℕ) : ℝ)) * spinVal 1 0 = -1 := by simp [spinVal]
  have h1 : (2 / ((1 : ℕ) : ℝ)) * spinVal 1 1 = 1 := by simp [spinVal]; norm_num
  have hw : (((1 : ℕ) : ℝ≥0∞) + 1)⁻¹ = (1 / 2 : ℝ≥0∞) := by norm_num [one_div]
  rw [h0, h1, hw, smul_add, add_comm]

/-- For `S = 1` (`twoS = 2`), `normSpinMeasure 2` equals `threePointMeasure (2 / 3)`. -/
theorem normSpinMeasure_two : normSpinMeasure 2 = threePointMeasure (2 / 3) := by
  have htp : threePointMeasure (2 / 3) =
      ENNReal.ofReal ((2 / 3 : ℝ) / 2) • Measure.dirac 1 +
        ENNReal.ofReal ((2 / 3 : ℝ) / 2) • Measure.dirac (-1) +
        ENNReal.ofReal (1 - (2 / 3 : ℝ)) • Measure.dirac 0 := rfl
  rw [normSpinMeasure_eq_sum, htp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (2 / ((2 : ℕ) : ℝ)) * spinVal 2 0 = -1 := by simp [spinVal]
  have h1 : (2 / ((2 : ℕ) : ℝ)) * spinVal 2 1 = 0 := by simp [spinVal]
  have h2 : (2 / ((2 : ℕ) : ℝ)) * spinVal 2 2 = 1 := by simp [spinVal]; ring
  have hw : (((2 : ℕ) : ℝ≥0∞) + 1)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by norm_num
  have hof1 : ENNReal.ofReal ((2 / 3 : ℝ) / 2) = (3 : ℝ≥0∞)⁻¹ := by
    rw [show (2 / 3 : ℝ) / 2 = (3 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]
  have hof2 : ENNReal.ofReal (1 - (2 / 3 : ℝ)) = (3 : ℝ≥0∞)⁻¹ := by
    rw [show 1 - (2 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]
  rw [h0, h1, h2, hw, hof1, hof2, smul_add, smul_add]; ac_rfl

/-- Upper Wells threshold of `normSpinMeasure twoS` is `1` for every `1 ≤ twoS`. -/
theorem wellsUpperThreshold_normSpinMeasure {twoS : ℕ} (hS : 1 ≤ twoS) :
    wellsUpperThreshold (normSpinMeasure twoS) = 1 := by
  have hsupp_sub : (normSpinMeasure twoS).support ⊆ Set.Icc (-1) 1 :=
    (normSpinMeasure twoS).support_subset_of_isClosed isClosed_Icc
      (normSpinMeasure_support_subset hS)
  have h1_supp : (1 : ℝ) ∈ (normSpinMeasure twoS).support := by
    by_contra hnot
    obtain ⟨U, hU, hUsub⟩ := Filter.eventually_smallSets.mp (Measure.notMem_support_iff.mp hnot)
    have hpos := normSpinMeasure_pos_of_one_mem hS (mem_of_mem_nhds hU)
    rw [hUsub U Set.Subset.rfl] at hpos; exact lt_irrefl 0 hpos
  exact le_antisymm (csSup_le ⟨1, h1_supp⟩ fun x hx ↦ (hsupp_sub hx).2)
    (le_csSup ⟨1, fun x hx ↦ (hsupp_sub hx).2⟩ h1_supp)

end SpinMeasures

/-! ### Spin-S Matrices, Casimir Identity, and Theorem 5.1 -/

section SpinMatricesAndSecondMoment

/-- Raising matrix $\sigma_+$ of the `(twoS + 1)`-dimensional spin-$S$ representation. -/
def spinMatPlus (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ := fun i j ↦
  if i.val = j.val + 1 then ((Real.sqrt (((j.val + 1) * (twoS - j.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- Lowering matrix $\sigma_-$ of the `(twoS + 1)`-dimensional spin-$S$ representation. -/
def spinMatMinus (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ := fun i j ↦
  if j.val = i.val + 1 then ((Real.sqrt (((i.val + 1) * (twoS - i.val) : ℕ) : ℝ) : ℝ) : ℂ) else 0

/-- Spin-$x$ matrix $\sigma_x = \frac{1}{2}(\sigma_+ + \sigma_-)$. -/
def spinMatX (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  ((1 / 2 : ℂ)) • (spinMatPlus twoS + spinMatMinus twoS)

/-- Spin-$y$ matrix $\sigma_y = -\frac{i}{2}(\sigma_+ - \sigma_-)$. -/
def spinMatY (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  ((-Complex.I / 2 : ℂ)) • (spinMatPlus twoS - spinMatMinus twoS)

/-- Spin-$z$ matrix $\sigma_z = \mathrm{diag}(-S, -S + 1, \dots, S)$. -/
def spinMatZ (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (twoS + 1) ↦ ((spinVal twoS i.val : ℝ) : ℂ)

/-- Entry formula for `spinMatZ`. -/
@[simp]
theorem spinMatZ_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    spinMatZ twoS i j = if i = j then ((spinVal twoS i.val : ℝ) : ℂ) else 0 := by
  simp [spinMatZ, Matrix.diagonal_apply]

private lemma spinMatPlus_mul_spinMatMinus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (spinMatPlus twoS * spinMatMinus twoS) i j =
      if i = j then (i.val : ℂ) * ((twoS : ℂ) + 1 - (i.val : ℂ)) else 0 := by
  rw [Matrix.mul_apply]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [spinMatPlus, spinMatMinus, hi0]
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (twoS + 1))]
      · have heq1 : i.val = (i.val - 1) + 1 := by omega
        have heq2 : twoS - (i.val - 1) = twoS + 1 - i.val := by omega
        have h1 : spinMatPlus twoS i ⟨i.val - 1, by omega⟩ =
            ((Real.sqrt ((i.val * (twoS + 1 - i.val) : ℕ) : ℝ) : ℝ) : ℂ) := by
          dsimp only [spinMatPlus]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1)), ← heq1, heq2]
        have h2 : spinMatMinus twoS ⟨i.val - 1, by omega⟩ i =
            ((Real.sqrt ((i.val * (twoS + 1 - i.val) : ℕ) : ℝ) : ℝ) : ℂ) := by
          dsimp only [spinMatMinus]
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1)), ← heq1, heq2]
        rw [h1, h2, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.cast_mul,
          Nat.cast_sub (by omega : i.val ≤ twoS + 1)]
        push_cast; ring
      · intro k _ hk_ne
        have hk_val : k.val ≠ i.val - 1 := fun h ↦ hk_ne (Fin.ext h)
        by_cases h1 : i.val = k.val + 1
        · omega
        · simp [spinMatPlus, h1]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : i.val = k.val + 1
    · have h2 : j.val ≠ k.val + 1 := fun h ↦ hij (Fin.ext (by omega)); simp [spinMatMinus, h2]
    · simp [spinMatPlus, h1]

private lemma spinMatMinus_mul_spinMatPlus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (spinMatMinus twoS * spinMatPlus twoS) i j =
      if i = j then ((i.val : ℂ) + 1) * ((twoS : ℂ) - (i.val : ℂ)) else 0 := by
  rw [Matrix.mul_apply]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    by_cases hilt : i.val < twoS
    · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (twoS + 1))]
      · have h1 : spinMatMinus twoS i ⟨i.val + 1, by omega⟩ =
            ((Real.sqrt (((i.val + 1) * (twoS - i.val) : ℕ) : ℝ) : ℝ) : ℂ) := by
          dsimp only [spinMatMinus]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        have h2 : spinMatPlus twoS ⟨i.val + 1, by omega⟩ i =
            ((Real.sqrt (((i.val + 1) * (twoS - i.val) : ℕ) : ℝ) : ℝ) : ℂ) := by
          dsimp only [spinMatPlus]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        rw [h1, h2, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.cast_mul,
          Nat.cast_sub (by omega : i.val ≤ twoS)]
        push_cast; ring
      · intro k _ hk_ne
        have hk_val : k.val ≠ i.val + 1 := fun h ↦ hk_ne (Fin.ext h); simp [spinMatMinus, hk_val]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · have hieq : i.val = twoS := by omega
      simp [spinMatMinus, hieq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : k.val = i.val + 1
    · have h2 : k.val ≠ j.val + 1 := fun h ↦ hij (Fin.ext (by omega)); simp [spinMatPlus, h2]
    · simp [spinMatMinus, h1]

private lemma spinMatX_sq_eq (twoS : ℕ) :
    spinMatX twoS ^ 2 =
      ((1 / 4 : ℂ)) • (spinMatPlus twoS ^ 2 + spinMatPlus twoS * spinMatMinus twoS +
        spinMatMinus twoS * spinMatPlus twoS + spinMatMinus twoS ^ 2) := by
  ext i j; simp only [sq, spinMatX, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_mul,
    Matrix.mul_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_add]; ring

private lemma spinMatY_sq_eq (twoS : ℕ) :
    spinMatY twoS ^ 2 =
      (-(1 / 4 : ℂ)) • (spinMatPlus twoS ^ 2 - spinMatPlus twoS * spinMatMinus twoS -
        spinMatMinus twoS * spinMatPlus twoS + spinMatMinus twoS ^ 2) := by
  have hI : (-Complex.I / 2 : ℂ) * (-Complex.I / 2 : ℂ) = -(1 / 4 : ℂ) := by
    calc (-Complex.I / 2 : ℂ) * (-Complex.I / 2 : ℂ) = (Complex.I * Complex.I) / 4 := by ring
      _ = (-1 : ℂ) / 4 := by rw [Complex.I_mul_I]
      _ = -(1 / 4 : ℂ) := by ring
  rw [sq, spinMatY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI]
  ext i j; simp only [sq, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub]; ring

private lemma spinMatX_sq_add_spinMatY_sq_eq (twoS : ℕ) :
    spinMatX twoS ^ 2 + spinMatY twoS ^ 2 =
      ((1 / 2 : ℂ)) • (spinMatPlus twoS * spinMatMinus twoS +
        spinMatMinus twoS * spinMatPlus twoS) := by
  rw [spinMatX_sq_eq, spinMatY_sq_eq]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Casimir identity $\sigma_x^2 + \sigma_y^2 + \sigma_z^2 = S(S + 1) I$ for the
`(twoS + 1)`-dimensional spin-$S$ representation (`S = twoS / 2`). -/
theorem spinMatX_sq_add_spinMatY_sq_add_spinMatZ_sq (twoS : ℕ) :
    spinMatX twoS ^ 2 + spinMatY twoS ^ 2 + spinMatZ twoS ^ 2 =
      (((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)) •
        (1 : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) := by
  rw [spinMatX_sq_add_spinMatY_sq_eq, sq (spinMatZ twoS), spinMatZ, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    spinMatPlus_mul_spinMatMinus_apply, spinMatMinus_mul_spinMatPlus_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    simp only [spinVal, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  · simp

private lemma trace_spinMatPlus_sq_zero (twoS : ℕ) : Matrix.trace (spinMatPlus twoS ^ 2) = 0 := by
  rw [sq, Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : i.val = k.val + 1
  · have h2 : k.val ≠ i.val + 1 := by omega
    simp [spinMatPlus, h2]
  · simp [spinMatPlus, h1]

private lemma trace_spinMatMinus_sq_zero (twoS : ℕ) : Matrix.trace (spinMatMinus twoS ^ 2) = 0 := by
  rw [sq, Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : k.val = i.val + 1
  · have h2 : i.val ≠ k.val + 1 := by omega
    simp [spinMatMinus, h2]
  · simp [spinMatMinus, h1]

private lemma trace_spinMatX_sq_eq_trace_spinMatY_sq (twoS : ℕ) :
    Matrix.trace (spinMatX twoS ^ 2) = Matrix.trace (spinMatY twoS ^ 2) := by
  rw [spinMatX_sq_eq, spinMatY_sq_eq, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_spinMatPlus_sq_zero, trace_spinMatMinus_sq_zero]
  simp only [smul_eq_mul]; ring

private lemma trace_spinMatX_sq_eq_trace_spinMatZ_sq (twoS : ℕ) :
    Matrix.trace (spinMatX twoS ^ 2) = Matrix.trace (spinMatZ twoS ^ 2) := by
  rw [spinMatX_sq_eq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_spinMatPlus_sq_zero, trace_spinMatMinus_sq_zero, zero_add, add_zero, smul_eq_mul]
  let h : ℕ → ℂ := fun r ↦
    (1 / 2 : ℂ) * (r : ℂ) * ((r : ℂ) - 1) * ((twoS : ℂ) + 1 - (r : ℂ)) +
      (((twoS : ℂ) - 1) / 4) * (r : ℂ) * ((r : ℂ) - 1 - (twoS : ℂ))
  have hdiff : (1 / 4 : ℂ) * (Matrix.trace (spinMatPlus twoS * spinMatMinus twoS) +
      Matrix.trace (spinMatMinus twoS * spinMatPlus twoS)) -
      Matrix.trace (spinMatZ twoS ^ 2) = ∑ r ∈ Finset.range (twoS + 1), (h (r + 1) - h r) := by
    have hsum_eq : (1 / 4 : ℂ) * (Matrix.trace (spinMatPlus twoS * spinMatMinus twoS) +
        Matrix.trace (spinMatMinus twoS * spinMatPlus twoS)) -
        Matrix.trace (spinMatZ twoS ^ 2) = ∑ i : Fin (twoS + 1),
          ((1 / 4 : ℂ) * ((spinMatPlus twoS * spinMatMinus twoS) i i +
            (spinMatMinus twoS * spinMatPlus twoS) i i) - (spinMatZ twoS ^ 2) i i) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [h]
    simp only [sq, spinMatPlus_mul_spinMatMinus_apply, spinMatMinus_mul_spinMatPlus_apply,
      Matrix.diagonal_mul_diagonal, spinMatZ, Matrix.diagonal_apply, ↓reduceIte, spinVal,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    push_cast; ring
  rw [← sub_eq_zero, hdiff, Finset.sum_range_sub h (twoS + 1),
    show h 0 = 0 by simp [h], show h (twoS + 1) = 0 by dsimp only [h]; push_cast; ring, sub_zero]

/-- Normalized trace identity $\frac{1}{2S + 1} \mathrm{Tr}(\sigma_z^2) = \frac{S(S + 1)}{3}$. -/
theorem normalizedTrace_spinMatZ_sq (twoS : ℕ) :
    ((twoS : ℂ) + 1)⁻¹ * Matrix.trace (spinMatZ twoS ^ 2) =
      ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) / 3 := by
  have hcas := congr_arg Matrix.trace (spinMatX_sq_add_spinMatY_sq_add_spinMatZ_sq twoS)
  rw [Matrix.trace_add, Matrix.trace_add, trace_spinMatX_sq_eq_trace_spinMatZ_sq,
    ← trace_spinMatX_sq_eq_trace_spinMatY_sq, trace_spinMatX_sq_eq_trace_spinMatZ_sq,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at hcas
  simp only [Nat.cast_add, Nat.cast_one, smul_eq_mul] at hcas
  have hne : (twoS : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero twoS
  have h3 : (3 : ℂ) * Matrix.trace (spinMatZ twoS ^ 2) =
      ((twoS : ℂ) + 1) * (((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)) := by linear_combination hcas
  calc ((twoS : ℂ) + 1)⁻¹ * Matrix.trace (spinMatZ twoS ^ 2)
      = ((twoS : ℂ) + 1)⁻¹ * (((3 : ℂ) * Matrix.trace (spinMatZ twoS ^ 2)) / 3) := by ring
    _ = ((twoS : ℂ) + 1)⁻¹ *
          ((((twoS : ℂ) + 1) * (((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1))) / 3) := by rw [h3]
    _ = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) / 3 := by field_simp [hne]

/-- Second moment of the unnormalized spin-$S$ measure (`S = twoS / 2`):
$\int x^2 \, d\mu_S(x) = \frac{S(S + 1)}{3}$. -/
theorem integral_sq_spinMeasure (twoS : ℕ) :
    ∫ x, x ^ 2 ∂(spinMeasure twoS) = ((twoS : ℝ) / 2) * ((twoS : ℝ) / 2 + 1) / 3 := by
  have htr := normalizedTrace_spinMatZ_sq twoS
  have htr_val : Matrix.trace (spinMatZ twoS ^ 2) =
      ((∑ r ∈ Finset.range (twoS + 1), (spinVal twoS r) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sq, Matrix.diag_apply, Matrix.diagonal_mul_diagonal, spinMatZ,
      Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_mul]
  rw [htr_val] at htr
  have hcast :
      ((((twoS : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (twoS + 1), (spinVal twoS r) ^ 2 : ℝ) : ℂ) =
        ((((twoS : ℝ) / 2) * ((twoS : ℝ) / 2 + 1) / 3 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] using htr
  rw [integral_spinMeasure]; exact Complex.ofReal_inj.mp hcast

/-- Second moment of the normalized spin-$S$ measure (`1 ≤ twoS`, `S = twoS / 2`):
$\int x^2 \, d\tilde{\mu}_S(x) = \frac{1}{3} \frac{S + 1}{S}$. -/
theorem integral_sq_normSpinMeasure {twoS : ℕ} (hS : 1 ≤ twoS) :
    ∫ x, x ^ 2 ∂(normSpinMeasure twoS) =
      (1 / 3 : ℝ) * (((twoS : ℝ) / 2 + 1) / ((twoS : ℝ) / 2)) := by
  have hne : (twoS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : ∫ x, x ^ 2 ∂(normSpinMeasure twoS) =
      (2 / (twoS : ℝ)) ^ 2 * ∫ x, x ^ 2 ∂(spinMeasure twoS) := by
    rw [normSpinMeasure_def, integral_scaleMeasure _ _ (by fun_prop)]
    have hpt : (fun x : ℝ ↦ ((2 / (twoS : ℝ)) * x) ^ 2) =
        fun x : ℝ ↦ (2 / (twoS : ℝ)) ^ 2 * x ^ 2 := by ext x; ring
    simp_rw [hpt, integral_const_mul]
  rw [hscale, integral_sq_spinMeasure]; field_simp [hne]

end SpinMatricesAndSecondMoment

/-! ### Theorem 5.2: Odd-Moment Positivity for Spin-S -/

section OddMomentPositivity

private lemma convexOn_sq_comp_affine (c d : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x : ℝ ↦ (c + d * x) ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set u := c + d * x
  set v := c + d * y
  have hlin : c + d * (a * x + b * y) = a * u + b * v := by
    dsimp [u, v]
    calc c + d * (a * x + b * y) = (a + b) * c + d * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (c + d * x) + b * (c + d * y) := by ring
  rw [hlin]
  have ha1 : 1 - a = b := by linarith
  have hb1 : 1 - b = a := by linarith
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (1 - a) * u ^ 2 - 2 * a * b * u * v + b * (1 - b) * v ^ 2 := by ring
      _ = a * b * (u - v) ^ 2 := by rw [ha1, hb1]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private lemma halfGridAvg_eq_sum {N : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 1)) (hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ) :
    halfGridAvg ψ N = ((N : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), ψ ((j : ℝ) / (N : ℝ)) := by
  have hNp1 : (N : ℝ) + 1 ≠ 0 := by positivity
  let M : ℝ := |halfGridAvg ψ N| + ∑ j ∈ Finset.range (N + 1), |ψ ((j : ℝ) / (N : ℝ))|
  have hM : ∀ j ∈ Finset.range (N + 1),
      |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N| ≤ M := fun j hj ↦ by
    have hle : |ψ ((j : ℝ) / (N : ℝ))| ≤ ∑ i ∈ Finset.range (N + 1), |ψ ((i : ℝ) / (N : ℝ))| :=
      Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun i : ℕ ↦ |ψ ((i : ℝ) / (N : ℝ))|) (fun _ _ ↦ abs_nonneg _) hj
    have habs := abs_sub (ψ ((j : ℝ) / (N : ℝ))) (halfGridAvg ψ N)
    dsimp [M]; linarith
  have hneg_conv : ConvexOn ℝ (Set.Icc 0 M) (fun t : ℝ ↦ -t) :=
    ⟨convex_Icc 0 M, fun _ _ _ _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
  have h1 := majorization_bound_half_grid hN hψ_mono hψ_conv
    (Φ := id) (fun _ ↦ rfl) (convexOn_id (convex_Icc 0 M)) hM
  have h2 := majorization_bound_half_grid hN hψ_mono hψ_conv
    (Φ := fun t ↦ -t) (fun t ↦ by ring) hneg_conv hM
  simp only [id_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1 h2
  rw [show ∑ j ∈ Finset.range (N + 1), ψ ((j : ℝ) / (N : ℝ)) = ((N : ℝ) + 1) * halfGridAvg ψ N by
    linarith, inv_mul_cancel_left₀ hNp1]

private lemma sum_spin_odd_moment_nonneg_odd {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    0 ≤ ∑ r ∈ Finset.range (2 * N + 2),
      (3 * (spinVal (2 * N + 1) r) ^ 2 -
        ((2 * N + 1 : ℝ) / 2) * ((2 * N + 1 : ℝ) / 2 + 1)) ^ (2 * m + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ψ : ℝ → ℝ := fun x ↦ (1 / 2 + (N : ℝ) * x) ^ 2
  let Φ : ℝ → ℝ := fun t ↦ t ^ (2 * m + 1)
  have hψ_grid : ∀ j : ℕ, ψ ((j : ℝ) / (N : ℝ)) = (1 / 2 + (j : ℝ)) ^ 2 := fun j ↦ by
    dsimp [ψ]; rw [mul_div_cancel₀ _ hN_pos.ne']
  have hsplit_sum : ∀ g : ℝ → ℝ,
      ∑ r ∈ Finset.range (2 * N + 2), g ((spinVal (2 * N + 1) r) ^ 2) =
        2 * ∑ j ∈ Finset.range (N + 1), g ((1 / 2 + (j : ℝ)) ^ 2) := fun g ↦ by
    have hunion :
        Finset.range (2 * N + 2) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (2 * N + 2) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) (2 * N + 2)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hlow : ∑ r ∈ Finset.range (N + 1), g ((spinVal (2 * N + 1) r) ^ 2) =
        ∑ j ∈ Finset.range (N + 1), g ((1 / 2 + (j : ℝ)) ^ 2) :=
      Finset.sum_bij (fun r _ ↦ N - r)
        (fun r hr ↦ by simp only [Finset.mem_range] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_range] at hr₁ hr₂; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun r hr ↦ by
          simp only [Finset.mem_range] at hr
          have hsq : (spinVal (2 * N + 1) r) ^ 2 = (1 / 2 + ((N - r : ℕ) : ℝ)) ^ 2 := by
            simp only [spinVal, Nat.cast_sub (by omega : r ≤ N), Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_one]; ring
          rw [hsq])
    have hhigh : ∑ r ∈ Finset.Ico (N + 1) (2 * N + 2), g ((spinVal (2 * N + 1) r) ^ 2) =
        ∑ j ∈ Finset.range (N + 1), g ((1 / 2 + (j : ℝ)) ^ 2) :=
      Finset.sum_bij (fun r _ ↦ r - (N + 1))
        (fun r hr ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          exact ⟨j + (N + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr ↦ by
          simp only [Finset.mem_Ico] at hr
          have hsq : (spinVal (2 * N + 1) r) ^ 2 = (1 / 2 + ((r - (N + 1) : ℕ) : ℝ)) ^ 2 := by
            simp only [spinVal, Nat.cast_sub hr.1, Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat, Nat.cast_one]; ring
          rw [hsq])
    rw [hlow, hhigh, two_mul]
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := fun a ha b hb hab ↦ by
    dsimp [ψ]
    have ha0 : 0 ≤ 1 / 2 + (N : ℝ) * a := by nlinarith [ha.1]
    have hle : 1 / 2 + (N : ℝ) * a ≤ 1 / 2 + (N : ℝ) * b := by nlinarith
    nlinarith
  have hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ :=
    convexOn_sq_comp_affine (1 / 2) (N : ℝ) (convex_Icc 0 1)
  have havg : halfGridAvg ψ N = ((2 * N + 1 : ℝ) / 2) * ((2 * N + 1 : ℝ) / 2 + 1) / 3 := by
    have h2 := integral_sq_spinMeasure (2 * N + 1)
    have hsum_id := hsplit_sum id; simp only [id_eq] at hsum_id
    rw [integral_spinMeasure, show (2 * N + 1) + 1 = 2 * N + 2 by omega, hsum_id] at h2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h2 ⊢
    rw [halfGridAvg_eq_sum hN hψ_mono hψ_conv]; simp_rw [hψ_grid]
    have hNp1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (N : ℝ) + 1 + 1 = 2 * ((N : ℝ) + 1) by ring] at h2
    calc ((N : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (N + 1), (1 / 2 + (j : ℝ)) ^ 2
        = (2 * ((N : ℝ) + 1))⁻¹ * (2 * ∑ j ∈ Finset.range (N + 1), (1 / 2 + (j : ℝ)) ^ 2) := by
          field_simp [hNp1]
      _ = ((2 * (N : ℝ) + 1) / 2) * ((2 * (N : ℝ) + 1) / 2 + 1) / 3 := h2
  let M : ℝ := ∑ j ∈ Finset.range (N + 1), |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N|
  have hmaj := majorization_bound_half_grid hN hψ_mono hψ_conv
    (fun t ↦ Odd.neg_pow ⟨m, rfl⟩ t)
    ((convexOn_pow (2 * m + 1)).subset (fun _ hx ↦ hx.1) (convex_Icc 0 M))
    (fun j hj ↦ show |ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N| ≤ M from
      Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun i : ℕ ↦ |ψ ((i : ℝ) / (N : ℝ)) - halfGridAvg ψ N|) (fun _ _ ↦ abs_nonneg _) hj)
  rw [hsplit_sum
    (fun u ↦ (3 * u - ((2 * N + 1 : ℝ) / 2) * ((2 * N + 1 : ℝ) / 2 + 1)) ^ (2 * m + 1))]
  have hfactor : ∑ j ∈ Finset.range (N + 1),
      (3 * (1 / 2 + (j : ℝ)) ^ 2 -
        ((2 * N + 1 : ℝ) / 2) * ((2 * N + 1 : ℝ) / 2 + 1)) ^ (2 * m + 1) =
      (3 : ℝ) ^ (2 * m + 1) *
        ∑ j ∈ Finset.range (N + 1), Φ (ψ ((j : ℝ) / (N : ℝ)) - halfGridAvg ψ N) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [Φ]; rw [hψ_grid, havg, ← mul_pow]; congr 1; ring
  rw [hfactor]; exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hmaj)

private lemma downward_closed_range_eq {S : Finset ℕ}
    (hdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S) : S = Finset.range S.card := by
  ext a; simp only [Finset.mem_range]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hle := Finset.card_le_card (s := Finset.range (a + 1)) (t := S) fun x hx ↦
      hdown x a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) ha
    rw [Finset.card_range] at hle; omega
  · by_contra hnot
    have hle := Finset.card_le_card (s := S) (t := Finset.range a) fun x hx ↦ by
      rw [Finset.mem_range]; by_contra hxa; exact hnot (hdown a x (by omega) hx)
    rw [Finset.card_range] at hle; omega

private def spinPartialSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x j

@[simp]
private lemma spinPartialSum_zero {n : ℕ} (x : Fin n → ℝ) : spinPartialSum x 0 = 0 := by
  simp [spinPartialSum]

private lemma spinPartialSum_succ {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    spinPartialSum x (k + 1) = spinPartialSum x k + x ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [spinPartialSum, hset, Finset.sum_insert (by simp), add_comm, spinPartialSum]

private lemma spinPartialSum_of_ge {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    spinPartialSum x k = ∑ j : Fin n, x j := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ j.val < k) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt.trans_le hk
  rw [spinPartialSum, hset]

private lemma partialSum_le_of_step_cross {m : ℕ} {z u : Fin m → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hsum : ∑ i : Fin m, u i ≤ c + ∑ i : Fin m, z i)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < m,
      z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ u ⟨i, Nat.lt_of_succ_lt hi⟩ →
        z ⟨i + 1, hi⟩ ≤ u ⟨i + 1, hi⟩) :
    ∀ r : ℕ, r ≤ m → spinPartialSum u r ≤ c + spinPartialSum z r := by
  classical
  by_cases hcross : ∃ i : ℕ, ∃ hi : i < m, z ⟨i, hi⟩ ≤ u ⟨i, hi⟩
  · set l := Nat.find hcross; have hl_spec := Nat.find_spec hcross
    have hlt_l : ∀ j : Fin m, j.val < l → u j ≤ z j := fun j hjl ↦ by
      by_contra hnot; push Not at hnot; exact Nat.find_min hcross hjl ⟨j.isLt, hnot.le⟩
    have hge_l : ∀ j : Fin m, l ≤ j.val → z j ≤ u j := by
      intro j hlj; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlj
      induction d generalizing j with
      | zero => rw [show j = ⟨l, hl_spec.1⟩ from Fin.ext (by omega)]; exact hl_spec.2
      | succ d ih =>
        have hprev := ih ⟨l + d, by omega⟩ (Nat.le_add_right l d) rfl
        rw [show j = ⟨l + d + 1, by omega⟩ from Fin.ext (by omega)]; exact hstep _ _ hprev
    intro r _; by_cases hrl : r ≤ l
    · unfold spinPartialSum
      have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), u j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), z j :=
        Finset.sum_le_sum fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hlt_l j (lt_of_lt_of_le hj hrl)
      linarith
    · push Not at hrl
      set tail : (Fin m → ℝ) → ℝ := fun f ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r ≤ j.val), f j
      have hcomp : Finset.univ.filter (fun j : Fin m ↦ ¬(j.val < r)) =
          Finset.univ.filter (fun j : Fin m ↦ r ≤ j.val) := by ext j; simp
      have hsplit : ∀ f : Fin m → ℝ, ∑ j : Fin m, f j = spinPartialSum f r + tail f := fun f ↦ by
        unfold spinPartialSum tail; rw [← hcomp]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val < r) f).symm
      have htail : tail z ≤ tail u := Finset.sum_le_sum fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hge_l j (le_trans (le_of_lt hrl) hj)
      have h1 := hsplit z; have h2 := hsplit u; rw [h1, h2] at hsum; linarith
  · push Not at hcross; intro r _
    have hle : spinPartialSum u r ≤ spinPartialSum z r := by
      unfold spinPartialSum; exact Finset.sum_le_sum fun j _ ↦ (hcross j.val j.isLt).le
    linarith

private lemma convexOn_slope_le_of_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    {a₂ b₂ a₁ b₁ : ℝ} (ha₂ : a₂ ∈ s) (hb₂ : b₂ ∈ s) (ha₁ : a₁ ∈ s) (hb₁ : b₁ ∈ s)
    (hlt₂ : a₂ < b₂) (hlt₁ : a₁ < b₁) (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁) :
    (φ b₂ - φ a₂) / (b₂ - a₂) ≤ (φ b₁ - φ a₁) / (b₁ - a₁) := by
  rcases eq_or_ne b₂ a₁ with rfl | hne
  · exact hφ.slope_mono_adjacent ha₂ hb₁ hlt₂ hlt₁
  · have hs1 := hφ.secant_mono hb₂ ha₂ ha₁ hlt₂.ne hne.symm ha
    have hs2 := hφ.secant_mono ha₁ hb₂ hb₁ hne hlt₁.ne' hb
    rw [← neg_div_neg_eq, neg_sub, neg_sub] at hs1 hs2; linarith

private noncomputable def nextDiffSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ)
    (k : ℕ) (fb : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ then
    let m₀ := Nat.find h; have hm₀ : m₀ < n := (Nat.find_spec h).2.1
    (φ (x ⟨m₀, hm₀⟩) - φ (y ⟨m₀, hm₀⟩)) / (x ⟨m₀, hm₀⟩ - y ⟨m₀, hm₀⟩)
  else fb

private noncomputable def karamataSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => nextDiffSlope x y φ 0 0
  | k + 1 => nextDiffSlope x y φ (k + 1) (karamataSlope x y φ k)

private lemma karamataSlope_eq_nextDiffSlope {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    ∃ fb : ℝ, karamataSlope x y φ k = nextDiffSlope x y φ k fb := by
  cases k with | zero => exact ⟨0, rfl⟩ | succ k => exact ⟨karamataSlope x y φ k, rfl⟩

private lemma karamataSlope_mul_applied {n : ℕ} (x y : Fin n → ℝ) (φ : ℝ → ℝ)
    {k : ℕ} (hk : k < n) :
    karamataSlope x y φ k * (x ⟨k, hk⟩ - y ⟨k, hk⟩) = φ (x ⟨k, hk⟩) - φ (y ⟨k, hk⟩) := by
  classical
  by_cases heq : x ⟨k, hk⟩ = y ⟨k, hk⟩
  · simp [heq]
  · have hex : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ :=
      ⟨k, le_rfl, hk, hk, heq⟩
    have hm₀_spec := Nat.find_spec hex
    have hfind : Nat.find hex = k :=
      le_antisymm (Nat.find_min' hex ⟨le_rfl, hk, hk, heq⟩) hm₀_spec.1
    obtain ⟨fb, hfb⟩ := karamataSlope_eq_nextDiffSlope x y φ k
    have hval : karamataSlope x y φ k =
        (φ (x ⟨k, hk⟩) - φ (y ⟨k, hk⟩)) / (x ⟨k, hk⟩ - y ⟨k, hk⟩) := by
      rw [hfb]; dsimp only [nextDiffSlope]; rw [dite_eq_left hex]
      have hidx : (⟨Nat.find hex, hm₀_spec.2.1⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hfind
      rw [hidx]
    rw [hval, div_mul_cancel₀ _ (sub_ne_zero.mpr heq)]

private lemma karamataSlope_antitone {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) {M : ℝ}
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Icc 0 M) (hy_mem : ∀ i : Fin n, y i ∈ Set.Icc 0 M)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 M) φ) :
    Antitone (karamataSlope x y φ) := by
  classical
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hex1 : ∃ m : ℕ, k + 1 ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩
  · have hex0 : ∃ m : ℕ, k ≤ m ∧ m < n ∧ ∃ hm : m < n, x ⟨m, hm⟩ ≠ y ⟨m, hm⟩ :=
      let ⟨m, hkm, hmn, hm, hne⟩ := hex1; ⟨m, Nat.le_of_succ_le hkm, hmn, hm, hne⟩
    have hm₁_spec := Nat.find_spec hex1; have hm₀_spec := Nat.find_spec hex0
    have hidx_le : (⟨Nat.find hex0, hm₀_spec.2.1⟩ : Fin n) ≤ ⟨Nat.find hex1, hm₁_spec.2.1⟩ :=
      Nat.find_min' hex0 ⟨Nat.le_of_succ_le hm₁_spec.1, hm₁_spec.2.1, hm₁_spec.2.2⟩
    have hslope_eq : ∀ (i : Fin n) (hne : x i ≠ y i),
        (φ (x i) - φ (y i)) / (x i - y i) =
          (φ (max (x i) (y i)) - φ (min (x i) (y i))) / (max (x i) (y i) - min (x i) (y i)) := by
      intro i hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le, min_eq_left hlt.le, ← neg_div_neg_eq, neg_sub, neg_sub]
      · rw [max_eq_left hgt.le, min_eq_right hgt.le]
    obtain ⟨fb, hfb⟩ := karamataSlope_eq_nextDiffSlope x y φ k
    have hmin_mem : ∀ i : Fin n, min (x i) (y i) ∈ Set.Icc 0 M := fun i ↦
      ⟨le_min (hx_mem i).1 (hy_mem i).1, (min_le_left _ _).trans (hx_mem i).2⟩
    have hmax_mem : ∀ i : Fin n, max (x i) (y i) ∈ Set.Icc 0 M := fun i ↦
      ⟨(hx_mem i).1.trans (le_max_left _ _), max_le (hx_mem i).2 (hy_mem i).2⟩
    rw [karamataSlope, hfb]; dsimp only [nextDiffSlope]
    rw [dite_eq_left hex1, dite_eq_left hex0,
      hslope_eq _ hm₁_spec.2.2.2, hslope_eq _ hm₀_spec.2.2.2]
    exact convexOn_slope_le_of_le hφ (hmin_mem _) (hmax_mem _) (hmin_mem _) (hmax_mem _)
      (min_lt_max.mpr hm₁_spec.2.2.2) (min_lt_max.mpr hm₀_spec.2.2.2)
      (min_le_min (hx hidx_le) (hy hidx_le)) (max_le_max (hx hidx_le) (hy hidx_le))
  · rw [karamataSlope]; dsimp only [nextDiffSlope]; rw [dite_eq_right hex1]

private lemma abel_sum_diff {n : ℕ} (c : ℕ → ℝ) (x y : Fin n → ℝ) :
    ∑ j : Fin n, c j.val * (x j - y j) =
      (∑ j ∈ Finset.range (n - 1),
        (c j - c (j + 1)) * (spinPartialSum x (j + 1) - spinPartialSum y (j + 1))) +
        (if 0 < n then c (n - 1) * (spinPartialSum x n - spinPartialSum y n) else 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hpart_cast : ∀ (f : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m),
        spinPartialSum (fun i : Fin m ↦ f i.castSucc) k = spinPartialSum f k := by
      intro f k hk; unfold spinPartialSum
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ i.castSucc)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, lt_of_lt_of_le hj hk⟩, by simp [hj], rfl⟩)
        (fun _ _ ↦ rfl)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun i : Fin m ↦ x i.castSucc) (fun i : Fin m ↦ y i.castSucc)]
    simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, ↓reduceIte]
    have hlast : x (Fin.last m) - y (Fin.last m) =
        (spinPartialSum x (m + 1) - spinPartialSum y (m + 1)) -
          (spinPartialSum x m - spinPartialSum y m) := by
      have hx := spinPartialSum_succ x (Nat.lt_succ_self m)
      have hy := spinPartialSum_succ y (Nat.lt_succ_self m)
      change spinPartialSum x (m + 1) = spinPartialSum x m + x (Fin.last m) at hx
      change spinPartialSum y (m + 1) = spinPartialSum y m + y (Fin.last m) at hy
      linarith
    rw [hlast]; cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ]
      rw [hpart_cast x (r + 1) le_rfl, hpart_cast y (r + 1) le_rfl]
      have hcongr : ∑ j ∈ Finset.range r, (c j - c (j + 1)) *
          (spinPartialSum (fun i : Fin (r + 1) ↦ x i.castSucc) (j + 1) -
            spinPartialSum (fun i : Fin (r + 1) ↦ y i.castSucc) (j + 1)) =
          ∑ j ∈ Finset.range r,
            (c j - c (j + 1)) * (spinPartialSum x (j + 1) - spinPartialSum y (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' : j + 1 ≤ r + 1 := by simp only [Finset.mem_range] at hj; omega
          rw [hpart_cast x (j + 1) hj', hpart_cast y (j + 1) hj']
      rw [hcongr]; ring

private lemma karamata_of_sorted_partialSum {n : ℕ} {x y : Fin n → ℝ}
    (hx_anti : Antitone x) (hx_nn : ∀ i : Fin n, 0 ≤ x i)
    (hy_anti : Antitone y) (hy_nn : ∀ i : Fin n, 0 ≤ y i)
    (hsum : ∑ j : Fin n, x j = ∑ j : Fin n, y j)
    (hpart : ∀ k : ℕ, k ≤ n → spinPartialSum y k ≤ spinPartialSum x k)
    {M : ℝ} (hxM : ∀ i : Fin n, x i ≤ M) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 M) φ) :
    ∑ j : Fin n, φ (y j) ≤ ∑ j : Fin n, φ (x j) := by
  have hx_mem : ∀ i : Fin n, x i ∈ Set.Icc 0 M := fun i ↦ ⟨hx_nn i, hxM i⟩
  have hy_mem : ∀ i : Fin n, y i ∈ Set.Icc 0 M := fun i ↦ by
    refine ⟨hy_nn i, ?_⟩
    have hy0 : y i ≤ y ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := hy_anti (Nat.zero_le _)
    have hp1 := hpart 1 (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
    rw [spinPartialSum_succ y (Nat.zero_lt_of_lt i.isLt), spinPartialSum_zero, zero_add,
      spinPartialSum_succ x (Nat.zero_lt_of_lt i.isLt), spinPartialSum_zero, zero_add] at hp1
    exact hy0.trans (hp1.trans (hxM _))
  set c := karamataSlope x y φ
  have hc_anti : Antitone c := karamataSlope_antitone hx_anti hy_anti hx_mem hy_mem hφ
  have hdiff : ∑ j : Fin n, (φ (x j) - φ (y j)) = ∑ j : Fin n, c j.val * (x j - y j) :=
    Finset.sum_congr rfl fun j _ ↦ (karamataSlope_mul_applied x y φ j.isLt).symm
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, hdiff, abel_sum_diff c x y]
  refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) ?_
  · have hj_lt : j + 1 ≤ n := by simp only [Finset.mem_range] at hj; omega
    exact mul_nonneg (sub_nonneg.mpr (hc_anti (Nat.le_succ j))) (sub_nonneg.mpr (hpart _ hj_lt))
  · split_ifs with hn
    · rw [spinPartialSum_of_ge x le_rfl, spinPartialSum_of_ge y le_rfl, hsum, sub_self, mul_zero]
    · exact le_rfl

private lemma sum_spin_odd_moment_nonneg_even {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    0 ≤ ∑ r ∈ Finset.range (2 * N + 1),
      (3 * (spinVal (2 * N) r) ^ 2 -
        ((2 * N : ℝ) / 2) * ((2 * N : ℝ) / 2 + 1)) ^ (2 * m + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let A : ℝ := (N : ℝ) * ((N : ℝ) + 1) / 3
  let v : ℕ → ℝ := fun r ↦ (((r + 1) / 2 : ℕ) : ℝ) ^ 2
  have hv_mono : Monotone v := fun r₁ r₂ hr12 ↦ by dsimp [v]; gcongr
  have hsum_eq_v : ∀ g : ℝ → ℝ,
      ∑ r ∈ Finset.range (2 * N + 1), g ((spinVal (2 * N) r) ^ 2) =
        ∑ r ∈ Finset.range (2 * N + 1), g (v r) := by
    intro g
    have hbij :
        ∑ r ∈ Finset.range (2 * N + 1), g ((spinVal (2 * N) r) ^ 2) =
          g 0 + 2 * ∑ k ∈ Finset.Icc (1 : ℕ) N, g ((k : ℝ) ^ 2) := by
      have hshift :
          ∑ r ∈ Finset.range (2 * N + 1), g ((spinVal (2 * N) r) ^ 2) =
            ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g ((j : ℝ) ^ 2) :=
        Finset.sum_bij (fun r _ ↦ (r : ℤ) - (N : ℤ))
          (fun r hr ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ by
            simp only [Finset.mem_Icc] at hj
            exact ⟨(j + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun r _ ↦ by
            have hcast : (((r : ℤ) - (N : ℤ) : ℤ) : ℝ) = spinVal (2 * N) r := by
              simp only [spinVal, Int.cast_sub, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
              ring
            rw [hcast])
      rw [hshift]
      have hunion : Finset.Icc (-(N : ℤ)) N =
          insert 0 (Finset.Icc 1 (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have hdisj1 : (0 : ℤ) ∉ Finset.Icc 1 (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj2 : Disjoint (Finset.Icc 1 (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hunion, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      have hneg : ∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), g ((j : ℝ) ^ 2) =
          ∑ j ∈ Finset.Icc 1 (N : ℤ), g ((j : ℝ) ^ 2) :=
        Finset.sum_bij (fun j _ ↦ -j)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; exact ⟨-k, by simp; omega, neg_neg k⟩)
          (fun j _ ↦ by congr 1; push_cast; ring)
      have hpos : ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ((j : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc (1 : ℕ) N, g ((k : ℝ) ^ 2) :=
        Finset.sum_bij (s := Finset.Icc (1 : ℤ) (N : ℤ)) (t := Finset.Icc (1 : ℕ) N)
          (fun (j : ℤ) _ ↦ j.toNat)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; exact ⟨(k : ℤ), by simp; omega, rfl⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_Icc] at hj
            have hcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hcast])
      rw [hneg, hpos]; simp [two_mul]
    rw [hbij]
    have hsplit : Finset.range (2 * N + 1) = insert 0 (Finset.Ico 1 (2 * N + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hico : Finset.Ico 1 (2 * N + 1) =
        (Finset.Icc (1 : ℕ) N).biUnion (fun k ↦ {2 * k - 1, 2 * k}) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hr ↦ ⟨(r + 1) / 2, ⟨by omega, by omega⟩, by omega⟩,
        by rintro ⟨k, ⟨hk1, hk2⟩, hrm | hrm⟩ <;> omega⟩
    have hbi := Finset.sum_biUnion (f := fun r ↦ g (v r))
      (s := Finset.Icc (1 : ℕ) N) (t := fun k ↦ {2 * k - 1, 2 * k})
      (fun k₁ hk₁ k₂ hk₂ hne ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2; omega)
    rw [hico, hbi, Finset.mul_sum, show v 0 = 0 by simp [v]]
    refine congr_arg (fun s : ℝ ↦ g 0 + s) (Finset.sum_congr rfl fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    have hpair_k : ∑ r ∈ ({2 * k - 1, 2 * k} : Finset ℕ), g (v r) =
        g (v (2 * k - 1)) + g (v (2 * k)) := Finset.sum_pair (by omega)
    rw [hpair_k]; dsimp [v]
    rw [show (2 * k - 1 + 1) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, two_mul]
  have hsum_v : ∑ r ∈ Finset.range (2 * N + 1), (v r - A) = 0 := by
    have h2 := integral_sq_spinMeasure (2 * N)
    have hsum_id := hsum_eq_v id; simp only [id_eq] at hsum_id
    rw [integral_spinMeasure, hsum_id] at h2; simp only [Nat.cast_mul, Nat.cast_ofNat] at h2
    have h2Np1 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    have htot : ∑ r ∈ Finset.range (2 * N + 1), v r = (2 * (N : ℝ) + 1) * A := by
      dsimp [A]; rw [inv_mul_eq_iff_eq_mul₀ h2Np1] at h2; linarith
    rw [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v]
  have hv2 : v 2 = 1 := by simp [v]
  have hv2N : v (2 * N) = (N : ℝ) ^ 2 := by dsimp [v]; rw [show (2 * N + 1) / 2 = N by omega]
  have hv2Nm1 : v (2 * N - 1) = (N : ℝ) ^ 2 := by
    dsimp [v]; rw [show (2 * N - 1 + 1) / 2 = N by omega]
  set S_le := (Finset.range (2 * N + 1)).filter (fun r ↦ v r ≤ A)
  set n := S_le.card
  have hS_eq : S_le = Finset.range n := downward_closed_range_eq fun a b hab hb ↦ by
    simp only [S_le, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, (hv_mono hab).trans hb.2⟩
  have hle_iff : ∀ r < 2 * N + 1, (v r ≤ A ↔ r < n) := fun r hr ↦ by
    have hmem : r ∈ S_le ↔ r ∈ Finset.range n := by rw [hS_eq]
    simpa [S_le, Finset.mem_filter, Finset.mem_range, hr] using hmem
  have hv2N_gt : A < v (2 * N) := by rw [hv2N]; dsimp [A]; nlinarith
  have hn_le : n ≤ 2 * N := by
    by_contra hgt; have hlt := (hle_iff (2 * N) (by omega)).mpr (by omega); linarith
  have hvN_le : v N ≤ A := by
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hidx : (N + 1) / 2 = k := by omega
      have hval : v N = ((N : ℝ) / 2) ^ 2 := by dsimp [v]; rw [hidx, hk]; push_cast; ring
      rw [hval]; dsimp [A]; nlinarith
    · have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hidx : (N + 1) / 2 = k + 1 := by omega
      have hval : v N = ((k : ℝ) + 1) ^ 2 := by dsimp [v]; rw [hidx]; push_cast; rfl
      have hN_real' : (N : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hval]; dsimp [A]; rw [hN_real']; nlinarith
  have hn_ge : N + 1 ≤ n := by have hlt := (hle_iff N (by omega)).mp hvN_le; omega
  set q := 2 * N + 1 - n
  have hq_pos : 1 ≤ q := by omega
  have hq_le_N : q ≤ N := by omega
  have hn3 : 3 ≤ n := by omega
  set y : Fin n → ℝ := fun j ↦ A - v j.val
  set x : Fin n → ℝ := fun j ↦ if j.val < q then v (2 * N - j.val) - A else 0
  have hy_anti : Antitone y := fun i j hij ↦ by dsimp [y]; linarith [hv_mono hij]
  have hy_nn : ∀ j : Fin n, 0 ≤ y j := fun j ↦ by
    dsimp [y]; linarith [(hle_iff j.val (by omega)).mpr j.isLt]
  have hx_anti : Antitone x := fun i j hij ↦ by
    by_cases hj : j.val < q
    · have hi : i.val < q := lt_of_le_of_lt hij hj
      simp only [x, hi, hj, ↓reduceIte]
      linarith [hv_mono (by omega : 2 * N - j.val ≤ 2 * N - i.val)]
    · simp only [x, hj, ↓reduceIte]; split_ifs with hi
      · have hgt : ¬(v (2 * N - i.val) ≤ A) := by rw [hle_iff (2 * N - i.val) (by omega)]; omega
        linarith
      · exact le_rfl
  have hx_nn : ∀ j : Fin n, 0 ≤ x j := fun j ↦ by
    dsimp [x]; split_ifs with hj
    · have hgt : ¬(v (2 * N - j.val) ≤ A) := by rw [hle_iff (2 * N - j.val) (by omega)]; omega
      linarith
    · exact le_rfl
  have hbij_q : ∀ g : ℝ → ℝ,
      ∑ j : Fin n, (if j.val < q then g (v (2 * N - j.val) - A) else 0) =
        ∑ r ∈ Finset.Ico n (2 * N + 1), g (v r - A) := fun g ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_bij (fun (j : Fin n) _ ↦ 2 * N - j.val)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega))
      (fun r hr ↦ by
        simp only [Finset.mem_Ico] at hr; have hlt : 2 * N - r < n := by omega
        refine ⟨⟨2 * N - r, hlt⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ rfl)
  have hsum_xy : ∑ j : Fin n, x j = ∑ j : Fin n, y j := by
    have hy_sum : ∑ j : Fin n, y j = ∑ r ∈ Finset.range n, (A - v r) := by
      rw [← Fin.sum_univ_eq_sum_range]
    have hx_sum : ∑ j : Fin n, x j = ∑ r ∈ Finset.Ico n (2 * N + 1), (v r - A) := by
      simpa [x] using hbij_q id
    have hsplit_all : ∑ r ∈ Finset.range (2 * N + 1), (v r - A) =
        (∑ r ∈ Finset.range n, (v r - A)) + ∑ r ∈ Finset.Ico n (2 * N + 1), (v r - A) := by
      have hunion : Finset.range (2 * N + 1) = Finset.range n ∪ Finset.Ico n (2 * N + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 * N + 1)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsum_v] at hsplit_all
    have hneg_y : ∑ r ∈ Finset.range n, (A - v r) = -∑ r ∈ Finset.range n, (v r - A) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  set w : Fin n → ℝ := fun j ↦
    if j.val < 2 then x j else if j.val = 2 then 0 else x ⟨j.val - 1, by omega⟩
  have hw_part : ∀ k : ℕ, k ≤ n →
      spinPartialSum w k = if k < 3 then spinPartialSum x k else spinPartialSum x (k - 1) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [spinPartialSum_succ w (by omega), ih (Nat.le_of_succ_le hk)]
      rcases lt_trichotomy k 2 with hk2 | rfl | hk2
      · simp only [show k < 3 by omega, show k + 1 < 3 by omega, ↓reduceIte, w, hk2]
        rw [spinPartialSum_succ x (by omega)]
      · simp only [show (2 : ℕ) < 3 by omega, show ¬((3 : ℕ) < 3) by omega, ↓reduceIte,
          w, lt_irrefl, add_zero]
      · simp only [show ¬(k < 3) by omega, show ¬(k + 1 < 3) by omega, ↓reduceIte,
          w, show ¬(k < 2) by omega, show k ≠ 2 by omega, show k + 1 - 1 = (k - 1) + 1 by omega]
        rw [spinPartialSum_succ x (by omega)]
  have hw_le_x : ∀ k : ℕ, k ≤ n → spinPartialSum w k ≤ spinPartialSum x k := fun k hk ↦ by
    rw [hw_part k hk]; split_ifs with hk3
    · exact le_rfl
    · conv_rhs => rw [show k = (k - 1) + 1 by omega, spinPartialSum_succ x (by omega)]
      linarith [hx_nn ⟨k - 1, by omega⟩]
  have hw_eq_x_n : spinPartialSum w n = spinPartialSum x n := by
    rw [hw_part n le_rfl, ite_eq_right_iff.mpr (by omega)]
    have hxn : spinPartialSum x n = spinPartialSum x (n - 1) + x ⟨n - 1, by omega⟩ := by
      have h := spinPartialSum_succ x (by omega : n - 1 < n)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    have hx_last : x ⟨n - 1, by omega⟩ = 0 := by
      simp only [x, show ¬(n - 1 < q) by omega, ↓reduceIte]
    linarith
  have hcond1 : 5 * A ≤ 2 * (N : ℝ) ^ 2 + 2 := by
    dsimp [A]
    have hdiff : (2 * (N : ℝ) ^ 2 + 2) - 5 * ((N : ℝ) * ((N : ℝ) + 1) / 3) =
        (((N : ℝ) - 2) * ((N : ℝ) - 3)) / 3 := by ring
    have hnn : 0 ≤ ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
      rcases eq_or_lt_of_le hN with rfl | hgt
      · norm_num
      · have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgt
        exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hmono_part : ∀ (f : Fin n → ℝ), (∀ i, 0 ≤ f i) → ∀ a b, a ≤ b → b ≤ n →
      spinPartialSum f a ≤ spinPartialSum f b := fun f hf a b hab hbn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, spinPartialSum_succ f (by omega)]
      linarith [ih (Nat.le_add_right a d) (by omega), hf ⟨a + d, by omega⟩]
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by
    dsimp only [w]; split_ifs
    · exact hx_nn _
    · exact le_rfl
    · exact hx_nn ⟨i.val - 1, by omega⟩
  have hy_le_w_3 : ∀ k : ℕ, k ≤ 3 → spinPartialSum y k ≤ spinPartialSum w k := by
    intro k hk; by_cases hq1 : q = 1
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
      · simp
      · have hx0 : ∑ j : Fin n, x j = x ⟨0, by omega⟩ := by
          refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun j _ hj ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          simp only [x, hq1, ite_eq_right_iff]; intro hj0
          exact False.elim (hj (Fin.ext_iff.mpr (by dsimp only; omega)))
        have h1 : spinPartialSum w 1 = x ⟨0, by omega⟩ := by
          rw [hw_part 1 (by omega), ite_eq_left_iff.mpr (by omega),
            spinPartialSum_succ x (by omega), spinPartialSum_zero, zero_add]
        have hw_ge := hmono_part w hw_nn 1 k hk1 (hk.trans hn3)
        have hy_le := hmono_part y hy_nn k n (hk.trans hn3) le_rfl
        rw [spinPartialSum_of_ge y le_rfl] at hy_le
        linarith [hsum_xy]
    · interval_cases k
      · simp
      · rw [hw_part 1 (by omega), ite_eq_left_iff.mpr (by omega), spinPartialSum_succ y (by omega),
          spinPartialSum_zero, zero_add, spinPartialSum_succ x (by omega), spinPartialSum_zero,
          zero_add]
        simp only [x, y, show (0 : ℕ) < q by omega, ↓reduceIte, Nat.sub_zero]
        rw [hv2N, hv0]; dsimp [A]; nlinarith
      · rw [hw_part 2 (by omega), ite_eq_left_iff.mpr (by omega), spinPartialSum_succ y (by omega),
          spinPartialSum_succ y (by omega), spinPartialSum_zero, zero_add,
          spinPartialSum_succ x (by omega), spinPartialSum_succ x (by omega), spinPartialSum_zero,
          zero_add]
        simp only [x, y, show (0 : ℕ) < q by omega, show (1 : ℕ) < q by omega, ↓reduceIte,
          Nat.sub_zero]
        rw [hv2N, hv2Nm1, hv0, hv1]; dsimp [A]; nlinarith
      · rw [hw_part 3 hn3, ite_eq_right_iff.mpr (by omega), spinPartialSum_succ y (by omega),
          spinPartialSum_succ y (by omega), spinPartialSum_succ y (by omega), spinPartialSum_zero,
          zero_add, spinPartialSum_succ x (by omega), spinPartialSum_succ x (by omega),
          spinPartialSum_zero, zero_add]
        simp only [x, y, show (0 : ℕ) < q by omega, show (1 : ℕ) < q by omega, ↓reduceIte,
          Nat.sub_zero]
        rw [hv2N, hv2Nm1, hv0, hv1]; linarith
  have hy_le_w : ∀ k : ℕ, k ≤ n → spinPartialSum y k ≤ spinPartialSum w k := fun k hk ↦ by
    by_cases hk3 : k ≤ 3
    · exact hy_le_w_3 k hk3
    · push Not at hk3; set m' := n - 3
      set z : Fin m' → ℝ := fun i ↦ x ⟨i.val + 2, by omega⟩
      set u : Fin m' → ℝ := fun i ↦ y ⟨i.val + 3, by omega⟩
      have hpart_z : ∀ r : ℕ, r ≤ m' →
          spinPartialSum w (r + 3) = spinPartialSum w 3 + spinPartialSum z r := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.succ_add, spinPartialSum_succ w (by omega), ih (Nat.le_of_succ_le hr),
            spinPartialSum_succ z (by omega), show w ⟨r + 3, by omega⟩ = z ⟨r, by omega⟩ by
              simp only [w, z, show ¬(r + 3 < 2) by omega, show r + 3 ≠ 2 by omega, ↓reduceIte]
              rfl]
          ring
      have hpart_u : ∀ r : ℕ, r ≤ m' →
          spinPartialSum y (r + 3) = spinPartialSum y 3 + spinPartialSum u r := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.succ_add, spinPartialSum_succ y (by omega), ih (Nat.le_of_succ_le hr),
            spinPartialSum_succ u (by omega)]
          simp only [u, y]; ring
      have htail_sum_eq : ∑ i : Fin m', u i =
          (spinPartialSum w 3 - spinPartialSum y 3) + ∑ i : Fin m', z i := by
        have h1 := hpart_z m' le_rfl; have h2 := hpart_u m' le_rfl
        have hm3 : m' + 3 = n := by omega
        rw [hm3, hw_eq_x_n, spinPartialSum_of_ge x le_rfl, spinPartialSum_of_ge z le_rfl] at h1
        rw [hm3, spinPartialSum_of_ge y le_rfl, spinPartialSum_of_ge u le_rfl] at h2; linarith
      have hstep_zu : ∀ i : ℕ, ∀ hi : i + 1 < m',
          z ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ u ⟨i, Nat.lt_of_succ_lt hi⟩ →
            z ⟨i + 1, hi⟩ ≤ u ⟨i + 1, hi⟩ := by
        intro i hi hle_i; by_cases hiq : i + 3 < q
        · have hi2q : i + 2 < q := by omega
          rcases Nat.even_or_odd i with ⟨b, hb⟩ | ⟨b, hb⟩
          · have hb' : i = 2 * b := by omega
            subst hb'
            have hz_eq : z ⟨2 * b + 1, hi⟩ = z ⟨2 * b, Nat.lt_of_succ_lt hi⟩ := by
              simp only [z, x, hi2q, hiq, ↓reduceIte, v]
              rw [show (2 * N - (2 * b + 1 + 2) + 1) / 2 = (2 * N - (2 * b + 2) + 1) / 2 by omega]
            have hu_eq : u ⟨2 * b + 1, hi⟩ = u ⟨2 * b, Nat.lt_of_succ_lt hi⟩ := by
              simp only [u, y, v]; rw [show (2 * b + 1 + 3 + 1) / 2 = (2 * b + 3 + 1) / 2 by omega]
            linarith
          · have hb' : i = 2 * b + 1 := by omega
            subst hb'; have hbq : 2 * b + 4 ≤ N := by omega
            have hstep_sq : v (2 * b + 1 + 1 + 3) - v (2 * b + 1 + 3) ≤
                v (2 * N - (2 * b + 1 + 2)) - v (2 * N - (2 * b + 1 + 3)) := by
              dsimp [v]
              rw [show (2 * b + 1 + 3 + 1) / 2 = b + 2 by omega,
                show (2 * b + 1 + 1 + 3 + 1) / 2 = b + 3 by omega,
                show (2 * N - (2 * b + 1 + 2) + 1) / 2 = N - b - 1 by omega,
                show (2 * N - (2 * b + 1 + 3) + 1) / 2 = N - b - 2 by omega,
                Nat.cast_sub (by omega : 1 ≤ N - b), Nat.cast_sub (by omega : b ≤ N),
                Nat.cast_sub (by omega : 2 ≤ N - b), Nat.cast_sub (by omega : b ≤ N)]
              have hb_real : 2 * (b : ℝ) + 4 ≤ (N : ℝ) := by exact_mod_cast hbq
              push_cast
              have hdiff_sq : (((N : ℝ) - (b : ℝ) - 1) ^ 2 - ((N : ℝ) - (b : ℝ) - 2) ^ 2) -
                  (((b : ℝ) + 3) ^ 2 - ((b : ℝ) + 2) ^ 2) =
                    2 * ((N : ℝ) - 2 * (b : ℝ) - 4) := by ring
              linarith
            have hz0 : z ⟨2 * b + 1, Nat.lt_of_succ_lt hi⟩ = v (2 * N - (2 * b + 1 + 2)) - A := by
              simp only [z, x, hi2q, ↓reduceIte]
            have hz1 : z ⟨2 * b + 1 + 1, hi⟩ = v (2 * N - (2 * b + 1 + 3)) - A := by
              simp only [z, x, hiq, ↓reduceIte]
            rw [hz0] at hle_i; rw [hz1]
            change v (2 * N - (2 * b + 1 + 2)) - A ≤ A - v (2 * b + 1 + 3) at hle_i
            change v (2 * N - (2 * b + 1 + 3)) - A ≤ A - v (2 * b + 1 + 1 + 3); linarith
        · simp only [z, u, x, y, hiq, ↓reduceIte, sub_nonneg]
          exact (hle_iff (i + 1 + 3) (by omega)).mpr (by omega)
      have hpart_zu := partialSum_le_of_step_cross
        (by linarith [hy_le_w_3 3 le_rfl]) htail_sum_eq.le hstep_zu
      rw [show k = (k - 3) + 3 by omega, hpart_u (k - 3) (by omega), hpart_z (k - 3) (by omega)]
      linarith [hpart_zu (k - 3) (by omega)]
  let M : ℝ := ∑ j : Fin n, x j
  have hkar := karamata_of_sorted_partialSum hx_anti hx_nn hy_anti hy_nn hsum_xy
    (fun k hk ↦ (hy_le_w k hk).trans (hw_le_x k hk))
    (fun i ↦ show x i ≤ M from
      Finset.single_le_sum (f := x) (fun _ _ ↦ hx_nn _) (Finset.mem_univ i))
    ((convexOn_pow (2 * m + 1)).subset (fun _ hx ↦ hx.1) (convex_Icc 0 M))
  rw [hsum_eq_v (fun u ↦ (3 * u - ((2 * N : ℝ) / 2) * ((2 * N : ℝ) / 2 + 1)) ^ (2 * m + 1))]
  have hfactor : ∑ r ∈ Finset.range (2 * N + 1),
      (3 * v r - ((2 * N : ℝ) / 2) * ((2 * N : ℝ) / 2 + 1)) ^ (2 * m + 1) =
      (3 : ℝ) ^ (2 * m + 1) *
        (∑ j : Fin n, x j ^ (2 * m + 1) - ∑ j : Fin n, y j ^ (2 * m + 1)) := by
    have hsplit_r : ∑ r ∈ Finset.range (2 * N + 1), (v r - A) ^ (2 * m + 1) =
        (∑ r ∈ Finset.range n, (v r - A) ^ (2 * m + 1)) +
          ∑ r ∈ Finset.Ico n (2 * N + 1), (v r - A) ^ (2 * m + 1) := by
      have hunion : Finset.range (2 * N + 1) = Finset.range n ∪ Finset.Ico n (2 * N + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 * N + 1)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hlow_y :
        ∑ r ∈ Finset.range n, (v r - A) ^ (2 * m + 1) = -∑ j : Fin n, y j ^ (2 * m + 1) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [y]; rw [show v j.val - A = -(A - v j.val) by ring, Odd.neg_pow ⟨m, rfl⟩]
    have hhigh_x : ∑ r ∈ Finset.Ico n (2 * N + 1), (v r - A) ^ (2 * m + 1) =
        ∑ j : Fin n, x j ^ (2 * m + 1) := by
      have hpt : ∀ j : Fin n, x j ^ (2 * m + 1) =
          if j.val < q then (v (2 * N - j.val) - A) ^ (2 * m + 1) else 0 := fun j ↦ by
        dsimp [x]; split_ifs <;> simp [zero_pow (by omega : 2 * m + 1 ≠ 0)]
      simp_rw [hpt]; exact (hbij_q (fun t ↦ t ^ (2 * m + 1))).symm
    have hpull : ∑ r ∈ Finset.range (2 * N + 1),
        (3 * v r - ((2 * N : ℝ) / 2) * ((2 * N : ℝ) / 2 + 1)) ^ (2 * m + 1) =
        (3 : ℝ) ^ (2 * m + 1) * ∑ r ∈ Finset.range (2 * N + 1), (v r - A) ^ (2 * m + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_pow]; congr 1; dsimp [A]; ring
    rw [hpull, hsplit_r, hlow_y, hhigh_x]; ring
  rw [hfactor]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hkar)

/-- For every half-integral spin $S = \text{twoS}/2 \ne 1$ (`1 ≤ twoS`, `twoS ≠ 2`) and every
`m : ℕ`, $\sum_{r=0}^{\text{twoS}} (3 (\text{spinVal}\ \text{twoS}\ r)^2 - S(S+1))^{2m+1} \ge 0$. -/
theorem sum_spin_odd_moment_nonneg {twoS : ℕ} (hS : 1 ≤ twoS) (hne2 : twoS ≠ 2) (m : ℕ) :
    0 ≤ ∑ r ∈ Finset.range (twoS + 1),
      (3 * (spinVal twoS r) ^ 2 - ((twoS : ℝ) / 2) * ((twoS : ℝ) / 2 + 1)) ^ (2 * m + 1) := by
  rcases Nat.even_or_odd twoS with ⟨N, hN⟩ | ⟨N, hN⟩
  · have h := sum_spin_odd_moment_nonneg_even (by omega : 2 ≤ N) m
    rw [show twoS = 2 * N by omega,
      show (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) by push_cast; ring]; exact h
  · subst hN
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · rw [show 2 * 0 + 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
        show 3 * (spinVal 1 0) ^ 2 - ((1 : ℕ) : ℝ) / 2 * (((1 : ℕ) : ℝ) / 2 + 1) = 0 by
          simp [spinVal]; ring,
        show 3 * (spinVal 1 1) ^ 2 - ((1 : ℕ) : ℝ) / 2 * (((1 : ℕ) : ℝ) / 2 + 1) = 0 by
          simp [spinVal]; ring,
        zero_pow (by omega), add_zero]
    · have h := sum_spin_odd_moment_nonneg_odd hN1 m
      rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega,
        show (((2 * N + 1 : ℕ) : ℝ)) = 2 * (N : ℝ) + 1 by push_cast; ring]; exact h

/-- For spin $S = 1$ (`twoS = 2`), the odd centered moments have the opposite sign:
$\sum_{r=0}^{2} (3 (\text{spinVal}\ 2\ r)^2 - 2)^{2m+1} \le 0$. -/
theorem sum_spinOne_odd_moment_nonpos (m : ℕ) :
    ∑ r ∈ Finset.range 3, (3 * (spinVal 2 r) ^ 2 - 2) ^ (2 * m + 1) ≤ 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show 3 * (spinVal 2 0) ^ 2 - 2 = 1 by simp [spinVal]; norm_num,
    show 3 * (spinVal 2 1) ^ 2 - 2 = -2 by simp [spinVal],
    show 3 * (spinVal 2 2) ^ 2 - 2 = 1 by simp [spinVal]; norm_num,
    one_pow, Odd.neg_pow ⟨m, rfl⟩ (2 : ℝ)]
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hpow; linarith

end OddMomentPositivity

/-! ### Corollaries 5.3, 5.4, and Theorem 3A.2 (Griffiths' Bound) -/

section CriticalTemperatureBounds

/-- For every half-integral spin $S \ne 1$ (`1 ≤ twoS`, `twoS ≠ 2`), the lower Wells threshold
$T_-(\tilde{\mu}_S)$ is canonical. -/
theorem isCanonicalLowerBound_normSpinMeasure {twoS : ℕ} (hS : 1 ≤ twoS) (hne2 : twoS ≠ 2) :
    IsCanonicalLowerBound (normSpinMeasure twoS) := by
  have hne : (twoS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ∫ x, x ^ 2 ∂(normSpinMeasure twoS) =
      (1 / 3 : ℝ) * (((twoS : ℝ) / 2 + 1) / ((twoS : ℝ) / 2)) := integral_sq_normSpinMeasure hS
  refine isCanonicalLowerBound_of_forall_odd_moment_nonneg
    (isEvenMeasure_normSpinMeasure twoS) (normSpinMeasure_support_subset hS)
    (normSpinMeasure_ne_dirac_zero hS) (by rw [hm2]; positivity) fun m ↦ ?_
  rw [integral_normSpinMeasure, hm2]
  have hterm : ∀ r : ℕ,
      (((2 / (twoS : ℝ)) * spinVal twoS r) ^ 2 -
          (1 / 3 : ℝ) * (((twoS : ℝ) / 2 + 1) / ((twoS : ℝ) / 2))) ^ (2 * m + 1) =
        ((2 / (twoS : ℝ)) ^ 2 / 3) ^ (2 * m + 1) *
          (3 * (spinVal twoS r) ^ 2 - ((twoS : ℝ) / 2) * ((twoS : ℝ) / 2 + 1)) ^ (2 * m + 1) :=
    fun r ↦ by rw [← mul_pow]; congr 1; field_simp [hne]
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_spin_odd_moment_nonneg hS hne2 m))

/-- Spin $S = 1$ (`twoS = 2`) fails to have a canonical lower bound. -/
theorem not_isCanonicalLowerBound_normSpinMeasure_two :
    ¬ IsCanonicalLowerBound (normSpinMeasure 2) := by
  rw [normSpinMeasure_two]; exact not_isCanonicalLowerBound_threePointMeasure_two_thirds

/-- Critical temperature lower bound for half-integral spin $S \ne 1$ (`1 ≤ twoS`, `twoS ≠ 2`):
$T_c(S) \ge (\frac{1}{3} + \frac{1}{3S}) T_c(1/2)$. -/
theorem criticalTemp_normSpinMeasure_ge {d twoS : ℕ} (hS : 1 ≤ twoS) (hne2 : twoS ≠ 2)
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    (hdecay : (highTempDecaySet J (normSpinMeasure twoS)).Nonempty) :
    (1 / 3 + 1 / (3 * ((twoS : ℝ) / 2))) * criticalTemp J (bernoulliMeasure 1) ≤
      criticalTemp J (normSpinMeasure twoS) := by
  have hne : (twoS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbound := criticalTemp_ge_second_moment_mul hJ (isEvenMeasure_normSpinMeasure twoS)
    (normSpinMeasure_support_subset hS) (normSpinMeasure_ne_dirac_zero hS)
    (isCanonicalLowerBound_normSpinMeasure hS hne2) hdecay
  rw [integral_sq_normSpinMeasure hS] at hbound
  have hcoeff : (1 / 3 : ℝ) * (((twoS : ℝ) / 2 + 1) / ((twoS : ℝ) / 2)) =
      1 / 3 + 1 / (3 * ((twoS : ℝ) / 2)) := by field_simp [hne]
  rwa [hcoeff] at hbound

/-- Critical temperature lower bound for spin $S = 1$ (`twoS = 2`):
$T_c(1) \ge \frac{1}{2} T_c(1/2)$. -/
theorem criticalTemp_normSpinMeasure_two_ge {d : ℕ}
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    (hdecay : (highTempDecaySet J (normSpinMeasure 2)).Nonempty) :
    (1 / 2 : ℝ) * criticalTemp J (bernoulliMeasure 1) ≤
      criticalTemp J (normSpinMeasure 2) := by
  have hbound := (criticalTemp_ge_wellsLowerThreshold_sq_mul hJ (isEvenMeasure_normSpinMeasure 2)
    (normSpinMeasure_support_subset (by omega : 1 ≤ 2))
    (normSpinMeasure_ne_dirac_zero (by omega : 1 ≤ 2)) hdecay).2
  have hT2 : wellsLowerThreshold (normSpinMeasure 2) = Real.sqrt (1 / 2) := by
    rw [normSpinMeasure_two, wellsLowerThreshold_threePointMeasure (by norm_num) (by norm_num),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by norm_num at h))]
  rw [hT2, Real.sq_sqrt (by norm_num)] at hbound; exact hbound

/-- Sharpened lower Wells threshold bound for half-odd-integer spin $S = k + 1/2$:
$\frac{k + 1}{2k + 1} \le T_-(\tilde{\mu}_{2k+1})$. -/
theorem wellsLowerThreshold_normSpinMeasure_odd_ge (k : ℕ) :
    ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ≤
      wellsLowerThreshold (normSpinMeasure (2 * k + 1)) := by
  have hS : 1 ≤ 2 * k + 1 := by omega
  have h2kp1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  set s : ℝ := ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)
  have hs_nonneg : 0 ≤ s := by positivity
  rw [← wellsDominatesReal_bernoulliMeasure_left_iff_le (isEvenMeasure_normSpinMeasure (2 * k + 1))
    (normSpinMeasure_support_subset hS) (normSpinMeasure_ne_dirac_zero hS) hs_nonneg,
    wellsDominatesReal_bernoulliMeasure_left_iff (isEvenMeasure_normSpinMeasure (2 * k + 1))
      (normSpinMeasure_support_subset hS) hs_nonneg]
  intro m; rw [integral_normSpinMeasure]; refine mul_nonneg (by positivity) ?_
  have hsplit : Finset.range ((2 * k + 1) + 1) =
      Finset.range (k + 1) ∪ Finset.Ico (k + 1) (2 * k + 2) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (2 * k + 2)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
  rw [hsplit, Finset.sum_union hdisj]
  let f : ℕ → ℝ := fun r ↦
    ((2 / ((2 * k + 1 : ℕ) : ℝ) * spinVal (2 * k + 1) r) ^ 2 - s ^ 2) ^ (2 * m + 1)
  have hsym : ∑ r ∈ Finset.Ico (k + 1) (2 * k + 2), f r = ∑ r ∈ Finset.range (k + 1), f r :=
    Finset.sum_bij (fun r _ ↦ (2 * k + 1) - r)
      (fun r hr ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        exact ⟨(2 * k + 1) - j, by simp; omega, by omega⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_Ico] at hr; dsimp [f]
        rw [spinVal_sub (by omega : r ≤ 2 * k + 1)]; congr 2; ring)
  rw [hsym, ← two_mul]; refine mul_nonneg (by norm_num) ?_
  have hpair : 2 * ∑ r ∈ Finset.range (k + 1), f r =
      ∑ r ∈ Finset.range (k + 1), (f r + f (k - r)) := by
    rw [Finset.sum_add_distrib, two_mul]
    refine congr_arg (fun t : ℝ ↦ (∑ r ∈ Finset.range (k + 1), f r) + t) ?_
    exact Finset.sum_bij (fun r _ ↦ k - r)
      (fun r hr ↦ by simp only [Finset.mem_range] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_range] at hr₁ hr₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr
        exact congr_arg f (Nat.sub_sub_self (by omega)).symm)
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range (k + 1), (f r + f (k - r)) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set a : ℝ := (2 / ((2 * k + 1 : ℕ) : ℝ) * spinVal (2 * k + 1) r) ^ 2 - s ^ 2
    set b : ℝ := (2 / ((2 * k + 1 : ℕ) : ℝ) * spinVal (2 * k + 1) (k - r)) ^ 2 - s ^ 2
    have hab : 0 ≤ a + b := by
      have hid : a + b = (2 * (2 * (r : ℝ) - (k : ℝ)) ^ 2) / (2 * (k : ℝ) + 1) ^ 2 := by
        dsimp [a, b, s, spinVal]; rw [Nat.cast_sub hr_le]; push_cast
        field_simp [h2kp1_pos.ne']; ring
      rw [hid]; positivity
    have hpow := (Odd.strictMono_pow ⟨m, rfl⟩).monotone (show -b ≤ a by linarith)
    rw [Odd.neg_pow ⟨m, rfl⟩] at hpow; dsimp [f]; linarith
  linarith

/-- Griffiths' sharpened critical temperature lower bound for half-odd-integer spin
$S = k + 1/2$: $\left(\frac{k+1}{2k+1}\right)^2 T_c(1/2) \le T_c(k + 1/2)$. -/
theorem griffiths_criticalTemp_odd_lower_bound {d : ℕ} (k : ℕ)
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    (hdecay : (highTempDecaySet J (normSpinMeasure (2 * k + 1))).Nonempty) :
    (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ 2 * criticalTemp J (normSpinMeasure 1) ≤
      criticalTemp J (normSpinMeasure (2 * k + 1)) := by
  have hS : 1 ≤ 2 * k + 1 := by omega
  have hbound := (criticalTemp_ge_wellsLowerThreshold_sq_mul hJ
    (isEvenMeasure_normSpinMeasure (2 * k + 1)) (normSpinMeasure_support_subset hS)
    (normSpinMeasure_ne_dirac_zero hS) hdecay).2
  have hsq : (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) ^ 2 ≤
      (wellsLowerThreshold (normSpinMeasure (2 * k + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (wellsLowerThreshold_normSpinMeasure_odd_ge k) 2
  rw [normSpinMeasure_one]
  exact (mul_le_mul_of_nonneg_right hsq (criticalTemp_nonneg J (bernoulliMeasure 1))).trans hbound

/-- Griffiths' critical temperature bounds for every half-integral spin $S = \text{twoS}/2$
(`1 ≤ twoS`): $\frac{1}{4} T_c(1/2) \le T_c(S) \le T_c(1/2)$. -/
theorem griffiths_criticalTemp_bounds {d twoS : ℕ} (hS : 1 ≤ twoS)
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    (hdecay : (highTempDecaySet J (normSpinMeasure twoS)).Nonempty) :
    (1 / 4 : ℝ) * criticalTemp J (normSpinMeasure 1) ≤ criticalTemp J (normSpinMeasure twoS) ∧
      criticalTemp J (normSpinMeasure twoS) ≤ criticalTemp J (normSpinMeasure 1) := by
  have hnn := criticalTemp_nonneg J (normSpinMeasure 1)
  have hdecay1 : (highTempDecaySet J (normSpinMeasure 1)).Nonempty := by
    rw [normSpinMeasure_one]
    exact (criticalTemp_ge_wellsLowerThreshold_sq_mul hJ (isEvenMeasure_normSpinMeasure twoS)
      (normSpinMeasure_support_subset hS) (normSpinMeasure_ne_dirac_zero hS) hdecay).1
  refine ⟨?_, ?_⟩
  · by_cases h2 : twoS = 2
    · subst h2; have h57 := criticalTemp_normSpinMeasure_two_ge hJ hdecay
      rw [← normSpinMeasure_one] at h57; linarith
    · have h55 := criticalTemp_normSpinMeasure_ge hS h2 hJ hdecay; rw [← normSpinMeasure_one] at h55
      have hpos : (0 : ℝ) < (twoS : ℝ) / 2 := by positivity
      have hcoeff : (1 / 4 : ℝ) ≤ 1 / 3 + 1 / (3 * ((twoS : ℝ) / 2)) := by
        linarith [show 0 ≤ 1 / (3 * ((twoS : ℝ) / 2)) by positivity]
      exact (mul_le_mul_of_nonneg_right hcoeff hnn).trans h55
  · have hup := (criticalTemp_le_wellsUpperThreshold_sq_mul hJ (isEvenMeasure_normSpinMeasure twoS)
      (normSpinMeasure_support_subset hS) (normSpinMeasure_ne_dirac_zero hS)
      (normSpinMeasure_one ▸ hdecay1)).2
    rwa [wellsUpperThreshold_normSpinMeasure hS, one_pow, one_mul, ← normSpinMeasure_one] at hup

/-- The canonical spin-$S$ prefactor improves Griffiths' lower bound `1 / 4` by a factor strictly
greater than `4 / 3` for every half-integral spin $S \ne 1$, and by `5 / 4` over Griffiths'
sharpened bound `4 / 9` at $S = 3 / 2$. -/
theorem criticalTemp_lower_factor_improvements {twoS : ℕ} (hS : 1 ≤ twoS) :
    (4 / 3 : ℝ) * (1 / 4 : ℝ) < 1 / 3 + 1 / (3 * ((twoS : ℝ) / 2)) ∧
      (1 / 3 + 1 / (3 * (((3 : ℕ) : ℝ) / 2))) =
        (5 / 4 : ℝ) * (((1 : ℝ) + 1) / (2 * 1 + 1)) ^ 2 := by
  have hpos : (0 : ℝ) < (twoS : ℝ) / 2 := by positivity
  exact ⟨by linarith [show 0 < 1 / (3 * ((twoS : ℝ) / 2)) by positivity], by norm_num⟩

end CriticalTemperatureBounds

end Papers.arxiv_2201_10128

end
