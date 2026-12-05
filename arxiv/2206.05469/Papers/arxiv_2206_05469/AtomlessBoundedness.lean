module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Athanasiou, "On the boundedness of
   certain generalized Hilbert operators in $\ell^p$", arXiv:2206.05469 (v1),
   https://arxiv.org/abs/2206.05469. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05469.Defs
public import Papers.arxiv_2206_05469.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Boundedness and Exact Operator Norm Without Endpoint Dirac Masses

This module formalizes the necessary and sufficient condition for boundedness on $\ell^p$
($1 \le p \le \infty$) and the exact operator-norm formula for the generalized Hilbert matrix
$\mathcal{C}^\mu$ associated with a finite positive Borel measure $\mu$ on $[0, 1]$ having no
Dirac masses at $0$ or $1$, under standard Lean axioms.

The test-sequence lower-bound engine on $(0, 1)$ and the $p = \infty$ characterization when
$\mu(\{1\}) = 0$ are formulated for general Borel measures so that they apply directly when
endpoint Dirac masses are present as well.

## Main declarations

* **Row-integral representations**:
  `tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral`,
  `tsum_ofReal_interiorHilbertMatrix_mul_eq_setLIntegral`,
  `summable_generalizedHilbertMatrix_mul`, `integrable_hilbertRowEval`,
  `tsum_generalizedHilbertMatrix_mul_eq_integral`, and
  `lpMatrixOp_generalizedHilbertMatrix_apply_eq_integral`.
* **Sufficiency and upper operator-norm bounds**:
  `isBoundedLpMatrixOp_top_of_lt_top`, `norm_lpMatrixOp_generalizedHilbertMatrix_top_le`,
  `isBoundedLpMatrixOp_of_generalizedHilbertNormENNReal_lt_top`, and
  `norm_lpMatrixOp_generalizedHilbertMatrix_le`.
* **Reusable lower-bound engine on $(0, 1)$ and at $p = \infty$**:
  `memℓp_rpow_neg_one_div_add`, `exists_nonneg_lp_test_seq_lower_bound`,
  `setLIntegral_Ioo_generalizedHilbertWeight_le_of_forall_Icc`,
  `setLIntegral_Ioo_generalizedHilbertWeight_le_opNorm`,
  `generalizedHilbertNormENNReal_top_le_opNorm`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff`, and
  `norm_lpMatrixOp_generalizedHilbertMatrix_top`.
* **Main boundedness characterization and exact norm without endpoint atoms**:
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_iff`,
  `norm_lpMatrixOp_generalizedHilbertMatrix`,
  `integrable_inv_one_sub_rpow_mul_rpow_iff`,
  `isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_integrable`,
  `generalizedHilbertNorm_eq_integral`,
  `norm_lpMatrixOp_generalizedHilbertMatrix_eq_integral`, and
  `norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_integral`.
* **Concrete non-degenerate witnesses**:
  `midpointUnitInterval`, `isBoundedLpMatrixOp_dirac_midpoint`,
  `norm_lpMatrixOp_dirac_midpoint`, `not_isBoundedLpMatrixOp_volume_one`, and
  `not_isBoundedLpMatrixOp_volume_top`.

## Source correspondence

* `main.tex`, Theorem 2.1 (lines 105–222):
  - Lines 154–157, 215–217 (Tonelli / dominated-convergence row representation): Section 1.
  - Lines 117–165, 212–218 (sufficiency and upper norm bound via countable Minkowski): Section 2.
  - Lines 166–210, 218–219 (power test-sequence lower-bound engine and necessity): Section 3.
  - Lines 105–108 (complete equivalence and exact Bochner-integral norm formula): Section 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_05469

/-! ### Section 1: Row-integral representation via Tonelli and dominated convergence -/

/-- When `μ {1} = 0`, almost every point `t ∈ [0, 1]` satisfies `(t : ℝ) < 1`. -/
theorem ae_lt_one_of_measure_singleton_one_eq_zero
    {μ : MeasureTheory.Measure unitInterval} (h1 : μ {(1 : unitInterval)} = 0) :
    ∀ᵐ t : unitInterval ∂μ, (t : ℝ) < 1 := by
  rw [ae_iff]
  have hset : {t : unitInterval | ¬ (t : ℝ) < 1} = {(1 : unitInterval)} := by
    ext t
    simp only [Set.mem_ofPred_eq, not_lt, mem_singleton_iff]
    exact ⟨fun ht ↦ Subtype.ext (le_antisymm (unitInterval.le_one t) ht), fun h ↦ h ▸ le_rfl⟩
  rwa [hset]

/-- When `μ {0} = 0` and `μ {1} = 0`, almost every point of `unitInterval` lies in `Set.Ioo 0 1`. -/
theorem ae_mem_Ioo_of_no_atoms
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0) :
    ∀ᵐ t : unitInterval ∂μ, t ∈ Set.Ioo (0 : unitInterval) 1 := by
  have hae0 : ∀ᵐ t : unitInterval ∂μ, (0 : unitInterval) < t := by
    rw [ae_iff]
    have hset : {t : unitInterval | ¬ (0 : unitInterval) < t} = {(0 : unitInterval)} := by
      ext t
      simp only [Set.mem_ofPred_eq, not_lt, mem_singleton_iff]
      exact ⟨fun ht ↦ le_antisymm ht t.2.1, fun h ↦ h ▸ le_rfl⟩
    rwa [hset]
  filter_upwards [hae0, ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht0 ht1
  exact ⟨ht0, ht1⟩

private theorem integrable_bernsteinKernel
    (μ : MeasureTheory.Measure unitInterval) [MeasureTheory.IsFiniteMeasure μ] (n m : ℕ) :
    MeasureTheory.Integrable (bernsteinKernel n m) μ :=
  (integrable_choose_one_sub_pow_mul_pow μ n m).congr
    (Eventually.of_forall fun t ↦ (bernsteinKernel_apply n m t).symm)

private theorem generalizedHilbertMatrix_eq_integral_bernsteinKernel
    (μ : MeasureTheory.Measure unitInterval) (n m : ℕ) :
    generalizedHilbertMatrix μ n m = ∫ t : unitInterval, bernsteinKernel n m t ∂μ := by
  rw [generalizedHilbertMatrix_eq_integral_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (bernsteinKernel_apply n m t).symm)

/-- Tonelli row-integral identity: for any finite measure `μ` on `[0, 1]` with `μ {1} = 0` and any
nonnegative sequence `a` belonging to `ℓ^p` (`0 ≤ p ≤ ∞`), the extended-real row series of
`generalizedHilbertMatrix μ` equals the Lebesgue integral of `hilbertRowEval a n`. -/
theorem tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0) {a : ℕ → ℝ} {p : ℝ≥0∞}
    (ha_lp : Memℓp a p) (ha0 : ∀ m, 0 ≤ a m) (n : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (generalizedHilbertMatrix μ n m * a m)) =
      ∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval a n t) ∂μ := by
  have hterm : ∀ m : ℕ, ENNReal.ofReal (generalizedHilbertMatrix μ n m * a m) =
      ∫⁻ t : unitInterval, ENNReal.ofReal (bernsteinKernel n m t * a m) ∂μ := fun m ↦ by
    rw [generalizedHilbertMatrix_eq_integral_bernsteinKernel, ← integral_mul_const]
    exact ofReal_integral_eq_lintegral_ofReal ((integrable_bernsteinKernel μ n m).mul_const (a m))
      (Eventually.of_forall fun t ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (ha0 m))
  simp_rw [hterm]
  rw [← MeasureTheory.lintegral_tsum fun m ↦
    ((measurable_bernsteinKernel n m).mul_const (a m)).ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
  rw [hilbertRowEval_apply,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (bernsteinKernel_nonneg n m t) (ha0 m))
      (summable_bernsteinKernel_mul_of_memℓp ha_lp n ht1)]

/-- Specialization of `tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral` to the interior
matrix `interiorHilbertMatrix μ` for an arbitrary finite Borel measure `μ` on `[0, 1]`. -/
theorem tsum_ofReal_interiorHilbertMatrix_mul_eq_setLIntegral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {a : ℕ → ℝ} {p : ℝ≥0∞} (ha_lp : Memℓp a p) (ha0 : ∀ m, 0 ≤ a m) (n : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (interiorHilbertMatrix μ n m * a m)) =
      ∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal (hilbertRowEval a n t) ∂μ := by
  rw [congrFun (interiorHilbertMatrix_eq_generalizedHilbertMatrix_restrict μ) n]
  exact tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral
    (restrict_Ioo_singleton_one μ) ha_lp ha0 n

private lemma memℓp_abs_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : lp (fun _ : ℕ ↦ ℝ) p) :
    Memℓp (fun m : ℕ ↦ |a m|) p := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [memℓp_infty_iff]
    exact ⟨‖a‖, Set.forall_mem_range.2 fun m ↦ by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a m⟩
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [memℓp_gen_iff hpr]
    simpa [Real.norm_eq_abs] using (lp.memℓp a).summable hpr

private lemma hilbertRowEval_nonneg_le_top_weight {a : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (ha0 : ∀ m, 0 ≤ a m) (n : ℕ) {t : unitInterval} (ht1 : (t : ℝ) < 1) :
    ENNReal.ofReal (hilbertRowEval a n t) ≤
      generalizedHilbertWeight ⊤ t * ENNReal.ofReal ‖a‖ := by
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hle : hilbertRowEval a n t ≤ (1 - (t : ℝ))⁻¹ * ‖a‖ := by
    rw [hilbertRowEval_apply, ← tsum_bernsteinKernel_right n ht1, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun m ↦ ?_)
      (summable_bernsteinKernel_mul_of_memℓp (lp.memℓp a) n ht1)
      ((summable_bernsteinKernel_right n ht1).mul_right ‖a‖)
    refine mul_le_mul_of_nonneg_left ?_ (bernsteinKernel_nonneg n m t)
    have hm := lp.norm_apply_le_norm ENNReal.top_ne_zero a m
    rwa [Real.norm_of_nonneg (ha0 m)] at hm
  calc
    ENNReal.ofReal (hilbertRowEval a n t)
      ≤ ENNReal.ofReal ((1 - (t : ℝ))⁻¹ * ‖a‖) := ENNReal.ofReal_le_ofReal hle
    _ = generalizedHilbertWeight ⊤ t * ENNReal.ofReal ‖a‖ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr h1t.le), generalizedHilbertWeight_top,
          ENNReal.ofReal_inv_of_pos h1t]

private lemma tsum_lintegral_hilbertRowEval_rpow_le
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {c : lp (fun _ : ℕ ↦ ℝ) p} (hc0 : ∀ k, 0 ≤ c k) :
    (∑' n : ℕ, (∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval c n t) ∂μ) ^ p.toReal) ^
        (1 / p.toReal) ≤
      generalizedHilbertNormENNReal μ p * ENNReal.ofReal ‖c‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hmink := lintegral_tsum_rpow_le (μ := μ) hpr1 (F := fun n t ↦
    ENNReal.ofReal (hilbertRowEval c n t)) fun n ↦
      (measurable_hilbertRowEval c n).ennreal_ofReal.aemeasurable
  have hc_sum : Summable (fun m : ℕ ↦ c m ^ p.toReal) :=
    ((lp.memℓp c).summable hpr0).congr fun m ↦ by rw [Real.norm_of_nonneg (hc0 m)]
  have hc_norm_eq : (∑' m : ℕ, c m ^ p.toReal) ^ (1 / p.toReal) = ‖c‖ := by
    rw [lp.norm_eq_tsum_rpow hpr0]
    exact congrArg (· ^ (1 / p.toReal))
      (tsum_congr fun m ↦ by rw [Real.norm_of_nonneg (hc0 m)])
  have hae_bound : ∀ᵐ t : unitInterval ∂μ,
      (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval c n t) ^ p.toReal) ^ (1 / p.toReal) ≤
        generalizedHilbertWeight p t * ENNReal.ofReal ‖c‖ := by
    filter_upwards [ae_mem_Ioo_of_no_atoms h0 h1] with t ht
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
    have hrow_nonneg : ∀ n, 0 ≤ hilbertRowEval c n t := fun n ↦ hilbertRowEval_nonneg hc0 n t
    have hrow_sum : Summable (fun n : ℕ ↦ hilbertRowEval c n t ^ p.toReal) := by
      have habs : Summable (fun m : ℕ ↦ |c m| ^ p.toReal) := by
        simpa only [abs_of_nonneg (hc0 _)] using hc_sum
      simpa only [abs_of_nonneg (hrow_nonneg _)] using
        summable_abs_hilbertRowEval_rpow hpr1 habs ht0 ht1
    have htsum_eq :
        (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval c n t) ^ p.toReal) =
          ENNReal.ofReal (∑' n : ℕ, hilbertRowEval c n t ^ p.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hrow_nonneg n) _) hrow_sum]
      exact tsum_congr fun n ↦ ENNReal.ofReal_rpow_of_nonneg (hrow_nonneg n) hpr0.le
    have hpt := tsum_hilbertRowEval_rpow_le_of_nonneg hpr1 hc0 hc_sum ht0 ht1
    have hS_nonneg : 0 ≤ ∑' n : ℕ, hilbertRowEval c n t ^ p.toReal :=
      tsum_nonneg fun n ↦ Real.rpow_nonneg (hrow_nonneg n) _
    have hC_nonneg : 0 ≤ ∑' m : ℕ, c m ^ p.toReal :=
      tsum_nonneg fun m ↦ Real.rpow_nonneg (hc0 m) _
    have hrpow_le :
        (∑' n : ℕ, hilbertRowEval c n t ^ p.toReal) ^ (1 / p.toReal) ≤
          (1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) * ‖c‖ := by
      refine (Real.rpow_le_rpow hS_nonneg hpt (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hC_nonneg, hc_norm_eq]
      congr 1
      have hden_pos : 0 < (1 - (t : ℝ)) ^ (p.toReal - 1) * (t : ℝ) := by positivity
      rw [one_div, Real.inv_rpow hden_pos.le, Real.mul_rpow (by positivity) ht0.le,
        ← Real.rpow_mul h1t.le]
      have hexp1 : (p.toReal - 1) * (1 / p.toReal) = 1 - p⁻¹.toReal := by
        rw [ENNReal.toReal_inv]; field_simp [hpr0.ne']
      have hexp2 : 1 / p.toReal = p⁻¹.toReal := by rw [ENNReal.toReal_inv, one_div]
      rw [hexp1, hexp2, one_div]
    rw [htsum_eq, ENNReal.ofReal_rpow_of_nonneg hS_nonneg (by positivity),
      generalizedHilbertWeight_of_mem_Ioo ht, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hrpow_le
  calc
    (∑' n : ℕ, (∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval c n t) ∂μ) ^ p.toReal) ^
        (1 / p.toReal)
      ≤ ∫⁻ t : unitInterval,
          (∑' n : ℕ, ENNReal.ofReal (hilbertRowEval c n t) ^ p.toReal) ^ (1 / p.toReal) ∂μ := hmink
    _ ≤ ∫⁻ t : unitInterval, generalizedHilbertWeight p t * ENNReal.ofReal ‖c‖ ∂μ :=
        lintegral_mono_ae hae_bound
    _ = generalizedHilbertNormENNReal μ p * ENNReal.ofReal ‖c‖ := by
        rw [lintegral_mul_const _ (measurable_generalizedHilbertWeight p),
          generalizedHilbertNormENNReal_def]

private lemma lintegral_hilbertRowEval_abs_lt_top
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    (∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval (fun m ↦ |a m|) n t) ∂μ) < ⊤ := by
  let a_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun m ↦ |a m|, memℓp_abs_of_lp a⟩
  rcases eq_or_ne p ⊤ with rfl | hptop
  · have hae : ∀ᵐ t : unitInterval ∂μ,
        ENNReal.ofReal (hilbertRowEval a_abs n t) ≤
          generalizedHilbertWeight ⊤ t * ENNReal.ofReal ‖a_abs‖ := by
      filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
      exact hilbertRowEval_nonneg_le_top_weight (fun m ↦ abs_nonneg (a m)) n ht1
    have hle : (∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval a_abs n t) ∂μ) ≤
        generalizedHilbertNormENNReal μ ⊤ * ENNReal.ofReal ‖a_abs‖ := by
      refine (lintegral_mono_ae hae).trans_eq ?_
      rw [lintegral_mul_const _ (measurable_generalizedHilbertWeight ⊤),
        generalizedHilbertNormENNReal_def]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hN ENNReal.ofReal_lt_top)
  · have hp1 : 1 ≤ p := Fact.out
    have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
    have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
    let g : ℕ → ℝ≥0∞ := fun k ↦
      (∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval a_abs k t) ∂μ) ^ p.toReal
    have hlt : (∑' k : ℕ, g k) ^ (1 / p.toReal) < ⊤ :=
      lt_of_le_of_lt
        (tsum_lintegral_hilbertRowEval_rpow_le h0 h1 hptop (c := a_abs)
          (fun m ↦ abs_nonneg (a m)))
        (ENNReal.mul_lt_top hN ENNReal.ofReal_lt_top)
    have hsingle :
        ∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval a_abs n t) ∂μ ≤
          (∑' k : ℕ, g k) ^ (1 / p.toReal) := by
      calc
        ∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval a_abs n t) ∂μ
          = (g n) ^ (1 / p.toReal) := by
              dsimp only [g]
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
        _ ≤ (∑' k : ℕ, g k) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow (le_tsum g n) (by positivity)
    exact lt_of_le_of_lt hsingle hlt

private lemma summable_of_tsum_ofReal_lt_top {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (h : (∑' m : ℕ, ENNReal.ofReal (f m)) < ⊤) : Summable f := by
  refine summable_of_sum_range_le (c := (∑' m : ℕ, ENNReal.ofReal (f m)).toReal) hf0 fun N ↦ ?_
  have hN : ENNReal.ofReal (∑ m ∈ Finset.range N, f m) ≤ ∑' m : ℕ, ENNReal.ofReal (f m) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hf0 m]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hN

/-- When `μ` has no Dirac masses at `0` or `1` and `generalizedHilbertNormENNReal μ p < ⊤`, every
row series `m ↦ generalizedHilbertMatrix μ n m * a m` is summable for `a ∈ ℓ^p`. -/
theorem summable_generalizedHilbertMatrix_mul
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    Summable (fun m : ℕ ↦ generalizedHilbertMatrix μ n m * a m) := by
  have hlt := lintegral_hilbertRowEval_abs_lt_top h0 h1 hN a n
  rw [← tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral h1
    (memℓp_abs_of_lp a) (fun m ↦ abs_nonneg (a m)) n] at hlt
  have habs : Summable (fun m : ℕ ↦ generalizedHilbertMatrix μ n m * |a m|) :=
    summable_of_tsum_ofReal_lt_top
      (fun m ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n m) (abs_nonneg (a m))) hlt
  refine Summable.of_norm_bounded habs fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (generalizedHilbertMatrix_nonneg μ n m)]

/-- When `μ` has no Dirac masses at `0` or `1` and `generalizedHilbertNormENNReal μ p < ⊤`, the row
function `hilbertRowEval a n` is `μ`-integrable for every `a ∈ ℓ^p` and `n : ℕ`. -/
theorem integrable_hilbertRowEval
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    MeasureTheory.Integrable (hilbertRowEval a n) μ := by
  refine ⟨(measurable_hilbertRowEval a n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hae : ∀ᵐ t : unitInterval ∂μ,
      ENNReal.ofReal ‖hilbertRowEval a n t‖ ≤
        ENNReal.ofReal (hilbertRowEval (fun m ↦ |a m|) n t) := by
    filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hilbertRowEval_apply, hilbertRowEval_apply]
    have hsum_norm : Summable (fun m : ℕ ↦ ‖bernsteinKernel n m t * a m‖) := by
      simpa only [Real.norm_eq_abs] using
        summable_abs_bernsteinKernel_mul_of_memℓp (lp.memℓp a) n ht1
    refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq (tsum_congr fun m ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_bernsteinKernel]
  exact lt_of_le_of_lt (lintegral_mono_ae hae) (lintegral_hilbertRowEval_abs_lt_top h0 h1 hN a n)

/-- Bochner row-integral representation: when `μ {0} = 0`, `μ {1} = 0`, and
`generalizedHilbertNormENNReal μ p < ⊤`, the row sum `∑' m, generalizedHilbertMatrix μ n m * a m`
equals `∫ t, hilbertRowEval a n t ∂μ` for every `a ∈ ℓ^p`. -/
theorem tsum_generalizedHilbertMatrix_mul_eq_integral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤)
    (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    (∑' m : ℕ, generalizedHilbertMatrix μ n m * a m) =
      ∫ t : unitInterval, hilbertRowEval a n t ∂μ := by
  let F : ℕ → unitInterval → ℝ := fun m t ↦ bernsteinKernel n m t * a m
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := fun m ↦
    (integrable_bernsteinKernel μ n m).mul_const (a m)
  have hF_norm_eq : ∀ m : ℕ,
      (∫ t : unitInterval, ‖F m t‖ ∂μ) = generalizedHilbertMatrix μ n m * |a m| := fun m ↦ by
    have hcongr : (fun t : unitInterval ↦ ‖F m t‖) =
        fun t : unitInterval ↦ bernsteinKernel n m t * |a m| := by
      ext t; dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_bernsteinKernel]
    rw [hcongr, integral_mul_const, generalizedHilbertMatrix_eq_integral_bernsteinKernel]
  have hF_sum : Summable (fun m : ℕ ↦ ∫ t : unitInterval, ‖F m t‖ ∂μ) := by
    simp_rw [hF_norm_eq]
    let a_abs : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun m ↦ |a m|, memℓp_abs_of_lp a⟩
    exact summable_generalizedHilbertMatrix_mul h0 h1 hN a_abs n
  have hterm : ∀ m : ℕ, generalizedHilbertMatrix μ n m * a m = ∫ t : unitInterval, F m t ∂μ :=
    fun m ↦ by
      dsimp only [F]
      rw [integral_mul_const, generalizedHilbertMatrix_eq_integral_bernsteinKernel]
  simp_rw [hterm]
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (hilbertRowEval_apply a n t).symm)

/-! ### Section 2: Sufficiency and upper operator-norm bound -/

private theorem exists_isBoundedLpMatrixOp_top_of_lt_top
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (hN : generalizedHilbertNormENNReal μ ⊤ < ⊤) :
    ∃ h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤,
      ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ ≤ generalizedHilbertNorm μ ⊤ := by
  refine isBoundedLpMatrixOp_of_nonneg (generalizedHilbertMatrix_nonneg μ)
    (generalizedHilbertNorm_nonneg μ ⊤) fun c hc0 ↦ ?_
  have hrow_bound : ∀ n : ℕ,
      (∑' k : ℕ, ENNReal.ofReal (generalizedHilbertMatrix μ n k * c k)) ≤
        generalizedHilbertNormENNReal μ ⊤ * ENNReal.ofReal ‖c‖ := fun n ↦ by
    rw [tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral h1 (lp.memℓp c) hc0 n]
    have hae : ∀ᵐ t : unitInterval ∂μ,
        ENNReal.ofReal (hilbertRowEval c n t) ≤
          generalizedHilbertWeight ⊤ t * ENNReal.ofReal ‖c‖ := by
      filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
      exact hilbertRowEval_nonneg_le_top_weight hc0 n ht1
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [lintegral_mul_const _ (measurable_generalizedHilbertWeight ⊤),
      generalizedHilbertNormENNReal_def]
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦ generalizedHilbertMatrix μ n k * c k) := fun n ↦
    summable_of_tsum_ofReal_lt_top
      (fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k))
      (lt_of_le_of_lt (hrow_bound n) (ENNReal.mul_lt_top hN ENNReal.ofReal_lt_top))
  have hval_le : ∀ n : ℕ,
      (∑' k : ℕ, generalizedHilbertMatrix μ n k * c k) ≤ generalizedHilbertNorm μ ⊤ * ‖c‖ :=
    fun n ↦ by
      have hofReal :
          ENNReal.ofReal (∑' k : ℕ, generalizedHilbertMatrix μ n k * c k) ≤
            ENNReal.ofReal (generalizedHilbertNorm μ ⊤ * ‖c‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k)) (hsum n),
          ENNReal.ofReal_mul (generalizedHilbertNorm_nonneg μ ⊤),
          ofReal_generalizedHilbertNorm hN.ne]
        exact hrow_bound n
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (generalizedHilbertNorm_nonneg μ ⊤) (norm_nonneg c))).mp hofReal
  have hmem : Memℓp (fun n : ℕ ↦ ∑' k : ℕ, generalizedHilbertMatrix μ n k * c k) ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨generalizedHilbertNorm μ ⊤ * ‖c‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg
      (tsum_nonneg fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k))]
    exact hval_le n
  refine ⟨hsum, hmem, lp.norm_le_of_forall_le
    (mul_nonneg (generalizedHilbertNorm_nonneg μ ⊤) (norm_nonneg c)) fun n ↦ ?_⟩
  change ‖∑' k : ℕ, generalizedHilbertMatrix μ n k * c k‖ ≤ generalizedHilbertNorm μ ⊤ * ‖c‖
  rw [Real.norm_of_nonneg
    (tsum_nonneg fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k))]
  exact hval_le n

/-- At `p = ⊤`, if `μ {1} = 0` and `generalizedHilbertNormENNReal μ ⊤ < ⊤`, then
`generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^∞` (even if `μ {0} ≠ 0`). -/
theorem isBoundedLpMatrixOp_top_of_lt_top
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (hN : generalizedHilbertNormENNReal μ ⊤ < ⊤) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ :=
  (exists_isBoundedLpMatrixOp_top_of_lt_top h1 hN).1

/-- At `p = ⊤`, if `μ {1} = 0` and `generalizedHilbertNormENNReal μ ⊤ < ⊤`, the operator norm of
`generalizedHilbertMatrix μ` on `ℓ^∞` is at most `generalizedHilbertNorm μ ⊤`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_top_le
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤)
    (hN : generalizedHilbertNormENNReal μ ⊤ < ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ ≤ generalizedHilbertNorm μ ⊤ :=
  (exists_isBoundedLpMatrixOp_top_of_lt_top h1 hN).2

private theorem exists_isBoundedLpMatrixOp_of_lt_top
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤) :
    ∃ h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p,
      ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ ≤ generalizedHilbertNorm μ p := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact exists_isBoundedLpMatrixOp_top_of_lt_top h1 hN
  · have hp1 : 1 ≤ p := Fact.out
    have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
    have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
    refine isBoundedLpMatrixOp_of_nonneg (generalizedHilbertMatrix_nonneg μ)
      (generalizedHilbertNorm_nonneg μ p) fun c hc0 ↦ ?_
    let I : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ t : unitInterval, ENNReal.ofReal (hilbertRowEval c n t) ∂μ
    have hI_eq : ∀ n : ℕ,
        (∑' k : ℕ, ENNReal.ofReal (generalizedHilbertMatrix μ n k * c k)) = I n :=
      fun n ↦ tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral h1 (lp.memℓp c) hc0 n
    have hmink : (∑' n : ℕ, (I n) ^ p.toReal) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (generalizedHilbertNorm μ p * ‖c‖) := by
      refine (tsum_lintegral_hilbertRowEval_rpow_le h0 h1 hptop hc0).trans_eq ?_
      rw [ENNReal.ofReal_mul (generalizedHilbertNorm_nonneg μ p),
        ofReal_generalizedHilbertNorm hN.ne]
    have htsum_rpow_le :
        (∑' n : ℕ, (I n) ^ p.toReal) ≤
          ENNReal.ofReal ((generalizedHilbertNorm μ p * ‖c‖) ^ p.toReal) := by
      have hbound0 : 0 ≤ generalizedHilbertNorm μ p * ‖c‖ :=
        mul_nonneg (generalizedHilbertNorm_nonneg μ p) (norm_nonneg c)
      calc
        (∑' n : ℕ, (I n) ^ p.toReal)
          = ((∑' n : ℕ, (I n) ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr0.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal (generalizedHilbertNorm μ p * ‖c‖)) ^ p.toReal :=
              ENNReal.rpow_le_rpow hmink hpr0.le
        _ = ENNReal.ofReal ((generalizedHilbertNorm μ p * ‖c‖) ^ p.toReal) :=
              ENNReal.ofReal_rpow_of_nonneg hbound0 hpr0.le
    have hI_lt : ∀ n : ℕ, I n < ⊤ := fun n ↦ by
      have hle : I n ≤ (∑' k : ℕ, (I k) ^ p.toReal) ^ (1 / p.toReal) := by
        calc
          I n = ((I n) ^ p.toReal) ^ (1 / p.toReal) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
          _ ≤ (∑' k : ℕ, (I k) ^ p.toReal) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow (le_tsum (fun k : ℕ ↦ (I k) ^ p.toReal) n) (by positivity)
      exact lt_of_le_of_lt hle (lt_of_le_of_lt hmink ENNReal.ofReal_lt_top)
    have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦ generalizedHilbertMatrix μ n k * c k) := fun n ↦ by
      refine summable_of_tsum_ofReal_lt_top
        (fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k)) ?_
      rw [hI_eq n]; exact hI_lt n
    let d : ℕ → ℝ := fun n ↦ ∑' k : ℕ, generalizedHilbertMatrix μ n k * c k
    have hd0 : ∀ n : ℕ, 0 ≤ d n := fun n ↦
      tsum_nonneg fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k)
    have hd_ofReal : ∀ n : ℕ, ENNReal.ofReal (d n ^ p.toReal) = (I n) ^ p.toReal := fun n ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (hd0 n) hpr0.le, ← hI_eq n,
        ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (hc0 k)) (hsum n)]
    have hd_sum : Summable (fun n : ℕ ↦ d n ^ p.toReal) := by
      refine summable_of_tsum_ofReal_lt_top (fun n ↦ Real.rpow_nonneg (hd0 n) _) ?_
      simp_rw [hd_ofReal]
      exact lt_of_le_of_lt htsum_rpow_le ENNReal.ofReal_lt_top
    have hmem : Memℓp d p := by
      rw [memℓp_gen_iff hpr0]
      exact hd_sum.congr fun n ↦ by rw [Real.norm_of_nonneg (hd0 n)]
    refine ⟨hsum, hmem, ?_⟩
    rw [lp.norm_eq_tsum_rpow hpr0]
    have hnorm_congr : (∑' n : ℕ, ‖d n‖ ^ p.toReal) = ∑' n : ℕ, d n ^ p.toReal :=
      tsum_congr fun n ↦ by rw [Real.norm_of_nonneg (hd0 n)]
    change (∑' n : ℕ, ‖d n‖ ^ p.toReal) ^ (1 / p.toReal) ≤ generalizedHilbertNorm μ p * ‖c‖
    rw [hnorm_congr]
    have hofReal :
        ENNReal.ofReal ((∑' n : ℕ, d n ^ p.toReal) ^ (1 / p.toReal)) ≤
          ENNReal.ofReal (generalizedHilbertNorm μ p * ‖c‖) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (tsum_nonneg fun n ↦ Real.rpow_nonneg (hd0 n) _) (by positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hd0 n) _) hd_sum]
      simp_rw [hd_ofReal]
      exact hmink
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (generalizedHilbertNorm_nonneg μ p) (norm_nonneg c))).mp hofReal

/-- Sufficiency of finiteness of `generalizedHilbertNormENNReal μ p` for boundedness of
`generalizedHilbertMatrix μ` on `ℓ^p` ($1 \le p \le \infty$) when `μ {0} = 0` and `μ {1} = 0`. -/
theorem isBoundedLpMatrixOp_of_generalizedHilbertNormENNReal_lt_top
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hN : generalizedHilbertNormENNReal μ p < ⊤) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p :=
  (exists_isBoundedLpMatrixOp_of_lt_top h0 h1 hN).1

/-- Upper operator-norm bound `‖C^μ‖_{ℓ^p → ℓ^p} ≤ generalizedHilbertNorm μ p` when `μ {0} = 0`,
`μ {1} = 0`, and `generalizedHilbertNormENNReal μ p < ⊤`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_le
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p)
    (hN : generalizedHilbertNormENNReal μ p < ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ ≤ generalizedHilbertNorm μ p :=
  (exists_isBoundedLpMatrixOp_of_lt_top h0 h1 hN).2

/-- When `μ {0} = 0`, `μ {1} = 0`, and `generalizedHilbertNormENNReal μ p < ⊤`, each coordinate of
`lpMatrixOp (generalizedHilbertMatrix μ) p h a` equals the Bochner integral of `hilbertRowEval a n`.
-/
theorem lpMatrixOp_generalizedHilbertMatrix_apply_eq_integral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p)
    (hN : generalizedHilbertNormENNReal μ p < ⊤) (a : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    lpMatrixOp (generalizedHilbertMatrix μ) p h a n =
      ∫ t : unitInterval, hilbertRowEval a n t ∂μ := by
  rw [lpMatrixOp_apply, tsum_generalizedHilbertMatrix_mul_eq_integral h0 h1 hN a n]

/-! ### Section 3: Reusable test-sequence lower-bound engine on `(0, 1)` and at `p = ⊤` -/

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-s)) := by
  refine ((Real.summable_one_div_nat_add_rpow 1 s).mpr hs).congr fun m ↦ ?_
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [abs_of_pos hm, one_div, Real.rpow_neg hm.le]

/-- For `1 ≤ p` and `0 < ε`, the power test sequence `m ↦ (m + 1) ^ (-(1 / p + ε))` belongs to
`ℓ^p` (`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`). -/
theorem memℓp_rpow_neg_one_div_add {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    Memℓp (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 / p + ε))) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [memℓp_gen_iff (by rw [htoReal]; exact hp0), htoReal]
  have hs : 1 < 1 + p * ε := by nlinarith
  refine (summable_nat_add_one_rpow_neg hs).congr fun m ↦ ?_
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le]
  congr 1
  field_simp [hp0.ne']

private lemma one_div_two_mul_sub_le_tsum_rpow_neg {s : ℝ} (hs : 1 < s) :
    1 / (2 * (s - 1)) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s)) := summable_nat_add_one_rpow_neg hs
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - s)
  have hstep : ∀ n : ℕ,
      g ((n : ℝ) + 1) - g (((n + 1 : ℕ) : ℝ) + 1) ≤ (s - 1) * ((n : ℝ) + 1) ^ (-s) := fun n ↦ by
    set a : ℝ := (n : ℝ) + 1
    have ha : 0 < a := by positivity
    have hcont : ContinuousOn g (Icc a (a + 1)) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'
    have hderiv : ∀ x ∈ Ioo a (a + 1), HasDerivAt g ((1 - s) * x ^ (-s)) x := fun x hx ↦ by
      have hd := Real.hasDerivAt_rpow_const (x := x) (p := 1 - s) (Or.inl (ha.trans hx.1).ne')
      have hexp : 1 - s - 1 = -s := by ring
      rwa [hexp] at hd
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ (1 - s) * x ^ (-s))
      (lt_add_one a) hcont hderiv
    have hdiff : g a - g (a + 1) = (s - 1) * ξ ^ (-s) := by
      have hba : a + 1 - a = 1 := by ring
      rw [hba, div_one] at hslope; linarith
    have hξ_le : ξ ^ (-s) ≤ a ^ (-s) := by
      have hξ0 : 0 < ξ := ha.trans hξ.1
      rw [Real.rpow_neg hξ0.le, Real.rpow_neg ha.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hξ.1.le hs0.le)
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = a + 1 := by dsimp only [a]; push_cast; ring
    rw [hcast, hdiff]
    exact mul_le_mul_of_nonneg_left hξ_le hs1.le
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / (s - 1))⌉₊
  have hM_ge : (2 : ℝ) ^ (1 / (s - 1)) ≤ (M : ℝ) + 1 :=
    le_trans (Nat.le_ceil _) (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hM_rpow : (2 : ℝ) ≤ ((M : ℝ) + 1) ^ (s - 1) := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / (s - 1))) ^ (s - 1) := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hs1.ne', Real.rpow_one]
      _ ≤ ((M : ℝ) + 1) ^ (s - 1) := Real.rpow_le_rpow (by positivity) hM_ge hs1.le
  have hM_inv : g ((M : ℝ) + 1) ≤ 1 / 2 := by
    dsimp only [g]
    have hM1 : 0 < (M : ℝ) + 1 := by positivity
    have hexp : 1 - s = -(s - 1) := by ring
    rw [hexp, Real.rpow_neg hM1.le, one_div]
    exact inv_anti₀ zero_lt_two hM_rpow
  have htele : 1 - g ((M : ℝ) + 1) ≤ (s - 1) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
    have hsum_sub :
        (∑ n ∈ Finset.range M, (g ((n : ℝ) + 1) - g (((n + 1 : ℕ) : ℝ) + 1))) =
          1 - g ((M : ℝ) + 1) := by
      simpa [g] using Finset.sum_range_sub' (fun n : ℕ ↦ g ((n : ℝ) + 1)) M
    calc
      1 - g ((M : ℝ) + 1)
        = ∑ n ∈ Finset.range M, (g ((n : ℝ) + 1) - g (((n + 1 : ℕ) : ℝ) + 1)) := hsum_sub.symm
      _ ≤ ∑ n ∈ Finset.range M, (s - 1) * ((n : ℝ) + 1) ^ (-s) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = (s - 1) * ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (-s) := (Finset.mul_sum _ _ _).symm
      _ ≤ (s - 1) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) :=
          mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum (Finset.range M) fun n _ ↦ by positivity) hs1.le
  rw [div_le_iff₀ (by positivity : 0 < 2 * (s - 1))]
  nlinarith

/-- Reusable test-sequence lower-bound engine on `(0, 1)`: for any Borel measure `μ` on `[0, 1]`,
any `1 ≤ p < ∞`, any `0 < δ < 1 / 2`, and any `0 < η < 1`, there exists an entrywise positive
sequence `a ∈ ℓ^p` (`‖a‖ ≠ 0`) whose `(0, 1)` row-kernel integrals recover at least
`(1 - η) ^ 3` of the compactly supported weight integral on `[δ, 1 - δ]`. -/
theorem exists_nonneg_lp_test_seq_lower_bound
    {μ : MeasureTheory.Measure unitInterval} {p : ℝ} (hp : 1 ≤ p)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      (∀ m, 0 < a m) ∧ ‖a‖ ≠ 0 ∧
      ENNReal.ofReal ((1 - η) ^ 3) *
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
            generalizedHilbertWeight (ENNReal.ofReal p) t
          else 0 ∂μ) *
        ENNReal.ofReal ‖a‖ ≤
      (∑' n : ℕ,
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          ENNReal.ofReal (hilbertRowEval a n t) ∂μ) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hneg_logδ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ0 (by linarith))
  let c : ℝ := 2 / η
  have hc : 0 < c := div_pos zero_lt_two hη0
  let N : ℕ := max ⌈c / δ⌉₊ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := min (1 / (2 * p)) (min (η / (-Real.log δ)) (η / (2 * p * (N : ℝ))))
  have hε0 : 0 < ε := by
    have hN_r : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    exact lt_min (by positivity) (lt_min (div_pos hη0 hneg_logδ) (by positivity))
  have hε_le_p : ε ≤ 1 / (2 * p) := min_le_left _ _
  have hε_le_log : ε ≤ η / (-Real.log δ) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_tail : ε ≤ η / (2 * p * (N : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  let w : ℝ := 1 / p + ε
  have hw0 : 0 < w := by positivity
  have hw_le2 : w ≤ 2 := by
    have h1p_le1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp0.le
    have hε_le1 : ε ≤ 1 := hε_le_p.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    dsimp only [w]; linarith
  let a : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
    ⟨fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-w), memℓp_rpow_neg_one_div_add hp hε0⟩
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ Real.rpow_pos_of_pos (by positivity) (-w)
  have hnorm_ne0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
    (ha_pos 0).ne' (by simp [h0])
  have hfac1 : 1 - η ≤ (1 + 1 / c) ^ (-w) := by
    have h1c_eq : 1 / c = η / 2 := by dsimp only [c]; field_simp [hη0.ne']
    have h1c_pos : 0 < 1 + 1 / c := by positivity
    have hsq : 1 - η ≤ (1 + 1 / c) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg h1c_pos.le, Real.rpow_ofNat, inv_eq_one_div,
        le_div_iff₀ (pow_pos h1c_pos 2), h1c_eq]
      have hcubic : (1 - η) * (1 + η / 2) ^ 2 = 1 - 3 / 4 * η ^ 2 - 1 / 4 * (η * η ^ 2) := by
        ring
      linarith [sq_nonneg η, mul_nonneg hη0.le (sq_nonneg η)]
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos one_pos hc])
      (by linarith))
  have hδ_eps : 1 - η ≤ δ ^ ε := by
    have hexp : ε * (-Real.log δ) ≤ η := (le_div_iff₀ hneg_logδ).mp hε_le_log
    calc
      1 - η ≤ Real.log δ * ε + 1 := by linarith
      _ ≤ Real.exp (Real.log δ * ε) := Real.add_one_le_exp _
      _ = δ ^ ε := (Real.rpow_def_of_pos hδ0 ε).symm
  have hfac2 : ∀ t : unitInterval, δ ≤ (t : ℝ) → (t : ℝ) ≤ 1 - δ →
      (1 - η) * (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p))) ≤
        (1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w) := fun t ht_lo ht_hi ↦ by
    have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le hδ0 ht_lo
    have h1t : 0 < 1 - (t : ℝ) := by linarith
    have h1t_eps : δ ^ ε ≤ (1 - (t : ℝ)) ^ ε := Real.rpow_le_rpow hδ0.le (by linarith) hε0.le
    have ht_neg_eps : 1 ≤ (t : ℝ) ^ (-ε) := by
      rw [Real.rpow_neg ht0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos ht0 ε)).mpr
        (Real.rpow_le_one ht0.le (unitInterval.le_one t) hε0.le)
    have hprod_eps : 1 - η ≤ (1 - (t : ℝ)) ^ ε * (t : ℝ) ^ (-ε) :=
      hδ_eps.trans ((by linarith : δ ^ ε ≤ (1 - (t : ℝ)) ^ ε * 1).trans
        (mul_le_mul_of_nonneg_left ht_neg_eps (Real.rpow_nonneg h1t.le ε)))
    have hw_split :
        (1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w) =
          (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p))) *
            ((1 - (t : ℝ)) ^ ε * (t : ℝ) ^ (-ε)) := by
      have hexp1 : w - 1 = -(1 - 1 / p) + ε := by dsimp only [w]; ring
      have hexp2 : -w = -(1 / p) + (-ε) := by dsimp only [w]; ring
      rw [hexp1, hexp2, Real.rpow_add h1t, Real.rpow_add ht0, Real.rpow_neg h1t.le,
        Real.rpow_neg ht0.le, one_div (_ * _), mul_inv_rev]
      ring
    rw [hw_split, mul_comm (1 - η)]
    exact mul_le_mul_of_nonneg_left hprod_eps (by positivity)
  let s : ℝ := p * w
  have hs_eq : s = 1 + p * ε := by dsimp only [s, w]; field_simp [hp0.ne']
  have hs1 : 1 < s := by rw [hs_eq]; nlinarith
  have hap_eq : ∀ m : ℕ, a m ^ p = ((m : ℝ) + 1) ^ (-s) := fun m ↦ by
    change (((m : ℝ) + 1) ^ (-w)) ^ p = ((m : ℝ) + 1) ^ (-s)
    rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp only [s]; ring
  have hap_sum : Summable (fun m : ℕ ↦ a m ^ p) := by
    simp_rw [hap_eq]; exact summable_nat_add_one_rpow_neg hs1
  have htail_sum : Summable (fun k : ℕ ↦ a (k + N) ^ p) := (summable_nat_add_iff N).mpr hap_sum
  have hfac3 : (1 - η) * (∑' m : ℕ, a m ^ p) ≤ ∑' k : ℕ, a (k + N) ^ p := by
    have htotal_ge : 1 / (2 * p * ε) ≤ ∑' m : ℕ, a m ^ p := by
      simp_rw [hap_eq]
      have h := one_div_two_mul_sub_le_tsum_rpow_neg hs1
      have hsub : 2 * (s - 1) = 2 * p * ε := by rw [hs_eq]; ring
      rwa [hsub] at h
    have hprefix_le : (∑ m ∈ Finset.range N, a m ^ p) ≤ (N : ℝ) := by
      refine (Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (by simp : ∑ _ ∈ Finset.range N, (1 : ℝ) = _)
      rw [hap_eq, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
    have hN_le_η : (N : ℝ) ≤ η * (1 / (2 * p * ε)) := by
      have hpos : 0 < 2 * p * (N : ℝ) := by
        have hN_r : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos; positivity
      have h1 : 2 * p * (N : ℝ) * ε ≤ η := by linarith [(le_div_iff₀ hpos).mp hε_le_tail]
      rw [mul_one_div, le_div_iff₀ (by positivity : 0 < 2 * p * ε)]
      linarith
    linarith [hap_sum.sum_add_tsum_nat_add N, mul_le_mul_of_nonneg_left htotal_ge hη0.le]
  set J : ℝ≥0∞ :=
    ∫⁻ t in Set.Ioo (0 : unitInterval) 1,
      if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
        generalizedHilbertWeight (ENNReal.ofReal p) t
      else 0 ∂μ
  let f_ind : unitInterval → ℝ≥0∞ := fun t ↦
    if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
      generalizedHilbertWeight (ENNReal.ofReal p) t
    else 0
  have hf_meas : Measurable f_ind :=
    Measurable.ite
      ((measurableSet_Ici.preimage measurable_subtype_coe).inter
        (measurableSet_Iic.preimage measurable_subtype_coe))
      (measurable_generalizedHilbertWeight _) measurable_const
  have hrow_ge : ∀ k : ℕ,
      ENNReal.ofReal ((1 - η) ^ 2 * a (k + N)) * J ≤
        ∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal (hilbertRowEval a (k + N) t) ∂μ := by
    intro k
    set n : ℕ := k + N
    have hn_ge : N ≤ n := Nat.le_add_left N k
    have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn_ge
    have hcn_le_δ : c / (n : ℝ) ≤ δ := by
      have hceil : c / δ ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left ⌈c / δ⌉₊ 1)
      have hn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
      have h1 : c ≤ δ * (N : ℝ) := by linarith [(div_le_iff₀ hδ0).mp hceil]
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by nlinarith [hδ0])
    rw [← lintegral_const_mul _ hf_meas]
    refine setLIntegral_mono (measurable_hilbertRowEval a n).ennreal_ofReal fun t ht ↦ ?_
    dsimp only [f_ind]
    split_ifs with htδ
    · rw [generalizedHilbertWeight_ofReal_of_mem_Ioo hp ht,
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (ha_pos n).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht1 : (t : ℝ) < 1 := ht.2
      have hrow_pt := rpow_mul_le_hilbertRowEval_of_div_le hw0 hc hn_pos
        (hcn_le_δ.trans htδ.1) ht1
      have hw_nonneg : 0 ≤ (1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w) :=
        mul_nonneg (Real.rpow_nonneg (unitInterval.one_sub_nonneg t) _)
          (Real.rpow_nonneg (unitInterval.nonneg t) _)
      calc
        (1 - η) ^ 2 * a n * (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p)))
          = (1 - η) * a n *
              ((1 - η) * (1 / ((1 - (t : ℝ)) ^ (1 - 1 / p) * (t : ℝ) ^ (1 / p)))) := by ring
        _ ≤ (1 - η) * a n * ((1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w)) :=
            mul_le_mul_of_nonneg_left (hfac2 t htδ.1 htδ.2) (by positivity [(ha_pos n).le])
        _ = ((1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w)) * (1 - η) * a n := by ring
        _ ≤ ((1 - (t : ℝ)) ^ (w - 1) * (t : ℝ) ^ (-w)) * (1 + 1 / c) ^ (-w) * a n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac1 hw_nonneg) (ha_pos n).le
        _ ≤ hilbertRowEval a n t := hrow_pt
    · simp
  have hrpow_ge : ∀ k : ℕ,
      (ENNReal.ofReal ((1 - η) ^ 2) * J) ^ p * ENNReal.ofReal (a (k + N) ^ p) ≤
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          ENNReal.ofReal (hilbertRowEval a (k + N) t) ∂μ) ^ p := fun k ↦ by
    refine le_trans ?_ (ENNReal.rpow_le_rpow (hrow_ge k) hp0.le)
    rw [← ENNReal.ofReal_rpow_of_nonneg (ha_pos (k + N)).le hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm]
  have hsum_ge :
      (ENNReal.ofReal ((1 - η) ^ 2) * J) ^ p *
          ENNReal.ofReal ((1 - η) * ∑' m : ℕ, a m ^ p) ≤
        ∑' n : ℕ,
          (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
            ENNReal.ofReal (hilbertRowEval a n t) ∂μ) ^ p := by
    have htail_ofReal :
        ENNReal.ofReal ((1 - η) * ∑' m : ℕ, a m ^ p) ≤
          ∑' k : ℕ, ENNReal.ofReal (a (k + N) ^ p) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (ha_pos _).le p) htail_sum]
      exact ENNReal.ofReal_le_ofReal hfac3
    calc
      (ENNReal.ofReal ((1 - η) ^ 2) * J) ^ p *
          ENNReal.ofReal ((1 - η) * ∑' m : ℕ, a m ^ p)
        ≤ (ENNReal.ofReal ((1 - η) ^ 2) * J) ^ p *
            ∑' k : ℕ, ENNReal.ofReal (a (k + N) ^ p) :=
            mul_le_mul_of_nonneg_left htail_ofReal zero_le
      _ = ∑' k : ℕ, (ENNReal.ofReal ((1 - η) ^ 2) * J) ^ p * ENNReal.ofReal (a (k + N) ^ p) :=
            ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k : ℕ,
            (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
              ENNReal.ofReal (hilbertRowEval a (k + N) t) ∂μ) ^ p := tsum_le_tsum hrpow_ge
      _ ≤ ∑' n : ℕ,
            (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
              ENNReal.ofReal (hilbertRowEval a n t) ∂μ) ^ p :=
            tsum_comp_le_tsum_of_injective (add_left_injective N) fun n ↦
              (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
                ENNReal.ofReal (hilbertRowEval a n t) ∂μ) ^ p
  have hnorm_eq : (∑' m : ℕ, a m ^ p) ^ (1 / p) = ‖a‖ := by
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    rw [lp.norm_eq_tsum_rpow (by rw [htoReal]; exact hp0), htoReal]
    exact congrArg (· ^ (1 / p)) (tsum_congr fun m ↦ by rw [Real.norm_of_nonneg (ha_pos m).le])
  have h1η_rpow : 1 - η ≤ (1 - η) ^ (1 / p) := by
    calc
      1 - η = (1 - η) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - η) ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_ge h1η (by linarith) (div_le_one_of_le₀ hp hp0.le)
  refine ⟨a, ha_pos, hnorm_ne0, ?_⟩
  refine le_trans ?_ (ENNReal.rpow_le_rpow hsum_ge (by positivity : 0 ≤ 1 / p))
  have hA_nonneg : 0 ≤ ∑' m : ℕ, a m ^ p := tsum_nonneg fun m ↦ Real.rpow_nonneg (ha_pos m).le p
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h1η.le hA_nonneg) (by positivity),
    Real.mul_rpow h1η.le hA_nonneg, hnorm_eq, ENNReal.ofReal_mul (by positivity)]
  have hpow3 : ENNReal.ofReal ((1 - η) ^ 3) =
      ENNReal.ofReal ((1 - η) ^ 2) * ENNReal.ofReal (1 - η) := by
    rw [pow_succ, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hpow3]
  calc
    ENNReal.ofReal ((1 - η) ^ 2) * ENNReal.ofReal (1 - η) * J * ENNReal.ofReal ‖a‖
      = (ENNReal.ofReal ((1 - η) ^ 2) * J) * (ENNReal.ofReal (1 - η) * ENNReal.ofReal ‖a‖) := by
          ring
    _ ≤ (ENNReal.ofReal ((1 - η) ^ 2) * J) *
          (ENNReal.ofReal ((1 - η) ^ (1 / p)) * ENNReal.ofReal ‖a‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1η_rpow) zero_le)
            zero_le

/-- Monotone-convergence passage `η → 0⁺` then `δ → 0⁺` on `(0, 1)`: if
`ENNReal.ofReal ((1 - η) ^ 3)` times the weight integral on `[δ, 1 - δ]` is bounded above by `B`
for all `0 < δ < 1 / 2` and `0 < η < 1`, then the full `(0, 1)` weight integral is at most `B`. -/
theorem setLIntegral_Ioo_generalizedHilbertWeight_le_of_forall_Icc
    {μ : MeasureTheory.Measure unitInterval} {p : ℝ} {B : ℝ≥0∞}
    (hB : ∀ {δ η : ℝ}, 0 < δ → δ < 1 / 2 → 0 < η → η < 1 →
      ENNReal.ofReal ((1 - η) ^ 3) *
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
            generalizedHilbertWeight (ENNReal.ofReal p) t
          else 0 ∂μ) ≤ B) :
    (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
      generalizedHilbertWeight (ENNReal.ofReal p) t ∂μ) ≤ B := by
  have hIcc : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
          generalizedHilbertWeight (ENNReal.ofReal p) t
        else 0 ∂μ) ≤ B := by
    intro δ hδ0 hδ1
    let Jδ : ℝ≥0∞ :=
      ∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        if δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ then
          generalizedHilbertWeight (ENNReal.ofReal p) t
        else 0 ∂μ
    change Jδ ≤ B
    rcases eq_top_or_lt_top Jδ with htop | hlt
    · have hhalf : ENNReal.ofReal ((1 - (1 : ℝ) / 2) ^ 3) * Jδ ≤ B :=
        hB hδ0 hδ1 (by norm_num) (by norm_num)
      have hc_ne0 : ENNReal.ofReal ((1 - (1 : ℝ) / 2) ^ 3) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [htop, ENNReal.mul_top hc_ne0, top_le_iff] at hhalf
      rw [hhalf]; exact le_top
    · by_contra! hgt
      have hB_lt : B < ⊤ := lt_of_lt_of_le hgt le_top
      have hlt_real : B.toReal < Jδ.toReal :=
        (ENNReal.toReal_lt_toReal hB_lt.ne hlt.ne).mpr hgt
      have hJ_pos : 0 < Jδ.toReal := lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real
      let η : ℝ := min (1 / 2) ((Jδ.toReal - B.toReal) / (6 * Jδ.toReal))
      have hη0 : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt_real) (by positivity))
      have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
      have hη1 : η < 1 := lt_of_le_of_lt hη_le_half (by norm_num)
      have hη_le_gap : η ≤ (Jδ.toReal - B.toReal) / (6 * Jδ.toReal) := min_le_right _ _
      have hstep : ENNReal.ofReal ((1 - η) ^ 3) * Jδ ≤ B := hB hδ0 hδ1 hη0 hη1
      have hstep_real : (1 - η) ^ 3 * Jδ.toReal ≤ B.toReal := by
        have hof : ENNReal.ofReal ((1 - η) ^ 3 * Jδ.toReal) ≤ ENNReal.ofReal B.toReal := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hlt.ne,
            ENNReal.ofReal_toReal hB_lt.ne]
          exact hstep
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hof
      have hbern : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith [sq_nonneg η]
      have h3η : 3 * η * Jδ.toReal ≤ (Jδ.toReal - B.toReal) / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 6 * Jδ.toReal)).mp hη_le_gap
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hbern hJ_pos.le]
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let fn : ℕ → unitInterval → ℝ≥0∞ := fun k t ↦
    if δseq k ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δseq k then
      generalizedHilbertWeight (ENNReal.ofReal p) t
    else 0
  have hfn_meas : ∀ k : ℕ, Measurable (fn k) := fun k ↦
    Measurable.ite
      ((measurableSet_Ici.preimage measurable_subtype_coe).inter
        (measurableSet_Iic.preimage measurable_subtype_coe))
      (measurable_generalizedHilbertWeight _) measurable_const
  have hδ_anti : Antitone δseq := fun i j hij ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 3)
  have hfn_mono : Monotone fn := fun i j hij t ↦ by
    dsimp only [fn]
    have hδij : δseq j ≤ δseq i := hδ_anti hij
    split_ifs with hi hj hj
    · exact le_rfl
    · exact (hj ⟨hδij.trans hi.1, hi.2.trans (by linarith)⟩).elim
    · exact bot_le
    · exact le_rfl
  have hsupr_eq :
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
        generalizedHilbertWeight (ENNReal.ofReal p) t ∂μ) =
        ∫⁻ t in Set.Ioo (0 : unitInterval) 1, (⨆ k : ℕ, fn k t) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ le_antisymm ?_ ?_
    · have hm : 0 < min (t : ℝ) (1 - (t : ℝ)) := lt_min ht.1 (sub_pos.mpr ht.2)
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / min (t : ℝ) (1 - (t : ℝ)))
      have hδk : δseq k ≤ min (t : ℝ) (1 - (t : ℝ)) := by
        dsimp only [δseq]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hm).mp hk, hm]
      have hcond : δseq k ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δseq k :=
        ⟨hδk.trans (min_le_left _ _), by linarith [hδk.trans (min_le_right _ _)]⟩
      have hval : fn k t = generalizedHilbertWeight (ENNReal.ofReal p) t := by
        dsimp only [fn]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
      rw [← hval]
      exact le_iSup (fun j ↦ fn j t) k
    · refine iSup_le fun k ↦ ?_
      dsimp only [fn]; split_ifs <;> simp
  rw [hsupr_eq, lintegral_iSup hfn_meas hfn_mono]
  refine iSup_le fun k ↦ hIcc (by dsimp only [δseq]; positivity) ?_
  dsimp only [δseq]
  exact one_div_lt_one_div_of_lt zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Necessity and lower bound on `(0, 1)` for `1 ≤ p < ∞`: for any finite Borel measure `μ` on
`[0, 1]` (with or without endpoint atoms), if `generalizedHilbertMatrix μ` induces a bounded
operator on `ℓ^p` (`p ≠ ⊤`), then the `(0, 1)` integral of `generalizedHilbertWeight p` is bounded
above by the operator norm `‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖` (and hence is finite). -/
theorem setLIntegral_Ioo_generalizedHilbertWeight_le_opNorm
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    (∫⁻ t in Set.Ioo (0 : unitInterval) 1, generalizedHilbertWeight p t ∂μ) ≤
      ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
  have hlhs :
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1, generalizedHilbertWeight p t ∂μ) =
        ∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          generalizedHilbertWeight (ENNReal.ofReal p.toReal) t ∂μ := by
    rw [hp_eq]
  rw [hlhs]
  refine setLIntegral_Ioo_generalizedHilbertWeight_le_of_forall_Icc
    fun {δ η} hδ0 hδ1 hη0 hη1 ↦ ?_
  have : Fact (1 ≤ ENNReal.ofReal p.toReal) := ⟨ENNReal.one_le_ofReal.mpr hpr1⟩
  obtain ⟨a_pr, ha_pos, ha_norm_ne0, htest⟩ :=
    exists_nonneg_lp_test_seq_lower_bound (μ := μ) hpr1 hδ0 hδ1 hη0 hη1
  let a : lp (fun _ : ℕ ↦ ℝ) p :=
    ⟨a_pr, (congrArg (Memℓp (a_pr : ℕ → ℝ)) hp_eq).mp (lp.memℓp a_pr)⟩
  have ha_norm_eq : ‖a‖ = ‖a_pr‖ := by
    rw [lp.norm_eq_tsum_rpow hpr0,
      lp.norm_eq_tsum_rpow (p := ENNReal.ofReal p.toReal)
        (by rw [ENNReal.toReal_ofReal hpr0.le]; exact hpr0),
      ENNReal.toReal_ofReal hpr0.le]
  have hrow_le : ∀ n : ℕ,
      (∫⁻ t in Set.Ioo (0 : unitInterval) 1, ENNReal.ofReal (hilbertRowEval a_pr n t) ∂μ) ≤
        ENNReal.ofReal (lpMatrixOp (generalizedHilbertMatrix μ) p h a n) := fun n ↦ by
    have ha0 : ∀ m, 0 ≤ a_pr m := fun m ↦ (ha_pos m).le
    rw [← tsum_ofReal_interiorHilbertMatrix_mul_eq_setLIntegral (lp.memℓp a_pr) ha0 n,
      lpMatrixOp_apply,
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (ha0 k))
        (summable_row_mul_of_isBoundedLpMatrixOp h a n)]
    refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (ha0 k)
    rw [generalizedHilbertMatrix_eq_interior_add_endpoint μ n k]
    linarith [endpointHilbertMatrix_nonneg μ n k]
  have htsum_le :
      (∑' n : ℕ,
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          ENNReal.ofReal (hilbertRowEval a_pr n t) ∂μ) ^ p.toReal) ^ (1 / p.toReal) ≤
        ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ *
          ENNReal.ofReal ‖a_pr‖ := by
    let b := lpMatrixOp (generalizedHilbertMatrix μ) p h a
    have hb0 : ∀ n : ℕ, 0 ≤ b n := fun n ↦ by
      dsimp only [b]; rw [lpMatrixOp_apply]
      exact tsum_nonneg fun k ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ n k) (ha_pos k).le
    have hb_sum : Summable (fun n : ℕ ↦ b n ^ p.toReal) :=
      ((lp.memℓp b).summable hpr0).congr fun n ↦ by rw [Real.norm_of_nonneg (hb0 n)]
    have hb_norm : (∑' n : ℕ, b n ^ p.toReal) ^ (1 / p.toReal) = ‖b‖ := by
      rw [lp.norm_eq_tsum_rpow hpr0]
      exact congrArg (· ^ (1 / p.toReal))
        (tsum_congr fun n ↦ by rw [Real.norm_of_nonneg (hb0 n)])
    calc
      (∑' n : ℕ,
        (∫⁻ t in Set.Ioo (0 : unitInterval) 1,
          ENNReal.ofReal (hilbertRowEval a_pr n t) ∂μ) ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑' n : ℕ, ENNReal.ofReal (b n) ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow
              (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow (hrow_le n) hpr0.le)
              (by positivity)
      _ = ENNReal.ofReal ‖b‖ := by
            have hcongr : (∑' n : ℕ, ENNReal.ofReal (b n) ^ p.toReal) =
                ENNReal.ofReal (∑' n : ℕ, b n ^ p.toReal) := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun n ↦ Real.rpow_nonneg (hb0 n) _) hb_sum]
              exact tsum_congr fun n ↦ ENNReal.ofReal_rpow_of_nonneg (hb0 n) hpr0.le
            rw [hcongr, ENNReal.ofReal_rpow_of_nonneg
              (tsum_nonneg fun n ↦ Real.rpow_nonneg (hb0 n) _) (by positivity), hb_norm]
      _ ≤ ENNReal.ofReal (‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ * ‖a‖) :=
            ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ a)
      _ = ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ *
            ENNReal.ofReal ‖a_pr‖ := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ha_norm_eq]
  have hnorm_pos : 0 < ‖a_pr‖ := lt_of_le_of_ne (norm_nonneg a_pr) ha_norm_ne0.symm
  have ha_ofReal_ne0 : ENNReal.ofReal ‖a_pr‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hnorm_pos).ne'
  exact (ENNReal.mul_le_mul_iff_left ha_ofReal_ne0 ENNReal.ofReal_ne_top).mp
    (htest.trans htsum_le)

/-- Necessity and lower bound at `p = ⊤` when `μ {1} = 0` (allowing arbitrary mass at `0`): if
`generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^∞`, then
`generalizedHilbertNormENNReal μ ⊤ ≤ ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖`.
-/
theorem generalizedHilbertNormENNReal_top_le_opNorm
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    generalizedHilbertNormENNReal μ ⊤ ≤
      ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ := by
  have hmem_one : Memℓp (fun _ : ℕ ↦ (1 : ℝ)) ⊤ :=
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩
  let c : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun _ : ℕ ↦ 1, hmem_one⟩
  have hc_norm_le : ‖c‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [c]
  have hrow_eq :
      generalizedHilbertNormENNReal μ ⊤ =
        ∑' m : ℕ, ENNReal.ofReal (generalizedHilbertMatrix μ 0 m * c m) := by
    rw [tsum_ofReal_generalizedHilbertMatrix_mul_eq_lintegral h1 hmem_one
      (fun _ ↦ zero_le_one) 0, generalizedHilbertNormENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
    have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
    change generalizedHilbertWeight ⊤ t = ENNReal.ofReal (hilbertRowEval (fun _ ↦ 1) 0 t)
    rw [hilbertRowEval_apply]
    simp only [mul_one]
    rw [tsum_bernsteinKernel_right 0 ht1, generalizedHilbertWeight_top,
      ENNReal.ofReal_inv_of_pos h1t]
  rw [hrow_eq,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (generalizedHilbertMatrix_nonneg μ 0 m) zero_le_one)
      (summable_row_mul_of_isBoundedLpMatrixOp h c 0),
    ← lpMatrixOp_apply h c 0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h c 0
      ≤ ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h c 0‖ := le_abs_self _
    _ ≤ ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h c‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ 0
    _ ≤ ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ * ‖c‖ :=
        ContinuousLinearMap.le_opNorm _ c
    _ ≤ ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ :=
        (mul_le_mul_of_nonneg_left hc_norm_le (norm_nonneg _)).trans_eq (mul_one _)

/-- Complete boundedness equivalence at `p = ⊤` assuming only `μ {1} = 0` (reusable when `μ {0}`
may be positive). -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_top_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0) :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤ ↔
      generalizedHilbertNormENNReal μ ⊤ < ⊤ :=
  ⟨fun h ↦ lt_of_le_of_lt (generalizedHilbertNormENNReal_top_le_opNorm h1 h) ENNReal.ofReal_lt_top,
    isBoundedLpMatrixOp_top_of_lt_top h1⟩

/-- Exact operator norm on `ℓ^∞` assuming only `μ {1} = 0` (reusable when `μ {0}` may be
positive). -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_top
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ = generalizedHilbertNorm μ ⊤ := by
  have hle := generalizedHilbertNormENNReal_top_le_opNorm h1 h
  have hlt : generalizedHilbertNormENNReal μ ⊤ < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine le_antisymm (norm_lpMatrixOp_generalizedHilbertMatrix_top_le h1 h hlt) ?_
  rw [generalizedHilbertNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hle

/-! ### Section 4: Main boundedness characterization, exact norm, and concrete witnesses -/

/-- For `1 ≤ p ≤ ∞` and a finite Borel measure `μ` on `[0, 1]` with no Dirac masses at `0` or `1`,
`generalizedHilbertMatrix μ` induces a bounded operator on `ℓ^p` if and only if
`generalizedHilbertNormENNReal μ p < ⊤`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_iff
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      generalizedHilbertNormENNReal μ p < ⊤ := by
  refine ⟨fun h ↦ ?_, isBoundedLpMatrixOp_of_generalizedHilbertNormENNReal_lt_top h0 h1⟩
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact lt_of_le_of_lt (generalizedHilbertNormENNReal_top_le_opNorm h1 h) ENNReal.ofReal_lt_top
  · have hle : generalizedHilbertNormENNReal μ p ≤
        ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ := by
      rw [generalizedHilbertNormENNReal_of_no_atoms h0 h1 p]
      exact (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        (generalizedHilbertWeight_of_mem_Ioo ht).symm).trans_le
        (setLIntegral_Ioo_generalizedHilbertWeight_le_opNorm hptop h)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Exact operator-norm formula without endpoint Dirac masses: for `1 ≤ p ≤ ∞` and a finite Borel
measure `μ` on `[0, 1]` with `μ {0} = 0` and `μ {1} = 0`, whenever `generalizedHilbertMatrix μ`
is bounded on `ℓ^p`, its operator norm equals `generalizedHilbertNorm μ p`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ = generalizedHilbertNorm μ p := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact norm_lpMatrixOp_generalizedHilbertMatrix_top h1 h
  · have hN : generalizedHilbertNormENNReal μ p < ⊤ :=
      (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff h0 h1 p).mp h
    refine le_antisymm (norm_lpMatrixOp_generalizedHilbertMatrix_le h0 h1 h hN) ?_
    have hle : generalizedHilbertNormENNReal μ p ≤
        ENNReal.ofReal ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ := by
      rw [generalizedHilbertNormENNReal_of_no_atoms h0 h1 p]
      exact (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        (generalizedHilbertWeight_of_mem_Ioo ht).symm).trans_le
        (setLIntegral_Ioo_generalizedHilbertWeight_le_opNorm hptop h)
    rw [generalizedHilbertNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hle

/-! #### Explicit real Bochner-integral norm formulas on `[0, 1]` -/

private lemma measurable_realHilbertWeight (p : ℝ≥0∞) :
    Measurable (fun t : unitInterval ↦
      1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) := by
  have h1 : Measurable (fun t : unitInterval ↦ (1 - (t : ℝ)) ^ (1 - p⁻¹.toReal)) :=
    (measurable_const.sub measurable_subtype_coe).pow_const _
  have h2 : Measurable (fun t : unitInterval ↦ (t : ℝ) ^ p⁻¹.toReal) :=
    measurable_subtype_coe.pow_const _
  exact measurable_const.div (h1.mul h2)

/-- When `μ {0} = 0` and `μ {1} = 0`, finiteness of `generalizedHilbertNormENNReal μ p` is
equivalent to Bochner `μ`-integrability of `t ↦ 1 / ((1 - t) ^ (1 - 1 / p) * t ^ (1 / p))` on
`[0, 1]`. -/
theorem integrable_inv_one_sub_rpow_mul_rpow_iff
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0) (p : ℝ≥0∞) :
    MeasureTheory.Integrable
        (fun t : unitInterval ↦
          1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) μ ↔
      generalizedHilbertNormENNReal μ p < ⊤ := by
  let g : unitInterval → ℝ := fun t ↦
    1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)
  have hg0 : ∀ t : unitInterval, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; positivity [unitInterval.one_sub_nonneg t, unitInterval.nonneg t]
  have hlint :
      (∫⁻ t : unitInterval, ENNReal.ofReal ‖g t‖ ∂μ) = generalizedHilbertNormENNReal μ p := by
    rw [generalizedHilbertNormENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_no_atoms h0 h1] with t ht
    rw [Real.norm_of_nonneg (hg0 t), generalizedHilbertWeight_of_mem_Ioo ht]
  rw [Integrable, and_iff_right (measurable_realHilbertWeight p).aestronglyMeasurable,
    hasFiniteIntegral_iff_norm, hlint]

/-- Real Bochner-integrability characterization of boundedness of `generalizedHilbertMatrix μ`
on `ℓ^p` when `μ {0} = 0` and `μ {1} = 0`. -/
theorem isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_integrable
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p ↔
      MeasureTheory.Integrable
        (fun t : unitInterval ↦
          1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)) μ := by
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_iff h0 h1 p,
    integrable_inv_one_sub_rpow_mul_rpow_iff h0 h1 p]

/-- When `μ {0} = 0`, `μ {1} = 0`, and `generalizedHilbertNormENNReal μ p < ⊤`,
`generalizedHilbertNorm μ p` equals the real Bochner integral
`∫ t : unitInterval, 1 / ((1 - t) ^ (1 - p⁻¹.toReal) * t ^ p⁻¹.toReal) ∂μ`. -/
theorem generalizedHilbertNorm_eq_integral
    {μ : MeasureTheory.Measure unitInterval}
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    {p : ℝ≥0∞} (hN : generalizedHilbertNormENNReal μ p < ⊤) :
    generalizedHilbertNorm μ p =
      ∫ t : unitInterval,
        1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal) ∂μ := by
  let g : unitInterval → ℝ := fun t ↦
    1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal)
  have hg_int : MeasureTheory.Integrable g μ :=
    (integrable_inv_one_sub_rpow_mul_rpow_iff h0 h1 p).mpr hN
  have hg0 : ∀ t : unitInterval, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; positivity [unitInterval.one_sub_nonneg t, unitInterval.nonneg t]
  have hofReal : ENNReal.ofReal (∫ t : unitInterval, g t ∂μ) =
      generalizedHilbertNormENNReal μ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg0),
      generalizedHilbertNormENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_no_atoms h0 h1] with t ht
    exact (generalizedHilbertWeight_of_mem_Ioo ht).symm
  rw [generalizedHilbertNorm_def, ← hofReal, ENNReal.toReal_ofReal (integral_nonneg hg0)]

/-- Exact real Bochner-integral formula for the operator norm on `ℓ^p` ($1 \le p \le \infty$) when
`μ {0} = 0` and `μ {1} = 0`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_eq_integral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h0 : μ {(0 : unitInterval)} = 0) (h1 : μ {(1 : unitInterval)} = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) p) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) p h‖ =
      ∫ t : unitInterval,
        1 / ((1 - (t : ℝ)) ^ (1 - p⁻¹.toReal) * (t : ℝ) ^ p⁻¹.toReal) ∂μ := by
  have hN : generalizedHilbertNormENNReal μ p < ⊤ :=
    (isBoundedLpMatrixOp_generalizedHilbertMatrix_iff h0 h1 p).mp h
  rw [norm_lpMatrixOp_generalizedHilbertMatrix h0 h1 p h,
    generalizedHilbertNorm_eq_integral h0 h1 hN]

/-- Exact real Bochner-integral formula `∫_0^1 (1 - t)⁻¹ dμ` for the operator norm on `ℓ^∞`
whenever `μ {1} = 0` and `generalizedHilbertMatrix μ` is bounded on `ℓ^∞`. -/
theorem norm_lpMatrixOp_generalizedHilbertMatrix_top_eq_integral
    {μ : MeasureTheory.Measure unitInterval} [MeasureTheory.IsFiniteMeasure μ]
    (h1 : μ {(1 : unitInterval)} = 0)
    (h : IsBoundedLpMatrixOp (generalizedHilbertMatrix μ) ⊤) :
    ‖lpMatrixOp (generalizedHilbertMatrix μ) ⊤ h‖ =
      ∫ t : unitInterval, 1 / (1 - (t : ℝ)) ∂μ := by
  rw [norm_lpMatrixOp_generalizedHilbertMatrix_top h1 h,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun t ↦ div_nonneg zero_le_one (unitInterval.one_sub_nonneg t))
      (measurable_const.div (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable,
    generalizedHilbertNorm_def, generalizedHilbertNormENNReal_def]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_one_of_measure_singleton_one_eq_zero h1] with t ht1
  have h1t : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  rw [generalizedHilbertWeight_top, one_div, ENNReal.ofReal_inv_of_pos h1t]

/-! #### Concrete non-degenerate witnesses -/

/-- The interior midpoint `1 / 2` in `unitInterval`. -/
noncomputable def midpointUnitInterval : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

theorem midpointUnitInterval_def :
    midpointUnitInterval = ⟨1 / 2, by constructor <;> norm_num⟩ := by
  unfold midpointUnitInterval
  rfl

@[simp, grind =]
theorem coe_midpointUnitInterval : (midpointUnitInterval : ℝ) = 1 / 2 := by
  unfold midpointUnitInterval
  rfl

/-- The interior Dirac measure at `1 / 2` has zero mass at both `0` and `1` and induces a bounded
generalized Hilbert operator on `ℓ^p` for every `1 ≤ p ≤ ∞`. -/
theorem isBoundedLpMatrixOp_dirac_midpoint (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBoundedLpMatrixOp
      (generalizedHilbertMatrix (MeasureTheory.Measure.dirac midpointUnitInterval)) p := by
  have h0 : (MeasureTheory.Measure.dirac midpointUnitInterval) {(0 : unitInterval)} = 0 := by
    rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : midpointUnitInterval ≠ 0 := fun h ↦ by
      have hc := congrArg (Subtype.val : unitInterval → ℝ) h
      norm_num [coe_midpointUnitInterval] at hc
    simp [hne]
  have h1 : (MeasureTheory.Measure.dirac midpointUnitInterval) {(1 : unitInterval)} = 0 := by
    rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : midpointUnitInterval ≠ 1 := fun h ↦ by
      have hc := congrArg (Subtype.val : unitInterval → ℝ) h
      norm_num [coe_midpointUnitInterval] at hc
    simp [hne]
  rw [isBoundedLpMatrixOp_generalizedHilbertMatrix_iff h0 h1 p]
  have hmem : midpointUnitInterval ∈ Set.Ioo (0 : unitInterval) 1 := by
    constructor <;> change (_ : ℝ) < (_ : ℝ) <;> norm_num [coe_midpointUnitInterval]
  rw [generalizedHilbertNormENNReal_def,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight p),
    generalizedHilbertWeight_of_mem_Ioo hmem]
  exact ENNReal.ofReal_lt_top

/-- For the interior Dirac measure at `1 / 2`, the generalized Hilbert operator on `ℓ^p` has exact
operator norm `2` for every `1 ≤ p ≤ ∞`. -/
theorem norm_lpMatrixOp_dirac_midpoint (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpMatrixOp (generalizedHilbertMatrix (MeasureTheory.Measure.dirac midpointUnitInterval)) p
      (isBoundedLpMatrixOp_dirac_midpoint p)‖ = 2 := by
  have h0 : (MeasureTheory.Measure.dirac midpointUnitInterval) {(0 : unitInterval)} = 0 := by
    rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : midpointUnitInterval ≠ 0 := fun h ↦ by
      have hc := congrArg (Subtype.val : unitInterval → ℝ) h
      norm_num [coe_midpointUnitInterval] at hc
    simp [hne]
  have h1 : (MeasureTheory.Measure.dirac midpointUnitInterval) {(1 : unitInterval)} = 0 := by
    rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : midpointUnitInterval ≠ 1 := fun h ↦ by
      have hc := congrArg (Subtype.val : unitInterval → ℝ) h
      norm_num [coe_midpointUnitInterval] at hc
    simp [hne]
  rw [norm_lpMatrixOp_generalizedHilbertMatrix h0 h1 p]
  have hmem : midpointUnitInterval ∈ Set.Ioo (0 : unitInterval) 1 := by
    constructor <;> change (_ : ℝ) < (_ : ℝ) <;> norm_num [coe_midpointUnitInterval]
  have hval : 1 / ((1 - (midpointUnitInterval : ℝ)) ^ (1 - p⁻¹.toReal) *
      (midpointUnitInterval : ℝ) ^ p⁻¹.toReal) = 2 := by
    rw [coe_midpointUnitInterval]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp : 1 - p⁻¹.toReal + p⁻¹.toReal = 1 := by ring
    rw [hexp, Real.rpow_one]; norm_num
  rw [generalizedHilbertNorm_def, generalizedHilbertNormENNReal_def,
    lintegral_dirac' _ (measurable_generalizedHilbertWeight p),
    generalizedHilbertWeight_of_mem_Ioo hmem, hval, ENNReal.toReal_ofReal (by norm_num)]

private lemma not_summable_harmonic_shift : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  intro h
  have h' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h')

/-- For Lebesgue measure `volume` on `unitInterval` (which has no atoms at `0` or `1`), the
classical Hilbert matrix does not induce a bounded operator on `ℓ^1`. -/
theorem not_isBoundedLpMatrixOp_volume_one :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix MeasureTheory.volume) 1 := by
  rw [isBoundedLpMatrixOp_iff_summable_and_memℓp]
  intro h
  let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  obtain ⟨_, hmem⟩ := h e0
  have hsum : Summable (fun n : ℕ ↦ ‖∑' k : ℕ,
      generalizedHilbertMatrix MeasureTheory.volume n k * e0 k‖) := by
    simpa using hmem.summable zero_lt_one
  refine not_summable_harmonic_shift (hsum.congr fun n ↦ ?_)
  have hrow : (fun k : ℕ ↦ generalizedHilbertMatrix MeasureTheory.volume n k * e0 k) =
      fun k : ℕ ↦ if k = 0 then 1 / ((n : ℝ) + 1) else 0 := by
    ext k; dsimp only [e0]
    rw [lp.single_apply, Pi.single_apply, generalizedHilbertMatrix_volume]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]
  rw [hrow, tsum_ite_eq, Real.norm_of_nonneg (by positivity)]

/-- For Lebesgue measure `volume` on `unitInterval` (which has no atoms at `0` or `1`), the
classical Hilbert matrix does not induce a bounded operator on `ℓ^∞`. -/
theorem not_isBoundedLpMatrixOp_volume_top :
    ¬ IsBoundedLpMatrixOp (generalizedHilbertMatrix MeasureTheory.volume) ⊤ := by
  intro h
  let c : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨fun _ : ℕ ↦ 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩
  have hrow := summable_row_mul_of_isBoundedLpMatrixOp h c 0
  refine not_summable_harmonic_shift (hrow.congr fun k ↦ ?_)
  change generalizedHilbertMatrix MeasureTheory.volume 0 k * 1 = 1 / ((k : ℝ) + 1)
  rw [mul_one, generalizedHilbertMatrix_volume]
  simp

end Papers.arxiv_2206_05469
