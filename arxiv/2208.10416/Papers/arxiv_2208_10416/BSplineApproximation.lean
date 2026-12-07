module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Papers.arxiv_2208_10416.BSplineFrame
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cardinal B-Splines, Quasi-Affine Framelets, and Asymptotic Function Approximation

Cardinal B-splines of order $n \ge 1$, two-scale refinement and tensor-product quasi-affine
framelets, Bessel and adjoint Bessel bounds on $[0, 1)^2$ (`Lemma 2.6`), periodized MRA cascade and
Parseval tail bounds, and continuous $L_2([0, 1)^2)$ asymptotic restoration error bounds
(`Theorem 2.5` and dense-mesh remark) for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`), proved
under standard Lean axioms.
-/

public section

open Finset MeasureTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Univariate and Tensor-Product Cardinal B-Splines -/

private noncomputable abbrev forwardBSpline1D (n : ℕ) (x : ℝ) : ℝ :=
  BSpline.zBasis (fun i : ℤ ↦ (i : ℝ)) (n - 1) 1 x

/-- Centered univariate cardinal B-spline $B_n(x) = N_n(x + \lfloor n / 2 \rfloor)$ of order
$n \ge 1$, supported in $[-\lfloor n / 2 \rfloor, n - \lfloor n / 2 \rfloor)$. -/
noncomputable def cardinalBSpline1D (n : ℕ) (x : ℝ) : ℝ :=
  BSpline.zBasis (fun i : ℤ ↦ (i : ℝ)) (n - 1) (1 - ((n / 2 : ℕ) : ℤ)) x

theorem cardinalBSpline1D_def (n : ℕ) : cardinalBSpline1D n =
    fun x ↦ BSpline.zBasis (fun i : ℤ ↦ (i : ℝ)) (n - 1) (1 - ((n / 2 : ℕ) : ℤ)) x := by rfl

@[simp, grind =] theorem cardinalBSpline1D_apply (n : ℕ) (x : ℝ) : cardinalBSpline1D n x =
    BSpline.zBasis (fun i : ℤ ↦ (i : ℝ)) (n - 1) (1 - ((n / 2 : ℕ) : ℤ)) x := by rfl

/-- Two-dimensional tensor-product cardinal B-spline $\phi(\mathbf{x}) = B_n(x_1)\,B_n(x_2)$. -/
noncomputable def cardinalBSpline2D (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  cardinalBSpline1D n x.1 * cardinalBSpline1D n x.2

theorem cardinalBSpline2D_def (n : ℕ) :
    cardinalBSpline2D n = fun x ↦ cardinalBSpline1D n x.1 * cardinalBSpline1D n x.2 := by rfl

@[simp, grind =] theorem cardinalBSpline2D_apply (n : ℕ) (x : ℝ × ℝ) :
    cardinalBSpline2D n x = cardinalBSpline1D n x.1 * cardinalBSpline1D n x.2 := by rfl

private lemma monotone_intCast : Monotone (fun i : ℤ ↦ (i : ℝ)) :=
  BSpline.isKnotVector_intCast.monotone

private lemma zBasis_intCast_shift (p : ℕ) (i s : ℤ) (x : ℝ) :
    BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) p (i - s) x =
      BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) p i (x + (s : ℝ)) := by
  induction p generalizing i with
  | zero =>
    simp only [BSpline.zBasis_zero]
    exact if_congr (by push_cast; exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩) rfl rfl
  | succ p ih =>
    rw [BSpline.zBasis_succ, BSpline.zBasis_succ, ih i,
      show i - s + 1 = (i + 1) - s by omega, ih (i + 1)]
    congr 1 <;> (congr 1; push_cast; ring_nf)

private lemma cardinalBSpline1D_eq_forward_shift (n : ℕ) (x : ℝ) :
    cardinalBSpline1D n x = forwardBSpline1D n (x + (((n / 2 : ℕ) : ℤ) : ℝ)) :=
  zBasis_intCast_shift (n - 1) 1 ((n / 2 : ℕ) : ℤ) x

theorem cardinalBSpline1D_nonneg (n : ℕ) (x : ℝ) : 0 ≤ cardinalBSpline1D n x :=
  BSpline.zBasis_nonneg monotone_intCast (n - 1) (1 - ((n / 2 : ℕ) : ℤ)) x

theorem cardinalBSpline1D_le_one (n : ℕ) (x : ℝ) : cardinalBSpline1D n x ≤ 1 :=
  BSpline.zBasis_le_one monotone_intCast (n - 1) (1 - ((n / 2 : ℕ) : ℤ)) x

theorem cardinalBSpline2D_nonneg (n : ℕ) (x : ℝ × ℝ) : 0 ≤ cardinalBSpline2D n x :=
  mul_nonneg (cardinalBSpline1D_nonneg n x.1) (cardinalBSpline1D_nonneg n x.2)

theorem cardinalBSpline2D_le_one (n : ℕ) (x : ℝ × ℝ) : cardinalBSpline2D n x ≤ 1 := by
  nlinarith [cardinalBSpline2D_apply n x, cardinalBSpline1D_nonneg n x.1,
    cardinalBSpline1D_le_one n x.1, cardinalBSpline1D_nonneg n x.2, cardinalBSpline1D_le_one n x.2]

private lemma mem_Ico_of_forwardBSpline1D_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : forwardBSpline1D n x ≠ 0) : x ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
  have h := BSpline.mem_Ico_of_zBasis_ne_zero monotone_intCast hx
  rwa [show ((1 - 1 : ℤ) : ℝ) = 0 by norm_num, show ((1 + ((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) = (n : ℝ) by
    exact_mod_cast (by omega : (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = (n : ℤ))] at h

theorem mem_Ico_of_cardinalBSpline1D_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : cardinalBSpline1D n x ≠ 0) :
    x ∈ Set.Ico (-(((n / 2 : ℕ) : ℤ) : ℝ)) ((n : ℝ) - (((n / 2 : ℕ) : ℤ) : ℝ)) := by
  have hm := mem_Ico_of_forwardBSpline1D_ne_zero hn (cardinalBSpline1D_eq_forward_shift n x ▸ hx)
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

theorem mem_Ico_of_cardinalBSpline2D_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ}
    (hx : cardinalBSpline2D n x ≠ 0) :
    x.1 ∈ Set.Ico (-(((n / 2 : ℕ) : ℤ) : ℝ)) ((n : ℝ) - (((n / 2 : ℕ) : ℤ) : ℝ)) ∧
      x.2 ∈ Set.Ico (-(((n / 2 : ℕ) : ℤ) : ℝ)) ((n : ℝ) - (((n / 2 : ℕ) : ℤ) : ℝ)) :=
  ⟨mem_Ico_of_cardinalBSpline1D_ne_zero hn (mul_ne_zero_iff.mp hx).1,
   mem_Ico_of_cardinalBSpline1D_ne_zero hn (mul_ne_zero_iff.mp hx).2⟩

private noncomputable def activeShifts1D (n : ℕ) (x : ℝ) : Finset ℤ :=
  Finset.Icc (⌊x⌋ + ((n / 2 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) (⌊x⌋ + ((n / 2 : ℕ) : ℤ))

private lemma cardinalBSpline1D_sub_eq_zero_of_notMem {n : ℕ} (x : ℝ) {k : ℤ}
    (hk : k ∉ activeShifts1D n x) : cardinalBSpline1D n (x - (k : ℝ)) = 0 := by
  by_contra hne
  let m : ℤ := ⌊x⌋ + 1; let s : ℤ := ((n / 2 : ℕ) : ℤ)
  have hxm : x ∈ Set.Ico (((m - 1 : ℤ) : ℝ)) (m : ℝ) := ⟨by simp [m, Int.floor_le], by simp [m]⟩
  rw [cardinalBSpline1D_eq_forward_shift] at hne; dsimp only [forwardBSpline1D] at hne
  rw [show x - (k : ℝ) + (s : ℝ) = x + (((1 - (k - s + 1) : ℤ) : ℝ)) by push_cast; ring,
    ← zBasis_intCast_shift, sub_sub_cancel] at hne
  have hi := Finset.mem_Icc.mp
    (BSpline.mem_Icc_of_zBasis_ne_zero_of_mem_Ico monotone_intCast hxm hne)
  exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma sum_activeShifts1D_cardinalBSpline1D {n : ℕ} (x : ℝ) :
    ∑ k ∈ activeShifts1D n x, cardinalBSpline1D n (x - (k : ℝ)) = 1 := by
  let m : ℤ := ⌊x⌋ + 1; let s : ℤ := ((n / 2 : ℕ) : ℤ)
  have hxm : x ∈ Set.Ico (((m - 1 : ℤ) : ℝ)) (m : ℝ) := ⟨by simp [m, Int.floor_le], by simp [m]⟩
  rw [← BSpline.sum_zBasis_eq_one_of_mem_Ico monotone_intCast (n - 1) m hxm]
  refine Finset.sum_bij (fun k _ ↦ k - s + 1)
    (fun k hk ↦ by rw [activeShifts1D, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i + s - 1, by
      rw [Finset.mem_Icc] at hi; rw [activeShifts1D, Finset.mem_Icc]; omega, by omega⟩) fun k _ ↦ ?_
  rw [cardinalBSpline1D_eq_forward_shift]; dsimp only [forwardBSpline1D]
  rw [show x - (k : ℝ) + (s : ℝ) = x + (((1 - (k - s + 1) : ℤ) : ℝ)) by push_cast; ring,
    ← zBasis_intCast_shift]; congr 2; omega

/-- Univariate partition of unity on `ℤ`: $\sum_{k \in \mathbb{Z}} B_n(x - k) = 1$. -/
theorem hasSum_cardinalBSpline1D_sub (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℤ ↦ cardinalBSpline1D n (x - (k : ℝ))) 1 :=
  sum_activeShifts1D_cardinalBSpline1D (n := n) x ▸
    hasSum_sum_of_ne_finset_zero fun _ hk ↦ cardinalBSpline1D_sub_eq_zero_of_notMem x hk

theorem tsum_cardinalBSpline1D_sub (n : ℕ) (x : ℝ) :
    (∑' k : ℤ, cardinalBSpline1D n (x - (k : ℝ))) = 1 :=
  (hasSum_cardinalBSpline1D_sub n x).tsum_eq

/-- Two-dimensional integer partition of unity:
$\sum_{\mathbf{k} \in \mathbb{Z}^2} \phi(x_1 - k_1, x_2 - k_2) = 1$. -/
theorem hasSum_cardinalBSpline2D_sub (n : ℕ) (x : ℝ × ℝ) :
    HasSum (fun k : ℤ × ℤ ↦ cardinalBSpline2D n (x.1 - (k.1 : ℝ), x.2 - (k.2 : ℝ))) 1 := by
  have hprod : ∑ k ∈ activeShifts1D n x.1 ×ˢ activeShifts1D n x.2,
      cardinalBSpline2D n (x.1 - (k.1 : ℝ), x.2 - (k.2 : ℝ)) = 1 := by
    rw [Finset.sum_product]; simp only [cardinalBSpline2D_apply]
    rw [← Finset.sum_mul_sum, sum_activeShifts1D_cardinalBSpline1D,
      sum_activeShifts1D_cardinalBSpline1D, mul_one]
  refine hprod ▸ hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_product, not_and_or] at hk; rw [cardinalBSpline2D_apply]
  rcases hk with hk1 | hk2
  · rw [cardinalBSpline1D_sub_eq_zero_of_notMem _ hk1, zero_mul]
  · rw [cardinalBSpline1D_sub_eq_zero_of_notMem _ hk2, mul_zero]

theorem tsum_cardinalBSpline2D_sub (n : ℕ) (x : ℝ × ℝ) :
    (∑' k : ℤ × ℤ, cardinalBSpline2D n (x.1 - (k.1 : ℝ), x.2 - (k.2 : ℝ))) = 1 :=
  (hasSum_cardinalBSpline2D_sub n x).tsum_eq

/-! ### 2. Regularity, Unit Integrals, and Two-Scale Binomial Refinement -/

private lemma continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integrable_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [funext fun _ ↦ Finset.sum_insert hi, Finset.sum_insert hi,
      ← ih fun j hj ↦ hf j (mem_insert_of_mem hj)]
    exact integral_add (hf i (mem_insert_self i s))
      (integrable_finset_sum_aux s fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma setIntegral_Ico_zero_one_add_int (f : ℝ → ℝ) (m : ℤ) :
    (∫ t in Set.Ico (0 : ℝ) 1, f (t + (m : ℝ))) =
      ∫ y in Set.Ico (m : ℝ) (((m + 1 : ℤ) : ℝ)), f y := by
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico,
    ← integral_add_right_eq_self
      (fun y ↦ (Set.Ico (m : ℝ) (((m + 1 : ℤ) : ℝ))).indicator f y) (m : ℝ)]
  congr 1; ext t; simp only [Set.indicator_apply, Set.mem_Ico]; push_cast
  exact if_congr ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩ rfl rfl

private lemma measurable_zBasis_intCast (p : ℕ) (i : ℤ) :
    Measurable (BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) p i) := by
  induction p generalizing i with
  | zero =>
    rw [show BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) 0 i =
        (Set.Ico (((i - 1 : ℤ) : ℝ)) (i : ℝ)).indicator (fun _ ↦ (1 : ℝ)) by
      ext x; simp [BSpline.zBasis_zero, Set.indicator_apply]]
    exact measurable_const.indicator measurableSet_Ico
  | succ p ih =>
    rw [funext fun x ↦ BSpline.zBasis_succ (fun j : ℤ ↦ (j : ℝ)) p i x]
    exact (((measurable_id.sub measurable_const).div_const _).mul (ih i)).add
      (((measurable_const.sub measurable_id).div_const _).mul (ih (i + 1)))

private lemma continuous_zBasis_intCast_succ (p : ℕ) (i : ℤ) :
    Continuous (BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) (p + 1) i) := by
  induction p generalizing i with
  | zero =>
    have heq : BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) 1 i = fun x ↦ max 0 (1 - |x - (i : ℝ)|) := by
      ext x; rw [BSpline.zBasis_succ, BSpline.zBasis_zero, BSpline.zBasis_zero]
      split_ifs with h1 h2 h2 <;> push_cast at *
      · linarith [h1.2, h2.1]
      · rw [abs_of_neg (by linarith [h1.2]), max_eq_right (by linarith [h1.1])]; ring
      · rw [abs_of_nonneg (by linarith [h2.1]), max_eq_right (by linarith [h2.2])]; ring
      · simp only [mul_zero, add_zero]; symm; apply max_eq_left
        rcases lt_or_ge x (i : ℝ) with hx | hx
        · rw [abs_of_neg (by linarith)]; by_contra hlt; exact h1 ⟨by linarith, hx⟩
        · rw [abs_of_nonneg (by linarith)]; by_contra hlt; exact h2 ⟨by linarith, by linarith⟩
    exact heq ▸ continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  | succ p ih =>
    change Continuous (fun x ↦ BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) (p + 1 + 1) i x)
    simp only [BSpline.zBasis_succ]
    exact (((continuous_id.sub continuous_const).div_const _).mul (ih i)).add
      (((continuous_const.sub continuous_id).div_const _).mul (ih (i + 1)))

theorem measurable_cardinalBSpline1D (n : ℕ) : Measurable (cardinalBSpline1D n) :=
  measurable_zBasis_intCast (n - 1) (1 - ((n / 2 : ℕ) : ℤ))

theorem measurable_cardinalBSpline2D (n : ℕ) : Measurable (cardinalBSpline2D n) :=
  ((measurable_cardinalBSpline1D n).comp measurable_fst).mul
    ((measurable_cardinalBSpline1D n).comp measurable_snd)

private lemma integrable_forwardBSpline1D {n : ℕ} (hn : 1 ≤ n) :
    Integrable (forwardBSpline1D n) volume :=
  (integrableOn_iff_integrable_of_support_subset
    (fun _ hx ↦ mem_Ico_of_forwardBSpline1D_ne_zero hn hx)).mp
    ((show IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico (0 : ℝ) (n : ℝ)) volume by simp).mono'
      (measurable_zBasis_intCast (n - 1) 1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (BSpline.zBasis_nonneg monotone_intCast (n - 1) 1 x)]
        exact BSpline.zBasis_le_one monotone_intCast (n - 1) 1 x))

theorem integrable_cardinalBSpline1D {n : ℕ} (hn : 1 ≤ n) :
    Integrable (cardinalBSpline1D n) volume := by
  rw [funext (cardinalBSpline1D_eq_forward_shift n)]
  exact (integrable_forwardBSpline1D hn).comp_add_right _

theorem integrable_cardinalBSpline2D {n : ℕ} (hn : 1 ≤ n) :
    Integrable (cardinalBSpline2D n) volume := by
  rw [cardinalBSpline2D_def, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact (integrable_cardinalBSpline1D hn).mul_prod (integrable_cardinalBSpline1D hn)

private lemma integral_forwardBSpline1D {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, forwardBSpline1D n x) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    by_contra hne; exact hx (mem_Ico_of_forwardBSpline1D_ne_zero hn hne)]
  have hsplit : ∀ k : ℕ, k ≤ n → (∫ x in Set.Ico (0 : ℝ) (k : ℝ), forwardBSpline1D n x) =
      ∑ j ∈ Finset.range k, ∫ x in Set.Ico (0 : ℝ) 1, forwardBSpline1D n (x + (j : ℝ)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (k : ℝ)) (Set.Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h2.1 h1.2
      rw [← Set.Ico_union_Ico_eq_Ico (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k),
        setIntegral_union hdisj measurableSet_Ico (integrable_forwardBSpline1D hn).integrableOn
          (integrable_forwardBSpline1D hn).integrableOn, ih (by omega), Finset.sum_range_succ]
      simpa [Int.cast_natCast, Int.cast_add, Int.cast_one] using
        (setIntegral_Ico_zero_one_add_int (forwardBSpline1D n) (k : ℤ)).symm
  rw [hsplit n le_rfl, ← integral_finset_sum_aux (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
      (Finset.range n) fun j _ ↦ ((integrable_forwardBSpline1D hn).comp_add_right _).integrableOn,
    setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ ?_]
  · simp
  · rw [← BSpline.sum_zBasis_eq_one_of_mem_Ico monotone_intCast (n - 1) 1 (by simpa using hx)]
    exact Finset.sum_bij (fun j _ ↦ (1 : ℤ) - (j : ℤ))
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨(1 - i).toNat, by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩)
      fun j _ ↦ by simpa using (zBasis_intCast_shift (n - 1) 1 (j : ℤ) x).symm

theorem integral_cardinalBSpline1D {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ, cardinalBSpline1D n x) = 1 := by
  rw [funext (cardinalBSpline1D_eq_forward_shift n), integral_add_right_eq_self,
    integral_forwardBSpline1D hn]

theorem integral_cardinalBSpline2D {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ × ℝ, cardinalBSpline2D n x) = 1 := by
  rw [cardinalBSpline2D_def, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul, integral_cardinalBSpline1D hn, mul_one]

private lemma eq_zero_of_continuous_of_hasDerivAt_halfInt {g : ℝ → ℝ} (hg : Continuous g)
    (hderiv : ∀ (m : ℤ) (x : ℝ), x ∈ Set.Ioo ((m : ℝ) / 2) (((m + 1 : ℤ) : ℝ) / 2) →
      HasDerivAt g 0 x)
    (hneg : g (-1) = 0) : ∀ x : ℝ, g x = 0 := by
  have hstep : ∀ m : ℤ, ∀ x ∈ Set.Icc ((m : ℝ) / 2) (((m + 1 : ℤ) : ℝ) / 2),
      g x = g ((m : ℝ) / 2) := fun m x hx ↦ by
    let D := Set.Icc ((m : ℝ) / 2) (((m + 1 : ℤ) : ℝ) / 2)
    have hlt : (m : ℝ) / 2 < ((m + 1 : ℤ) : ℝ) / 2 := by push_cast; linarith
    have hd : ∀ y ∈ interior D, HasDerivWithinAt g 0 (interior D) y :=
      fun y hy ↦ (hderiv m y (interior_Icc (a := (m : ℝ) / 2) ▸ hy)).hasDerivWithinAt
    exact le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hg.continuousOn hd
        (fun _ _ ↦ le_rfl) (Set.left_mem_Icc.mpr hlt.le) hx hx.1)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hg.continuousOn hd
        (fun _ _ ↦ le_rfl) (Set.left_mem_Icc.mpr hlt.le) hx hx.1)
  have hgrid_succ : ∀ m : ℤ, g (((m + 1 : ℤ) : ℝ) / 2) = g ((m : ℝ) / 2) := fun m ↦
    hstep m _ (Set.right_mem_Icc.mpr (by push_cast; linarith))
  have hgrid : ∀ m : ℤ, g ((m : ℝ) / 2) = 0 := fun m ↦ by
    have hbase : g (((-2 : ℤ) : ℝ) / 2) = 0 := by norm_num [hneg]
    obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, m = -2 + (k : ℤ) ∨ m = -2 - (k : ℤ) :=
      if h : -2 ≤ m then ⟨(m + 2).toNat, Or.inl (by omega)⟩
      else ⟨(-2 - m).toNat, Or.inr (by omega)⟩
    · induction k with
      | zero => simpa using hbase
      | succ k ih =>
        rw [show (-2 : ℤ) + ((k + 1 : ℕ) : ℤ) = (-2 + (k : ℤ)) + 1 by omega, hgrid_succ, ih]
    · induction k with
      | zero => simpa using hbase
      | succ k ih =>
        have hprev := hgrid_succ (-2 - ((k + 1 : ℕ) : ℤ))
        rw [show (-2 - ((k + 1 : ℕ) : ℤ)) + 1 = -2 - (k : ℤ) by omega] at hprev; linarith
  exact fun x ↦ (hstep ⌊2 * x⌋ x ⟨by linarith [Int.floor_le (2 * x)],
    by push_cast; linarith [Int.lt_floor_add_one (2 * x)]⟩).trans (hgrid ⌊2 * x⌋)

private lemma sum_choose_succ_sub (n : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (F k - F (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F k) -
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F (k + 2) := by
  have hsplit : ∀ G : ℕ → ℝ, ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * G k =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * G k) +
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * G (j + 1) := fun G ↦ by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    have hre : (∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℝ) * G (j + 1)) + G 0 =
        ∑ k ∈ Finset.range (n + 2), (n.choose k : ℝ) * G k := by
      rw [Finset.sum_range_succ' _ (n + 1)]; simp
    have htop : ∑ k ∈ Finset.range (n + 2), (n.choose k : ℝ) * G k =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * G k := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith [hsplit F, hsplit (fun k ↦ F (k + 1))]

private lemma hasDerivAt_forwardBSpline1D_succ {n : ℕ} (hn : 1 ≤ n) (q : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ioo (((q - 1 : ℤ) : ℝ)) (q : ℝ)) :
    HasDerivAt (forwardBSpline1D (n + 1))
      (forwardBSpline1D n y - forwardBSpline1D n (y - 1)) y := by
  rw [show forwardBSpline1D (n + 1) = BSpline.zBasis (fun j : ℤ ↦ (j : ℝ)) ((n - 1) + 1) 1 by
    ext z; dsimp [forwardBSpline1D]; congr 1; omega]
  convert BSpline.hasDerivAt_zBasis_succ monotone_intCast (n - 1) 1 hy using 1
  rw [BSpline.zBasisDeriv_apply]; dsimp only [forwardBSpline1D]
  have hshift := zBasis_intCast_shift (n - 1) 1 (-1) y
  simp only [Int.reduceNeg, sub_neg_eq_add, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at hshift
  rw [show (1 : ℤ) + 1 = 2 by omega] at hshift; rw [← hshift]
  have hnum : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [hnum, show (((1 + ((n - 1 : ℕ) : ℤ) : ℤ) : ℝ) - ((1 - 1 : ℤ) : ℝ)) = (n : ℝ) by
      rw [show (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = (n : ℤ) by omega]; norm_num,
    show (((1 + ((n - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) = (n : ℝ) by
      rw [show (1 : ℤ) + ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 by omega]; push_cast; ring,
    div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul, one_mul]; rfl

private lemma forwardBSpline1D_two_scale {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    forwardBSpline1D n x = 2 * ∑ k ∈ Finset.range (n + 1),
      (2 : ℝ) ^ (-(n : ℤ)) * (n.choose k : ℝ) * forwardBSpline1D n (2 * x - (k : ℝ)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction p generalizing x with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, sub_zero,
      forwardBSpline1D, Nat.sub_self, BSpline.zBasis_zero]
    rw [show ((1 - 1 : ℤ) : ℝ) = 0 by norm_num, show ((1 : ℤ) : ℝ) = 1 by norm_num,
      show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num]
    rcases lt_or_ge x 0 with h0 | h0; · split_ifs <;> norm_num <;> linarith
    rcases lt_or_ge x (1 / 2) with h12 | h12
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, by linarith⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h,
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]; norm_num
    rcases lt_or_ge x 1 with h1 | h1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, h1⟩ h,
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h]; norm_num
    · split_ifs <;> norm_num <;> linarith
  | succ p ih =>
    let m₀ : ℕ := p + 1; have hm₀ : 1 ≤ m₀ := Nat.le_add_left 1 p
    change forwardBSpline1D (m₀ + 1) x = 2 * ∑ k ∈ Finset.range (m₀ + 2),
      (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
        forwardBSpline1D (m₀ + 1) (2 * x - (k : ℝ))
    refine sub_eq_zero.mp (eq_zero_of_continuous_of_hasDerivAt_halfInt (g := fun y ↦
      forwardBSpline1D (m₀ + 1) y - 2 * ∑ k ∈ Finset.range (m₀ + 2),
        (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
          forwardBSpline1D (m₀ + 1) (2 * y - (k : ℝ))) ?_ ?_ ?_ x)
    · have hcont : Continuous (forwardBSpline1D (m₀ + 1)) := continuous_zBasis_intCast_succ p 1
      exact hcont.sub (continuous_const.mul (continuous_finset_sum_aux _ fun k _ ↦
        continuous_const.mul (hcont.comp ((continuous_const.mul continuous_id).sub
          continuous_const))))
    · intro m y hy
      let q : ℤ := m / 2 + 1
      have hy_q : y ∈ Set.Ioo (((q - 1 : ℤ) : ℝ)) (q : ℝ) :=
        ⟨by linarith [hy.1, (show (2 : ℝ) * ((q - 1 : ℤ) : ℝ) ≤ m by exact_mod_cast (by omega))],
         by linarith [hy.2, (show ((m + 1 : ℤ) : ℝ) ≤ 2 * (q : ℝ) by exact_mod_cast (by omega))]⟩
      have hd_term : ∀ k ∈ Finset.range (m₀ + 2),
          HasDerivAt (fun z ↦ (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
              forwardBSpline1D (m₀ + 1) (2 * z - (k : ℝ)))
            ((2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
              ((forwardBSpline1D m₀ (2 * y - (k : ℝ)) -
                forwardBSpline1D m₀ (2 * y - (k : ℝ) - 1)) * 2)) y := fun k _ ↦ by
        have hy_k : 2 * y - (k : ℝ) ∈
            Set.Ioo (((m - (k : ℤ) + 1 - 1 : ℤ) : ℝ)) (((m - (k : ℤ) + 1 : ℤ) : ℝ)) := by
          rw [show (((m - (k : ℤ) + 1 - 1 : ℤ) : ℝ)) = (m : ℝ) - k by push_cast; ring,
            show (((m - (k : ℤ) + 1 : ℤ) : ℝ)) = ((m + 1 : ℤ) : ℝ) - k by push_cast; ring]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hinner : HasDerivAt (fun z : ℝ ↦ 2 * z - (k : ℝ)) 2 y := by
          simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const (k : ℝ)
        exact ((hasDerivAt_forwardBSpline1D_succ hm₀ (m - (k : ℤ) + 1) hy_k).comp y
          hinner).const_mul _
      have hd_sum : HasDerivAt (fun z ↦ 2 * ∑ k ∈ Finset.range (m₀ + 2),
          (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
            forwardBSpline1D (m₀ + 1) (2 * z - (k : ℝ)))
          (2 * ∑ k ∈ Finset.range (m₀ + 2),
            (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
              ((forwardBSpline1D m₀ (2 * y - (k : ℝ)) -
                forwardBSpline1D m₀ (2 * y - (k : ℝ) - 1)) * 2)) y := by
        simpa [Finset.sum_fn] using (HasDerivAt.sum hd_term).const_mul (2 : ℝ)
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * 2 = 2 * (2 : ℝ) ^ (-(m₀ : ℤ)) := by
        rw [show (-((m₀ + 1 : ℕ) : ℤ)) = -(m₀ : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero,
          zpow_one]; ring
      let F : ℕ → ℝ := fun k ↦ forwardBSpline1D m₀ (2 * y - (k : ℝ))
      have hval : 2 * ∑ k ∈ Finset.range (m₀ + 2),
          (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
            ((forwardBSpline1D m₀ (2 * y - (k : ℝ)) -
              forwardBSpline1D m₀ (2 * y - (k : ℝ) - 1)) * 2) =
          forwardBSpline1D m₀ y - forwardBSpline1D m₀ (y - 1) := by
        simp_rw [show ∀ k : ℕ, (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * ((m₀ + 1).choose k : ℝ) *
            ((forwardBSpline1D m₀ (2 * y - (k : ℝ)) -
              forwardBSpline1D m₀ (2 * y - (k : ℝ) - 1)) * 2) =
            (2 * (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ))) *
              (((m₀ + 1).choose k : ℝ) * (F k - F (k + 1))) from fun k ↦ by
          dsimp [F]; rw [show 2 * y - (k : ℝ) - 1 = 2 * y - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
          ring, ← Finset.mul_sum]
        rw [← mul_assoc, show (2 : ℝ) * (2 * (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ))) =
            2 * (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℤ)) * 2 by ring, hpow,
          sum_choose_succ_sub m₀ F, mul_sub]
        simp_rw [show ∀ k : ℕ, F (k + 2) = forwardBSpline1D m₀ (2 * (y - 1) - (k : ℝ)) from
          fun k ↦ by dsimp [F]; congr 1; push_cast; ring]
        have hm1 : ∀ z : ℝ, 2 * (2 : ℝ) ^ (-(m₀ : ℤ)) *
            ∑ k ∈ Finset.range (m₀ + 1), (m₀.choose k : ℝ) * forwardBSpline1D m₀ (2 * z - k) =
            forwardBSpline1D m₀ z := fun z ↦ by
          rw [ih z hm₀, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp [F]; linarith [hm1 y, hm1 (y - 1)]
      rw [hval] at hd_sum
      have hsub := (hasDerivAt_forwardBSpline1D_succ hm₀ q hy_q).sub hd_sum
      rwa [sub_self] at hsub
    · have hz : ∀ z : ℝ, z < 0 → forwardBSpline1D (m₀ + 1) z = 0 := fun z hz ↦ by
        by_contra hne; exact not_le_of_gt hz (mem_Ico_of_forwardBSpline1D_ne_zero (by omega) hne).1
      rw [hz (-1) (by norm_num), Finset.sum_eq_zero fun k _ ↦ by
        rw [hz (2 * (-1) - (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]), mul_zero]]; ring

/-! ### 3. Unit Square $L_2$ Space and Periodized B-Spline Bessel Bounds (`Lemma 2.6`) -/

/-- The unit square $\Omega = [0, 1)^2$. -/
def unitSquare : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

theorem unitSquare_def : unitSquare = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by rfl

/-- Inner product $\langle f, g \rangle_{L_2(\Omega)} =
\int_{[0, 1)^2} f(\mathbf{x})\,g(\mathbf{x})\,d\mathbf{x}$. -/
noncomputable def unitSquareL2Inner (f g : ℝ × ℝ → ℝ) : ℝ := ∫ x in unitSquare, f x * g x

theorem unitSquareL2Inner_def (f g : ℝ × ℝ → ℝ) :
    unitSquareL2Inner f g = ∫ x in unitSquare, f x * g x := by rfl

/-- Squared $L_2(\Omega)$ norm $\|f\|_{L_2(\Omega)}^2 =
\int_{[0, 1)^2} f(\mathbf{x})^2\,d\mathbf{x}$. -/
noncomputable def unitSquareL2NormSq (f : ℝ × ℝ → ℝ) : ℝ := ∫ x in unitSquare, f x ^ 2

theorem unitSquareL2NormSq_def (f : ℝ × ℝ → ℝ) :
    unitSquareL2NormSq f = ∫ x in unitSquare, f x ^ 2 := by rfl

theorem unitSquareL2NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ unitSquareL2NormSq f :=
  setIntegral_nonneg (measurableSet_Ico.prod measurableSet_Ico) fun _ _ ↦ sq_nonneg _

/-- Unit-periodization operator $\varphi^{\mathrm{per}}(\mathbf{x}) =
\sum_{\mathbf{m} \in \mathbb{Z}^2} \varphi(x_1 + m_1, x_2 + m_2)$ on $\mathbb{R}^2$, giving
functions of fundamental period $1$ in each coordinate (`line 944`). -/
noncomputable def periodizeUnit (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' m : ℤ × ℤ, φ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ))

theorem periodizeUnit_def (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    periodizeUnit φ x = ∑' m : ℤ × ℤ, φ (x.1 + (m.1 : ℝ), x.2 + (m.2 : ℝ)) := by rfl

/-- Univariate periodized cardinal B-spline $\sum_{m \in \mathbb{Z}} B_n(a(t + m) - c)$. -/
noncomputable def bsplinePer1D (n : ℕ) (a c t : ℝ) : ℝ :=
  ∑' m : ℤ, cardinalBSpline1D n (a * (t + (m : ℝ)) - c)

theorem bsplinePer1D_def (n : ℕ) (a c t : ℝ) :
    bsplinePer1D n a c t = ∑' m : ℤ, cardinalBSpline1D n (a * (t + (m : ℝ)) - c) := by rfl

@[simp, grind =] theorem bsplinePer1D_apply (n : ℕ) (a c t : ℝ) :
    bsplinePer1D n a c t = ∑' m : ℤ, cardinalBSpline1D n (a * (t + (m : ℝ)) - c) := by rfl

private noncomputable def activeScale1D (n : ℕ) (a c t : ℝ) : Finset ℤ :=
  Finset.Icc (⌊(-(n : ℝ) + c) / a - t⌋ - 1) (⌈((n : ℝ) + c) / a - t⌉ + 1)

private noncomputable def activeScale1DIco (n : ℕ) (a c : ℝ) : Finset ℤ :=
  Finset.Icc (⌊(-(n : ℝ) + c) / a⌋ - 2) (⌈((n : ℝ) + c) / a⌉ + 1)

private lemma bsplinePer1D_term_eq_zero_of_notMem {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (c t : ℝ) {m : ℤ} (hm : m ∉ activeScale1D n a c t) :
    cardinalBSpline1D n (a * (t + (m : ℝ)) - c) = 0 := by
  by_contra hne
  have hIco := mem_Ico_of_cardinalBSpline1D_ne_zero hn hne
  have hs0 : (0 : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := by positivity
  have hsn : (((n / 2 : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show ((n / 2 : ℕ) : ℤ) ≤ (n : ℤ) by omega)
  apply hm; rw [activeScale1D, Finset.mem_Icc]; constructor
  · have h1 : (-(n : ℝ) + c) / a - t ≤ (m : ℝ) := by
      linarith [(div_le_iff₀ ha).mpr (by linarith [hIco.1] : -(n : ℝ) + c ≤ (t + m) * a)]
    have hfl : ⌊(-(n : ℝ) + c) / a - t⌋ ≤ m := Int.floor_le_iff.mpr (by linarith)
    omega
  · have h2 : (m : ℝ) ≤ ((n : ℝ) + c) / a - t := by
      linarith [(le_div_iff₀ ha).mpr (by linarith [hIco.2] : (t + m) * a ≤ (n : ℝ) + c)]
    have hcl : m ≤ ⌈((n : ℝ) + c) / a - t⌉ := Int.le_ceil_iff.mpr (by linarith)
    omega

private lemma bsplinePer1D_term_eq_zero_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (c : ℝ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {m : ℤ} (hm : m ∉ activeScale1DIco n a c) :
    cardinalBSpline1D n (a * (t + (m : ℝ)) - c) = 0 := by
  refine bsplinePer1D_term_eq_zero_of_notMem hn ha c t fun hmem ↦ hm ?_
  rw [activeScale1D, Finset.mem_Icc] at hmem; rw [activeScale1DIco, Finset.mem_Icc]
  have hfl : ⌊(-(n : ℝ) + c) / a⌋ - 1 ≤ ⌊(-(n : ℝ) + c) / a - t⌋ :=
    Int.le_floor.mpr (by push_cast; linarith [Int.floor_le ((-(n : ℝ) + c) / a), ht.2])
  have hcl : ⌈((n : ℝ) + c) / a - t⌉ ≤ ⌈((n : ℝ) + c) / a⌉ :=
    Int.ceil_le.mpr (by linarith [Int.le_ceil (((n : ℝ) + c) / a), ht.1])
  exact ⟨by omega, by omega⟩

private lemma hasSum_bsplinePer1D {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    HasSum (fun m : ℤ ↦ cardinalBSpline1D n (a * (t + (m : ℝ)) - c))
      (∑ m ∈ activeScale1D n a c t, cardinalBSpline1D n (a * (t + (m : ℝ)) - c)) :=
  hasSum_sum_of_ne_finset_zero fun _ hm ↦ bsplinePer1D_term_eq_zero_of_notMem hn ha c t hm

private lemma bsplinePer1D_eq_sum {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    bsplinePer1D n a c t =
      ∑ m ∈ activeScale1D n a c t, cardinalBSpline1D n (a * (t + (m : ℝ)) - c) :=
  (hasSum_bsplinePer1D hn ha c t).tsum_eq

theorem bsplinePer1D_nonneg {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    0 ≤ bsplinePer1D n a c t := by
  rw [bsplinePer1D_eq_sum hn ha]; exact Finset.sum_nonneg fun _ _ ↦ cardinalBSpline1D_nonneg _ _

theorem measurable_bsplinePer1D (n : ℕ) (a c : ℝ) : Measurable (bsplinePer1D n a c) :=
  Measurable.tsum fun _ ↦ (measurable_cardinalBSpline1D n).comp
    ((measurable_const.mul (measurable_id.add measurable_const)).sub measurable_const)

theorem bsplinePer1D_bdd_Ico {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, bsplinePer1D n a c t ≤ B := by
  refine ⟨((activeScale1DIco n a c).card : ℝ), Nat.cast_nonneg _, fun t ht ↦ ?_⟩
  rw [bsplinePer1D, (hasSum_sum_of_ne_finset_zero fun _ hm ↦
    bsplinePer1D_term_eq_zero_of_mem_Ico hn ha c ht hm).tsum_eq]
  simpa using Finset.sum_le_sum fun m (_ : m ∈ activeScale1DIco n a c) ↦
    cardinalBSpline1D_le_one n _

private lemma hasSum_cardinalBSpline2D_scale {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (c x : ℝ × ℝ) :
    HasSum (fun m : ℤ × ℤ ↦ cardinalBSpline2D n
      (a * (x.1 + (m.1 : ℝ)) - c.1, a * (x.2 + (m.2 : ℝ)) - c.2))
      (bsplinePer1D n a c.1 x.1 * bsplinePer1D n a c.2 x.2) := by
  have hprod : ∑ m ∈ activeScale1D n a c.1 x.1 ×ˢ activeScale1D n a c.2 x.2,
      cardinalBSpline2D n (a * (x.1 + (m.1 : ℝ)) - c.1, a * (x.2 + (m.2 : ℝ)) - c.2) =
      bsplinePer1D n a c.1 x.1 * bsplinePer1D n a c.2 x.2 := by
    rw [Finset.sum_product]; simp only [cardinalBSpline2D_apply]
    rw [← Finset.sum_mul_sum, bsplinePer1D_eq_sum hn ha c.1 x.1, bsplinePer1D_eq_sum hn ha c.2 x.2]
  refine hprod ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_product, not_and_or] at hm; rw [cardinalBSpline2D_apply]
  rcases hm with hm1 | hm2
  · rw [bsplinePer1D_term_eq_zero_of_notMem hn ha c.1 x.1 hm1, zero_mul]
  · rw [bsplinePer1D_term_eq_zero_of_notMem hn ha c.2 x.2 hm2, mul_zero]

theorem periodizeUnit_cardinalBSpline2D_scale {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (c x : ℝ × ℝ) :
    periodizeUnit (fun y ↦ cardinalBSpline2D n (a * y.1 - c.1, a * y.2 - c.2)) x =
      bsplinePer1D n a c.1 x.1 * bsplinePer1D n a c.2 x.2 :=
  (hasSum_cardinalBSpline2D_scale hn ha c x).tsum_eq

theorem integral_Ico_bsplinePer1D {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ t in Set.Ico (0 : ℝ) 1, bsplinePer1D n a c t) = 1 / a := by
  let f : ℝ → ℝ := fun y ↦ cardinalBSpline1D n (a * y - c)
  have hf_int : Integrable f volume :=
    ((integrable_cardinalBSpline1D hn).comp_sub_right c).comp_mul_left' ha.ne'
  have hvanish : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ m ∉ activeScale1DIco n a c, f (t + (m : ℝ)) = 0 :=
    fun t ht _ hm ↦ bsplinePer1D_term_eq_zero_of_mem_Ico hn ha c ht hm
  have hcongr : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      bsplinePer1D n a c t = ∑ m ∈ activeScale1DIco n a c, f (t + (m : ℝ)) :=
    fun t ht ↦ (hasSum_sum_of_ne_finset_zero (hvanish t ht)).tsum_eq
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    integral_finset_sum_aux (μ := volume.restrict (Set.Ico (0 : ℝ) 1)) (activeScale1DIco n a c)
      (f := fun m t ↦ f (t + (m : ℝ))) fun m _ ↦ (hf_int.comp_add_right (m : ℝ)).integrableOn]
  have hpart : HasSum (fun m : ℤ ↦ ∫ y in Set.Ico (m : ℝ) (((m + 1 : ℤ) : ℝ)), f y)
      (∫ y : ℝ, f y) := by
    have hdisj : Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (Set.Ico (m₁ : ℝ) (((m₁ + 1 : ℤ) : ℝ)))
          (Set.Ico (m₂ : ℝ) (((m₂ + 1 : ℤ) : ℝ))) := fun m₁ m₂ hne ↦
      Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ by linarith [hx1.2, hx2.1, (show ((m₁ + 1 : ℤ) : ℝ) ≤ m₂ by exact_mod_cast h)])
        (fun h ↦ by linarith [hx2.2, hx1.1, (show ((m₂ + 1 : ℤ) : ℝ) ≤ m₁ by exact_mod_cast h)])
    have h := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj hf_int.integrableOn
    rwa [show (⋃ m : ℤ, Set.Ico (m : ℝ) (((m + 1 : ℤ) : ℝ))) = Set.univ by
      simpa [Int.cast_add, Int.cast_one] using (iUnion_Ico_intCast (α := ℝ)), setIntegral_univ] at h
  simp_rw [setIntegral_Ico_zero_one_add_int f]
  rw [← hpart.unique (hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [← setIntegral_Ico_zero_one_add_int f m,
      setIntegral_congr_fun measurableSet_Ico fun t ht ↦ hvanish t ht m hm]; simp)]
  dsimp [f]
  rw [Measure.integral_comp_mul_left (fun z ↦ cardinalBSpline1D n (z - c)) a,
    integral_sub_right_eq_self, integral_cardinalBSpline1D hn, smul_eq_mul, mul_one,
    abs_of_nonneg (inv_pos.mpr ha).le, one_div]

private noncomputable abbrev phiGridPer1D (n J : ℕ) (j : Fin (2 ^ J)) (t : ℝ) : ℝ :=
  bsplinePer1D n ((2 : ℝ) ^ J) (j.val : ℝ) t

private lemma periodizeUnit_cardinalBSpline2D_eq_mul {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) (x : ℝ × ℝ) :
    periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x =
      phiGridPer1D n J k.1 x.1 * phiGridPer1D n J k.2 x.2 :=
  periodizeUnit_cardinalBSpline2D_scale hn (pow_pos zero_lt_two J) (k.1.val, k.2.val) x

private def divModEquiv (N : ℕ) (hN : 0 < N) : Fin N × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) - (N : ℤ) * p.2
  invFun r := (⟨(r % (N : ℤ)).toNat, by
    have := Int.emod_lt_of_pos r (Nat.cast_pos.mpr hN)
    have := Int.emod_nonneg r (Nat.cast_ne_zero.mpr hN.ne'); omega⟩, -(r / (N : ℤ)))
  left_inv := fun ⟨⟨j, hj⟩, m⟩ ↦ by
    have hNp : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
    ext
    · dsimp; rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr hj)]
      exact Nat.cast_injective (Int.toNat_of_nonneg (Nat.cast_nonneg j))
    · dsimp; rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_ediv_left _ _ hNp.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg j) (Nat.cast_lt.mpr hj), zero_add, neg_neg]
  right_inv r := by
    dsimp; rw [Int.toNat_of_nonneg (Int.emod_nonneg r (Nat.cast_ne_zero.mpr hN.ne')), mul_neg,
      sub_neg_eq_add]
    exact Int.emod_add_mul_ediv r (N : ℤ)

private lemma sum_phiGridPer1D_eq_one {n J : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (∑ j : Fin (2 ^ J), phiGridPer1D n J j t) = 1 := by
  have hsum_prod : HasSum (fun p : Fin (2 ^ J) × ℤ ↦
      cardinalBSpline1D n ((2 : ℝ) ^ J * t - (((p.1.val : ℤ) - (2 ^ J : ℤ) * p.2 : ℤ) : ℝ))) 1 :=
    (divModEquiv (2 ^ J) (pow_pos zero_lt_two J)).hasSum_iff.mpr
      (hasSum_cardinalBSpline1D_sub n ((2 : ℝ) ^ J * t))
  have hterm : ∀ (j : Fin (2 ^ J)) (m : ℤ), (2 : ℝ) ^ J * (t + (m : ℝ)) - (j.val : ℝ) =
      (2 : ℝ) ^ J * t - (((j.val : ℤ) - (2 ^ J : ℤ) * m : ℤ) : ℝ) := fun _ _ ↦ by push_cast; ring
  have htsum := hsum_prod.tsum_eq
  rw [hsum_prod.summable.tsum_prod' fun j ↦ ?_, tsum_fintype] at htsum
  · exact (Finset.sum_congr rfl fun j _ ↦ tsum_congr fun m ↦ by rw [hterm j m]).trans htsum
  · simp_rw [← hterm j]
    exact (hasSum_bsplinePer1D hn (pow_pos zero_lt_two J) (j.val : ℝ) t).summable

theorem sum_periodizeUnit_cardinalBSpline2D_eq_one {n J : ℕ} (hn : 1 ≤ n) (x : ℝ × ℝ) :
    (∑ k : Grid (2 ^ J), periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x) = 1 := by
  simp_rw [periodizeUnit_cardinalBSpline2D_eq_mul hn]
  rw [Fintype.sum_prod_type]; dsimp only
  rw [← Finset.sum_mul_sum, sum_phiGridPer1D_eq_one hn, sum_phiGridPer1D_eq_one hn, mul_one]

theorem integral_unitSquare_periodizeUnit_cardinalBSpline2D {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) :
    (∫ x in unitSquare, periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x) =
      1 / (2 : ℝ) ^ (2 * J) := by
  simp_rw [periodizeUnit_cardinalBSpline2D_eq_mul hn k]
  rw [unitSquare_def, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, integral_prod_mul,
    integral_Ico_bsplinePer1D hn (pow_pos zero_lt_two J),
    integral_Ico_bsplinePer1D hn (pow_pos zero_lt_two J)]
  simp only [one_div]; rw [← mul_inv, ← pow_add, two_mul]

theorem periodizeUnit_cardinalBSpline2D_nonneg {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) (x : ℝ × ℝ) :
    0 ≤ periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x := by
  rw [periodizeUnit_cardinalBSpline2D_eq_mul hn]
  exact mul_nonneg (bsplinePer1D_nonneg hn (pow_pos zero_lt_two J) _ _)
    (bsplinePer1D_nonneg hn (pow_pos zero_lt_two J) _ _)

theorem periodizeUnit_cardinalBSpline2D_le_one {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) (x : ℝ × ℝ) :
    periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x ≤ 1 :=
  sum_periodizeUnit_cardinalBSpline2D_eq_one hn x ▸
    Finset.single_le_sum (fun m _ ↦ periodizeUnit_cardinalBSpline2D_nonneg hn m x)
      (Finset.mem_univ k)

theorem measurable_periodizeUnit_cardinalBSpline2D {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) :
    Measurable (periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ)))) := by
  rw [funext (periodizeUnit_cardinalBSpline2D_eq_mul hn k)]
  exact ((measurable_bsplinePer1D n _ _).comp measurable_fst).mul
    ((measurable_bsplinePer1D n _ _).comp measurable_snd)

theorem isFiniteMeasure_restrict_unitSquare :
    IsFiniteMeasure (volume.restrict unitSquare) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, unitSquare_def,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod]
  simp [Real.volume_Ico]

theorem integrable_periodizeUnit_cardinalBSpline2D {n J : ℕ} (hn : 1 ≤ n)
    (k : Grid (2 ^ J)) :
    Integrable (periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))))
      (volume.restrict unitSquare) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_periodizeUnit_cardinalBSpline2D hn k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
  exact periodizeUnit_cardinalBSpline2D_le_one hn k x

theorem integrable_mul_periodizeUnit_cardinalBSpline2D {n J : ℕ} (hn : 1 ≤ n)
    {u : ℝ × ℝ → ℝ} (hu : Integrable u (volume.restrict unitSquare)) (k : Grid (2 ^ J)) :
    Integrable (fun x ↦ u x * periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x)
      (volume.restrict unitSquare) := by
  refine hu.norm.mono' (hu.aestronglyMeasurable.mul
    (measurable_periodizeUnit_cardinalBSpline2D hn k).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (periodizeUnit_cardinalBSpline2D_le_one hn k x)

/-- Sharp Schur-type Bessel bound (`1 / 2 ^ (2 * J)` prefactor) underlying both the periodized
Bessel inequality and contractive MRA projections. -/
theorem bessel_sharp {n J : ℕ} (hn : 1 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict unitSquare)) :
    ∑ k : Grid (2 ^ J),
      (unitSquareL2Inner u (fun x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x)) ^ 2 ≤
      (1 / (2 : ℝ) ^ (2 * J)) * unitSquareL2NormSq u := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let Φ : Grid (2 ^ J) → ℝ × ℝ → ℝ := fun k x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D n
    ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x
  have hu2Φ_int : ∀ k : Grid (2 ^ J), Integrable (fun x ↦ u x ^ 2 * Φ k x)
      (volume.restrict unitSquare) :=
    fun k ↦ integrable_mul_periodizeUnit_cardinalBSpline2D hn hu.integrable_sq k
  have hterm : ∀ k : Grid (2 ^ J), unitSquareL2Inner u (Φ k) ^ 2 ≤
      (1 / (2 : ℝ) ^ (2 * J)) * ∫ x in unitSquare, u x ^ 2 * Φ k x := fun k ↦ by
    set c : ℝ := unitSquareL2Inner u (Φ k); set a : ℝ := (2 : ℝ) ^ (2 * J) * c
    have huΦ := integrable_mul_periodizeUnit_cardinalBSpline2D hn (hu.integrable one_le_two) k
    have hΦ := integrable_periodizeUnit_cardinalBSpline2D hn k
    have hnn : 0 ≤ ∫ x in unitSquare, (u x - a) ^ 2 * Φ k x :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
        (periodizeUnit_cardinalBSpline2D_nonneg hn k x)
    have hexpand : (∫ x in unitSquare, (u x - a) ^ 2 * Φ k x) =
        (∫ x in unitSquare, u x ^ 2 * Φ k x) - (2 : ℝ) ^ (2 * J) * c ^ 2 := by
      have hadd := integral_add (μ := volume.restrict unitSquare)
        ((hu2Φ_int k).sub (huΦ.const_mul (2 * a))) (hΦ.const_mul (a ^ 2))
      have hsub := integral_sub (μ := volume.restrict unitSquare) (hu2Φ_int k)
        (huΦ.const_mul (2 * a))
      dsimp at hadd hsub
      rw [show (fun x ↦ (u x - a) ^ 2 * Φ k x) =
          fun x ↦ (u x ^ 2 * Φ k x - 2 * a * (u x * Φ k x)) + a ^ 2 * Φ k x by ext x; ring,
        hadd, hsub, integral_const_mul, integral_const_mul,
        show (∫ x in unitSquare, Φ k x) = 1 / (2 : ℝ) ^ (2 * J) from
          integral_unitSquare_periodizeUnit_cardinalBSpline2D hn k]
      dsimp [a, c]; rw [unitSquareL2Inner_def]
      field_simp [pow_ne_zero (2 * J) (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
    rw [hexpand] at hnn; rw [one_div, le_inv_mul_iff₀ (pow_pos zero_lt_two (2 * J))]; linarith
  calc ∑ k : Grid (2 ^ J), unitSquareL2Inner u (Φ k) ^ 2
      ≤ ∑ k : Grid (2 ^ J), (1 / (2 : ℝ) ^ (2 * J)) * ∫ x in unitSquare, u x ^ 2 * Φ k x :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (1 / (2 : ℝ) ^ (2 * J)) * unitSquareL2NormSq u := by
        rw [← Finset.mul_sum, ← integral_finset_sum_aux _ fun k _ ↦ hu2Φ_int k,
          unitSquareL2NormSq_def]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp; rw [← Finset.mul_sum, sum_periodizeUnit_cardinalBSpline2D_eq_one hn x, mul_one]

/-- Bessel property of periodized scale-$J$ tensor-product cardinal B-splines on
$L_2([0, 1)^2)$. -/
theorem lemma3_bessel {n J : ℕ} (hn : 1 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict unitSquare)) :
    ∑ k : Grid (2 ^ J),
      (unitSquareL2Inner u (fun x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x)) ^ 2 ≤
      ((n : ℝ) ^ 2 / (2 : ℝ) ^ (2 * J)) * unitSquareL2NormSq u :=
  (bessel_sharp hn hu).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
      (by positivity)) (unitSquareL2NormSq_nonneg u))

/-- Sharp adjoint Bessel bound (`1 / 2 ^ (2 * J)` prefactor) for periodized scale-$J$ cardinal
B-spline interpolation. -/
theorem adjoint_bessel_sharp {n J : ℕ} (hn : 1 ≤ n) (u : Grid (2 ^ J) → ℝ) :
    unitSquareL2NormSq (fun x ↦ ∑ k : Grid (2 ^ J), u k *
      periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x) ≤
      (1 / (2 : ℝ) ^ (2 * J)) * gridL2NormSq u := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let Φ : Grid (2 ^ J) → ℝ × ℝ → ℝ := fun k x ↦ periodizeUnit (fun y ↦ cardinalBSpline2D n
    ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x
  let S : ℝ × ℝ → ℝ := fun x ↦ ∑ k : Grid (2 ^ J), u k * Φ k x
  have hΦ_int : ∀ k : Grid (2 ^ J), Integrable (Φ k) (volume.restrict unitSquare) :=
    fun k ↦ integrable_periodizeUnit_cardinalBSpline2D hn k
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_periodizeUnit_cardinalBSpline2D hn k)
  have hS2_int : Integrable (fun x ↦ S x ^ 2) (volume.restrict unitSquare) := by
    refine (integrable_const ((∑ k : Grid (2 ^ J), |u k|) ^ 2)).mono'
      (hS_meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)) 2
    rw [abs_mul, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (periodizeUnit_cardinalBSpline2D_le_one hn k x)
  have hpt : ∀ x : ℝ × ℝ, S x ^ 2 ≤ ∑ k : Grid (2 ^ J), u k ^ 2 * Φ k x := fun x ↦ by
    have hnn : 0 ≤ ∑ k : Grid (2 ^ J), (u k - S x) ^ 2 * Φ k x := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (periodizeUnit_cardinalBSpline2D_nonneg hn k x)
    simp_rw [show ∀ k : Grid (2 ^ J), (u k - S x) ^ 2 * Φ k x =
      u k ^ 2 * Φ k x - 2 * S x * (u k * Φ k x) + S x ^ 2 * Φ k x from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn
    rw [show (∑ k : Grid (2 ^ J), u k * Φ k x) = S x from rfl,
      sum_periodizeUnit_cardinalBSpline2D_eq_one hn x] at hnn; linarith
  rw [unitSquareL2NormSq_def]
  calc (∫ x in unitSquare, S x ^ 2)
      ≤ ∫ x in unitSquare, ∑ k : Grid (2 ^ J), u k ^ 2 * Φ k x :=
        integral_mono hS2_int (integrable_finset_sum_aux _ fun k _ ↦ (hΦ_int k).const_mul _) hpt
    _ = (1 / (2 : ℝ) ^ (2 * J)) * gridL2NormSq u := by
        rw [integral_finset_sum_aux _ fun k _ ↦ (hΦ_int k).const_mul _]
        simp_rw [integral_const_mul,
          show ∀ k : Grid (2 ^ J), (∫ x in unitSquare, Φ k x) = 1 / (2 : ℝ) ^ (2 * J) from
            fun k ↦ integral_unitSquare_periodizeUnit_cardinalBSpline2D hn k,
          ← Finset.sum_mul, mul_comm, gridL2NormSq_def]

/-- Adjoint Bessel property of periodized scale-$J$ tensor-product cardinal B-spline synthesis on
$\ell_2(\boldsymbol{\Omega})$. -/
theorem lemma3_adjoint_bessel {n J : ℕ} (hn : 1 ≤ n) (u : Grid (2 ^ J) → ℝ) :
    unitSquareL2NormSq (fun x ↦ ∑ k : Grid (2 ^ J), u k *
      periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x) ≤
      ((n : ℝ) ^ 2 / (2 : ℝ) ^ (2 * J)) * gridL2NormSq u :=
  (adjoint_bessel_sharp hn u).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
      (by positivity)) (gridL2NormSq_nonneg u))

/-! ### 4. Quasi-Affine Framelets, MRA Cascade, and Asymptotic Function Approximation -/

private lemma support_bsplineMask2D_subset (n : ℕ) (α : BandIdx n) :
    (bsplineMask2D n α).support ⊆
      (bsplineMask1D n α.1).support ×ˢ (bsplineMask1D n α.2).support := by
  intro k hk; rw [Finsupp.mem_support_iff, bsplineMask2D_apply] at hk
  rcases mul_ne_zero_iff.mp hk with ⟨h1, h2⟩
  exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩

/-- Univariate centered B-spline two-scale refinement equation. -/
theorem cardinalBSpline1D_two_scale {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    cardinalBSpline1D n x = 2 * ∑ k ∈ (bsplineMask1D n 0).support,
      bsplineMask1D n 0 k * cardinalBSpline1D n (2 * x - (k : ℝ)) := by
  let s : ℤ := ((n / 2 : ℕ) : ℤ)
  have hsub : (bsplineMask1D n 0).support ⊆ Finset.Icc (-s) ((n : ℤ) - s) := fun k hk ↦ by
    rw [Finsupp.mem_support_iff, bsplineMask1D_zero_apply, iterConv1D_avgFilter1D_apply] at hk
    rw [Finset.mem_Icc]; split_ifs at hk with h; · omega
    · exact absurd (mul_zero _) hk
  rw [Finset.sum_subset hsub (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_mul]),
    cardinalBSpline1D_eq_forward_shift, forwardBSpline1D_two_scale hn (x + (s : ℝ))]
  congr 1; refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - s)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨(k + s).toNat, by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hk; omega⟩) fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [bsplineMask1D_zero_apply, sub_add_cancel, iterConv1D_avgFilter1D_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.cast_nonneg m, by omega⟩ h, Int.toNat_natCast,
    cardinalBSpline1D_eq_forward_shift]
  congr 2; change 2 * (x + (s : ℝ)) - (m : ℝ) = 2 * x - (((m : ℤ) - s : ℤ) : ℝ) + (s : ℝ)
  push_cast; ring

/-- Two-dimensional tensor-product cardinal B-spline two-scale refinement. -/
theorem cardinalBSpline2D_two_scale {n : ℕ} (hn : 1 ≤ n) (x : ℝ × ℝ) :
    cardinalBSpline2D n x = 4 * ∑ k ∈ (bsplineMask2D n (0, 0)).support,
      bsplineMask2D n (0, 0) k *
        cardinalBSpline2D n (2 * x.1 - (k.1 : ℝ), 2 * x.2 - (k.2 : ℝ)) := by
  rw [Finset.sum_subset (support_bsplineMask2D_subset n (0, 0)) (fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zero_mul]), Finset.sum_product, cardinalBSpline2D_apply,
    cardinalBSpline1D_two_scale hn x.1, cardinalBSpline1D_two_scale hn x.2,
    show (2 * ∑ k₁ ∈ (bsplineMask1D n 0).support,
        bsplineMask1D n 0 k₁ * cardinalBSpline1D n (2 * x.1 - k₁)) *
      (2 * ∑ k₂ ∈ (bsplineMask1D n 0).support,
        bsplineMask1D n 0 k₂ * cardinalBSpline1D n (2 * x.2 - k₂)) =
      4 * ((∑ k₁ ∈ (bsplineMask1D n 0).support,
          bsplineMask1D n 0 k₁ * cardinalBSpline1D n (2 * x.1 - k₁)) *
        (∑ k₂ ∈ (bsplineMask1D n 0).support,
          bsplineMask1D n 0 k₂ * cardinalBSpline1D n (2 * x.2 - k₂))) by ring, Finset.sum_mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [bsplineMask2D_apply, cardinalBSpline2D_apply]; dsimp; ring

/-- Two-dimensional tensor-product B-spline framelets $\psi_{\boldsymbol{\alpha}}$. -/
noncomputable def framelet2D (n : ℕ) (α : BandIdx n) (x : ℝ × ℝ) : ℝ :=
  4 * ∑ k ∈ (bsplineMask2D n α).support,
    bsplineMask2D n α k * cardinalBSpline2D n (2 * x.1 - (k.1 : ℝ), 2 * x.2 - (k.2 : ℝ))

theorem framelet2D_def (n : ℕ) (α : BandIdx n) : framelet2D n α = fun x ↦
    4 * ∑ k ∈ (bsplineMask2D n α).support,
      bsplineMask2D n α k * cardinalBSpline2D n (2 * x.1 - (k.1 : ℝ), 2 * x.2 - (k.2 : ℝ)) := by rfl

@[simp, grind =] theorem framelet2D_apply (n : ℕ) (α : BandIdx n) (x : ℝ × ℝ) :
    framelet2D n α x = 4 * ∑ k ∈ (bsplineMask2D n α).support,
      bsplineMask2D n α k * cardinalBSpline2D n (2 * x.1 - (k.1 : ℝ), 2 * x.2 - (k.2 : ℝ)) := by rfl

theorem framelet2D_zero {n : ℕ} (hn : 1 ≤ n) : framelet2D n (0, 0) = cardinalBSpline2D n :=
  funext fun x ↦ (cardinalBSpline2D_two_scale hn x).symm

/-- Quasi-affine wavelet framelet $\psi_{\boldsymbol{\alpha}, l, \mathbf{k}}$ at reference scale
$J \in \mathbb{N}$. -/
noncomputable def qaFramelet (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ :=
  if (J : ℤ) ≤ l then
    (2 : ℝ) ^ l * framelet2D n α ((2 : ℝ) ^ l * x.1 - (k.1 : ℝ), (2 : ℝ) ^ l * x.2 - (k.2 : ℝ))
  else
    (2 : ℝ) ^ (2 * l - (J : ℤ)) *
      framelet2D n α ((2 : ℝ) ^ l * x.1 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.1 : ℝ),
        (2 : ℝ) ^ l * x.2 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.2 : ℝ))

theorem qaFramelet_def (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ) :
    qaFramelet n J α l k = fun x ↦ if (J : ℤ) ≤ l then
      (2 : ℝ) ^ l * framelet2D n α ((2 : ℝ) ^ l * x.1 - (k.1 : ℝ), (2 : ℝ) ^ l * x.2 - (k.2 : ℝ))
    else (2 : ℝ) ^ (2 * l - (J : ℤ)) *
      framelet2D n α ((2 : ℝ) ^ l * x.1 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.1 : ℝ),
        (2 : ℝ) ^ l * x.2 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.2 : ℝ)) := by rfl

@[simp, grind =] theorem qaFramelet_apply (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ)
    (x : ℝ × ℝ) : qaFramelet n J α l k x = if (J : ℤ) ≤ l then
      (2 : ℝ) ^ l * framelet2D n α ((2 : ℝ) ^ l * x.1 - (k.1 : ℝ), (2 : ℝ) ^ l * x.2 - (k.2 : ℝ))
    else (2 : ℝ) ^ (2 * l - (J : ℤ)) *
      framelet2D n α ((2 : ℝ) ^ l * x.1 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.1 : ℝ),
        (2 : ℝ) ^ l * x.2 - (2 : ℝ) ^ (l - (J : ℤ)) * (k.2 : ℝ)) := by rfl

/-- Unit-periodized quasi-affine framelet $\psi_{\boldsymbol{\alpha}, l, \mathbf{k}}^{\mathrm{per}}$
on $[0, 1)^2$. -/
noncomputable def qaFrameletPer (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ :=
  periodizeUnit (qaFramelet n J α l k) x

theorem qaFrameletPer_def (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ) :
    qaFrameletPer n J α l k = periodizeUnit (qaFramelet n J α l k) := by rfl

@[simp, grind =] theorem qaFrameletPer_apply (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ)
    (x : ℝ × ℝ) : qaFrameletPer n J α l k x = periodizeUnit (qaFramelet n J α l k) x := by rfl

/-- Equivalence between unit spatial periodization and shift-index periodization with period
$2^{\max\{l, J\}}$. -/
theorem qaFrameletPer_eq_tsum_shift_period (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ)
    (x : ℝ × ℝ) : qaFrameletPer n J α l k x = ∑' m : ℤ × ℤ,
      qaFramelet n J α l (k.1 - (2 : ℤ) ^ (max l (J : ℤ)).toNat * m.1,
        k.2 - (2 : ℤ) ^ (max l (J : ℤ)).toNat * m.2) x := by
  rw [qaFrameletPer_apply, periodizeUnit_def]; refine tsum_congr fun m ↦ ?_
  rw [qaFramelet_apply, qaFramelet_apply]
  by_cases hJl : (J : ℤ) ≤ l
  · have hP : (((2 : ℤ) ^ (max l (J : ℤ)).toNat : ℤ) : ℝ) = (2 : ℝ) ^ l := by
      rw [max_eq_left hJl]; push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [hJl, ↓reduceIte, Int.cast_sub, Int.cast_mul, hP]
    congr 2; ext <;> dsimp <;> ring
  · have hP : (((2 : ℤ) ^ (max l (J : ℤ)).toNat : ℤ) : ℝ) = (2 : ℝ) ^ (J : ℤ) := by
      rw [max_eq_right (le_of_not_ge hJl), Int.toNat_natCast]; push_cast; rw [zpow_natCast]
    have hmul : (2 : ℝ) ^ (l - (J : ℤ)) * (2 : ℝ) ^ (J : ℤ) = (2 : ℝ) ^ l := by
      rw [← zpow_add₀ two_ne_zero, sub_add_cancel]
    simp only [hJl, ↓reduceIte, Int.cast_sub, Int.cast_mul, hP]
    congr 2; ext
    · dsimp
      calc (2 : ℝ) ^ l * (x.1 + m.1) - (2 : ℝ) ^ (l - (J : ℤ)) * k.1
          = (2 : ℝ) ^ l * x.1 - ((2 : ℝ) ^ (l - (J : ℤ)) * k.1 -
              ((2 : ℝ) ^ (l - (J : ℤ)) * (2 : ℝ) ^ (J : ℤ)) * m.1) := by rw [hmul]; ring
        _ = _ := by ring
    · dsimp
      calc (2 : ℝ) ^ l * (x.2 + m.2) - (2 : ℝ) ^ (l - (J : ℤ)) * k.2
          = (2 : ℝ) ^ l * x.2 - ((2 : ℝ) ^ (l - (J : ℤ)) * k.2 -
              ((2 : ℝ) ^ (l - (J : ℤ)) * (2 : ℝ) ^ (J : ℤ)) * m.2) := by rw [hmul]; ring
        _ = _ := by ring

private lemma qaFrameletPer_periodic_shift (n J : ℕ) (α : BandIdx n) (l : ℤ) (k q : ℤ × ℤ)
    (x : ℝ × ℝ) :
    qaFrameletPer n J α l (k.1 + (2 : ℤ) ^ (max l (J : ℤ)).toNat * q.1,
      k.2 + (2 : ℤ) ^ (max l (J : ℤ)).toNat * q.2) x = qaFrameletPer n J α l k x := by
  rw [qaFrameletPer_eq_tsum_shift_period, qaFrameletPer_eq_tsum_shift_period,
    ← (Equiv.addRight q).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  change qaFramelet n J α l
    (k.1 + (2 : ℤ) ^ (max l (J : ℤ)).toNat * q.1 -
      (2 : ℤ) ^ (max l (J : ℤ)).toNat * (m + q).1,
     k.2 + (2 : ℤ) ^ (max l (J : ℤ)).toNat * q.2 -
      (2 : ℤ) ^ (max l (J : ℤ)).toNat * (m + q).2) x = _
  congr 1; ext <;> dsimp <;> ring

/-- Normalization prefactor for expressing a periodized quasi-affine framelet at scale $l$
in terms of cardinal B-splines at scale $l + 1$. -/
noncomputable def qaScalePrefactor (J : ℕ) (l : ℤ) : ℝ :=
  if (J : ℤ) ≤ l then 4 * (2 : ℝ) ^ l else 4 * (2 : ℝ) ^ (2 * l - (J : ℤ))

theorem qaScalePrefactor_def (J : ℕ) (l : ℤ) :
    qaScalePrefactor J l =
      if (J : ℤ) ≤ l then 4 * (2 : ℝ) ^ l else 4 * (2 : ℝ) ^ (2 * l - (J : ℤ)) := by rfl

/-- Spatial shift scaling factor for expressing a quasi-affine framelet at scale $l$ in terms
of cardinal B-splines at scale $l + 1$. -/
noncomputable def qaShiftScale (J : ℕ) (l : ℤ) : ℝ :=
  if (J : ℤ) ≤ l then 2 else (2 : ℝ) ^ (l + 1 - (J : ℤ))

theorem qaShiftScale_def (J : ℕ) (l : ℤ) :
    qaShiftScale J l = if (J : ℤ) ≤ l then 2 else (2 : ℝ) ^ (l + 1 - (J : ℤ)) := by rfl

theorem qaFramelet_eq_sum_bspline (n J : ℕ) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ)
    (y : ℝ × ℝ) :
    qaFramelet n J α l k y = qaScalePrefactor J l *
      ∑ r ∈ (bsplineMask2D n α).support, bsplineMask2D n α r * cardinalBSpline2D n
        ((2 : ℝ) ^ (l + 1) * y.1 - (qaShiftScale J l * (k.1 : ℝ) + (r.1 : ℝ)),
         (2 : ℝ) ^ (l + 1) * y.2 - (qaShiftScale J l * (k.2 : ℝ) + (r.2 : ℝ))) := by
  rw [qaFramelet_apply, qaScalePrefactor, qaShiftScale]
  have h2l1 : (2 : ℝ) ^ (l + 1) = 2 * (2 : ℝ) ^ l := by
    rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
  by_cases hJl : (J : ℤ) ≤ l
  · simp only [hJl, ↓reduceIte, framelet2D_apply, h2l1]
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ l) 4]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; ext <;> dsimp <;> ring
  · have h2sub : (2 : ℝ) ^ (l + 1 - (J : ℤ)) = 2 * (2 : ℝ) ^ (l - (J : ℤ)) := by
      rw [show l + 1 - (J : ℤ) = (l - (J : ℤ)) + 1 by omega, zpow_add₀ two_ne_zero, zpow_one,
        mul_comm]
    simp only [hJl, ↓reduceIte, framelet2D_apply, h2l1, h2sub]
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (2 * l - (J : ℤ))) 4]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; ext <;> dsimp <;> ring

theorem qaFrameletPer_eq_sum_bsplinePer1D {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n) (l : ℤ)
    (k : ℤ × ℤ) (x : ℝ × ℝ) :
    qaFrameletPer n J α l k x = qaScalePrefactor J l *
      ∑ r ∈ (bsplineMask2D n α).support, bsplineMask2D n α r *
        (bsplinePer1D n ((2 : ℝ) ^ (l + 1)) (qaShiftScale J l * (k.1 : ℝ) + (r.1 : ℝ)) x.1 *
         bsplinePer1D n ((2 : ℝ) ^ (l + 1)) (qaShiftScale J l * (k.2 : ℝ) + (r.2 : ℝ)) x.2) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := zpow_pos zero_lt_two _
  rw [qaFrameletPer_apply, periodizeUnit_def]; simp_rw [qaFramelet_eq_sum_bspline]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun r _ ↦
    (hasSum_cardinalBSpline2D_scale hn ha
      (qaShiftScale J l * (k.1 : ℝ) + r.1,
        qaShiftScale J l * (k.2 : ℝ) + r.2) x).summable.mul_left _]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tsum_mul_left, (hasSum_cardinalBSpline2D_scale hn ha
    (qaShiftScale J l * (k.1 : ℝ) + (r.1 : ℝ),
      qaShiftScale J l * (k.2 : ℝ) + (r.2 : ℝ)) x).tsum_eq]

theorem measurable_qaFrameletPer {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n) (l : ℤ)
    (k : ℤ × ℤ) : Measurable (qaFrameletPer n J α l k) := by
  rw [funext (qaFrameletPer_eq_sum_bsplinePer1D hn α l k)]
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul ?_)
  exact ((measurable_bsplinePer1D n _ _).comp measurable_fst).mul
    ((measurable_bsplinePer1D n _ _).comp measurable_snd)

theorem exists_bound_unitSquare_qaFrameletPer {n J : ℕ} (hn : 1 ≤ n) (α : BandIdx n)
    (l : ℤ) (k : ℤ × ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ unitSquare, |qaFrameletPer n J α l k x| ≤ B := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := zpow_pos zero_lt_two _
  choose B₁ hB₁_nn hB₁ using fun r : ℤ × ℤ ↦
    bsplinePer1D_bdd_Ico hn ha (qaShiftScale J l * (k.1 : ℝ) + (r.1 : ℝ))
  choose B₂ hB₂_nn hB₂ using fun r : ℤ × ℤ ↦
    bsplinePer1D_bdd_Ico hn ha (qaShiftScale J l * (k.2 : ℝ) + (r.2 : ℝ))
  refine ⟨|qaScalePrefactor J l| * ∑ r ∈ (bsplineMask2D n α).support,
      |bsplineMask2D n α r| * (B₁ r * B₂ r),
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (hB₁_nn r) (hB₂_nn r))), fun x hx ↦ ?_⟩
  rw [unitSquare_def] at hx; rw [qaFrameletPer_eq_sum_bsplinePer1D hn, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ ↦ ?_)) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg (bsplinePer1D_nonneg hn ha _ _),
    abs_of_nonneg (bsplinePer1D_nonneg hn ha _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hB₁ r x.1 hx.1) (hB₂ r x.2 hx.2) (bsplinePer1D_nonneg hn ha _ _) (hB₁_nn r))
    (abs_nonneg _)

theorem integrable_mul_qaFrameletPer {n J : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare)) (α : BandIdx n) (l : ℤ) (k : ℤ × ℤ) :
    Integrable (fun x ↦ f x * qaFrameletPer n J α l k x) (volume.restrict unitSquare) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  obtain ⟨B, _, hB⟩ := exists_bound_unitSquare_qaFrameletPer hn α l k
  refine ((hf.integrable one_le_two).norm.mul_const B).mono' (hf.aestronglyMeasurable.mul
    (measurable_qaFrameletPer hn α l k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with x hx
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)

/-- Periodized scale-$J$ scaling function $\phi_{J, \mathbf{k}}^{\mathrm{per}} =
\psi_{\mathbf{0}, J, \mathbf{k}}^{\mathrm{per}}$. -/
noncomputable def scalingPer (n J : ℕ) (k : Grid (2 ^ J)) (x : ℝ × ℝ) : ℝ :=
  qaFrameletPer n J (0, 0) (J : ℤ) (k.1.val, k.2.val) x

theorem scalingPer_def (n J : ℕ) (k : Grid (2 ^ J)) :
    scalingPer n J k = qaFrameletPer n J (0, 0) (J : ℤ) (k.1.val, k.2.val) := by rfl

@[simp, grind =] theorem scalingPer_apply (n J : ℕ) (k : Grid (2 ^ J)) (x : ℝ × ℝ) :
    scalingPer n J k x = qaFrameletPer n J (0, 0) (J : ℤ) (k.1.val, k.2.val) x := by rfl

theorem scalingPer_eq_pow_mul_periodizeUnit {n J : ℕ} (hn : 1 ≤ n) (k : Grid (2 ^ J))
    (x : ℝ × ℝ) : scalingPer n J k x = (2 : ℝ) ^ J * periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x := by
  rw [scalingPer_apply, qaFrameletPer_apply, periodizeUnit_def, periodizeUnit_def, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by
    rw [qaFramelet_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, framelet2D_zero hn,
      zpow_natCast]; rfl

/-- Discrete image $\mathbf{f}[\mathbf{k}] = 2^J \langle f, \phi_{J, \mathbf{k}}^{\mathrm{per}}
\rangle_{L_2(\Omega)}$ sampled from $f \in L_2(\Omega)$. -/
noncomputable def sampledImage (n J : ℕ) (f : ℝ × ℝ → ℝ) (k : Grid (2 ^ J)) : ℝ :=
  (2 : ℝ) ^ J * unitSquareL2Inner f (scalingPer n J k)

theorem sampledImage_def (n J : ℕ) (f : ℝ × ℝ → ℝ) (k : Grid (2 ^ J)) :
    sampledImage n J f k = (2 : ℝ) ^ J * unitSquareL2Inner f (scalingPer n J k) := by rfl

/-- B-spline quasi-interpolant $u_J(\mathbf{x}) = \sum_{\mathbf{k} \in \boldsymbol{\Omega}}
\mathbf{u}[\mathbf{k}]\,\phi^{\mathrm{per}}(2^J \mathbf{x} - \mathbf{k})$. -/
noncomputable def interpFunction (n J : ℕ) (u : Grid (2 ^ J) → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ k : Grid (2 ^ J), u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
    ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x

theorem interpFunction_def (n J : ℕ) (u : Grid (2 ^ J) → ℝ) (x : ℝ × ℝ) :
    interpFunction n J u x = ∑ k : Grid (2 ^ J), u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x := by rfl

/-- Dyadic regularization weights $\lambda_{l, \boldsymbol{\alpha}}[\mathbf{k}] =
2^{\beta(J - l - 1)}$. -/
noncomputable def decayWeightLambda {n : ℕ} (J : ℕ) (β : ℝ) (l : ℕ)
    (_α : BandIdx n) (_k : Grid (2 ^ J)) : ℝ := (2 : ℝ) ^ (β * ((J : ℝ) - (l : ℝ) - 1))

theorem decayWeightLambda_def {n : ℕ} (J : ℕ) (β : ℝ) (l : ℕ) (α : BandIdx n) (k : Grid (2 ^ J)) :
    decayWeightLambda J β l α k = (2 : ℝ) ^ (β * ((J : ℝ) - (l : ℝ) - 1)) := by rfl

/-- Summability predicate guarding the wavelet frame decay series. -/
def WaveletDecaySummable (n J L : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  Summable fun m : ℕ ↦ (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
    ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
      ∑ α : BandIdx n with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer n J α
          ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))|

theorem waveletDecaySummable_iff (n J L : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ) :
    WaveletDecaySummable n J L β f ↔
      Summable fun m : ℕ ↦ (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
        ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
          ∑ α : BandIdx n with α ≠ (0, 0),
            |unitSquareL2Inner f (qaFrameletPer n J α
              ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))| := Iff.rfl

/-- Wavelet frame decay constant $C_f$. -/
noncomputable def waveletDecayNorm (n J L : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑' m : ℕ, (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
    ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
      ∑ α : BandIdx n with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer n J α
          ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))|

theorem waveletDecayNorm_def (n J L : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ) :
    waveletDecayNorm n J L β f = ∑' m : ℕ,
      (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
        ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
          ∑ α : BandIdx n with α ≠ (0, 0),
            |unitSquareL2Inner f (qaFrameletPer n J α
              ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))| := by rfl

theorem waveletDecayNorm_nonneg (n J L : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ) :
    0 ≤ waveletDecayNorm n J L β f :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Maximum $L_1(\mathbb{R}^2)$ norm $\max_{\boldsymbol{\alpha} \in \mathbb{B}}
\|\psi_{\boldsymbol{\alpha}}\|_{L_1(\mathbb{R}^2)}$ over high-pass B-spline framelets. -/
noncomputable def maxHighPassFrameletL1Norm (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (Finset.univ.filter (fun α : BandIdx n ↦ α ≠ (0, 0))).sup'
      ⟨(⟨1, by omega⟩, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ by have := congrArg (fun p : BandIdx n ↦ p.1.val) h; simp at this⟩⟩
      (fun α ↦ ∫ x : ℝ × ℝ, |framelet2D n α x|)
  else 0

theorem maxHighPassFrameletL1Norm_nonneg {n : ℕ} : 0 ≤ maxHighPassFrameletL1Norm n := by
  rw [maxHighPassFrameletL1Norm]; split_ifs with hn
  · exact le_trans (integral_nonneg fun _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun α : BandIdx n ↦ ∫ x : ℝ × ℝ, |framelet2D n α x|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨1, by omega⟩, 0),
          fun h ↦ by have := congrArg (fun p : BandIdx n ↦ p.1.val) h; simp at this⟩))
  · exact le_rfl

theorem le_maxHighPassFrameletL1Norm {n : ℕ} (hn : 1 ≤ n) {α : BandIdx n}
    (hα : α ≠ (0, 0)) :
    (∫ x : ℝ × ℝ, |framelet2D n α x|) ≤ maxHighPassFrameletL1Norm n := by
  rw [maxHighPassFrameletL1Norm, dite_eq_left hn]
  exact Finset.le_sup' (fun β : BandIdx n ↦ ∫ x : ℝ × ℝ, |framelet2D n β x|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩)

/-- Verification of standing assumption `A2` for `decayWeightLambda` when $L \le J$. -/
theorem assumptionA2_decayWeightLambda {n J L : ℕ} (hLJ : L ≤ J) (β : ℝ) :
    AssumptionA2 L β (decayWeightLambda (n := n) J β) (fun l _ _ ↦ J - 1 - l) := by
  rw [assumptionA2_iff]; intro l hl _ _ _; rw [Finset.mem_range] at hl
  have hcast : ((J - 1 - l : ℕ) : ℝ) = (J : ℝ) - (l : ℝ) - 1 := by
    have hc : ((J - 1 - l : ℕ) : ℝ) + (l : ℝ) + 1 = (J : ℝ) := by exact_mod_cast (by omega)
    linarith
  refine ⟨by rw [decayWeightLambda_def, hcast], ?_⟩
  have hlog : Real.logb 2 (((2 ^ J : ℕ) ^ 2 : ℝ)) = 2 * (J : ℝ) := by
    rw [show (((2 ^ J : ℕ) ^ 2 : ℝ)) = (2 : ℝ) ^ ((2 * J : ℕ) : ℝ) by
      rw [Real.rpow_natCast]; push_cast; ring, Real.logb_rpow zero_lt_two (by norm_num)]
    push_cast; rfl
  rw [hcast, hlog]; linarith [Nat.cast_nonneg (α := ℝ) l]

/-- Range preservation $0 \le \mathbf{f}[\mathbf{k}] \le M$ when $f(\mathbf{x}) \in [0, M]$ a.e.
on $\Omega$. -/
theorem sampledImage_mem_Icc {n J : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_bdd : ∀ᵐ x ∂(volume.restrict unitSquare), f x ∈ Set.Icc 0 M) (k : Grid (2 ^ J)) :
    sampledImage n J f k ∈ Set.Icc 0 M := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let Φ : ℝ × ℝ → ℝ := periodizeUnit (fun y ↦ cardinalBSpline2D n
    ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ)))
  have hrew : sampledImage n J f k = (2 : ℝ) ^ (2 * J) * ∫ x in unitSquare, f x * Φ x := by
    rw [sampledImage_def, unitSquareL2Inner_def]
    simp_rw [scalingPer_eq_pow_mul_periodizeUnit hn k, ← mul_assoc,
      mul_comm (f _) ((2 : ℝ) ^ J), mul_assoc]
    rw [integral_const_mul, ← mul_assoc, ← pow_add, two_mul]
  rw [hrew]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg_of_ae ?_), ?_⟩
  · filter_upwards [hf_bdd] with x hx
    exact mul_nonneg hx.1 (periodizeUnit_cardinalBSpline2D_nonneg hn k x)
  · have hle : (∫ x in unitSquare, f x * Φ x) ≤ ∫ x in unitSquare, M * Φ x := by
      refine integral_mono_ae
        (integrable_mul_periodizeUnit_cardinalBSpline2D hn (hf.integrable one_le_two) k)
        ((integrable_periodizeUnit_cardinalBSpline2D hn k).const_mul M) ?_
      filter_upwards [hf_bdd] with x hx
      exact mul_le_mul_of_nonneg_right hx.2 (periodizeUnit_cardinalBSpline2D_nonneg hn k x)
    exact (mul_le_mul_of_nonneg_left (hle.trans_eq (integral_const_mul M _))
      (by positivity)).trans_eq (by
        rw [show (∫ x in unitSquare, Φ x) = 1 / (2 : ℝ) ^ (2 * J) from
          integral_unitSquare_periodizeUnit_cardinalBSpline2D hn k]
        field_simp [pow_ne_zero (2 * J) (two_ne_zero : (2 : ℝ) ≠ 0)])

private lemma pconv_reflect2D_eq_sum_periodic {N : ℕ} (hN : 0 < N) (b : Filter2D)
    (U : ℤ × ℤ → ℝ) (hper : ∀ p q : ℤ × ℤ, U (p.1 + (N : ℤ) * q.1, p.2 + (N : ℤ) * q.2) = U p)
    (k : Grid N) :
    pconv (reflect2D b) (fun n : Grid N ↦ U (n.1.val, n.2.val)) k =
      ∑ r ∈ b.support, b r * U ((k.1.val : ℤ) + r.1, (k.2.val : ℤ) + r.2) := by
  have hNp : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  rw [pconv_def]
  simp_rw [show ∀ n : Grid N, periodize2D N (reflect2D b) ((k.1 : ℤ) - n.1, (k.2 : ℤ) - n.2) =
      periodize2D N b ((n.1 : ℤ) - k.1, (n.2 : ℤ) - k.2) from fun n ↦ by
    rw [periodize2D_reflect2D]; congr 1; ext <;> simp, periodize2D_def, Finset.sum_mul,
    Finset.sum_filter]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  let n₀ : Grid N :=
    (⟨(((k.1.val : ℤ) + r.1) % (N : ℤ)).toNat, by
        have := Int.emod_lt_of_pos ((k.1.val : ℤ) + r.1) hNp
        have := Int.emod_nonneg ((k.1.val : ℤ) + r.1) hNp.ne'; omega⟩,
     ⟨(((k.2.val : ℤ) + r.2) % (N : ℤ)).toNat, by
        have := Int.emod_lt_of_pos ((k.2.val : ℤ) + r.2) hNp
        have := Int.emod_nonneg ((k.2.val : ℤ) + r.2) hNp.ne'; omega⟩)
  have hn₀1 : (n₀.1.val : ℤ) = ((k.1.val : ℤ) + r.1) % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hNp.ne')
  have hn₀2 : (n₀.2.val : ℤ) = ((k.2.val : ℤ) + r.2) % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hNp.ne')
  have hc : ∀ (x : ℤ) (a m : Fin N),
      x ≡ (m.val : ℤ) - (a.val : ℤ) [ZMOD N] ↔ (m.val : ℤ) = ((a.val : ℤ) + x) % (N : ℤ) :=
    fun x a m ↦ by
      rw [show (x ≡ (m.val : ℤ) - a.val [ZMOD N] ↔ (m.val : ℤ) ≡ a.val + x [ZMOD N]) from by
        simp only [Int.modEq_iff_dvd]
        exact ⟨fun ⟨c, h⟩ ↦ ⟨-c, by linarith⟩, fun ⟨c, h⟩ ↦ ⟨-c, by linarith⟩⟩,
        Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr m.isLt)]
  simp_rw [show ∀ n : Grid N, (r.1 ≡ (n.1.val : ℤ) - k.1.val [ZMOD N] ∧
      r.2 ≡ (n.2.val : ℤ) - k.2.val [ZMOD N]) ↔ n = n₀ from fun n ↦ by
    rw [hc r.1 k.1 n.1, hc r.2 k.2 n.2, ← hn₀1, ← hn₀2]; simp [Prod.ext_iff, Fin.ext_iff]]
  rw [Finset.sum_ite_eq' Finset.univ n₀, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ n₀) h]
  congr 1
  have h1 := (Int.emod_add_mul_ediv ((k.1.val : ℤ) + r.1) (N : ℤ)).symm
  have h2 := (Int.emod_add_mul_ediv ((k.2.val : ℤ) + r.2) (N : ℤ)).symm
  rw [← hn₀1] at h1; rw [← hn₀2] at h2; conv_rhs => rw [h1, h2]
  exact (hper (n₀.1.val, n₀.2.val) (_ / _, _ / _)).symm

private lemma pconv_upsample_qaFrameletPer_step {n J : ℕ} (hn : 1 ≤ n) (l : ℕ) (α : BandIdx n)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict unitSquare))
    {v : Grid (2 ^ J) → ℝ}
    (hv : ∀ m : Grid (2 ^ J), v m = (2 : ℝ) ^ J *
      unitSquareL2Inner f (qaFrameletPer n J (0, 0) ((J : ℤ) - (l : ℤ)) (m.1.val, m.2.val)))
    (k : Grid (2 ^ J)) :
    pconv (reflect2D (upsample2D l (bsplineMask2D n α))) v k =
      (2 : ℝ) ^ J * unitSquareL2Inner f
        (qaFrameletPer n J α ((J : ℤ) - 1 - (l : ℤ)) (k.1.val, k.2.val)) := by
  let s : ℤ := (J : ℤ) - (l : ℤ); let s' : ℤ := (J : ℤ) - 1 - (l : ℤ)
  have hs'_eq : s' + 1 = s := by omega
  have hs'J : ¬((J : ℤ) ≤ s') := by omega
  let U : ℤ × ℤ → ℝ := fun p ↦ (2 : ℝ) ^ J * unitSquareL2Inner f (qaFrameletPer n J (0, 0) s p)
  have hU_per : ∀ p q : ℤ × ℤ, U (p.1 + (2 ^ J : ℤ) * q.1, p.2 + (2 ^ J : ℤ) * q.2) = U p :=
    fun p q ↦ by
      dsimp [U]; congr 2; funext x
      have hmax : (max s (J : ℤ)).toNat = J := by rw [max_eq_right (by omega), Int.toNat_natCast]
      simpa [hmax] using qaFrameletPer_periodic_shift n J (0, 0) s p q x
  rw [funext hv, pconv_reflect2D_eq_sum_periodic (pow_pos zero_lt_two J)
    (upsample2D l (bsplineMask2D n α)) U hU_per k]
  have hinj : Function.Injective (fun r : ℤ × ℤ ↦ ((2 : ℤ) ^ l * r.1, (2 : ℤ) ^ l * r.2)) := by
    have h2 : (2 : ℤ) ^ l ≠ 0 := pow_ne_zero _ (by decide)
    intro r₁ r₂ h; simp only [Prod.mk.injEq, mul_eq_mul_left_iff, h2, or_false] at h
    exact Prod.ext h.1 h.2
  have hsupp : (upsample2D l (bsplineMask2D n α)).support ⊆
      (bsplineMask2D n α).support.image fun r : ℤ × ℤ ↦ ((2 : ℤ) ^ l * r.1, (2 : ℤ) ^ l * r.2) := by
    rw [upsample2D_def]; exact Finsupp.mapDomain_support
  rw [Finset.sum_subset hsupp (fun m _ hm ↦ by rw [Finsupp.notMem_support_iff.mp hm, zero_mul]),
    Finset.sum_image hinj.injOn]
  simp_rw [upsample2D_apply_mul]; dsimp [U]
  simp_rw [← mul_assoc, mul_comm (bsplineMask2D n α _) ((2 : ℝ) ^ J), mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  simp_rw [unitSquareL2Inner_def, ← integral_const_mul]
  rw [← integral_finset_sum_aux _ fun r _ ↦
    (integrable_mul_qaFrameletPer hn hf (0, 0) s _).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp; simp_rw [← mul_assoc, mul_comm (bsplineMask2D n α _) (f x), mul_assoc, ← Finset.mul_sum]
  congr 1; rw [show (J : ℤ) - 1 - (l : ℤ) = s' from rfl,
    qaFrameletPer_eq_sum_bsplinePer1D hn α s', hs'_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsh' : qaShiftScale J s' = (2 : ℝ) ^ (s - (J : ℤ)) := by
    rw [qaShiftScale, ite_eq_right_iff.mpr fun h ↦ absurd h hs'J, hs'_eq]
  have hpre' : qaScalePrefactor J s' = (2 : ℝ) ^ (2 * s - (J : ℤ)) := by
    rw [qaScalePrefactor, ite_eq_right_iff.mpr fun h ↦ absurd h hs'J,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have hterm_s : qaFrameletPer n J (0, 0) s
      ((k.1.val : ℤ) + (2 : ℤ) ^ l * r.1, (k.2.val : ℤ) + (2 : ℤ) ^ l * r.2) x =
      (2 : ℝ) ^ (2 * s - (J : ℤ)) *
        (bsplinePer1D n ((2 : ℝ) ^ s) (qaShiftScale J s' * (k.1.val : ℝ) + r.1) x.1 *
         bsplinePer1D n ((2 : ℝ) ^ s) (qaShiftScale J s' * (k.2.val : ℝ) + r.2) x.2) := by
    rw [← periodizeUnit_cardinalBSpline2D_scale (n := n) hn (zpow_pos zero_lt_two s)
      (qaShiftScale J s' * (k.1.val : ℝ) + r.1, qaShiftScale J s' * (k.2 : ℝ) + r.2) x,
      qaFrameletPer_apply, periodizeUnit_def, periodizeUnit_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [qaFramelet_apply, framelet2D_zero hn, hsh']
    by_cases hsJ : (J : ℤ) ≤ s
    · have hl0 : l = 0 := by omega
      subst hl0
      have hs0 : s = (J : ℤ) := by dsimp [s]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsJ h, hs0]
      simp only [sub_self, zpow_zero, one_mul, pow_zero, Int.cast_add]
      rw [show (2 : ℤ) * (J : ℤ) - (J : ℤ) = (J : ℤ) by omega]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsJ]
      have hcancel : (2 : ℝ) ^ (s - (J : ℤ)) * (2 : ℝ) ^ l = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, show s - (J : ℤ) + (l : ℤ) = 0 by omega,
          zpow_zero]
      congr 2; ext
      · dsimp; push_cast
        calc (2 : ℝ) ^ s * (x.1 + m.1) -
              (2 : ℝ) ^ (s - (J : ℤ)) * (k.1.val + (2 : ℝ) ^ l * r.1)
            = (2 : ℝ) ^ s * (x.1 + m.1) - ((2 : ℝ) ^ (s - (J : ℤ)) * k.1.val +
                ((2 : ℝ) ^ (s - (J : ℤ)) * (2 : ℝ) ^ l) * r.1) := by ring
          _ = _ := by rw [hcancel, one_mul]
      · dsimp; push_cast
        calc (2 : ℝ) ^ s * (x.2 + m.2) -
              (2 : ℝ) ^ (s - (J : ℤ)) * (k.2.val + (2 : ℝ) ^ l * r.2)
            = (2 : ℝ) ^ s * (x.2 + m.2) - ((2 : ℝ) ^ (s - (J : ℤ)) * k.2.val +
                ((2 : ℝ) ^ (s - (J : ℤ)) * (2 : ℝ) ^ l) * r.2) := by ring
          _ = _ := by rw [hcancel, one_mul]
  rw [hterm_s, hpre']; dsimp; push_cast; ring

/-- Multi-level discrete framelet analysis of the sampled image equals $2^J$ times the continuous
inner product against the periodized quasi-affine framelets. -/
theorem waveletAnalysis_sampledImage_eq {n J : ℕ} (hn : 1 ≤ n) (l : ℕ) (α : BandIdx n)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict unitSquare)) (k : Grid (2 ^ J)) :
    waveletAnalysis (bsplineMask2D n) l α (sampledImage n J f) k =
      (2 : ℝ) ^ J * unitSquareL2Inner f
        (qaFrameletPer n J α ((J : ℤ) - 1 - (l : ℤ)) (k.1.val, k.2.val)) := by
  induction l generalizing α k with
  | zero =>
    have hu0 : upsample2D 0 (bsplineMask2D n α) = bsplineMask2D n α := by
      ext m; simpa using upsample2D_apply_mul 0 (bsplineMask2D n α) m
    rw [waveletAnalysis_def, multilevelFilter_zero, ← hu0]
    exact pconv_upsample_qaFrameletPer_step hn 0 α hf (v := sampledImage n J f)
      (fun m ↦ by simp [sampledImage_def, scalingPer_def]) k
  | succ l ih =>
    have hstep : waveletAnalysis (bsplineMask2D n) (l + 1) α (sampledImage n J f) =
        pconv (reflect2D (upsample2D (l + 1) (bsplineMask2D n α)))
          (waveletAnalysis (bsplineMask2D n) l (0, 0) (sampledImage n J f)) := by
      rw [waveletAnalysis_def, multilevelFilter_succ, reflect2D_conv2D, pconv_conv2D,
        ← waveletAnalysis_def]
    rw [hstep]
    refine pconv_upsample_qaFrameletPer_step hn (l + 1) α hf
      (v := waveletAnalysis (bsplineMask2D n) l (0, 0) (sampledImage n J f)) (fun m ↦ ?_) k
    have hih := ih (0, 0) m
    rwa [show (J : ℤ) - ((l + 1 : ℕ) : ℤ) = (J : ℤ) - 1 - (l : ℤ) by omega]

/-- Weighted discrete wavelet $\ell_1$-norm bound $\|\boldsymbol{\lambda} \cdot
\mathbf{W}\mathbf{f}\|_1 \le C_f 2^J$. -/
theorem weightedWaveletL1Norm_sampledImage_le {n J L : ℕ} (hn : 1 ≤ n) (β : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict unitSquare))
    (hf_sum : WaveletDecaySummable n J L β f) :
    weightedWaveletL1Norm (bsplineMask2D n) L (decayWeightLambda J β) (sampledImage n J f) ≤
      waveletDecayNorm n J L β f * ((2 ^ J : ℕ) : ℝ) := by
  let term : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (β * (((m : ℤ) + (J : ℤ) - (L : ℤ) : ℤ) : ℝ)) *
    ∑ k : Grid (2 ^ (max ((m : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat),
      ∑ α : BandIdx n with α ≠ (0, 0),
        |unitSquareL2Inner f (qaFrameletPer n J α
          ((m : ℤ) + (J : ℤ) - (L : ℤ)) (k.1.val, k.2.val))|
  rw [weightedWaveletL1Norm_def, Finset.sum_comm]
  have hl_eq : (∑ l ∈ Finset.range L, ∑ k : Grid (2 ^ J), ∑ α : BandIdx n with α ≠ (0, 0),
      decayWeightLambda J β l α k *
        |waveletAnalysis (bsplineMask2D n) l α (sampledImage n J f) k|) =
      (∑ m ∈ Finset.range L, term m) * ((2 ^ J : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun l _ ↦ L - 1 - l)
      (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_range] at hl₁ hl₂; omega)
      (fun m hm ↦ ⟨L - 1 - m, by rw [Finset.mem_range] at hm ⊢; omega,
        by rw [Finset.mem_range] at hm; omega⟩) fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hm_idx : ((L - 1 - l : ℕ) : ℤ) + (J : ℤ) - (L : ℤ) = (J : ℤ) - 1 - (l : ℤ) := by omega
    have hmax_J : (max (((L - 1 - l : ℕ) : ℤ) + (J : ℤ) - (L : ℤ)) (J : ℤ)).toNat = J := by
      rw [hm_idx, max_eq_right (by omega), Int.toNat_natCast]
    have hsum_cast : ∀ (M : ℕ), M = J →
        (∑ k : Grid (2 ^ M), ∑ α : BandIdx n with α ≠ (0, 0),
          |unitSquareL2Inner f (qaFrameletPer n J α
            ((J : ℤ) - 1 - (l : ℤ)) (k.1.val, k.2.val))|) =
        (∑ k : Grid (2 ^ J), ∑ α : BandIdx n with α ≠ (0, 0),
          |unitSquareL2Inner f (qaFrameletPer n J α
            ((J : ℤ) - 1 - (l : ℤ)) (k.1.val, k.2.val))|) := by rintro M rfl; rfl
    dsimp [term]; simp_rw [hm_idx]
    rw [hsum_cast _ hmax_J,
      show (((J : ℤ) - 1 - (l : ℤ) : ℤ) : ℝ) = (J : ℝ) - (l : ℝ) - 1 by push_cast; ring]
    simp_rw [decayWeightLambda_def, waveletAnalysis_sampledImage_eq hn l _ hf, abs_mul,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ J by positivity), ← Finset.mul_sum]
    push_cast; ring
  rw [hl_eq]
  exact mul_le_mul_of_nonneg_right
    (hf_sum.sum_le_tsum (Finset.range L) fun m _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Nat.cast_nonneg _)

end Papers.arxiv_2208_10416
