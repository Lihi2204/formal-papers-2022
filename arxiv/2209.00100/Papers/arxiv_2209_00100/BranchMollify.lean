module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compactly Supported $C^2$ Mollifier and Initial Branch Regularization

Explicit $C^2$ compactly supported polynomial mollifier kernel on $[-1, 1]$, convolution-type
mollification operator `branchMoll` with uniform $O(\varepsilon)$ approximation and
$O(\varepsilon^{-1})$ second-derivative estimates for Lipschitz functions, and
$\varepsilon$-independent $L^\infty$ and Lipschitz bounds for `branchNegOf μ ∘ Real.log ∘ v₀`
(`arXiv:2209.00100`, Section 3).
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### Compactly supported $C^2$ polynomial mollifier kernel -/

/-- Compactly supported $C^2$ polynomial mollifier kernel
$K(y) = \frac{35}{32}(1 - y^2)^3 \mathbf{1}_{|y| \le 1}$. -/
def mollKernel (y : ℝ) : ℝ :=
  if |y| ≤ 1 then (35 / 32) * (1 - y ^ 2) ^ 3 else 0

/-- Definitional unfolding of `Papers.arxiv_2209_00100.mollKernel`. -/
lemma mollKernel_def (y : ℝ) :
    mollKernel y = if |y| ≤ 1 then (35 / 32) * (1 - y ^ 2) ^ 3 else 0 := by rfl

/-- Nonnegativity of `mollKernel`. -/
lemma mollKernel_nonneg : ∀ y, 0 ≤ mollKernel y := by
  intro y; rw [mollKernel_def]; split_ifs with hy
  · have h1 : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr (by nlinarith [abs_le.mp hy])
    positivity
  · exact le_rfl

/-- Vanishing of `mollKernel` outside $[-1, 1]$. -/
lemma mollKernel_eq_zero_of_one_lt : ∀ {y : ℝ}, 1 < |y| → mollKernel y = 0 :=
  fun hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)

private def mollPoly0 (y : ℝ) : ℝ := (35 / 32) * (1 - y ^ 2) ^ 3
private def mollPoly1 (y : ℝ) : ℝ := (35 / 32) * (-6 * y * (1 - y ^ 2) ^ 2)
private def mollPoly2 (y : ℝ) : ℝ := (35 / 32) * (6 * (1 - y ^ 2) * (5 * y ^ 2 - 1))

private lemma hasDerivAt_mollPoly0 (y : ℝ) : HasDerivAt mollPoly0 (mollPoly1 y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y :=
    ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by ring)
  exact ((h1.fun_pow 3).const_mul (35 / 32)).congr_deriv (by simp only [mollPoly1]; ring)

private lemma hasDerivAt_mollPoly1 (y : ℝ) : HasDerivAt mollPoly1 (mollPoly2 y) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -6 * t) (-6) y :=
    ((hasDerivAt_id' y).const_mul (-6)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y :=
    ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by ring)
  exact ((hlin.fun_mul (h1.fun_pow 2)).const_mul (35 / 32)).congr_deriv
    (by simp only [mollPoly2]; ring)

private lemma unitCutoff_eq_zero_of_one_le {q : ℝ → ℝ} (hm : q (-1) = 0) (hp : q 1 = 0)
    {y : ℝ} (hy : 1 ≤ |y|) : (if |y| ≤ 1 then q y else 0) = 0 := by
  split_ifs with habs
  · rcases abs_eq (zero_le_one' ℝ) |>.mp (le_antisymm habs hy) with rfl | rfl <;> assumption
  · rfl

private lemma continuous_unitCutoff {q : ℝ → ℝ} (hq : Continuous q)
    (hm : q (-1) = 0) (hp : q 1 = 0) :
    Continuous (fun y ↦ if |y| ≤ 1 then q y else 0) := by
  let F : ℝ → ℝ := fun y ↦ if |y| ≤ 1 then q y else 0
  have h1 : ContinuousOn F (Iic (-1)) := continuous_zero.continuousOn.congr fun y (hy : y ≤ -1) ↦
    by dsimp [F]; exact unitCutoff_eq_zero_of_one_le hm hp (by linarith [neg_le_abs y])
  have h2 : ContinuousOn F (Icc (-1) 1) :=
    hq.continuousOn.congr fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr hy) h
  have h3 : ContinuousOn F (Ici 1) := continuous_zero.continuousOn.congr fun y (hy : 1 ≤ y) ↦
    by dsimp [F]; exact unitCutoff_eq_zero_of_one_le hm hp (by linarith [le_abs_self y])
  have huniv : Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ici (1 : ℝ) = univ := by
    ext y; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total y (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total y 1 with h' | h' <;> simp [h, h']
  rw [← continuousOn_univ, ← huniv]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed
    h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma hasDerivAt_unitCutoff {q q' : ℝ → ℝ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hm : q (-1) = 0) (hp : q 1 = 0) (hm' : q' (-1) = 0) (hp' : q' 1 = 0) (y : ℝ) :
    HasDerivAt (fun t ↦ if |t| ≤ 1 then q t else 0) (if |y| ≤ 1 then q' y else 0) y := by
  let F : ℝ → ℝ := fun t ↦ if |t| ≤ 1 then q t else 0
  rcases lt_trichotomy |y| 1 with hy | hy | hy
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
    exact (hq y).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2) fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) h)
  · rcases abs_eq (zero_le_one' ℝ) |>.mp hy with rfl | rfl
    · rw [ite_eq_left_iff.mpr (by norm_num), hp']
      have hright : HasDerivWithinAt F 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) 0).congr
          (fun t (ht : 1 ≤ t) ↦ unitCutoff_eq_zero_of_one_le hm hp (ht.trans (le_abs_self t)))
          (by simp [F, hp])
      have hleft : HasDerivWithinAt F 0 (Iic 1) 1 := by
        have hev : F =ᶠ[𝓝[Iic 1] (1 : ℝ)] q := by
          change ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), F t = q t; rw [eventually_nhdsWithin_iff]
          exact eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)) fun t ht ht1 ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨le_of_lt ht, ht1⟩) h
        exact ((hq 1).hasDerivWithinAt.congr_deriv hp').congr_of_eventuallyEq hev (by simp [F, hp])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]; exact hleft.union hright
    · rw [ite_eq_left_iff.mpr (by norm_num), hm']
      have hleft : HasDerivWithinAt F 0 (Iic (-1)) (-1) :=
        (hasDerivWithinAt_const (-1 : ℝ) (Iic (-1)) 0).congr (fun t (ht : t ≤ -1) ↦
          unitCutoff_eq_zero_of_one_le hm hp ((neg_le_abs t).trans' (by linarith)))
          (by simp [F, hm])
      have hright : HasDerivWithinAt F 0 (Ici (-1)) (-1) := by
        have hev : F =ᶠ[𝓝[Ici (-1)] (-1 : ℝ)] q := by
          change ∀ᶠ t in 𝓝[Ici (-1)] (-1 : ℝ), F t = q t; rw [eventually_nhdsWithin_iff]
          exact eventually_of_mem (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)) fun t ht ht1 ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨ht1, le_of_lt ht⟩) h
        exact ((hq (-1)).hasDerivWithinAt.congr_deriv hm').congr_of_eventuallyEq
          hev (by simp [F, hm])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (-1 : ℝ))]; exact hleft.union hright
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy))]
    exact (hasDerivAt_const y 0).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hy) fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht))

private lemma contDiff_two_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hf'' : Continuous (deriv (deriv f))) :
    ContDiff ℝ 2 f :=
  contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h (by decide),
    contDiff_succ_iff_deriv.mpr ⟨hf', fun h ↦ absurd h (by decide), contDiff_zero.mpr hf''⟩⟩

private def mollDeriv1 (y : ℝ) : ℝ := if |y| ≤ 1 then mollPoly1 y else 0
private def mollDeriv2 (y : ℝ) : ℝ := if |y| ≤ 1 then mollPoly2 y else 0

private lemma hasDerivAt_mollKernel (y : ℝ) : HasDerivAt mollKernel (mollDeriv1 y) y :=
  hasDerivAt_unitCutoff hasDerivAt_mollPoly0 (by simp [mollPoly0]) (by simp [mollPoly0])
    (by simp [mollPoly1]) (by simp [mollPoly1]) y

private lemma hasDerivAt_mollDeriv1 (y : ℝ) : HasDerivAt mollDeriv1 (mollDeriv2 y) y :=
  hasDerivAt_unitCutoff hasDerivAt_mollPoly1 (by simp [mollPoly1]) (by simp [mollPoly1])
    (by simp [mollPoly2]) (by simp [mollPoly2]) y

private lemma deriv_mollKernel_eq : deriv mollKernel = mollDeriv1 :=
  funext fun y ↦ (hasDerivAt_mollKernel y).deriv

private lemma deriv2_mollKernel_eq : deriv (deriv mollKernel) = mollDeriv2 := by
  rw [deriv_mollKernel_eq]; exact funext fun y ↦ (hasDerivAt_mollDeriv1 y).deriv

private lemma continuous_deriv_mollKernel : Continuous (deriv mollKernel) :=
  deriv_mollKernel_eq ▸ continuous_unitCutoff (by unfold mollPoly1; fun_prop)
    (by simp [mollPoly1]) (by simp [mollPoly1])

private lemma continuous_deriv2_mollKernel : Continuous (deriv (deriv mollKernel)) :=
  deriv2_mollKernel_eq ▸ continuous_unitCutoff (by unfold mollPoly2; fun_prop)
    (by simp [mollPoly2]) (by simp [mollPoly2])

/-- $C^2$ regularity of `mollKernel` on $\mathbb{R}$. -/
lemma contDiff_mollKernel : ContDiff ℝ 2 mollKernel :=
  contDiff_two_of_deriv (fun y ↦ (hasDerivAt_mollKernel y).differentiableAt)
    (fun y ↦ by rw [deriv_mollKernel_eq]; exact (hasDerivAt_mollDeriv1 y).differentiableAt)
    continuous_deriv2_mollKernel

/-- Vanishing of `deriv mollKernel` on $\{y : |y| \ge 1\}$. -/
lemma deriv_mollKernel_eq_zero_of_one_le : ∀ {y : ℝ}, 1 ≤ |y| → deriv mollKernel y = 0 :=
  fun hy ↦ deriv_mollKernel_eq ▸ unitCutoff_eq_zero_of_one_le
    (by simp [mollPoly1]) (by simp [mollPoly1]) hy

/-- Vanishing of `deriv (deriv mollKernel)` on $\{y : |y| \ge 1\}$. -/
lemma deriv2_mollKernel_eq_zero_of_one_le :
    ∀ {y : ℝ}, 1 ≤ |y| → deriv (deriv mollKernel) y = 0 :=
  fun hy ↦ deriv2_mollKernel_eq ▸ unitCutoff_eq_zero_of_one_le
    (by simp [mollPoly2]) (by simp [mollPoly2]) hy

private lemma mollKernel_eq_zero_of_one_le {y : ℝ} (hy : 1 ≤ |y|) : mollKernel y = 0 :=
  unitCutoff_eq_zero_of_one_le (q := fun t : ℝ ↦ (35 / 32) * (1 - t ^ 2) ^ 3)
    (by norm_num) (by norm_num) hy

/-- Normalization $\int_{-1}^1 K(y)\,dy = 1$. -/
lemma integral_mollKernel : (∫ y in (-1 : ℝ)..1, mollKernel y) = 1 := by
  let P : ℝ → ℝ := fun y ↦ (35 / 32) * (y - y ^ 3 + (3 / 5) * y ^ 5 - (1 / 7) * y ^ 7)
  have hP : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt P (mollKernel y) y := by
    intro y hy; rw [uIcc_of_le (by norm_num)] at hy
    rw [mollKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr hy) h]
    exact ((((hasDerivAt_id y).sub (hasDerivAt_pow 3 y)).add
      ((hasDerivAt_pow 5 y).const_mul (3 / 5 : ℝ))).sub
      ((hasDerivAt_pow 7 y).const_mul (1 / 7 : ℝ))).const_mul (35 / 32) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    (contDiff_mollKernel.continuous.intervalIntegrable (-1) 1)]
  dsimp [P]; norm_num

/-- Zero-mean property of the second derivative $\int_{-1}^1 K''(y)\,dy = 0$. -/
lemma integral_deriv2_mollKernel : (∫ y in (-1 : ℝ)..1, deriv (deriv mollKernel) y) = 0 := by
  have hderiv : ∀ y ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (deriv mollKernel) (deriv (deriv mollKernel) y) y := fun y _ ↦ by
    rw [deriv2_mollKernel_eq, deriv_mollKernel_eq]; exact hasDerivAt_mollDeriv1 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_deriv2_mollKernel.intervalIntegrable (-1) 1),
    deriv_mollKernel_eq_zero_of_one_le (by norm_num),
    deriv_mollKernel_eq_zero_of_one_le (by norm_num), sub_self]

/-- Pointwise $L^\infty$ bound $|K''(y)| \le \frac{105}{4}$ for all $y \in \mathbb{R}$. -/
lemma abs_deriv2_mollKernel_le : ∀ y, |deriv (deriv mollKernel) y| ≤ 105 / 4 := by
  intro y; rw [deriv2_mollKernel_eq, mollDeriv2]; split_ifs with hy
  · have hsq_le : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    have hprod : |(1 - y ^ 2) * (5 * y ^ 2 - 1)| ≤ 4 := abs_le.mpr
      ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hsq_le) (sq_nonneg y)],
       by nlinarith [sq_nonneg (y ^ 2 - 3 / 5)]⟩
    simp only [mollPoly2, mul_assoc]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 35 / 32),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  · norm_num

/-! ### Mollification operator `branchMoll` and uniform estimates -/

/-- Spatial mollification $(K_\varepsilon * g)(x) = \int_{-1}^1 g(x - \varepsilon y) K(y)\,dy$. -/
def branchMoll (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, g (x - ε * y) * mollKernel y

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchMoll`. -/
lemma branchMoll_def (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    branchMoll ε g x = ∫ y in (-1 : ℝ)..1, g (x - ε * y) * mollKernel y := by rfl

private lemma continuous_of_lipschitz {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) : Continuous g := by
  rw [Metric.continuous_iff]; intro x ε₀ hε₀
  refine ⟨ε₀ / (L + 1), div_pos hε₀ (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |g y - g x| ≤ L * |y - x| := hg y x
    _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε₀ / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε₀ := mul_div_cancel₀ _ (by linarith)

private lemma abs_sub_eps_mul_le {ε L : ℝ} {g : ℝ → ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    |g (x - ε * y) - g x| ≤ L * ε := by
  calc |g (x - ε * y) - g x| ≤ L * |(x - ε * y) - x| := hg (x - ε * y) x
    _ = L * (ε * |y|) := by
        rw [show (x - ε * y) - x = -(ε * y) by ring, abs_neg, abs_mul, abs_of_pos hε]
    _ ≤ L * (ε * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hε.le) hL
    _ = L * ε := by ring

private lemma continuous_mul_sub_div {ε r : ℝ} {g φ : ℝ → ℝ}
    (hg : Continuous g) (hφ : Continuous φ) :
    Continuous (fun z ↦ g z * φ ((r - z) / ε)) :=
  hg.mul (hφ.comp ((continuous_const.sub continuous_id).div_const ε))

/-- Uniform $O(\varepsilon)$ approximation error for Lipschitz functions. -/
lemma abs_branchMoll_sub_le {ε L : ℝ} {g : ℝ → ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ∀ x, |branchMoll ε g x - g x| ≤ L * ε := by
  intro x
  have hg_cont : Continuous g := continuous_of_lipschitz hL hg
  have hint1 : IntervalIntegrable (fun y ↦ g (x - ε * y) * mollKernel y) volume (-1) 1 :=
    ((hg_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
      contDiff_mollKernel.continuous).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun y ↦ g x * mollKernel y) volume (-1) 1 :=
    (continuous_const.mul contDiff_mollKernel.continuous).intervalIntegrable (-1) 1
  rw [branchMoll_def, show g x = ∫ y in (-1 : ℝ)..1, g x * mollKernel y by
    rw [intervalIntegral.integral_const_mul, integral_mollKernel, mul_one],
    ← intervalIntegral.integral_sub hint1 hint2]
  have hnorm : ‖∫ y in (-1 : ℝ)..1, (g (x - ε * y) * mollKernel y - g x * mollKernel y)‖ ≤
      ∫ y in (-1 : ℝ)..1, (L * ε) * mollKernel y := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun y hy ↦ ?_)
      ((continuous_const.mul contDiff_mollKernel.continuous).intervalIntegrable (-1) 1)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (mollKernel_nonneg y)]
    exact mul_le_mul_of_nonneg_right
      (abs_sub_eps_mul_le hε hL hg x (abs_le.mpr ⟨hy.1.le, hy.2⟩)) (mollKernel_nonneg y)
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by rw [intervalIntegral.integral_const_mul, integral_mollKernel, mul_one])

/-- Uniform $L^\infty$ bound preservation under `branchMoll`. -/
lemma abs_branchMoll_le_of_bdd {ε L : ℝ} {g : ℝ → ℝ} (_hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ∀ {B : ℝ}, (∀ y, |g y| ≤ B) → ∀ x, |branchMoll ε g x| ≤ B := by
  intro B hB x
  have hg_cont : Continuous g := continuous_of_lipschitz hL hg
  rw [branchMoll_def]
  have hnorm : ‖∫ y in (-1 : ℝ)..1, g (x - ε * y) * mollKernel y‖ ≤
      ∫ y in (-1 : ℝ)..1, B * mollKernel y := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun y _ ↦ ?_)
      ((continuous_const.mul contDiff_mollKernel.continuous).intervalIntegrable (-1) 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollKernel_nonneg y)]
    exact mul_le_mul_of_nonneg_right (hB (x - ε * y)) (mollKernel_nonneg y)
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by rw [intervalIntegral.integral_const_mul, integral_mollKernel, mul_one])

private lemma integral_sub_div_eq {ε x B : ℝ} (hε : 0 < ε) (hxB : |x| + ε ≤ B)
    {h φ : ℝ → ℝ} (hh : Continuous h) (hφ_cont : Continuous φ)
    (hφ_supp : ∀ u, 1 ≤ |u| → φ u = 0) :
    (∫ z in (-B)..B, h z * φ ((x - z) / ε)) =
      ε * ∫ y in (-1 : ℝ)..1, h (x - ε * y) * φ y := by
  let H : ℝ → ℝ := fun z ↦ h z * φ ((x - z) / ε)
  have hH_cont : Continuous H := continuous_mul_sub_div hh hφ_cont
  have hsub : (∫ y in (-1 : ℝ)..1, h (x - ε * y) * φ y) =
      ε⁻¹ * ∫ z in (x - ε)..(x + ε), H z := by
    have hcomp : (fun y : ℝ ↦ h (x - ε * y) * φ y) = fun y : ℝ ↦ H (x - ε * y) := by
      ext y; dsimp [H]; rw [sub_sub_self, mul_div_cancel_left₀ _ hε.ne']
    have h1 : (∫ y in (-1 : ℝ)..1, H (x - ε * y)) =
        ε⁻¹ * ∫ u in (ε * (-1 : ℝ))..(ε * 1), H (x - u) := by
      rw [intervalIntegral.integral_comp_mul_left (fun u ↦ H (x - u)) hε.ne', smul_eq_mul]
    have h2 : (∫ u in (ε * (-1 : ℝ))..(ε * 1), H (x - u)) = ∫ z in (x - ε)..(x + ε), H z := by
      rw [intervalIntegral.integral_comp_sub_left H x]; ring_nf
    rw [hcomp, h1, h2]
  have hI1 : (∫ z in (-B)..(x - ε), H z) = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ ?_)
    rw [uIoc_of_le (by linarith [neg_abs_le x])] at hz
    have hge : 1 ≤ |(x - z) / ε| := by
      rw [abs_div, abs_of_pos hε, one_le_div hε]; exact (le_abs_self _).trans' (by linarith [hz.2])
    simp [H, hφ_supp _ hge]
  have hI2 : (∫ z in (x + ε)..B, H z) = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ ?_)
    rw [uIoc_of_le (by linarith [le_abs_self x])] at hz
    have hge : 1 ≤ |(x - z) / ε| := by
      rw [abs_div, abs_of_pos hε, one_le_div hε]
      exact (neg_le_abs (x - z)).trans' (by linarith [hz.1])
    simp [H, hφ_supp _ hge]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hH_cont.intervalIntegrable (-B) (x - ε)) (hH_cont.intervalIntegrable (x - ε) (x + ε))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hH_cont.intervalIntegrable (-B) (x + ε)) (hH_cont.intervalIntegrable (x + ε) B)
  have hfull : (∫ z in (-B)..B, H z) = ∫ z in (x - ε)..(x + ε), H z := by
    rw [← hsplit2, ← hsplit1, hI1, hI2, zero_add, add_zero]
  calc (∫ z in (-B)..B, h z * φ ((x - z) / ε)) = ∫ z in (-B)..B, H z := rfl
    _ = ∫ z in (x - ε)..(x + ε), H z := hfull
    _ = ε * (ε⁻¹ * ∫ z in (x - ε)..(x + ε), H z) := by field_simp [hε.ne']
    _ = ε * ∫ y in (-1 : ℝ)..1, h (x - ε * y) * φ y := by rw [← hsub]

private lemma sub_div_mem_Icc_of_mem_ball {ε x₀ B r z : ℝ} (hε : 0 < ε)
    (hr : r ∈ Metric.ball x₀ 1) (hz : z ∈ Icc (-B) B) :
    (r - z) / ε ∈ Icc (-((|x₀| + 1 + B) / ε)) ((|x₀| + 1 + B) / ε) := by
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have hr_abs : |r| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub r x₀]
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right
    ((abs_sub r z).trans (add_le_add hr_abs (abs_le.mpr hz))) hε.le

private lemma hasDerivAt_integral_mul_comp {ε x₀ B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {g ψ ψ' : ℝ → ℝ} (hg : Continuous g) (hψ : ∀ u, HasDerivAt ψ (ψ' u) u) (hψ' : Continuous ψ')
    {x : ℝ} (hx : x ∈ Metric.ball x₀ 1) :
    HasDerivAt (fun r ↦ ∫ z in (-B)..B, g z * ψ ((r - z) / ε))
      (∫ z in (-B)..B, g z * (ε⁻¹ * ψ' ((x - z) / ε))) x := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun u ↦ (hψ u).continuousAt
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-B) B))
  obtain ⟨Mψ', hMψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ'.continuousOn (s := Icc (-((|x₀| + 1 + B) / ε)) ((|x₀| + 1 + B) / ε)))
  have h_bound : ∀ᵐ z ∂volume, z ∈ uIoc (-B) B →
      ∀ r ∈ Metric.ball x₀ 1, ‖g z * (ε⁻¹ * ψ' ((r - z) / ε))‖ ≤ Mg * (ε⁻¹ * Mψ') := by
    refine ae_of_all _ fun z hz r hr ↦ ?_
    rw [uIoc_of_le (by linarith)] at hz
    have hz_icc : z ∈ Icc (-B) B := ⟨hz.1.le, hz.2⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact mul_le_mul (hMg z hz_icc) (mul_le_mul_of_nonneg_left
      (hMψ' ((r - z) / ε) (sub_div_mem_Icc_of_mem_ball hε hr hz_icc)) (inv_nonneg.mpr hε.le))
      (by positivity) (norm_nonneg (g z) |>.trans (hMg z hz_icc))
  have h_diff : ∀ᵐ z ∂volume, z ∈ uIoc (-B) B →
      ∀ r ∈ Metric.ball x₀ 1,
        HasDerivAt (fun u ↦ g z * ψ ((u - z) / ε)) (g z * (ε⁻¹ * ψ' ((r - z) / ε))) r := by
    refine ae_of_all _ fun z _ r _ ↦ ?_
    have harg : HasDerivAt (fun u : ℝ ↦ (u - z) / ε) ε⁻¹ r := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id r).sub_const z).div_const ε
    exact (((hψ ((r - z) / ε)).comp r harg).const_mul (g z)).congr_deriv (by ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hx)
    (Eventually.of_forall fun r ↦ (continuous_mul_sub_div hg hψ_cont).aestronglyMeasurable)
    ((continuous_mul_sub_div hg hψ_cont).intervalIntegrable (-B) B)
    (continuous_mul_sub_div hg (continuous_const.mul hψ')).aestronglyMeasurable
    h_bound intervalIntegrable_const h_diff).2

private lemma continuousAt_integral_mul_comp {ε x₀ B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {g φ : ℝ → ℝ} (hg : Continuous g) (hφ : Continuous φ) :
    ContinuousAt (fun r ↦ ∫ z in (-B)..B, g z * φ ((r - z) / ε)) x₀ := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-B) B))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn (s := Icc (-((|x₀| + 1 + B) / ε)) ((|x₀| + 1 + B) / ε)))
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun r z ↦ g z * φ ((r - z) / ε)) (bound := fun _ ↦ Mg * Mφ)
    (Eventually.of_forall fun r ↦ (continuous_mul_sub_div hg hφ).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun r hr ↦
      ae_of_all _ fun z hz ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun z _ ↦ (continuous_const.mul
      (hφ.comp ((continuous_id.sub continuous_const).div_const ε))).continuousAt)
  rw [uIoc_of_le (by linarith)] at hz
  have hz_icc : z ∈ Icc (-B) B := ⟨hz.1.le, hz.2⟩
  rw [norm_mul]
  exact mul_le_mul (hMg z hz_icc) (hMφ ((r - z) / ε) (sub_div_mem_Icc_of_mem_ball hε hr hz_icc))
    (norm_nonneg _) (norm_nonneg (g z) |>.trans (hMg z hz_icc))

private lemma branchMoll_local_deriv2 {ε L : ℝ} {g : ℝ → ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) (x₀ : ℝ) :
    DifferentiableAt ℝ (branchMoll ε g) x₀ ∧
    DifferentiableAt ℝ (deriv (branchMoll ε g)) x₀ ∧
    ContinuousAt (deriv (deriv (branchMoll ε g))) x₀ ∧
    deriv (deriv (branchMoll ε g)) x₀ =
      ε⁻¹ * (ε⁻¹ * ε⁻¹) * ∫ z in (-(|x₀| + 1 + ε))..(|x₀| + 1 + ε),
        g z * deriv (deriv mollKernel) ((x₀ - z) / ε) := by
  have hg_cont : Continuous g := continuous_of_lipschitz hL hg
  let B : ℝ := |x₀| + 1 + ε
  have hB : 0 ≤ B := by positivity
  have hd1_has : ∀ u, HasDerivAt mollKernel (deriv mollKernel u) u := fun u ↦
    deriv_mollKernel_eq ▸ hasDerivAt_mollKernel u
  have hd2_has : ∀ u, HasDerivAt (deriv mollKernel) (deriv (deriv mollKernel) u) u := fun u ↦
    deriv2_mollKernel_eq ▸ deriv_mollKernel_eq ▸ hasDerivAt_mollDeriv1 u
  have heq_ball : ∀ r ∈ Metric.ball x₀ 1,
      branchMoll ε g r = ε⁻¹ * ∫ z in (-B)..B, g z * mollKernel ((r - z) / ε) := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    rw [branchMoll_def,
      integral_sub_div_eq hε (by dsimp [B]; linarith [abs_sub_abs_le_abs_sub r x₀])
      hg_cont contDiff_mollKernel.continuous (fun u hu ↦ mollKernel_eq_zero_of_one_le hu),
      inv_mul_cancel_left₀ hε.ne']
  let G₁ : ℝ → ℝ := fun r ↦ ε⁻¹ * ∫ z in (-B)..B, g z * (ε⁻¹ * deriv mollKernel ((r - z) / ε))
  let G₂ : ℝ → ℝ := fun r ↦
    ε⁻¹ * ∫ z in (-B)..B, g z * (ε⁻¹ * (ε⁻¹ * deriv (deriv mollKernel) ((r - z) / ε)))
  have hG₁_has : ∀ r ∈ Metric.ball x₀ 1, HasDerivAt (branchMoll ε g) (G₁ r) r := fun r hr ↦
    ((hasDerivAt_integral_mul_comp hε hB hg_cont hd1_has continuous_deriv_mollKernel hr).const_mul
      ε⁻¹).congr_of_eventuallyEq (eventually_of_mem (Metric.isOpen_ball.mem_nhds hr) heq_ball)
  have hG₁_eq : deriv (branchMoll ε g) =ᶠ[𝓝 x₀] G₁ :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun r hr ↦ (hG₁_has r hr).deriv
  have hG₂_has : ∀ r ∈ Metric.ball x₀ 1, HasDerivAt G₁ (G₂ r) r := fun r hr ↦
    (hasDerivAt_integral_mul_comp hε hB hg_cont (fun u ↦ (hd2_has u).const_mul ε⁻¹)
      (continuous_const.mul continuous_deriv2_mollKernel) hr).const_mul ε⁻¹
  have hd_deriv_x₀ : HasDerivAt (deriv (branchMoll ε g)) (G₂ x₀) x₀ :=
    (hG₂_has x₀ (Metric.mem_ball_self zero_lt_one)).congr_of_eventuallyEq hG₁_eq
  have hG₂_eq : deriv (deriv (branchMoll ε g)) =ᶠ[𝓝 x₀] G₂ :=
    eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun r hr ↦
      ((hG₂_has r hr).congr_of_eventuallyEq (eventually_of_mem (Metric.isOpen_ball.mem_nhds hr)
        fun s hs ↦ (hG₁_has s hs).deriv)).deriv
  have hG₂_cont : ContinuousAt G₂ x₀ := continuousAt_const.mul (continuousAt_integral_mul_comp
    hε hB hg_cont (continuous_const.mul (continuous_const.mul continuous_deriv2_mollKernel)))
  have hG₂_pull : G₂ x₀ = ε⁻¹ * (ε⁻¹ * ε⁻¹) *
      ∫ z in (-B)..B, g z * deriv (deriv mollKernel) ((x₀ - z) / ε) := by
    have heq : (fun z ↦ g z * (ε⁻¹ * (ε⁻¹ * deriv (deriv mollKernel) ((x₀ - z) / ε)))) =
        fun z ↦ (ε⁻¹ * ε⁻¹) * (g z * deriv (deriv mollKernel) ((x₀ - z) / ε)) := funext fun z ↦
      by ring
    dsimp [G₂]; rw [heq, intervalIntegral.integral_const_mul]; ring
  exact ⟨(hG₁_has x₀ (Metric.mem_ball_self zero_lt_one)).differentiableAt,
    hd_deriv_x₀.differentiableAt, hG₂_cont.congr hG₂_eq.symm, hd_deriv_x₀.deriv.trans hG₂_pull⟩

/-- $C^2$ regularity of `branchMoll ε g` for any Lipschitz function `g` and $\varepsilon > 0$. -/
lemma contDiff_branchMoll {ε L : ℝ} {g : ℝ → ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) : ContDiff ℝ 2 (branchMoll ε g) :=
  contDiff_two_of_deriv (fun x ↦ (branchMoll_local_deriv2 hε hL hg x).1)
    (fun x ↦ (branchMoll_local_deriv2 hε hL hg x).2.1)
    (continuous_iff_continuousAt.mpr fun x ↦ (branchMoll_local_deriv2 hε hL hg x).2.2.1)

/-- Uniform second-derivative bound $\varepsilon |(\mathrm{branchMoll}\,\varepsilon\,g)''(x)| \le
\frac{105}{2} L$ for Lipschitz functions. -/
lemma abs_deriv2_branchMoll_le {ε L : ℝ} {g : ℝ → ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ∀ x, ε * |deriv (deriv (branchMoll ε g)) x| ≤ (105 / 2) * L := by
  intro x
  have hg_cont : Continuous g := continuous_of_lipschitz hL hg
  have hd2_eq := (branchMoll_local_deriv2 hε hL hg x).2.2.2
  have hsub := integral_sub_div_eq hε (by linarith : |x| + ε ≤ |x| + 1 + ε) hg_cont
    continuous_deriv2_mollKernel (fun u hu ↦ deriv2_mollKernel_eq_zero_of_one_le hu)
  have hd2_moll_eq : deriv (deriv (branchMoll ε g)) x =
      (ε⁻¹ * ε⁻¹) * ∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * deriv (deriv mollKernel) y := by
    have hint1 : IntervalIntegrable
        (fun y ↦ g (x - ε * y) * deriv (deriv mollKernel) y) volume (-1) 1 :=
      ((hg_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        continuous_deriv2_mollKernel).intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable (fun y ↦ g x * deriv (deriv mollKernel) y) volume (-1) 1 :=
      (continuous_const.mul continuous_deriv2_mollKernel).intervalIntegrable (-1) 1
    have hdiff : (∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * deriv (deriv mollKernel) y) =
        (∫ y in (-1 : ℝ)..1, g (x - ε * y) * deriv (deriv mollKernel) y) -
          ∫ y in (-1 : ℝ)..1, g x * deriv (deriv mollKernel) y :=
      (intervalIntegral.integral_congr fun y _ ↦
        sub_mul (g (x - ε * y)) (g x) (deriv (deriv mollKernel) y)).trans
        (intervalIntegral.integral_sub hint1 hint2)
    rw [hdiff, intervalIntegral.integral_const_mul, integral_deriv2_mollKernel, mul_zero, sub_zero,
      hd2_eq, hsub]
    field_simp [hε.ne']
  have hnorm : ‖∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * deriv (deriv mollKernel) y‖ ≤
      ∫ _ in (-1 : ℝ)..1, (L * ε) * (105 / 4 : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun y hy ↦ ?_)
      intervalIntegrable_const
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_sub_eps_mul_le hε hL hg x (abs_le.mpr ⟨hy.1.le, hy.2⟩))
      (abs_deriv2_mollKernel_le y) (abs_nonneg _) (mul_nonneg hL hε.le)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hnorm
  have hle : ε⁻¹ * |∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * deriv (deriv mollKernel) y| ≤
      (105 / 2) * L :=
    (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hε.le)).trans_eq
      (by field_simp [hε.ne']; ring)
  rw [hd2_moll_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  exact (le_of_eq (by field_simp [hε.ne'])).trans hle

/-! ### $\varepsilon$-independent bounds for `branchNegOf μ ∘ Real.log ∘ v₀` -/

/-- $\varepsilon$-independent Lipschitz constant for `x ↦ branchNegOf μ (Real.log (v₀ x))`. -/
def branchNegLip (μ C₀ : ℝ) : ℝ :=
  @dite ℝ (0 < μ) (Classical.propDecidable _)
    (fun hμ ↦ ((Classical.choose (exists_lipschitzOn_branchNegOf_Icc (M := max C₀ |Real.log μ|) hμ
      (by linarith [neg_abs_le (Real.log μ), le_max_right C₀ |Real.log μ|])) : ℝ≥0) : ℝ) *
      max C₀ 0 + 1)
    (fun _ ↦ 1)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.branchNegLip`. -/
lemma branchNegLip_def (μ C₀ : ℝ) :
    branchNegLip μ C₀ =
      @dite ℝ (0 < μ) (Classical.propDecidable _)
        (fun hμ ↦ ((Classical.choose (exists_lipschitzOn_branchNegOf_Icc
          (M := max C₀ |Real.log μ|) hμ
          (by linarith [neg_abs_le (Real.log μ), le_max_right C₀ |Real.log μ|])) : ℝ≥0) : ℝ) *
          max C₀ 0 + 1)
        (fun _ ↦ 1) := by rfl

/-- Strict positivity of `branchNegLip μ C₀` for all `μ, C₀ : ℝ`. -/
lemma branchNegLip_pos (μ C₀ : ℝ) : 0 < branchNegLip μ C₀ := by
  classical
  rw [branchNegLip_def]
  split_ifs with hμ
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (NNReal.coe_nonneg _) (le_max_right C₀ 0)) zero_lt_one
  · exact zero_lt_one

/-- Uniform $L^\infty$ bounds for `x ↦ branchNegOf μ (Real.log (v₀ x))` under `IsFullInitAssump`. -/
lemma branchNegOf_log_bound {μ C₀ : ℝ} {v₀ : ℝ → ℝ} (hμ : 0 < μ) (_hC₀ : 0 < C₀)
    (_hv₀_pos : ∀ x, 0 < v₀ x) (_hv₀_c2 : ContDiff ℝ 2 v₀)
    (hw₀_bd : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    ∀ x, -((Real.exp C₀ + μ * C₀) / μ) ≤ branchNegOf μ (Real.log (v₀ x)) ∧
      branchNegOf μ (Real.log (v₀ x)) ≤ C₀ := by
  intro x
  set w₀ : ℝ := Real.log (v₀ x)
  obtain ⟨hw₀_lo, hw₀_hi⟩ := abs_le.mp (by
    linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)] : |w₀| ≤ C₀)
  refine ⟨?_, ?_⟩
  · have hQ := entropyQTilde_branchNegOf hμ w₀
    simp only [entropyQTilde_def] at hQ
    have hneg_w₀ : -μ * w₀ ≤ μ * C₀ := by nlinarith
    have hdiv : -branchNegOf μ w₀ ≤ (Real.exp C₀ + μ * C₀) / μ := (le_div_iff₀ hμ).mpr
      (by linarith [Real.exp_pos (branchNegOf μ w₀), Real.exp_le_exp.mpr hw₀_hi])
    linarith
  · rcases le_total w₀ (Real.log μ) with hw | hw
    · rw [branchNegOf_eq_self hμ hw]; exact hw₀_hi
    · exact (branchNegOf_le_log μ w₀).trans (hw.trans hw₀_hi)

/-- Uniform $\varepsilon$-independent Lipschitz bound for `x ↦ branchNegOf μ (Real.log (v₀ x))`. -/
lemma branchNegOf_log_lipschitz {μ C₀ : ℝ} {v₀ : ℝ → ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀)
    (hv₀_pos : ∀ x, 0 < v₀ x) (hv₀_c2 : ContDiff ℝ 2 v₀)
    (hw₀_bd : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| + |Real.log (v₀ x)| ≤ C₀) :
    ∀ x y, |branchNegOf μ (Real.log (v₀ x)) - branchNegOf μ (Real.log (v₀ y))| ≤
      branchNegLip μ C₀ * |x - y| := by
  intro x y
  let w₀ : ℝ → ℝ := fun z ↦ Real.log (v₀ z)
  let M₀ : ℝ := max C₀ |Real.log μ|
  have hlog : -M₀ ≤ Real.log μ := by
    dsimp [M₀]; linarith [neg_abs_le (Real.log μ), le_max_right C₀ |Real.log μ|]
  have hw₀_mem : ∀ z, w₀ z ∈ Icc (-M₀) M₀ := fun z ↦ by
    have hz : |w₀ z| ≤ C₀ := by linarith [hw₀_bd z, abs_nonneg (deriv w₀ z)]
    exact ⟨by linarith [(abs_le.mp hz).1, le_max_left C₀ |Real.log μ|],
      by linarith [(abs_le.mp hz).2, le_max_left C₀ |Real.log μ|]⟩
  have hw₀_diff : Differentiable ℝ w₀ := fun z ↦
    ((hv₀_c2.differentiable (by norm_num)).differentiableAt).log (hv₀_pos z).ne'
  have hw₀_lip : |w₀ x - w₀ y| ≤ C₀ * |x - y| := by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (C := C₀)
      (fun z _ ↦ hw₀_diff.differentiableAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; linarith [hw₀_bd z, abs_nonneg (w₀ z)])
      (mem_univ y) (mem_univ x)
  let K := Classical.choose (exists_lipschitzOn_branchNegOf_Icc (M := M₀) hμ hlog)
  have hK_lip := Classical.choose_spec (exists_lipschitzOn_branchNegOf_Icc (M := M₀) hμ hlog)
  have hbranch_lip : |branchNegOf μ (w₀ x) - branchNegOf μ (w₀ y)| ≤ (K : ℝ) * |w₀ x - w₀ y| := by
    simpa [Real.dist_eq] using hK_lip.dist_le_mul (w₀ x) (hw₀_mem x) (w₀ y) (hw₀_mem y)
  calc |branchNegOf μ (w₀ x) - branchNegOf μ (w₀ y)|
      ≤ (K : ℝ) * |w₀ x - w₀ y| := hbranch_lip
    _ ≤ (K : ℝ) * (C₀ * |x - y|) := mul_le_mul_of_nonneg_left hw₀_lip (NNReal.coe_nonneg K)
    _ = ((K : ℝ) * max C₀ 0) * |x - y| := by rw [max_eq_left hC₀.le]; ring
    _ ≤ ((K : ℝ) * max C₀ 0 + 1) * |x - y| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ = branchNegLip μ C₀ * |x - y| := by rw [branchNegLip_def, dite_eq_left hμ]

end

end Papers.arxiv_2209_00100
