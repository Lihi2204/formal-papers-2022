module

public import Papers.arxiv_2205_15033.Defs
public import Papers.arxiv_2205_15033.SubgradientUpper

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subgradient Method Lower Bounds and Non-Convergence Counterexamples

Lower bounds and non-convergence counterexamples for the subgradient method (Algorithm 1 and
Algorithm 7) on convex `L`-`QG⁺` and `M`-Lipschitz functions, formalizing Theorem 2.2, Equation
(23), Theorem D.1, and Theorem D.2 of Baptiste Goujaud, Adrien Taylor, and Aymeric Dieuleveut,
*Optimal first-order methods for convex functions with a quadratic upper bound* (`arXiv:2205.15033`,
math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.oneSidedHuber`, `Papers.arxiv_2205_15033.nonConvObj`: the
  one-sided Huber function `h_δ` and three-dimensional counterexample objective of Appendix A.2,
  with convexity, `L`-`QG⁺`, unique minimizer `{0}`, and singleton-subdifferential theorems.
* `Papers.arxiv_2205_15033.subgrad_last_iterate_lower_bound`: **Theorem 2.2**
  (`thm:non_convergence_gd`), proving the last-iterate lower bound
  `f(x_n) - f_⋆ ≥ (L / 2) * (L γ_{n-1}) * d(x_0, 𝒳_⋆) ^ 2 - ε` for all `n ≥ 1` and all positive
  step-size sequences `(γ_i)_{0 ≤ i < n}`.
* `Papers.arxiv_2205_15033.subgrad_combined_lower_bound`: **Equation (23)**
  (`eq:gd_lower_bound`), combining the variable-step Huber lower bound with Theorem 2.2.
* `Papers.arxiv_2205_15033.subgrad_constant_step_nonconvergence_lip`: **Theorem D.1**
  (`thm:subgrad_constant_lower_lip`), 2-cycle non-convergence of constant-step subgradient descent
  and its Polyak–Ruppert average on `z ↦ M |z|`.
* `Papers.arxiv_2205_15033.elsCyclePt`, `Papers.arxiv_2205_15033.elsCycleDir`,
  `Papers.arxiv_2205_15033.subgrad_els_lower_bound_qg`,
  `Papers.arxiv_2205_15033.subgrad_els_lower_bound_lip`,
  `Papers.arxiv_2205_15033.subgrad_els_lower_bound`: **Theorem D.2** (`thm:gd_els_lower_bound`),
  4-cycle non-convergence of exact line-search subgradient descent (Algorithm 7) on both
  `(L / 2) * ‖·‖_∞ ^ 2` and `M * ‖·‖_∞` in both last and Polyak–Ruppert averaged iterates.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Theorem 2.2 (`thm:non_convergence_gd`, `core.tex:190-196`, `appendix.tex:65-164`):
  `oneSidedHuber`, `nonConvObj`, `hilbertSubdiff_nonConvObj_huber`,
  `hilbertSubdiff_nonConvObj_linear`, `subgrad_last_iterate_lower_bound`.
* Equation (23) (`eq:gd_lower_bound`, `appendix.tex:172-177`): `subgrad_combined_lower_bound`.
* Theorem D.1 (`thm:subgrad_constant_lower_lip`, `appendix.tex:391-402`):
  `subgrad_constant_step_nonconvergence_lip`.
* Theorem D.2 (`thm:gd_els_lower_bound`, `appendix.tex:425-442`): `elsCyclePt`, `elsCycleDir`,
  `subgrad_els_lower_bound_qg`, `subgrad_els_lower_bound_lip`, `subgrad_els_lower_bound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Private `ℝ³` Euclidean helpers -/

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma one_lt_sqrt_three : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### One-sided Huber function and 3D lower-bound objective (Appendix A.2) -/

section NonConvObj

/-- The one-sided Huber function `h_δ` (`eq:huber_functions`, `appendix.tex:82-86`):
`(L / 2) * t ^ 2` for `t ≤ δ` and `L * δ * t - (L / 2) * δ ^ 2` for `t > δ`. -/
noncomputable def oneSidedHuber (L δ t : ℝ) : ℝ :=
  if t ≤ δ then (L / 2) * t ^ 2 else L * δ * t - (L / 2) * δ ^ 2

/-- Definitional unfolding of `oneSidedHuber`. -/
theorem oneSidedHuber_def (L δ t : ℝ) :
    oneSidedHuber L δ t = if t ≤ δ then (L / 2) * t ^ 2 else L * δ * t - (L / 2) * δ ^ 2 := by
  rfl

/-- Evaluation of `oneSidedHuber L δ t` for `t ≤ δ`. -/
theorem oneSidedHuber_of_le {L δ t : ℝ} (h : t ≤ δ) :
    oneSidedHuber L δ t = (L / 2) * t ^ 2 := by
  simp [oneSidedHuber_def, h]

/-- Evaluation of `oneSidedHuber L δ t` for `δ < t`. -/
theorem oneSidedHuber_of_gt {L δ t : ℝ} (h : δ < t) :
    oneSidedHuber L δ t = L * δ * t - (L / 2) * δ ^ 2 := by
  simp [oneSidedHuber_def, not_le.mpr h]

/-- Evaluation of `oneSidedHuber L δ` at `0` for `0 ≤ δ`. -/
theorem oneSidedHuber_zero {L δ : ℝ} (hδ : 0 ≤ δ) : oneSidedHuber L δ 0 = 0 := by
  rw [oneSidedHuber_of_le hδ]
  ring

/-- Nonnegativity of `oneSidedHuber L δ` for `0 ≤ L` and `0 ≤ δ`. -/
theorem oneSidedHuber_nonneg {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (t : ℝ) :
    0 ≤ oneSidedHuber L δ t := by
  by_cases h : t ≤ δ
  · rw [oneSidedHuber_of_le h]
    positivity
  · have hlt : δ < t := lt_of_not_ge h
    rw [oneSidedHuber_of_gt hlt]
    have : L * δ * t - (L / 2) * δ ^ 2 = L * δ * (t - δ) + (L / 2) * δ ^ 2 := by ring
    rw [this]
    have h1 : 0 ≤ L * δ * (t - δ) := mul_nonneg (mul_nonneg hL hδ) (by linarith)
    have h2 : 0 ≤ (L / 2) * δ ^ 2 := by positivity
    linarith

/-- Quadratic upper bound `oneSidedHuber L δ t ≤ (L / 2) * t ^ 2` for `0 ≤ L`. -/
theorem oneSidedHuber_le_half_mul_sq {L δ : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    oneSidedHuber L δ t ≤ (L / 2) * t ^ 2 := by
  by_cases h : t ≤ δ
  · rw [oneSidedHuber_of_le h]
  · rw [oneSidedHuber_of_gt (lt_of_not_ge h)]
    have hdiff : (L / 2) * t ^ 2 - (L * δ * t - (L / 2) * δ ^ 2) = (L / 2) * (t - δ) ^ 2 := by
      ring
    nlinarith [sq_nonneg (t - δ)]

/-- Everywhere differentiability of `oneSidedHuber L δ` with derivative `L * min t δ`. -/
theorem hasDerivAt_oneSidedHuber (L δ t : ℝ) :
    HasDerivAt (oneSidedHuber L δ) (L * min t δ) t := by
  rcases lt_trichotomy t δ with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    have hq : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2) (L * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul (L / 2) using 1
      ring
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
    exact oneSidedHuber_of_le (Set.mem_Iio.mp hs).le
  · rw [min_self]
    have hleft : HasDerivWithinAt (oneSidedHuber L t) (L * t) (Set.Iic t) t := by
      have hq : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2) (L * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        convert hsq.const_mul (L / 2) using 1
        ring
      exact hq.hasDerivWithinAt.congr (fun s hs ↦ oneSidedHuber_of_le (Set.mem_Iic.mp hs))
        (oneSidedHuber_of_le le_rfl)
    have hright : HasDerivWithinAt (oneSidedHuber L t) (L * t) (Set.Ici t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ L * t * s - (L / 2) * t ^ 2) (L * t) t := by
        simpa using ((hasDerivAt_id t).const_mul (L * t)).sub_const ((L / 2) * t ^ 2)
      refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hgt'
        · rw [oneSidedHuber_of_le le_rfl]
          ring
        · exact oneSidedHuber_of_gt hgt'
      · rw [oneSidedHuber_of_le le_rfl]
        ring
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
    exact hleft.union hright
  · rw [min_eq_right hgt.le]
    have hlin : HasDerivAt (fun s : ℝ ↦ L * δ * s - (L / 2) * δ ^ 2) (L * δ) t := by
      simpa using ((hasDerivAt_id t).const_mul (L * δ)).sub_const ((L / 2) * δ ^ 2)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    exact oneSidedHuber_of_gt (Set.mem_Ioi.mp hs)

/-- Derivative of `oneSidedHuber L δ` on the linear ray `δ < t`. -/
theorem hasDerivAt_oneSidedHuber_of_gt {L δ t : ℝ} (ht : δ < t) :
    HasDerivAt (oneSidedHuber L δ) (L * δ) t := by
  simpa [min_eq_right ht.le] using hasDerivAt_oneSidedHuber L δ t

/-- Continuity of `oneSidedHuber L δ` on `ℝ`. -/
theorem continuous_oneSidedHuber (L δ : ℝ) : Continuous (oneSidedHuber L δ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oneSidedHuber L δ t).continuousAt

/-- Convexity of `oneSidedHuber L δ` on `ℝ` for `0 ≤ L`. -/
theorem convexOn_oneSidedHuber {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) :
    ConvexOn ℝ Set.univ (oneSidedHuber L δ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_oneSidedHuber L δ t).differentiableAt) ?_
  have hderiv : deriv (oneSidedHuber L δ) = fun t ↦ L * min t δ :=
    funext fun t ↦ (hasDerivAt_oneSidedHuber L δ t).deriv
  rw [hderiv]
  exact fun _ _ h ↦ mul_le_mul_of_nonneg_left (min_le_min_right δ h) hL

/-- The three-dimensional counterexample objective of Appendix A.2 (`appendix.tex:97`):
`max (max ((L / 2) * (x 0 - 1 + |x 1| * √3)) (oneSidedHuber L δ (x 2))) ((lam / 2) * ‖x‖ ^ 2)`. -/
noncomputable def nonConvObj (L δ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (max ((L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3)) (oneSidedHuber L δ (x 2)))
    ((lam / 2) * ‖x‖ ^ 2)

/-- Definitional unfolding of `nonConvObj`. -/
theorem nonConvObj_def (L δ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nonConvObj L δ lam x =
      max (max ((L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3)) (oneSidedHuber L δ (x 2)))
        ((lam / 2) * ‖x‖ ^ 2) := by
  rfl

/-- Evaluation of `nonConvObj L δ lam` at `0` (`0 ≤ L`, `0 ≤ δ`). -/
theorem nonConvObj_zero {L δ lam : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    nonConvObj L δ lam 0 = 0 := by
  rw [nonConvObj_def]
  simp only [PiLp.zero_apply, abs_zero, zero_mul, add_zero, zero_sub, oneSidedHuber_zero hδ,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hneg : (L / 2) * (-1) ≤ 0 := by linarith
  rw [max_eq_right hneg, max_self]

/-- Convexity of `nonConvObj L δ lam` on `EuclideanSpace ℝ (Fin 3)` (`0 ≤ L`, `0 ≤ lam`). -/
theorem convexOn_nonConvObj {L δ lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (nonConvObj L δ lam) := by
  have hc1 :
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have habs : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
      calc |a * x 1 + b * y 1|
          ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = |a| * |x 1| + |b| * |y 1| := by rw [abs_mul, abs_mul]
        _ = a * |x 1| + b * |y 1| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hmid :
        a * x 0 + b * y 0 - 1 + |a * x 1 + b * y 1| * Real.sqrt 3 ≤
          a * (x 0 - 1 + |x 1| * Real.sqrt 3) + b * (y 0 - 1 + |y 1| * Real.sqrt 3) := by
      nlinarith
    have hL2 : 0 ≤ L / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hmid hL2
    linarith
  have hc2 :
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ oneSidedHuber L δ (x 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := (convexOn_oneSidedHuber hL δ).2 (mem_univ (x 2)) (mem_univ (y 2)) ha hb hab
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hc3 :
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (lam / 2) * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖
          ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']
        ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith
  exact (hc1.sup hc2).sup hc3

/-- Unique global minimizer of `nonConvObj L δ lam` is `{0}` (`0 ≤ L`, `0 ≤ δ`, `0 < lam`). -/
theorem minimizerSet_nonConvObj {L δ lam : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hlam : 0 < lam) :
    minimizerSet (nonConvObj L δ lam) = {0} := by
  ext x
  simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 := hx 0
    rw [nonConvObj_zero hL hδ] at h0
    have hge : (lam / 2) * ‖x‖ ^ 2 ≤ nonConvObj L δ lam x := le_max_right _ _
    have hsq : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hge.trans h0) (by positivity)
    have hnorm0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
    exact norm_eq_zero.mp hnorm0
  · rintro rfl y
    rw [nonConvObj_zero hL hδ]
    exact le_trans (by positivity : (0 : ℝ) ≤ (lam / 2) * ‖y‖ ^ 2) (le_max_right _ _)

/-- `nonConvObj L δ lam` belongs to `QG⁺(L)` (`0 < L`, `0 ≤ δ`, `0 < lam`, `lam ≤ L`). -/
theorem isQuadUpperBounded_nonConvObj {L δ lam : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hlam_le : lam ≤ L) :
    IsQuadUpperBounded L (nonConvObj L δ lam) := by
  rw [isQuadUpperBounded_iff_forall_norm_sq]
  refine ⟨hL.le, ⟨0, by simp [minimizerSet_nonConvObj hL.le hδ hlam]⟩, fun x xStar hxStar ↦ ?_⟩
  rw [minimizerSet_nonConvObj hL.le hδ hlam, Set.mem_singleton_iff] at hxStar
  subst hxStar
  rw [nonConvObj_zero hL.le hδ, sub_zero, sub_zero, nonConvObj_def]
  have hnsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := norm_sq_fin3 x
  have h1 : (L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3) ≤ (L / 2) * ‖x‖ ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hid :
        (x 0) ^ 2 + (x 1) ^ 2 - (x 0 - 1 + |x 1| * Real.sqrt 3) =
          (x 0 - 1 / 2) ^ 2 + (|x 1| - Real.sqrt 3 / 2) ^ 2 := by
      have habs2 : |x 1| ^ 2 = (x 1) ^ 2 := sq_abs (x 1)
      nlinarith
    have hle : x 0 - 1 + |x 1| * Real.sqrt 3 ≤ ‖x‖ ^ 2 := by
      rw [hnsq]
      nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (|x 1| - Real.sqrt 3 / 2), sq_nonneg (x 2)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have h2 : oneSidedHuber L δ (x 2) ≤ (L / 2) * ‖x‖ ^ 2 := by
    calc oneSidedHuber L δ (x 2)
        ≤ (L / 2) * (x 2) ^ 2 := oneSidedHuber_le_half_mul_sq hL.le (x 2)
      _ ≤ (L / 2) * ‖x‖ ^ 2 := by
          rw [hnsq]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
            (by positivity)
  have h3 : (lam / 2) * ‖x‖ ^ 2 ≤ (L / 2) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖)
  exact max_le (max_le h1 h2) h3

/-- Singleton subdifferential of `nonConvObj L δ lam` where the one-sided Huber branch strictly
dominates and `δ < x 2` (`appendix.tex:128-133`). -/
theorem hilbertSubdiff_nonConvObj_huber {L δ lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin 3)}
    (h21 : (L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3) < oneSidedHuber L δ (x 2))
    (h23 : (lam / 2) * ‖x‖ ^ 2 < oneSidedHuber L δ (x 2)) (hx2 : δ < x 2) :
    Optimization.hilbertSubdiff (nonConvObj L δ lam) x = {WithLp.toLp 2 ![0, 0, L * δ]} := by
  refine hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt (convexOn_nonConvObj hL hlam)
    fun v ↦ ?_
  let φ₁ : ℝ → ℝ := fun t ↦ (L / 2) * ((x + t • v) 0 - 1 + |(x + t • v) 1| * Real.sqrt 3)
  let φ₂ : ℝ → ℝ := fun t ↦ oneSidedHuber L δ ((x + t • v) 2)
  let φ₃ : ℝ → ℝ := fun t ↦ (lam / 2) * ‖x + t • v‖ ^ 2
  have hc_line : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hc1 : Continuous φ₁ := by
    change Continuous (fun t : ℝ ↦ (L / 2) * ((x 0 + t * v 0) - 1 + |x 1 + t * v 1| * Real.sqrt 3))
    fun_prop
  have hc2 : Continuous φ₂ := (continuous_oneSidedHuber L δ).comp
    (show Continuous (fun t : ℝ ↦ x 2 + t * v 2) by fun_prop)
  have hc3 : Continuous φ₃ := by fun_prop
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), φ₁ t < φ₂ t :=
    (isOpen_lt hc1 hc2).mem_nhds (by simpa [φ₁, φ₂] using h21)
  have hev3 : ∀ᶠ t in 𝓝 (0 : ℝ), φ₃ t < φ₂ t :=
    (isOpen_lt hc3 hc2).mem_nhds (by simpa [φ₃, φ₂] using h23)
  have heq : (fun t : ℝ ↦ nonConvObj L δ lam (x + t • v)) =ᶠ[𝓝 0] φ₂ := by
    filter_upwards [hev1, hev3] with t ht1 ht3
    rw [nonConvObj_def]
    change max (max (φ₁ t) (φ₂ t)) (φ₃ t) = φ₂ t
    rw [max_eq_right ht1.le, max_eq_left ht3.le]
  have hline : HasDerivAt (fun t : ℝ ↦ x 2 + t * v 2) (v 2) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (x 2)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v 2))
  have hderiv_φ₂ : HasDerivAt φ₂ (L * δ * v 2) 0 := by
    have h0 : HasDerivAt (oneSidedHuber L δ) (L * δ) (x 2 + 0 * v 2) := by
      simpa using hasDerivAt_oneSidedHuber_of_gt (L := L) hx2
    have hc : HasDerivAt (fun t : ℝ ↦ oneSidedHuber L δ (x 2 + t * v 2)) (L * δ * v 2) 0 := by
      simpa [Function.comp_def] using h0.comp 0 hline
    simpa [φ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc
  have hinner : ⟪WithLp.toLp 2 ![0, 0, L * δ], v⟫ = L * δ * v 2 := by
    rw [inner_fin3]
    simp
  rw [hinner]
  exact hderiv_φ₂.congr_of_eventuallyEq heq

/-- Singleton subdifferential of `nonConvObj L δ lam` where the affine-`abs` branch strictly
dominates and `0 < x 1` (`appendix.tex:139-143`). -/
theorem hilbertSubdiff_nonConvObj_linear {L δ lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin 3)}
    (h12 : oneSidedHuber L δ (x 2) < (L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3))
    (h13 : (lam / 2) * ‖x‖ ^ 2 < (L / 2) * (x 0 - 1 + |x 1| * Real.sqrt 3)) (hx1 : 0 < x 1) :
    Optimization.hilbertSubdiff (nonConvObj L δ lam) x =
      {WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0]} := by
  refine hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt (convexOn_nonConvObj hL hlam)
    fun v ↦ ?_
  let φ₁ : ℝ → ℝ := fun t ↦ (L / 2) * ((x + t • v) 0 - 1 + |(x + t • v) 1| * Real.sqrt 3)
  let φ₂ : ℝ → ℝ := fun t ↦ oneSidedHuber L δ ((x + t • v) 2)
  let φ₃ : ℝ → ℝ := fun t ↦ (lam / 2) * ‖x + t • v‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ (L / 2) * ((x 0 + t * v 0) - 1 + (x 1 + t * v 1) * Real.sqrt 3)
  have hc_line : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hc1 : Continuous φ₁ := by
    change Continuous (fun t : ℝ ↦ (L / 2) * ((x 0 + t * v 0) - 1 + |x 1 + t * v 1| * Real.sqrt 3))
    fun_prop
  have hc2 : Continuous φ₂ := (continuous_oneSidedHuber L δ).comp
    (show Continuous (fun t : ℝ ↦ x 2 + t * v 2) by fun_prop)
  have hc3 : Continuous φ₃ := by fun_prop
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), φ₂ t < φ₁ t :=
    (isOpen_lt hc2 hc1).mem_nhds (by simpa [φ₁, φ₂] using h12)
  have hev3 : ∀ᶠ t in 𝓝 (0 : ℝ), φ₃ t < φ₁ t :=
    (isOpen_lt hc3 hc1).mem_nhds (by simpa [φ₁, φ₃] using h13)
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : ℝ) < x 1 + t * v 1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ x 1 + t * v 1)).mem_nhds
      (by simpa using hx1)
  have heq : (fun t : ℝ ↦ nonConvObj L δ lam (x + t • v)) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hev2, hev3, hev_pos] with t ht2 ht3 hpos
    rw [nonConvObj_def]
    change max (max (φ₁ t) (φ₂ t)) (φ₃ t) = ψ t
    rw [max_eq_left ht2.le, max_eq_left ht3.le]
    simp only [φ₁, ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_of_pos hpos]
  have hd0 : HasDerivAt (fun t : ℝ ↦ x 0 + t * v 0 - 1) (v 0) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))).sub_const 1
  have hd1 : HasDerivAt (fun t : ℝ ↦ (x 1 + t * v 1) * Real.sqrt 3) (v 1 * Real.sqrt 3) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v 1))).mul_const (Real.sqrt 3)
    simpa using h
  have hderiv_ψ : HasDerivAt ψ ((L / 2) * (v 0 + v 1 * Real.sqrt 3)) 0 :=
    (hd0.fun_add hd1).const_mul (L / 2)
  have hinner :
      ⟪WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0], v⟫ =
        (L / 2) * (v 0 + v 1 * Real.sqrt 3) := by
    rw [inner_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hinner]
  exact hderiv_ψ.congr_of_eventuallyEq heq

end NonConvObj

/-! ### Theorem 2.2 and Equation (23): Last-iterate lower bounds -/

section Theorem22

private lemma nonConvObj_traj_ge_two {L η δ lam : ℝ} {n : ℕ} {γ : ℕ → ℝ} (hn2 : 1 < n)
    (hL : 0 < L) (hγ : ∀ i < n, 0 < γ i) (hη_pos : 0 < η)
    (hη_le_step : η ≤ L * γ (n - 1) * Real.sqrt 3 / 2)
    (hδ_pos : 0 < δ) (hδ_sq : δ ^ 2 = η * Real.sqrt 3 / (1 + L * γ (n - 2)))
    (hlam_pos : 0 < lam)
    (hlam_eq : lam = L * η / ((1 + L * γ (n - 2)) *
      (1 + η ^ 2 + (δ * (1 + ∑ k ∈ Finset.range (n - 1), L * γ k)) ^ 2)))
    {x g : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hx0 : x 0 = WithLp.toLp 2 ![1, η, δ * (1 + ∑ k ∈ Finset.range (n - 1), L * γ k)])
    (htraj : IsSubgradTraj (nonConvObj L δ lam) γ x g n) :
    (L / 2) * (L * γ (n - 1) - η * Real.sqrt 3) ≤
      nonConvObj L δ lam (x n) - nonConvObj L δ lam 0 := by
  have ⟨hsub_t, hupd_t⟩ := isSubgradTraj_iff.mp htraj
  have hγ_prev : 0 < γ (n - 2) := hγ (n - 2) (by omega)
  have hD_pos : 0 < 1 + L * γ (n - 2) := by linarith [mul_pos hL hγ_prev]
  have hD_gt1 : 1 < 1 + L * γ (n - 2) := by linarith [mul_pos hL hγ_prev]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let ξ : ℕ → ℝ := fun i ↦ δ * (1 + ∑ k ∈ Finset.Ico i (n - 1), L * γ k)
  have hξ0 : ξ 0 = δ * (1 + ∑ k ∈ Finset.range (n - 1), L * γ k) := by
    simp only [ξ, Nat.Ico_zero_eq_range]
  have hξ_last : ξ (n - 1) = δ := by simp [ξ]
  have hden_pos : 0 < 1 + η ^ 2 + ξ 0 ^ 2 := by positivity
  have hlam_full : (lam / 2) * (1 + η ^ 2 + ξ 0 ^ 2) = (L / 2) * η / (1 + L * γ (n - 2)) := by
    rw [hlam_eq, ← hξ0]
    field_simp [hD_pos.ne', hden_pos.ne']
  have hξ_le_ξ0 : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ ξ 0 := fun i ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico i (n - 1), L * γ k :=
      Finset.sum_nonneg fun k hk ↦
        mul_nonneg hL.le (hγ k (by have := (Finset.mem_Ico.mp hk).2; omega)).le
    have hsum_le :
        ∑ k ∈ Finset.Ico i (n - 1), L * γ k ≤ ∑ k ∈ Finset.Ico 0 (n - 1), L * γ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le i) le_rfl)
        fun k hk _ ↦ mul_nonneg hL.le (hγ k (by have := (Finset.mem_Ico.mp hk).2; omega)).le
    refine ⟨mul_nonneg hδ_pos.le (by linarith), ?_⟩
    rw [hξ0, ← Nat.Ico_zero_eq_range]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
  have hiter : ∀ i ≤ n - 1, x i = WithLp.toLp 2 ![1, η, ξ i] := fun i ↦ by
    induction i with
    | zero =>
      intro _
      rwa [hξ0]
    | succ i ih =>
      intro hi_le
      have hi_lt : i < n - 1 := Nat.lt_of_succ_le hi_le
      have hxi := ih hi_lt.le
      have hsum_ge : L * γ (n - 2) ≤ ∑ k ∈ Finset.Ico i (n - 1), L * γ k := by
        have hmem : n - 2 ∈ Finset.Ico i (n - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.single_le_sum (fun k hk ↦
          mul_nonneg hL.le (hγ k (by have := (Finset.mem_Ico.mp hk).2; omega)).le) hmem
      have hξi_gt_δ : δ < ξ i := by
        dsimp only [ξ]
        have hpos : 0 < L * γ (n - 2) := mul_pos hL hγ_prev
        exact lt_mul_of_one_lt_right hδ_pos (by linarith only [hpos, hsum_ge])
      have hhuber_val :
          oneSidedHuber L δ (ξ i) =
            (L / 2) * δ ^ 2 * (1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k) := by
        rw [oneSidedHuber_of_gt hξi_gt_δ]
        dsimp only [ξ]
        ring
      have h21 : (L / 2) * ((x i) 0 - 1 + |(x i) 1| * Real.sqrt 3) <
          oneSidedHuber L δ ((x i) 2) := by
        rw [hxi]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self,
          zero_add, abs_of_pos hη_pos]
        rw [hhuber_val, hδ_sq]
        have hnum : 1 + L * γ (n - 2) < 1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k := by
          linarith only [mul_pos hL hγ_prev, hsum_ge]
        have hratio : 1 < (1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k) / (1 + L * γ (n - 2)) :=
          (one_lt_div hD_pos).mpr hnum
        have hlhs_eq :
            (L / 2) * (η * Real.sqrt 3 / (1 + L * γ (n - 2))) *
                (1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k) =
              ((L / 2) * (η * Real.sqrt 3)) *
                ((1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k) / (1 + L * γ (n - 2))) := by
          ring
        rw [hlhs_eq]
        exact lt_mul_of_one_lt_right (by positivity) hratio
      have h23 : (lam / 2) * ‖x i‖ ^ 2 < oneSidedHuber L δ ((x i) 2) := by
        rw [hxi, norm_sq_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow]
        have hnorm_le : 1 + η ^ 2 + ξ i ^ 2 ≤ 1 + η ^ 2 + ξ 0 ^ 2 := by
          have hle := hξ_le_ξ0 i
          have hsq : ξ i ^ 2 ≤ ξ 0 ^ 2 := sq_le_sq' (by linarith only [hle.1, hle.2]) hle.2
          linarith only [hsq]
        have hlam_bound : (lam / 2) * (1 + η ^ 2 + ξ i ^ 2) ≤
            (L / 2) * η / (1 + L * γ (n - 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ lam / 2)
          linarith only [h1, hlam_full]
        have hlt_huber : (L / 2) * η / (1 + L * γ (n - 2)) < oneSidedHuber L δ (ξ i) := by
          rw [hhuber_val, hδ_sq]
          have h2 : 1 < 1 + 2 * ∑ k ∈ Finset.Ico i (n - 1), L * γ k := by
            linarith only [mul_pos hL hγ_prev, hsum_ge]
          have hstep1 :
              (L / 2) * η / (1 + L * γ (n - 2)) <
                (L / 2) * (η * Real.sqrt 3 / (1 + L * γ (n - 2))) := by
            have : (L / 2) * (η * Real.sqrt 3 / (1 + L * γ (n - 2))) =
                ((L / 2) * η / (1 + L * γ (n - 2))) * Real.sqrt 3 := by ring
            rw [this]
            exact lt_mul_of_one_lt_right (by positivity) one_lt_sqrt_three
          exact hstep1.trans (lt_mul_of_one_lt_right (by positivity) h2)
        linarith only [hlam_bound, hlt_huber]
      have hgi : g i = WithLp.toLp 2 ![0, 0, L * δ] := by
        have hmem := hsub_t i (by omega)
        have hx2_gt : δ < (x i) 2 := by simpa [hxi] using hξi_gt_δ
        rw [hilbertSubdiff_nonConvObj_huber hL.le hlam_pos.le h21 h23 hx2_gt,
          Set.mem_singleton_iff] at hmem
        exact hmem
      have hstep : x (i + 1) = x i - γ i • WithLp.toLp 2 ![0, 0, L * δ] := by
        rw [hupd_t i (by omega), hgi]
      have hξ_step : ξ i - γ i * (L * δ) = ξ (i + 1) := by
        dsimp only [ξ]
        rw [Finset.sum_eq_sum_Ico_succ_bot hi_lt]
        ring
      rw [hstep, hxi]
      ext j
      fin_cases j <;> simp [hξ_step]
  have hx_prev : x (n - 1) = WithLp.toLp 2 ![1, η, δ] := by
    rw [hiter (n - 1) le_rfl, hξ_last]
  have h12_last :
      oneSidedHuber L δ ((x (n - 1)) 2) <
        (L / 2) * ((x (n - 1)) 0 - 1 + |(x (n - 1)) 1| * Real.sqrt 3) := by
    rw [hx_prev]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      oneSidedHuber_of_le le_rfl, sub_self, zero_add, abs_of_pos hη_pos]
    rw [hδ_sq]
    have heq : (L / 2) * (η * Real.sqrt 3 / (1 + L * γ (n - 2))) =
        ((L / 2) * (η * Real.sqrt 3)) / (1 + L * γ (n - 2)) := by ring
    rw [heq, div_lt_iff₀ hD_pos]
    exact lt_mul_of_one_lt_right (by positivity) hD_gt1
  have h13_last :
      (lam / 2) * ‖x (n - 1)‖ ^ 2 <
        (L / 2) * ((x (n - 1)) 0 - 1 + |(x (n - 1)) 1| * Real.sqrt 3) := by
    rw [hx_prev, norm_sq_fin3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, sub_self,
      zero_add, abs_of_pos hη_pos]
    have hδ_le_ξ0 : δ ≤ ξ 0 := by
      rw [← hξ_last]
      exact (hξ_le_ξ0 (n - 1)).2
    have hnorm_le : 1 + η ^ 2 + δ ^ 2 ≤ 1 + η ^ 2 + ξ 0 ^ 2 := by
      have hsq : δ ^ 2 ≤ ξ 0 ^ 2 := sq_le_sq' (by linarith only [hδ_pos, hδ_le_ξ0]) hδ_le_ξ0
      linarith only [hsq]
    have hlam_bound : (lam / 2) * (1 + η ^ 2 + δ ^ 2) ≤ (L / 2) * η / (1 + L * γ (n - 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ lam / 2)
      linarith only [h1, hlam_full]
    have hlt : (L / 2) * η / (1 + L * γ (n - 2)) < (L / 2) * (η * Real.sqrt 3) := by
      rw [div_lt_iff₀ hD_pos]
      have hpos : 0 < (L / 2) * η := by positivity
      have hprod : (L / 2) * (η * Real.sqrt 3) = ((L / 2) * η) * Real.sqrt 3 := by ring
      rw [hprod]
      exact (lt_mul_of_one_lt_right hpos one_lt_sqrt_three).trans
        (lt_mul_of_one_lt_right (mul_pos hpos hsqrt3_pos) hD_gt1)
    linarith only [hlam_bound, hlt]
  have hg_last : g (n - 1) = WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0] := by
    have hmem := hsub_t (n - 1) (by omega)
    have hx1_pos : 0 < (x (n - 1)) 1 := by simpa [hx_prev] using hη_pos
    rw [hilbertSubdiff_nonConvObj_linear hL.le hlam_pos.le h12_last h13_last hx1_pos,
      Set.mem_singleton_iff] at hmem
    exact hmem
  have hxn_eq : x n = x (n - 1) - γ (n - 1) • WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0] := by
    have hstep := hupd_t (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hg_last] at hstep
    exact hstep
  rw [nonConvObj_zero hL.le hδ_pos.le, sub_zero]
  have hge : (L / 2) * (x n 0 - 1 + |x n 1| * Real.sqrt 3) ≤ nonConvObj L δ lam (x n) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hxn_0 : x n 0 = 1 - L * γ (n - 1) / 2 := by
    rw [hxn_eq, hx_prev]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hxn_1 : x n 1 = η - L * γ (n - 1) * Real.sqrt 3 / 2 := by
    rw [hxn_eq, hx_prev]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  have habs1 : |x n 1| = L * γ (n - 1) * Real.sqrt 3 / 2 - η := by
    rw [hxn_1, abs_of_nonpos (by linarith only [hη_le_step])]
    ring
  rw [hxn_0, habs1] at hge
  have halg :
      (L / 2) * (1 - L * γ (n - 1) / 2 - 1 +
          (L * γ (n - 1) * Real.sqrt 3 / 2 - η) * Real.sqrt 3) =
        (L / 2) * (L * γ (n - 1) - η * Real.sqrt 3) := by
    calc (L / 2) * (1 - L * γ (n - 1) / 2 - 1 +
            (L * γ (n - 1) * Real.sqrt 3 / 2 - η) * Real.sqrt 3)
        = (L / 2) * (-(L * γ (n - 1) / 2) + (L * γ (n - 1) / 2) * Real.sqrt 3 ^ 2 -
            η * Real.sqrt 3) := by ring
      _ = (L / 2) * (L * γ (n - 1) - η * Real.sqrt 3) := by rw [hsq3]; ring
  linarith only [hge, halg]

/-- **Theorem 2.2** (`thm:non_convergence_gd`, `core.tex:190-196`, `appendix.tex:65-164`): for any
`n ≥ 1`, `0 < L`, strictly positive step sizes `(γ_i)_{0 ≤ i < n}`, and `0 < ε`, there exist a
convex `L`-`QG⁺` function `f : ℝ³ → ℝ` with `minimizerSet f = {0}` and a starting point `x₀` with
`1 ≤ d(x₀, 𝒳_⋆)` such that every subgradient trajectory starting at `x₀` satisfies both
`(L / 2) * (L γ_{n-1}) * d(x₀, 𝒳_⋆) ^ 2 - ε ≤ f(x_n) - f(0)` and the normalized form
`(L / 2) * (L γ_{n-1}) - ε ≤ (f(x_n) - f(0)) / d(x₀, 𝒳_⋆) ^ 2`. -/
theorem subgrad_last_iterate_lower_bound {L ε : ℝ} {n : ℕ} {γ : ℕ → ℝ} (hn : 1 ≤ n)
    (hL : 0 < L) (hγ : ∀ i < n, 0 < γ i) (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧ minimizerSet f = {0} ∧
      1 ≤ Metric.infDist x₀ (minimizerSet f) ∧
      ∀ (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
        x 0 = x₀ → IsSubgradTraj f γ x g n →
          (L / 2) * (L * γ (n - 1)) * (Metric.infDist x₀ (minimizerSet f)) ^ 2 - ε ≤
            f (x n) - f 0 ∧
          (L / 2) * (L * γ (n - 1)) - ε ≤
            (f (x n) - f 0) / (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
  have hγ_last : 0 < γ (n - 1) := hγ (n - 1) (by omega)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set c : ℝ := (L / 2) * (L * γ (n - 1))
  have hc_pos : 0 < c := by positivity
  rcases hn.eq_or_lt with rfl | hn2
  · -- Case `n = 1`: take `δ = 0`, `x₀ = (1, η, 0)`
    set M₁ : ℝ := L * Real.sqrt 3 / 2 + c
    have hM₁_pos : 0 < M₁ := by positivity
    set η : ℝ := min 1 (min (L * γ 0 * Real.sqrt 3 / 2) (ε / M₁))
    have hη_pos : 0 < η := lt_min one_pos (lt_min (by positivity) (div_pos hε hM₁_pos))
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_le_step : η ≤ L * γ 0 * Real.sqrt 3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_eps : η ≤ ε / M₁ := (min_le_right _ _).trans (min_le_right _ _)
    set lam : ℝ := L * η / (1 + η ^ 2)
    have hlam_pos : 0 < lam := div_pos (by positivity) (by positivity)
    have hlam_le : lam ≤ L := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * η ≤ 1 + η ^ 2 := by nlinarith [sq_nonneg (1 - η)]
      nlinarith
    set f : EuclideanSpace ℝ (Fin 3) → ℝ := nonConvObj L 0 lam
    set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, η, 0]
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 + η ^ 2 := by
      rw [norm_sq_fin3]
      simp [x₀]
    have hdist_eq : Metric.infDist x₀ (minimizerSet f) = ‖x₀‖ := by
      rw [minimizerSet_nonConvObj hL.le le_rfl hlam_pos, Metric.infDist_singleton, dist_zero_right]
    have hdist_ge1 : 1 ≤ Metric.infDist x₀ (minimizerSet f) := by
      rw [hdist_eq]
      have h1 : (1 : ℝ) ≤ ‖x₀‖ ^ 2 := by linarith [sq_nonneg η]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (‖x₀‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = ‖x₀‖ := Real.sqrt_sq (norm_nonneg x₀)
    refine ⟨f, x₀, convexOn_nonConvObj hL.le hlam_pos.le,
      isQuadUpperBounded_nonConvObj hL le_rfl hlam_pos hlam_le,
      minimizerSet_nonConvObj hL.le le_rfl hlam_pos, hdist_ge1, ?_⟩
    intro x g hx0 htraj
    have ⟨hsub_t, hupd_t⟩ := isSubgradTraj_iff.mp htraj
    have h12 : oneSidedHuber L 0 (x₀ 2) < (L / 2) * (x₀ 0 - 1 + |x₀ 1| * Real.sqrt 3) := by
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        oneSidedHuber_zero le_rfl, sub_self, zero_add, abs_of_pos hη_pos]
      positivity
    have h13 : (lam / 2) * ‖x₀‖ ^ 2 < (L / 2) * (x₀ 0 - 1 + |x₀ 1| * Real.sqrt 3) := by
      rw [hx₀_sq]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_add,
        abs_of_pos hη_pos]
      have hlam_mul : (lam / 2) * (1 + η ^ 2) = (L / 2) * η := by
        dsimp only [lam]
        have hden : 1 + η ^ 2 ≠ 0 := by positivity
        field_simp [hden]
      rw [hlam_mul]
      have hlt : 1 < Real.sqrt 3 := one_lt_sqrt_three
      have hpos : 0 < (L / 2) * η := by positivity
      have hprod : (L / 2) * (η * Real.sqrt 3) = ((L / 2) * η) * Real.sqrt 3 := by ring
      rw [hprod]
      nlinarith
    have hg0 : g 0 = WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0] := by
      have hmem := hsub_t 0 Nat.zero_lt_one
      rw [hx0, hilbertSubdiff_nonConvObj_linear hL.le hlam_pos.le h12 h13
        (by simpa [x₀] using hη_pos), Set.mem_singleton_iff] at hmem
      exact hmem
    have hx1_eq : x 1 = x₀ - γ 0 • WithLp.toLp 2 ![L / 2, L * Real.sqrt 3 / 2, 0] := by
      rw [hupd_t 0 Nat.zero_lt_one, hx0, hg0]
    have hfx1 : (L / 2) * (L * γ 0 - η * Real.sqrt 3) ≤ f (x 1) - f 0 := by
      dsimp only [f]
      rw [nonConvObj_zero hL.le le_rfl, sub_zero]
      have hge : (L / 2) * (x 1 0 - 1 + |x 1 1| * Real.sqrt 3) ≤ nonConvObj L 0 lam (x 1) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hx1_0 : x 1 0 = 1 - L * γ 0 / 2 := by
        rw [hx1_eq]
        simp only [x₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        ring
      have hx1_1 : x 1 1 = η - L * γ 0 * Real.sqrt 3 / 2 := by
        rw [hx1_eq]
        simp only [x₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        ring
      have habs1 : |x 1 1| = L * γ 0 * Real.sqrt 3 / 2 - η := by
        rw [hx1_1, abs_of_nonpos (by linarith)]
        ring
      rw [hx1_0, habs1] at hge
      have halg :
          (L / 2) * (1 - L * γ 0 / 2 - 1 + (L * γ 0 * Real.sqrt 3 / 2 - η) * Real.sqrt 3) =
            (L / 2) * (L * γ 0 - η * Real.sqrt 3) := by
        calc (L / 2) * (1 - L * γ 0 / 2 - 1 + (L * γ 0 * Real.sqrt 3 / 2 - η) * Real.sqrt 3)
            = (L / 2) * (-(L * γ 0 / 2) + (L * γ 0 / 2) * Real.sqrt 3 ^ 2 -
                η * Real.sqrt 3) := by ring
          _ = (L / 2) * (L * γ 0 - η * Real.sqrt 3) := by rw [hsq3]; ring
      linarith only [hge, halg]
    have hη_sq_le : η ^ 2 ≤ η := by
      simpa [sq] using mul_le_mul_of_nonneg_left hη_le1 hη_pos.le
    have hloss : (L * Real.sqrt 3 / 2) * η + c * η ^ 2 ≤ ε := by
      have hMη : (L * Real.sqrt 3 / 2 + c) * η ≤ ε := (le_div_iff₀' hM₁_pos).mp hη_le_eps
      have hcη : c * η ^ 2 ≤ c * η := mul_le_mul_of_nonneg_left hη_sq_le hc_pos.le
      linarith only [hMη, hcη]
    have hmain : c * (Metric.infDist x₀ (minimizerSet f)) ^ 2 - ε ≤ f (x 1) - f 0 := by
      rw [hdist_eq, hx₀_sq]
      dsimp only [c] at hloss ⊢
      simp only [Nat.sub_self] at hloss ⊢
      linarith only [hfx1, hloss]
    refine ⟨by simpa [c] using hmain, ?_⟩
    have hd_sq_ge : 1 ≤ (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
      rw [hdist_eq, hx₀_sq]
      linarith only [sq_nonneg η]
    have hd_sq_pos : 0 < (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by linarith only [hd_sq_ge]
    rw [le_div_iff₀ hd_sq_pos]
    have hmul_eps : ε ≤ ε * (Metric.infDist x₀ (minimizerSet f)) ^ 2 :=
      le_mul_of_one_le_right hε.le hd_sq_ge
    dsimp only [c] at hmain ⊢
    simp only [Nat.sub_self] at hmain ⊢
    linarith only [hmain, hmul_eps]
  · -- Case `n ≥ 2`: full 3D Huber-to-linear construction (`appendix.tex:74-164`)
    have hγ_prev : 0 < γ (n - 2) := hγ (n - 2) (by omega)
    set S' : ℝ := ∑ k ∈ Finset.range (n - 1), L * γ k
    set D : ℝ := 1 + L * γ (n - 2)
    have hD_gt1 : 1 < D := by dsimp only [D]; linarith [mul_pos hL hγ_prev]
    have hD_pos : 0 < D := by linarith only [hD_gt1]
    have hS'_nn : 0 ≤ S' := Finset.sum_nonneg fun k hk ↦
      mul_nonneg hL.le (hγ k (by have := Finset.mem_range.mp hk; omega)).le
    set K : ℝ := Real.sqrt 3 * (1 + S') ^ 2 / D
    have hK_pos : 0 < K := by positivity
    set M₂ : ℝ := L * Real.sqrt 3 / 2 + c * (1 + K)
    have hM₂_pos : 0 < M₂ := by positivity
    set η : ℝ := min 1 (min (L * γ (n - 1) * Real.sqrt 3 / 2) (ε / M₂))
    have hη_pos : 0 < η := lt_min one_pos (lt_min (by positivity) (div_pos hε hM₂_pos))
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_le_step : η ≤ L * γ (n - 1) * Real.sqrt 3 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_eps : η ≤ ε / M₂ := (min_le_right _ _).trans (min_le_right _ _)
    set δ : ℝ := Real.sqrt (η * Real.sqrt 3 / D)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ_sq : δ ^ 2 = η * Real.sqrt 3 / D := Real.sq_sqrt (by positivity)
    set ξ₀ : ℝ := δ * (1 + S')
    have hξ₀_sq : ξ₀ ^ 2 = K * η := by
      dsimp only [ξ₀, K]
      rw [mul_pow, hδ_sq]
      ring
    set lam : ℝ := L * η / (D * (1 + η ^ 2 + ξ₀ ^ 2))
    have hden_pos : 0 < 1 + η ^ 2 + ξ₀ ^ 2 := by positivity
    have hlam_pos : 0 < lam := div_pos (by positivity) (mul_pos hD_pos hden_pos)
    have hlam_le : lam ≤ L := by
      rw [div_le_iff₀ (mul_pos hD_pos hden_pos)]
      have h1 : η ≤ 1 + η ^ 2 + ξ₀ ^ 2 := by
        linarith only [hη_le1, sq_nonneg η, sq_nonneg ξ₀]
      have h2 : η ≤ D * (1 + η ^ 2 + ξ₀ ^ 2) :=
        h1.trans (le_mul_of_one_le_left hden_pos.le hD_gt1.le)
      exact mul_le_mul_of_nonneg_left h2 hL.le
    set f : EuclideanSpace ℝ (Fin 3) → ℝ := nonConvObj L δ lam
    set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, η, ξ₀]
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 + η ^ 2 + ξ₀ ^ 2 := by
      rw [norm_sq_fin3]
      simp [x₀]
    have hdist_eq : Metric.infDist x₀ (minimizerSet f) = ‖x₀‖ := by
      rw [minimizerSet_nonConvObj hL.le hδ_pos.le hlam_pos, Metric.infDist_singleton,
        dist_zero_right]
    have hdist_ge1 : 1 ≤ Metric.infDist x₀ (minimizerSet f) := by
      rw [hdist_eq]
      have h1 : (1 : ℝ) ≤ ‖x₀‖ ^ 2 := by linarith only [hx₀_sq, sq_nonneg η, sq_nonneg ξ₀]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (‖x₀‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = ‖x₀‖ := Real.sqrt_sq (norm_nonneg x₀)
    refine ⟨f, x₀, convexOn_nonConvObj hL.le hlam_pos.le,
      isQuadUpperBounded_nonConvObj hL hδ_pos.le hlam_pos hlam_le,
      minimizerSet_nonConvObj hL.le hδ_pos.le hlam_pos, hdist_ge1, ?_⟩
    intro x g hx0 htraj
    have hfxn := nonConvObj_traj_ge_two hn2 hL hγ hη_pos hη_le_step hδ_pos hδ_sq hlam_pos rfl
      hx0 htraj
    have hη_sq_le : η ^ 2 ≤ η := by
      simpa [sq] using mul_le_mul_of_nonneg_left hη_le1 hη_pos.le
    have hloss : (L * Real.sqrt 3 / 2) * η + c * (η ^ 2 + ξ₀ ^ 2) ≤ ε := by
      have hMη : (L * Real.sqrt 3 / 2 + c * (1 + K)) * η ≤ ε :=
        (le_div_iff₀' hM₂_pos).mp hη_le_eps
      have hcη : c * η ^ 2 ≤ c * η := mul_le_mul_of_nonneg_left hη_sq_le hc_pos.le
      rw [hξ₀_sq]
      linarith only [hMη, hcη]
    have hmain : c * (Metric.infDist x₀ (minimizerSet f)) ^ 2 - ε ≤ f (x n) - f 0 := by
      rw [hdist_eq, hx₀_sq]
      dsimp only [c, f] at hloss ⊢
      linarith only [hfxn, hloss]
    refine ⟨hmain, ?_⟩
    have hd_sq_ge : 1 ≤ (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
      rw [hdist_eq, hx₀_sq]
      linarith only [sq_nonneg η, sq_nonneg ξ₀]
    have hd_sq_pos : 0 < (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by linarith only [hd_sq_ge]
    rw [le_div_iff₀ hd_sq_pos]
    have hmul_eps : ε ≤ ε * (Metric.infDist x₀ (minimizerSet f)) ^ 2 :=
      le_mul_of_one_le_right hε.le hd_sq_ge
    linarith only [hmain, hmul_eps]

/-- **Equation (23)** (`eq:gd_lower_bound`, `appendix.tex:172-177`): combined variable-step lower
bound on `ℝ³`, uniting the Huber lower bound (`eq:LB_smooth`) and Theorem 2.2
(`thm:non_convergence_gd`). -/
theorem subgrad_combined_lower_bound {L ε : ℝ} {n : ℕ} {γ : ℕ → ℝ} (hn : 1 ≤ n)
    (hL : 0 < L) (hγ : ∀ i < n, 0 < γ i) (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧ minimizerSet f = {0} ∧
      1 ≤ Metric.infDist x₀ (minimizerSet f) ∧
      ∀ (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
        x 0 = x₀ → IsSubgradTraj f γ x g n →
          max ((L / 2) * (1 / (1 + 2 * ∑ k ∈ Finset.range n, L * γ k)))
              ((L / 2) * (L * γ (n - 1))) *
              (Metric.infDist x₀ (minimizerSet f)) ^ 2 - ε ≤
            f (x n) - f 0 ∧
          max ((L / 2) * (1 / (1 + 2 * ∑ k ∈ Finset.range n, L * γ k)))
              ((L / 2) * (L * γ (n - 1))) - ε ≤
            (f (x n) - f 0) / (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
  set A : ℝ := (L / 2) * (1 / (1 + 2 * ∑ k ∈ Finset.range n, L * γ k))
  set B : ℝ := (L / 2) * (L * γ (n - 1))
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right hAB]
    exact subgrad_last_iterate_lower_bound hn hL hγ hε
  · rw [max_eq_left hBA]
    set S : ℝ := ∑ k ∈ Finset.range n, L * γ k
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk ↦
      mul_nonneg hL.le (hγ k (Finset.mem_range.mp hk)).le
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun z ↦ scaledHuber L (z 0) + (L / 2) * ((z 1) ^ 2 + (z 2) ^ 2)
    set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 + 2 * S, 0, 0]
    have hf_conv : ConvexOn ℝ Set.univ f := by
      have hc0 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 3) ↦ scaledHuber L (z 0)) := by
        refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          (convexOn_scaledHuber hL.le).2 (mem_univ (u 0)) (mem_univ (v 0)) ha hb hab
      have hc1 : ConvexOn ℝ Set.univ
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ (L / 2) * ((z 1) ^ 2 + (z 2) ^ 2)) := by
        refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsq1 : (a * u 1 + b * v 1) ^ 2 ≤ a * (u 1) ^ 2 + b * (v 1) ^ 2 := by
          have ha' : a = 1 - b := by linarith
          have hid : a * (u 1) ^ 2 + b * (v 1) ^ 2 - (a * u 1 + b * v 1) ^ 2 =
              a * b * (u 1 - v 1) ^ 2 := by rw [ha']; ring
          nlinarith [mul_nonneg ha hb, sq_nonneg (u 1 - v 1)]
        have hsq2 : (a * u 2 + b * v 2) ^ 2 ≤ a * (u 2) ^ 2 + b * (v 2) ^ 2 := by
          have ha' : a = 1 - b := by linarith
          have hid : a * (u 2) ^ 2 + b * (v 2) ^ 2 - (a * u 2 + b * v 2) ^ 2 =
              a * b * (u 2 - v 2) ^ 2 := by rw [ha']; ring
          nlinarith [mul_nonneg ha hb, sq_nonneg (u 2 - v 2)]
        nlinarith
      exact hc0.add hc1
    have hf_zero : f 0 = 0 := by simp [f]
    have hf_min : minimizerSet f = {0} := by
      ext z
      simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        have h0 := hz 0
        rw [hf_zero] at h0
        have hnn0 : 0 ≤ scaledHuber L (z 0) := scaledHuber_nonneg hL.le (z 0)
        have hnn12 : 0 ≤ (L / 2) * ((z 1) ^ 2 + (z 2) ^ 2) := by positivity
        have hsh0 : scaledHuber L (z 0) = 0 := by dsimp only [f] at h0; linarith
        have hq_le : (L / 2) * ((z 1) ^ 2 + (z 2) ^ 2) ≤ 0 := by dsimp only [f] at h0; linarith
        have hq0 : (z 1) ^ 2 + (z 2) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hq_le (by positivity)
        have hz0 : z 0 = 0 := by
          have hmem : z 0 ∈ minimizerSet (scaledHuber L) :=
            mem_minimizerSet_iff.mpr fun y ↦ by rw [hsh0]; exact scaledHuber_nonneg hL.le y
          rwa [minimizerSet_scaledHuber hL, Set.mem_singleton_iff] at hmem
        have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
        have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
        ext j
        fin_cases j <;> simp [hz0, hz1, hz2]
      · rintro rfl y
        rw [hf_zero]
        dsimp only [f]
        have hnn0 := scaledHuber_nonneg hL.le (y 0)
        positivity
    have hf_qg : IsQuadUpperBounded L f := by
      rw [isQuadUpperBounded_iff_forall_norm_sq]
      refine ⟨hL.le, ⟨0, by simp [hf_min]⟩, fun z xStar hxStar ↦ ?_⟩
      rw [hf_min, Set.mem_singleton_iff] at hxStar
      subst hxStar
      rw [hf_zero, sub_zero, sub_zero, norm_sq_fin3]
      have hsh_le : scaledHuber L (z 0) ≤ (L / 2) * (z 0) ^ 2 := by
        have hmem0 : (0 : ℝ) ∈ minimizerSet (scaledHuber L) := by
          simp [minimizerSet_scaledHuber hL]
        have h := (isQuadUpperBounded_scaledHuber hL).sub_le_norm_sq (z 0) hmem0
        simpa [Real.norm_eq_abs, sq_abs] using h
      dsimp only [f]
      linarith
    have hdist_x0 : Metric.infDist x₀ (minimizerSet f) = 1 + 2 * S := by
      rw [hf_min, Metric.infDist_singleton, dist_zero_right]
      have hsq : ‖x₀‖ ^ 2 = (1 + 2 * S) ^ 2 := by
        rw [norm_sq_fin3]
        simp [x₀]
      calc ‖x₀‖ = Real.sqrt (‖x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x₀)).symm
        _ = Real.sqrt ((1 + 2 * S) ^ 2) := by rw [hsq]
        _ = 1 + 2 * S := Real.sqrt_sq (by linarith)
    refine ⟨f, x₀, hf_conv, hf_qg, hf_min, by linarith, ?_⟩
    intro x g hx0 htraj
    have ⟨hsub_t, hupd_t⟩ := isSubgradTraj_iff.mp htraj
    have hsubdiff_f : ∀ z : EuclideanSpace ℝ (Fin 3),
        Optimization.hilbertSubdiff f z =
          {WithLp.toLp 2 ![L * Optimization.huberDeriv 1 (z 0), L * z 1, L * z 2]} := fun z ↦ by
      refine hilbertSubdiff_eq_singleton_of_hasDirectionalDerivAt hf_conv fun v ↦ ?_
      have hd0 : HasDerivAt (fun t : ℝ ↦ scaledHuber L (z 0 + t * v 0))
          (L * Optimization.huberDeriv 1 (z 0) * v 0) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ z 0 + t * v 0) (v 0) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (z 0)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))
        have h0 : HasDerivAt (scaledHuber L) (L * Optimization.huberDeriv 1 (z 0))
            (z 0 + 0 * v 0) := by
          simpa using hasDerivAt_scaledHuber L (z 0)
        simpa [Function.comp_def] using h0.comp 0 hline
      have hd1 : HasDerivAt (fun t : ℝ ↦ (z 1 + t * v 1) ^ 2) (2 * z 1 * v 1) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ z 1 + t * v 1) (v 1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (z 1)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (v 1))
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (z 1 + 0 * v 1)) (z 1 + 0 * v 1) := by
          simpa using hasDerivAt_pow 2 (z 1 + 0 * v 1)
        simpa [Function.comp_def] using hsq.comp 0 hline
      have hd2 : HasDerivAt (fun t : ℝ ↦ (z 2 + t * v 2) ^ 2) (2 * z 2 * v 2) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ z 2 + t * v 2) (v 2) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (z 2)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (v 2))
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (z 2 + 0 * v 2)) (z 2 + 0 * v 2) := by
          simpa using hasDerivAt_pow 2 (z 2 + 0 * v 2)
        simpa [Function.comp_def] using hsq.comp 0 hline
      have htot := hd0.fun_add ((hd1.fun_add hd2).const_mul (L / 2))
      have hinner :
          ⟪WithLp.toLp 2 ![L * Optimization.huberDeriv 1 (z 0), L * z 1, L * z 2], v⟫ =
            L * Optimization.huberDeriv 1 (z 0) * v 0 +
              (L / 2) * (2 * z 1 * v 1 + 2 * z 2 * v 2) := by
        rw [inner_fin3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hinner]
      simpa [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using htot
    have hzero12 : ∀ k ≤ n, (x k) 1 = 0 ∧ (x k) 2 = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro _
        simp [hx0, x₀]
      | succ k ih =>
        intro hkn
        have hk_lt : k < n := Nat.lt_of_succ_le hkn
        obtain ⟨h1, h2⟩ := ih hk_lt.le
        have hgk := hsub_t k hk_lt
        rw [hsubdiff_f (x k), Set.mem_singleton_iff] at hgk
        rw [hupd_t k hk_lt, hgk]
        simp [h1, h2]
    have h1d_traj : IsSubgradTraj (scaledHuber L) γ (fun k ↦ (x k) 0) (fun k ↦ (g k) 0) n := by
      refine isSubgradTraj_iff.mpr ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hgk := hsub_t k hk
        rw [hsubdiff_f (x k), Set.mem_singleton_iff] at hgk
        rw [hilbertSubdiff_scaledHuber hL.le ((x k) 0), Set.mem_singleton_iff, hgk]
        simp
      · have hstep := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) (hupd_t k hk)
        simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hstep
    have h1d := subgrad_huber_variable_step_lower_bound hL (fun k hk ↦ (hγ k hk).le)
      (by simp [hx0, x₀, S]) h1d_traj
    have hfxn_eq : f (x n) - f 0 = scaledHuber L ((x n) 0) - scaledHuber L 0 := by
      obtain ⟨h1, h2⟩ := hzero12 n le_rfl
      simp [f, hf_zero, h1, h2]
    have h1d_dist : Metric.infDist ((x 0) 0) (minimizerSet (scaledHuber L)) = 1 + 2 * S := by
      rw [minimizerSet_scaledHuber hL, Metric.infDist_singleton, Real.dist_eq, sub_zero, hx0]
      simp [x₀, abs_of_nonneg (by linarith : 0 ≤ 1 + 2 * S)]
    have hexact : f (x n) - f 0 = A * (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by
      rw [hfxn_eq, h1d.2, h1d_dist, hdist_x0]
    have hd_pos : 0 < (Metric.infDist x₀ (minimizerSet f)) ^ 2 := by rw [hdist_x0]; positivity
    refine ⟨by linarith, ?_⟩
    rw [hexact, mul_div_cancel_right₀ _ hd_pos.ne']
    linarith

end Theorem22

/-! ### Theorem D.1: Non-convergence of constant-step subgradient on `M`-Lipschitz functions -/

section TheoremD1

/-- **Theorem D.1** (`thm:subgrad_constant_lower_lip`, `appendix.tex:391-402`): for any `M > 0`
and constant step size `γ > 0`, on the `M`-Lipschitz convex function `f(z) = M |z|` starting at
`x₀ = (3 / 4) * M * γ`, every subgradient trajectory cycles between `(3 / 4) M γ` and
`-(1 / 4) M γ`, fails to converge to `0`, keeps both `f(x_n) - f(0)` and `f(x̄_n) - f(0)` bounded
below by `(1 / 4) M ^ 2 γ`, and has Polyak–Ruppert averages converging to `(1 / 4) M γ`. -/
theorem subgrad_constant_step_nonconvergence_lip {M : ℝ≥0} {γ : ℝ} (hM : 0 < (M : ℝ))
    (hγ : 0 < γ) :
    let f : ℝ → ℝ := fun z ↦ (M : ℝ) * |z|
    let x₀ : ℝ := (3 / 4 : ℝ) * (M : ℝ) * γ
    ConvexOn ℝ Set.univ f ∧ LipschitzWith M f ∧ minimizerSet f = {0} ∧
      ∀ (x g : ℕ → ℝ), x 0 = x₀ → (∀ n, IsSubgradTraj f (fun _ ↦ γ) x g n) →
        (∀ k, x (2 * k) = (3 / 4 : ℝ) * (M : ℝ) * γ ∧
          x (2 * k + 1) = -(1 / 4 : ℝ) * (M : ℝ) * γ) ∧
        (∀ n, (1 / 4 : ℝ) * (M : ℝ) ^ 2 * γ ≤ f (x n) - f 0) ∧
        (∀ n, (1 / 4 : ℝ) * (M : ℝ) ^ 2 * γ ≤ f (polyakRuppertAvg x n) - f 0) ∧
        ¬ Tendsto x atTop (𝓝 0) ∧
        Tendsto (polyakRuppertAvg x) atTop (𝓝 ((1 / 4 : ℝ) * (M : ℝ) * γ)) := by
  intro f x₀
  have hM_nn : 0 ≤ (M : ℝ) := hM.le
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have habs : |a * u + b * v| ≤ a * |u| + b * |v| := by
      calc |a * u + b * v|
          ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
        _ = a * |u| + b * |v| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have hf_lip : LipschitzWith M f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simp only [f, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hM_nn]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) hM_nn
  have hf_min : minimizerSet f = {0} := by
    ext z
    simp only [mem_minimizerSet_iff, Set.mem_singleton_iff, f]
    constructor
    · intro hz
      have h0 := hz 0
      simp only [abs_zero, mul_zero] at h0
      exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h0 hM)
    · rintro rfl y
      simp only [abs_zero, mul_zero]
      positivity
  have hsub_pos : ∀ {z : ℝ}, 0 < z → Optimization.hilbertSubdiff f z = {(M : ℝ)} := fun {z} hz ↦ by
    refine hilbertSubdiff_eq_singleton_of_hasDerivAt hf_conv ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ (M : ℝ) * t) (M : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (M : ℝ)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
    simp [f, abs_of_pos (Set.mem_Ioi.mp ht)]
  have hsub_neg : ∀ {z : ℝ}, z < 0 → Optimization.hilbertSubdiff f z = {-(M : ℝ)} := fun {z} hz ↦ by
    refine hilbertSubdiff_eq_singleton_of_hasDerivAt hf_conv ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -(M : ℝ) * t) (-(M : ℝ)) z := by
      simpa using (hasDerivAt_id z).const_mul (-(M : ℝ))
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hz] with t ht
    simp [f, abs_of_neg (Set.mem_Iio.mp ht)]
  refine ⟨hf_conv, hf_lip, hf_min, fun x g hx0 htraj ↦ ?_⟩
  have hcycle : ∀ k, x (2 * k) = (3 / 4 : ℝ) * (M : ℝ) * γ ∧
      x (2 * k + 1) = -(1 / 4 : ℝ) * (M : ℝ) * γ := fun k ↦ by
    induction k with
    | zero =>
      have h0 : x 0 = (3 / 4 : ℝ) * (M : ℝ) * γ := hx0
      have ⟨hsub1, hupd1⟩ := isSubgradTraj_iff.mp (htraj 1)
      have hg0 : g 0 = (M : ℝ) := by
        have hmem := hsub1 0 Nat.zero_lt_one
        rw [hsub_pos (by rw [h0]; positivity), Set.mem_singleton_iff] at hmem
        exact hmem
      have h1 : x 1 = -(1 / 4 : ℝ) * (M : ℝ) * γ := by
        rw [hupd1 0 Nat.zero_lt_one, h0, hg0, smul_eq_mul]
        ring
      exact ⟨h0, h1⟩
    | succ k ih =>
      have ⟨hsub_o, hupd_o⟩ := isSubgradTraj_iff.mp (htraj (2 * k + 2))
      have hg_odd : g (2 * k + 1) = -(M : ℝ) := by
        have hmem := hsub_o (2 * k + 1) (by omega)
        rw [hsub_neg (by rw [ih.2]; nlinarith [mul_pos hM hγ]), Set.mem_singleton_iff] at hmem
        exact hmem
      have heven : x (2 * (k + 1)) = (3 / 4 : ℝ) * (M : ℝ) * γ := by
        have hstep := hupd_o (2 * k + 1) (by omega)
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, hstep, ih.2, hg_odd, smul_eq_mul]
        ring
      have ⟨hsub_e, hupd_e⟩ := isSubgradTraj_iff.mp (htraj (2 * (k + 1) + 1))
      have hg_even : g (2 * (k + 1)) = (M : ℝ) := by
        have hmem := hsub_e (2 * (k + 1)) (by omega)
        rw [hsub_pos (by rw [heven]; positivity), Set.mem_singleton_iff] at hmem
        exact hmem
      have hodd : x (2 * (k + 1) + 1) = -(1 / 4 : ℝ) * (M : ℝ) * γ := by
        rw [hupd_e (2 * (k + 1)) (by omega), heven, hg_even, smul_eq_mul]
        ring
      exact ⟨heven, hodd⟩
  have hval_ge : ∀ n, (1 / 4 : ℝ) * (M : ℝ) ^ 2 * γ ≤ f (x n) - f 0 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [f, (hcycle k).1, abs_zero, mul_zero, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (M : ℝ) * γ)]
      nlinarith [mul_pos hM hγ]
    · simp only [f, (hcycle k).2, abs_zero, mul_zero, sub_zero]
      rw [show -(1 / 4 : ℝ) * (M : ℝ) * γ = -((1 / 4 : ℝ) * (M : ℝ) * γ) by ring, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (M : ℝ) * γ)]
      linarith [show (M : ℝ) * ((1 / 4 : ℝ) * (M : ℝ) * γ) = (1 / 4 : ℝ) * (M : ℝ) ^ 2 * γ by ring]
  have hsum_even : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k), x j = (k : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * γ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, (hcycle k).1, (hcycle k).2]
      push_cast
      ring
  have havg_bounds : ∀ n : ℕ,
      (1 / 4 : ℝ) * (M : ℝ) * γ ≤ polyakRuppertAvg x n ∧
        polyakRuppertAvg x n ≤
          (1 / 4 : ℝ) * (M : ℝ) * γ + (1 / (2 * (n + 1 : ℝ))) * ((M : ℝ) * γ) := fun n ↦ by
    rw [polyakRuppertAvg_def, smul_eq_mul]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [Finset.sum_range_succ, hsum_even k, (hcycle k).1]
      have hcast : ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hpos' : 0 < 2 * (k : ℝ) + 1 := by positivity
      have hid :
          (2 * (k : ℝ) + 1)⁻¹ * ((k : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * γ) +
              (3 / 4 : ℝ) * (M : ℝ) * γ) =
            (1 / 4 : ℝ) * (M : ℝ) * γ + (1 / (2 * (2 * (k : ℝ) + 1))) * ((M : ℝ) * γ) := by
        field_simp [hpos'.ne']
        ring
      rw [hid]
      have herr : 0 ≤ (1 / (2 * (2 * (k : ℝ) + 1))) * ((M : ℝ) * γ) := by positivity
      exact ⟨by linarith, le_rfl⟩
    · have hsum_eq : ∑ j ∈ Finset.range (2 * k + 1 + 1), x j =
          ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * γ) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact hsum_even (k + 1)
      rw [hsum_eq]
      have heq : (((2 * k + 1 : ℕ) : ℝ) + 1)⁻¹ *
            (((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * γ)) =
          (1 / 4 : ℝ) * (M : ℝ) * γ := by
        push_cast
        have hden : 2 * (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp [hden]
        ring
      rw [heq]
      have herr : 0 ≤ (1 / (2 * (((2 * k + 1 : ℕ) : ℝ) + 1))) * ((M : ℝ) * γ) := by positivity
      exact ⟨le_rfl, by linarith⟩
  have havg_val : ∀ n, (1 / 4 : ℝ) * (M : ℝ) ^ 2 * γ ≤ f (polyakRuppertAvg x n) - f 0 := fun n ↦ by
    have hlo := (havg_bounds n).1
    have hpos : 0 < polyakRuppertAvg x n := lt_of_lt_of_le (by positivity) hlo
    simp only [f, abs_zero, mul_zero, sub_zero, abs_of_pos hpos]
    nlinarith
  have hnot_tendsto : ¬ Tendsto x atTop (𝓝 0) := by
    intro htend
    have hsub : Tendsto (fun k : ℕ ↦ x (2 * k)) atTop (𝓝 0) :=
      htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hconst : (fun k : ℕ ↦ x (2 * k)) = fun _ ↦ (3 / 4 : ℝ) * (M : ℝ) * γ :=
      funext fun k ↦ (hcycle k).1
    rw [hconst] at hsub
    have heq : (3 / 4 : ℝ) * (M : ℝ) * γ = 0 := tendsto_nhds_unique tendsto_const_nhds hsub
    have hpos : 0 < (3 / 4 : ℝ) * (M : ℝ) * γ := by positivity
    linarith
  have havg_tendsto : Tendsto (polyakRuppertAvg x) atTop (𝓝 ((1 / 4 : ℝ) * (M : ℝ) * γ)) := by
    have hhi_err : Tendsto (fun n : ℕ ↦ (1 / (2 * (n + 1 : ℝ))) * ((M : ℝ) * γ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := h1.const_mul ((M : ℝ) * γ / 2)
      simp only [mul_zero] at h2
      refine h2.congr fun n ↦ ?_
      field_simp
    have hhi : Tendsto
        (fun n : ℕ ↦ (1 / 4 : ℝ) * (M : ℝ) * γ + (1 / (2 * (n + 1 : ℝ))) * ((M : ℝ) * γ))
        atTop (𝓝 ((1 / 4 : ℝ) * (M : ℝ) * γ)) := by
      simpa using tendsto_const_nhds.add hhi_err
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n ↦ (havg_bounds n).1) (fun n ↦ (havg_bounds n).2)
  exact ⟨hcycle, hval_ge, havg_val, hnot_tendsto, havg_tendsto⟩

end TheoremD1

/-! ### Theorem D.2: Non-convergence of exact line-search subgradient descent (Algorithm 7) -/

section TheoremD2

/-- The 4-cycle of iterates in `ℝ³` for Theorem D.2 (`appendix.tex:440`):
`(1, 1, 1) → (1, -1, 1) → (-1, -1, 1) → (-1, 1, 1) → (1, 1, 1)`. -/
noncomputable def elsCyclePt (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  match k % 4 with
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![1, -1, 1]
  | 2 => WithLp.toLp 2 ![-1, -1, 1]
  | _ => WithLp.toLp 2 ![-1, 1, 1]

/-- Definitional unfolding of `elsCyclePt`. -/
theorem elsCyclePt_def (k : ℕ) :
    elsCyclePt k =
      match k % 4 with
      | 0 => WithLp.toLp 2 ![1, 1, 1]
      | 1 => WithLp.toLp 2 ![1, -1, 1]
      | 2 => WithLp.toLp 2 ![-1, -1, 1]
      | _ => WithLp.toLp 2 ![-1, 1, 1] := by
  rfl

/-- Initial point `elsCyclePt 0 = (1, 1, 1)`. -/
@[simp]
theorem elsCyclePt_zero : elsCyclePt 0 = WithLp.toLp 2 ![1, 1, 1] := by
  rfl

/-- Matching subgradient directions of scale `c` along the 4-cycle `elsCyclePt`. -/
noncomputable def elsCycleDir (c : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  match k % 4 with
  | 0 => c • EuclideanSpace.single 1 (1 : ℝ)
  | 1 => c • EuclideanSpace.single 0 (1 : ℝ)
  | 2 => (-c) • EuclideanSpace.single 1 (1 : ℝ)
  | _ => (-c) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `elsCycleDir`. -/
theorem elsCycleDir_def (c : ℝ) (k : ℕ) :
    elsCycleDir c k =
      match k % 4 with
      | 0 => c • EuclideanSpace.single 1 (1 : ℝ)
      | 1 => c • EuclideanSpace.single 0 (1 : ℝ)
      | 2 => (-c) • EuclideanSpace.single 1 (1 : ℝ)
      | _ => (-c) • EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- Every iterate of `elsCyclePt` has third coordinate `1` and all coordinates in `[-1, 1]`. -/
theorem elsCyclePt_coords (k : ℕ) :
    (elsCyclePt k) 2 = 1 ∧ |(elsCyclePt k) 0| ≤ 1 ∧ |(elsCyclePt k) 1| ≤ 1 := by
  rw [elsCyclePt_def]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> simp

/-- Every iterate of `elsCyclePt` has `linfNorm (elsCyclePt k) = 1`. -/
theorem linfNorm_elsCyclePt (k : ℕ) : linfNorm (elsCyclePt k) = 1 := by
  obtain ⟨h2, h0, h1⟩ := elsCyclePt_coords k
  refine le_antisymm ?_ ?_
  · refine (linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
    · simp [h2]
  · calc (1 : ℝ) = |(elsCyclePt k) 2| := by simp [h2]
      _ ≤ linfNorm (elsCyclePt k) := abs_apply_le_linfNorm (elsCyclePt k) 2

/-- Every Polyak–Ruppert average of `elsCyclePt` has `linfNorm = 1`. -/
theorem linfNorm_polyakRuppertAvg_elsCyclePt (n : ℕ) :
    linfNorm (polyakRuppertAvg elsCyclePt n) = 1 := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcoord : ∀ (i : Fin 3),
      (polyakRuppertAvg elsCyclePt n) i =
        ((n + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (n + 1), (elsCyclePt k) i := fun i ↦ by
    rw [polyakRuppertAvg_def, PiLp.smul_apply, smul_eq_mul]
    congr 1
    induction n + 1 with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih]
  have h2 : (polyakRuppertAvg elsCyclePt n) 2 = 1 := by
    rw [hcoord 2]
    have hsum : ∑ k ∈ Finset.range (n + 1), (elsCyclePt k) 2 = (n + 1 : ℝ) := by
      calc ∑ k ∈ Finset.range (n + 1), (elsCyclePt k) 2
          = ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ (elsCyclePt_coords k).1
        _ = (n + 1 : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hn_pos.ne']
  refine le_antisymm ?_ ?_
  · refine (linfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    rw [hcoord i, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hsum_le : |∑ k ∈ Finset.range (n + 1), (elsCyclePt k) i| ≤ (n + 1 : ℝ) := by
      calc |∑ k ∈ Finset.range (n + 1), (elsCyclePt k) i|
          ≤ ∑ k ∈ Finset.range (n + 1), |(elsCyclePt k) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              have hcoords := elsCyclePt_coords k
              fin_cases i
              · exact hcoords.2.1
              · exact hcoords.2.2
              · simp [hcoords.1]
        _ = (n + 1 : ℝ) := by simp
    calc ((n + 1 : ℝ)⁻¹) * |∑ k ∈ Finset.range (n + 1), (elsCyclePt k) i|
        ≤ ((n + 1 : ℝ)⁻¹) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  · calc (1 : ℝ) = |(polyakRuppertAvg elsCyclePt n) 2| := by simp [h2]
      _ ≤ linfNorm (polyakRuppertAvg elsCyclePt n) := abs_apply_le_linfNorm _ 2

/-- Squared Euclidean norm of `elsCyclePt 0`: `‖elsCyclePt 0‖ ^ 2 = 3`. -/
theorem norm_sq_elsCyclePt_zero : ‖elsCyclePt 0‖ ^ 2 = 3 := by
  rw [norm_sq_fin3, elsCyclePt_zero]
  norm_num

/-- Euclidean norm of `elsCyclePt 0`: `‖elsCyclePt 0‖ = √3`. -/
theorem norm_elsCyclePt_zero : ‖elsCyclePt 0‖ = Real.sqrt 3 := by
  calc ‖elsCyclePt 0‖ = Real.sqrt (‖elsCyclePt 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 3 := by rw [norm_sq_elsCyclePt_zero]

/-- One step of size `2 / c` along `elsCycleDir c k` advances `elsCyclePt k` to
`elsCyclePt (k + 1)`. -/
theorem elsCyclePt_step {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    elsCyclePt (k + 1) = elsCyclePt k - (2 / c) • elsCycleDir c k := by
  have hcancel : (2 / c) * c = 2 := div_mul_cancel₀ 2 hc
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    (have hsucc : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega) <;>
    (rw [elsCyclePt_def, elsCyclePt_def, elsCycleDir_def, hsucc, h]; ext i;
      fin_cases i <;> simp [EuclideanSpace.single, hcancel]; norm_num)

/-- Along any line `t ↦ elsCyclePt k - t • elsCycleDir c k`, the third coordinate stays equal to
`1`, so `1 ≤ linfNorm (elsCyclePt k - t • elsCycleDir c k)` for every `t : ℝ`. -/
theorem one_le_linfNorm_elsCycle_line (c : ℝ) (k : ℕ) (t : ℝ) :
    1 ≤ linfNorm (elsCyclePt k - t • elsCycleDir c k) := by
  have h2_pt : (elsCyclePt k) 2 = 1 := (elsCyclePt_coords k).1
  have h2_dir : (elsCycleDir c k) 2 = 0 := by
    rw [elsCycleDir_def]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> rw [h] <;> simp [EuclideanSpace.single]
  have hcoord2 : (elsCyclePt k - t • elsCycleDir c k) 2 = 1 := by
    simp [PiLp.sub_apply, PiLp.smul_apply, h2_pt, h2_dir]
  calc (1 : ℝ) = |(elsCyclePt k - t • elsCycleDir c k) 2| := by simp [hcoord2]
    _ ≤ linfNorm (elsCyclePt k - t • elsCycleDir c k) := abs_apply_le_linfNorm _ 2

/-- **Theorem D.2 (`QG⁺` branch, `thm:gd_els_lower_bound`, `appendix.tex:425-442`)**: on the
convex `L`-`QG⁺` function `linfNormSq L` on `ℝ³`, Algorithm 7 (subgradient method with exact
line-search) admits the 4-cycle trajectory `elsCyclePt` satisfying exact non-convergence
`f(x_n) - f(0) = f(x̄_n) - f(0) = (L / 6) * ‖x_0 - 0‖ ^ 2` for every `n : ℕ`. -/
theorem subgrad_els_lower_bound_qg {L : ℝ} (hL : 0 < L) :
    ConvexOn ℝ Set.univ (linfNormSq (d := 3) L) ∧
      IsQuadUpperBounded L (linfNormSq (d := 3) L) ∧
      minimizerSet (linfNormSq (d := 3) L) = {0} ∧
      ∃ (x g : ℕ → EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ),
        x 0 = elsCyclePt 0 ∧
        (∀ n, IsSubgradELSTraj (linfNormSq L) x g α n) ∧
        (∀ n, linfNormSq L (x n) - linfNormSq (d := 3) L 0 = (L / 6) * ‖x 0 - 0‖ ^ 2) ∧
        (∀ n, linfNormSq L (polyakRuppertAvg x n) - linfNormSq (d := 3) L 0 =
          (L / 6) * ‖x 0 - 0‖ ^ 2) := by
  refine ⟨convexOn_linfNormSq hL.le, isQuadUpperBounded_linfNormSq hL, minimizerSet_linfNormSq hL,
    elsCyclePt, elsCycleDir L, fun _ ↦ 2 / L, rfl, ?_, ?_, ?_⟩
  · intro n
    refine isSubgradELSTraj_iff.mpr ⟨fun k _ ↦ ?_, fun k hk _ ↦ ?_⟩
    · have hnorm : linfNorm (elsCyclePt k) = 1 := linfNorm_elsCyclePt k
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hpt : (elsCyclePt k) 1 = 1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir L k = (L * (elsCyclePt k) 1) • EuclideanSpace.single 1 (1 : ℝ) := by
          rw [elsCycleDir_def, h, hpt]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_linfNormSq_single hL.le (by rw [hpt, hnorm]; norm_num)
      · have hpt : (elsCyclePt k) 0 = 1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir L k = (L * (elsCyclePt k) 0) • EuclideanSpace.single 0 (1 : ℝ) := by
          rw [elsCycleDir_def, h, hpt]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_linfNormSq_single hL.le (by rw [hpt, hnorm]; norm_num)
      · have hpt : (elsCyclePt k) 1 = -1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir L k = (L * (elsCyclePt k) 1) • EuclideanSpace.single 1 (1 : ℝ) := by
          rw [elsCycleDir_def, h, hpt]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_linfNormSq_single hL.le (by rw [hpt, hnorm]; norm_num)
      · have hpt : (elsCyclePt k) 0 = -1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir L k = (L * (elsCyclePt k) 0) • EuclideanSpace.single 0 (1 : ℝ) := by
          rw [elsCycleDir_def, h, hpt]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_linfNormSq_single hL.le (by rw [hpt, hnorm]; norm_num)
    · have hstep : elsCyclePt k = elsCyclePt (k - 1) - (2 / L) • elsCycleDir L (k - 1) := by
        simpa [Nat.sub_add_cancel hk] using elsCyclePt_step hL.ne' (k - 1)
      refine ⟨(Optimization.isExactLineSearchStep_iff _ _).mpr fun t ↦ ?_, hstep⟩
      rw [← hstep, linfNormSq_def, linfNormSq_def, linfNorm_elsCyclePt, one_pow]
      have hge := one_le_linfNorm_elsCycle_line L (k - 1) t
      have hsq : (1 : ℝ) ≤ (linfNorm (elsCyclePt (k - 1) - t • elsCycleDir L (k - 1))) ^ 2 := by
        nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
  · intro n
    rw [linfNormSq_zero, sub_zero, sub_zero, linfNormSq_def, linfNorm_elsCyclePt,
      norm_sq_elsCyclePt_zero]
    ring
  · intro n
    rw [linfNormSq_zero, sub_zero, sub_zero, linfNormSq_def,
      linfNorm_polyakRuppertAvg_elsCyclePt, norm_sq_elsCyclePt_zero]
    ring

/-- **Theorem D.2 (Lipschitz branch, `thm:gd_els_lower_bound`, `appendix.tex:425-442`)**: on the
convex `M`-Lipschitz function `z ↦ M * linfNorm z` on `ℝ³`, Algorithm 7 (subgradient method with
exact line-search) admits the 4-cycle trajectory `elsCyclePt` satisfying exact non-convergence
`f(x_n) - f(0) = f(x̄_n) - f(0) = (M / √3) * ‖x_0 - 0‖` for every `n : ℕ`. -/
theorem subgrad_els_lower_bound_lip {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    let fLip : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (M : ℝ) * linfNorm z
    ConvexOn ℝ Set.univ fLip ∧
      LipschitzWith M fLip ∧
      minimizerSet fLip = {0} ∧
      ∃ (x g : ℕ → EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ),
        x 0 = elsCyclePt 0 ∧
        (∀ n, IsSubgradELSTraj fLip x g α n) ∧
        (∀ n, fLip (x n) - fLip 0 = ((M : ℝ) / Real.sqrt 3) * ‖x 0 - 0‖) ∧
        (∀ n, fLip (polyakRuppertAvg x n) - fLip 0 = ((M : ℝ) / Real.sqrt 3) * ‖x 0 - 0‖) := by
  intro fLip
  have hconv : ConvexOn ℝ Set.univ fLip := by
    simpa [fLip, smul_eq_mul] using convexOn_linfNorm.smul hM.le
  have hlip : LipschitzWith M fLip := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have h1 := lipschitzWith_one_linfNorm.dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    simp only [fLip, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hM.le]
    exact mul_le_mul_of_nonneg_left h1 hM.le
  have hmin : minimizerSet fLip = {0} := by
    rw [minimizerSet_const_mul hM]
    ext z
    simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have h0 := hz 0
      rw [linfNorm_zero] at h0
      exact linfNorm_eq_zero_iff.mp (le_antisymm h0 (linfNorm_nonneg z))
    · rintro rfl y
      rw [linfNorm_zero]
      exact linfNorm_nonneg y
  refine ⟨hconv, hlip, hmin, elsCyclePt, elsCycleDir (M : ℝ), fun _ ↦ 2 / (M : ℝ), rfl, ?_, ?_, ?_⟩
  · intro n
    refine isSubgradELSTraj_iff.mpr ⟨fun k _ ↦ ?_, fun k hk _ ↦ ?_⟩
    · have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hpt : (elsCyclePt k) 1 = 1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir (M : ℝ) k = ((M : ℝ) * 1) • EuclideanSpace.single 1 (1 : ℝ) := by
          rw [elsCycleDir_def, h]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_mul_linfNorm_single hM.le (by norm_num)
          (by rw [hpt, linfNorm_elsCyclePt]; norm_num)
      · have hpt : (elsCyclePt k) 0 = 1 := by rw [elsCyclePt_def, h]; simp
        have hdir : elsCycleDir (M : ℝ) k = ((M : ℝ) * 1) • EuclideanSpace.single 0 (1 : ℝ) := by
          rw [elsCycleDir_def, h]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_mul_linfNorm_single hM.le (by norm_num)
          (by rw [hpt, linfNorm_elsCyclePt]; norm_num)
      · have hpt : (elsCyclePt k) 1 = -1 := by rw [elsCyclePt_def, h]; simp
        have hdir :
            elsCycleDir (M : ℝ) k = ((M : ℝ) * (-1)) • EuclideanSpace.single 1 (1 : ℝ) := by
          rw [elsCycleDir_def, h]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_mul_linfNorm_single hM.le (by norm_num)
          (by rw [hpt, linfNorm_elsCyclePt]; norm_num)
      · have hpt : (elsCyclePt k) 0 = -1 := by rw [elsCyclePt_def, h]; simp
        have hdir :
            elsCycleDir (M : ℝ) k = ((M : ℝ) * (-1)) • EuclideanSpace.single 0 (1 : ℝ) := by
          rw [elsCycleDir_def, h]; simp
        rw [hdir]
        exact mem_hilbertSubdiff_mul_linfNorm_single hM.le (by norm_num)
          (by rw [hpt, linfNorm_elsCyclePt]; norm_num)
    · have hstep :
          elsCyclePt k = elsCyclePt (k - 1) - (2 / (M : ℝ)) • elsCycleDir (M : ℝ) (k - 1) := by
        simpa [Nat.sub_add_cancel hk] using elsCyclePt_step hM.ne' (k - 1)
      refine ⟨(Optimization.isExactLineSearchStep_iff _ _).mpr fun t ↦ ?_, hstep⟩
      dsimp only [fLip]
      rw [← hstep, linfNorm_elsCyclePt]
      exact mul_le_mul_of_nonneg_left (one_le_linfNorm_elsCycle_line (M : ℝ) (k - 1) t) hM.le
  · intro n
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [fLip, linfNorm_zero, mul_zero, sub_zero, linfNorm_elsCyclePt, mul_one,
      norm_elsCyclePt_zero]
    exact (div_mul_cancel₀ (M : ℝ) hsqrt3_ne).symm
  · intro n
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [fLip, linfNorm_zero, mul_zero, sub_zero, linfNorm_polyakRuppertAvg_elsCyclePt,
      mul_one, norm_elsCyclePt_zero]
    exact (div_mul_cancel₀ (M : ℝ) hsqrt3_ne).symm

/-- Combined non-convergence lower bound (`thm:gd_els_lower_bound`, `appendix.tex:425-442`):
for any `0 < L`, there exist an `L`-`QG⁺` convex function `fQG` and an `(L / 2)`-Lipschitz convex
function `fLip` on `ℝ³` (each with unique minimizer `0`) together with non-degenerate (`0 < ‖x 0‖`)
exact line-search subgradient trajectories satisfying `f(x_n) - f(0) ≥ (L / 6) * ‖x_0 - 0‖ ^ 2`
and `f(x̄_n) - f(0) ≥ (L / 6) * ‖x_0 - 0‖ ^ 2` for every `n : ℕ`. -/
theorem subgrad_els_lower_bound {L : ℝ} (hL : 0 < L) :
    ∃ (fQG fLip : EuclideanSpace ℝ (Fin 3) → ℝ) (M : ℝ≥0),
      ConvexOn ℝ Set.univ fQG ∧ IsQuadUpperBounded L fQG ∧ minimizerSet fQG = {0} ∧
      ConvexOn ℝ Set.univ fLip ∧ LipschitzWith M fLip ∧ minimizerSet fLip = {0} ∧
      (∃ (x g : ℕ → EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ),
        0 < ‖x 0‖ ∧ (∀ n, IsSubgradELSTraj fQG x g α n) ∧
        (∀ n, (L / 6) * ‖x 0 - 0‖ ^ 2 ≤ fQG (x n) - fQG 0) ∧
        (∀ n, (L / 6) * ‖x 0 - 0‖ ^ 2 ≤ fQG (polyakRuppertAvg x n) - fQG 0)) ∧
      (∃ (x g : ℕ → EuclideanSpace ℝ (Fin 3)) (α : ℕ → ℝ),
        0 < ‖x 0‖ ∧ (∀ n, IsSubgradELSTraj fLip x g α n) ∧
        (∀ n, (L / 6) * ‖x 0 - 0‖ ^ 2 ≤ fLip (x n) - fLip 0) ∧
        (∀ n, (L / 6) * ‖x 0 - 0‖ ^ 2 ≤ fLip (polyakRuppertAvg x n) - fLip 0)) := by
  let M : ℝ≥0 := ⟨L / 2, by positivity⟩
  have hM_pos : 0 < (M : ℝ) := by change 0 < L / 2; positivity
  obtain ⟨hcQ, hqgQ, hminQ, xQ, gQ, αQ, hx0Q, htrajQ, hvalQ, havgQ⟩ := subgrad_els_lower_bound_qg hL
  obtain ⟨hcL, hlipL, hminL, xL, gL, αL, hx0L, htrajL, hvalL, havgL⟩ :=
    subgrad_els_lower_bound_lip hM_pos
  have hx0Q_pos : 0 < ‖xQ 0‖ := by rw [hx0Q, norm_elsCyclePt_zero]; positivity
  have hx0L_pos : 0 < ‖xL 0‖ := by rw [hx0L, norm_elsCyclePt_zero]; positivity
  have hcoeff : ((M : ℝ) / Real.sqrt 3) * ‖xL 0 - 0‖ = (L / 6) * ‖xL 0 - 0‖ ^ 2 := by
    rw [sub_zero, hx0L, norm_elsCyclePt_zero, Real.sq_sqrt (by norm_num)]
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    change (L / 2 / Real.sqrt 3) * Real.sqrt 3 = (L / 6) * 3
    rw [div_mul_cancel₀ _ hsqrt3_ne]
    ring
  refine ⟨linfNormSq L, fun z ↦ (M : ℝ) * linfNorm z, M, hcQ, hqgQ, hminQ, hcL, hlipL, hminL,
    ⟨xQ, gQ, αQ, hx0Q_pos, htrajQ, fun n ↦ (hvalQ n).ge, fun n ↦ (havgQ n).ge⟩,
    ⟨xL, gL, αL, hx0L_pos, htrajL, fun n ↦ by rw [hvalL n, hcoeff],
      fun n ↦ by rw [havgL n, hcoeff]⟩⟩

end TheoremD2

end Papers.arxiv_2205_15033
