module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Yuning Jiang, Maryam
   Kamgarpour, Giancarlo Ferrari-Trecate, "Safe Zeroth-Order Convex Optimization Using Quadratic
   Local Approximations", arXiv:2211.02645, https://arxiv.org/abs/2211.02645. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02645.Optimality

import Mathlib.Analysis.Calculus.MeanValue

/-!
# End-to-End Planar QCQP Benchmark Convergence & Safety Witness (`arXiv:2211.02645`, Subsection V-A)

This module instantiates the full SZO-QQ algorithm (`szoSeq`, `szoStoppingIter`, `szoOutput`) on the
nonlinear convex quadratically constrained quadratic program (QCQP) benchmark from Subsection V-A of
Guo, Jiang, Kamgarpour, and Ferrari-Trecate (`arXiv:2211.02645`):
$$
\begin{aligned}
  \min_{x \in \mathbb{R}^2} &\quad f_0(x) = 0.1 (x^{(1)})^2 + x^{(2)} \\
  \text{s.t.} &\quad f_1(x) = -x^{(1)} \le 0,\quad f_2(x) = x^{(2)} - 1 \le 0,\quad
    f_3(x) = (x^{(1)})^2 - x^{(2)} \le 0,
\end{aligned}
$$
initialized at the strictly feasible point $x_0 = [0.9, 0.9]^\top$ with the paper's parameters
$L_i = 5$, $M_i = 3$ ($i = 1, 2, 3$), and $\mu = 0.001$.

To satisfy global Lipschitz bounds on all of $\mathbb{R}^2$ (`HasSmoothnessBounds`) while
preserving the exact objective and constraints everywhere on the feasible set $\Omega$ (where
$|x^{(1)}| \le 1 < 2$), $(x^{(1)})^2$ is extended beyond $|t| \le 2$ by its $C^1$-smooth convex
Huber quadratic tail $h(t) = 4|t| - 4$. All convergence, safety, global optimality, objective
convergence, and finite-time termination theorems of the paper apply simultaneously to this
nonlinear convex instance.
-/

open Filter Topology Metric Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2211_02645

@[expose] public section

section PlanarBenchmark

/-- $C^1$-smooth convex Huber quadratic extension of $t \mapsto t^2$ with linear slope $\pm 4$
outside $[-2, 2]$. -/
noncomputable def smoothHuberSq (t : ℝ) : ℝ :=
  if t < -2 then -4 * t - 4 else if t ≤ 2 then t ^ 2 else 4 * t - 4

/-- Derivative of `smoothHuberSq`: $t \mapsto \max(-4, \min(4, 2t))$. -/
noncomputable def smoothHuberDeriv (t : ℝ) : ℝ :=
  if t < -2 then -4 else if t ≤ 2 then 2 * t else 4

private lemma smoothHuberSq_eq_sq {t : ℝ} (ht : |t| ≤ 2) : smoothHuberSq t = t ^ 2 := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  simp [smoothHuberSq, not_lt.mpr ht1, ht2]

private lemma smoothHuberSq_gt_four {t : ℝ} (ht : 2 < |t|) : 4 < smoothHuberSq t := by
  rcases lt_or_ge t 0 with hneg | hnonneg
  · have ht1 : t < -2 := by rw [abs_of_neg hneg] at ht; linarith
    simp [smoothHuberSq, ht1]; linarith
  · have ht2 : 2 < t := by rw [abs_of_nonneg hnonneg] at ht; exact ht
    simp [smoothHuberSq, show ¬ t < -2 by linarith, show ¬ t ≤ 2 by linarith]; linarith

private lemma hasDerivAt_smoothHuberSq (t : ℝ) :
    HasDerivAt smoothHuberSq (smoothHuberDeriv t) t := by
  rcases lt_trichotomy t (-2) with ht_lt | rfl | ht_gt
  · have hev : smoothHuberSq =ᶠ[𝓝 t] fun s : ℝ ↦ -4 * s - 4 := by
      filter_upwards [Iio_mem_nhds ht_lt] with s hs
      simp [smoothHuberSq, Set.mem_Iio.mp hs]
    have hd : HasDerivAt (fun s : ℝ ↦ -4 * s - 4) (-4) t := by
      simpa using ((hasDerivAt_id t).const_mul (-4 : ℝ)).sub_const (4 : ℝ)
    simpa [smoothHuberDeriv, ht_lt] using hd.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt smoothHuberSq (smoothHuberDeriv (-2)) (Set.Iic (-2)) (-2) := by
      have hev : smoothHuberSq =ᶠ[𝓝[≤] (-2 : ℝ)] fun s : ℝ ↦ -4 * s - 4 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        by_cases hlt : s < -2
        · simp [smoothHuberSq, hlt]
        · have heq : s = -2 := le_antisymm hs (not_lt.mp hlt)
          subst heq; norm_num [smoothHuberSq]
      have hd : HasDerivWithinAt (fun s : ℝ ↦ -4 * s - 4) (-4) (Set.Iic (-2)) (-2) := by
        simpa using
          (((hasDerivAt_id (-2 : ℝ)).const_mul (-4 : ℝ)).sub_const (4 : ℝ)).hasDerivWithinAt
      convert hd.congr_of_eventuallyEq hev (by norm_num [smoothHuberSq]) using 1
      norm_num [smoothHuberDeriv]
    have hright : HasDerivWithinAt smoothHuberSq (smoothHuberDeriv (-2)) (Set.Ici (-2)) (-2) := by
      have hev : smoothHuberSq =ᶠ[𝓝[≥] (-2 : ℝ)] fun s : ℝ ↦ s ^ 2 := by
        filter_upwards [Icc_mem_nhdsGE (by norm_num : (-2 : ℝ) < 2)] with s hs
        simp [smoothHuberSq, not_lt.mpr hs.1, hs.2]
      have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (-4) (Set.Ici (-2)) (-2) := by
        have hmul : HasDerivAt (fun s : ℝ ↦ s * s) (1 * (-2 : ℝ) + (-2 : ℝ) * 1) (-2) :=
          (hasDerivAt_id (-2 : ℝ)).mul (hasDerivAt_id (-2 : ℝ))
        have hsq : (fun s : ℝ ↦ s ^ 2) = (fun s : ℝ ↦ s * s) := funext sq
        rw [hsq]
        convert hmul.hasDerivWithinAt using 1
        norm_num
      convert hd.congr_of_eventuallyEq hev (by norm_num [smoothHuberSq]) using 1
      norm_num [smoothHuberDeriv]
    simpa using hleft.union hright
  · rcases lt_trichotomy t 2 with ht2_lt | rfl | ht2_gt
    · have hev : smoothHuberSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
        filter_upwards [Ioo_mem_nhds ht_gt ht2_lt] with s hs
        simp [smoothHuberSq, not_lt.mpr hs.1.le, hs.2.le]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        have hmul : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        have hsq : (fun s : ℝ ↦ s ^ 2) = (fun s : ℝ ↦ s * s) := funext sq
        rw [hsq]
        convert hmul using 1
        ring
      simpa [smoothHuberDeriv, not_lt.mpr ht_gt.le, ht2_lt.le] using
        hd.congr_of_eventuallyEq hev
    · have hval : smoothHuberDeriv 2 = 4 := by norm_num [smoothHuberDeriv]
      have hleft : HasDerivWithinAt smoothHuberSq 4 (Set.Iic 2) 2 := by
        have hev : smoothHuberSq =ᶠ[𝓝[≤] (2 : ℝ)] fun s : ℝ ↦ s ^ 2 := by
          filter_upwards [Icc_mem_nhdsLE (by norm_num : (-2 : ℝ) < 2)] with s hs
          simp [smoothHuberSq, not_lt.mpr hs.1, hs.2]
        have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) 4 (Set.Iic 2) 2 := by
          have hmul : HasDerivAt (fun s : ℝ ↦ s * s) (1 * (2 : ℝ) + (2 : ℝ) * 1) 2 :=
            (hasDerivAt_id (2 : ℝ)).mul (hasDerivAt_id (2 : ℝ))
          have hsq : (fun s : ℝ ↦ s ^ 2) = (fun s : ℝ ↦ s * s) := funext sq
          rw [hsq]
          convert hmul.hasDerivWithinAt using 1
          norm_num
        exact hd.congr_of_eventuallyEq hev (by norm_num [smoothHuberSq])
      have hright : HasDerivWithinAt smoothHuberSq 4 (Set.Ici 2) 2 := by
        have hev : smoothHuberSq =ᶠ[𝓝[≥] (2 : ℝ)] fun s : ℝ ↦ 4 * s - 4 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hle : s ≤ 2
          · have heq : s = 2 := le_antisymm hle hs
            subst heq; norm_num [smoothHuberSq]
          · simp [smoothHuberSq, show ¬ s < -2 by linarith, hle]
        have hd : HasDerivWithinAt (fun s : ℝ ↦ 4 * s - 4) 4 (Set.Ici 2) 2 := by
          simpa using
            (((hasDerivAt_id (2 : ℝ)).const_mul (4 : ℝ)).sub_const (4 : ℝ)).hasDerivWithinAt
        exact hd.congr_of_eventuallyEq hev (by norm_num [smoothHuberSq])
      rw [hval]
      simpa using hleft.union hright
    · have hev : smoothHuberSq =ᶠ[𝓝 t] fun s : ℝ ↦ 4 * s - 4 := by
        filter_upwards [Ioi_mem_nhds ht2_gt] with s hs
        have hgt2 := Set.mem_Ioi.mp hs
        simp [smoothHuberSq, show ¬ s < -2 by linarith, show ¬ s ≤ 2 by linarith]
      have hd : HasDerivAt (fun s : ℝ ↦ 4 * s - 4) 4 t := by
        simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (4 : ℝ)
      simpa [smoothHuberDeriv, show ¬ t < -2 by linarith, show ¬ t ≤ 2 by linarith] using
        hd.congr_of_eventuallyEq hev

private lemma abs_smoothHuberDeriv_le (t : ℝ) : |smoothHuberDeriv t| ≤ 4 := by
  dsimp only [smoothHuberDeriv]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_smoothHuberSq_sub_le (t₁ t₂ : ℝ) :
    |smoothHuberSq t₁ - smoothHuberSq t₂| ≤ 4 * |t₁ - t₂| := by
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_smoothHuberSq x).hasDerivWithinAt)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_smoothHuberDeriv_le x)
      convex_univ trivial trivial

private lemma abs_smoothHuberDeriv_sub_le (t₁ t₂ : ℝ) :
    |smoothHuberDeriv t₁ - smoothHuberDeriv t₂| ≤ 2 * |t₁ - t₂| := by
  dsimp only [smoothHuberDeriv]
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma smoothHuberSq_tangent_le (t₁ t₂ : ℝ) :
    smoothHuberSq t₁ + smoothHuberDeriv t₁ * (t₂ - t₁) ≤ smoothHuberSq t₂ := by
  dsimp only [smoothHuberSq, smoothHuberDeriv]
  split_ifs <;> nlinarith [sq_nonneg (t₂ - t₁), sq_nonneg (t₁ + 2), sq_nonneg (t₁ - 2),
    sq_nonneg (t₂ + 2), sq_nonneg (t₂ - 2)]

private lemma contDiff_one_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F}
    (hd : ∀ x, HasFDerivAt f (f' x) x) (hc : Continuous f') : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = f' from funext fun x ↦ (hd x).fderiv]
  exact hc

private lemma convexOn_of_tangent_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (htan : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have h1 := mul_le_mul_of_nonneg_left (htan z x) ha
  have h2 := mul_le_mul_of_nonneg_left (htan z y) hb
  have hxz : x - z = b • (x - y) := by
    have ha1 : 1 - a = b := by linarith
    dsimp only [z]
    rw [← ha1]
    module
  have hyz : y - z = -(a • (x - y)) := by
    have hb1 : 1 - b = a := by linarith
    dsimp only [z]
    rw [← hb1]
    module
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [hxz, hyz, smul_neg, smul_smul, smul_smul, mul_comm a b, add_neg_cancel]
  have hlin : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    calc
      a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫
        = ⟪g z, a • (x - z) + b • (y - z)⟫ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

private lemma gradient_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {w x : E}
    (hfd : HasFDerivAt f (innerSL ℝ w) x) : gradient f x = w := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext y
  rw [hfd.hasGradientAt.gradient]
  simp

/-- Globally smooth convex objective $f_0(x) = 0.1 h(x_0) + x_1$ coinciding with `szoQcqpObj` on
the feasible set $\Omega$. -/
noncomputable def szoRegQcqpObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 10 * smoothHuberSq (x 0) + x 1

/-- Globally smooth convex constraint triple coinciding with `szoQcqpConstraint` on $\Omega$. -/
noncomputable def szoRegQcqpConstraint : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ -x 0, fun x ↦ x 1 - 1, fun x ↦ smoothHuberSq (x 0) - x 1]

/-- The regularized QCQP constraints define the exact same feasible set $\Omega$ as
`szoQcqpConstraint`. -/
theorem szoFeasibleSet_szoRegQcqpConstraint_eq :
    szoFeasibleSet szoRegQcqpConstraint = szoFeasibleSet szoQcqpConstraint := by
  ext x
  simp only [mem_szoFeasibleSet_iff]
  constructor
  · intro h i
    have h1 : x 1 - 1 ≤ 0 := by simpa [szoRegQcqpConstraint] using h 1
    have h2 : smoothHuberSq (x 0) - x 1 ≤ 0 := by simpa [szoRegQcqpConstraint] using h 2
    have hx0 : |x 0| ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h4 := smoothHuberSq_gt_four hgt
      linarith
    match i with
    | 0 => simpa [szoRegQcqpConstraint] using h 0
    | 1 => simpa [szoRegQcqpConstraint] using h 1
    | 2 =>
      have h2' : smoothHuberSq (x 0) - x 1 ≤ 0 := h 2
      change (x 0) ^ 2 - x 1 ≤ 0
      linarith [smoothHuberSq_eq_sq hx0]
  · intro h i
    have h1 : x 1 - 1 ≤ 0 := by simpa using h 1
    have h2 : (x 0) ^ 2 - x 1 ≤ 0 := by simpa using h 2
    have hx0 : |x 0| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0)]
    match i with
    | 0 => simpa [szoRegQcqpConstraint] using h 0
    | 1 => simpa [szoRegQcqpConstraint] using h 1
    | 2 =>
      have h2' : (x 0) ^ 2 - x 1 ≤ 0 := h 2
      change smoothHuberSq (x 0) - x 1 ≤ 0
      linarith [smoothHuberSq_eq_sq hx0]

/-- On the feasible set $\Omega$, `szoRegQcqpObj` agrees identically with `szoQcqpObj`. -/
theorem szoRegQcqpObj_eq_on_feasibleSet {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) :
    szoRegQcqpObj x = szoQcqpObj x := by
  have hx1 : x 1 - 1 ≤ 0 := hx 1
  have hx2 : (x 0) ^ 2 - x 1 ≤ 0 := hx 2
  have hx0 : |x 0| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0)]
  simp only [szoRegQcqpObj, szoQcqpObj_def, smoothHuberSq_eq_sq hx0]
  ring

private noncomputable def coordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single j (1 : ℝ))

private lemma coordCLM_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM j x = x j := by
  fin_cases j <;> simp [coordCLM, PiLp.inner_apply]

private lemma hasFDerivAt_coord (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) (coordCLM j) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) = coordCLM j :=
    (funext (coordCLM_apply j)).symm
  rw [heq]; exact (coordCLM j).hasFDerivAt

private lemma coord_abs_sub_le_norm (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |x₁ j - x₂ j| ≤ ‖x₁ - x₂‖ := by
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs] using
    PiLp.norm_apply_le (x₁ - x₂) j

private lemma norm_two_vec_le (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma hasFDerivAt_szoRegQcqpObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt szoRegQcqpObj
      (innerSL ℝ (WithLp.toLp 2 ![1 / 10 * smoothHuberDeriv (x 0), 1])) x := by
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 / 10 * smoothHuberSq (z 0))
      ((1 / 10 : ℝ) • (smoothHuberDeriv (x 0) • coordCLM 0)) x :=
    ((hasDerivAt_smoothHuberSq (x 0)).comp_hasFDerivAt x
      (hasFDerivAt_coord 0 x)).const_mul (1 / 10 : ℝ)
  have hd1 := hasFDerivAt_coord 1 x
  have hsum := hd0.add hd1
  have hclm : ((1 / 10 : ℝ) • (smoothHuberDeriv (x 0) • coordCLM 0)) + coordCLM 1 =
      innerSL ℝ (WithLp.toLp 2 ![1 / 10 * smoothHuberDeriv (x 0), 1]) := by
    ext v
    simp [coordCLM_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_assoc, mul_comm]
  rwa [hclm] at hsum

private lemma hasFDerivAt_szoRegQcqpConstraint2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0) - z 1)
      (innerSL ℝ (WithLp.toLp 2 ![smoothHuberDeriv (x 0), -1])) x := by
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0))
      ((smoothHuberDeriv (x 0)) • coordCLM 0) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_smoothHuberSq (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
  have hd1 := hasFDerivAt_coord 1 x
  have hsub := hd0.sub hd1
  have hclm : (smoothHuberDeriv (x 0)) • coordCLM 0 - coordCLM 1 =
      innerSL ℝ (WithLp.toLp 2 ![smoothHuberDeriv (x 0), -1]) := by
    ext v
    simp [coordCLM_apply, PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]
  rwa [hclm] at hsub

private lemma continuous_innerSL_two_vec
    {a b : EuclideanSpace ℝ (Fin 2) → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      innerSL ℝ (WithLp.toLp 2 ![a x, b x])) := by
  have hiso : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ innerSL ℝ w) :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap.continuous
  have hpair : Continuous
      (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
    (LipschitzWith.of_dist_le' (K := 2) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![u.1, u.2] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![v.1, v.2]‖ ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Prod.norm_def]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_sub,
          Prod.snd_sub, Real.norm_eq_abs]
        have h1 : |u.1 - v.1| ≤ max |u.1 - v.1| |u.2 - v.2| := le_max_left _ _
        have h2 : |u.2 - v.2| ≤ max |u.1 - v.1| |u.2 - v.2| := le_max_right _ _
        nlinarith [sq_abs (u.1 - v.1), sq_abs (u.2 - v.2), abs_nonneg (u.1 - v.1),
          abs_nonneg (u.2 - v.2)]
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![u.1, u.2] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![v.1, v.2]), norm_nonneg (u - v)]).continuous
  exact hiso.comp (hpair.comp (ha.prodMk hb))

private lemma continuous_smoothHuberDeriv_coord0 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberDeriv (x 0)) := by
  have hd : Continuous smoothHuberDeriv :=
    (LipschitzWith.of_dist_le' (K := 2) fun t₁ t₂ ↦ by
      simpa [Real.dist_eq] using abs_smoothHuberDeriv_sub_le t₁ t₂).continuous
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = coordCLM 0 :=
      (funext (coordCLM_apply 0)).symm
    rw [heq]; exact (coordCLM 0).continuous
  exact hd.comp hc0

/-- Global convexity and smoothness bounds `HasSmoothnessBounds` on $\mathbb{R}^2$ for the planar
QCQP benchmark with tight gradient smoothness constant $2 \le 3 = M_i$ ($i = 1, 2, 3$). -/
theorem planar_qcqp_convex_and_smooth :
    ConvexOn ℝ Set.univ szoRegQcqpObj ∧
      (∀ i, ConvexOn ℝ Set.univ (szoRegQcqpConstraint i)) ∧
      HasSmoothnessBounds szoRegQcqpObj szoRegQcqpConstraint 2 (fun _ ↦ 5) 1 (fun _ ↦ 2) := by
  have hgrad0 : ∀ x, gradient szoRegQcqpObj x =
      WithLp.toLp 2 ![1 / 10 * smoothHuberDeriv (x 0), 1] :=
    fun x ↦ gradient_of_hasFDerivAt_innerSL (hasFDerivAt_szoRegQcqpObj x)
  have hgrad_c2 : ∀ x, gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0) - z 1) x =
      WithLp.toLp 2 ![smoothHuberDeriv (x 0), -1] :=
    fun x ↦ gradient_of_hasFDerivAt_innerSL (hasFDerivAt_szoRegQcqpConstraint2 x)
  have hconv0 : ConvexOn ℝ Set.univ szoRegQcqpObj := by
    refine convexOn_of_tangent_le (g := fun x ↦ gradient szoRegQcqpObj x) fun x y ↦ ?_
    rw [hgrad0]
    have htan := smoothHuberSq_tangent_le (x 0) (y 0)
    simp only [szoRegQcqpObj, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    linarith
  have hconv_c : ∀ i, ConvexOn ℝ Set.univ (szoRegQcqpConstraint i) := by
    intro i
    match i with
    | 0 =>
      refine convexOn_of_tangent_le (g := fun _ ↦ WithLp.toLp 2 ![-1, 0]) fun x y ↦ ?_
      simp [szoRegQcqpConstraint, PiLp.inner_apply, Fin.sum_univ_two]
    | 1 =>
      refine convexOn_of_tangent_le (g := fun _ ↦ WithLp.toLp 2 ![0, 1]) fun x y ↦ ?_
      simp [szoRegQcqpConstraint, PiLp.inner_apply, Fin.sum_univ_two]
    | 2 =>
      refine convexOn_of_tangent_le
        (g := fun x ↦ gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0) - z 1) x)
        fun x y ↦ ?_
      rw [hgrad_c2]
      change smoothHuberSq (x 0) - x 1 +
          ⟪WithLp.toLp 2 ![smoothHuberDeriv (x 0), -1], y - x⟫ ≤
        smoothHuberSq (y 0) - y 1
      have htan := smoothHuberSq_tangent_le (x 0) (y 0)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      linarith
  have hcd0 : ContDiff ℝ 1 szoRegQcqpObj :=
    contDiff_one_of_hasFDerivAt hasFDerivAt_szoRegQcqpObj
      (continuous_innerSL_two_vec (continuous_const.mul continuous_smoothHuberDeriv_coord0)
        continuous_const)
  have hlip0 : ∀ x₁ x₂, |szoRegQcqpObj x₁ - szoRegQcqpObj x₂| ≤ 2 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have h0 := abs_smoothHuberSq_sub_le (x₁ 0) (x₂ 0)
    have hc0 := coord_abs_sub_le_norm x₁ x₂ 0
    have hc1 := coord_abs_sub_le_norm x₁ x₂ 1
    have hsplit : szoRegQcqpObj x₁ - szoRegQcqpObj x₂ =
        1 / 10 * (smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0)) + (x₁ 1 - x₂ 1) := by
      dsimp only [szoRegQcqpObj]; ring
    rw [hsplit]
    calc
      |1 / 10 * (smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0)) + (x₁ 1 - x₂ 1)|
        ≤ |1 / 10 * (smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0))| + |x₁ 1 - x₂ 1| :=
          abs_add_le _ _
      _ = 1 / 10 * |smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0)| + |x₁ 1 - x₂ 1| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      _ ≤ 1 / 10 * (4 * |x₁ 0 - x₂ 0|) + |x₁ 1 - x₂ 1| := by linarith
      _ ≤ 2 * ‖x₁ - x₂‖ := by linarith [norm_nonneg (x₁ - x₂)]
  have hsm0 : ∀ x₁ x₂, ‖gradient szoRegQcqpObj x₁ - gradient szoRegQcqpObj x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    rw [hgrad0, hgrad0]
    have h1 := norm_two_vec_le
      (WithLp.toLp 2 ![1 / 10 * smoothHuberDeriv (x₁ 0), 1] -
        WithLp.toLp 2 ![1 / 10 * smoothHuberDeriv (x₂ 0), 1])
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, abs_zero, add_zero] at h1
    have hd := abs_smoothHuberDeriv_sub_le (x₁ 0) (x₂ 0)
    have hc0 := coord_abs_sub_le_norm x₁ x₂ 0
    have habs : |1 / 10 * smoothHuberDeriv (x₁ 0) - 1 / 10 * smoothHuberDeriv (x₂ 0)| =
        1 / 10 * |smoothHuberDeriv (x₁ 0) - smoothHuberDeriv (x₂ 0)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have h2 : 1 / 10 * |smoothHuberDeriv (x₁ 0) - smoothHuberDeriv (x₂ 0)| ≤
        1 / 10 * (2 * |x₁ 0 - x₂ 0|) := by linarith
    linarith [norm_nonneg (x₁ - x₂)]
  refine ⟨hconv0, hconv_c, hcd0, hlip0, hsm0, fun i ↦ ?_⟩
  match i with
  | 0 =>
    have hfd : ∀ x, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0)
        (innerSL ℝ (WithLp.toLp 2 ![-1, 0])) x := fun x ↦ by
      convert (hasFDerivAt_coord 0 x).neg using 1
      ext v; simp [coordCLM_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have hg : ∀ x, gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0) x =
        WithLp.toLp 2 ![-1, 0] :=
      fun x ↦ gradient_of_hasFDerivAt_innerSL (hfd x)
    refine ⟨contDiff_one_of_hasFDerivAt hfd continuous_const, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · simp only [szoRegQcqpConstraint, Matrix.cons_val_zero, neg_sub_neg, abs_sub_comm]
      linarith [coord_abs_sub_le_norm x₁ x₂ 0, norm_nonneg (x₁ - x₂)]
    · simp only [szoRegQcqpConstraint, Matrix.cons_val_zero, hg, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
  | 1 =>
    have hfd : ∀ x, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1)
        (innerSL ℝ (WithLp.toLp 2 ![0, 1])) x := fun x ↦ by
      convert (hasFDerivAt_coord 1 x).sub_const (1 : ℝ) using 1
      ext v; simp [coordCLM_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have hg : ∀ x, gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1) x =
        WithLp.toLp 2 ![0, 1] :=
      fun x ↦ gradient_of_hasFDerivAt_innerSL (hfd x)
    refine ⟨contDiff_one_of_hasFDerivAt hfd continuous_const, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · change |(x₁ 1 - 1) - (x₂ 1 - 1)| ≤ 5 * ‖x₁ - x₂‖
      have hdiff : (x₁ 1 - 1) - (x₂ 1 - 1) = x₁ 1 - x₂ 1 := by ring
      rw [hdiff]
      linarith [coord_abs_sub_le_norm x₁ x₂ 1, norm_nonneg (x₁ - x₂)]
    · change ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1) x₁ -
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - 1) x₂‖ ≤ 2 * ‖x₁ - x₂‖
      rw [hg, hg, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
  | 2 =>
    refine ⟨contDiff_one_of_hasFDerivAt hasFDerivAt_szoRegQcqpConstraint2
      (continuous_innerSL_two_vec continuous_smoothHuberDeriv_coord0 continuous_const),
      fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · change |(smoothHuberSq (x₁ 0) - x₁ 1) - (smoothHuberSq (x₂ 0) - x₂ 1)| ≤ 5 * ‖x₁ - x₂‖
      have h0 := abs_smoothHuberSq_sub_le (x₁ 0) (x₂ 0)
      have hc0 := coord_abs_sub_le_norm x₁ x₂ 0
      have hc1 := coord_abs_sub_le_norm x₁ x₂ 1
      have hsplit : (smoothHuberSq (x₁ 0) - x₁ 1) - (smoothHuberSq (x₂ 0) - x₂ 1) =
          (smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0)) - (x₁ 1 - x₂ 1) := by ring
      rw [hsplit]
      linarith [abs_sub (smoothHuberSq (x₁ 0) - smoothHuberSq (x₂ 0)) (x₁ 1 - x₂ 1),
        norm_nonneg (x₁ - x₂)]
    · change ‖gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0) - z 1) x₁ -
        gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothHuberSq (z 0) - z 1) x₂‖ ≤
        2 * ‖x₁ - x₂‖
      rw [hgrad_c2, hgrad_c2]
      have h1 := norm_two_vec_le
        (WithLp.toLp 2 ![smoothHuberDeriv (x₁ 0), -1] -
          WithLp.toLp 2 ![smoothHuberDeriv (x₂ 0), -1])
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, abs_zero, add_zero] at h1
      have hd := abs_smoothHuberDeriv_sub_le (x₁ 0) (x₂ 0)
      have hc0 := coord_abs_sub_le_norm x₁ x₂ 0
      linarith [norm_nonneg (x₁ - x₂)]

/-- **End-to-end planar QCQP benchmark convergence & safety witness (`arXiv:2211.02645`,
Subsection V-A):** running SZO-QQ from $x_0 = [0.9, 0.9]^\top$ with $L_i = 5$, $M_i = 3$, and
$\mu = 0.001$ produces a strictly feasible iterate sequence whose accumulation points are all
global minimizers ($x_c = [0, 0]^\top$), whose objective values converge to the constrained
minimum $0$, and which terminates at a strictly feasible point within the complexity bound
$\overline{K} = 1000 \cdot f_0(x_0) / \xi^2$ for every $\xi > 0$. -/
theorem exists_szoQcqp_full_convergence_and_termination_witness :
    let L : Fin 3 → ℝ := fun _ ↦ 5
    let M : Fin 3 → ℝ := fun _ ↦ 3
    let μ : ℝ := 1 / 1000
    let seq := szoSeq szoRegQcqpObj szoRegQcqpConstraint L M μ szoQcqpInit
    (∀ k, IsStrictlyFeasible szoQcqpConstraint (seq k)) ∧
      (clusterSet seq).Nonempty ∧
      IsCompact (clusterSet seq) ∧
      IsConnected (clusterSet seq) ∧
      (∀ x_c ∈ clusterSet seq,
        x_c = 0 ∧ IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x_c) ∧
      Tendsto (fun k ↦ szoQcqpObj (seq k)) atTop
        (𝓝 (sInf (szoQcqpObj '' szoFeasibleSet szoQcqpConstraint))) ∧
      ∀ {ξ : ℝ}, 0 < ξ →
        IsStrictlyFeasible szoQcqpConstraint
          (szoOutput szoRegQcqpObj szoRegQcqpConstraint L M μ szoQcqpInit ξ) ∧
        (szoStoppingIter szoRegQcqpObj szoRegQcqpConstraint L M μ szoQcqpInit ξ : ℝ) ≤
          szoQcqpObj szoQcqpInit / (μ * ξ ^ 2) := by
  intro L M μ seq
  obtain ⟨hconv0, hconv_c, hsmooth2⟩ := planar_qcqp_convex_and_smooth
  have hsmooth : HasSmoothnessBounds szoRegQcqpObj szoRegQcqpConstraint 2 (fun _ ↦ 5) 1 M :=
    ⟨hsmooth2.contDiff_obj, hsmooth2.2.1, hsmooth2.2.2.1, fun i ↦
      ⟨hsmooth2.contDiff_constraint i, (hsmooth2.2.2.2 i).2.1, fun x₁ x₂ ↦
        le_trans (hsmooth2.norm_gradient_constraint_sub_le i x₁ x₂)
          (mul_le_mul_of_nonneg_right (by dsimp [M]; norm_num) (norm_nonneg _))⟩⟩
  have hfeas_eq := szoFeasibleSet_szoRegQcqpConstraint_eq
  have hx₀_sf : IsStrictlyFeasible szoRegQcqpConstraint szoQcqpInit := by
    intro i
    have h0 : szoQcqpInit ∈ szoFeasibleSet szoQcqpConstraint :=
      isStrictlyFeasible_szoQcqpInit.mem_szoFeasibleSet
    have h1 : szoQcqpInit 1 - 1 ≤ 0 := h0 1
    have h2 : (szoQcqpInit 0) ^ 2 - szoQcqpInit 1 ≤ 0 := h0 2
    have hx0 : |szoQcqpInit 0| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (szoQcqpInit 0)]
    fin_cases i
    · simpa [szoRegQcqpConstraint] using isStrictlyFeasible_szoQcqpInit 0
    · simpa [szoRegQcqpConstraint] using isStrictlyFeasible_szoQcqpInit 1
    · simpa [szoRegQcqpConstraint, smoothHuberSq_eq_sq hx0] using
        isStrictlyFeasible_szoQcqpInit 2
  have hsub : HasBoundedSublevel szoRegQcqpObj szoRegQcqpConstraint szoQcqpInit 1 := by
    have hset_eq : szoSublevelSet szoRegQcqpObj szoRegQcqpConstraint 1 =
        szoSublevelSet szoQcqpObj szoQcqpConstraint 1 := by
      ext x
      simp only [mem_szoSublevelSet_iff, hfeas_eq]
      refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, ?_⟩⟩
      · rwa [← szoRegQcqpObj_eq_on_feasibleSet hx]
      · rwa [szoRegQcqpObj_eq_on_feasibleSet hx]
    refine ⟨?_, ?_⟩
    · rw [hset_eq]; exact hasBoundedSublevel_szoQcqp.1
    · rw [hset_eq]; exact hasBoundedSublevel_szoQcqp.2
  have hΩ_nt : (szoFeasibleSet szoRegQcqpConstraint).Nontrivial :=
    nontrivial_szoFeasibleSet_of_isStrictlyFeasible hsmooth.continuous_constraint hx₀_sf
  have hM : ∀ i : Fin 3, infSmoothConstOn (szoFeasibleSet szoRegQcqpConstraint)
      (szoRegQcqpConstraint i) < M i := by
    intro i
    calc
      infSmoothConstOn (szoFeasibleSet szoRegQcqpConstraint) (szoRegQcqpConstraint i)
        ≤ 2 := infSmoothConstOn_le_of_nontrivial hΩ_nt fun x₁ _ x₂ _ ↦
          hsmooth2.norm_gradient_constraint_sub_le i x₁ x₂
      _ < M i := by dsimp [M]; norm_num
  have hμ : 0 < μ := by norm_num [μ]
  have hseq_sf_reg : ∀ k, IsStrictlyFeasible szoRegQcqpConstraint (seq k) :=
    isStrictlyFeasible_szoSeq hsmooth hx₀_sf hM
  have hseq_sf : ∀ k, IsStrictlyFeasible szoQcqpConstraint (seq k) := by
    intro k
    have hk_feas : seq k ∈ szoFeasibleSet szoQcqpConstraint :=
      hfeas_eq ▸ (hseq_sf_reg k).mem_szoFeasibleSet
    have h1 : seq k 1 - 1 ≤ 0 := hk_feas 1
    have h2 : (seq k 0) ^ 2 - seq k 1 ≤ 0 := hk_feas 2
    have hx0 : |seq k 0| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (seq k 0)]
    intro i
    fin_cases i
    · simpa [szoRegQcqpConstraint] using hseq_sf_reg k 0
    · simpa [szoRegQcqpConstraint] using hseq_sf_reg k 1
    · simpa [szoRegQcqpConstraint, smoothHuberSq_eq_sq hx0] using hseq_sf_reg k 2
  have hcq_all : ∀ x_c ∈ szoFeasibleSet szoRegQcqpConstraint,
      HasNonzeroActiveGradients szoRegQcqpConstraint x_c := by
    intro x_c _
    exact hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible hconv_c
      (fun i ↦ hsmooth.differentiable_constraint i x_c) hx₀_sf
  obtain ⟨x_c₀, hx_c₀_sub, hx_c₀⟩ := exists_mapClusterPt_szoSeq hconv0 hsmooth hx₀_sf hsub hM hμ
  have hcq_ex : ∃ x_c₀, MapClusterPt x_c₀ atTop seq ∧
      HasNonzeroActiveGradients szoRegQcqpConstraint x_c₀ :=
    ⟨x_c₀, hx_c₀, hcq_all x_c₀ hx_c₀_sub.1⟩
  have hconn := isConnected_clusterSet_szoSeq hconv0 hsmooth hx₀_sf hsub hM hμ
  have hcomp := isCompact_clusterSet_szoSeq hconv0 hsmooth hx₀_sf hsub hM hμ
  have hmin_reg : ∀ x_c ∈ clusterSet seq,
      IsMinOn szoRegQcqpObj (szoFeasibleSet szoRegQcqpConstraint) x_c :=
    fun x_c hx_c ↦ isMinOn_of_mapClusterPt hconv0 hconv_c hsmooth hx₀_sf hsub hM hμ hcq_ex hx_c
  have hmin_orig : ∀ x_c ∈ clusterSet seq,
      x_c = 0 ∧ IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x_c := by
    intro x_c hx_c
    have hxc_feas : x_c ∈ szoFeasibleSet szoQcqpConstraint :=
      hfeas_eq ▸ mem_szoFeasibleSet_of_mapClusterPt_szoSeq hconv0 hsmooth hx₀_sf hsub hM hμ hx_c
    have hmin_x : IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x_c := by
      rw [isMinOn_iff]
      intro y hy
      rw [← szoRegQcqpObj_eq_on_feasibleSet hxc_feas, ← szoRegQcqpObj_eq_on_feasibleSet hy]
      exact isMinOn_iff.mp (hmin_reg x_c hx_c) y (hfeas_eq ▸ hy)
    exact ⟨mem_szoFeasibleSet_and_isMinOn_szoQcqpObj_iff.mp ⟨hxc_feas, hmin_x⟩, hmin_x⟩
  have himg_eq : szoRegQcqpObj '' szoFeasibleSet szoRegQcqpConstraint =
      szoQcqpObj '' szoFeasibleSet szoQcqpConstraint := by
    ext r
    simp only [Set.mem_image, hfeas_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (szoRegQcqpObj_eq_on_feasibleSet hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, szoRegQcqpObj_eq_on_feasibleSet hx⟩
  have hzero_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ szoFeasibleSet szoQcqpConstraint := by
    rw [mem_szoFeasibleSet_iff]
    intro i; fin_cases i <;> simp
  have hinf_zero : sInf (szoQcqpObj '' szoFeasibleSet szoQcqpConstraint) = 0 := by
    refine le_antisymm ?_ ?_
    · have h0_val : szoQcqpObj 0 = 0 := by simp [szoQcqpObj_def]
      rw [← h0_val]
      exact csInf_le ⟨0, by
          rintro _ ⟨y, hy, rfl⟩
          have hle := isMinOn_szoQcqpObj_zero hy
          rwa [h0_val] at hle⟩
        (Set.mem_image_of_mem szoQcqpObj hzero_feas)
    · refine le_csInf ⟨szoQcqpObj 0, Set.mem_image_of_mem szoQcqpObj hzero_feas⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h0_val : szoQcqpObj 0 = 0 := by simp [szoQcqpObj_def]
      have hle := isMinOn_szoQcqpObj_zero hy
      rwa [h0_val] at hle
  have htend_reg := tendsto_obj_szoSeq_sInf hconv0 hconv_c hsmooth hx₀_sf hsub hM hμ hcq_ex
  rw [himg_eq] at htend_reg
  have htend_orig : Tendsto (fun k ↦ szoQcqpObj (seq k)) atTop
      (𝓝 (sInf (szoQcqpObj '' szoFeasibleSet szoQcqpConstraint))) :=
    htend_reg.congr fun k ↦ szoRegQcqpObj_eq_on_feasibleSet (hseq_sf k).mem_szoFeasibleSet
  refine ⟨hseq_sf, hconn.nonempty, hcomp, hconn, hmin_orig, htend_orig, fun {ξ} hξ ↦ ?_⟩
  refine ⟨hseq_sf _, ?_⟩
  have hbound := szoStoppingIter_le hconv0 hsmooth hx₀_sf hsub hM hμ hξ
  rw [himg_eq, hinf_zero,
    szoRegQcqpObj_eq_on_feasibleSet isStrictlyFeasible_szoQcqpInit.mem_szoFeasibleSet,
    sub_zero] at hbound
  exact hbound

private lemma maxLipConst_five : maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ)) = 5 :=
  le_antisymm (maxLipConst_le_iff.mpr fun _ ↦ le_rfl)
    (le_maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ)) 0)

/-- Every feasible point $x \in \Omega$ of the planar QCQP benchmark satisfies $|x^{(1)}| \le 1$. -/
theorem szoQcqp_feasible_coord0_abs_le_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) : |x 0| ≤ 1 := by
  have hx1 : x 1 - 1 ≤ 0 := by simpa using hx 1
  have hx2 : (x 0) ^ 2 - x 1 ≤ 0 := by simpa using hx 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0)]

/-- At every feasible point $x \in \Omega$ of the planar QCQP benchmark with $L_i = 5$, the
isotropic Lipschitz safe radius satisfies $0 \le l^*(x) \le 1 / 5$. -/
theorem szoLipRadius_szoQcqpConstraint_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) :
    0 ≤ szoLipRadius szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) x ∧
      szoLipRadius szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) x ≤ 1 / 5 := by
  rw [maxLipConst_five]
  refine ⟨szoLipRadius_nonneg hx (by norm_num), ?_⟩
  have hle0 := szoLipRadius_le_neg_div szoQcqpConstraint 5 x 0
  have hx0 : x 0 ≤ 1 := (abs_le.mp (szoQcqp_feasible_coord0_abs_le_one hx)).2
  simp only [szoQcqpConstraint_zero, neg_neg] at hle0
  linarith

/-- At every feasible point $x \in \Omega$ of the planar QCQP benchmark with $L_i = 5$ and every
iteration $k \in \mathbb{N}$, the finite-difference step size satisfies
$0 \le \nu_k^*(x) \le 2 / 5$. -/
theorem szoIterStep_szoQcqpConstraint_bounds (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) :
    0 ≤ szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x ∧
      szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x ≤ 2 / 5 := by
  obtain ⟨hl_nn, hl_le⟩ := szoLipRadius_szoQcqpConstraint_bounds hx
  rw [maxLipConst_five] at hl_nn hl_le ⊢
  refine ⟨szoIterStep_nonneg k hx (by norm_num), ?_⟩
  have hstep := szoIterStep_le_szoBaseStep szoQcqpConstraint 5 k x
  rw [szoBaseStep_def] at hstep
  have hsqrt2 : (1 : ℝ) ≤ √(2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv : 2 * szoLipRadius szoQcqpConstraint 5 x / √(2 : ℝ) ≤ 2 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact hstep.trans hdiv

/-- At every feasible point $x \in \Omega$ of the planar QCQP benchmark with $L_i = 5$, every
iteration $k \in \mathbb{N}$, and every coordinate direction $j \in \{0, 1\}$, the
forward-difference
sample point $x + \nu_k^*(x) e_j$ has first coordinate inside $[-2, 2]$. -/
theorem szoQcqp_sample_coord0_abs_le_two (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) (j : Fin 2) :
    |(x + szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x •
      EuclideanSpace.single j (1 : ℝ)) 0| ≤ 2 := by
  obtain ⟨hν_nn, hν_le⟩ := szoIterStep_szoQcqpConstraint_bounds k hx
  obtain ⟨hx0_lo, hx0_hi⟩ := abs_le.mp (szoQcqp_feasible_coord0_abs_le_one hx)
  rw [abs_le]
  fin_cases j
  · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul]
    norm_num
    constructor <;> linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul]
    norm_num
    constructor <;> linarith

/-- At every feasible point $x \in \Omega$ of the planar QCQP benchmark with $L_i = 5$ and
$M_i = 3$, the quadratic local safe set $\mathcal{S}(x)$ of the Huber-regularized constraints
coincides identically with that of the unregularized constraints `szoQcqpConstraint`. -/
theorem szoIterSafeSet_szoRegQcqpConstraint_eq (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ szoFeasibleSet szoQcqpConstraint) :
    szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
        szoRegQcqpConstraint k x =
      szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
        szoQcqpConstraint k x := by
  have hx0_le2 : |x 0| ≤ 2 := (szoQcqp_feasible_coord0_abs_le_one hx).trans (by norm_num)
  have hval_eq : ∀ (z : EuclideanSpace ℝ (Fin 2)), |z 0| ≤ 2 → ∀ i : Fin 3,
      szoRegQcqpConstraint i z = szoQcqpConstraint i z := by
    intro z hz i
    fin_cases i
    · rfl
    · rfl
    · simp [szoRegQcqpConstraint, smoothHuberSq_eq_sq hz]
  have hstep_eq :
      szoIterStep szoRegQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x =
        szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x := by
    have hrad :
        szoLipRadius szoRegQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) x =
          szoLipRadius szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) x := by
      simp only [szoLipRadius_def, hval_eq x hx0_le2]
    rcases k with _ | k <;> simp [szoIterStep_def, szoBaseStep_def, hrad]
  ext y
  simp only [mem_szoIterSafeSet_iff, hstep_eq, szoQuadApprox_def]
  refine forall_congr' fun i ↦ ?_
  have hgrad_eq :
      forwardFDGrad
          (szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x)
          (szoRegQcqpConstraint i) x =
        forwardFDGrad
          (szoIterStep szoQcqpConstraint (maxLipConst (fun _ : Fin 3 ↦ (5 : ℝ))) k x)
          (szoQcqpConstraint i) x := by
    ext j
    rw [forwardFDGrad_apply_single, forwardFDGrad_apply_single, hval_eq x hx0_le2 i,
      hval_eq _ (szoQcqp_sample_coord0_abs_le_two k hx j) i]
  rw [hval_eq x hx0_le2 i, hgrad_eq]

/-- At every strictly feasible point $x$ of the planar QCQP benchmark with $L_i = 5$ and $M_i = 3$,
the unregularized quadratic local safe set $\mathcal{S}(x)$ is contained in the feasible set
$\Omega$. -/
theorem szoIterSafeSet_szoQcqpConstraint_subset_szoFeasibleSet (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : IsStrictlyFeasible szoQcqpConstraint x) :
    szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
        szoQcqpConstraint k x ⊆
      szoFeasibleSet szoQcqpConstraint := by
  obtain ⟨_, _, hsmooth2⟩ := planar_qcqp_convex_and_smooth
  have hsmooth : HasSmoothnessBounds szoRegQcqpObj szoRegQcqpConstraint 2
      (fun _ ↦ 5) 1 (fun _ ↦ 3) :=
    ⟨hsmooth2.contDiff_obj, hsmooth2.2.1, hsmooth2.2.2.1, fun i ↦
      ⟨hsmooth2.contDiff_constraint i, (hsmooth2.2.2.2 i).2.1, fun x₁ x₂ ↦
        le_trans (hsmooth2.norm_gradient_constraint_sub_le i x₁ x₂)
          (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩⟩
  have hx0_le2 : |x 0| ≤ 2 :=
    (szoQcqp_feasible_coord0_abs_le_one hx.mem_szoFeasibleSet).trans (by norm_num)
  have hx_reg : IsStrictlyFeasible szoRegQcqpConstraint x := by
    intro i
    fin_cases i
    · simpa [szoRegQcqpConstraint] using hx 0
    · simpa [szoRegQcqpConstraint] using hx 1
    · simpa [szoRegQcqpConstraint, smoothHuberSq_eq_sq hx0_le2] using hx 2
  rw [← szoIterSafeSet_szoRegQcqpConstraint_eq k hx.mem_szoFeasibleSet,
    ← szoFeasibleSet_szoRegQcqpConstraint_eq]
  exact szoIterSafeSet_subset_szoFeasibleSet k hsmooth hx_reg

/-- On the unregularized quadratic local safe set $\mathcal{S}(x)$ around any strictly feasible
point $x$ of the planar QCQP benchmark, `szoSubproblemObj` for `szoRegQcqpObj` agrees identically
with `szoSubproblemObj` for `szoQcqpObj`. -/
theorem szoSubproblemObj_szoRegQcqpObj_eq_on_szoIterSafeSet (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : IsStrictlyFeasible szoQcqpConstraint x)
    (hy : y ∈ szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
      szoQcqpConstraint k x) :
    szoSubproblemObj szoRegQcqpObj (1 / 1000) x y =
      szoSubproblemObj szoQcqpObj (1 / 1000) x y := by
  have hy_feas := szoIterSafeSet_szoQcqpConstraint_subset_szoFeasibleSet k hx hy
  simp only [szoSubproblemObj_def, szoRegQcqpObj_eq_on_feasibleSet hy_feas]

/-- At every strictly feasible point $x$ of the planar QCQP benchmark with $L_i = 5$, $M_i = 3$,
and $\mu = 0.001$, one proximal QCQP step `szoNextPoint` on the regularized problem agrees
identically with `szoNextPoint` on the unregularized planar QCQP benchmark. -/
theorem szoNextPoint_szoRegQcqp_eq_szoQcqp (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsStrictlyFeasible szoQcqpConstraint x) :
    szoNextPoint szoRegQcqpObj szoRegQcqpConstraint
        (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ)) (1 / 1000) k x =
      szoNextPoint szoQcqpObj szoQcqpConstraint
        (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ)) (1 / 1000) k x := by
  obtain ⟨hconv0, _, _⟩ := planar_qcqp_convex_and_smooth
  have hx_feas := hx.mem_szoFeasibleSet
  have hx_reg_feas : x ∈ szoFeasibleSet szoRegQcqpConstraint :=
    szoFeasibleSet_szoRegQcqpConstraint_eq ▸ hx_feas
  obtain ⟨hmem_reg, hmin_reg⟩ := szoNextPoint_mem_and_isMinOn
    (L := fun _ : Fin 3 ↦ (5 : ℝ)) (M := fun _ : Fin 3 ↦ (3 : ℝ)) (k := k)
    hconv0 (by norm_num : (0 : ℝ) < 1 / 1000) hx_reg_feas (fun _ ↦ by norm_num)
  have hsafe_eq := szoIterSafeSet_szoRegQcqpConstraint_eq k hx_feas
  have hmem_orig :
      szoNextPoint szoRegQcqpObj szoRegQcqpConstraint
          (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ)) (1 / 1000) k x ∈
        szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
          szoQcqpConstraint k x :=
    hsafe_eq ▸ hmem_reg
  have hmin_orig :
      IsMinOn (szoSubproblemObj szoQcqpObj (1 / 1000) x)
        (szoIterSafeSet (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ))
          szoQcqpConstraint k x)
        (szoNextPoint szoRegQcqpObj szoRegQcqpConstraint
          (fun _ : Fin 3 ↦ (5 : ℝ)) (fun _ : Fin 3 ↦ (3 : ℝ)) (1 / 1000) k x) := by
    rw [isMinOn_iff] at hmin_reg ⊢
    intro y hy
    rw [← szoSubproblemObj_szoRegQcqpObj_eq_on_szoIterSafeSet k hx hmem_orig,
      ← szoSubproblemObj_szoRegQcqpObj_eq_on_szoIterSafeSet k hx hy]
    exact hmin_reg y (hsafe_eq.symm ▸ hy)
  exact eq_szoNextPoint_of_mem_and_isMinOn convexOn_szoQcqpObj (by norm_num : (0 : ℝ) < 1 / 1000)
    hx_feas (fun _ ↦ by norm_num) hmem_orig hmin_orig

/-- **Exact trajectory equivalence on the planar QCQP benchmark:** starting from
$x_0 = [0.9, 0.9]^\top$ with $L_i = 5$, $M_i = 3$, and $\mu = 0.001$, the infinite SZO-QQ iterate
sequence `szoSeq` generated by the Huber-regularized formulation is identical at every step
$k \in \mathbb{N}$ to that generated directly by the unregularized planar QCQP benchmark. -/
theorem szoSeq_szoRegQcqp_eq_szoQcqp :
    szoSeq szoRegQcqpObj szoRegQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit =
      szoSeq szoQcqpObj szoQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit := by
  have hsf_reg := exists_szoQcqp_full_convergence_and_termination_witness.1
  ext k : 1
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [szoSeq_succ]
    rw [← ih]
    exact szoNextPoint_szoRegQcqp_eq_szoQcqp k (hsf_reg k)

/-- For every stopping threshold $\xi \in \mathbb{R}$, the first stopping iteration
`szoStoppingIter` of SZO-QQ on the Huber-regularized formulation equals that on the unregularized
planar QCQP benchmark. -/
theorem szoStoppingIter_szoRegQcqp_eq_szoQcqp (ξ : ℝ) :
    szoStoppingIter szoRegQcqpObj szoRegQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit ξ =
      szoStoppingIter szoQcqpObj szoQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit ξ := by
  simp only [szoStoppingIter_def, szoStoppingSet_def, szoSeq_szoRegQcqp_eq_szoQcqp]

/-- For every stopping threshold $\xi \in \mathbb{R}$, the terminated output `szoOutput` of SZO-QQ
on the Huber-regularized formulation equals that on the unregularized planar QCQP benchmark. -/
theorem szoOutput_szoRegQcqp_eq_szoQcqp (ξ : ℝ) :
    szoOutput szoRegQcqpObj szoRegQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit ξ =
      szoOutput szoQcqpObj szoQcqpConstraint
        (fun _ ↦ 5) (fun _ ↦ 3) (1 / 1000) szoQcqpInit ξ := by
  simp only [szoOutput_def, szoStoppingIter_szoRegQcqp_eq_szoQcqp, szoSeq_szoRegQcqp_eq_szoQcqp]

/-- **End-to-end unregularized planar QCQP benchmark convergence & safety witness
(`arXiv:2211.02645`, Subsection V-A):** running SZO-QQ directly on the unregularized planar QCQP
objective `szoQcqpObj` and constraints `szoQcqpConstraint` from $x_0 = [0.9, 0.9]^\top$ with
$L_i = 5$, $M_i = 3$, and $\mu = 0.001$ produces a strictly feasible iterate sequence whose
accumulation points are all global minimizers ($x_c = [0, 0]^\top$), whose objective values
converge to the constrained minimum $0$, and which terminates at a strictly feasible point within
the complexity bound $\overline{K} = 1000 \cdot f_0(x_0) / \xi^2$ for every $\xi > 0$. -/
theorem exists_unreg_szoQcqp_full_convergence_and_termination_witness :
    let L : Fin 3 → ℝ := fun _ ↦ 5
    let M : Fin 3 → ℝ := fun _ ↦ 3
    let μ : ℝ := 1 / 1000
    let seq := szoSeq szoQcqpObj szoQcqpConstraint L M μ szoQcqpInit
    (∀ k, IsStrictlyFeasible szoQcqpConstraint (seq k)) ∧
      (clusterSet seq).Nonempty ∧
      IsCompact (clusterSet seq) ∧
      IsConnected (clusterSet seq) ∧
      (∀ x_c ∈ clusterSet seq,
        x_c = 0 ∧ IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x_c) ∧
      Tendsto (fun k ↦ szoQcqpObj (seq k)) atTop
        (𝓝 (sInf (szoQcqpObj '' szoFeasibleSet szoQcqpConstraint))) ∧
      ∀ {ξ : ℝ}, 0 < ξ →
        IsStrictlyFeasible szoQcqpConstraint
          (szoOutput szoQcqpObj szoQcqpConstraint L M μ szoQcqpInit ξ) ∧
        (szoStoppingIter szoQcqpObj szoQcqpConstraint L M μ szoQcqpInit ξ : ℝ) ≤
          szoQcqpObj szoQcqpInit / (μ * ξ ^ 2) := by
  intro L M μ seq
  have h := exists_szoQcqp_full_convergence_and_termination_witness
  dsimp only [L, M, μ, seq] at h ⊢
  rw [szoSeq_szoRegQcqp_eq_szoQcqp] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun {ξ} hξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2 hξ
  rw [szoOutput_szoRegQcqp_eq_szoQcqp] at h1
  rw [szoStoppingIter_szoRegQcqp_eq_szoQcqp] at h2
  exact ⟨h1, h2⟩

end PlanarBenchmark

end
end Papers.arxiv_2211_02645
