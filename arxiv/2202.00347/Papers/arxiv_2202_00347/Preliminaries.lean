module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HomogeneousStability
public import PaperLib.Analysis.ODE.PredefinedTimeStability.Basic
public import PaperLib.Optimization.Control.FixedTimeControl.PowerInequalities
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finite-Time Stability Preliminaries and Algebraic Inequalities

Formalizes Section II (`Preliminaries`) of Liang Zhang, *"Finite-time enclosing control for
multiple moving targets: a continuous estimator approach"* (`arXiv:2202.00347`):

1. **Theorem 1** (`prelim_lyapunov_finiteTime_decay`, `prelim_finiteTime_lyapunov_neighborhood`,
   and `gamma_nonpos_sublevel_impossible`): finite-time Lyapunov stability, settling-time bound
   $T \le V^{1-\alpha}(0) / (c(1-\alpha))$, and strict sublevel hitting time for
   $0 < \gamma < V(0)$.
2. **Definitions 1–2 and Theorem 2** (`standardDilation`, `IsStdHomogeneousFun`,
   `IsStdHomogeneousVectorField`, `Th. HomogeneousFiniteTimeStable`): standard dilation,
   equivalence with `ODE.IsHomogeneousFun` and `ODE.IsHomogeneousVectorField`, and the
   Bhat--Bernstein finite-time stability characterization
   (`homog_finiteTimeStable_of_asymptotic_neg`, `homog_neg_of_finiteTimeStable_of_nonzero_traj`,
   `homog_finiteTimeStable_iff_of_semiflow`).
3. **Lemma 1** (`lemma. SummationFraction`): two-sided fractional sum bounds
   $(\sum |x_i|)^p \le \sum |x_i|^p \le n^{1-p} (\sum |x_i|)^p$ for $0 < p < 1$.
4. **Lemma 2** (`lemma. sum_sum`): symmetric weighted double-sum identities for scalar odd
   fractional powers and their planar `Vec2` componentwise signed-power (`vecSignedPow`)
   inner-product analogues used in Section IV.

## Main declarations

* `Papers.arxiv_2202_00347.prelim_lyapunov_finiteTime_decay`,
  `Papers.arxiv_2202_00347.prelim_finiteTime_lyapunov_neighborhood`,
  `Papers.arxiv_2202_00347.gamma_nonpos_sublevel_impossible`.
* `Papers.arxiv_2202_00347.standardDilation`,
  `Papers.arxiv_2202_00347.IsStdHomogeneousFun`,
  `Papers.arxiv_2202_00347.IsStdHomogeneousVectorField`,
  `Papers.arxiv_2202_00347.IsTrajAt`,
  `Papers.arxiv_2202_00347.IsGloballyAsymptoticallyStableField`,
  `Papers.arxiv_2202_00347.IsFiniteTimeStableField`,
  `Papers.arxiv_2202_00347.homog_finiteTimeStable_of_asymptotic_neg`,
  `Papers.arxiv_2202_00347.homog_neg_of_finiteTimeStable_of_nonzero_traj`,
  `Papers.arxiv_2202_00347.homog_finiteTimeStable_iff_of_semiflow`.
* `Papers.arxiv_2202_00347.summationFraction_lower`,
  `Papers.arxiv_2202_00347.summationFraction_upper`,
  `Papers.arxiv_2202_00347.summationFraction`.
* `Papers.arxiv_2202_00347.vecSignedPow`,
  `Papers.arxiv_2202_00347.sum_sum_signedPow_mul`,
  `Papers.arxiv_2202_00347.sum_sum_signedPow_self`,
  `Papers.arxiv_2202_00347.sum_sum_signedPow_eq_zero`,
  `Papers.arxiv_2202_00347.sum_sum_vecSignedPow_inner`,
  `Papers.arxiv_2202_00347.sum_sum_vecSignedPow_eq_zero`.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`, Section II):
  - Theorem 1 (`contineous_main.tex:209–211`): `prelim_lyapunov_finiteTime_decay`,
    `prelim_finiteTime_lyapunov_neighborhood`.
  - Definition 1 (`contineous_main.tex:215–222`): `standardDilation`, `IsStdHomogeneousFun`.
  - Definition 2 (`contineous_main.tex:224–226`): `IsStdHomogeneousVectorField`.
  - Theorem 2 (, `contineous_main.tex:230–232`):
    `homog_finiteTimeStable_of_asymptotic_neg`, `homog_neg_of_finiteTimeStable_of_nonzero_traj`,
    `homog_finiteTimeStable_iff_of_semiflow`.
  - Lemma 1 (, `contineous_main.tex:236–238`):
    `summationFraction_lower`, `summationFraction_upper`, `summationFraction`.
  - Lemma 2 (, `contineous_main.tex:240–255`):
    `sum_sum_signedPow_mul`, `sum_sum_signedPow_self`, `sum_sum_signedPow_eq_zero`,
    `sum_sum_vecSignedPow_inner`, `sum_sum_vecSignedPow_eq_zero`.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter MeasureTheory Set Topology PaperLib
open scoped InnerProductSpace

/-! ### 1. Finite-Time Lyapunov Stability (Theorem 1) -/

/-- **Theorem 1** (scalar Lyapunov decay and sublevel entrance, `contineous_main.tex:209–211`):
for a continuous nonnegative `C¹` Lyapunov function `V` along a trajectory `x` satisfying
`d/dt V(x(t)) ≤ -c V(x(t))^α` whenever `V(x(t)) > 0` (`c > 0`, `0 < α < 1`), `V(x(t)) = 0`
(hence `x(t) = 0` when `V` is positive definite) for all `t ≥ V(x 0)^(1-α) / (c(1-α))`, and
for every `0 < γ < V(x 0)`, `V(x(t)) < γ` for all
`t > (V(x 0)^(1-α) - γ^(1-α)) / (c(1-α))`. -/
theorem prelim_lyapunov_finiteTime_decay {E : Type*} [Zero E] {V : E → ℝ} {v' : ℝ → ℝ}
    {x : ℝ → E} {c α : ℝ} (hc : 0 < c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hV_nonneg : ∀ z : E, 0 ≤ V z) (hV_pos : ∀ z : E, z ≠ 0 → 0 < V z)
    (hv_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0))
    (hv_deriv : ∀ t > 0, 0 < V (x t) →
      HasDerivAt (fun s ↦ V (x s)) (v' t) t ∧ v' t ≤ -c * V (x t) ^ α) :
    (∀ t ≥ V (x 0) ^ (1 - α) / (c * (1 - α)), x t = 0) ∧
      ∀ γ : ℝ, 0 < γ → γ < V (x 0) →
        ∀ t > (V (x 0) ^ (1 - α) - γ ^ (1 - α)) / (c * (1 - α)), V (x t) < γ := by
  have hdec := ODE.finiteTime_lyapunov_decay hc hα₀ hα₁ hv_cont
    (fun t _ ↦ hV_nonneg (x t)) hv_deriv
  refine ⟨fun t ht ↦ ?_, hdec.2⟩
  by_contra hx0
  have hpos := hV_pos (x t) hx0
  exact hpos.ne' (hdec.1 t ht)

/-- **Theorem 1** (local neighborhood trapping version): if `V` is `C¹` and positive definite on
an open neighborhood `U` of `0` with `closedBall 0 r ⊆ U` (`r > 0`) on a finite-dimensional real
normed space `E`, and `V'(z)(f z) ≤ -c V(z)^α` on `U`, then any trajectory starting in
`{z ∈ ball 0 r | V z < sInf (V '' sphere 0 r)}` remains in `ball 0 r` for all `t ≥ 0` and
reaches `0` in time `≤ V(x 0)^(1-α) / (c(1-α))`, with the strict sublevel hitting bound for
`0 < γ < V(x 0)`. -/
theorem prelim_finiteTime_lyapunov_neighborhood {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {U : Set E} (_hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ U)
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {f : E → E}
    (hV_deriv : ∀ z ∈ U, HasFDerivAt V (V' z) z)
    (hV_zero : V 0 = 0) (hV_pos : ∀ z ∈ U, z ≠ 0 → 0 < V z)
    {c α : ℝ} (hc : 0 < c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hV_decay : ∀ z ∈ U, V' z (f z) ≤ -c * (V z) ^ α)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici 0))
    (hx₀_ball : ‖x 0‖ < r)
    (hx₀_sub : V (x 0) < sInf (V '' Metric.sphere (0 : E) r))
    (hx_deriv : ∀ t > 0, x t ∈ U → HasDerivAt x (f (x t)) t) :
    (∀ t ≥ 0, ‖x t‖ < r) ∧
      (∀ t ≥ V (x 0) ^ (1 - α) / (c * (1 - α)), x t = 0) ∧
      ∀ γ : ℝ, 0 < γ → γ < V (x 0) →
        ∀ t > (V (x 0) ^ (1 - α) - γ ^ (1 - α)) / (c * (1 - α)), V (x t) < γ := by
  have hS_ne : (Metric.sphere (0 : E) r).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ⟨(r / ‖w‖) • w, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le
      (norm_nonneg w)), div_mul_cancel₀ _ hwn]
  have hV_cont_cb : ContinuousOn V (Metric.closedBall (0 : E) r) := fun z hz ↦
    (hV_deriv z (hball hz)).continuousAt.continuousWithinAt
  have hS_comp : IsCompact (V '' Metric.sphere (0 : E) r) :=
    (isCompact_sphere (0 : E) r).image_of_continuousOn
      (hV_cont_cb.mono Metric.sphere_subset_closedBall)
  have hImg_ne : (V '' Metric.sphere (0 : E) r).Nonempty := hS_ne.image V
  obtain ⟨zmin, hzmin_mem, hzmin_eq⟩ := hS_comp.exists_isLeast hImg_ne
  obtain ⟨wmin, hwmin_mem, rfl⟩ := hzmin_mem
  have hwmin_ne : wmin ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hwmin_mem
    linarith
  have hm₀_pos : 0 < sInf (V '' Metric.sphere (0 : E) r) :=
    lt_of_lt_of_le (hV_pos wmin (hball (Metric.sphere_subset_closedBall hwmin_mem)) hwmin_ne)
      (le_csInf hImg_ne hzmin_eq)
  have hsphere_le : ∀ z : E, ‖z‖ = r → sInf (V '' Metric.sphere (0 : E) r) ≤ V z := by
    intro z hz
    exact csInf_le hS_comp.bddBelow ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, rfl⟩
  have h_trap : ∀ t ≥ 0, ‖x t‖ < r := by
    intro t ht
    by_contra hnot
    have hge : r ≤ ‖x t‖ := not_lt.mp hnot
    let Z : Set ℝ := {s ∈ Icc (0 : ℝ) t | r ≤ ‖x s‖}
    have hZ_closed : IsClosed Z :=
      ((hx_cont.mono Icc_subset_Ici_self).norm).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have ht₁_mem : sInf Z ∈ Z := hZ_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hge⟩ ⟨0, fun _ h ↦ h.1.1⟩
    let t₁ : ℝ := sInf Z
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ ?_)
      have h0 : r ≤ ‖x 0‖ := h ▸ ht₁_mem.2
      linarith
    have h_lt_before : ∀ s ∈ Ico (0 : ℝ) t₁, ‖x s‖ < r := by
      intro s hs
      by_contra hs_ge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hs_ge⟩)
    have h_le_on : ∀ s ∈ Icc (0 : ℝ) t₁, ‖x s‖ ≤ r := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hc_at : ContinuousWithinAt (fun u ↦ ‖x u‖) (Ico 0 t₁) t₁ :=
          ((hx_cont t₁ ht₁_mem.1.1).norm).mono fun u hu ↦ hu.1
        have hne : (𝓝[Ico (0 : ℝ) t₁] t₁).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
        exact le_of_tendsto hc_at (eventually_nhdsWithin_of_forall fun u hu ↦ (h_lt_before u hu).le)
      · exact (h_lt_before s ⟨hs.1, hlt⟩).le
    have h_norm_eq : ‖x t₁‖ = r := le_antisymm (h_le_on t₁ ⟨ht₁_pos.le, le_rfl⟩) ht₁_mem.2
    have hV_nonneg_on : ∀ s ∈ Icc (0 : ℝ) t₁, 0 ≤ V (x s) := by
      intro s hs
      have hsU : x s ∈ U := hball (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact h_le_on s hs)
      by_cases hxs : x s = 0
      · simp [hxs, hV_zero]
      · exact (hV_pos (x s) hsU hxs).le
    have hV_deriv_on : ∀ s ∈ Ioo (0 : ℝ) t₁,
        HasDerivAt (fun u ↦ V (x u)) (V' (x s) (f (x s))) s := by
      intro s hs
      have hsU : x s ∈ U := hball (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact h_le_on s ⟨hs.1.le, hs.2.le⟩)
      exact (hV_deriv (x s) hsU).comp_hasDerivAt s (hx_deriv s hs.1 hsU)
    have hV_anti : AntitoneOn (fun s ↦ V (x s)) (Icc 0 t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
        (hV_cont_cb.comp (hx_cont.mono fun s hs ↦ hs.1) fun s hs ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact h_le_on s hs)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hV_deriv_on s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsU : x s ∈ U := hball (by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact h_le_on s ⟨hs.1.le, hs.2.le⟩)
          rw [(hV_deriv_on s hs).deriv]
          have hdec := hV_decay (x s) hsU
          have hrp : 0 ≤ c * V (x s) ^ α :=
            mul_nonneg hc.le (Real.rpow_nonneg (hV_nonneg_on s ⟨hs.1.le, hs.2.le⟩) α)
          linarith)
    have h_vle : V (x t₁) ≤ V (x 0) :=
      hV_anti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    have hm_le := hsphere_le (x t₁) h_norm_eq
    linarith
  have h_in_U : ∀ t ≥ 0, x t ∈ U := fun t ht ↦
    hball (by rw [Metric.mem_closedBall, dist_zero_right]; exact (h_trap t ht).le)
  have hv_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) := fun t ht ↦
    (hV_deriv (x t) (h_in_U t ht)).continuousAt.comp_continuousWithinAt (hx_cont t ht)
  have hv_nonneg : ∀ t ≥ 0, 0 ≤ V (x t) := by
    intro t ht
    by_cases hxt : x t = 0
    · simp [hxt, hV_zero]
    · exact (hV_pos (x t) (h_in_U t ht) hxt).le
  have hv_deriv : ∀ t > 0, 0 < V (x t) →
      HasDerivAt (fun s ↦ V (x s)) (V' (x t) (f (x t))) t ∧
        V' (x t) (f (x t)) ≤ -c * V (x t) ^ α := by
    intro t ht _
    have htU := h_in_U t ht.le
    exact ⟨(hV_deriv (x t) htU).comp_hasDerivAt t (hx_deriv t ht htU), hV_decay (x t) htU⟩
  have hdec := ODE.finiteTime_lyapunov_decay hc hα₀ hα₁ hv_cont hv_nonneg hv_deriv
  refine ⟨h_trap, fun t ht ↦ ?_, hdec.2⟩
  have ht0 : 0 ≤ t := by
    have hnum : 0 ≤ V (x 0) ^ (1 - α) := Real.rpow_nonneg (hv_nonneg 0 le_rfl) _
    exact (div_nonneg hnum (mul_nonneg hc.le (sub_pos.mpr hα₁).le)).trans ht
  by_contra hne
  exact (hV_pos (x t) (h_in_U t ht0) hne).ne' (hdec.1 t ht)

/-- For Theorem 1's sublevel remark (`contineous_main.tex:210`), `V(x t) < γ` cannot hold when
`γ ≤ 0` and `V ≥ 0`, explaining why `0 < γ < V(0)` is required. -/
theorem gamma_nonpos_sublevel_impossible {V : ℝ → ℝ} (hV : ∀ t ≥ 0, 0 ≤ V t)
    {γ : ℝ} (hγ : γ ≤ 0) {t : ℝ} (ht : 0 ≤ t) : ¬ V t < γ :=
  not_lt.mpr (hγ.trans (hV t ht))

/-! ### 2. Standard Dilation and Bhat--Bernstein Stability (Defs 1–2, Theorem 2) -/

/-- **Definition 1** (`contineous_main.tex:217–219`): standard dilation
$\Delta_{\lambda}(x) = \lambda x$ on a real vector space `E`. -/
@[expose] def standardDilation {E : Type*} [SMul ℝ E] (c : ℝ) (x : E) : E :=
  c • x

theorem standardDilation_def {E : Type*} [SMul ℝ E] (c : ℝ) (x : E) :
    standardDilation c x = c • x := rfl

@[simp]
theorem standardDilation_apply {E : Type*} [SMul ℝ E] (c : ℝ) (x : E) :
    standardDilation c x = c • x := rfl

/-- **Definition 1** (`contineous_main.tex:215–222`): `V : E → ℝ` is homogeneous of degree `l`
with respect to `standardDilation` iff `V (standardDilation c x) = c ^ l * V x` for `c > 0`. -/
@[expose] def IsStdHomogeneousFun {E : Type*} [SMul ℝ E] (l : ℝ) (V : E → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : E, V (standardDilation c x) = c ^ l * V x

theorem isStdHomogeneousFun_def {E : Type*} [SMul ℝ E] (l : ℝ) (V : E → ℝ) :
    IsStdHomogeneousFun l V =
      (∀ c : ℝ, 0 < c → ∀ x : E, V (standardDilation c x) = c ^ l * V x) := rfl

@[simp, grind =]
theorem isStdHomogeneousFun_iff_ode {E : Type*} [SMul ℝ E] {l : ℝ} {V : E → ℝ} :
    IsStdHomogeneousFun l V ↔ ODE.IsHomogeneousFun l V := Iff.rfl

/-- **Definition 2** (`contineous_main.tex:224–226`): vector field `f : E → E` is homogeneous of
degree `q` with respect to `standardDilation` iff `f (c • x) = c ^ (q + 1) • f x` for `c > 0`. -/
@[expose] def IsStdHomogeneousVectorField {E : Type*} [SMul ℝ E] (q : ℝ) (f : E → E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x : E, f (standardDilation c x) = c ^ (q + 1) • f x

theorem isStdHomogeneousVectorField_def {E : Type*} [SMul ℝ E] (q : ℝ) (f : E → E) :
    IsStdHomogeneousVectorField q f =
      (∀ c : ℝ, 0 < c → ∀ x : E, f (standardDilation c x) = c ^ (q + 1) • f x) := rfl

@[simp, grind =]
theorem isStdHomogeneousVectorField_iff_ode {E : Type*} [SMul ℝ E] {q : ℝ} {f : E → E} :
    IsStdHomogeneousVectorField q f ↔ ODE.IsHomogeneousVectorField q f := Iff.rfl

/-- Component-wise Euclidean specialization of `IsStdHomogeneousVectorField` matching
$f_i(\lambda x) = \lambda^{q+1} f_i(x)$ on `Fin n → ℝ`. -/
theorem isStdHomogeneousVectorField_fin_iff {n : ℕ} {q : ℝ} {f : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsStdHomogeneousVectorField q f ↔
      ∀ c : ℝ, 0 < c → ∀ (x : Fin n → ℝ) (i : Fin n),
        f (fun j ↦ c * x j) i = c ^ (q + 1) * f x i := by
  constructor
  · intro h c hc x i
    exact congrFun (h c hc x) i
  · intro h c hc x
    ext i
    exact h c hc x i

/-- Trajectory of the autonomous ODE $\dot{x} = f(x)$ on $[0, \infty)$. -/
@[expose] def IsTrajAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, HasDerivAt x (f (x t)) t

theorem isTrajAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) :
    IsTrajAt f x = (ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0, HasDerivAt x (f (x t)) t) := rfl

/-- Global asymptotic stability of the origin for all trajectories of $\dot{x} = f(x)$. -/
@[expose] def IsGloballyAsymptoticallyStableField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, IsTrajAt f x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → E, IsTrajAt f x → Tendsto x atTop (𝓝 0))

theorem isGloballyAsymptoticallyStableField_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) :
    IsGloballyAsymptoticallyStableField f =
      ((∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, IsTrajAt f x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
        (∀ x : ℝ → E, IsTrajAt f x → Tendsto x atTop (𝓝 0))) := rfl

/-- Global finite-time stability of the origin for all trajectories of $\dot{x} = f(x)$. -/
@[expose] def IsFiniteTimeStableField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : Prop :=
  IsGloballyAsymptoticallyStableField f ∧
    ∀ x : ℝ → E, IsTrajAt f x → ∃ T ≥ 0, ∀ t ≥ T, x t = 0

theorem isFiniteTimeStableField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) :
    IsFiniteTimeStableField f =
      (IsGloballyAsymptoticallyStableField f ∧
        ∀ x : ℝ → E, IsTrajAt f x → ∃ T ≥ 0, ∀ t ≥ T, x t = 0) := rfl

/-- **Theorem 2** (, sufficiency): if `f` is continuous,
homogeneous of degree `q < 0`, and globally asymptotically stable at `0`, then `f` is finite-time
stable at `0` with homogeneous settling-time bound `C * ‖x 0‖ ^ (-q)`. -/
theorem homog_finiteTimeStable_of_asymptotic_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : ℝ} {f : E → E}
    (hf_hom : IsStdHomogeneousVectorField q f) (hf_cont : Continuous f) (hq : q < 0)
    (hgas : IsGloballyAsymptoticallyStableField f) :
    IsFiniteTimeStableField f ∧
      ∃ C > 0, ∀ x : ℝ → E, IsTrajAt f x → ∀ t ≥ C * ‖x 0‖ ^ (-q), x t = 0 := by
  have hf_ode : ODE.IsHomogeneousVectorField q f :=
    isStdHomogeneousVectorField_iff_ode.mp hf_hom
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε :=
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hgas.1 ε hε; ⟨δ, hδ, fun x hc hd ↦ h x ⟨hc, hd⟩⟩
  have hattr : ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → Tendsto x atTop (𝓝 0) :=
    fun x hc hd ↦ hgas.2 x ⟨hc, hd⟩
  obtain ⟨C, hC_pos, h_settle⟩ :=
    ODE.exists_finiteTime_zero_of_isHomogeneousVectorField_neg hf_ode hf_cont hq hlyap hattr
  refine ⟨⟨hgas, fun x hx ↦ ⟨C * ‖x 0‖ ^ (-q),
    mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
    fun t ht ↦ h_settle x hx.1 hx.2 t ht⟩⟩,
    C, hC_pos, fun x hx t ht ↦ h_settle x hx.1 hx.2 t ht⟩

/-- **Theorem 2** (, necessity): if `f` is continuous,
homogeneous of degree `q`, finite-time stable, and admits at least one nonzero trajectory, then
`f` is globally asymptotically stable and `q < 0`. -/
theorem homog_neg_of_finiteTimeStable_of_nonzero_traj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : ℝ} {f : E → E}
    (hf_hom : IsStdHomogeneousVectorField q f) (hf_cont : Continuous f)
    (hfts : IsFiniteTimeStableField f)
    (h_ex : ∃ x : ℝ → E, IsTrajAt f x ∧ x 0 ≠ 0) :
    IsGloballyAsymptoticallyStableField f ∧ q < 0 := by
  refine ⟨hfts.1, ?_⟩
  by_contra hnot
  have hq : 0 ≤ q := not_lt.mp hnot
  obtain ⟨x, hx, hx₀⟩ := h_ex
  obtain ⟨T, hT, hzero⟩ := hfts.2 x hx
  have hne := ODE.not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg
    (isStdHomogeneousVectorField_iff_ode.mp hf_hom) hf_cont hq hx.1
    (fun t ht ↦ hx.2 t ht.le) hx₀ T hT
  exact hne (hzero T le_rfl)

/-- **Theorem 2** (, semiflow equivalence on
`ODE.IsAsymptoticallyStableAtZero`): for any complete solution semiflow `sols` of `ẋ = f(x)`
on a nontrivial finite-dimensional space `E` recovering all trajectories from their initial
states, finite-time stability of `sols` is equivalent to `ODE.IsAsymptoticallyStableAtZero sols`
together with `q < 0`. -/
theorem homog_finiteTimeStable_iff_of_semiflow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {q : ℝ} {f : E → E}
    (hf_hom : IsStdHomogeneousVectorField q f) (hf_cont : Continuous f)
    (sols : E → ℝ → ℝ → E)
    (hsol_init : ∀ x₀ : E, sols x₀ 0 0 = x₀)
    (hsol_fwd : ∀ x₀ : E, IsTrajAt f (sols x₀ 0))
    (hsol_shift : ∀ x : ℝ → E, IsTrajAt f x → ∀ t ≥ 0, sols (x 0) 0 t = x t) :
    (ODE.IsAsymptoticallyStableAtZero sols ∧
      ∀ x₀ : E, ∃ T ≥ 0, ∀ t ≥ T, sols x₀ 0 t = 0) ↔
      ODE.IsAsymptoticallyStableAtZero sols ∧ q < 0 := by
  classical
  constructor
  · rintro ⟨has, hsettle⟩
    refine ⟨has, ?_⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    by_contra hnot
    have hq : 0 ≤ q := not_lt.mp hnot
    obtain ⟨T, hT, hzero⟩ := hsettle w
    have hne := ODE.not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg
      (isStdHomogeneousVectorField_iff_ode.mp hf_hom) hf_cont hq (hsol_fwd w).1
      (fun t ht ↦ (hsol_fwd w).2 t ht.le) (by simpa [hsol_init w] using hw) T hT
    exact hne (hzero T le_rfl)
  · rintro ⟨has, hq⟩
    have hgas : IsGloballyAsymptoticallyStableField f := by
      refine ⟨fun ε hε ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨δ, hδ, hlyap⟩ := (ODE.isAsymptoticallyStableAtZero_iff.mp has).1 0 ε hε
        refine ⟨δ, hδ, fun x hx hx₀ t ht ↦ ?_⟩
        rw [← hsol_shift x hx t ht]
        exact hlyap (x 0) hx₀ t ht
      · have hev : x =ᶠ[atTop] sols (x 0) 0 := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hsol_shift x hx t ht).symm
        exact (has.tendsto_zero (x 0) 0).congr' hev.symm
    obtain ⟨⟨_, hfts⟩, _⟩ := homog_finiteTimeStable_of_asymptotic_neg hf_hom hf_cont hq hgas
    exact ⟨has, fun x₀ ↦ hfts (sols x₀ 0) (hsol_fwd x₀)⟩

/-! ### 3. Lemma 1 (Summation of Fractional Powers) -/

/-- Lower inequality of **Lemma 1** (,
`contineous_main.tex:236–238`): for $0 < p < 1$,
$(\sum_{i=1}^n |x_i|)^p \le \sum_{i=1}^n |x_i|^p$. -/
theorem summationFraction_lower {n : ℕ} (x : Fin n → ℝ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∑ i : Fin n, |x i|) ^ p ≤ ∑ i : Fin n, |x i| ^ p := by
  by_cases hn : n = 0
  · subst hn; simp [hp₀.ne']
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hbound := Fin.sum_abs_rpow_le x hp₀
  have hle1 : (n : ℝ) ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_pos (by linarith)
  rw [max_eq_right hle1, one_mul] at hbound
  exact hbound

/-- Upper inequality of **Lemma 1** (,
`contineous_main.tex:236–238`): for $0 < p < 1$,
$\sum_{i=1}^n |x_i|^p \le n^{1-p} (\sum_{i=1}^n |x_i|)^p$. -/
theorem summationFraction_upper {n : ℕ} (x : Fin n → ℝ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∑ i : Fin n, |x i| ^ p ≤ (n : ℝ) ^ (1 - p) * (∑ i : Fin n, |x i|) ^ p := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero]
    positivity
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hq : 1 ≤ 1 / p := (one_le_div hp₀).mpr hp₁.le
  have hbound := Fin.sum_abs_rpow_le (fun i : Fin n ↦ |x i| ^ p) (one_div_pos.mpr hp₀)
  have hmax : max ((n : ℝ) ^ (1 / p - 1)) 1 = (n : ℝ) ^ (1 / p - 1) :=
    max_eq_left (Real.one_le_rpow hn_pos (sub_nonneg.mpr hq))
  rw [hmax] at hbound
  have hsimp_lhs : (∑ i : Fin n, |(|x i| ^ p)|) = ∑ i : Fin n, |x i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hsimp_rhs : (∑ i : Fin n, |(|x i| ^ p)| ^ (1 / p)) = ∑ i : Fin n, |x i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp₀.ne', Real.rpow_one]
  rw [hsimp_lhs, hsimp_rhs] at hbound
  have hS_nn : 0 ≤ ∑ i : Fin n, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hbound hp₀.le
  rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hn_pos) _)
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
    ← Real.rpow_mul (zero_le_one.trans hn_pos)] at hrp
  have hexp : (1 / p - 1) * p = 1 - p := by
    field_simp [hp₀.ne']
  rwa [hexp] at hrp

/-- **Lemma 1** (, `contineous_main.tex:236–238`):
two-sided summation-fraction bound for $0 < p < 1$. -/
theorem summationFraction {n : ℕ} (x : Fin n → ℝ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∑ i : Fin n, |x i|) ^ p ≤ ∑ i : Fin n, |x i| ^ p ∧
      ∑ i : Fin n, |x i| ^ p ≤ (n : ℝ) ^ (1 - p) * (∑ i : Fin n, |x i|) ^ p :=
  ⟨summationFraction_lower x hp₀ hp₁, summationFraction_upper x hp₀ hp₁⟩

/-! ### 4. Lemma 2 (Symmetric Weighted Signed-Power Identities and `vecSignedPow`) -/

/-- Component-wise signed fractional power $\mathbf{v}^{\alpha}$ for `v : Vec2`:
`vecSignedPow α v k = ODE.signedPow α (v k)`. -/
@[expose] noncomputable def vecSignedPow (α : ℝ) (v : Vec2) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun k ↦ ODE.signedPow α (v k)

theorem vecSignedPow_def (α : ℝ) (v : Vec2) :
    vecSignedPow α v = (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun k ↦ ODE.signedPow α (v k) := rfl

@[simp]
theorem vecSignedPow_apply (α : ℝ) (v : Vec2) (k : Fin 2) :
    vecSignedPow α v k = ODE.signedPow α (v k) := rfl

theorem vecSignedPow_zero (α : ℝ) : vecSignedPow α 0 = 0 := by
  ext k; simp

theorem vecSignedPow_neg (α : ℝ) (v : Vec2) : vecSignedPow α (-v) = -vecSignedPow α v := by
  ext k; simp [abs_neg]

/-- Real inner product `⟪v, vecSignedPow α v⟫_ℝ` equals `∑ k : Fin 2, |v k| ^ (1 + α)`
for `α ≠ -1`. -/
theorem inner_vecSignedPow_eq_sum_abs_rpow {α : ℝ} (hα : α ≠ -1) (v : Vec2) :
    ⟪v, vecSignedPow α v⟫_ℝ = ∑ k : Fin 2, |v k| ^ (1 + α) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, vecSignedPow_apply]
  rw [mul_comm, ODE.mul_signedPow_eq_abs_rpow hα, add_comm α 1]

/-- **Lemma 2(i)** (, `contineous_main.tex:242–245`):
symmetrization identity for symmetric weights `a i j = a j i` and exponent `q / p`. -/
theorem sum_sum_signedPow_mul {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j : Fin n, a i j = a j i) (b c : Fin n → ℝ) {p q : ℕ}
    (_hp : Odd p) (_hq : Odd q) (_hp0 : 0 < p) (_hq0 : 0 < q) :
    ∑ i : Fin n, ∑ j : Fin n, a i j * c i * ODE.signedPow ((q : ℝ) / p) (b i - b j) =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        a i j * (c i - c j) * ODE.signedPow ((q : ℝ) / p) (b i - b j) :=
  Finset.sum_symm_mul_signedPow_sub Finset.univ a (fun i _ j _ ↦ ha i j) b c ((q : ℝ) / p)

/-- **Lemma 2(ii)** (, `contineous_main.tex:246–250`):
self-weighted symmetrization identity yielding `(1/2) * ∑ a_{ij} |b_i - b_j| ^ (1 + q/p)`. -/
theorem sum_sum_signedPow_self {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j : Fin n, a i j = a j i) (b : Fin n → ℝ) {p q : ℕ}
    (_hp : Odd p) (_hq : Odd q) (hp0 : 0 < p) (hq0 : 0 < q) :
    ∑ i : Fin n, ∑ j : Fin n, a i j * b i * ODE.signedPow ((q : ℝ) / p) (b i - b j) =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, a i j * |b i - b j| ^ (1 + (q : ℝ) / p) := by
  have hne : (q : ℝ) / p ≠ -1 := by
    have hpos : (0 : ℝ) < (q : ℝ) / p := div_pos (Nat.cast_pos.mpr hq0) (Nat.cast_pos.mpr hp0)
    linarith
  exact Finset.sum_symm_self_mul_signedPow_sub Finset.univ a (fun i _ j _ ↦ ha i j) b hne

/-- **Lemma 2(iii)** (, `contineous_main.tex:251–254`):
skew-symmetry cancellation for `c ≡ 1`. -/
theorem sum_sum_signedPow_eq_zero {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j : Fin n, a i j = a j i) (b : Fin n → ℝ) {p q : ℕ}
    (_hp : Odd p) (_hq : Odd q) (_hp0 : 0 < p) (_hq0 : 0 < q) :
    ∑ i : Fin n, ∑ j : Fin n, a i j * ODE.signedPow ((q : ℝ) / p) (b i - b j) = 0 :=
  Finset.sum_symm_signedPow_sub_eq_zero Finset.univ a (fun i _ j _ ↦ ha i j) b ((q : ℝ) / p)

/-- **Lemma 2(i), planar inner-product form**: for symmetric weights `a i j = a j i` and
vectors `b c : Fin n → Vec2`,
`∑ i, ∑ j, a i j * ⟪c i, vecSignedPow α (b i - b j)⟫_ℝ` equals
`(1/2) * ∑ i, ∑ j, a i j * ⟪c i - c j, vecSignedPow α (b i - b j)⟫_ℝ`. -/
theorem sum_sum_vecSignedPow_inner {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j : Fin n, a i j = a j i) (b c : Fin n → Vec2) (α : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, a i j * ⟪c i, vecSignedPow α (b i - b j)⟫_ℝ =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, a i j * ⟪c i - c j, vecSignedPow α (b i - b j)⟫_ℝ := by
  have hswap : ∀ k : Fin 2,
      ∑ i : Fin n, ∑ j : Fin n,
        a i j * (c i k) * ODE.signedPow α ((b i - b j) k) =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        a i j * ((c i - c j) k) * ODE.signedPow α ((b i - b j) k) := fun k ↦ by
    simpa [PiLp.sub_apply] using
      Finset.sum_symm_mul_signedPow_sub Finset.univ a (fun i _ j _ ↦ ha i j)
        (fun i ↦ b i k) (fun i ↦ c i k) α
  have h1 : ∀ i j : Fin n, a i j * ⟪c i, vecSignedPow α (b i - b j)⟫_ℝ =
      ∑ k : Fin 2, a i j * c i k * ODE.signedPow α ((b i - b j) k) := by
    intro i j
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, vecSignedPow_apply]
    ring
  have h2 : ∀ i j : Fin n, a i j * ⟪c i - c j, vecSignedPow α (b i - b j)⟫_ℝ =
      ∑ k : Fin 2, a i j * (c i - c j) k * ODE.signedPow α ((b i - b j) k) := by
    intro i j
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, vecSignedPow_apply]
    ring
  simp_rw [h1, h2]
  have hswap3 : ∀ g : Fin n → Fin n → Fin 2 → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2, g i j k) =
        ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n, g i j k := fun g ↦ by
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2, g i j k
        = ∑ i : Fin n, ∑ k : Fin 2, ∑ j : Fin n, g i j k :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n, g i j k := Finset.sum_comm
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2, a i j * c i k * ODE.signedPow α ((b i - b j) k)
      = ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          a i j * c i k * ODE.signedPow α ((b i - b j) k) :=
        hswap3 fun i j k ↦ a i j * c i k * ODE.signedPow α ((b i - b j) k)
    _ = ∑ k : Fin 2, (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
          a i j * (c i - c j) k * ODE.signedPow α ((b i - b j) k) :=
        Finset.sum_congr rfl fun k _ ↦ hswap k
    _ = (1 / 2) * ∑ k : Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          a i j * (c i - c j) k * ODE.signedPow α ((b i - b j) k) := by
        rw [← Finset.mul_sum]
    _ = (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 2,
          a i j * (c i - c j) k * ODE.signedPow α ((b i - b j) k) := by
        congr 1
        exact (hswap3 fun i j k ↦ a i j * (c i - c j) k * ODE.signedPow α ((b i - b j) k)).symm

/-- **Lemma 2(iii), planar vector form**: for symmetric `a i j = a j i` and `b : Fin n → Vec2`,
`∑ i, ∑ j, a i j • vecSignedPow α (b i - b j) = 0`. -/
theorem sum_sum_vecSignedPow_eq_zero {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j : Fin n, a i j = a j i) (b : Fin n → Vec2) (α : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, a i j • vecSignedPow α (b i - b j) = 0 := by
  ext k
  have hsum_apply : ∀ (s : Finset (Fin n)) (g : Fin n → Vec2),
      (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := fun s g ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp [Finset.sum_insert ha, ih]
  rw [PiLp.zero_apply, hsum_apply Finset.univ]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, a i j • vecSignedPow α (b i - b j)) k =
        ∑ j : Fin n, a i j * ODE.signedPow α (b i k - b j k) := fun i ↦ by
    rw [hsum_apply Finset.univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul, vecSignedPow_apply, PiLp.sub_apply]
  simp_rw [hinner]
  exact Finset.sum_symm_signedPow_sub_eq_zero Finset.univ a (fun i _ j _ ↦ ha i j)
    (fun i ↦ b i k) α

end Papers.arxiv_2202_00347
