module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_08621.ProximalFormulations
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Energy Stability and Convergence of Proximal Implicit ODE Solvers

Formalization under standard Lean axioms of Section 3.3 (*Energy stability and convergence*)
and Appendix C (*Missing Proofs*) of Baker et al., *Proximal Implicit ODE Solvers for Accelerating
Learning Neural ODEs* (`arXiv:2204.08621v1`).

## Main declarations

- **Proximal Backward Euler Existence & Energy Stability**
  (`proxBackwardEuler_exists_energy_stable`): for any differentiable, coercive, bounded-below
  potential `F` on a proper real Hilbert space and any step size `s > 0`, there exists a proximal
  backward Euler step `h_next` solving the implicit backward Euler equation
  `h_next = h_k - s • ∇F(h_next)` with energy dissipation
  `(1 / (2s)) ‖h_next - h_k‖² + F(h_next) ≤ F(h_k)` and `F(h_next) ≤ F(h_k)`.
- **Convex Uniqueness** (`strongConvexOn_proxBackwardEulerObj_of_convexOn`,
  `proxBackwardEuler_unique_of_convexOn`): for any convex potential `F` on a real Hilbert space and
  any step size `s > 0`, the proximal objective `proxBackwardEulerObj F s h_k` is `(1 / s)`-strongly
  convex, yielding a unique proximal and implicit backward Euler step.
- **Non-Convex Uniqueness via Hessian Eigenvalue Lower Bounds** (`HasHessianLowerBound`,
  `hasHessianLowerBound_def`, `hasHessianLowerBound_iff`, `hasHessianLowerBound_of_eigenvalues`,
  `strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound`,
  `isProxBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue`,
  `isBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue`,
  `proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue`,
  `proxBackwardEuler_unique_of_matrixEigenvalues`):
  under a uniform Hessian lower bound `λ₁ < 0` (including the real symmetric matrix eigenvalue
  criterion on `EuclideanSpace ℝ (Fin d)`), for any strict step size `0 < s < -1 / λ₁`, the
  proximal objective `proxBackwardEulerObj F s h_k` is `(1/s + λ₁)`-strongly convex, yielding a
  unique backward Euler and proximal backward Euler step.
- **BDF2 and Crank–Nicolson Energy Stability** (`bdf2_energy_stability`,
  `crankNicolson_energy_stability`): existence of proximal `BDF2` and Crank–Nicolson updates with
  their discrete energy-dissipation inequalities for any bounded-below potential and `s > 0`.
- **Asymptotic Stationarity & Subsequence Convergence** (`proxBackwardEuler_seq_step_dissipation`,
  `proxBackwardEuler_seq_sum_sq_le`, `proxBackwardEuler_seq_summable_sq`,
  `proxBackwardEuler_seq_tendsto_step_zero`, `proxBackwardEuler_seq_tendsto_gradient_zero`,
  `proxBackwardEuler_seq_subseq_stationary`,
  `proxBackwardEuler_seq_tendsto_of_isolated_stationary`):
  monotone energy decay, square-summability of step increments, vanishing step size and gradient,
  existence of stationary cluster points, and full sequence convergence to isolated stationary
  points.

## Source correspondence

- `main_arxiv.tex`:
  - Section 3.3 (`Prop. 3.1`, `Eq. (14)`, lines 1134–1156):
    `proxBackwardEuler_exists_energy_stable`,
    `strongConvexOn_proxBackwardEulerObj_of_convexOn`,
    `proxBackwardEuler_unique_of_convexOn`, `HasHessianLowerBound`,
    `hasHessianLowerBound_of_eigenvalues`,
    `strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound`,
    `proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue`,
    `proxBackwardEuler_unique_of_matrixEigenvalues`,
    `bdf2_energy_stability`, `crankNicolson_energy_stability`.
  - Appendix C (`main_arxiv.tex:1596–1635`):
    `strongConvexOn_proxBackwardEulerObj_of_convexOn`,
    `proxBackwardEuler_unique_of_convexOn`,
    `proxBackwardEuler_seq_step_dissipation`, `proxBackwardEuler_seq_sum_sq_le`,
    `proxBackwardEuler_seq_summable_sq`, `proxBackwardEuler_seq_tendsto_step_zero`,
    `proxBackwardEuler_seq_tendsto_gradient_zero`, `proxBackwardEuler_seq_subseq_stationary`,
    `proxBackwardEuler_seq_tendsto_of_isolated_stationary`.

## Formalization Notes

1. **Boundary uniqueness at $s = -1/\lambda_1$ (`main_arxiv.tex:1139, 1604`,
   `arXiv:2204.08621v1`)**: Proposition 3.1 and Appendix C state that for non-convex
   $F(\mathbf{z})$, the backward Euler
   step $\mathbf{h}_{k+1}$ is unique provided $s \le -1/\lambda_1$, where $\lambda_1 < 0$ is the
   smallest eigenvalue of $\nabla^2 F$. At the equality boundary $s = -1/\lambda_1$, the proximal
   objective $G(\mathbf{z}) = \frac{1}{2s}\|\mathbf{z} - \mathbf{h}_k\|^2 + F(\mathbf{z})$ has
   Hessian $\frac{1}{s}\mathbf{I} + \nabla^2 F(\mathbf{z}) \succeq \mathbf{0}$, which is convex
   without necessarily being strictly convex (see
   `counterexample_boundary_uniqueness_at_neg_inv_lambda` in `Counterexamples.lean` for
   $F(z) = \max(|z| - 1, 0)^4 - \frac{1}{2}z^2$ at $s = 1$, $h_k = 0$). Uniqueness holds under
   the strict step-size bound $0 < s < -1/\lambda_1$
   (`strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound`,
   `proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue`,
   `proxBackwardEuler_unique_of_matrixEigenvalues`).
2. **Asymptotic convergence in Appendix C (`main_arxiv.tex:1620–1634`, `arXiv:2204.08621v1`)**:
   The square-summability bound $\sum_{k=1}^N \|\mathbf{h}_k - \mathbf{h}_{k-1}\|^2 \le C$
   implies $\|\mathbf{h}_N - \mathbf{h}_{N-1}\| \to 0$ and $\nabla F(\mathbf{h}_N) \to \mathbf{0}$,
   but does not by itself imply convergence of the full sequence $\{\mathbf{h}_k\}$ without an
   isolation or extra regularity assumption (see
   `counterexample_appendixC_square_summable_increments_diverges` in `Counterexamples.lean`).
   Subsequential stationary limits are proved in `proxBackwardEuler_seq_subseq_stationary`, and
   full-sequence convergence under continuous gradient and an isolated stationary cluster point
   is proved in `proxBackwardEuler_seq_tendsto_of_isolated_stationary`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08621

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace Matrix

/-! ### Private Coercive Minimization & Convexity Helpers -/

section Helpers

private lemma exists_isMinOn_of_continuous_tendsto_cocompact
    {H : Type*} [NormedAddCommGroup H] [ProperSpace H] {G : H → ℝ}
    (hG_cont : Continuous G)
    (hG_coer : Filter.Tendsto G (Filter.cocompact H) Filter.atTop)
    (hG_bdd : BddBelow (Set.range G)) :
    ∃ z : H, IsMinOn G Set.univ z := by
  let m : ℝ := sInf (Set.range G)
  have hev : ∀ᶠ z in Bornology.cobounded H, m + 1 ≤ G z := by
    rw [Metric.cobounded_eq_cocompact]
    exact tendsto_atTop.mp hG_coer (m + 1)
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : H)).mem_iff.mp hev
  let R : ℝ := max r 0
  have hR_nonneg : 0 ≤ R := le_max_right r 0
  have hout : ∀ z : H, z ∉ Metric.closedBall (0 : H) R → m + 1 ≤ G z := by
    intro z hz
    refine hr fun hz' ↦ hz ?_
    exact Metric.closedBall_subset_closedBall (le_max_left r 0) hz'
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : H) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_nonneg) hG_cont.continuousOn
  have hz₀_le_m : G z₀ ≤ m := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    obtain ⟨_, ⟨w, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty G)
      (lt_add_of_pos_right m hδ_pos)
    have hw_lt1 : G w < m + 1 := by linarith [min_le_right ε 1]
    have hw_mem : w ∈ Metric.closedBall (0 : H) R := by
      by_contra hw_not
      exact absurd (hout w hw_not) (not_le_of_gt hw_lt1)
    have hmin_w : G z₀ ≤ G w := hz₀_min hw_mem
    have hδ_le : δ ≤ ε := min_le_left ε 1
    linarith
  exact ⟨z₀, fun z _ ↦ hz₀_le_m.trans (csInf_le hG_bdd (Set.mem_range_self z))⟩

private lemma tendsto_const_mul_norm_sub_sq_add_const_cocompact
    {H : Type*} [NormedAddCommGroup H] [ProperSpace H]
    {a : ℝ} (ha : 0 < a) (h₀ : H) (c : ℝ) :
    Filter.Tendsto (fun z : H ↦ a * ‖z - h₀‖ ^ 2 + c) (Filter.cocompact H) Filter.atTop := by
  have hdist : Filter.Tendsto (fun z : H ↦ ‖z - h₀‖) (Filter.cocompact H) Filter.atTop := by
    simpa [dist_eq_norm] using tendsto_dist_right_cocompact_atTop h₀
  have hsq : Filter.Tendsto (fun z : H ↦ ‖z - h₀‖ ^ 2) (Filter.cocompact H) Filter.atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hdist
  exact (hsq.const_mul_atTop ha).atTop_add tendsto_const_nhds

private lemma bdf2_quad_lower_bound {H : Type*} [NormedAddCommGroup H]
    {s : ℝ} (hs : 0 < s) (h_curr h_prev z : H) :
    (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 - (1 / (2 * s)) * ‖h_curr - h_prev‖ ^ 2 ≤
      (1 / s) * ‖z - h_curr‖ ^ 2 - (1 / (4 * s)) * ‖z - h_prev‖ ^ 2 := by
  have htri : ‖z - h_prev‖ ≤ ‖z - h_curr‖ + ‖h_curr - h_prev‖ :=
    norm_sub_le_norm_sub_add_norm_sub z h_curr h_prev
  have hsq1 : ‖z - h_prev‖ ^ 2 ≤ (‖z - h_curr‖ + ‖h_curr - h_prev‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (‖z - h_curr‖ + ‖h_curr - h_prev‖) ^ 2 ≤
      2 * ‖z - h_curr‖ ^ 2 + 2 * ‖h_curr - h_prev‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z - h_curr‖ - ‖h_curr - h_prev‖)]
  have hmul : (1 / (4 * s)) * ‖z - h_prev‖ ^ 2 ≤
      (1 / (4 * s)) * (2 * ‖z - h_curr‖ ^ 2 + 2 * ‖h_curr - h_prev‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (by positivity)
  have hid1 : (1 / (4 * s)) * (2 * ‖z - h_curr‖ ^ 2 + 2 * ‖h_curr - h_prev‖ ^ 2) =
      (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 + (1 / (2 * s)) * ‖h_curr - h_prev‖ ^ 2 := by
    ring
  have hid2 : (1 / s) * ‖z - h_curr‖ ^ 2 - (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 =
      (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 := by
    ring
  linarith

private lemma crankNicolson_quad_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : ℝ} (hs : 0 < s) (h_k g z : H) :
    (1 / (2 * s)) * ‖z - h_k‖ ^ 2 - (s / 2) * ‖g‖ ^ 2 ≤
      (1 / s) * ‖z - h_k‖ ^ 2 + inner ℝ (z - h_k) g := by
  have hcs : -(‖z - h_k‖ * ‖g‖) ≤ inner ℝ (z - h_k) g :=
    neg_le_of_abs_le (abs_real_inner_le_norm (z - h_k) g)
  have hsq : 0 ≤ (1 / (2 * s)) * (‖z - h_k‖ - s * ‖g‖) ^ 2 := by positivity
  have hid : (1 / s) * ‖z - h_k‖ ^ 2 - ‖z - h_k‖ * ‖g‖ -
      ((1 / (2 * s)) * ‖z - h_k‖ ^ 2 - (s / 2) * ‖g‖ ^ 2) =
      (1 / (2 * s)) * (‖z - h_k‖ - s * ‖g‖) ^ 2 := by
    field_simp; ring
  linarith

private lemma inv_step_add_eigenvalue_pos {lam₁ s : ℝ} (hlam : lam₁ < 0) (hs : 0 < s)
    (hs_lt : s < -1 / lam₁) : 0 < 1 / s + lam₁ := by
  have hneg : 0 < -lam₁ := neg_pos.mpr hlam
  have h1 : s * (-lam₁) < 1 := (lt_div_iff₀ hneg).mp (by simpa [neg_div] using hs_lt)
  have h2 : -lam₁ < 1 / s := (lt_div_iff₀' hs).mpr h1
  linarith

private lemma convexOn_sub_half_mul_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {lam₁ : ℝ} (hF_c2 : ContDiff ℝ 2 F)
    (hF_hess : ∀ z v : H, lam₁ * ‖v‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (gradient F) z) v) v) :
    ConvexOn ℝ Set.univ (fun z : H ↦ F z - (lam₁ / 2) * ‖z‖ ^ 2) := by
  obtain ⟨f', hf'_c1, hf'_deriv⟩ := contDiff_succ_iff_hasFDerivAt.mp hF_c2
  have hF_diff : Differentiable ℝ F := fun x ↦ (hf'_deriv x).differentiableAt
  have hf'_eq : f' = fderiv ℝ F := funext fun x ↦ (hf'_deriv x).fderiv.symm
  have hDF_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hf'_eq ▸ hf'_c1
  have hdual_lin : IsBoundedLinearMap ℝ (fun φ : StrongDual ℝ H ↦ (toDual ℝ H).symm φ) :=
    { map_add := fun x y ↦ map_add (toDual ℝ H).symm x y
      map_smul := fun c x ↦ by simp
      bound := ⟨1, zero_lt_one, fun x ↦ by simp⟩ }
  have hgrad_diff : Differentiable ℝ (gradient F) :=
    hdual_lin.differentiable.comp (hDF_c1.differentiable one_ne_zero)
  let Ψ : H → ℝ := fun z ↦ F z - (lam₁ / 2) * ‖z‖ ^ 2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let v : H := y - x
  let γ : ℝ → H := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ Ψ (γ t)
  let g' : ℝ → ℝ := fun t ↦ inner ℝ (gradient F (γ t) - lam₁ • γ t) v
  let g'' : ℝ → ℝ := fun t ↦ inner ℝ ((fderiv ℝ (gradient F) (γ t)) v) v - lam₁ * ‖v‖ ^ 2
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hΨ_cont : Continuous Ψ :=
    hF_diff.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  have hg_cont : ContinuousOn g Set.univ := (hΨ_cont.comp hγ_cont).continuousOn
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hg_deriv : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt g (g' t) (interior (Set.univ : Set ℝ)) t := by
    intro t _
    have hF_fd : HasFDerivAt F (toDual ℝ H (gradient F (γ t))) (γ t) :=
      (hF_diff (γ t)).hasGradientAt.hasFDerivAt
    have hsq_fd : HasFDerivAt (fun z : H ↦ (lam₁ / 2) * ‖z‖ ^ 2)
        ((lam₁ / 2) • (2 • innerSL ℝ (γ t))) (γ t) :=
      (hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.const_mul (lam₁ / 2)
    have hcomp := (hF_fd.sub hsq_fd).comp_hasDerivAt t (hγ_deriv t)
    refine (hcomp.congr_deriv ?_).hasDerivWithinAt
    simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      toDual_apply_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, g']
    ring
  have hg'_deriv : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt g' (g'' t) (interior (Set.univ : Set ℝ)) t := by
    intro t _
    have hgrad_t : HasDerivAt (fun τ ↦ gradient F (γ τ))
        ((fderiv ℝ (gradient F) (γ t)) v) t :=
      (hgrad_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hsmul_t : HasDerivAt (fun τ ↦ lam₁ • γ τ) (lam₁ • v) t :=
      (hγ_deriv t).const_smul lam₁
    have hinn := (hgrad_t.sub hsmul_t).inner ℝ (hasDerivAt_const t v)
    refine (hinn.congr_deriv ?_).hasDerivWithinAt
    simp only [inner_zero_right, zero_add, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, g'']
  have hg''_nonneg : ∀ t ∈ interior (Set.univ : Set ℝ), 0 ≤ g'' t := fun t _ ↦
    sub_nonneg.mpr (hF_hess (γ t) v)
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ hg_cont hg_deriv hg'_deriv hg''_nonneg
  have hcomb : a • x + b • y = γ b := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']
    dsimp [γ, v]
    module
  have h0 : g 0 = Ψ x := by simp [g, γ]
  have h1 : g 1 = Ψ y := by simp [g, γ, v]
  have hconv_step := hg_conv.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
  rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] at hconv_step
  dsimp [g, Ψ] at hconv_step
  rw [sub_le_iff_le_add] at hconv_step
  simpa [hcomb, smul_eq_mul] using hconv_step

end Helpers

/-! ### Section 3.3: Existence, Uniqueness, and Energy Stability -/

section Section33

/-- Existence and unconditional energy stability of the proximal backward Euler step: on a
proper real Hilbert space, for any
differentiable, coercive, bounded-below potential `F` and any step size `s > 0`, there exists
`h_next` solving both the proximal and implicit backward Euler steps with
`(1 / (2 * s)) * ‖h_next - h_k‖ ^ 2 + F h_next ≤ F h_k` and `F h_next ≤ F h_k`. -/
theorem proxBackwardEuler_exists_energy_stable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h_k : H)
    (hF_diff : Differentiable ℝ F)
    (hF_coercive : Filter.Tendsto F (Filter.cocompact H) Filter.atTop)
    (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : H,
      IsProxBackwardEulerStep F s h_k h_next ∧
      IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h_next ∧
      (1 / (2 * s)) * ‖h_next - h_k‖ ^ 2 + F h_next ≤ F h_k ∧
      F h_next ≤ F h_k := by
  let G : H → ℝ := proxBackwardEulerObj F s h_k
  have hF_le_G : ∀ z : H, F z ≤ G z := fun z ↦ by
    change F z ≤ proxBackwardEulerObj F s h_k z
    rw [proxBackwardEulerObj_def]
    exact le_add_of_nonneg_left (by positivity)
  have hG_cont : Continuous G := by
    have hG_eq : G = fun z : H ↦ (1 / (2 * s)) * ‖z - h_k‖ ^ 2 + F z :=
      funext (proxBackwardEulerObj_def F s h_k)
    rw [hG_eq]
    refine Continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      hF_diff.continuous
  have hG_coer : Filter.Tendsto G (Filter.cocompact H) Filter.atTop :=
    tendsto_atTop_mono hF_le_G hF_coercive
  obtain ⟨C_F, hC_F⟩ := hF_bdd
  have hG_bdd : BddBelow (Set.range G) := by
    refine ⟨C_F, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hC_F (Set.mem_range_self z)).trans (hF_le_G z)
  obtain ⟨h_next, hmin⟩ := exists_isMinOn_of_continuous_tendsto_cocompact hG_cont hG_coer hG_bdd
  have hprox : IsProxBackwardEulerStep F s h_k h_next :=
    (isProxBackwardEulerStep_iff F s h_k h_next).mpr hmin
  have hg : HasGradientAt F (-(-gradient F h_next)) h_next := by
    simpa using (hF_diff h_next).hasGradientAt
  have hbe : IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h_next :=
    isBackwardEulerStep_of_isProxBackwardEulerStep hs.ne' hg hprox
  have hdiss : (1 / (2 * s)) * ‖h_next - h_k‖ ^ 2 + F h_next ≤ F h_k := by
    have hk : proxBackwardEulerObj F s h_k h_next ≤ proxBackwardEulerObj F s h_k h_k :=
      hmin (Set.mem_univ h_k)
    rw [proxBackwardEulerObj_def, proxBackwardEulerObj_def, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add] at hk
    exact hk
  have hdec : F h_next ≤ F h_k := by
    have hnonneg : 0 ≤ (1 / (2 * s)) * ‖h_next - h_k‖ ^ 2 := by positivity
    linarith
  exact ⟨h_next, hprox, hbe, hdiss, hdec⟩

/-- Strong convexity of `proxBackwardEulerObj F s h_k` with modulus `1 / s > 0` when `F` is
convex on a real Hilbert space and `s > 0`. -/
theorem strongConvexOn_proxBackwardEulerObj_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → ℝ} {s : ℝ} (hs : 0 < s) (hF : ConvexOn ℝ Set.univ F) (h_k : H) :
    StrongConvexOn Set.univ (1 / s) (proxBackwardEulerObj F s h_k) := by
  have hm_pos : 0 < 1 / s := one_div_pos.mpr hs
  have hL : ConvexOn ℝ Set.univ
      (fun z : H ↦ -(1 / s) * inner ℝ z h_k + (1 / (2 * s)) * ‖h_k‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    dsimp only
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul]
    have hc : (1 / (2 * s)) * ‖h_k‖ ^ 2 =
        a * ((1 / (2 * s)) * ‖h_k‖ ^ 2) + b * ((1 / (2 * s)) * ‖h_k‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hconv : ConvexOn ℝ Set.univ
      (fun z : H ↦ proxBackwardEulerObj F s h_k z - (1 / s) / 2 * ‖z‖ ^ 2) := by
    refine (hL.add hF).congr fun z _ ↦ ?_
    change -(1 / s) * inner ℝ z h_k + (1 / (2 * s)) * ‖h_k‖ ^ 2 + F z =
      proxBackwardEulerObj F s h_k z - (1 / s) / 2 * ‖z‖ ^ 2
    rw [proxBackwardEulerObj_def, norm_sub_sq_real]
    ring
  rw [strongConvexOn_iff_convex]
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine le_of_mul_le_mul_left ?_ hm_pos
  exact mul_le_mul_of_nonneg_left (hconv.2 hx hy ha hb hab) hm_pos.le

/-- Existence, energy stability, and uniqueness of the proximal and implicit backward Euler step
when `F` is differentiable, convex, coercive, and bounded below on a proper real Hilbert space. -/
theorem proxBackwardEuler_unique_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h_k : H)
    (hF_diff : Differentiable ℝ F)
    (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_coercive : Filter.Tendsto F (Filter.cocompact H) Filter.atTop)
    (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : H,
      IsProxBackwardEulerStep F s h_k h_next ∧
      IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h_next ∧
      F h_next ≤ F h_k ∧
      (∀ z, IsProxBackwardEulerStep F s h_k z → z = h_next) ∧
      (∀ z, IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k z → z = h_next) := by
  obtain ⟨h_next, hprox, hbe, _, hdec⟩ :=
    proxBackwardEuler_exists_energy_stable F hs h_k hF_diff hF_coercive hF_bdd
  have hm_pos : 0 < 1 / s := one_div_pos.mpr hs
  have hsc : StrongConvexOn Set.univ (1 / s) (proxBackwardEulerObj F s h_k) :=
    strongConvexOn_proxBackwardEulerObj_of_convexOn hs hF_conv h_k
  have hstrict : StrictConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k) :=
    hsc.strictConvexOn hm_pos
  have hconv_G : ConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k) :=
    hstrict.convexOn
  have hprox_uniq : ∀ z, IsProxBackwardEulerStep F s h_k z → z = h_next := by
    intro z hz
    by_contra hne
    have hmid := hstrict.2 (Set.mem_univ z) (Set.mem_univ h_next) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle₁ :
        proxBackwardEulerObj F s h_k z ≤
          proxBackwardEulerObj F s h_k ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • h_next) :=
      (isProxBackwardEulerStep_iff F s h_k z).mp hz
        (Set.mem_univ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • h_next))
    have hle₂ : proxBackwardEulerObj F s h_k z ≤ proxBackwardEulerObj F s h_k h_next :=
      (isProxBackwardEulerStep_iff F s h_k z).mp hz (Set.mem_univ h_next)
    have hle₃ : proxBackwardEulerObj F s h_k h_next ≤ proxBackwardEulerObj F s h_k z :=
      (isProxBackwardEulerStep_iff F s h_k h_next).mp hprox (Set.mem_univ z)
    rw [smul_eq_mul, smul_eq_mul] at hmid
    linarith
  have hgrad : ∀ z, HasGradientAt F (-(-gradient F z)) z := fun z ↦ by
    simpa using (hF_diff z).hasGradientAt
  have hbe_uniq : ∀ z, IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k z → z = h_next := by
    intro z hz
    have hz_prox : IsProxBackwardEulerStep F s h_k z :=
      (isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn hs hconv_G hgrad
        (h_k := h_k) (h_next := z)).mpr hz
    exact hprox_uniq z hz_prox
  exact ⟨h_next, hprox, hbe, hdec, hprox_uniq, hbe_uniq⟩

/-- Uniform Hessian lower bound predicate on a real Hilbert space: `F` is `C^2` and
`lam₁ * ‖v‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (gradient F) z) v) v` for all `z, v : H`. -/
@[nolint defsWithUnderscore]
def HasHessianLowerBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H → ℝ) (lam₁ : ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ∀ z v : H, lam₁ * ‖v‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (gradient F) z) v) v

/-- Definitional unfolding of `HasHessianLowerBound`. -/
theorem hasHessianLowerBound_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H → ℝ) (lam₁ : ℝ) :
    HasHessianLowerBound F lam₁ ↔
      ContDiff ℝ 2 F ∧
        ∀ z v : H, lam₁ * ‖v‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (gradient F) z) v) v := by
  exact Iff.rfl

/-- Characterization of `HasHessianLowerBound`. -/
@[simp] theorem hasHessianLowerBound_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → ℝ) (lam₁ : ℝ) :
    HasHessianLowerBound F lam₁ ↔
      ContDiff ℝ 2 F ∧
        ∀ z v : H, lam₁ * ‖v‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (gradient F) z) v) v := by
  exact Iff.rfl

/-- Spectral bridge on `EuclideanSpace ℝ (Fin d)`: if `F` is `C^2` and its Hessian matrix `Hmat z`
is symmetric with all eigenvalues bounded below by `lam₁`, then `HasHessianLowerBound F lam₁`. -/
theorem hasHessianLowerBound_of_eigenvalues
    {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {lam₁ : ℝ}
    (hF_c2 : ContDiff ℝ 2 F)
    (Hmat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : ∀ z, (Hmat z).IsHermitian)
    (hH_eq : ∀ z v, (fderiv ℝ (gradient F) z) v = WithLp.toLp 2 ((Hmat z) *ᵥ v.ofLp))
    (hH_eig : ∀ z (i : Fin d), lam₁ ≤ (hH_symm z).eigenvalues i) :
    HasHessianLowerBound F lam₁ := by
  refine ⟨hF_c2, fun z v ↦ ?_⟩
  rw [hH_eq z v]
  let A : Matrix (Fin d) (Fin d) ℝ := Hmat z
  have hA : A.IsHermitian := hH_symm z
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := hA.eigenvectorBasis
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanLin A
  have hTv : WithLp.toLp 2 (A *ᵥ v.ofLp) = T v := (Matrix.toLpLin_apply 2 2 A v).symm
  have hT_eig : ∀ j : Fin d, T (b j) = hA.eigenvalues j • b j := fun j ↦ by
    apply PiLp.ext
    intro i
    have hmul := congrFun (hA.mulVec_eigenvectorBasis j) i
    simpa [T, Matrix.toLpLin_apply, b] using hmul
  have hv_sum : v = ∑ j : Fin d, b.repr v j • b j := (b.sum_repr v).symm
  have hTv_sum : T v = ∑ j : Fin d, (hA.eigenvalues j * b.repr v j) • b j := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hT_eig j, smul_smul, mul_comm]
  have hrepr_Tv : ∀ j : Fin d, b.repr (T v) j = hA.eigenvalues j * b.repr v j := by
    intro j
    rw [hTv_sum, map_sum]
    simp [b.repr_self, smul_eq_mul, Pi.single_apply]
  have hinn_eq : inner ℝ (WithLp.toLp 2 (A *ᵥ v.ofLp)) v =
      ∑ j : Fin d, hA.eigenvalues j * (b.repr v j) ^ 2 := by
    rw [hTv, ← b.repr.inner_map_map (T v) v, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hrepr_Tv j]
    ring
  have hnorm_eq : lam₁ * ‖v‖ ^ 2 = ∑ j : Fin d, lam₁ * (b.repr v j) ^ 2 := by
    rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinn_eq, hnorm_eq]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hH_eig z j) (sq_nonneg _)

/-- Strong convexity of `proxBackwardEulerObj F s h_k` with modulus `1 / s + lam₁ > 0` under a
uniform Hessian lower bound `lam₁ < 0` and strict step size `0 < s < -1 / lam₁`. -/
theorem strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {lam₁ s : ℝ} (hF : HasHessianLowerBound F lam₁)
    (hlam : lam₁ < 0) (hs : 0 < s) (hs_lt : s < -1 / lam₁) (h_k : H) :
    StrongConvexOn Set.univ (1 / s + lam₁) (proxBackwardEulerObj F s h_k) := by
  have hm_pos : 0 < 1 / s + lam₁ := inv_step_add_eigenvalue_pos hlam hs hs_lt
  have hΨ : ConvexOn ℝ Set.univ (fun z : H ↦ F z - (lam₁ / 2) * ‖z‖ ^ 2) :=
    convexOn_sub_half_mul_norm_sq hF.1 hF.2
  have hL : ConvexOn ℝ Set.univ
      (fun z : H ↦ -(1 / s) * inner ℝ z h_k + (1 / (2 * s)) * ‖h_k‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    dsimp only
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul]
    have hc : (1 / (2 * s)) * ‖h_k‖ ^ 2 =
        a * ((1 / (2 * s)) * ‖h_k‖ ^ 2) + b * ((1 / (2 * s)) * ‖h_k‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hconv : ConvexOn ℝ Set.univ
      (fun z : H ↦ proxBackwardEulerObj F s h_k z - (1 / s + lam₁) / 2 * ‖z‖ ^ 2) := by
    refine (hΨ.add hL).congr fun z _ ↦ ?_
    change F z - (lam₁ / 2) * ‖z‖ ^ 2 +
        (-(1 / s) * inner ℝ z h_k + (1 / (2 * s)) * ‖h_k‖ ^ 2) =
      proxBackwardEulerObj F s h_k z - (1 / s + lam₁) / 2 * ‖z‖ ^ 2
    rw [proxBackwardEulerObj_def, norm_sub_sq_real]
    ring
  rw [strongConvexOn_iff_convex]
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine le_of_mul_le_mul_left ?_ hm_pos
  exact mul_le_mul_of_nonneg_left (hconv.2 hx hy ha hb hab) hm_pos.le

/-- Pairwise uniqueness of proximal backward Euler steps for `0 < s < -1 / lam₁`. -/
theorem isProxBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {lam₁ s : ℝ} (hF : HasHessianLowerBound F lam₁)
    (hlam : lam₁ < 0) (hs : 0 < s) (hs_lt : s < -1 / lam₁) (h_k h₁ h₂ : H)
    (hprox₁ : IsProxBackwardEulerStep F s h_k h₁)
    (hprox₂ : IsProxBackwardEulerStep F s h_k h₂) : h₁ = h₂ := by
  have hm_pos : 0 < 1 / s + lam₁ := inv_step_add_eigenvalue_pos hlam hs hs_lt
  have hstrict : StrictConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k) :=
    (strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound
      hF hlam hs hs_lt h_k).strictConvexOn hm_pos
  by_contra hne
  have hmid := hstrict.2 (Set.mem_univ h₁) (Set.mem_univ h₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ :
      proxBackwardEulerObj F s h_k h₁ ≤
        proxBackwardEulerObj F s h_k ((1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂) :=
    (isProxBackwardEulerStep_iff F s h_k h₁).mp hprox₁
      (Set.mem_univ ((1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂))
  have hle₂ : proxBackwardEulerObj F s h_k h₁ ≤ proxBackwardEulerObj F s h_k h₂ :=
    (isProxBackwardEulerStep_iff F s h_k h₁).mp hprox₁ (Set.mem_univ h₂)
  have hle₃ : proxBackwardEulerObj F s h_k h₂ ≤ proxBackwardEulerObj F s h_k h₁ :=
    (isProxBackwardEulerStep_iff F s h_k h₂).mp hprox₂ (Set.mem_univ h₁)
  rw [smul_eq_mul, smul_eq_mul] at hmid
  linarith

/-- Pairwise uniqueness of implicit backward Euler steps for `0 < s < -1 / lam₁`. -/
theorem isBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {lam₁ s : ℝ} (hF : HasHessianLowerBound F lam₁)
    (hlam : lam₁ < 0) (hs : 0 < s) (hs_lt : s < -1 / lam₁) (h_k h₁ h₂ : H)
    (hbe₁ : IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h₁)
    (hbe₂ : IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h₂) : h₁ = h₂ := by
  have hm_pos : 0 < 1 / s + lam₁ := inv_step_add_eigenvalue_pos hlam hs hs_lt
  have hconv : ConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k) :=
    strongConvexOn_zero.mp
      ((strongConvexOn_proxBackwardEulerObj_of_hasHessianLowerBound
        hF hlam hs hs_lt h_k).mono hm_pos.le)
  have hF_diff : Differentiable ℝ F := hF.1.differentiable (by decide)
  have hgrad : ∀ z, HasGradientAt F (-(-gradient F z)) z := fun z ↦ by
    simpa using (hF_diff z).hasGradientAt
  have hiff := fun z ↦ isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn hs hconv hgrad
    (h_k := h_k) (h_next := z)
  exact isProxBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue hF hlam hs hs_lt h_k h₁ h₂
    ((hiff h₁).mpr hbe₁) ((hiff h₂).mpr hbe₂)

/-- Existence, energy stability, and uniqueness of the backward Euler and proximal backward Euler
update for non-convex potentials under the repaired strict step-size bound `0 < s < -1 / lam₁`. -/
theorem proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {F : H → ℝ} {lam₁ s : ℝ} (hF : HasHessianLowerBound F lam₁)
    (hlam : lam₁ < 0) (hs : 0 < s) (hs_lt : s < -1 / lam₁) (h_k : H)
    (hF_coercive : Filter.Tendsto F (Filter.cocompact H) Filter.atTop)
    (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : H,
      IsProxBackwardEulerStep F s h_k h_next ∧
      IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h_next ∧
      F h_next ≤ F h_k ∧
      (∀ z, IsProxBackwardEulerStep F s h_k z → z = h_next) ∧
      (∀ z, IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k z → z = h_next) := by
  obtain ⟨h_next, hprox, hbe, _, hdec⟩ :=
    proxBackwardEuler_exists_energy_stable F hs h_k (hF.1.differentiable (by decide))
      hF_coercive hF_bdd
  refine ⟨h_next, hprox, hbe, hdec, ?_, ?_⟩
  · exact fun z hz ↦
      isProxBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue
        hF hlam hs hs_lt h_k z h_next hz hprox
  · exact fun z hz ↦
      isBackwardEulerStep_unique_of_lt_neg_inv_eigenvalue
        hF hlam hs hs_lt h_k z h_next hz hbe

/-- Finite-dimensional Euclidean specialization of
`proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue` stated directly in terms of the symmetric
Hessian matrix eigenvalues. -/
theorem proxBackwardEuler_unique_of_matrixEigenvalues
    {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {lam₁ s : ℝ}
    (hF_c2 : ContDiff ℝ 2 F)
    (Hmat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : ∀ z, (Hmat z).IsHermitian)
    (hH_eq : ∀ z v, (fderiv ℝ (gradient F) z) v = WithLp.toLp 2 ((Hmat z) *ᵥ v.ofLp))
    (hH_eig : ∀ z (i : Fin d), lam₁ ≤ (hH_symm z).eigenvalues i)
    (hlam : lam₁ < 0) (hs : 0 < s) (hs_lt : s < -1 / lam₁)
    (h_k : EuclideanSpace ℝ (Fin d))
    (hF_coercive : Filter.Tendsto F (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop)
    (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : EuclideanSpace ℝ (Fin d),
      IsProxBackwardEulerStep F s h_k h_next ∧
      IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k h_next ∧
      F h_next ≤ F h_k ∧
      (∀ z, IsProxBackwardEulerStep F s h_k z → z = h_next) ∧
      (∀ z, IsBackwardEulerStep (fun z ↦ -gradient F z) s h_k z → z = h_next) :=
  proxBackwardEuler_unique_of_lt_neg_inv_eigenvalue
    (hasHessianLowerBound_of_eigenvalues hF_c2 Hmat hH_symm hH_eq hH_eig)
    hlam hs hs_lt h_k hF_coercive hF_bdd

/-- Existence and modified energy stability of the proximal `BDF2` step for any continuous,
bounded-below potential `F` and any step size `s > 0`:
`F h_next + ‖h_next - h_curr‖ ^ 2 / (4 * s) ≤ F h_curr + ‖h_curr - h_prev‖ ^ 2 / (4 * s)`. -/
theorem bdf2_energy_stability
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h_prev h_curr : H)
    (hF_cont : Continuous F) (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : H,
      IsProxBdf2Step F s h_curr h_prev h_next ∧
      (Differentiable ℝ F → IsBdf2Step (fun z ↦ -gradient F z) s h_curr h_prev h_next) ∧
      F h_next + ‖h_next - h_curr‖ ^ 2 / (4 * s) ≤
        F h_curr + ‖h_curr - h_prev‖ ^ 2 / (4 * s) := by
  let G : H → ℝ := proxBdf2Obj F s h_curr h_prev
  have hG_cont : Continuous G := by
    have hG_eq : G = fun z : H ↦
        (1 / s) * ‖z - h_curr‖ ^ 2 - (1 / (4 * s)) * ‖z - h_prev‖ ^ 2 + F z :=
      funext (proxBdf2Obj_def F s h_curr h_prev)
    rw [hG_eq]
    refine Continuous.add (Continuous.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))) hF_cont
  obtain ⟨C_F, hC_F⟩ := hF_bdd
  have hG_lb : ∀ z : H,
      (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 + (C_F - (1 / (2 * s)) * ‖h_curr - h_prev‖ ^ 2) ≤ G z := by
    intro z
    have hq := bdf2_quad_lower_bound hs h_curr h_prev z
    have hF_z : C_F ≤ F z := hC_F (Set.mem_range_self z)
    change _ ≤ proxBdf2Obj F s h_curr h_prev z
    rw [proxBdf2Obj_def]
    linarith
  have hG_coer : Filter.Tendsto G (Filter.cocompact H) Filter.atTop :=
    tendsto_atTop_mono hG_lb
      (tendsto_const_mul_norm_sub_sq_add_const_cocompact (by positivity) h_curr _)
  have hG_bdd : BddBelow (Set.range G) := by
    refine ⟨C_F - (1 / (2 * s)) * ‖h_curr - h_prev‖ ^ 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hnonneg : 0 ≤ (1 / (2 * s)) * ‖z - h_curr‖ ^ 2 := by positivity
    linarith [hG_lb z]
  obtain ⟨h_next, hmin⟩ := exists_isMinOn_of_continuous_tendsto_cocompact hG_cont hG_coer hG_bdd
  have hprox : IsProxBdf2Step F s h_curr h_prev h_next :=
    (isProxBdf2Step_iff F s h_curr h_prev h_next).mpr hmin
  refine ⟨h_next, hprox, fun hF_diff ↦ ?_, ?_⟩
  · exact isBdf2Step_of_isProxBdf2Step hs.ne'
      (by simpa using (hF_diff h_next).hasGradientAt) hprox
  · have hk : proxBdf2Obj F s h_curr h_prev h_next ≤ proxBdf2Obj F s h_curr h_prev h_curr :=
      hmin (Set.mem_univ h_curr)
    have hq := bdf2_quad_lower_bound hs h_curr h_prev h_next
    have hq_quarter :
        ‖h_next - h_curr‖ ^ 2 / (4 * s) ≤ (1 / (2 * s)) * ‖h_next - h_curr‖ ^ 2 := by
      have hdiff : (1 / (2 * s)) * ‖h_next - h_curr‖ ^ 2 - ‖h_next - h_curr‖ ^ 2 / (4 * s) =
          (1 / (4 * s)) * ‖h_next - h_curr‖ ^ 2 := by
        ring
      have hnonneg : 0 ≤ (1 / (4 * s)) * ‖h_next - h_curr‖ ^ 2 := by positivity
      linarith
    rw [proxBdf2Obj_def, proxBdf2Obj_def, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_sub] at hk
    have hhalf : (1 / (2 * s)) * ‖h_curr - h_prev‖ ^ 2 =
        (1 / (4 * s)) * ‖h_curr - h_prev‖ ^ 2 + (1 / (4 * s)) * ‖h_curr - h_prev‖ ^ 2 := by
      ring
    have hprev_div : ‖h_curr - h_prev‖ ^ 2 / (4 * s) = (1 / (4 * s)) * ‖h_curr - h_prev‖ ^ 2 := by
      ring
    linarith

/-- Existence and energy inequality of the proximal Crank–Nicolson step for
any differentiable, bounded-below potential `F` and any step size `s > 0`:
`F h_next + inner ℝ (h_next - h_k) (gradient F h_k) ≤ F h_k`. -/
theorem crankNicolson_energy_stability
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h_k : H)
    (hF_diff : Differentiable ℝ F) (hF_bdd : BddBelow (Set.range F)) :
    ∃ h_next : H,
      IsProxCrankNicolsonStep F s h_k h_next ∧
      IsCrankNicolsonStep (fun z ↦ -gradient F z) s h_k h_next ∧
      F h_next + inner ℝ (h_next - h_k) (gradient F h_k) ≤ F h_k := by
  let G : H → ℝ := proxCrankNicolsonObj F s h_k
  have hG_cont : Continuous G := by
    have hG_eq : G = fun z : H ↦
        (1 / s) * ‖z - h_k‖ ^ 2 + F z + inner ℝ (z - h_k) (gradient F h_k) :=
      funext (proxCrankNicolsonObj_def F s h_k)
    rw [hG_eq]
    refine Continuous.add (Continuous.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      hF_diff.continuous)
      ((continuous_id.sub continuous_const).inner continuous_const)
  obtain ⟨C_F, hC_F⟩ := hF_bdd
  have hG_lb : ∀ z : H,
      (1 / (2 * s)) * ‖z - h_k‖ ^ 2 + (C_F - (s / 2) * ‖gradient F h_k‖ ^ 2) ≤ G z := by
    intro z
    have hq := crankNicolson_quad_lower_bound hs h_k (gradient F h_k) z
    have hF_z : C_F ≤ F z := hC_F (Set.mem_range_self z)
    change _ ≤ proxCrankNicolsonObj F s h_k z
    rw [proxCrankNicolsonObj_def]
    linarith
  have hG_coer : Filter.Tendsto G (Filter.cocompact H) Filter.atTop :=
    tendsto_atTop_mono hG_lb
      (tendsto_const_mul_norm_sub_sq_add_const_cocompact (by positivity) h_k _)
  have hG_bdd : BddBelow (Set.range G) := by
    refine ⟨C_F - (s / 2) * ‖gradient F h_k‖ ^ 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hnonneg : 0 ≤ (1 / (2 * s)) * ‖z - h_k‖ ^ 2 := by positivity
    linarith [hG_lb z]
  obtain ⟨h_next, hmin⟩ := exists_isMinOn_of_continuous_tendsto_cocompact hG_cont hG_coer hG_bdd
  have hprox : IsProxCrankNicolsonStep F s h_k h_next :=
    (isProxCrankNicolsonStep_iff F s h_k h_next).mpr hmin
  have hgk : HasGradientAt F (-(-gradient F h_k)) h_k := by
    simpa using (hF_diff h_k).hasGradientAt
  have hgnext : HasGradientAt F (-(-gradient F h_next)) h_next := by
    simpa using (hF_diff h_next).hasGradientAt
  have hcn : IsCrankNicolsonStep (fun z ↦ -gradient F z) s h_k h_next :=
    isCrankNicolsonStep_of_isProxCrankNicolsonStep hs.ne' hgk hgnext hprox
  have hineq : F h_next + inner ℝ (h_next - h_k) (gradient F h_k) ≤ F h_k := by
    have hk : proxCrankNicolsonObj F s h_k h_next ≤ proxCrankNicolsonObj F s h_k h_k :=
      hmin (Set.mem_univ h_k)
    rw [proxCrankNicolsonObj_def, proxCrankNicolsonObj_def, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, inner_zero_left, add_zero] at hk
    have hnonneg : 0 ≤ (1 / s) * ‖h_next - h_k‖ ^ 2 := by positivity
    linarith
  exact ⟨h_next, hprox, hcn, hineq⟩

end Section33

/-! ### Appendix C: Sequence Dissipation, Asymptotic Stationarity, and Convergence -/

section AppendixC

/-- One-step energy dissipation and monotone energy decrease along a proximal backward Euler
sequence. -/
theorem proxBackwardEuler_seq_step_dissipation
    {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h : ℕ → H)
    (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1))) :
    (∀ k, (1 / (2 * s)) * ‖h (k + 1) - h k‖ ^ 2 + F (h (k + 1)) ≤ F (h k)) ∧
      Antitone (F ∘ h) := by
  have hdiss : ∀ k, (1 / (2 * s)) * ‖h (k + 1) - h k‖ ^ 2 + F (h (k + 1)) ≤ F (h k) := by
    intro k
    have hk : proxBackwardEulerObj F s (h k) (h (k + 1)) ≤
        proxBackwardEulerObj F s (h k) (h k) :=
      ((isProxBackwardEulerStep_iff F s (h k) (h (k + 1))).mp (hstep k)) (Set.mem_univ (h k))
    rw [proxBackwardEulerObj_def, proxBackwardEulerObj_def, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add] at hk
    exact hk
  refine ⟨hdiss, antitone_nat_of_succ_le fun k ↦ ?_⟩
  change F (h (k + 1)) ≤ F (h k)
  have hnonneg : 0 ≤ (1 / (2 * s)) * ‖h (k + 1) - h k‖ ^ 2 := by positivity
  linarith [hdiss k]

/-- Telescoping bound on the sum of squared step sizes along a proximal backward Euler sequence:
`∑ k ∈ Finset.range N, ‖h (k + 1) - h k‖ ^ 2 ≤ 2 * s * (F (h 0) - F (h N))`. -/
theorem proxBackwardEuler_seq_sum_sq_le
    {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h : ℕ → H)
    (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1))) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖h (k + 1) - h k‖ ^ 2 ≤ 2 * s * (F (h 0) - F (h N)) := by
  have hdiss := (proxBackwardEuler_seq_step_dissipation F hs h hstep).1
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : ‖h (N + 1) - h N‖ ^ 2 ≤ 2 * s * (F (h N) - F (h (N + 1))) := by
      have hmul := mul_le_mul_of_nonneg_left (hdiss N) (by positivity : 0 ≤ 2 * s)
      have hid : 2 * s * ((1 / (2 * s)) * ‖h (N + 1) - h N‖ ^ 2 + F (h (N + 1))) =
          ‖h (N + 1) - h N‖ ^ 2 + 2 * s * F (h (N + 1)) := by
        field_simp
      linarith
    linarith

/-- Square-summability of step increments along a proximal backward Euler sequence when `F` is
bounded below. -/
theorem proxBackwardEuler_seq_summable_sq
    {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h : ℕ → H)
    (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1)))
    (hF_bdd : BddBelow (Set.range F)) :
    Summable (fun k ↦ ‖h (k + 1) - h k‖ ^ 2) := by
  obtain ⟨C_F, hC_F⟩ := hF_bdd
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := 2 * s * (F (h 0) - C_F)) fun N ↦ ?_
  have hsum := proxBackwardEuler_seq_sum_sq_le F hs h hstep N
  have hN : C_F ≤ F (h N) := hC_F (Set.mem_range_self (h N))
  nlinarith

/-- Asymptotic vanishing of step increments `‖h (k + 1) - h k‖ → 0`. -/
theorem proxBackwardEuler_seq_tendsto_step_zero
    {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h : ℕ → H)
    (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1)))
    (hF_bdd : BddBelow (Set.range F)) :
    Filter.Tendsto (fun k ↦ ‖h (k + 1) - h k‖) Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun k ↦ ‖h (k + 1) - h k‖ ^ 2) Filter.atTop (𝓝 0) :=
    (proxBackwardEuler_seq_summable_sq F hs h hstep hF_bdd).tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k ↦ √(‖h (k + 1) - h k‖ ^ 2)) Filter.atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Asymptotic vanishing of gradients `gradient F (h (k + 1)) → 0`. -/
theorem proxBackwardEuler_seq_tendsto_gradient_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (hF_diff : Differentiable ℝ F) (h : ℕ → H)
    (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1)))
    (hF_bdd : BddBelow (Set.range F)) :
    Filter.Tendsto (fun k ↦ gradient F (h (k + 1))) Filter.atTop (𝓝 0) := by
  have hstep0 := proxBackwardEuler_seq_tendsto_step_zero F hs h hstep hF_bdd
  have hnorm : Filter.Tendsto (fun k ↦ ‖gradient F (h (k + 1))‖) Filter.atTop (𝓝 0) := by
    have hmul :
        Filter.Tendsto (fun k ↦ (1 / s) * ‖h (k + 1) - h k‖) Filter.atTop (𝓝 ((1 / s) * 0)) :=
      hstep0.const_mul (1 / s)
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    have hbe : IsBackwardEulerStep (fun z ↦ -gradient F z) s (h k) (h (k + 1)) :=
      isBackwardEulerStep_of_isProxBackwardEulerStep hs.ne'
        (by simpa using (hF_diff (h (k + 1))).hasGradientAt) (hstep k)
    have heq : h (k + 1) = h k + s • (-gradient F (h (k + 1))) :=
      (isBackwardEulerStep_iff _ _ _ _).mp hbe
    have hgrad_eq : gradient F (h (k + 1)) = (-(1 / s)) • (h (k + 1) - h k) := by
      have hsub : h (k + 1) - h k = -(s • gradient F (h (k + 1))) := by
        conv_lhs => rw [heq]
        rw [smul_neg, add_sub_cancel_left]
      rw [hsub, smul_neg, neg_smul, neg_neg, smul_smul, one_div_mul_cancel hs.ne', one_smul]
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Existence of a stationary subsequential limit for any proximal backward Euler sequence on a
proper real Hilbert space when `F` is coercive and `gradient F` is continuous. -/
theorem proxBackwardEuler_seq_subseq_stationary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (hF_diff : Differentiable ℝ F)
    (hF_grad_cont : Continuous (gradient F))
    (hF_coercive : Filter.Tendsto F (Filter.cocompact H) Filter.atTop)
    (h : ℕ → H) (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1))) :
    ∃ hStar : H, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (h ∘ φ) Filter.atTop (𝓝 hStar) ∧ gradient F hStar = 0 := by
  obtain ⟨zMin, hzMin⟩ := hF_diff.continuous.exists_forall_le hF_coercive
  have hF_bdd : BddBelow (Set.range F) := ⟨F zMin, Set.forall_mem_range.mpr hzMin⟩
  have hanti : Antitone (F ∘ h) := (proxBackwardEuler_seq_step_dissipation F hs h hstep).2
  have hev : ∀ᶠ z in Bornology.cobounded H, F (h 0) + 1 ≤ F z := by
    rw [Metric.cobounded_eq_cocompact]
    exact tendsto_atTop.mp hF_coercive (F (h 0) + 1)
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : H)).mem_iff.mp hev
  let R : ℝ := max r 0
  have hmem : ∀ k : ℕ, h k ∈ Metric.closedBall (0 : H) R := by
    intro k
    by_contra hk_not
    have hk_not' : h k ∉ Metric.closedBall (0 : H) r := fun hk' ↦
      hk_not (Metric.closedBall_subset_closedBall (le_max_left r 0) hk')
    have hk_ge : F (h 0) + 1 ≤ F (h k) := hr hk_not'
    have hk_le : F (h k) ≤ F (h 0) := hanti (Nat.zero_le k)
    linarith
  obtain ⟨hStar, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : H) R).isSeqCompact hmem
  have hstep0 := (proxBackwardEuler_seq_tendsto_step_zero F hs h hstep hF_bdd).comp
    hφ_mono.tendsto_atTop
  have hstep0_vec : Filter.Tendsto (fun j ↦ h (φ j + 1) - h (φ j)) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hstep0
  have hsucc_lim : Filter.Tendsto (fun j ↦ h (φ j + 1)) Filter.atTop (𝓝 hStar) := by
    have hadd := hφ_lim.add hstep0_vec
    rw [add_zero] at hadd
    refine hadd.congr fun j ↦ ?_
    simp [Function.comp_apply]
  have hgrad_lim1 : Filter.Tendsto (fun j ↦ gradient F (h (φ j + 1))) Filter.atTop
      (𝓝 (gradient F hStar)) :=
    (hF_grad_cont.tendsto hStar).comp hsucc_lim
  have hgrad_lim2 : Filter.Tendsto (fun j ↦ gradient F (h (φ j + 1))) Filter.atTop (𝓝 0) :=
    (proxBackwardEuler_seq_tendsto_gradient_zero F hs hF_diff h hstep hF_bdd).comp
      hφ_mono.tendsto_atTop
  exact ⟨hStar, φ, hφ_mono, hφ_lim, tendsto_nhds_unique hgrad_lim1 hgrad_lim2⟩

/-- Full sequence convergence to an isolated stationary cluster point for proximal backward Euler
on a proper real Hilbert space (Appendix C, `main_arxiv.tex:1620–1634`).
Full-sequence convergence requires the additional isolation and gradient-continuity hypotheses
(`hiso`, `hF_grad_cont`) beyond the square-summable-increment deduction in Appendix C; see
`counterexample_appendixC_square_summable_increments_diverges` in `Counterexamples.lean`. -/
theorem proxBackwardEuler_seq_tendsto_of_isolated_stationary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (hF_diff : Differentiable ℝ F)
    (hF_grad_cont : Continuous (gradient F))
    (hF_coercive : Filter.Tendsto F (Filter.cocompact H) Filter.atTop)
    (h : ℕ → H) (hstep : ∀ k, IsProxBackwardEulerStep F s (h k) (h (k + 1)))
    (hStar : H) (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (h ∘ φ) Filter.atTop (𝓝 hStar))
    (hiso : ∃ r > 0, ∀ z ∈ Metric.ball hStar r, gradient F z = 0 → z = hStar) :
    Filter.Tendsto h Filter.atTop (𝓝 hStar) := by
  obtain ⟨zMin, hzMin⟩ := hF_diff.continuous.exists_forall_le hF_coercive
  have hF_bdd : BddBelow (Set.range F) := ⟨F zMin, Set.forall_mem_range.mpr hzMin⟩
  have hstep0 := proxBackwardEuler_seq_tendsto_step_zero F hs h hstep hF_bdd
  have hgrad0 := proxBackwardEuler_seq_tendsto_gradient_zero F hs hF_diff h hstep hF_bdd
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hsub
  obtain ⟨r, hr_pos, hr_iso⟩ := hiso
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hε_freq⟩ := hnot
  let δ : ℝ := min ε (r / 3)
  have hδ_pos : 0 < δ := lt_min hε_pos (by positivity)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_lt_r : 2 * δ < r := by
    have h1 : δ ≤ r / 3 := min_le_right _ _
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep0 δ hδ_pos
  have hex : ∀ n : ℕ, ∃ k ≥ n, δ ≤ dist (h (k + 1)) hStar ∧ dist (h (k + 1)) hStar < 2 * δ := by
    intro n
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ_pos
    let j : ℕ := max J (max n N₀)
    let a : ℕ := φ j
    have ha_ge_n : n ≤ a := (le_max_left n N₀).trans ((le_max_right J _).trans (hφ_mono.id_le j))
    have ha_ge_N₀ : N₀ ≤ a := (le_max_right n N₀).trans ((le_max_right J _).trans (hφ_mono.id_le j))
    have ha_lt : dist (h a) hStar < δ := hJ j (le_max_left J _)
    obtain ⟨b, hb_ge, hb_eps⟩ := hε_freq (a + 1)
    have hb_δ : δ ≤ dist (h b) hStar := hδ_le_ε.trans hb_eps
    let S : Finset ℕ := (Finset.Icc a b).filter (fun m ↦ δ ≤ dist (h m) hStar)
    have hb_mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hb_δ⟩
    let m₀ : ℕ := S.min' ⟨b, hb_mem⟩
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S ⟨b, hb_mem⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hm₀_mem
    have hm₀_ne : m₀ ≠ a := by
      intro hma
      rw [hma] at hm₀_mem
      linarith
    have ha_lt_m₀ : a < m₀ := lt_of_le_of_ne hm₀_mem.1.1 hm₀_ne.symm
    let k : ℕ := m₀ - 1
    have hk_succ : k + 1 = m₀ := Nat.sub_add_cancel (by omega)
    have ha_le_k : a ≤ k := by omega
    have hk_not_mem : k ∉ S := fun hk_mem ↦ by
      have hle := Finset.min'_le S k hk_mem
      change m₀ ≤ k at hle
      omega
    have hk_lt : dist (h k) hStar < δ := by
      by_contra hk_ge
      push Not at hk_ge
      exact hk_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_le_k, by omega⟩, hk_ge⟩)
    have hstep_k : dist (h (k + 1)) (h k) < δ := by
      have hk_N₀ : N₀ ≤ k := ha_ge_N₀.trans ha_le_k
      have hdk := hN₀ k hk_N₀
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), dist_eq_norm] using hdk
    have htri : dist (h (k + 1)) hStar < 2 * δ := by
      calc dist (h (k + 1)) hStar ≤ dist (h (k + 1)) (h k) + dist (h k) hStar :=
            dist_triangle (h (k + 1)) (h k) hStar
        _ < δ + δ := add_lt_add hstep_k hk_lt
        _ = 2 * δ := by ring
    refine ⟨k, ha_ge_n.trans ha_le_k, ?_, htri⟩
    rw [hk_succ]
    exact hm₀_mem.2
  choose next hnext_ge hnext_P using hex
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
    change ψ j < next (ψ j + 1)
    exact Nat.lt_of_succ_le (hnext_ge (ψ j + 1))
  have hψ_P : ∀ j : ℕ, δ ≤ dist (h (ψ j + 1)) hStar ∧ dist (h (ψ j + 1)) hStar < 2 * δ := by
    intro j
    cases j with
    | zero => exact hnext_P 0
    | succ j => exact hnext_P (ψ j + 1)
  have hmem_ball : ∀ j : ℕ, h (ψ j + 1) ∈ Metric.closedBall hStar (2 * δ) :=
    fun j ↦ (hψ_P j).2.le
  obtain ⟨w, hw_mem, χ, hχ_mono, hw_lim⟩ :=
    (isCompact_closedBall hStar (2 * δ)).isSeqCompact hmem_ball
  have hw_ball : w ∈ Metric.ball hStar r := lt_of_le_of_lt hw_mem hδ_lt_r
  have hw_ge : δ ≤ dist w hStar := by
    have hdist_lim : Filter.Tendsto (fun j ↦ dist (h (ψ (χ j) + 1)) hStar)
        Filter.atTop (𝓝 (dist w hStar)) :=
      hw_lim.dist tendsto_const_nhds
    exact ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ (hψ_P (χ j)).1)
  have hw_grad : gradient F w = 0 := by
    have h1 : Filter.Tendsto (fun j ↦ gradient F (h (ψ (χ j) + 1))) Filter.atTop
        (𝓝 (gradient F w)) :=
      (hF_grad_cont.tendsto w).comp hw_lim
    have h2 : Filter.Tendsto (fun j ↦ gradient F (h (ψ (χ j) + 1))) Filter.atTop (𝓝 0) :=
      hgrad0.comp (hψ_mono.comp hχ_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hw_eq : w = hStar := hr_iso w hw_ball hw_grad
  rw [hw_eq, dist_self] at hw_ge
  linarith

end AppendixC

end Papers.arxiv_2204_08621
