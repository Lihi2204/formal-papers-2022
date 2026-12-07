module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Melchers, Daan Crommelin, Barry Koren,
   Vlado Menkovski, Benjamin Sanderse, "Comparison of neural closure models for discretised
   PDEs", arXiv:2210.14675 (v2), https://arxiv.org/abs/2210.14675, DOI:
   https://doi.org/10.1016/j.camwa.2023.04.030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_14675.Preliminaries

/-!
# Continuous- and Discrete-Time Error Bounds for Neural Closure Models

This module formalizes the theoretical error analysis and chaotic trajectory evaluation metrics for
neural ODEs and neural closure models from Sections 3 and 4.2 of Melchers, Crommelin, Koren,
Menkovski, and Sanderse, *Comparison of neural closure models for discretised PDEs*
(`arXiv:2210.14675v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_14675.continuousErrorBound`,
  `Papers.arxiv_2210_14675.error_bound_continuous`,
  `Papers.arxiv_2210_14675.error_bound_continuous_hasDerivAt`,
  `Papers.arxiv_2210_14675.error_bound_continuous_euclidean`,
  `Papers.arxiv_2210_14675.error_bound_continuous_tight`: continuous-time Grönwall error bound
  $(\varepsilon / C)(e^{Ct} - 1)$ for derivative fitting and its tightness.
* `Papers.arxiv_2210_14675.closureModelRHS_lipschitz_bound`,
  `Papers.arxiv_2210_14675.closureModelRHS_lipschitz_lower_bound`: Lipschitz bounds for additive
  neural closure models $g(\mathbf{u}; \vartheta) = f(\mathbf{u}) + \mathrm{NN}(\mathbf{u};
  \vartheta)$.
* `Papers.arxiv_2210_14675.discreteErrorBound`, `Papers.arxiv_2210_14675.discreteShiftedError`,
  `Papers.arxiv_2210_14675.norm_step_error_le`,
  `Papers.arxiv_2210_14675.discreteShiftedError_succ_le`,
  `Papers.arxiv_2210_14675.error_bound_discrete`,
  `Papers.arxiv_2210_14675.error_bound_discrete_of_le`,
  `Papers.arxiv_2210_14675.error_bound_discrete_euclidean`,
  `Papers.arxiv_2210_14675.error_bound_discrete_tight`,
  `Papers.arxiv_2210_14675.error_bound_discrete_literal_counterexample`: discrete-time
  trajectory-fitting error bound
  $\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon \frac{C^k - 1}{C - 1}$,
  shifted recurrence $r_{k+1} \leq C r_k$, tightness, and counterexample to the literal
  $i \in \{1, \dots, N_t\}$ index range in `arXiv:2210.14675v2`.
* `Papers.arxiv_2210_14675.error_bound_discrete_of_eq_one`,
  `Papers.arxiv_2210_14675.error_bound_discrete_contraction_uniform`,
  `Papers.arxiv_2210_14675.reference_trajectory_bounded_of_contraction`,
  `Papers.arxiv_2210_14675.predicted_trajectory_tendsto_fixedPoint`,
  `Papers.arxiv_2210_14675.norm_fixedPoint_sub_reference_limit_le`,
  `Papers.arxiv_2210_14675.contraction_distinct_fixed_points_example`,
  `Papers.arxiv_2210_14675.error_bound_discrete_two_step`,
  `Papers.arxiv_2210_14675.error_bound_discrete_multistep`: unit-Lipschitz ($C = 1$),
  contraction ($0 < C < 1$), and multi-step unrolled ($N_t > 1$) trajectory error bounds.
* `Papers.arxiv_2210_14675.expWeightedNormalizer`,
  `Papers.arxiv_2210_14675.expWeightedTrajectoryLoss`,
  `Papers.arxiv_2210_14675.expWeightedTrajectoryLoss_zero`,
  `Papers.arxiv_2210_14675.expWeightedTrajectoryLoss_one_lyapunov_cancellation`,
  `Papers.arxiv_2210_14675.avgTrajectoryEnergy`, `Papers.arxiv_2210_14675.vptThreshold`,
  `Papers.arxiv_2210_14675.exceedsVPTThreshold`,
  `Papers.arxiv_2210_14675.validPredictionTime`, `Papers.arxiv_2210_14675.lyapunovTime`,
  `Papers.arxiv_2210_14675.vpt_valid_of_continuous_bound`,
  `Papers.arxiv_2210_14675.vpt_valid_of_discrete_bound`,
  `Papers.arxiv_2210_14675.validPredictionTime_gt_of_continuous_bound`,
  `Papers.arxiv_2210_14675.validPredictionTime_gt_of_discrete_bound`: exponentially weighted
  trajectory MSE loss, average trajectory energy $E_{\mathrm{avg}}$, valid prediction time (VPT)
  threshold $0.4 E_{\mathrm{avg}}$, VPT functional $\mathrm{VPT} \in \mathrm{WithTop}\,\mathbb{R}$,
  and Lyapunov time $t_{\mathrm{lyap}} = \lambda_{\max}^{-1}$.

## Source correspondence

* Section 3.1, Theorem 3.1 & closure Lipschitz analysis (`3-theory.tex:22-58`):
  `error_bound_continuous`, `error_bound_continuous_hasDerivAt`,
  `error_bound_continuous_of_right_deriv`, `error_bound_continuous_euclidean`,
  `error_bound_continuous_tight`, `closureModelRHS_lipschitz_bound`,
  `closureModelRHS_lipschitz_lower_bound`, `error_bound_continuous_closure`.
* Section 3.2, Theorem 3.2, remarks & Equations (8a)–(8b) (`3-theory.tex:81-179`):
  `norm_step_error_le`, `discreteShiftedError`, `discreteShiftedError_succ_le`,
  `discreteShiftedError_le_pow_mul`, `error_bound_discrete`, `error_bound_discrete_of_le`,
  `error_bound_discrete_euclidean`, `error_bound_discrete_tight`,
  `error_bound_discrete_literal_counterexample`, `error_bound_discrete_of_eq_one`,
  `error_bound_discrete_unit_lipschitz`, `error_bound_discrete_of_eq_one_tight`,
  `error_bound_discrete_contraction_uniform`, `reference_trajectory_bounded_of_contraction`,
  `predicted_trajectory_tendsto_fixedPoint`, `norm_fixedPoint_sub_reference_limit_le`,
  `contraction_distinct_fixed_points_example`, `error_bound_discrete_two_step`,
  `error_bound_discrete_multistep`, `expWeightedNormalizer`, `expWeightedTrajectoryLoss`,
  `expWeightedTrajectoryLoss_zero`, `expWeightedTrajectoryLoss_one_lyapunov_cancellation`.
* Section 4.2, Equations (10)–(11) & Lyapunov time (`4-numerical-experiments.tex:196-224`):
  `avgTrajectoryEnergy`, `vptThreshold`, `exceedsVPTThreshold`, `validPredictionTime`,
  `lyapunovTime`, `exp_mul_lyapunovTime`, `lyapunovDivergenceModel`,
  `vpt_valid_of_continuous_bound`, `vpt_valid_of_discrete_bound`,
  `vpt_valid_of_discrete_contraction`, `validPredictionTime_gt_of_continuous_bound`,
  `validPredictionTime_gt_of_discrete_bound`.

## Formalization Notes

* Theorem 3.2 (`3-theory.tex:81-98` in `arXiv:2210.14675v2`): condition `a)` is printed for
  $i = 1, 2, \dots, N_t$ while the conclusion is stated for all $k = 0, 1, 2, \dots$. See
  `error_bound_discrete_literal_counterexample` and `README.md#formalization-notes`.
-/

public section

open Set Filter Real
open scoped Topology NNReal

namespace Papers.arxiv_2210_14675

/-! ### Section 3.1: Continuous-Time Error Bound for Derivative Fitting -/

/-- Upper bound $(\varepsilon / C) (e^{C t} - 1)$ on the trajectory error at time $t$ for an ODE
model with short-term derivative error $\varepsilon$ and Lipschitz constant $C$. -/
noncomputable def continuousErrorBound (C ε t : ℝ) : ℝ := (ε / C) * (Real.exp (C * t) - 1)

theorem continuousErrorBound_def (C ε t : ℝ) :
    continuousErrorBound C ε t = (ε / C) * (Real.exp (C * t) - 1) := by rfl

@[simp, grind =]
theorem continuousErrorBound_zero (C ε : ℝ) : continuousErrorBound C ε 0 = 0 := by
  simp [continuousErrorBound]

theorem continuousErrorBound_nonneg {C ε t : ℝ} (hC : 0 < C) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    0 ≤ continuousErrorBound C ε t := by
  unfold continuousErrorBound
  have hCt : 0 ≤ C * t := mul_nonneg hC.le ht
  have hexp : 1 ≤ Real.exp (C * t) := Real.one_le_exp hCt
  positivity

theorem hasDerivAt_continuousErrorBound {C ε : ℝ} (hC : C ≠ 0) (s : ℝ) :
    HasDerivAt (continuousErrorBound C ε) (C * continuousErrorBound C ε s + ε) s := by
  unfold continuousErrorBound
  have h1 : HasDerivAt (fun x : ℝ ↦ C * x) C s := by simpa using (hasDerivAt_id s).const_mul C
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (C * x) - 1) (Real.exp (C * s) * C) s :=
    h1.exp.sub_const 1
  have h3 : HasDerivAt (fun x : ℝ ↦ (ε / C) * (Real.exp (C * x) - 1))
      ((ε / C) * (Real.exp (C * s) * C)) s := h2.const_mul (ε / C)
  convert h3 using 1
  field_simp [hC]; ring

/-- Helper converting a derivative within `[0, t]` to a right derivative on `[s, ∞)` for any
point `s ∈ [0, t)`. -/
private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t s : ℝ} (hs : s ∈ Set.Ico 0 t)
    (h : HasDerivWithinAt f f' (Set.Icc 0 t) s) : HasDerivWithinAt f f' (Set.Ici s) s := by
  refine h.mono_of_mem_nhdsWithin ?_
  have h_io : Set.Iio t ∈ 𝓝[≥] s := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)
  filter_upwards [self_mem_nhdsWithin, h_io] with x hx_ci hx_io
  exact ⟨le_trans hs.1 hx_ci, le_of_lt hx_io⟩

/-- Continuous-time error bound for derivative fitting phrased with right derivatives and
continuity on $[0, t]$. If $\mathbf{u}_{\mathrm{ref}}$ has right derivative
$\mathbf{u}_{\mathrm{ref}}'$ with $\|\mathbf{u}_{\mathrm{ref}}'(s) -
g(\mathbf{u}_{\mathrm{ref}}(s); \vartheta)\| \leq \varepsilon$, $\mathbf{u}$ has right derivative
$g(\mathbf{u}(s); \vartheta)$ with $\mathbf{u}(0) = \mathbf{u}_{\mathrm{ref}}(0)$, and
$g(\cdot; \vartheta)$ is $C$-Lipschitz with $C > 0$, then
$\|\mathbf{u}_{\mathrm{ref}}(t) - \mathbf{u}(t)\| \leq \frac{\varepsilon}{C}(e^{Ct} - 1)$. -/
theorem error_bound_continuous_of_right_deriv {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε t : ℝ) (ht : 0 ≤ t)
    (hu_ref_cont : ContinuousOn u_ref (Set.Icc 0 t)) (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (hu_ref : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt u_ref (du_ref s) (Set.Ici s) s)
    (hu : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt u (g (u s) ϑ) (Set.Ici s) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) :
    ‖u_ref t - u t‖ ≤ (ε / C) * (Real.exp (C * t) - 1) := by
  have hf_cont : ContinuousOn (fun s ↦ u_ref s - u s) (Set.Icc 0 t) := hu_ref_cont.sub hu_cont
  have hf_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun s ↦ u_ref s - u s) (du_ref s - g (u s) ϑ) (Set.Ici s) s :=
    fun s hs ↦ (hu_ref s hs).sub (hu s hs)
  have hf_init : ‖u_ref 0 - u 0‖ ≤ 0 := by simp [h_init]
  have hf_bound : ∀ s ∈ Set.Ico 0 t, ‖du_ref s - g (u s) ϑ‖ ≤ C * ‖u_ref s - u s‖ + ε := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 t := Set.Ico_subset_Icc_self hs
    calc ‖du_ref s - g (u s) ϑ‖
      _ = ‖(du_ref s - g (u_ref s) ϑ) + (g (u_ref s) ϑ - g (u s) ϑ)‖ := by abel_nf
      _ ≤ ‖du_ref s - g (u_ref s) ϑ‖ + ‖g (u_ref s) ϑ - g (u s) ϑ‖ := norm_add_le _ _
      _ ≤ ε + C * ‖u_ref s - u s‖ := add_le_add (ha s hs_cc) (hb (u_ref s) (u s))
      _ = C * ‖u_ref s - u s‖ + ε := add_comm _ _
  have h_gron := norm_le_gronwallBound_of_norm_deriv_right_le
    hf_cont hf_deriv hf_init hf_bound t ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 hC.ne'] at h_gron
  simpa using h_gron

/-- Continuous-time error bound for models trained using derivative fitting on $[0, t]$: if the
derivative error along $\mathbf{u}_{\mathrm{ref}}$ is bounded by $\varepsilon$ and
$g(\cdot; \vartheta)$ is $C$-Lipschitz with $C > 0$, then
$\|\mathbf{u}_{\mathrm{ref}}(t) - \mathbf{u}(t)\| \leq \frac{\varepsilon}{C}(e^{Ct} - 1)$. -/
theorem error_bound_continuous {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε t : ℝ) (ht : 0 ≤ t)
    (hu_ref : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt u_ref (du_ref s) (Set.Icc 0 t) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt u (g (u s) ϑ) (Set.Icc 0 t) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) :
    ‖u_ref t - u t‖ ≤ (ε / C) * (Real.exp (C * t) - 1) :=
  error_bound_continuous_of_right_deriv u_ref u du_ref g ϑ C ε t ht
    (fun s hs ↦ (hu_ref s hs).continuousWithinAt) (fun s hs ↦ (hu s hs).continuousWithinAt)
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hu_ref s (Set.Ico_subset_Icc_self hs)))
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hu s (Set.Ico_subset_Icc_self hs)))
    h_init ha hb hC

/-- Continuous-time error bound for derivative fitting on the half-line $[0, \infty)$. -/
theorem error_bound_continuous_Ici {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε t : ℝ) (ht : 0 ≤ t)
    (hu_ref : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt u_ref (du_ref s) (Set.Ici 0) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt u (g (u s) ϑ) (Set.Ici 0) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) :
    ‖u_ref t - u t‖ ≤ (ε / C) * (Real.exp (C * t) - 1) :=
  error_bound_continuous u_ref u du_ref g ϑ C ε t ht
    (fun s hs ↦ (hu_ref s hs).mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hu s hs).mono Set.Icc_subset_Ici_self) h_init ha hb hC

/-- Continuous-time error bound for derivative fitting phrased with `HasDerivAt` on $[0, t]$. -/
theorem error_bound_continuous_hasDerivAt {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε t : ℝ) (ht : 0 ≤ t)
    (hu_ref : ∀ s ∈ Set.Icc 0 t, HasDerivAt u_ref (du_ref s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (g (u s) ϑ) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) :
    ‖u_ref t - u t‖ ≤ (ε / C) * (Real.exp (C * t) - 1) :=
  error_bound_continuous u_ref u du_ref g ϑ C ε t ht
    (fun s hs ↦ (hu_ref s hs).hasDerivWithinAt) (fun s hs ↦ (hu s hs).hasDerivWithinAt)
    h_init ha hb hC

/-- Specialization of the continuous-time derivative-fitting error bound to $\mathbb{R}^{N_x}$. -/
theorem error_bound_continuous_euclidean {N_x : ℕ} {Θ : Type*}
    (u_ref u du_ref : ℝ → EuclideanSpace ℝ (Fin N_x))
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ) (C ε t : ℝ)
    (ht : 0 ≤ t) (hu_ref : ∀ s ∈ Set.Icc 0 t, HasDerivAt u_ref (du_ref s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (g (u s) ϑ) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : EuclideanSpace ℝ (Fin N_x), ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) :
    ‖u_ref t - u t‖ ≤ (ε / C) * (Real.exp (C * t) - 1) :=
  error_bound_continuous_hasDerivAt u_ref u du_ref g ϑ C ε t ht hu_ref hu h_init ha hb hC

/-- Tightness of the continuous-time derivative-fitting error bound: for any $C > 0$,
$\varepsilon \geq 0$, and $t \geq 0$, the one-dimensional trajectories
$u_{\mathrm{ref}}(s) = \frac{\varepsilon}{C}(e^{Cs} - 1)$ and $u(s) = 0$ with $g(x; \vartheta) = Cx$
satisfy all hypotheses and attain $\frac{\varepsilon}{C}(e^{Ct} - 1)$ with exact equality. -/
theorem error_bound_continuous_tight (C ε t : ℝ) (hC : 0 < C) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    let u_ref : ℝ → ℝ := continuousErrorBound C ε
    let du_ref : ℝ → ℝ := fun s ↦ C * u_ref s + ε
    let u : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → Unit → ℝ := fun x _ ↦ C * x
    (∀ s ∈ Set.Icc 0 t, HasDerivAt u_ref (du_ref s) s) ∧
    (∀ s ∈ Set.Icc 0 t, HasDerivAt u (g (u s) ()) s) ∧ u 0 = u_ref 0 ∧
    (∀ s ∈ Set.Icc 0 t, ‖du_ref s - g (u_ref s) ()‖ ≤ ε) ∧
    (∀ a b : ℝ, ‖g a () - g b ()‖ ≤ C * ‖a - b‖) ∧
    ‖u_ref t - u t‖ = (ε / C) * (Real.exp (C * t) - 1) := by
  dsimp only
  refine ⟨fun s _ ↦ hasDerivAt_continuousErrorBound hC.ne' s,
    fun s _ ↦ by simpa [mul_zero] using hasDerivAt_const s (0 : ℝ),
    by simp [continuousErrorBound_zero], ?_, ?_, ?_⟩
  · intro s _
    have h_sub : C * continuousErrorBound C ε s + ε - C * continuousErrorBound C ε s = ε := by ring
    rw [h_sub, Real.norm_of_nonneg hε]
  · intro a b; rw [← mul_sub, norm_mul, Real.norm_of_nonneg hC.le]
  · rw [sub_zero, Real.norm_of_nonneg (continuousErrorBound_nonneg hC hε ht),
      continuousErrorBound_def]

/-! ### Closure-Model Right-Hand Side Lipschitz Analysis -/

/-- If the coarse right-hand side $f$ is $C_f$-Lipschitz and the neural closure term
$\mathrm{NN}(\cdot; \vartheta)$ is $C_{\mathrm{NN}}$-Lipschitz, then the total closure right-hand
side $g(\cdot; \vartheta) = f + \mathrm{NN}(\cdot; \vartheta)$ is
$(C_f + C_{\mathrm{NN}})$-Lipschitz. -/
theorem closureModelRHS_lipschitz_bound {E Θ : Type*} [NormedAddCommGroup E]
    (f : E → E) (NN : E → Θ → E) (ϑ : Θ) (C_f C_NN : ℝ)
    (hf : ∀ a b : E, ‖f a - f b‖ ≤ C_f * ‖a - b‖)
    (hNN : ∀ a b : E, ‖NN a ϑ - NN b ϑ‖ ≤ C_NN * ‖a - b‖) (a b : E) :
    ‖closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ‖ ≤ (C_f + C_NN) * ‖a - b‖ := by
  calc ‖closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ‖
    _ = ‖(f a - f b) + (NN a ϑ - NN b ϑ)‖ := by simp only [closureModelRHS_apply]; abel_nf
    _ ≤ ‖f a - f b‖ + ‖NN a ϑ - NN b ϑ‖ := norm_add_le _ _
    _ ≤ C_f * ‖a - b‖ + C_NN * ‖a - b‖ := add_le_add (hf a b) (hNN a b)
    _ = (C_f + C_NN) * ‖a - b‖ := by ring

/-- Reverse-triangle lower bound for stiff closure models: if $\|f(a) - f(b)\| \geq L_f \|a - b\|$
on $a \neq b$ and $\mathrm{NN}(\cdot; \vartheta)$ is $C_{\mathrm{NN}}$-Lipschitz, then any
Lipschitz constant $C_g$ of $g(\cdot; \vartheta) = f + \mathrm{NN}(\cdot; \vartheta)$ satisfies
$C_g \geq L_f - C_{\mathrm{NN}}$. -/
theorem closureModelRHS_lipschitz_lower_bound {E Θ : Type*} [NormedAddCommGroup E]
    (f : E → E) (NN : E → Θ → E) (ϑ : Θ) (L_f C_NN C_g : ℝ) (a b : E) (hab : a ≠ b)
    (hf_stiff : L_f * ‖a - b‖ ≤ ‖f a - f b‖) (hNN : ‖NN a ϑ - NN b ϑ‖ ≤ C_NN * ‖a - b‖)
    (hg : ‖closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ‖ ≤ C_g * ‖a - b‖) :
    L_f - C_NN ≤ C_g := by
  have hnorm_pos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
  have h_decomp : f a - f b =
      (closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ) - (NN a ϑ - NN b ϑ) := by
    simp only [closureModelRHS_apply]; abel
  have h_tri : ‖f a - f b‖ ≤
      ‖closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ‖ + ‖NN a ϑ - NN b ϑ‖ := by
    rw [h_decomp]; exact norm_sub_le _ _
  have h_mul : (L_f - C_NN) * ‖a - b‖ ≤ C_g * ‖a - b‖ := by
    calc (L_f - C_NN) * ‖a - b‖
      _ = L_f * ‖a - b‖ - C_NN * ‖a - b‖ := by ring
      _ ≤ ‖f a - f b‖ - ‖NN a ϑ - NN b ϑ‖ := sub_le_sub hf_stiff hNN
      _ ≤ ‖closureModelRHS f NN a ϑ - closureModelRHS f NN b ϑ‖ := sub_le_iff_le_add.mpr h_tri
      _ ≤ C_g * ‖a - b‖ := hg
  exact le_of_mul_le_mul_right h_mul hnorm_pos

/-- Continuous-time error bound specialized to an additive neural closure model
$g(\mathbf{u}; \vartheta) = f(\mathbf{u}) + \mathrm{NN}(\mathbf{u}; \vartheta)$. -/
theorem error_bound_continuous_closure {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u_ref u du_ref : ℝ → E) (f : E → E) (NN : E → Θ → E) (ϑ : Θ) (C_f C_NN ε t : ℝ) (ht : 0 ≤ t)
    (hu_ref : ∀ s ∈ Set.Icc 0 t, HasDerivAt u_ref (du_ref s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (closureModelRHS f NN (u s) ϑ) s) (h_init : u 0 = u_ref 0)
    (ha : ∀ s ∈ Set.Icc 0 t, ‖du_ref s - closureModelRHS f NN (u_ref s) ϑ‖ ≤ ε)
    (hf : ∀ a b : E, ‖f a - f b‖ ≤ C_f * ‖a - b‖)
    (hNN : ∀ a b : E, ‖NN a ϑ - NN b ϑ‖ ≤ C_NN * ‖a - b‖) (hC : 0 < C_f + C_NN) :
    ‖u_ref t - u t‖ ≤ (ε / (C_f + C_NN)) * (Real.exp ((C_f + C_NN) * t) - 1) :=
  error_bound_continuous_hasDerivAt u_ref u du_ref (closureModelRHS f NN) ϑ (C_f + C_NN) ε t
    ht hu_ref hu h_init ha (closureModelRHS_lipschitz_bound f NN ϑ C_f C_NN hf hNN) hC

/-! ### Section 3.2: Discrete-Time Error Bound for Trajectory Fitting -/

/-- Upper bound $\varepsilon \frac{C^k - 1}{C - 1}$ on the $k$-step trajectory error of a discrete
time-stepping model with single-step error $\varepsilon$ and Lipschitz constant $C \neq 1$. -/
noncomputable def discreteErrorBound (C ε : ℝ) (k : ℕ) : ℝ := ε * ((C ^ k - 1) / (C - 1))

theorem discreteErrorBound_def (C ε : ℝ) (k : ℕ) :
    discreteErrorBound C ε k = ε * ((C ^ k - 1) / (C - 1)) := by rfl

@[simp, grind =]
theorem discreteErrorBound_zero (C ε : ℝ) : discreteErrorBound C ε 0 = 0 := by
  simp [discreteErrorBound]

@[simp, grind =]
theorem discreteErrorBound_one {C : ℝ} (hC1 : C ≠ 1) (ε : ℝ) : discreteErrorBound C ε 1 = ε := by
  have hsub : C - 1 ≠ 0 := sub_ne_zero.mpr hC1
  simp [discreteErrorBound, hsub]

theorem discreteErrorBound_eq_geom_sum {C : ℝ} (hC1 : C ≠ 1) (ε : ℝ) (k : ℕ) :
    discreteErrorBound C ε k = ε * ∑ i ∈ Finset.range k, C ^ i := by
  unfold discreteErrorBound; rw [geom_sum_eq hC1]

theorem discreteErrorBound_nonneg {C ε : ℝ} (hC : 0 ≤ C) (hC1 : C ≠ 1) (hε : 0 ≤ ε) (k : ℕ) :
    0 ≤ discreteErrorBound C ε k := by
  rw [discreteErrorBound_eq_geom_sum hC1]
  exact mul_nonneg hε (Finset.sum_nonneg fun i _ ↦ pow_nonneg hC i)

theorem discreteErrorBound_succ {C : ℝ} (hC1 : C ≠ 1) (ε : ℝ) (k : ℕ) :
    discreteErrorBound C ε (k + 1) = C * discreteErrorBound C ε k + ε := by
  have hsub : C - 1 ≠ 0 := sub_ne_zero.mpr hC1
  unfold discreteErrorBound; rw [pow_succ']; field_simp [hsub]; ring

/-- Shifted error sequence $r_k = \|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| +
\frac{\varepsilon}{C - 1}$ used in the inductive proof of the discrete-time error bound. -/
noncomputable def discreteShiftedError {E : Type*} [NormedAddCommGroup E]
    (u u_ref : ℕ → E) (C ε : ℝ) (k : ℕ) : ℝ := ‖u k - u_ref k‖ + ε / (C - 1)

theorem discreteShiftedError_def {E : Type*} [NormedAddCommGroup E]
    (u u_ref : ℕ → E) (C ε : ℝ) (k : ℕ) :
    discreteShiftedError u u_ref C ε k = ‖u k - u_ref k‖ + ε / (C - 1) := by rfl

@[simp, grind =]
theorem discreteShiftedError_zero {E : Type*} [NormedAddCommGroup E]
    {u u_ref : ℕ → E} (hu0 : u 0 = u_ref 0) (C ε : ℝ) :
    discreteShiftedError u u_ref C ε 0 = ε / (C - 1) := by simp [discreteShiftedError, hu0]

/-- Single-step error recurrence inequality:
$\|G(\mathbf{u}(t_i); \vartheta) - \mathbf{u}_{\mathrm{ref}}(t_{i+1})\| \leq
C \|\mathbf{u}(t_i) - \mathbf{u}_{\mathrm{ref}}(t_i)\| + \varepsilon$. -/
theorem norm_step_error_le {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (i : ℕ)
    (ha_i : ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε) (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) :
    ‖G (u i) ϑ - u_ref (i + 1)‖ ≤ C * ‖u i - u_ref i‖ + ε := by
  calc ‖G (u i) ϑ - u_ref (i + 1)‖
    _ = ‖(G (u i) ϑ - G (u_ref i) ϑ) + (G (u_ref i) ϑ - u_ref (i + 1))‖ := by abel_nf
    _ ≤ ‖G (u i) ϑ - G (u_ref i) ϑ‖ + ‖G (u_ref i) ϑ - u_ref (i + 1)‖ := norm_add_le _ _
    _ = ‖G (u i) ϑ - G (u_ref i) ϑ‖ + ‖u_ref (i + 1) - G (u_ref i) ϑ‖ := by
        rw [norm_sub_rev (G (u_ref i) ϑ) (u_ref (i + 1))]
    _ ≤ C * ‖u i - u_ref i‖ + ε := add_le_add (hb (u i) (u_ref i)) ha_i

/-- Single-step error recurrence for $\mathbf{u}(t_{i+1}) = G(\mathbf{u}(t_i); \vartheta)$. -/
private lemma norm_next_error_le {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (i : ℕ)
    (hu_i : u (i + 1) = G (u i) ϑ) (ha_i : ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) :
    ‖u (i + 1) - u_ref (i + 1)‖ ≤ C * ‖u i - u_ref i‖ + ε := by
  rw [hu_i]; exact norm_step_error_le u_ref u G ϑ C ε i ha_i hb

/-- The shifted error sequence $r_k = \|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| +
\frac{\varepsilon}{C - 1}$ satisfies $r_{i+1} \leq C r_i$ whenever $C \neq 1$. -/
theorem discreteShiftedError_succ_le {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (i : ℕ) (hC1 : C ≠ 1)
    (hu_i : u (i + 1) = G (u i) ϑ) (ha_i : ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) :
    discreteShiftedError u u_ref C ε (i + 1) ≤ C * discreteShiftedError u u_ref C ε i := by
  have hsub : C - 1 ≠ 0 := sub_ne_zero.mpr hC1
  have hstep := norm_next_error_le u_ref u G ϑ C ε i hu_i ha_i hb
  unfold discreteShiftedError
  have h_alg : C * ‖u i - u_ref i‖ + ε + ε / (C - 1) = C * (‖u i - u_ref i‖ + ε / (C - 1)) := by
    field_simp [hsub]; ring
  linarith

/-- Inductive bound $r_k \leq C^k r_0 = \frac{C^k \varepsilon}{C - 1}$ on the shifted error. -/
theorem discreteShiftedError_le_pow_mul {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC : 0 < C) (hC1 : C ≠ 1) (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) :
    discreteShiftedError u u_ref C ε k ≤ C ^ k * (ε / (C - 1)) := by
  induction k with
  | zero => simp [discreteShiftedError_zero hu0]
  | succ i ih =>
    calc discreteShiftedError u u_ref C ε (i + 1)
      _ ≤ C * discreteShiftedError u u_ref C ε i :=
          discreteShiftedError_succ_le u_ref u G ϑ C ε i hC1 (hu i) (ha i) hb
      _ ≤ C * (C ^ i * (ε / (C - 1))) := mul_le_mul_of_nonneg_left ih hC.le
      _ = C ^ (i + 1) * (ε / (C - 1)) := by rw [pow_succ', mul_assoc]

/-- Discrete-time error bound for trajectory fitting: if single-step error along
$\mathbf{u}_{\mathrm{ref}}$ is at most $\varepsilon$, $G(\cdot; \vartheta)$ is $C$-Lipschitz with
$C > 0, C \neq 1$, and $\mathbf{u}(t_{i+1}) = G(\mathbf{u}(t_i); \vartheta)$ with
$\mathbf{u}(0) = \mathbf{u}_{\mathrm{ref}}(0)$, then
$\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon \frac{C^k - 1}{C - 1}$. -/
theorem error_bound_discrete {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC : 0 < C) (hC1 : C ≠ 1) (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) :
    ‖u k - u_ref k‖ ≤ ε * ((C ^ k - 1) / (C - 1)) := by
  have hr := discreteShiftedError_le_pow_mul u_ref u G ϑ C ε ha hb hC hC1 hu0 hu k
  unfold discreteShiftedError at hr
  have h_eq : C ^ k * (ε / (C - 1)) - ε / (C - 1) = ε * ((C ^ k - 1) / (C - 1)) := by ring
  linarith

/-- Finite-horizon discrete-time error bound for trajectory fitting over $N_t$ time steps: if
single-step error $\leq \varepsilon$ and the recurrence $\mathbf{u}(t_{i+1}) =
G(\mathbf{u}(t_i); \vartheta)$ hold for all $i < N_t$, then
$\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon \frac{C^k - 1}{C - 1}$ holds
for every step $k \leq N_t$. -/
theorem error_bound_discrete_of_le {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (N_t : ℕ)
    (ha : ∀ i < N_t, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C) (hC1 : C ≠ 1)
    (hu0 : u 0 = u_ref 0) (hu : ∀ i < N_t, u (i + 1) = G (u i) ϑ) {k : ℕ} (hk : k ≤ N_t) :
    ‖u k - u_ref k‖ ≤ ε * ((C ^ k - 1) / (C - 1)) := by
  have hr : discreteShiftedError u u_ref C ε k ≤ C ^ k * (ε / (C - 1)) := by
    induction k with
    | zero => simp [discreteShiftedError_zero hu0]
    | succ i ih =>
      have hi : i < N_t := Nat.lt_of_succ_le hk
      calc discreteShiftedError u u_ref C ε (i + 1)
        _ ≤ C * discreteShiftedError u u_ref C ε i :=
            discreteShiftedError_succ_le u_ref u G ϑ C ε i hC1 (hu i hi) (ha i hi) hb
        _ ≤ C * (C ^ i * (ε / (C - 1))) := mul_le_mul_of_nonneg_left (ih (le_of_lt hi)) hC.le
        _ = C ^ (i + 1) * (ε / (C - 1)) := by rw [pow_succ', mul_assoc]
  unfold discreteShiftedError at hr
  have h_eq : C ^ k * (ε / (C - 1)) - ε / (C - 1) = ε * ((C ^ k - 1) / (C - 1)) := by ring
  linarith

/-- Specialization of the discrete-time trajectory-fitting error bound to the finite-volume state
space $\mathbb{R}^{N_x}$ (`EuclideanSpace ℝ (Fin N_x)`). -/
theorem error_bound_discrete_euclidean {N_x : ℕ} {Θ : Type*}
    (u_ref u : ℕ → EuclideanSpace ℝ (Fin N_x))
    (G : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : EuclideanSpace ℝ (Fin N_x), ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC : 0 < C) (hC1 : C ≠ 1) (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ)
    (k : ℕ) : ‖u k - u_ref k‖ ≤ ε * ((C ^ k - 1) / (C - 1)) :=
  error_bound_discrete u_ref u G ϑ C ε ha hb hC hC1 hu0 hu k

/-- Tightness of the discrete-time trajectory-fitting error bound: for any $C > 0$ with $C \neq 1$
and $\varepsilon \geq 0$, the one-dimensional sequences $u_k = 0$ and
$u_{\mathrm{ref}, k} = \varepsilon \frac{C^k - 1}{C - 1}$ with $G(x; \vartheta) = C x$ satisfy all
hypotheses of the discrete-time error bound theorem and attain the upper bound with equality for
every $k \in \mathbb{N}$. -/
theorem error_bound_discrete_tight (C ε : ℝ) (hC : 0 < C) (hC1 : C ≠ 1) (hε : 0 ≤ ε) :
    let u_ref : ℕ → ℝ := discreteErrorBound C ε
    let u : ℕ → ℝ := fun _ ↦ 0
    let G : ℝ → Unit → ℝ := fun x _ ↦ C * x
    (∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ()‖ ≤ ε) ∧
    (∀ a b : ℝ, ‖G a () - G b ()‖ ≤ C * ‖a - b‖) ∧
    u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ()) ∧
    (∀ k : ℕ, ‖u k - u_ref k‖ = ε * ((C ^ k - 1) / (C - 1))) := by
  dsimp only
  refine ⟨fun i ↦ ?_, fun a b ↦ ?_, by simp [discreteErrorBound_zero], fun _ ↦ by simp, fun k ↦ ?_⟩
  · rw [discreteErrorBound_succ hC1, add_sub_cancel_left, Real.norm_of_nonneg hε]
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg hC.le]
  · rw [zero_sub, norm_neg, Real.norm_of_nonneg (discreteErrorBound_nonneg hC.le hC1 hε k),
      discreteErrorBound_def]

/-- Counterexample to the literal index range printed in Theorem 3.2 of `arXiv:2210.14675v2`
(`3-theory.tex:81-98`), where condition `a)` is written for $i = 1, 2, \dots, N_t$ while the
conclusion is stated for all $k = 0, 1, 2, \dots$. On any nontrivial Euclidean space
$\mathbb{R}^{N_x}$ ($N_x \ge 1$) and for any $N_t \ge 1$, $C > 0$ with $C \neq 1$, and
$\varepsilon > 0$:
1. When condition `a)` holds only for $1 \le i \le N_t$ (omitting $i = 0$), the error bound fails
   already at $k = 1$.
2. Even when condition `a)` holds for all $0 \le i \le N_t$, the error bound fails at
   $k = N_t + 2$.
Thus an unbounded bound for all $k \in \mathbb{N}$ requires `a)` for all $i \in \mathbb{N}$ (as in
`error_bound_discrete`), and `a)` on $i < N_t$ gives the bound for $k \le N_t$ (as in
`error_bound_discrete_of_le`). -/
theorem error_bound_discrete_literal_counterexample {N_x : ℕ} [NeZero N_x] (N_t : ℕ)
    (C ε : ℝ) (hC : 0 < C) (hC1 : C ≠ 1) (hε : 0 < ε) :
    (∃ (u_ref u : ℕ → EuclideanSpace ℝ (Fin N_x))
       (G : EuclideanSpace ℝ (Fin N_x) → Unit → EuclideanSpace ℝ (Fin N_x)),
       (∀ i : ℕ, 1 ≤ i → i ≤ N_t → ‖u_ref (i + 1) - G (u_ref i) ()‖ ≤ ε) ∧
       (∀ a b, ‖G a () - G b ()‖ ≤ C * ‖a - b‖) ∧
       u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ()) ∧
       ε * ((C ^ 1 - 1) / (C - 1)) < ‖u 1 - u_ref 1‖) ∧
    (∃ (u_ref u : ℕ → EuclideanSpace ℝ (Fin N_x))
       (G : EuclideanSpace ℝ (Fin N_x) → Unit → EuclideanSpace ℝ (Fin N_x)),
       (∀ i : ℕ, i ≤ N_t → ‖u_ref (i + 1) - G (u_ref i) ()‖ ≤ ε) ∧
       (∀ a b, ‖G a () - G b ()‖ ≤ C * ‖a - b‖) ∧
       u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ()) ∧
       ε * ((C ^ (N_t + 2) - 1) / (C - 1)) < ‖u (N_t + 2) - u_ref (N_t + 2)‖) := by
  let e0 : EuclideanSpace ℝ (Fin N_x) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N_x)).1 0
  let G : EuclideanSpace ℝ (Fin N_x) → Unit → EuclideanSpace ℝ (Fin N_x) := fun x _ ↦ C • x
  have hG_lip : ∀ a b : EuclideanSpace ℝ (Fin N_x), ‖G a () - G b ()‖ ≤ C * ‖a - b‖ := by
    intro a b
    dsimp only [G]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hC.le]
  constructor
  · let u_ref : ℕ → EuclideanSpace ℝ (Fin N_x) := fun k ↦
      if k = 0 then 0 else ((2 * ε) * C ^ (k - 1)) • e0
    let u : ℕ → EuclideanSpace ℝ (Fin N_x) := fun _ ↦ 0
    refine ⟨u_ref, u, G, ?_, hG_lip, by simp [u_ref, u], fun _ ↦ by simp [u, G], ?_⟩
    · intro i hi _
      have hi0 : i ≠ 0 := by omega
      have hsucc : i + 1 ≠ 0 := by omega
      dsimp only [u_ref, G]
      simp only [hi0, hsucc, ite_false, Nat.add_sub_cancel, smul_smul]
      have hpow : C * (2 * ε * C ^ (i - 1)) = 2 * ε * C ^ i := by
        cases i with
        | zero => omega
        | succ m => simp [pow_succ']; ring
      rw [hpow, sub_self, norm_zero]
      exact hε.le
    · have h1 : ε * ((C ^ 1 - 1) / (C - 1)) = ε := discreteErrorBound_one hC1 ε
      rw [h1]
      dsimp only [u, u_ref]
      simp only [one_ne_zero, ite_false, Nat.sub_self, pow_zero, mul_one, zero_sub, norm_neg,
        norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * ε)]
      linarith
  · let M : ℝ := discreteErrorBound C ε (N_t + 2) + 1
    have hM_pos : 0 < M := by
      have hnn := discreteErrorBound_nonneg hC.le hC1 hε.le (N_t + 2)
      linarith
    let u_ref : ℕ → EuclideanSpace ℝ (Fin N_x) := fun k ↦
      if k = N_t + 2 then M • e0 else 0
    let u : ℕ → EuclideanSpace ℝ (Fin N_x) := fun _ ↦ 0
    refine ⟨u_ref, u, G, ?_, hG_lip, by simp [u_ref, u], fun _ ↦ by simp [u, G], ?_⟩
    · intro i hi
      have h1 : i + 1 ≠ N_t + 2 := by omega
      have h2 : i ≠ N_t + 2 := by omega
      dsimp only [u_ref, G]
      simp only [h1, h2, ite_false, smul_zero, sub_self, norm_zero]
      exact hε.le
    · dsimp only [u, u_ref]
      simp only [ite_true, zero_sub, norm_neg, norm_smul, he0, mul_one,
        Real.norm_of_nonneg hM_pos.le]
      dsimp only [M]
      rw [discreteErrorBound_def]
      linarith

/-! ### Section 3.2 Remarks: Unit Lipschitz Case ($C = 1$) and Contraction Case ($0 < C < 1$) -/

/-- Discrete-time error bound in the unit-Lipschitz boundary case $C = 1$: when
$G(\cdot; \vartheta)$ is non-expansive and has single-step error at most $\varepsilon$, the
trajectory error after $k$ steps grows at most linearly as
$\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \varepsilon k$. -/
theorem error_bound_discrete_unit_lipschitz {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε) (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ ‖a - b‖)
    (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) :
    ‖u k - u_ref k‖ ≤ ε * (k : ℝ) := by
  have hb1 : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by simpa using hb a b
  induction k with
  | zero => simp [hu0]
  | succ i ih =>
    have hstep := norm_next_error_le u_ref u G ϑ 1 ε i (hu i) (ha i) hb1
    push_cast; linarith

/-- Discrete-time error bound phrased with an explicit Lipschitz constant $C = 1$. -/
theorem error_bound_discrete_of_eq_one {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) (hC1 : C = 1)
    (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) :
    ‖u k - u_ref k‖ ≤ ε * (k : ℝ) :=
  error_bound_discrete_unit_lipschitz u_ref u G ϑ ε ha (fun a b ↦ by simpa [hC1] using hb a b)
    hu0 hu k

/-- Tightness of the unit-Lipschitz bound $\varepsilon k$: for $G(x; \vartheta) = x$, $u_k = 0$, and
$u_{\mathrm{ref}, k} = \varepsilon k$, the linear bound is attained with equality for all
$k \in \mathbb{N}$. -/
theorem error_bound_discrete_of_eq_one_tight (ε : ℝ) (hε : 0 ≤ ε) :
    let u_ref : ℕ → ℝ := fun k ↦ ε * (k : ℝ)
    let u : ℕ → ℝ := fun _ ↦ 0
    let G : ℝ → Unit → ℝ := fun x _ ↦ x
    (∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ()‖ ≤ ε) ∧ (∀ a b : ℝ, ‖G a () - G b ()‖ ≤ ‖a - b‖) ∧
    u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ()) ∧
    (∀ k : ℕ, ‖u k - u_ref k‖ = ε * (k : ℝ)) := by
  dsimp only
  refine ⟨fun i ↦ ?_, fun _ _ ↦ le_rfl, by simp, fun _ ↦ rfl, fun k ↦ ?_⟩
  · push_cast
    have h_sub : ε * ((i : ℝ) + 1) - ε * (i : ℝ) = ε := by ring
    rw [h_sub, Real.norm_of_nonneg hε]
  · rw [zero_sub, norm_neg, Real.norm_of_nonneg (mul_nonneg hε (Nat.cast_nonneg k))]

/-- Uniform-in-time error bound in the contraction regime $0 < C < 1$: for all $k \in \mathbb{N}$,
$\|\mathbf{u}(t_k) - \mathbf{u}_{\mathrm{ref}}(t_k)\| \leq \frac{\varepsilon}{1 - C}$. -/
theorem error_bound_discrete_contraction_uniform {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 ≤ ε)
    (hu0 : u 0 = u_ref 0) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) :
    ‖u k - u_ref k‖ ≤ ε / (1 - C) := by
  have hstep_bound := error_bound_discrete u_ref u G ϑ C ε ha hb hC0 hC1.ne hu0 hu k
  have h1C : 0 < 1 - C := sub_pos.mpr hC1
  have hCk : 0 ≤ C ^ k := pow_nonneg hC0.le k
  have h_rewrite : ε * ((C ^ k - 1) / (C - 1)) = ε * ((1 - C ^ k) / (1 - C)) := by
    have h_num : C ^ k - 1 = -(1 - C ^ k) := by ring
    have h_den : C - 1 = -(1 - C) := by ring
    rw [h_num, h_den, neg_div_neg_eq]
  have h_le : ε * ((1 - C ^ k) / (1 - C)) ≤ ε / (1 - C) := by
    have h_div_le : (1 - C ^ k) / (1 - C) ≤ 1 / (1 - C) :=
      div_le_div_of_nonneg_right (sub_le_self 1 hCk) h1C.le
    calc ε * ((1 - C ^ k) / (1 - C))
      _ ≤ ε * (1 / (1 - C)) := mul_le_mul_of_nonneg_left h_div_le hε
      _ = ε / (1 - C) := mul_one_div ε (1 - C)
  linarith

/-- In the contraction regime $0 < C < 1$, the single-step approximation property and the
contraction bound jointly imply that the reference trajectory $\mathbf{u}_{\mathrm{ref}}(t_k)$ is
uniformly bounded:
$\|\mathbf{u}_{\mathrm{ref}}(t_k) - \mathbf{u}_{\mathrm{ref}}(0)\| \leq
\frac{\|G(\mathbf{u}_{\mathrm{ref}}(0); \vartheta) - \mathbf{u}_{\mathrm{ref}}(0)\| +
\varepsilon}{1 - C}$ for all $k \in \mathbb{N}$. -/
theorem reference_trajectory_bounded_of_contraction {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) (hC0 : 0 < C) (hC1 : C < 1) (k : ℕ) :
    ‖u_ref k - u_ref 0‖ ≤ (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) / (1 - C) := by
  have h1C : 0 < 1 - C := sub_pos.mpr hC1
  have h_eps_nonneg : 0 ≤ ε := le_trans (norm_nonneg _) (ha 0)
  have h_num_nonneg : 0 ≤ ‖G (u_ref 0) ϑ - u_ref 0‖ + ε :=
    add_nonneg (norm_nonneg _) h_eps_nonneg
  induction k with
  | zero => rw [sub_self, norm_zero]; exact div_nonneg h_num_nonneg h1C.le
  | succ i ih =>
    have h_step : ‖u_ref (i + 1) - u_ref 0‖ ≤
        C * ‖u_ref i - u_ref 0‖ + (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) := by
      calc ‖u_ref (i + 1) - u_ref 0‖
        _ = ‖(u_ref (i + 1) - G (u_ref i) ϑ) + (G (u_ref i) ϑ - G (u_ref 0) ϑ) +
              (G (u_ref 0) ϑ - u_ref 0)‖ := by abel_nf
        _ ≤ ‖(u_ref (i + 1) - G (u_ref i) ϑ) + (G (u_ref i) ϑ - G (u_ref 0) ϑ)‖ +
              ‖G (u_ref 0) ϑ - u_ref 0‖ := norm_add_le _ _
        _ ≤ ‖u_ref (i + 1) - G (u_ref i) ϑ‖ + ‖G (u_ref i) ϑ - G (u_ref 0) ϑ‖ +
              ‖G (u_ref 0) ϑ - u_ref 0‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ε + C * ‖u_ref i - u_ref 0‖ + ‖G (u_ref 0) ϑ - u_ref 0‖ := by
            gcongr; · exact ha i
            · exact hb (u_ref i) (u_ref 0)
        _ = C * ‖u_ref i - u_ref 0‖ + (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) := by ring
    have h_ind : C * ‖u_ref i - u_ref 0‖ + (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) ≤
        (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) / (1 - C) := by
      calc C * ‖u_ref i - u_ref 0‖ + (‖G (u_ref 0) ϑ - u_ref 0‖ + ε)
        _ ≤ C * ((‖G (u_ref 0) ϑ - u_ref 0‖ + ε) / (1 - C)) +
              (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) := by gcongr
        _ = (‖G (u_ref 0) ϑ - u_ref 0‖ + ε) / (1 - C) := by field_simp [h1C.ne']; ring
    exact le_trans h_step h_ind

/-- Helper expressing the trajectory $\mathbf{u}(t_k)$ satisfying
$\mathbf{u}(t_{i+1}) = G(\mathbf{u}(t_i); \vartheta)$ as the $k$-fold iterate of
$G(\cdot; \vartheta)$ applied to $\mathbf{u}(0)$. -/
private lemma trajectory_eq_iterate {E Θ : Type*} (u : ℕ → E) (G : E → Θ → E) (ϑ : Θ)
    (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (k : ℕ) : u k = (fun x ↦ G x ϑ)^[k] (u 0) := by
  induction k with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih, hu i]

/-- In a complete normed space, if $G(\cdot; \vartheta)$ is a contraction (`ContractingWith K` with
$K < 1$), then any predicted trajectory $\mathbf{u}(t_{i+1}) = G(\mathbf{u}(t_i); \vartheta)$
converges as $k \to \infty$ to the unique Banach fixed point of $G(\cdot; \vartheta)$. -/
theorem predicted_trajectory_tendsto_fixedPoint
    {E Θ : Type*} [NormedAddCommGroup E] [CompleteSpace E] (u : ℕ → E) (G : E → Θ → E) (ϑ : Θ)
    {K : ℝ≥0} (hG : ContractingWith K (fun x ↦ G x ϑ)) (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) :
    Tendsto u atTop (𝓝 (ContractingWith.fixedPoint (fun x ↦ G x ϑ) hG)) := by
  have h_iter : u = fun k ↦ (fun x ↦ G x ϑ)^[k] (u 0) := funext (trajectory_eq_iterate u G ϑ hu)
  rw [h_iter]; exact hG.tendsto_iterate_fixedPoint (u 0)

/-- If $G(\cdot; \vartheta)$ is a contraction with constant $K < 1$ and $u_{\mathrm{ref}}^*$ has
single-step residual $\|u_{\mathrm{ref}}^* - G(u_{\mathrm{ref}}^*; \vartheta)\| \leq \varepsilon$,
then the distance between the unique fixed point $u^*$ of $G(\cdot; \vartheta)$ and
$u_{\mathrm{ref}}^*$ is bounded by $\frac{\varepsilon}{1 - K}$. -/
theorem norm_fixedPoint_sub_reference_limit_le
    {E Θ : Type*} [NormedAddCommGroup E] [CompleteSpace E] (G : E → Θ → E) (ϑ : Θ) {K : ℝ≥0}
    (hG : ContractingWith K (fun x ↦ G x ϑ)) (u_ref_star : E) (ε : ℝ)
    (ha_star : ‖u_ref_star - G u_ref_star ϑ‖ ≤ ε) :
    ‖ContractingWith.fixedPoint (fun x ↦ G x ϑ) hG - u_ref_star‖ ≤ ε / (1 - (K : ℝ)) := by
  have h_dist := hG.dist_fixedPoint_le u_ref_star
  rw [dist_comm, dist_eq_norm, dist_eq_norm] at h_dist
  exact le_trans h_dist (div_le_div_of_nonneg_right ha_star hG.one_sub_K_pos.le)

/-- Explicit one-dimensional witness showing that in the contraction case $0 < C < 1$, a model with
arbitrarily small single-step error $\varepsilon > 0$ can converge to a fixed point $u^*$ strictly
distinct from the reference steady state $u_{\mathrm{ref}}^*$, with steady-state discrepancy
$\|u^* - u_{\mathrm{ref}}^*\| = \frac{\varepsilon}{1 - C}$. -/
theorem contraction_distinct_fixed_points_example
    (C ε : ℝ) (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 < ε) :
    let u_star : ℝ := 0
    let u_ref_star : ℝ := ε / (1 - C)
    let u_ref : ℕ → ℝ := fun _ ↦ u_ref_star
    let u : ℕ → ℝ := fun k ↦ C ^ k * u_ref_star
    let G : ℝ → Unit → ℝ := fun x _ ↦ C * x
    (∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ()‖ ≤ ε) ∧ (∀ a b : ℝ, ‖G a () - G b ()‖ ≤ C * ‖a - b‖) ∧
    u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ()) ∧
    Function.IsFixedPt (fun x ↦ G x ()) u_star ∧ Tendsto u atTop (𝓝 u_star) ∧
    Tendsto u_ref atTop (𝓝 u_ref_star) ∧ u_star ≠ u_ref_star ∧
    ‖u_star - u_ref_star‖ = ε / (1 - C) := by
  dsimp only
  have h1C : 0 < 1 - C := sub_pos.mpr hC1
  have h_pos : 0 < ε / (1 - C) := div_pos hε h1C
  refine ⟨?_, ?_, by simp, fun i ↦ by rw [pow_succ', mul_assoc], by simp [Function.IsFixedPt],
    by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hC0.le hC1).mul_const (ε / (1 - C)),
    tendsto_const_nhds, ne_of_lt h_pos, ?_⟩
  · intro _
    have h_sub : ε / (1 - C) - C * (ε / (1 - C)) = ε := by field_simp [h1C.ne']
    rw [h_sub, Real.norm_of_nonneg hε.le]
  · intro a b; rw [← mul_sub, norm_mul, Real.norm_of_nonneg hC0.le]
  · rw [zero_sub, norm_neg, Real.norm_of_nonneg h_pos.le]

/-! ### Multi-Step Unrolling ($N_t > 1$) -/

/-- Two-step unrolled discrete error bound ($N_t = 2$): if the two-step composition
$G_2(\mathbf{x}; \vartheta) = G(G(\mathbf{x}; \vartheta); \vartheta)$ achieves two-step error at
most $\varepsilon_2$ on the even reference snapshots $\mathbf{u}_{\mathrm{ref}}(t_{2i})$ and has
Lipschitz constant $C_2 > 0$ with $C_2 \neq 1$, then at step $k = 2m$ the error satisfies
$\|\mathbf{u}(t_{2m}) - \mathbf{u}_{\mathrm{ref}}(t_{2m})\| \leq
\varepsilon_2 \frac{C_2^m - 1}{C_2 - 1}$. -/
theorem error_bound_discrete_two_step {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C₂ ε₂ : ℝ)
    (ha₂ : ∀ i : ℕ, ‖u_ref (2 * (i + 1)) - G (G (u_ref (2 * i)) ϑ) ϑ‖ ≤ ε₂)
    (hb₂ : ∀ a b : E, ‖G (G a ϑ) ϑ - G (G b ϑ) ϑ‖ ≤ C₂ * ‖a - b‖)
    (hC₂ : 0 < C₂) (hC₂1 : C₂ ≠ 1) (hu0 : u 0 = u_ref 0)
    (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (m : ℕ) :
    ‖u (2 * m) - u_ref (2 * m)‖ ≤ ε₂ * ((C₂ ^ m - 1) / (C₂ - 1)) := by
  let u_ref₂ : ℕ → E := fun i ↦ u_ref (2 * i)
  let u₂ : ℕ → E := fun i ↦ u (2 * i)
  let G₂ : E → Θ → E := fun x θ ↦ G (G x θ) θ
  have hu₂ : ∀ i : ℕ, u₂ (i + 1) = G₂ (u₂ i) ϑ := by
    intro i; dsimp only [u₂, G₂]
    have hidx : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [hidx, hu (2 * i + 1), hu (2 * i)]
  exact error_bound_discrete u_ref₂ u₂ G₂ ϑ C₂ ε₂ ha₂ hb₂ hC₂ hC₂1 hu0 hu₂ m

/-- General $m$-step unrolled discrete error bound for any stride $m \in \mathbb{N}$: if the
$m$-fold unrolled model $G_m(\mathbf{x}) = G(\cdot; \vartheta)^{[m]}(\mathbf{x})$ has $m$-step error
at most $\varepsilon_m$ on the strided reference snapshots $\mathbf{u}_{\mathrm{ref}}(t_{m i})$ and
is $C_m$-Lipschitz with $C_m > 0$ and $C_m \neq 1$, then after $q$ unrolled blocks ($k = m q$ steps)
$\|\mathbf{u}(t_{m q}) - \mathbf{u}_{\mathrm{ref}}(t_{m q})\| \leq
\varepsilon_m \frac{C_m^q - 1}{C_m - 1}$. -/
theorem error_bound_discrete_multistep {E Θ : Type*} [NormedAddCommGroup E]
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (m : ℕ) (C_m ε_m : ℝ)
    (ha_m : ∀ i : ℕ, ‖u_ref (m * (i + 1)) - (fun x ↦ G x ϑ)^[m] (u_ref (m * i))‖ ≤ ε_m)
    (hb_m : ∀ a b : E, ‖(fun x ↦ G x ϑ)^[m] a - (fun x ↦ G x ϑ)^[m] b‖ ≤ C_m * ‖a - b‖)
    (hC_m : 0 < C_m) (hC_m1 : C_m ≠ 1) (hu0 : u 0 = u_ref 0)
    (hu : ∀ i : ℕ, u (i + 1) = G (u i) ϑ) (q : ℕ) :
    ‖u (m * q) - u_ref (m * q)‖ ≤ ε_m * ((C_m ^ q - 1) / (C_m - 1)) := by
  let u_ref_m : ℕ → E := fun i ↦ u_ref (m * i)
  let u_m : ℕ → E := fun i ↦ u (m * i)
  let G_m : E → Θ → E := fun x θ ↦ (fun y ↦ G y θ)^[m] x
  have hu_m : ∀ i : ℕ, u_m (i + 1) = G_m (u_m i) ϑ := by
    intro i; dsimp only [u_m, G_m]
    rw [trajectory_eq_iterate u G ϑ hu (m * (i + 1)), trajectory_eq_iterate u G ϑ hu (m * i),
      Nat.mul_add, Nat.mul_one, add_comm (m * i) m, Function.iterate_add_apply]
  exact error_bound_discrete u_ref_m u_m G_m ϑ C_m ε_m ha_m hb_m hC_m hC_m1 hu0 hu_m q

/-! ### Exponentially Weighted Trajectory MSE Loss -/

/-- Normalization factor $Z = \sum_{i=1}^{N_t} \exp(-2 c \lambda_{\max} t_i)$ for the exponentially
weighted trajectory MSE loss. -/
noncomputable def expWeightedNormalizer (N_t : ℕ) (c lam_max : ℝ) (t : Fin N_t → ℝ) : ℝ :=
  ∑ i : Fin N_t, Real.exp (-2 * c * lam_max * t i)

theorem expWeightedNormalizer_def (N_t : ℕ) (c lam_max : ℝ) (t : Fin N_t → ℝ) :
    expWeightedNormalizer N_t c lam_max t = ∑ i : Fin N_t, Real.exp (-2 * c * lam_max * t i) := by
  rfl

/-- Exponentially weighted trajectory mean-square error loss
$\mathrm{Loss}_c(\vartheta, \mathbf{u}_{\mathrm{ref}}) =
\frac{1}{N_x N_p Z} \sum_{i=1}^{N_t} \sum_{j=1}^{N_p}
\exp(-2 c \lambda_{\max} t_i) \|\mathbf{u}^{(j)}(t_i) - \mathbf{u}_{\mathrm{ref}}^{(j)}(t_i)\|_2^2$.
-/
noncomputable def expWeightedTrajectoryLoss {N_x N_t N_p : ℕ} (c lam_max : ℝ) (t : Fin N_t → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  (1 / ((N_x : ℝ) * (N_p : ℝ) * expWeightedNormalizer N_t c lam_max t)) *
    ∑ i : Fin N_t, ∑ j : Fin N_p, Real.exp (-2 * c * lam_max * t i) * ‖u j i - u_ref j i‖ ^ 2

theorem expWeightedTrajectoryLoss_def {N_x N_t N_p : ℕ} (c lam_max : ℝ) (t : Fin N_t → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    expWeightedTrajectoryLoss c lam_max t u u_ref =
      (1 / ((N_x : ℝ) * (N_p : ℝ) * expWeightedNormalizer N_t c lam_max t)) *
        ∑ i : Fin N_t, ∑ j : Fin N_p,
          Real.exp (-2 * c * lam_max * t i) * ‖u j i - u_ref j i‖ ^ 2 := by rfl

theorem expWeightedNormalizer_nonneg (N_t : ℕ) (c lam_max : ℝ) (t : Fin N_t → ℝ) :
    0 ≤ expWeightedNormalizer N_t c lam_max t :=
  Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (-2 * c * lam_max * t i)).le

/-- Whenever the time horizon is nonempty ($N_t > 0$), the exponential weighting normalizer $Z$ is
strictly positive. -/
theorem expWeightedNormalizer_pos {N_t : ℕ} (hNt : 0 < N_t) (c lam_max : ℝ) (t : Fin N_t → ℝ) :
    0 < expWeightedNormalizer N_t c lam_max t := by
  have : Nonempty (Fin N_t) := Fin.pos_iff_nonempty.mp hNt
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (-2 * c * lam_max * t i)) Finset.univ_nonempty

theorem expWeightedNormalizer_ne_zero {N_t : ℕ} (hNt : 0 < N_t) (c lam_max : ℝ) (t : Fin N_t → ℝ) :
    expWeightedNormalizer N_t c lam_max t ≠ 0 := (expWeightedNormalizer_pos hNt c lam_max t).ne'

/-- The exponentially weighted trajectory loss is always non-negative. -/
theorem expWeightedTrajectoryLoss_nonneg {N_x N_t N_p : ℕ} (c lam_max : ℝ) (t : Fin N_t → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ expWeightedTrajectoryLoss c lam_max t u u_ref := by
  unfold expWeightedTrajectoryLoss
  refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
  have hZ : 0 ≤ expWeightedNormalizer N_t c lam_max t :=
    expWeightedNormalizer_nonneg N_t c lam_max t
  positivity

@[simp, grind =]
theorem expWeightedTrajectoryLoss_self {N_x N_t N_p : ℕ} (c lam_max : ℝ) (t : Fin N_t → ℝ)
    (u : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    expWeightedTrajectoryLoss c lam_max t u u = 0 := by simp [expWeightedTrajectoryLoss]

/-- Setting $c = 0$ in the exponential normalizer yields $Z = N_t$. -/
@[simp, grind =]
theorem expWeightedNormalizer_zero (N_t : ℕ) (lam_max : ℝ) (t : Fin N_t → ℝ) :
    expWeightedNormalizer N_t 0 lam_max t = (N_t : ℝ) := by simp [expWeightedNormalizer]

/-- Setting $c = 0$ in the exponentially weighted trajectory loss recovers the standard unweighted
mean-square error `trajectoryFittingLoss` across all $N_x$ spatial points, $N_t$ time snapshots,
and $N_p$ trajectories. -/
theorem expWeightedTrajectoryLoss_zero {N_x N_t N_p : ℕ} (lam_max : ℝ) (t : Fin N_t → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    expWeightedTrajectoryLoss 0 lam_max t u u_ref = trajectoryFittingLoss u u_ref := by
  unfold expWeightedTrajectoryLoss; rw [expWeightedNormalizer_zero, trajectoryFittingLoss_def]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp

/-- When trajectory errors grow exponentially at the Lyapunov rate
$\|\mathbf{u}^{(j)}(t_i) - \mathbf{u}_{\mathrm{ref}}^{(j)}(t_i)\| = \exp(\lambda_{\max} t_i)
\delta_j$, choosing $c = 1$ cancels the exponential growth $\exp(2 \lambda_{\max} t_i)$ of the
squared error at each snapshot $t_i$, making every weighted summand equal to $\delta_j^2$. -/
theorem expWeightedTrajectoryLoss_one_lyapunov_cancellation
    {N_x N_t N_p : ℕ} (lam_max : ℝ) (t : Fin N_t → ℝ) (δ : Fin N_p → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) (i : Fin N_t) (j : Fin N_p)
    (h_growth : ‖u j i - u_ref j i‖ = Real.exp (lam_max * t i) * δ j) :
    Real.exp (-2 * (1 : ℝ) * lam_max * t i) * ‖u j i - u_ref j i‖ ^ 2 = (δ j) ^ 2 := by
  rw [h_growth, mul_pow, ← Real.exp_nat_mul]
  have h_exp : Real.exp (-2 * (1 : ℝ) * lam_max * t i) *
      Real.exp ((2 : ℕ) * (lam_max * t i)) = 1 := by
    rw [← Real.exp_add]
    have h_zero : -2 * (1 : ℝ) * lam_max * t i + (2 : ℕ) * (lam_max * t i) = 0 := by
      push_cast; ring
    rw [h_zero, Real.exp_zero]
  calc Real.exp (-2 * (1 : ℝ) * lam_max * t i) *
        (Real.exp ((2 : ℕ) * (lam_max * t i)) * δ j ^ 2)
    _ = (Real.exp (-2 * (1 : ℝ) * lam_max * t i) *
          Real.exp ((2 : ℕ) * (lam_max * t i))) * δ j ^ 2 := by ring
    _ = (δ j) ^ 2 := by rw [h_exp, one_mul]

/-- Under Lyapunov exponential error growth at every snapshot $t_i$, the $c = 1$ exponentially
weighted trajectory loss weights every time snapshot equally, yielding
$\mathrm{Loss}_1(\vartheta, \mathbf{u}_{\mathrm{ref}}) =
\frac{N_t}{N_x N_p Z} \sum_{j=1}^{N_p} \delta_j^2$. -/
theorem expWeightedTrajectoryLoss_one_of_lyapunov_growth
    {N_x N_t N_p : ℕ} (lam_max : ℝ) (t : Fin N_t → ℝ) (δ : Fin N_p → ℝ)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x))
    (h_growth : ∀ i j, ‖u j i - u_ref j i‖ = Real.exp (lam_max * t i) * δ j) :
    expWeightedTrajectoryLoss 1 lam_max t u u_ref =
      (1 / ((N_x : ℝ) * (N_p : ℝ) * expWeightedNormalizer N_t 1 lam_max t)) *
        ((N_t : ℝ) * ∑ j : Fin N_p, (δ j) ^ 2) := by
  unfold expWeightedTrajectoryLoss; congr 1
  have h_sum : ∀ i : Fin N_t,
      ∑ j : Fin N_p, Real.exp (-2 * (1 : ℝ) * lam_max * t i) * ‖u j i - u_ref j i‖ ^ 2 =
        ∑ j : Fin N_p, (δ j) ^ 2 := fun i ↦
    Finset.sum_congr rfl fun j _ ↦
      expWeightedTrajectoryLoss_one_lyapunov_cancellation lam_max t δ u u_ref i j (h_growth i j)
  rw [Finset.sum_congr rfl fun i _ ↦ h_sum i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### Section 4.2: Average Trajectory Energy, Valid Prediction Time (VPT) & Lyapunov Time -/

/-- Average energy $E_{\mathrm{avg}} = \sqrt{\frac{1}{N_t} \sum_{i=1}^{N_t}
\|\mathbf{u}_{\mathrm{ref}}(t_i)\|^2}$ of a reference trajectory across $N_t$ snapshots. -/
noncomputable def avgTrajectoryEnergy {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref : Fin N_t → E) : ℝ := Real.sqrt ((1 / (N_t : ℝ)) * ∑ i : Fin N_t, ‖u_ref i‖ ^ 2)

theorem avgTrajectoryEnergy_def {E : Type*} [NormedAddCommGroup E] {N_t : ℕ} (u_ref : Fin N_t → E) :
    avgTrajectoryEnergy u_ref = Real.sqrt ((1 / (N_t : ℝ)) * ∑ i : Fin N_t, ‖u_ref i‖ ^ 2) := by rfl

theorem avgTrajectoryEnergy_nonneg {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref : Fin N_t → E) : 0 ≤ avgTrajectoryEnergy u_ref := Real.sqrt_nonneg _

/-- Threshold $0.4 E_{\mathrm{avg}} = \frac{2}{5} E_{\mathrm{avg}}$ used to define the valid
prediction time (VPT) of a chaotic trajectory prediction. -/
noncomputable def vptThreshold {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref : Fin N_t → E) : ℝ := (2 / 5 : ℝ) * avgTrajectoryEnergy u_ref

theorem vptThreshold_def {E : Type*} [NormedAddCommGroup E] {N_t : ℕ} (u_ref : Fin N_t → E) :
    vptThreshold u_ref = (2 / 5 : ℝ) * avgTrajectoryEnergy u_ref := by rfl

theorem vptThreshold_nonneg {E : Type*} [NormedAddCommGroup E] {N_t : ℕ} (u_ref : Fin N_t → E) :
    0 ≤ vptThreshold u_ref := mul_nonneg (by norm_num) (avgTrajectoryEnergy_nonneg u_ref)

/-- Predicate $\mathrm{exceedsVPTThreshold}(\mathbf{u}_{\mathrm{ref}}, \mathbf{u}, i)$ holding when
the prediction error at snapshot $i$ reaches or exceeds $0.4 E_{\mathrm{avg}}$. -/
def exceedsVPTThreshold {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (i : Fin N_t) : Prop := vptThreshold u_ref ≤ ‖u i - u_ref i‖

theorem exceedsVPTThreshold_def {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (i : Fin N_t) :
    exceedsVPTThreshold u_ref u i = (vptThreshold u_ref ≤ ‖u i - u_ref i‖) := by rfl

@[simp, grind =]
theorem exceedsVPTThreshold_iff {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (i : Fin N_t) :
    exceedsVPTThreshold u_ref u i ↔ vptThreshold u_ref ≤ ‖u i - u_ref i‖ := by rfl

theorem not_exceedsVPTThreshold_iff {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (i : Fin N_t) :
    ¬ exceedsVPTThreshold u_ref u i ↔ ‖u i - u_ref i‖ < vptThreshold u_ref := not_le

/-- Lyapunov time $t_{\mathrm{lyap}} = \lambda_{\max}^{-1}$, defined as the reciprocal of the
maximal Lyapunov exponent $\lambda_{\max}$. -/
noncomputable def lyapunovTime (lam_max : ℝ) : ℝ := lam_max⁻¹

theorem lyapunovTime_def (lam_max : ℝ) : lyapunovTime lam_max = lam_max⁻¹ := by rfl

theorem lyapunovTime_pos {lam_max : ℝ} (hlam : 0 < lam_max) : 0 < lyapunovTime lam_max :=
  inv_pos.mpr hlam

/-- Over one Lyapunov time $t = t_{\mathrm{lyap}} = \lambda_{\max}^{-1}$ (with
$\lambda_{\max} \neq 0$), the exponential divergence factor $\exp(\lambda_{\max} t)$ equals $e$. -/
@[simp, grind =]
theorem exp_mul_lyapunovTime {lam_max : ℝ} (hlam : lam_max ≠ 0) :
    Real.exp (lam_max * lyapunovTime lam_max) = Real.exp 1 := by
  unfold lyapunovTime; rw [mul_inv_cancel₀ hlam]

/-- Model of chaotic exponential trajectory divergence
$e^{\lambda_{\max} t} \|\mathbf{u}_{\mathrm{ref}}(0) - \mathbf{u}(0)\|$. -/
noncomputable def lyapunovDivergenceModel (lam_max t init_err : ℝ) : ℝ :=
  Real.exp (lam_max * t) * init_err

theorem lyapunovDivergenceModel_def (lam_max t init_err : ℝ) :
    lyapunovDivergenceModel lam_max t init_err = Real.exp (lam_max * t) * init_err := by rfl

@[simp, grind =]
theorem lyapunovDivergenceModel_zero (lam_max init_err : ℝ) :
    lyapunovDivergenceModel lam_max 0 init_err = init_err := by simp [lyapunovDivergenceModel]

/-- After one Lyapunov time $t = t_{\mathrm{lyap}}$, the modeled trajectory separation increases by
a factor of $e$. -/
theorem lyapunovDivergenceModel_at_lyapunovTime {lam_max : ℝ} (hlam : lam_max ≠ 0) (init_err : ℝ) :
    lyapunovDivergenceModel lam_max (lyapunovTime lam_max) init_err = Real.exp 1 * init_err := by
  unfold lyapunovDivergenceModel; rw [exp_mul_lyapunovTime hlam]

/-- After $m$ Lyapunov times $t = m \cdot t_{\mathrm{lyap}}$, the modeled trajectory separation
increases by a factor of $e^m$. -/
theorem lyapunovDivergenceModel_at_multiple {lam_max : ℝ} (hlam : lam_max ≠ 0) (m init_err : ℝ) :
    lyapunovDivergenceModel lam_max (m * lyapunovTime lam_max) init_err =
      Real.exp m * init_err := by
  unfold lyapunovDivergenceModel lyapunovTime
  have h_cancel : lam_max * (m * lam_max⁻¹) = m := by field_simp [hlam]
  rw [h_cancel]

/-- Combining the continuous-time derivative-fitting error bound with the VPT threshold: if the
continuous-time error bound $\frac{\varepsilon}{C}(e^{C t_i} - 1)$ at snapshot time $t_i \geq 0$ is
strictly below $0.4 E_{\mathrm{avg}}$, then the predicted trajectory remains valid at snapshot $i$.
-/
theorem vpt_valid_of_continuous_bound
    {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N_t : ℕ}
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (t : Fin N_t → ℝ) (i : Fin N_t)
    (ht : 0 ≤ t i)
    (hu_ref : ∀ s ∈ Set.Icc 0 (t i), HasDerivWithinAt u_ref (du_ref s) (Set.Icc 0 (t i)) s)
    (hu : ∀ s ∈ Set.Icc 0 (t i), HasDerivWithinAt u (g (u s) ϑ) (Set.Icc 0 (t i)) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 (t i), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C)
    (h_vpt : (ε / C) * (Real.exp (C * t i) - 1) < vptThreshold (fun j ↦ u_ref (t j))) :
    ¬ exceedsVPTThreshold (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) i := by
  rw [not_exceedsVPTThreshold_iff, norm_sub_rev]
  exact lt_of_le_of_lt
    (error_bound_continuous u_ref u du_ref g ϑ C ε (t i) ht hu_ref hu h_init ha hb hC) h_vpt

/-- Combining the discrete-time trajectory-fitting error bound with the VPT threshold: if the
discrete-time error bound $\varepsilon \frac{C^i - 1}{C - 1}$ at snapshot index $i$ is strictly
below $0.4 E_{\mathrm{avg}}$, then the predicted trajectory remains valid at snapshot $i$. -/
theorem vpt_valid_of_discrete_bound {E Θ : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ k < N_t, ‖u_ref (k + 1) - G (u_ref k) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC : 0 < C) (hC1 : C ≠ 1) (hu0 : u 0 = u_ref 0) (hu : ∀ k < N_t, u (k + 1) = G (u k) ϑ)
    (i : Fin N_t)
    (h_vpt : ε * ((C ^ (i : ℕ) - 1) / (C - 1)) < vptThreshold (fun j : Fin N_t ↦ u_ref j)) :
    ¬ exceedsVPTThreshold (fun j : Fin N_t ↦ u_ref j) (fun j : Fin N_t ↦ u j) i := by
  rw [not_exceedsVPTThreshold_iff]
  exact lt_of_le_of_lt
    (error_bound_discrete_of_le u_ref u G ϑ C ε N_t ha hb hC hC1 hu0 hu (le_of_lt i.isLt)) h_vpt

/-- In the contraction regime $0 < C < 1$, if the uniform asymptotic error bound
$\frac{\varepsilon}{1 - C}$ is strictly below the VPT threshold $0.4 E_{\mathrm{avg}}$, then the
predicted trajectory never exceeds the VPT threshold at any snapshot $i$. -/
theorem vpt_valid_of_discrete_contraction {E Θ : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ)
    (ha : ∀ k : ℕ, ‖u_ref (k + 1) - G (u_ref k) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 ≤ ε) (hu0 : u 0 = u_ref 0)
    (hu : ∀ k : ℕ, u (k + 1) = G (u k) ϑ)
    (h_vpt : ε / (1 - C) < vptThreshold (fun j : Fin N_t ↦ u_ref j)) (i : Fin N_t) :
    ¬ exceedsVPTThreshold (fun j : Fin N_t ↦ u_ref j) (fun j : Fin N_t ↦ u j) i := by
  rw [not_exceedsVPTThreshold_iff]
  exact lt_of_le_of_lt
    (error_bound_discrete_contraction_uniform u_ref u G ϑ C ε ha hb hC0 hC1 hε hu0 hu i) h_vpt

/-- Valid prediction time (Equation (10)):
$$\mathrm{VPT}(\mathbf{u}_{\mathrm{ref}}, \mathbf{u}, t_{1,\dots,N_t})
  = \min\left\{t_i \;\middle|\; \|\mathbf{u}(t_i) - \mathbf{u}_{\mathrm{ref}}(t_i)\|
    \ge 0.4 E_{\mathrm{avg}}\right\},$$
valued in `WithTop ℝ` so that trajectories never reaching the threshold $0.4 E_{\mathrm{avg}}$
receive `⊤` without introducing a finite default junk value. -/
noncomputable def validPredictionTime {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ) : WithTop ℝ :=
  ((@Finset.filter (Fin N_t) (exceedsVPTThreshold u_ref u) (Classical.decPred _)
    Finset.univ).image t).min

theorem validPredictionTime_def {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ) :
    validPredictionTime u_ref u t =
      ((@Finset.filter (Fin N_t) (exceedsVPTThreshold u_ref u) (Classical.decPred _)
        Finset.univ).image t).min := by
  rfl

/-- The valid prediction time is `⊤` if and only if the trajectory error stays strictly below
$0.4 E_{\mathrm{avg}}$ at every snapshot $i$. -/
theorem validPredictionTime_eq_top_iff {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ) :
    validPredictionTime u_ref u t = ⊤ ↔ ∀ i : Fin N_t, ¬ exceedsVPTThreshold u_ref u i := by
  classical
  rw [validPredictionTime_def, Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  simp

/-- If snapshot $i$ reaches or exceeds the VPT threshold $0.4 E_{\mathrm{avg}}$, then the valid
prediction time is at most $t_i$. -/
theorem validPredictionTime_le_of_exceeds {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ) {i : Fin N_t}
    (hi : exceedsVPTThreshold u_ref u i) :
    validPredictionTime u_ref u t ≤ (t i : WithTop ℝ) := by
  classical
  rw [validPredictionTime_def]
  exact Finset.min_le (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)

/-- A time $\tau \in \mathbb{R}$ is strictly below the valid prediction time if and only if every
snapshot reaching $0.4 E_{\mathrm{avg}}$ occurs strictly after $\tau$. -/
theorem lt_validPredictionTime_iff {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ) (τ : ℝ) :
    (τ : WithTop ℝ) < validPredictionTime u_ref u t ↔
      ∀ i : Fin N_t, exceedsVPTThreshold u_ref u i → τ < t i := by
  classical
  rw [validPredictionTime_def]
  constructor
  · intro h i hi
    have hle : ((Finset.univ.filter fun j : Fin N_t ↦
        exceedsVPTThreshold u_ref u j).image t).min ≤ (t i : WithTop ℝ) :=
      Finset.min_le (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
    exact WithTop.coe_lt_coe.mp (lt_of_lt_of_le h hle)
  · intro h
    cases hmin : ((Finset.univ.filter fun j : Fin N_t ↦
        exceedsVPTThreshold u_ref u j).image t).min with
    | top => exact WithTop.coe_lt_top τ
    | coe m =>
      have hm := Finset.mem_of_min hmin
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      exact WithTop.coe_lt_coe.mpr (h i (Finset.mem_filter.mp hi).2)

/-- Whenever at least one snapshot reaches or exceeds the VPT threshold, the valid prediction time
is attained at some exceeding snapshot $i$. -/
theorem validPredictionTime_mem {E : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : Fin N_t → E) (t : Fin N_t → ℝ)
    (hex : ∃ i : Fin N_t, exceedsVPTThreshold u_ref u i) :
    ∃ i : Fin N_t,
      exceedsVPTThreshold u_ref u i ∧ validPredictionTime u_ref u t = (t i : WithTop ℝ) := by
  classical
  rcases hex with ⟨i0, hi0⟩
  have hne : ((Finset.univ.filter fun j : Fin N_t ↦
      exceedsVPTThreshold u_ref u j).image t).Nonempty :=
    ⟨t i0, Finset.mem_image.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  rcases Finset.mem_image.mp (Finset.mem_of_min hm) with ⟨i, hi, rfl⟩
  exact ⟨i, (Finset.mem_filter.mp hi).2, by rw [validPredictionTime_def, hm]⟩

/-- Continuous-time VPT lower bound from Theorem 3.1: on non-negative snapshot times $t_j \ge 0$,
if the Grönwall error bound $\frac{\varepsilon}{C}(e^{C t_i} - 1)$ at snapshot $i$ is strictly
below $0.4 E_{\mathrm{avg}}$, then $\mathrm{VPT} > t_i$. -/
theorem validPredictionTime_gt_of_continuous_bound
    {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N_t : ℕ}
    (u_ref u du_ref : ℝ → E) (g : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (t : Fin N_t → ℝ) (i : Fin N_t)
    (ht_nonneg : ∀ j : Fin N_t, 0 ≤ t j)
    (hu_ref : ∀ s ∈ Set.Icc 0 (t i), HasDerivWithinAt u_ref (du_ref s) (Set.Icc 0 (t i)) s)
    (hu : ∀ s ∈ Set.Icc 0 (t i), HasDerivWithinAt u (g (u s) ϑ) (Set.Icc 0 (t i)) s)
    (h_init : u 0 = u_ref 0) (ha : ∀ s ∈ Set.Icc 0 (t i), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) (hC : 0 < C)
    (h_vpt : (ε / C) * (Real.exp (C * t i) - 1) < vptThreshold (fun j ↦ u_ref (t j))) :
    (t i : WithTop ℝ) < validPredictionTime (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) t := by
  rw [lt_validPredictionTime_iff]
  intro j hj
  by_contra hle
  push Not at hle
  have hsub : Set.Icc 0 (t j) ⊆ Set.Icc 0 (t i) := Set.Icc_subset_Icc_right hle
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (ha 0 ⟨le_rfl, ht_nonneg i⟩)
  have hbound_le : (ε / C) * (Real.exp (C * t j) - 1) ≤ (ε / C) * (Real.exp (C * t i) - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε hC.le)
    have hexp : Real.exp (C * t j) ≤ Real.exp (C * t i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hC.le)
    linarith
  have hnot := vpt_valid_of_continuous_bound u_ref u du_ref g ϑ C ε t j (ht_nonneg j)
    (fun s hs ↦ (hu_ref s (hsub hs)).mono hsub) (fun s hs ↦ (hu s (hsub hs)).mono hsub)
    h_init (fun s hs ↦ ha s (hsub hs)) hb hC (lt_of_le_of_lt hbound_le h_vpt)
  exact hnot hj

/-- Discrete-time VPT lower bound from Theorem 3.2: on strictly increasing snapshot times, if the
discrete error bound $\varepsilon \frac{C^j - 1}{C - 1}$ is strictly below $0.4 E_{\mathrm{avg}}$
at snapshot $i$, then $\mathrm{VPT} > t_i$. -/
theorem validPredictionTime_gt_of_discrete_bound
    {E Θ : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (t : Fin N_t → ℝ)
    (ht_mono : StrictMono t)
    (ha : ∀ k < N_t, ‖u_ref (k + 1) - G (u_ref k) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC : 0 < C) (hC1 : C ≠ 1) (hu0 : u 0 = u_ref 0) (hu : ∀ k < N_t, u (k + 1) = G (u k) ϑ)
    (i : Fin N_t)
    (h_vpt : ε * ((C ^ (i : ℕ) - 1) / (C - 1)) < vptThreshold (fun j : Fin N_t ↦ u_ref j)) :
    (t i : WithTop ℝ) <
      validPredictionTime (fun j : Fin N_t ↦ u_ref j) (fun j : Fin N_t ↦ u j) t := by
  rw [lt_validPredictionTime_iff]
  intro j hj
  by_contra hle
  push Not at hle
  have hji : (j : ℕ) ≤ (i : ℕ) := ht_mono.le_iff_le.mp hle
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (ha 0 (Fin.pos j))
  have hbound_le : ε * ((C ^ (j : ℕ) - 1) / (C - 1)) ≤ ε * ((C ^ (i : ℕ) - 1) / (C - 1)) := by
    rw [← discreteErrorBound_def, ← discreteErrorBound_def,
      discreteErrorBound_eq_geom_sum hC1, discreteErrorBound_eq_geom_sum hC1]
    refine mul_le_mul_of_nonneg_left ?_ hε
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hji)
      fun m _ _ ↦ pow_nonneg hC.le m
  have hnot := vpt_valid_of_discrete_bound u_ref u G ϑ C ε ha hb hC hC1 hu0 hu j
    (lt_of_le_of_lt hbound_le h_vpt)
  exact hnot hj

/-- In the contraction regime $0 < C < 1$, when $\frac{\varepsilon}{1 - C} < 0.4 E_{\mathrm{avg}}$,
the trajectory never exceeds the VPT threshold, so $\mathrm{VPT} = \top$. -/
theorem validPredictionTime_eq_top_of_discrete_contraction
    {E Θ : Type*} [NormedAddCommGroup E] {N_t : ℕ}
    (u_ref u : ℕ → E) (G : E → Θ → E) (ϑ : Θ) (C ε : ℝ) (t : Fin N_t → ℝ)
    (ha : ∀ k : ℕ, ‖u_ref (k + 1) - G (u_ref k) ϑ‖ ≤ ε)
    (hb : ∀ a b : E, ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖)
    (hC0 : 0 < C) (hC1 : C < 1) (hε : 0 ≤ ε) (hu0 : u 0 = u_ref 0)
    (hu : ∀ k : ℕ, u (k + 1) = G (u k) ϑ)
    (h_vpt : ε / (1 - C) < vptThreshold (fun j : Fin N_t ↦ u_ref j)) :
    validPredictionTime (fun j : Fin N_t ↦ u_ref j) (fun j : Fin N_t ↦ u j) t = ⊤ :=
  (validPredictionTime_eq_top_iff _ _ _).mpr
    (vpt_valid_of_discrete_contraction u_ref u G ϑ C ε ha hb hC0 hC1 hε hu0 hu h_vpt)

end Papers.arxiv_2210_14675
