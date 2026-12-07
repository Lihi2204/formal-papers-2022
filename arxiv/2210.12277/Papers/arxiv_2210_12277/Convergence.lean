module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12277.Assumptions
public import Papers.arxiv_2210_12277.ProximalDistance
public import Papers.arxiv_2210_12277.StochasticProcess
public import Papers.arxiv_2210_12277.Recurrence

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# L² Stability Bounds and Almost Sure Convergence (`arXiv:2210.12277v4`)

Uniform `L²` iterate and gradient stability bounds (Proposition `\ref{prop_bound}`) and almost
sure convergence of the projected stochastic proximal distance iterates to the unique constrained
minimizer (Theorem `\ref{prop_conv}`) for *The Stochastic Proximal Distance Algorithm*
(`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».sqGradAtMinAvg`,
  `Papers.«arxiv-2210.12277».iterSqBoundConst`,
  `Papers.«arxiv-2210.12277».gradSqBoundConst`: the noise constant
  `G^2 = n⁻¹ ∑_i ‖g_i(θ_*)‖^2`, iterate `L²` bound `r^2`, and gradient `L²` bound `c^2` from
  Proposition `\ref{prop_bound}`.
* `Papers.«arxiv-2210.12277».proxStep_satisfies_implicit_step`: verification that the scaled
  proximal operator `proxStep (penaltySchedule ρ₁ γ k) (f i) (convexProj C θ)` satisfies the
  implicit gradient update equation (`\eqref{imp_update_1st}`).
* `Papers.«arxiv-2210.12277».expected_proj_dist_sq_le`,
  `Papers.«arxiv-2210.12277».expected_grad_proj_sq_le`: **Proposition 2 (`\label{prop_bound}` (a)
  and (b))**, establishing uniform `L²` bounds on `‖P_C(θ_k) - θ_*‖^2` and
  `‖∇f(P_C(θ_k); z_{ξ_{k+1}})‖^2`.
* `Papers.«arxiv-2210.12277».ae_tendsto_proj_spdIterate`: **Theorem 1 (`\label{prop_conv}`)**,
  establishing almost sure convergence `P_C(θ_k) → θ_*` via the Robbins–Siegmund
  almost-supermartingale convergence theorem (`Lemma \ref{supermart}`).

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):

* Proposition `\ref{prop_bound}` (lines 252–258, proof lines 628–671): `sqGradAtMinAvg`,
  `iterSqBoundConst`, `gradSqBoundConst`, `expected_proj_dist_sq_le`, `expected_grad_proj_sq_le`.
* Theorem `\ref{prop_conv}` & Lemma `\ref{supermart}` (lines 262–264, proof lines 675–750):
  `ae_tendsto_proj_spdIterate`.

Standing domain conventions: `C.Nonempty`, `0 < ρ₁`, `0 < n`, and the index convention `θ_{k+1}`
driven by `ξ_{k+1}` and `ρ_{k+1}` aligning 0-indexed `ℕ` sequences with 1-indexed `k ≥ 1` steps.
-/

public section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_12277

/-! ### Stability constants `G²`, `r²`, `c²` (`Proposition \ref{prop_bound}`) -/

section StabilityConstants

variable {E : Type*}

/-- Average squared component gradient norm at the constrained minimizer `θ_*`:
`G^2 := n⁻¹ * ∑ i : Fin n, ‖g i θ_*‖ ^ 2` (`main.tex` Proposition `\ref{prop_bound}`). -/
noncomputable def sqGradAtMinAvg [NormedAddCommGroup E] {n : ℕ}
    (g : Fin n → E → E) (θstar : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i θstar‖ ^ 2

/-- Definitional formula for `sqGradAtMinAvg`. -/
theorem sqGradAtMinAvg_def [NormedAddCommGroup E] {n : ℕ}
    (g : Fin n → E → E) (θstar : E) :
    sqGradAtMinAvg g θstar = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i θstar‖ ^ 2 := (rfl)

/-- Nonnegativity of `sqGradAtMinAvg g θstar`. -/
theorem sqGradAtMinAvg_nonneg [NormedAddCommGroup E] {n : ℕ}
    (g : Fin n → E → E) (θstar : E) :
    0 ≤ sqGradAtMinAvg g θstar := by
  rw [sqGradAtMinAvg_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Under `IsUniformIIDSampling μ ξ`, `𝔼[‖g (ξ k) θ_*‖ ^ 2] = sqGradAtMinAvg g θ_*`. -/
theorem integral_sq_grad_at_min_eq [NormedAddCommGroup E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ξ : ℕ → Ω → Fin n}
    (hξ : IsUniformIIDSampling μ ξ) (g : Fin n → E → E) (θstar : E) (k : ℕ) :
    ∫ ω, ‖g (ξ k ω) θstar‖ ^ 2 ∂μ = sqGradAtMinAvg g θstar :=
  integral_comp_uniform hξ k (fun i ↦ ‖g i θstar‖ ^ 2)

/-- Uniform `L²` iterate-error bound constant `r^2` from `main.tex` Proposition `\ref{prop_bound}`
(a): `exp(4 L^2 s / ρ₁^2) * (4 G^2 s / ρ₁^2 + d₀^2)`, where `s = invTwoGammaSum γ`. -/
noncomputable def iterSqBoundConst (ρ₁ γ L Gsq d₀Sq : ℝ) : ℝ :=
  Real.exp (4 * L ^ 2 * invTwoGammaSum γ / ρ₁ ^ 2) *
    (4 * Gsq * invTwoGammaSum γ / ρ₁ ^ 2 + d₀Sq)

/-- Definitional formula for `iterSqBoundConst`. -/
theorem iterSqBoundConst_def (ρ₁ γ L Gsq d₀Sq : ℝ) :
    iterSqBoundConst ρ₁ γ L Gsq d₀Sq =
      Real.exp (4 * L ^ 2 * invTwoGammaSum γ / ρ₁ ^ 2) *
        (4 * Gsq * invTwoGammaSum γ / ρ₁ ^ 2 + d₀Sq) := (rfl)

/-- Nonnegativity of `iterSqBoundConst ρ₁ γ L Gsq d₀Sq` for `1 / 2 < γ`, `0 ≤ Gsq`, `0 ≤ d₀Sq`. -/
theorem iterSqBoundConst_nonneg {ρ₁ γ L Gsq d₀Sq : ℝ} (hγ : 1 / 2 < γ)
    (hG : 0 ≤ Gsq) (hd : 0 ≤ d₀Sq) :
    0 ≤ iterSqBoundConst ρ₁ γ L Gsq d₀Sq := by
  have hs : 0 ≤ invTwoGammaSum γ := (invTwoGammaSum_pos hγ).le
  rw [iterSqBoundConst_def]
  positivity

/-- Uniform `L²` gradient-norm bound constant `c^2 := 2 * (G^2 + r^2 * L^2)` from `main.tex`
Proposition `\ref{prop_bound}` (b). -/
def gradSqBoundConst (L Gsq rSq : ℝ) : ℝ :=
  2 * (Gsq + rSq * L ^ 2)

/-- Definitional formula for `gradSqBoundConst`. -/
theorem gradSqBoundConst_def (L Gsq rSq : ℝ) :
    gradSqBoundConst L Gsq rSq = 2 * (Gsq + rSq * L ^ 2) := (rfl)

/-- Nonnegativity of `gradSqBoundConst L Gsq rSq` for `0 ≤ Gsq` and `0 ≤ rSq`. -/
theorem gradSqBoundConst_nonneg {L Gsq rSq : ℝ} (hG : 0 ≤ Gsq) (hr : 0 ≤ rSq) :
    0 ≤ gradSqBoundConst L Gsq rSq := by
  rw [gradSqBoundConst_def]
  positivity

end StabilityConstants

/-! ### Implicit proximal update realization and `L²` bounds (`Proposition \ref{prop_bound}`) -/

section L2Bounds

variable {Ω E : Type*}

/-- Under `IsRobbinsMonroPenalty ρ₁ γ` and `HasConvexDiffComponents f g`, the canonical scaled
proximal operator `proxStep (penaltySchedule ρ₁ γ k) (f i) (convexProj C θ)` satisfies the
implicit gradient update equation (`\eqref{imp_update_1st}`). -/
theorem proxStep_satisfies_implicit_step [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ₁ γ : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hcom : HasConvexDiffComponents f g)
    (C : Set E) (k : ℕ) (i : Fin n) (θ : E) :
    proxStep (penaltySchedule ρ₁ γ (k + 1)) (f i) (Optimization.convexProj C θ) =
      Optimization.convexProj C θ -
        (penaltySchedule ρ₁ γ (k + 1))⁻¹ •
          g i (proxStep (penaltySchedule ρ₁ γ (k + 1)) (f i) (Optimization.convexProj C θ)) := by
  have hρ : 0 < penaltySchedule ρ₁ γ (k + 1) :=
    penaltySchedule_pos (isRobbinsMonroPenalty_iff.mp hRM).1 (Nat.succ_pos k)
  have hi := (hasConvexDiffComponents_iff.mp hcom).2 i
  have hcont : Continuous (f i) :=
    Differentiable.continuous fun x ↦ (hi.2 x).differentiableAt
  exact proxStep_eq_sub_inv_smul_grad hρ hi.1 hcont hi.2 (Optimization.convexProj C θ)

/-- Single-step expected squared distance recursion (`main.tex` line 661) before applying
Lemma `\ref{lemma_bound}`. -/
private lemma expected_proj_dist_sq_succ_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [ProperSpace E] {ρ₁ γ L : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) (k : ℕ) :
    ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ (k + 1) ω) - constrainedMin hFC‖ ^ 2 ∂μ ≤
      (1 + 4 * L ^ 2 / (penaltySchedule ρ₁ γ (k + 1)) ^ 2) *
          (∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
            constrainedMin hFC‖ ^ 2 ∂μ) +
        4 * sqGradAtMinAvg g (constrainedMin hFC) / (penaltySchedule ρ₁ γ (k + 1)) ^ 2 := by
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨hCne, hCcl, hCconv, _, _, _⟩
  set θstar : E := constrainedMin hFC
  have hθstar_mem : θstar ∈ C := constrainedMin_mem hFC
  have hθstar_min : IsMinOn (finiteSumAvg f) C θstar := isMinOn_constrainedMin hFC
  set ρ : ℝ := penaltySchedule ρ₁ γ (k + 1)
  have hρ : 0 < ρ := penaltySchedule_pos (isRobbinsMonroPenalty_iff.mp hRM).1 (Nat.succ_pos k)
  let V : ℕ → Ω → ℝ := fun m ω ↦
    ‖Optimization.convexProj C (spdIterate step θ₀ ξ m ω) - θstar‖ ^ 2
  let gap : Ω → ℝ := fun ω ↦
    f (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
      f (ξ (k + 1) ω) θstar
  let g0sq : Ω → ℝ := fun ω ↦ ‖g (ξ (k + 1) ω) θstar‖ ^ 2
  have hpt : ∀ ω : Ω,
      V (k + 1) ω ≤
        (1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω + (4 / ρ ^ 2) * g0sq ω := by
    intro ω
    have hrec_step : spdIterate step θ₀ ξ (k + 1) ω =
        Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
          ρ⁻¹ • g (ξ (k + 1) ω) (spdIterate step θ₀ ξ (k + 1) ω) := by
      rw [spdIterate_succ_apply]
      exact hstep k (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω)
    exact proj_norm_sub_sq_step_smooth_le hρ hCne hCcl hCconv hθstar_mem
      ((hasConvexDiffComponents_iff.mp hcom).2 (ξ (k + 1) ω)).1
      ((hasUniformLipschitzGrad_iff.mp hLip) (ξ (k + 1) ω)) hrec_step
  have hint_Vk1 : Integrable (V (k + 1)) μ :=
    integrable_comp_spdIterate step θ₀ hξ
      (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) (k + 1)
  have hint_Vk : Integrable (V k) μ :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hint_gap : Integrable gap μ :=
    integrable_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ f i (Optimization.convexProj C x) - f i θstar) k
  have hint_g0 : Integrable g0sq μ :=
    integrable_comp_spdIterate_succ step θ₀ hξ (fun _ i ↦ ‖g i θstar‖ ^ 2) k
  have hint_rhs : Integrable
      (fun ω ↦ (1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω + (4 / ρ ^ 2) * g0sq ω) μ :=
    ((hint_Vk.const_mul _).sub (hint_gap.const_mul _)).add (hint_g0.const_mul _)
  have hint_mono : ∫ ω, V (k + 1) ω ∂μ ≤
      ∫ ω, ((1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω + (4 / ρ ^ 2) * g0sq ω) ∂μ :=
    integral_mono hint_Vk1 hint_rhs hpt
  have hint_add :
      (∫ ω, ((1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω + (4 / ρ ^ 2) * g0sq ω) ∂μ) =
        (∫ ω, ((1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω) ∂μ) +
          (∫ ω, (4 / ρ ^ 2) * g0sq ω ∂μ) :=
    integral_add ((hint_Vk.const_mul _).sub (hint_gap.const_mul _)) (hint_g0.const_mul _)
  have hint_sub :
      (∫ ω, ((1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω) ∂μ) =
        (∫ ω, (1 + 4 * L ^ 2 / ρ ^ 2) * V k ω ∂μ) - (∫ ω, (2 / ρ) * gap ω ∂μ) :=
    integral_sub (hint_Vk.const_mul _) (hint_gap.const_mul _)
  have hint_lin :
      (∫ ω, ((1 + 4 * L ^ 2 / ρ ^ 2) * V k ω - (2 / ρ) * gap ω + (4 / ρ ^ 2) * g0sq ω) ∂μ) =
        (1 + 4 * L ^ 2 / ρ ^ 2) * (∫ ω, V k ω ∂μ) - (2 / ρ) * (∫ ω, gap ω ∂μ) +
          (4 / ρ ^ 2) * (∫ ω, g0sq ω ∂μ) := by
    rw [hint_add, hint_sub, integral_const_mul, integral_const_mul, integral_const_mul]
  have hgap_int : ∫ ω, gap ω ∂μ =
      ∫ ω, (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f θstar) ∂μ := by
    rw [integral_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ f i (Optimization.convexProj C x) - f i θstar) k]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_sub_distrib, mul_sub, finiteSumAvg_apply]
  have hgap_nonneg : 0 ≤ ∫ ω, gap ω ∂μ := by
    rw [hgap_int]
    refine integral_nonneg fun ω ↦ ?_
    have hp_mem : Optimization.convexProj C (spdIterate step θ₀ ξ k ω) ∈ C :=
      Optimization.convexProj_mem hCne hCcl hCconv _
    exact sub_nonneg.mpr (hθstar_min hp_mem)
  have hg0_int : ∫ ω, g0sq ω ∂μ = sqGradAtMinAvg g θstar :=
    integral_sq_grad_at_min_eq hξ g θstar (k + 1)
  have h2ρ_nn : 0 ≤ 2 / ρ := by positivity
  have hterm_gap : 0 ≤ (2 / ρ) * ∫ ω, gap ω ∂μ := mul_nonneg h2ρ_nn hgap_nonneg
  have hterm_g0 : (4 / ρ ^ 2) * ∫ ω, g0sq ω ∂μ = 4 * sqGradAtMinAvg g θstar / ρ ^ 2 := by
    rw [hg0_int]; ring
  linarith [hint_mono, hint_lin, hterm_gap, hterm_g0]

/-- **Proposition 2 (`main.tex` `\label{prop_bound}` (a))**: under Assumptions `\ref{rm_cond}`,
`\ref{conv_FC}`, `\ref{conv_com}`, and `\ref{lsmooth}`, for every iteration `k : ℕ`,
`𝔼[‖P_C(θ_k) - θ_*‖^2] ≤ r^2`. -/
theorem expected_proj_dist_sq_le [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) (k : ℕ) :
    ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - constrainedMin hFC‖ ^ 2 ∂μ ≤
      iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g (constrainedMin hFC))
        (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2) := by
  set θstar : E := constrainedMin hFC
  set Gsq : ℝ := sqGradAtMinAvg g θstar
  let y : ℕ → ℝ := fun m ↦
    ∫ ω, ‖Optimization.convexProj C (spdIterate step θ₀ ξ m ω) - θstar‖ ^ 2 ∂μ
  let a : ℕ → ℝ := fun m ↦ 4 * L ^ 2 * ((penaltySchedule ρ₁ γ m) ^ 2)⁻¹
  let b : ℕ → ℝ := fun m ↦ 4 * Gsq * ((penaltySchedule ρ₁ γ m) ^ 2)⁻¹
  have hy0 : y 0 = ‖Optimization.convexProj C θ₀ - θstar‖ ^ 2 := by
    simp [y, spdIterate_zero_apply]
  have hy_nn : ∀ m, 0 ≤ y m := fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have ha_nn : ∀ m, 0 ≤ a m := fun m ↦ by positivity
  have hb_nn : ∀ m, 0 ≤ b m := fun m ↦ by
    have hG : 0 ≤ Gsq := sqGradAtMinAvg_nonneg g θstar
    positivity
  have hinv_sum := summable_inv_sq_penaltySchedule hRM
  have ha_sum : Summable (fun i : ℕ ↦ a (i + 1)) := hinv_sum.mul_left (4 * L ^ 2)
  have hb_sum : Summable (fun i : ℕ ↦ b (i + 1)) := hinv_sum.mul_left (4 * Gsq)
  have hrec : ∀ m : ℕ, 1 ≤ m → y m ≤ (1 + a m) * y (m - 1) + b m := by
    intro m hm
    cases m with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel, a, b]
      exact expected_proj_dist_sq_succ_le hRM hFC hcom hLip hstep θ₀ hξ j
  have hbound := seq_bound_of_mul_add_rec hy_nn ha_nn hb_nn ha_sum hb_sum hrec k
  have htsum_a : (∑' i : ℕ, a (i + 1)) = 4 * L ^ 2 * invTwoGammaSum γ / ρ₁ ^ 2 := by
    have hmul : (∑' i : ℕ, a (i + 1)) =
        (4 * L ^ 2) * ∑' i : ℕ, ((penaltySchedule ρ₁ γ (i + 1)) ^ 2)⁻¹ :=
      tsum_mul_left
    rw [hmul, tsum_inv_sq_penaltySchedule]
    ring
  have htsum_b : (∑' i : ℕ, b (i + 1)) = 4 * Gsq * invTwoGammaSum γ / ρ₁ ^ 2 := by
    have hmul : (∑' i : ℕ, b (i + 1)) =
        (4 * Gsq) * ∑' i : ℕ, ((penaltySchedule ρ₁ γ (i + 1)) ^ 2)⁻¹ :=
      tsum_mul_left
    rw [hmul, tsum_inv_sq_penaltySchedule]
    ring
  rw [htsum_a, htsum_b, hy0] at hbound
  rw [iterSqBoundConst_def]
  linarith

/-- **Proposition 2 (`main.tex` `\label{prop_bound}` (b))**: under Assumptions `\ref{rm_cond}`,
`\ref{conv_FC}`, `\ref{conv_com}`, and `\ref{lsmooth}`, for every iteration `k : ℕ`,
`𝔼[‖g (ξ_{k+1}) (P_C(θ_k))‖^2] ≤ c^2`. -/
theorem expected_grad_proj_sq_le [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) (k : ℕ) :
    ∫ ω, ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2 ∂μ ≤
      gradSqBoundConst L (sqGradAtMinAvg g (constrainedMin hFC))
        (iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g (constrainedMin hFC))
          (‖Optimization.convexProj C θ₀ - constrainedMin hFC‖ ^ 2)) := by
  set θstar : E := constrainedMin hFC
  let lhs : Ω → ℝ := fun ω ↦
    ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2
  let g0sq : Ω → ℝ := fun ω ↦ ‖g (ξ (k + 1) ω) θstar‖ ^ 2
  let dsq : Ω → ℝ := fun ω ↦
    ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2
  have hpt : ∀ ω : Ω, lhs ω ≤ 2 * (g0sq ω + L ^ 2 * dsq ω) := fun ω ↦
    norm_grad_proj_sq_le ((hasUniformLipschitzGrad_iff.mp hLip) (ξ (k + 1) ω)) C
      (spdIterate step θ₀ ξ k ω) θstar
  have hint_lhs : Integrable lhs μ :=
    integrable_comp_spdIterate_succ step θ₀ hξ (fun x i ↦ ‖g i (Optimization.convexProj C x)‖ ^ 2) k
  have hint_g0 : Integrable g0sq μ :=
    integrable_comp_spdIterate_succ step θ₀ hξ (fun _ i ↦ ‖g i θstar‖ ^ 2) k
  have hint_dsq : Integrable dsq μ :=
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hint_rhs : Integrable (fun ω ↦ 2 * (g0sq ω + L ^ 2 * dsq ω)) μ :=
    (hint_g0.add (hint_dsq.const_mul (L ^ 2))).const_mul 2
  have hint_mono : ∫ ω, lhs ω ∂μ ≤ ∫ ω, 2 * (g0sq ω + L ^ 2 * dsq ω) ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  have hint_lin : (∫ ω, 2 * (g0sq ω + L ^ 2 * dsq ω) ∂μ) =
      2 * ((∫ ω, g0sq ω ∂μ) + L ^ 2 * (∫ ω, dsq ω ∂μ)) := by
    rw [integral_const_mul, integral_add hint_g0 (hint_dsq.const_mul (L ^ 2)), integral_const_mul]
  have hg0_eq : ∫ ω, g0sq ω ∂μ = sqGradAtMinAvg g θstar :=
    integral_sq_grad_at_min_eq hξ g θstar (k + 1)
  have hdsq_le := expected_proj_dist_sq_le hRM hFC hcom hLip hstep θ₀ hξ k
  rw [gradSqBoundConst_def]
  have hmul_L : L ^ 2 * (∫ ω, dsq ω ∂μ) ≤
      iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g θstar)
        (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2) * L ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hdsq_le (sq_nonneg L)
  linarith [hint_mono, hint_lin, hg0_eq, hmul_L]

end L2Bounds

/-! ### Almost sure convergence (`Theorem \ref{prop_conv}`) -/

section AlmostSureConvergence

variable {Ω E : Type*}

/-- Deterministic subsequence convergence step (`main.tex` lines 723–748): if `C` is closed and
convex, `F` is continuous, strictly convex, and coercive in a proper normed space with unique
constrained minimizer `θstar`, `∑_{k=0}^∞ w_k = +∞` with `w_k ≥ 0`, `p_k ∈ C` satisfies
`∑_{k=0}^∞ w_k (F(p_k) - F(θstar)) < +∞`, and `‖p_k - θstar‖^2 → v`, then `p_k → θstar`. -/
private lemma tendsto_of_summable_weighted_gap_of_tendsto_dist_sq [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {C : Set E} {F : E → ℝ}
    (hFC : IsConvexCoerciveProblem C F) {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (hw_div : ¬ Summable w) {p : ℕ → E} (hpC : ∀ k, p k ∈ C)
    (hgap_sum : Summable (fun k ↦ w k * (F (p k) - F (constrainedMin hFC))))
    {v : ℝ} (hv : Tendsto (fun k ↦ ‖p k - constrainedMin hFC‖ ^ 2) atTop (𝓝 v)) :
    Tendsto p atTop (𝓝 (constrainedMin hFC)) := by
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨_, hCcl, _, hF_cont, _, hF_coer⟩
  set θstar : E := constrainedMin hFC
  have hθstar_min : IsMinOn F C θstar := isMinOn_constrainedMin hFC
  have hgap_nn : ∀ k, 0 ≤ F (p k) - F θstar := fun k ↦ sub_nonneg.mpr (hθstar_min (hpC k))
  have hinf_small : ∀ m : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ F (p k) - F θstar < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m K
    by_contra hno
    push Not at hno
    set ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    have hdom : ∀ k : ℕ, K ≤ k → ε * w k ≤ w k * (F (p k) - F θstar) := by
      intro k hk
      calc ε * w k ≤ (F (p k) - F θstar) * w k :=
            mul_le_mul_of_nonneg_right (hno k hk) (hw_nn k)
        _ = w k * (F (p k) - F θstar) := mul_comm _ _
    have hsum_shift : Summable (fun j : ℕ ↦ w (j + K) * (F (p (j + K)) - F θstar)) :=
      (summable_nat_add_iff K).mpr hgap_sum
    have hsum_eps : Summable (fun j : ℕ ↦ ε * w (j + K)) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg hε.le (hw_nn (j + K)))
        (fun j ↦ hdom (j + K) (Nat.le_add_left K j)) hsum_shift
    have hsum_w_shift : Summable (fun j : ℕ ↦ w (j + K)) := by
      simpa [hε.ne'] using hsum_eps.mul_left ε⁻¹
    exact hw_div ((summable_nat_add_iff K).mp hsum_w_shift)
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hinf_small 0 0))
    (fun m prev ↦ Classical.choose (hinf_small (m + 1) (prev + 1)))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hspec := (Classical.choose_spec (hinf_small (m + 1) (φ m + 1))).1
    exact Nat.lt_of_succ_le hspec
  have hφ_gap : ∀ m : ℕ, F (p (φ m)) - F θstar < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hinf_small 0 0)).2
    | succ m => exact (Classical.choose_spec (hinf_small (m + 1) (φ m + 1))).2
  have hφ_tend : Tendsto (fun m : ℕ ↦ F (p (φ m))) atTop (𝓝 (F θstar)) := by
    have hsub_tend : Tendsto (fun m : ℕ ↦ F (p (φ m)) - F θstar) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ hgap_nn (φ m)) (fun m ↦ ?_)
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using (hφ_gap m).le
    simpa using hsub_tend.add_const (F θstar)
  have hsublevel_bdd : Bornology.IsBounded {x : E | F x ≤ F θstar + 1} :=
    hF_coer.isBounded_sublevel (F θstar + 1)
  have hsublevel_compact : IsCompact {x : E | F x ≤ F θstar + 1} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hF_cont continuous_const) hsublevel_bdd
  have hmem_sub : ∀ m : ℕ, p (φ m) ∈ {x : E | F x ≤ F θstar + 1} := by
    intro m
    change F (p (φ m)) ≤ F θstar + 1
    have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
    linarith [hφ_gap m]
  obtain ⟨θlim, hθlim_mem_sub, ψ, hψ_mono, hψ_tend⟩ :=
    hsublevel_compact.tendsto_subseq hmem_sub
  have hθlim_C : θlim ∈ C :=
    hCcl.mem_of_tendsto hψ_tend (Eventually.of_forall fun j ↦ hpC (φ (ψ j)))
  have hF_lim1 : Tendsto (fun j : ℕ ↦ F (p (φ (ψ j)))) atTop (𝓝 (F θlim)) :=
    (hF_cont.tendsto θlim).comp hψ_tend
  have hF_lim2 : Tendsto (fun j : ℕ ↦ F (p (φ (ψ j)))) atTop (𝓝 (F θstar)) :=
    hφ_tend.comp hψ_mono.tendsto_atTop
  have hFeq : F θlim = F θstar := tendsto_nhds_unique hF_lim1 hF_lim2
  have hθlim_min : IsMinOn F C θlim := fun x hx ↦ hFeq.symm ▸ hθstar_min hx
  have hθlim_eq : θlim = θstar := eq_constrainedMin_of_isMinOn hFC hθlim_C hθlim_min
  subst hθlim_eq
  have hV_sub : Tendsto (fun j : ℕ ↦ ‖p (φ (ψ j)) - θstar‖ ^ 2) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun j : ℕ ↦ p (φ (ψ j)) - θstar) atTop (𝓝 0) := by
      simpa using hψ_tend.sub_const θstar
    simpa using (hsub0.norm.pow 2)
  have hv0 : v = 0 := tendsto_nhds_unique (hv.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hV_sub
  rw [hv0] at hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖p k - θstar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact hnorm_sq

/-- **Theorem 1 (`main.tex` `\label{prop_conv}`)**: under Assumptions `\ref{rm_cond}`,
`\ref{conv_FC}`, `\ref{conv_com}`, and `\ref{lsmooth}`, the projected stochastic proximal distance
iterates `P_C(θ_k)` converge almost surely to the unique constrained minimizer
`θ_* = argmin_{θ ∈ C} F(θ)`. -/
theorem ae_tendsto_proj_spdIterate [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {ρ₁ γ L : ℝ} (hRM : IsRobbinsMonroPenalty ρ₁ γ) {n : ℕ}
    {C : Set E} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hFC : IsConvexCoerciveProblem C (finiteSumAvg f))
    (hcom : HasConvexDiffComponents f g) (hLip : HasUniformLipschitzGrad L f g)
    {step : ℕ → Fin n → E → E}
    (hstep : ∀ (k : ℕ) (i : Fin n) (θ : E),
      step (k + 1) i θ =
        Optimization.convexProj C θ - (penaltySchedule ρ₁ γ (k + 1))⁻¹ • g i (step (k + 1) i θ))
    (θ₀ : E) {ξ : ℕ → Ω → Fin n} (hξ : IsUniformIIDSampling μ ξ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ Optimization.convexProj C (spdIterate step θ₀ ξ k ω))
      atTop (𝓝 (constrainedMin hFC)) := by
  rcases isConvexCoerciveProblem_iff.mp hFC with ⟨hCne, hCcl, hCconv, _, _, _⟩
  have hρ₁ : 0 < ρ₁ := (isRobbinsMonroPenalty_iff.mp hRM).1
  set θstar : E := constrainedMin hFC
  have hθstar_mem : θstar ∈ C := constrainedMin_mem hFC
  have hθstar_min : IsMinOn (finiteSumAvg f) C θstar := isMinOn_constrainedMin hFC
  let V : ℕ → Ω → ℝ := fun k ω ↦
    ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2
  let β : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let D : ℕ → Ω → ℝ := fun k ω ↦
    (2 / penaltySchedule ρ₁ γ (k + 1)) *
      (finiteSumAvg f (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        finiteSumAvg f θstar)
  let ξProc : ℕ → Ω → ℝ := fun k ω ↦
    (2 / (penaltySchedule ρ₁ γ (k + 1)) ^ 2) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖g i (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2)
  have hV_adp : StronglyAdapted (naturalFiltration ξ) V := fun k ↦
    stronglyMeasurable_comp_spdIterate step θ₀ hξ.measurable
      (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hβ_adp : StronglyAdapted (naturalFiltration ξ) β := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted (naturalFiltration ξ) D := fun k ↦
    stronglyMeasurable_comp_spdIterate step θ₀ hξ.measurable
      (fun x ↦ (2 / penaltySchedule ρ₁ γ (k + 1)) *
        (finiteSumAvg f (Optimization.convexProj C x) - finiteSumAvg f θstar)) k
  have hξ_adp : StronglyAdapted (naturalFiltration ξ) ξProc := fun k ↦
    stronglyMeasurable_comp_spdIterate step θ₀ hξ.measurable
      (fun x ↦ (2 / (penaltySchedule ρ₁ γ (k + 1)) ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (Optimization.convexProj C x)‖ ^ 2)) k
  have hV_int : ∀ k : ℕ, Integrable (V k) μ := fun k ↦
    integrable_comp_spdIterate step θ₀ hξ (fun x ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2) k
  have hV_nn : ∀ k : ℕ, 0 ≤ᵐ[μ] V k := fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _
  have hβ_nn : ∀ k : ℕ, 0 ≤ᵐ[μ] β k := fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl
  have hD_nn : ∀ k : ℕ, 0 ≤ᵐ[μ] D k := by
    intro k
    refine Eventually.of_forall fun ω ↦ ?_
    have hρ : 0 < penaltySchedule ρ₁ γ (k + 1) := penaltySchedule_pos hρ₁ (Nat.succ_pos k)
    have hp : Optimization.convexProj C (spdIterate step θ₀ ξ k ω) ∈ C :=
      Optimization.convexProj_mem hCne hCcl hCconv _
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hθstar_min hp))
  have hξ_nn : ∀ k : ℕ, 0 ≤ᵐ[μ] ξProc k := by
    intro k
    refine Eventually.of_forall fun _ ↦ ?_
    have hρ : 0 < penaltySchedule ρ₁ γ (k + 1) := penaltySchedule_pos hρ₁ (Nat.succ_pos k)
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcond : ∀ k : ℕ, μ[V (k + 1) | naturalFiltration ξ k] ≤ᵐ[μ]
      fun ω ↦ (1 + β k ω) * V k ω - D k ω + ξProc k ω := by
    intro k
    set ρ : ℝ := penaltySchedule ρ₁ γ (k + 1)
    have hρ : 0 < ρ := penaltySchedule_pos hρ₁ (Nat.succ_pos k)
    let rhs : Ω → ℝ := fun ω ↦
      V k ω - (2 / ρ) * (f (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω)) -
        f (ξ (k + 1) ω) θstar) +
        (2 / ρ ^ 2) * ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2
    have hpt : ∀ ω : Ω, V (k + 1) ω ≤ rhs ω := by
      intro ω
      have hrec_step : spdIterate step θ₀ ξ (k + 1) ω =
          Optimization.convexProj C (spdIterate step θ₀ ξ k ω) -
            ρ⁻¹ • g (ξ (k + 1) ω) (spdIterate step θ₀ ξ (k + 1) ω) := by
        rw [spdIterate_succ_apply]
        exact hstep k (ξ (k + 1) ω) (spdIterate step θ₀ ξ k ω)
      exact proj_norm_sub_sq_step_le hρ hCne hCcl hCconv hθstar_mem
        ((hasConvexDiffComponents_iff.mp hcom).2 (ξ (k + 1) ω)).1
        ((hasConvexDiffComponents_iff.mp hcom).2 (ξ (k + 1) ω)).2 hrec_step
    have hint_rhs : Integrable rhs μ :=
      integrable_comp_spdIterate_succ step θ₀ hξ
        (fun x i ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2 -
          (2 / ρ) * (f i (Optimization.convexProj C x) - f i θstar) +
          (2 / ρ ^ 2) * ‖g i (Optimization.convexProj C x)‖ ^ 2) k
    have hmono : μ[V (k + 1) | naturalFiltration ξ k] ≤ᵐ[μ] μ[rhs | naturalFiltration ξ k] :=
      condExp_mono (hV_int (k + 1)) hint_rhs (Eventually.of_forall hpt)
    have hce_rhs := condExp_comp_spdIterate_succ step θ₀ hξ
      (fun x i ↦ ‖Optimization.convexProj C x - θstar‖ ^ 2 -
        (2 / ρ) * (f i (Optimization.convexProj C x) - f i θstar) +
        (2 / ρ ^ 2) * ‖g i (Optimization.convexProj C x)‖ ^ 2) k
    refine hmono.trans (hce_rhs.trans_le (Eventually.of_forall fun ω ↦ ?_))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hξ.pos.ne'
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hconst :
        (n : ℝ)⁻¹ * ((n : ℝ) * ‖Optimization.convexProj C (spdIterate step θ₀ ξ k ω) - θstar‖ ^ 2) =
          V k ω := by
      simp only [V]
      field_simp [hn_ne]
    simp only [β, D, ξProc, ρ, finiteSumAvg_apply]
    linarith [hconst]
  have hasm : MeasureTheory.IsAlmostSupermartingale V β D ξProc (naturalFiltration ξ) μ :=
    MeasureTheory.isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int, hV_nn, hβ_nn, hD_nn, hξ_nn, hcond⟩
  have hβ_int : ∀ k : ℕ, Integrable (β k) μ := fun _ ↦ integrable_zero Ω ℝ μ
  have hξ_int : ∀ k : ℕ, Integrable (ξProc k) μ := fun k ↦
    integrable_comp_spdIterate step θ₀ hξ
      (fun x ↦ (2 / (penaltySchedule ρ₁ γ (k + 1)) ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (Optimization.convexProj C x)‖ ^ 2)) k
  have hβ_sum : Summable (fun k : ℕ ↦ ∫ ω, β k ω ∂μ) := by
    simp [β]
  set cSq : ℝ := gradSqBoundConst L (sqGradAtMinAvg g θstar)
    (iterSqBoundConst ρ₁ γ L (sqGradAtMinAvg g θstar)
      (‖Optimization.convexProj C θ₀ - θstar‖ ^ 2))
  have hcSq_nn : 0 ≤ cSq :=
    gradSqBoundConst_nonneg (sqGradAtMinAvg_nonneg g θstar)
      (iterSqBoundConst_nonneg (isRobbinsMonroPenalty_iff.mp hRM).2.1
        (sqGradAtMinAvg_nonneg g θstar) (sq_nonneg _))
  have hξ_sum : Summable (fun k : ℕ ↦ ∫ ω, ξProc k ω ∂μ) := by
    have hdom : ∀ k : ℕ, ∫ ω, ξProc k ω ∂μ ≤
        (2 * cSq) * ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹ := by
      intro k
      set ρ : ℝ := penaltySchedule ρ₁ γ (k + 1)
      have hρ : 0 < ρ := penaltySchedule_pos hρ₁ (Nat.succ_pos k)
      have havg := integral_comp_spdIterate_succ step θ₀ hξ
        (fun x i ↦ ‖g i (Optimization.convexProj C x)‖ ^ 2) k
      have hint_eq : ∫ ω, ξProc k ω ∂μ =
          (2 / ρ ^ 2) *
            ∫ ω, ‖g (ξ (k + 1) ω)
              (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2 ∂μ := by
        dsimp [ξProc]
        rw [integral_const_mul, havg]
      have hb := expected_grad_proj_sq_le hRM hFC hcom hLip hstep θ₀ hξ k
      rw [hint_eq]
      calc (2 / ρ ^ 2) *
            ∫ ω, ‖g (ξ (k + 1) ω) (Optimization.convexProj C (spdIterate step θ₀ ξ k ω))‖ ^ 2 ∂μ
          ≤ (2 / ρ ^ 2) * cSq := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (2 * cSq) * (ρ ^ 2)⁻¹ := by ring
    exact Summable.of_nonneg_of_le (fun k ↦ integral_nonneg_of_ae (hξ_nn k)) hdom
      ((summable_inv_sq_penaltySchedule hRM).mul_left (2 * cSq))
  obtain ⟨_, _, hD_sum, hV_lim⟩ :=
    hasm.ae_summable_and_exists_tendsto_of_summable_integral hβ_int hξ_int hβ_sum hξ_sum
  have hw_nn : ∀ k : ℕ, 0 ≤ 2 / penaltySchedule ρ₁ γ (k + 1) := fun k ↦ by
    have hρ : 0 < penaltySchedule ρ₁ γ (k + 1) := penaltySchedule_pos hρ₁ (Nat.succ_pos k)
    positivity
  have hw_div : ¬ Summable (fun k : ℕ ↦ 2 / penaltySchedule ρ₁ γ (k + 1)) := by
    intro hsum
    have hmul : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 / penaltySchedule ρ₁ γ (k + 1))) :=
      hsum.mul_left (2 : ℝ)⁻¹
    have heq : (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 / penaltySchedule ρ₁ γ (k + 1))) =
        fun k : ℕ ↦ (penaltySchedule ρ₁ γ (k + 1))⁻¹ := by
      ext k; ring
    rw [heq] at hmul
    exact not_summable_inv_penaltySchedule hRM hmul
  filter_upwards [hD_sum, hV_lim] with ω hDω ⟨v, _, hvω⟩
  exact tendsto_of_summable_weighted_gap_of_tendsto_dist_sq hFC hw_nn hw_div
    (fun k ↦ Optimization.convexProj_mem hCne hCcl hCconv _) hDω hvω

end AlmostSureConvergence

end Papers.arxiv_2210_12277
