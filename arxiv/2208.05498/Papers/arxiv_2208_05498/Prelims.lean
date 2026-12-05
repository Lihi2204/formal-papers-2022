module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v1), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedForwardBackward

/-!
# Preliminaries, Algorithm Formulation, and Lyapunov Identity

Formalization under standard Lean axioms of the preliminaries, general preconditioned
forward--backward algorithm with history and deviations, auxiliary parameter identities, and
fundamental Lyapunov identity from Sadeghi--Banert--Giselsson (*Incorporating History and
Deviations in Forward--Backward Splitting*, `arXiv:2208.05498v1`).

## Main declarations

Unless prefixed by a root namespace, all declarations live in `Papers.arxiv_2208_05498`:

- **Dual-metric Lipschitz and cocoercive operators**: `IsDualMetricLipschitz`,
  `isDualMetricLipschitz_def`, `isDualMetricLipschitz_iff`,
  `isDualMetricLipschitz_iff_isMetricLipschitz_metricInv`, `IsDualMetricLipschitz.lipschitzWith`,
  `IsDualMetricCocoercive`, `isDualMetricCocoercive_def`, `isDualMetricCocoercive_iff`,
  `isDualMetricCocoercive_iff_isMetricCocoercive_metricInv`, `IsDualMetricCocoercive.eq_of_zero`,
  `IsDualMetricCocoercive.isDualMetricLipschitz`, `IsDualMetricCocoercive.isMonotoneOperator`,
  `IsDualMetricCocoercive.lipschitzWith`,
  `isMaximalMonotone_opAdd_ofFun_of_isDualMetricCocoercive`.
- **Auxiliary parameter sequences and identities**: `prevReal`, `algAlpha`, `algBalpha`, `algTheta`,
  `algHtheta`, `algBtheta`, `algTtheta`, `algPtheta`, `algBalpha_zero`, `one_sub_algAlpha`,
  `mul_algBalpha_succ`, `algBtheta_add_sq`, `prop_parameters_i`, `prop_parameters_ii`,
  `prop_parameters_iii`.
- **Algorithm state, iterates, safeguarding, and Lyapunov function**: `algState`, `algX`,
  `algYPrev`, `algZPrev`, `algPPrev`, `algY`, `algZ`, `algP`, `algP_mem_sub`, `algEllVec`,
  `algEll`, `algEllPrev`, `algSafeguardedAt`, `algPhi`, `algLyap`.
- **Equivalent residual forms and Lyapunov identity**: `lemma_ell_n_eq_ii`, `lemma_ell_n_eq_iii`,
  `lyapunov_identity`.

## Source correspondence

Anchored to `ms_revision1.tex`:
- `\label{sec:preliminaries}`: `IsDualMetricLipschitz`, `IsDualMetricCocoercive`, and their
  Lipschitz/monotonicity consequences.
- `\label{sec:algorithm}`: `isMaximalMonotone_opAdd_ofFun_of_isDualMetricCocoercive`, auxiliary
  parameter sequences, `algState`, iterate sequences, `algEll`, `algSafeguardedAt`.
- `\label{sec:convergence-analysis}` and `\label{sec:omitted-proofs}`: `algPhi`, `algLyap`,
  `prop_parameters_i`,
  `prop_parameters_ii`, `prop_parameters_iii`, `lemma_ell_n_eq_ii`, `lemma_ell_n_eq_iii`,
  `lyapunov_identity`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2208_05498

open MonotoneOperator
open scoped InnerProductSpace NNReal

/-! ### Preliminaries on Dual-Metric Operators -/

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- An operator $T : H \to H$ is *$L$-Lipschitz continuous with respect to $\|\cdot\|_M$*
(dual-metric $L$-Lipschitz) if $\|T x - T y\|_{M^{-1}} \le L \|x - y\|_M$ for all
$x, y \in H$. -/
def IsDualMetricLipschitz (hM : IsMetricOperator M lMin lMax) (L : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, metricNorm (metricInv hM) (T x - T y) ≤ L * metricNorm M (x - y)

/-- Definitional unfolding of `IsDualMetricLipschitz`. -/
theorem isDualMetricLipschitz_def (hM : IsMetricOperator M lMin lMax) (L : ℝ) (T : H → H) :
    IsDualMetricLipschitz hM L T =
      (∀ x y : H, metricNorm (metricInv hM) (T x - T y) ≤ L * metricNorm M (x - y)) :=
  rfl

/-- Characterization of `IsDualMetricLipschitz`. -/
@[simp, grind =]
theorem isDualMetricLipschitz_iff {hM : IsMetricOperator M lMin lMax} {L : ℝ} {T : H → H} :
    IsDualMetricLipschitz hM L T ↔
      ∀ x y : H, metricNorm (metricInv hM) (T x - T y) ≤ L * metricNorm M (x - y) :=
  Iff.rfl

/-- $T$ is dual-metric $L$-Lipschitz for $M$ iff $M^{-1} \circ T$ is $L$-Lipschitz in the
$M$-metric. -/
theorem isDualMetricLipschitz_iff_isMetricLipschitz_metricInv
    {hM : IsMetricOperator M lMin lMax} {L : ℝ} {T : H → H} :
    IsDualMetricLipschitz hM L T ↔ IsMetricLipschitz M L (fun x ↦ metricInv hM (T x)) := by
  simp only [isDualMetricLipschitz_iff, isMetricLipschitz_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [← map_sub, metricNorm_metricInv_eq_metricNorm_apply hM]

/-- Conversion from dual-metric $L$-Lipschitzness (`L ≥ 0`) to Euclidean `LipschitzWith`. -/
theorem IsDualMetricLipschitz.lipschitzWith {hM : IsMetricOperator M lMin lMax} {L : ℝ}
    {T : H → H} (hT : IsDualMetricLipschitz hM L T) (hL : 0 ≤ L) :
    LipschitzWith (Real.toNNReal (L * lMax)) T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hnt : Nontrivial H
  · have hlMax : 0 < lMax := hM.pos_upper
    have hnn : 0 ≤ L * lMax := mul_nonneg hL hlMax.le
    rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
    have h1 : ‖T x - T y‖ ≤ Real.sqrt lMax * metricNorm (metricInv hM) (T x - T y) := by
      have h := norm_apply_le_sqrt_upper_mul_metricNorm hM (metricInv hM (T x - T y))
      rwa [apply_metricInv hM, ← metricNorm_metricInv_eq_metricNorm_apply hM] at h
    calc ‖T x - T y‖
        ≤ Real.sqrt lMax * metricNorm (metricInv hM) (T x - T y) := h1
      _ ≤ Real.sqrt lMax * (L * metricNorm M (x - y)) :=
          mul_le_mul_of_nonneg_left (hT x y) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt lMax * (L * (Real.sqrt lMax * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (metricNorm_le_sqrt_upper_mul_norm hM (x - y)) hL)
            (Real.sqrt_nonneg _)
      _ = L * (Real.sqrt lMax * Real.sqrt lMax) * ‖x - y‖ := by ring
      _ = (L * lMax) * ‖x - y‖ := by rw [Real.mul_self_sqrt hlMax.le]
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    rw [hsub.elim x y, dist_self, dist_self, mul_zero]

/-- An operator $T : H \to H$ is *$\frac{1}{\beta}$-cocoercive with respect to $\|\cdot\|_M$*
if $\|T x - T y\|_{M^{-1}}^2 \le \beta \langle T x - T y, x - y \rangle$ for all
$x, y \in H$. -/
def IsDualMetricCocoercive (hM : IsMetricOperator M lMin lMax) (β : ℝ) (T : H → H) : Prop :=
  ∀ x y : H, metricNorm (metricInv hM) (T x - T y) ^ 2 ≤ β * ⟪T x - T y, x - y⟫_ℝ

/-- Definitional unfolding of `IsDualMetricCocoercive`. -/
theorem isDualMetricCocoercive_def (hM : IsMetricOperator M lMin lMax) (β : ℝ) (T : H → H) :
    IsDualMetricCocoercive hM β T =
      (∀ x y : H, metricNorm (metricInv hM) (T x - T y) ^ 2 ≤ β * ⟪T x - T y, x - y⟫_ℝ) :=
  rfl

/-- Characterization of `IsDualMetricCocoercive`. -/
@[simp, grind =]
theorem isDualMetricCocoercive_iff {hM : IsMetricOperator M lMin lMax} {β : ℝ} {T : H → H} :
    IsDualMetricCocoercive hM β T ↔
      ∀ x y : H, metricNorm (metricInv hM) (T x - T y) ^ 2 ≤ β * ⟪T x - T y, x - y⟫_ℝ :=
  Iff.rfl

/-- For `0 < β`, $T$ is $\frac{1}{\beta}$-cocoercive with respect to $\|\cdot\|_M$ iff
$M^{-1} \circ T$ is $\beta^{-1}$-cocoercive in the $M$-metric. -/
theorem isDualMetricCocoercive_iff_isMetricCocoercive_metricInv
    {hM : IsMetricOperator M lMin lMax} {β : ℝ} (hβ : 0 < β) {T : H → H} :
    IsDualMetricCocoercive hM β T ↔
      IsMetricCocoercive M β⁻¹ (fun x ↦ metricInv hM (T x)) := by
  simp only [isDualMetricCocoercive_iff, isMetricCocoercive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hnorm : metricNorm (metricInv hM) (T x - T y) ^ 2 =
      metricNorm M (metricInv hM (T x) - metricInv hM (T y)) ^ 2 := by
    rw [metricNorm_metricInv_eq_metricNorm_apply hM, map_sub]
  have hinner : ⟪T x - T y, x - y⟫_ℝ =
      ⟪metricInv hM (T x) - metricInv hM (T y), M (x - y)⟫_ℝ := by
    rw [← map_sub, ← hM.inner_symm, apply_metricInv hM]
  rw [hnorm, hinner]
  exact inv_mul_le_iff₀ hβ |>.symm

/-- When $\beta = 0$, a dual-metric cocoercive operator is constant. -/
theorem IsDualMetricCocoercive.eq_of_zero {hM : IsMetricOperator M lMin lMax} {β : ℝ}
    {T : H → H} (hT : IsDualMetricCocoercive hM β T) (hβ : β = 0) (x y : H) : T x = T y := by
  have hle : metricNorm (metricInv hM) (T x - T y) ^ 2 ≤ 0 := by
    have h := hT x y
    rwa [hβ, zero_mul] at h
  have h0 : metricNorm M (metricInv hM (T x - T y)) = 0 := by
    rw [← metricNorm_metricInv_eq_metricNorm_apply hM]
    exact le_antisymm (by nlinarith [metricNorm_nonneg (metricInv hM) (T x - T y)])
      (metricNorm_nonneg _ _)
  have hinv0 : metricInv hM (T x - T y) = 0 := (metricNorm_eq_zero_iff hM).mp h0
  have hsub0 : T x - T y = 0 := by
    calc T x - T y = M (metricInv hM (T x - T y)) := (apply_metricInv hM _).symm
      _ = M 0 := by rw [hinv0]
      _ = 0 := map_zero M
  exact sub_eq_zero.mp hsub0

/-- Every $\frac{1}{\beta}$-cocoercive operator ($\beta \ge 0$) with respect to $\|\cdot\|_M$ is
dual-metric $\beta$-Lipschitz with respect to $\|\cdot\|_M$. -/
theorem IsDualMetricCocoercive.isDualMetricLipschitz {hM : IsMetricOperator M lMin lMax}
    {β : ℝ} {T : H → H} (hT : IsDualMetricCocoercive hM β T) (hβ : 0 ≤ β) :
    IsDualMetricLipschitz hM β T := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · intro x y
    rw [hT.eq_of_zero rfl x y, sub_self, metricNorm_zero, zero_mul]
  · rw [isDualMetricLipschitz_iff_isMetricLipschitz_metricInv]
    have hcoc := (isDualMetricCocoercive_iff_isMetricCocoercive_metricInv hβ_pos).mp hT
    simpa only [inv_inv] using hcoc.isMetricLipschitz hM (inv_pos.mpr hβ_pos)

/-- Every $\frac{1}{\beta}$-cocoercive operator ($\beta \ge 0$) with respect to $\|\cdot\|_M$ is
monotone in the Euclidean inner product. -/
theorem IsDualMetricCocoercive.isMonotoneOperator {hM : IsMetricOperator M lMin lMax}
    {β : ℝ} {T : H → H} (hT : IsDualMetricCocoercive hM β T) (hβ : 0 ≤ β) :
    IsMonotoneOperator T := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · intro x y
    rw [hT.eq_of_zero rfl x y, sub_self, inner_zero_left]
  · intro x y
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hT x y)) hβ_pos

/-- Every $\frac{1}{\beta}$-cocoercive operator ($\beta \ge 0$) with respect to $\|\cdot\|_M$ is
Euclidean $(\beta l_{\max})$-Lipschitz. -/
theorem IsDualMetricCocoercive.lipschitzWith {hM : IsMetricOperator M lMin lMax}
    {β : ℝ} {T : H → H} (hT : IsDualMetricCocoercive hM β T) (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal (β * lMax)) T :=
  (hT.isDualMetricLipschitz hβ).lipschitzWith hβ

end Preliminaries

/-! ### Problem Maximal Monotonicity and Algorithm Parameters -/

section AlgorithmSetup

/-- Maximal monotonicity of $A + C$ when $A$ is maximally monotone on a real Hilbert space and
$C$ is $\frac{1}{\beta}$-cocoercive ($\beta \ge 0$) with respect to $\|\cdot\|_M$. -/
theorem isMaximalMonotone_opAdd_ofFun_of_isDualMetricCocoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {β : ℝ} (hβ : 0 ≤ β) {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} (hC : IsDualMetricCocoercive hM β C) :
    IsMaximalMonotone (opAdd A (ofFun C)) :=
  hA.opAdd_ofFun_of_lipschitzWith (hC.isMonotoneOperator hβ) (hC.lipschitzWith hβ)

/-- Predecessor shift for step sizes: `prevReal γ 0 = γ 0` ($\gamma_{-1} = \gamma_0$) and
`prevReal γ (n + 1) = γ n`. -/
def prevReal (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ 0
  | n + 1 => γ n

/-- Definitional unfolding of `prevReal`. -/
theorem prevReal_def (γ : ℕ → ℝ) :
    ∀ n : ℕ, prevReal γ n = match n with | 0 => γ 0 | m + 1 => γ m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `prevReal`. -/
@[simp, grind =]
theorem prevReal_zero (γ : ℕ → ℝ) : prevReal γ 0 = γ 0 := rfl

/-- Successor value of `prevReal`. -/
@[simp, grind =]
theorem prevReal_succ (γ : ℕ → ℝ) (n : ℕ) : prevReal γ (n + 1) = γ n := rfl

/-- Auxiliary parameter $\alpha_n := \frac{\mu_n}{\lambda_n + \mu_n}$. -/
noncomputable def algAlpha (lam mu : ℕ → ℝ) (n : ℕ) : ℝ := mu n / (lam n + mu n)

/-- Definitional unfolding of `algAlpha`. -/
theorem algAlpha_def (lam mu : ℕ → ℝ) (n : ℕ) :
    algAlpha lam mu n = mu n / (lam n + mu n) := rfl

/-- Auxiliary parameter $\bar{\alpha}_n :=
\frac{\gamma_n \mu_n}{\gamma_{n-1}(\lambda_n + \mu_n)}$. -/
noncomputable def algBalpha (γ lam mu : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ n * mu n / (prevReal γ n * (lam n + mu n))

/-- Definitional unfolding of `algBalpha`. -/
theorem algBalpha_def (γ lam mu : ℕ → ℝ) (n : ℕ) :
    algBalpha γ lam mu n = γ n * mu n / (prevReal γ n * (lam n + mu n)) := rfl

/-- Auxiliary parameter $\theta_n := (4 - \gamma_n \hat{\beta})(\lambda_n + \mu_n) -
2 \lambda_n^2$. -/
def algTheta (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : ℝ :=
  (4 - γ n * hbeta) * (lam n + mu n) - 2 * lam n ^ 2

/-- Definitional unfolding of `algTheta`. -/
theorem algTheta_def (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algTheta γ lam mu hbeta n = (4 - γ n * hbeta) * (lam n + mu n) - 2 * lam n ^ 2 := rfl

/-- Auxiliary parameter $\hat{\theta}_n :=
2 \lambda_n + 2 \mu_n - \gamma_n \hat{\beta} \lambda_n^2$. -/
def algHtheta (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : ℝ :=
  2 * lam n + 2 * mu n - γ n * hbeta * lam n ^ 2

/-- Definitional unfolding of `algHtheta`. -/
theorem algHtheta_def (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algHtheta γ lam mu hbeta n = 2 * lam n + 2 * mu n - γ n * hbeta * lam n ^ 2 := rfl

/-- Auxiliary parameter $\bar{\theta}_n := \lambda_n + \mu_n - \lambda_n^2$. -/
def algBtheta (lam mu : ℕ → ℝ) (n : ℕ) : ℝ := lam n + mu n - lam n ^ 2

/-- Definitional unfolding of `algBtheta`. -/
theorem algBtheta_def (lam mu : ℕ → ℝ) (n : ℕ) :
    algBtheta lam mu n = lam n + mu n - lam n ^ 2 := rfl

/-- Auxiliary parameter $\tilde{\theta}_n := (\lambda_n + \mu_n)\gamma_n \hat{\beta}$. -/
def algTtheta (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : ℝ :=
  (lam n + mu n) * γ n * hbeta

/-- Definitional unfolding of `algTtheta`. -/
theorem algTtheta_def (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algTtheta γ lam mu hbeta n = (lam n + mu n) * γ n * hbeta := rfl

/-- Auxiliary parameter $\theta'_n :=
(2 - \gamma_n \hat{\beta})\mu_n + 2 \bar{\alpha}_n \bar{\theta}_n$. -/
noncomputable def algPtheta (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : ℝ :=
  (2 - γ n * hbeta) * mu n + 2 * algBalpha γ lam mu n * algBtheta lam mu n

/-- Definitional unfolding of `algPtheta`. -/
theorem algPtheta_def (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algPtheta γ lam mu hbeta n =
      (2 - γ n * hbeta) * mu n + 2 * algBalpha γ lam mu n * algBtheta lam mu n := rfl

/-- At `n = 0`, `algBalpha` agrees with `algAlpha` whenever `γ 0 ≠ 0`. -/
theorem algBalpha_zero {γ lam mu : ℕ → ℝ} (hγ0 : γ 0 ≠ 0) :
    algBalpha γ lam mu 0 = algAlpha lam mu 0 := by
  simp only [algBalpha_def, algAlpha_def, prevReal_zero, mul_div_mul_left _ _ hγ0]

/-- Complement identity `1 - algAlpha lam mu n = lam n / (lam n + mu n)` when
`lam n + mu n ≠ 0`. -/
theorem one_sub_algAlpha {lam mu : ℕ → ℝ} {n : ℕ} (hsum : lam n + mu n ≠ 0) :
    1 - algAlpha lam mu n = lam n / (lam n + mu n) := by
  simp only [algAlpha_def]
  field_simp [hsum]
  ring

/-- Step-size shift identity $\gamma_n \bar{\alpha}_{n+1} = \gamma_{n+1} \alpha_{n+1}$. -/
theorem mul_algBalpha_succ {γ lam mu : ℕ → ℝ} {n : ℕ} (hγ : γ n ≠ 0)
    (hsum : lam (n + 1) + mu (n + 1) ≠ 0) :
    γ n * algBalpha γ lam mu (n + 1) = γ (n + 1) * algAlpha lam mu (n + 1) := by
  simp only [algBalpha_def, algAlpha_def, prevReal_succ]
  field_simp [hγ, hsum]

/-- Identity $\bar{\theta}_n + \lambda_n^2 = \lambda_n + \mu_n$. -/
theorem algBtheta_add_sq (lam mu : ℕ → ℝ) (n : ℕ) :
    algBtheta lam mu n + lam n ^ 2 = lam n + mu n := by
  simp only [algBtheta_def]
  ring

end AlgorithmSetup

/-! ### Algorithm State, Sequences, Safeguarding, and Lyapunov Function -/

section AlgorithmIterates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Four-tuple state `(x_n, y_{n-1}, z_{n-1}, p_{n-1})` generated by the preconditioned
forward--backward algorithm with history and deviations, initialized at `(x₀, x₀, x₀, x₀)`. -/
noncomputable def algState (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) : ℕ → H × H × H × H
  | 0 => (x₀, x₀, x₀, x₀)
  | n + 1 =>
      let s := algState hM A C x₀ γ lam mu hbeta u v n
      let xn := s.1
      let yPrev := s.2.1
      let zPrev := s.2.2.1
      let pPrev := s.2.2.2
      let α := algAlpha lam mu n
      let bα := algBalpha γ lam mu n
      let yn := xn + α • (yPrev - xn) + u n
      let zn :=
        xn + α • (pPrev - xn) + bα • (zPrev - pPrev) +
          (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n) • u n + v n
      let pn := precondResolvent M A (γ n) (zn - γ n • metricInv hM (C yn))
      let xn1 := xn + lam n • (pn - zn) + (bα * lam n) • (zPrev - pPrev)
      (xn1, yn, zn, pn)

/-- Iterate sequence $x_n$. -/
noncomputable def algX (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v n).1

/-- Shifted sequence $y_{n-1}$ (with $y_{-1} = x_0$). -/
noncomputable def algYPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v n).2.1

/-- Shifted sequence $z_{n-1}$ (with $z_{-1} = x_0$). -/
noncomputable def algZPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v n).2.2.1

/-- Shifted sequence $p_{n-1}$ (with $p_{-1} = x_0$). -/
noncomputable def algPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v n).2.2.2

/-- Extrapolated sequence $y_n$. -/
noncomputable def algY (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v (n + 1)).2.1

/-- Extrapolated sequence $z_n$. -/
noncomputable def algZ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v (n + 1)).2.2.1

/-- Resolvent iterate sequence $p_n = (M + \gamma_n A)^{-1}(M z_n - \gamma_n C y_n)$. -/
noncomputable def algP (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  (algState hM A C x₀ γ lam mu hbeta u v (n + 1)).2.2.2

/-- Initial value of `algX`. -/
@[simp, grind =]
theorem algX_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) :
    algX hM A C x₀ γ lam mu hbeta u v 0 = x₀ := rfl

/-- Initial value of `algYPrev`. -/
@[simp, grind =]
theorem algYPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) :
    algYPrev hM A C x₀ γ lam mu hbeta u v 0 = x₀ := rfl

/-- Initial value of `algZPrev`. -/
@[simp, grind =]
theorem algZPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) :
    algZPrev hM A C x₀ γ lam mu hbeta u v 0 = x₀ := rfl

/-- Initial value of `algPPrev`. -/
@[simp, grind =]
theorem algPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) :
    algPPrev hM A C x₀ γ lam mu hbeta u v 0 = x₀ := rfl

/-- Successor value of `algYPrev`. -/
@[simp, grind =]
theorem algYPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algYPrev hM A C x₀ γ lam mu hbeta u v (n + 1) = algY hM A C x₀ γ lam mu hbeta u v n := rfl

/-- Successor value of `algZPrev`. -/
@[simp, grind =]
theorem algZPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algZPrev hM A C x₀ γ lam mu hbeta u v (n + 1) = algZ hM A C x₀ γ lam mu hbeta u v n := rfl

/-- Successor value of `algPPrev`. -/
@[simp, grind =]
theorem algPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algPPrev hM A C x₀ γ lam mu hbeta u v (n + 1) = algP hM A C x₀ γ lam mu hbeta u v n := rfl

/-- Update equation for `algY`. -/
theorem algY_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algY hM A C x₀ γ lam mu hbeta u v n =
      algX hM A C x₀ γ lam mu hbeta u v n +
        algAlpha lam mu n •
          (algYPrev hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n) +
        u n := rfl

/-- Update equation for `algZ`. -/
theorem algZ_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algZ hM A C x₀ γ lam mu hbeta u v n =
      algX hM A C x₀ γ lam mu hbeta u v n +
        algAlpha lam mu n •
          (algPPrev hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n) +
        algBalpha γ lam mu n •
          (algZPrev hM A C x₀ γ lam mu hbeta u v n -
            algPPrev hM A C x₀ γ lam mu hbeta u v n) +
        (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n) • u n + v n := rfl

/-- Update equation for `algP`. -/
theorem algP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algP hM A C x₀ γ lam mu hbeta u v n =
      precondResolvent M A (γ n)
        (algZ hM A C x₀ γ lam mu hbeta u v n -
          γ n • metricInv hM (C (algY hM A C x₀ γ lam mu hbeta u v n))) := rfl

/-- Update equation for `algX (n + 1)`. -/
theorem algX_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algX hM A C x₀ γ lam mu hbeta u v (n + 1) =
      algX hM A C x₀ γ lam mu hbeta u v n +
        lam n • (algP hM A C x₀ γ lam mu hbeta u v n - algZ hM A C x₀ γ lam mu hbeta u v n) +
        (algBalpha γ lam mu n * lam n) •
          (algZPrev hM A C x₀ γ lam mu hbeta u v n -
            algPPrev hM A C x₀ γ lam mu hbeta u v n) := rfl

/-- At `n = 0` with `u 0 = 0`, `algY ... 0 = x₀`. -/
theorem algY_zero_of_u_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) {u v : ℕ → H} (hu0 : u 0 = 0) :
    algY hM A C x₀ γ lam mu hbeta u v 0 = x₀ := by
  rw [algY_eq, algX_zero, algYPrev_zero, hu0, sub_self, smul_zero, add_zero, add_zero]

/-- At `n = 0` with `u 0 = 0` and `v 0 = 0`, `algZ ... 0 = x₀`. -/
theorem algZ_zero_of_u_v_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) {u v : ℕ → H} (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    algZ hM A C x₀ γ lam mu hbeta u v 0 = x₀ := by
  rw [algZ_eq, algX_zero, algPPrev_zero, algZPrev_zero, hu0, hv0, sub_self, smul_zero, smul_zero,
    smul_zero, add_zero, add_zero, add_zero, add_zero]

/-- Variational inclusion satisfied by the resolvent step `algP`: for maximally monotone `A` and
`0 < γ n`, $\gamma_n^{-1} M(z_n - p_n) - C(y_n) \in A(p_n)$. -/
theorem algP_mem_sub (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) (C : H → H) (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ)
    (u v : ℕ → H) {n : ℕ} (hγ : 0 < γ n) :
    (1 / γ n) • M (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) -
        C (algY hM A C x₀ γ lam mu hbeta u v n) ∈
      A (algP hM A C x₀ γ lam mu hbeta u v n) := by
  let z := algZ hM A C x₀ γ lam mu hbeta u v n -
    γ n • metricInv hM (C (algY hM A C x₀ γ lam mu hbeta u v n))
  have hmem := hA.precondResolvent_mem hM hγ z
  have hp : algP hM A C x₀ γ lam mu hbeta u v n = precondResolvent M A (γ n) z := algP_eq ..
  rw [← hp] at hmem
  have heq : (1 / γ n) • M (z - algP hM A C x₀ γ lam mu hbeta u v n) =
      (1 / γ n) • M (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) -
        C (algY hM A C x₀ γ lam mu hbeta u v n) := by
    dsimp only [z]
    rw [show (algZ hM A C x₀ γ lam mu hbeta u v n -
        γ n • metricInv hM (C (algY hM A C x₀ γ lam mu hbeta u v n))) -
        algP hM A C x₀ γ lam mu hbeta u v n =
      (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) -
        γ n • metricInv hM (C (algY hM A C x₀ γ lam mu hbeta u v n)) by abel,
      map_sub, map_smul, apply_metricInv hM, smul_sub, smul_smul, one_div_mul_cancel hγ.ne',
      one_smul]
  rwa [heq] at hmem

/-- Residual vector inside the first norm of $\ell_n$:
$p_n - x_n + \alpha_n(x_n - p_{n-1}) + \frac{\gamma_n \hat{\beta}\lambda_n^2}{\hat{\theta}_n} u_n
- \frac{2\bar{\theta}_n}{\theta_n} v_n$. -/
noncomputable def algEllVec (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : H :=
  algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n +
    algAlpha lam mu n •
      (algX hM A C x₀ γ lam mu hbeta u v n - algPPrev hM A C x₀ γ lam mu hbeta u v n) +
    (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n -
    (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n

/-- Definitional unfolding of `algEllVec`. -/
theorem algEllVec_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algEllVec hM A C x₀ γ lam mu hbeta u v n =
      algP hM A C x₀ γ lam mu hbeta u v n - algX hM A C x₀ γ lam mu hbeta u v n +
        algAlpha lam mu n •
          (algX hM A C x₀ γ lam mu hbeta u v n - algPPrev hM A C x₀ γ lam mu hbeta u v n) +
        (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n -
        (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n := rfl

/-- Alternative grouping of `algEllVec`:
$p_n - (1 - \alpha_n) x_n - \alpha_n p_{n-1} + \dots$. -/
theorem algEllVec_eq_sub_one_sub (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algEllVec hM A C x₀ γ lam mu hbeta u v n =
      algP hM A C x₀ γ lam mu hbeta u v n -
        (1 - algAlpha lam mu n) • algX hM A C x₀ γ lam mu hbeta u v n -
        algAlpha lam mu n • algPPrev hM A C x₀ γ lam mu hbeta u v n +
        (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n -
        (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n := by
  rw [algEllVec_def, sub_smul, one_smul, smul_sub]
  abel

/-- The Lyapunov auxiliary functional $\ell_n$. -/
noncomputable def algEll (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) : ℝ :=
  (algTheta γ lam mu hbeta n / 2) * metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 +
    2 * mu n * γ n *
      ⟪(1 / γ n) • (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) -
        (1 / prevReal γ n) •
          (algZPrev hM A C x₀ γ lam mu hbeta u v n - algPPrev hM A C x₀ γ lam mu hbeta u v n),
        M (algP hM A C x₀ γ lam mu hbeta u v n - algPPrev hM A C x₀ γ lam mu hbeta u v n)⟫_ℝ +
    (mu n * γ n * hbeta / 2) *
      metricNorm M
        (algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n -
          (algPPrev hM A C x₀ γ lam mu hbeta u v n -
            algYPrev hM A C x₀ γ lam mu hbeta u v n)) ^ 2

/-- Definitional unfolding of `algEll`. -/
theorem algEll_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algEll hM A C x₀ γ lam mu hbeta u v n =
      (algTheta γ lam mu hbeta n / 2) *
          metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v n) ^ 2 +
        2 * mu n * γ n *
          ⟪(1 / γ n) •
              (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) -
            (1 / prevReal γ n) •
              (algZPrev hM A C x₀ γ lam mu hbeta u v n -
                algPPrev hM A C x₀ γ lam mu hbeta u v n),
            M (algP hM A C x₀ γ lam mu hbeta u v n -
              algPPrev hM A C x₀ γ lam mu hbeta u v n)⟫_ℝ +
        (mu n * γ n * hbeta / 2) *
          metricNorm M
            (algP hM A C x₀ γ lam mu hbeta u v n - algY hM A C x₀ γ lam mu hbeta u v n -
              (algPPrev hM A C x₀ γ lam mu hbeta u v n -
                algYPrev hM A C x₀ γ lam mu hbeta u v n)) ^ 2 := rfl

/-- Shifted Lyapunov auxiliary sequence $\ell_{n-1}$, with $\ell_{-1} = 0$. -/
noncomputable def algEllPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) : ℕ → ℝ
  | 0 => 0
  | n + 1 => algEll hM A C x₀ γ lam mu hbeta u v n

/-- Initial value `algEllPrev ... 0 = 0`. -/
@[simp, grind =]
theorem algEllPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) :
    algEllPrev hM A C x₀ γ lam mu hbeta u v 0 = 0 := rfl

/-- Successor value `algEllPrev ... (n + 1) = algEll ... n`. -/
@[simp, grind =]
theorem algEllPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (n : ℕ) :
    algEllPrev hM A C x₀ γ lam mu hbeta u v (n + 1) =
      algEll hM A C x₀ γ lam mu hbeta u v n := rfl

/-- Safeguarding condition at index `n`:
$(\lambda_n + \mu_n)(\frac{\tilde{\theta}_n}{\hat{\theta}_n}\|u_n\|_M^2 +
\frac{\hat{\theta}_n}{\theta_n}\|v_n\|_M^2) \le \zeta_n \ell_{n-1}$. -/
def algSafeguardedAt (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (zeta : ℕ → ℝ) (n : ℕ) : Prop :=
  (lam n + mu n) *
      ((algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) * metricNorm M (u n) ^ 2 +
        (algHtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) * metricNorm M (v n) ^ 2) ≤
    zeta n * algEllPrev hM A C x₀ γ lam mu hbeta u v n

/-- Definitional unfolding of `algSafeguardedAt`. -/
theorem algSafeguardedAt_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (zeta : ℕ → ℝ) (n : ℕ) :
    algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta n =
      ((lam n + mu n) *
          ((algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) * metricNorm M (u n) ^ 2 +
            (algHtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) * metricNorm M (v n) ^ 2) ≤
        zeta n * algEllPrev hM A C x₀ γ lam mu hbeta u v n) := rfl

/-- At `n = 0`, `algSafeguardedAt` holds automatically when `u 0 = 0` and `v 0 = 0`. -/
theorem algSafeguardedAt_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) {u v : ℕ → H} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (zeta : ℕ → ℝ) :
    algSafeguardedAt hM A C x₀ γ lam mu hbeta u v zeta 0 := by
  simp [algSafeguardedAt_def, hu0, hv0]

/-- Auxiliary Lyapunov term $\phi_n := \langle \frac{z_n - p_n}{\gamma_n}, p_n - x^\star \rangle_M
+ \frac{\hat{\beta}}{4} \|y_n - p_n\|_M^2$. -/
noncomputable def algPhi (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) (n : ℕ) : ℝ :=
  ⟪(1 / γ n) • (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n),
      M (algP hM A C x₀ γ lam mu hbeta u v n - xs)⟫_ℝ +
    (hbeta / 4) *
      metricNorm M (algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) ^ 2

/-- Definitional unfolding of `algPhi`. -/
theorem algPhi_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) (n : ℕ) :
    algPhi hM A C x₀ γ lam mu hbeta u v xs n =
      ⟪(1 / γ n) • (algZ hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n),
          M (algP hM A C x₀ γ lam mu hbeta u v n - xs)⟫_ℝ +
        (hbeta / 4) *
          metricNorm M
            (algY hM A C x₀ γ lam mu hbeta u v n - algP hM A C x₀ γ lam mu hbeta u v n) ^ 2 :=
  rfl

/-- The Lyapunov function $V_n$ ($V_0 = \|x_0 - x^\star\|_M^2$ and
$V_{n+1} = \|x_{n+1} - x^\star\|_M^2 + 2 \lambda_{n+1} \gamma_{n+1} \alpha_{n+1} \phi_n +
\ell_n$). -/
noncomputable def algLyap (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) : ℕ → ℝ
  | 0 => metricNorm M (x₀ - xs) ^ 2
  | n + 1 =>
      metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xs) ^ 2 +
        2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1) *
          algPhi hM A C x₀ γ lam mu hbeta u v xs n +
        algEll hM A C x₀ γ lam mu hbeta u v n

/-- Definitional unfolding of `algLyap`. -/
theorem algLyap_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) :
    ∀ n : ℕ,
      algLyap hM A C x₀ γ lam mu hbeta u v xs n =
        match n with
        | 0 => metricNorm M (x₀ - xs) ^ 2
        | m + 1 =>
            metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (m + 1) - xs) ^ 2 +
              2 * lam (m + 1) * γ (m + 1) * algAlpha lam mu (m + 1) *
                algPhi hM A C x₀ γ lam mu hbeta u v xs m +
              algEll hM A C x₀ γ lam mu hbeta u v m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `algLyap ... xs 0 = metricNorm M (x₀ - xs) ^ 2`. -/
@[simp, grind =]
theorem algLyap_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) :
    algLyap hM A C x₀ γ lam mu hbeta u v xs 0 = metricNorm M (x₀ - xs) ^ 2 := rfl

/-- Successor value of `algLyap`. -/
@[simp, grind =]
theorem algLyap_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) (n : ℕ) :
    algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) =
      metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xs) ^ 2 +
        2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1) *
          algPhi hM A C x₀ γ lam mu hbeta u v xs n +
        algEll hM A C x₀ γ lam mu hbeta u v n := rfl

end AlgorithmIterates

/-! ### Parameter Identities and Equivalent Residual Forms -/

section ParameterAndEllIdentities

/-- Parameter identity $\theta_n = (2 - \gamma_n \hat{\beta}) \bar{\theta}_n + \hat{\theta}_n$. -/
theorem prop_parameters_i (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algTheta γ lam mu hbeta n =
      (2 - γ n * hbeta) * algBtheta lam mu n + algHtheta γ lam mu hbeta n := by
  simp only [algTheta_def, algBtheta_def, algHtheta_def]
  ring

/-- Parameter identity $\theta_n = 2 \bar{\theta}_n + (2 - \gamma_n \hat{\beta})
(\lambda_n + \mu_n)$. -/
theorem prop_parameters_ii (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    algTheta γ lam mu hbeta n =
      2 * algBtheta lam mu n + (2 - γ n * hbeta) * (lam n + mu n) := by
  simp only [algTheta_def, algBtheta_def]
  ring

/-- Parameter identity $\lambda_n^2 \theta_n = \hat{\theta}_n(\lambda_n + \mu_n) -
2 \bar{\theta}_n^2$. -/
theorem prop_parameters_iii (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    lam n ^ 2 * algTheta γ lam mu hbeta n =
      algHtheta γ lam mu hbeta n * (lam n + mu n) - 2 * algBtheta lam mu n ^ 2 := by
  simp only [algTheta_def, algHtheta_def, algBtheta_def]
  ring

private lemma linComb3_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ a₂ a₃ : ℝ} (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0) (v₁ v₂ v₃ : E) :
    a₁ • v₁ + a₂ • v₂ + a₃ • v₃ = 0 := by
  simp [h₁, h₂, h₃]

private lemma linComb5_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0) (h₄ : a₄ = 0) (h₅ : a₅ = 0)
    (v₁ v₂ v₃ v₄ v₅ : E) :
    a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ + a₅ • v₅ = 0 := by
  simp [h₁, h₂, h₃, h₄, h₅]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Equivalence of residual vector forms (i) and (ii) in `algEllVec`:
expression (i) equals
$p_n - \frac{2\bar{\theta}_n}{\theta_n} z_n + \frac{\tilde{\theta}_n}{\theta_n} y_n -
\frac{2\lambda_n}{\theta_n} x_n - \frac{\theta'_n}{\theta_n} p_{n-1} +
\frac{2\bar{\theta}_n\bar{\alpha}_n}{\theta_n} z_{n-1} -
\frac{\tilde{\theta}_n\alpha_n}{\theta_n} y_{n-1}$. -/
theorem lemma_ell_n_eq_ii (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) {n : ℕ}
    (hsum : lam n + mu n ≠ 0) (hθ : algTheta γ lam mu hbeta n ≠ 0)
    (hhθ : algHtheta γ lam mu hbeta n ≠ 0) :
    algEllVec hM A C x₀ γ lam mu hbeta u v n =
      algP hM A C x₀ γ lam mu hbeta u v n -
        (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) •
          algZ hM A C x₀ γ lam mu hbeta u v n +
        (algTtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) •
          algY hM A C x₀ γ lam mu hbeta u v n -
        (2 * lam n / algTheta γ lam mu hbeta n) • algX hM A C x₀ γ lam mu hbeta u v n -
        (algPtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) •
          algPPrev hM A C x₀ γ lam mu hbeta u v n +
        (2 * algBtheta lam mu n * algBalpha γ lam mu n / algTheta γ lam mu hbeta n) •
          algZPrev hM A C x₀ γ lam mu hbeta u v n -
        (algTtheta γ lam mu hbeta n * algAlpha lam mu n / algTheta γ lam mu hbeta n) •
          algYPrev hM A C x₀ γ lam mu hbeta u v n := by
  symm
  rw [← sub_eq_zero, algEllVec_eq_sub_one_sub, algZ_eq, algY_eq]
  set xn := algX hM A C x₀ γ lam mu hbeta u v n
  set ynP := algYPrev hM A C x₀ γ lam mu hbeta u v n
  set znP := algZPrev hM A C x₀ γ lam mu hbeta u v n
  set pnP := algPPrev hM A C x₀ γ lam mu hbeta u v n
  set pn := algP hM A C x₀ γ lam mu hbeta u v n
  have h1 : 1 - algAlpha lam mu n = lam n / (lam n + mu n) := one_sub_algAlpha hsum
  have hcollect :
      (pn - (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) •
            (xn + algAlpha lam mu n • (pnP - xn) +
              algBalpha γ lam mu n • (znP - pnP) +
              (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n) • u n + v n) +
          (algTtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) •
            (xn + algAlpha lam mu n • (ynP - xn) + u n) -
          (2 * lam n / algTheta γ lam mu hbeta n) • xn -
          (algPtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) • pnP +
          (2 * algBtheta lam mu n * algBalpha γ lam mu n / algTheta γ lam mu hbeta n) • znP -
          (algTtheta γ lam mu hbeta n * algAlpha lam mu n / algTheta γ lam mu hbeta n) • ynP) -
        (pn - (1 - algAlpha lam mu n) • xn - algAlpha lam mu n • pnP +
          (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n -
          (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n) =
      (-((2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) * (1 - algAlpha lam mu n)) +
          (algTtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) * (1 - algAlpha lam mu n) -
          2 * lam n / algTheta γ lam mu hbeta n + (1 - algAlpha lam mu n)) • xn +
        (-(2 * algBtheta lam mu n / algTheta γ lam mu hbeta n *
            (algAlpha lam mu n - algBalpha γ lam mu n)) -
          algPtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n + algAlpha lam mu n) • pnP +
        ((algTtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n -
            2 * algBtheta lam mu n / algTheta γ lam mu hbeta n *
              (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n)) -
          γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n := by
    module
  rw [hcollect]
  refine linComb3_eq_zero ?_ ?_ ?_ xn pnP (u n)
  · rw [h1]; simp only [algBtheta_def, algTtheta_def]
    field_simp [hθ, hsum]; simp only [algTheta_def]; ring
  · simp only [algPtheta_def, algAlpha_def, algBtheta_def]
    field_simp [hθ, hsum]; simp only [algTheta_def]; ring
  · simp only [algBtheta_def, algTtheta_def]
    field_simp [hθ, hhθ]; simp only [algTheta_def, algHtheta_def]; ring

/-- Equivalence of residual vector forms (i) and (iii) in `algEllVec`:
expression (i) equals
$\frac{1}{\lambda_n}(x_{n+1} - x_n) + \frac{\tilde{\theta}_n}{\hat{\theta}_n} u_n +
\frac{(2 - \gamma_n \hat{\beta})(\lambda_n + \mu_n)}{\theta_n} v_n$. -/
theorem lemma_ell_n_eq_iii (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) {n : ℕ}
    (hlam : lam n ≠ 0) (hθ : algTheta γ lam mu hbeta n ≠ 0)
    (hhθ : algHtheta γ lam mu hbeta n ≠ 0) :
    algEllVec hM A C x₀ γ lam mu hbeta u v n =
      (1 / lam n) •
          (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - algX hM A C x₀ γ lam mu hbeta u v n) +
        (algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • u n +
        ((2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) • v n := by
  set xn := algX hM A C x₀ γ lam mu hbeta u v n
  set pn := algP hM A C x₀ γ lam mu hbeta u v n
  set zn := algZ hM A C x₀ γ lam mu hbeta u v n
  set znP := algZPrev hM A C x₀ γ lam mu hbeta u v n
  set pnP := algPPrev hM A C x₀ γ lam mu hbeta u v n
  have hx : algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xn =
      lam n • (pn - zn) + (algBalpha γ lam mu n * lam n) • (znP - pnP) := by
    change algX hM A C x₀ γ lam mu hbeta u v (n + 1) -
        algX hM A C x₀ γ lam mu hbeta u v n = _
    rw [algX_succ]; abel
  have hdiff :
      (1 / lam n) • (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xn) =
        pn - (zn - algBalpha γ lam mu n • (znP - pnP)) := by
    rw [hx, smul_add, smul_smul, smul_smul, one_div_mul_cancel hlam, one_smul,
      show (1 / lam n) * (algBalpha γ lam mu n * lam n) = algBalpha γ lam mu n by
        field_simp [hlam]]
    abel
  change algEllVec hM A C x₀ γ lam mu hbeta u v n =
    (1 / lam n) • (algX hM A C x₀ γ lam mu hbeta u v (n + 1) - xn) +
      (algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • u n +
      ((2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) • v n
  rw [hdiff, ← sub_eq_zero, algEllVec_eq_sub_one_sub]
  have hz_sub : zn - algBalpha γ lam mu n • (znP - pnP) =
      xn + algAlpha lam mu n • (pnP - xn) +
        (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n) • u n + v n := by
    dsimp only [zn, xn, pnP, znP]
    rw [algZ_eq]
    abel
  rw [hz_sub]
  have hcollect :
      (pn - (1 - algAlpha lam mu n) • xn - algAlpha lam mu n • pnP +
          (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n) • u n -
          (2 * algBtheta lam mu n / algTheta γ lam mu hbeta n) • v n) -
        (pn - (xn + algAlpha lam mu n • (pnP - xn) +
            (algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n) • u n + v n) +
          (algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • u n +
          ((2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) • v n) =
      (γ n * hbeta * lam n ^ 2 / algHtheta γ lam mu hbeta n +
          algBtheta lam mu n * γ n * hbeta / algHtheta γ lam mu hbeta n -
          algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) • u n +
        (1 - 2 * algBtheta lam mu n / algTheta γ lam mu hbeta n -
          (2 - γ n * hbeta) * (lam n + mu n) / algTheta γ lam mu hbeta n) • v n +
        (0 : ℝ) • xn := by
    module
  rw [hcollect]
  refine linComb3_eq_zero ?_ ?_ rfl (u n) (v n) xn
  · simp only [algBtheta_def, algTtheta_def]
    field_simp [hhθ]; ring
  · simp only [algBtheta_def]
    field_simp [hθ]; simp only [algTheta_def]; ring

end ParameterAndEllIdentities

/-! ### Lyapunov Identity -/

section LyapunovIdentity

private lemma inner_M_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) (a b : ℝ) (v r₁ r₂ : H) :
    ⟪a • v + r₁, M (b • v + r₂)⟫_ℝ =
      (a * b) * ⟪v, M v⟫_ℝ + ⟪v, M (a • r₂ + b • r₁)⟫_ℝ + ⟪r₁, M r₂⟫_ℝ := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hM.inner_comm v r₁]
  simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
  ring

private lemma metricNorm_sub_sq_add_two_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (a b c d : H) :
    metricNorm M (b - d) ^ 2 - metricNorm M (a - d) ^ 2 + 2 * ⟪a - b, M (c - d)⟫_ℝ =
      metricNorm M (b - c) ^ 2 - metricNorm M (a - c) ^ 2 := by
  rw [metricNorm_sub_sq hM, metricNorm_sub_sq hM, metricNorm_sub_sq hM, metricNorm_sub_sq hM,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hM.inner_comm c a,
    hM.inner_comm c b, hM.inner_comm d a, hM.inner_comm d b]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

private lemma linComb4_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ a₂ a₃ a₄ : ℝ} (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0) (h₄ : a₄ = 0)
    (v₁ v₂ v₃ v₄ : E) :
    a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ = 0 := by
  simp [h₁, h₂, h₃, h₄]

private lemma linComb6_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ} (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0) (h₄ : a₄ = 0)
    (h₅ : a₅ = 0) (h₆ : a₆ = 0) (v₁ v₂ v₃ v₄ v₅ v₆ : E) :
    a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ + a₅ • v₅ + a₆ • v₆ = 0 := by
  simp [h₁, h₂, h₃, h₄, h₅, h₆]

omit [CompleteSpace H] in
private lemma quad_step_eq_zero (hM : IsMetricOperator M lMin lMax)
    {L U G hbeta α θ hθ' bθ tθ : ℝ} (hsum : L + U ≠ 0) (hθ : θ ≠ 0) (hhθ : hθ' ≠ 0)
    (hα : α = U / (L + U)) (hθ_eq : θ = (4 - G * hbeta) * (L + U) - 2 * L ^ 2)
    (hhθ_eq : hθ' = 2 * L + 2 * U - G * hbeta * L ^ 2) (hbθ_eq : bθ = L + U - L ^ 2)
    (htθ_eq : tθ = (L + U) * G * hbeta) (p z y x pp w yp : H) :
    let r1 := (-L) • z + (L * G * α) • w
    let r3 := U • z + (-G * U + L * G * α) • w
    let r5 := -(2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
      ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp
    let r6 := -y - pp + yp
    let u := y - (1 - α) • x - α • yp
    let v := z - (1 - α) • x - α • pp - (G * α) • w - (bθ * G * hbeta / hθ') • u
    ⟪L • p + r1, M (L • p + r1)⟫_ℝ + 2 * ⟪(-1 : ℝ) • p + x, M (L • p + r1)⟫_ℝ +
        2 * ⟪(-U) • p + r3, M ((1 : ℝ) • p + (-pp))⟫_ℝ +
        (θ / 2) * ⟪(1 : ℝ) • p + r5, M ((1 : ℝ) • p + r5)⟫_ℝ +
        (U * G * hbeta / 2) * ⟪(1 : ℝ) • p + r6, M ((1 : ℝ) • p + r6)⟫_ℝ +
        (L * G * hbeta / 2) * ⟪(-1 : ℝ) • p + y, M ((-1 : ℝ) • p + y)⟫_ℝ -
        (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
        ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v, M v⟫_ℝ = 0 := by
  intro r1 r3 r5 r6 u v
  let r1' := (L * G * α) • w
  let r3' := (-G * U + L * G * α) • w
  let r5' := (tθ / θ) • y - (2 * L / θ) • x -
    ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp
  let v' := -(1 - α) • x - α • pp - (G * α) • w - (bθ * G * hbeta / hθ') • u
  let r5'' := -(2 * L / θ) • x -
    ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp
  let r6' := -pp + yp
  let u' := -(1 - α) • x - α • yp
  let v'' := -(1 - α) • x - α • pp - (G * α) • w - (bθ * G * hbeta / hθ') • u'
  let r5''' := -((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp
  let u'' := -α • yp
  let v''' := -α • pp - (G * α) • w - (bθ * G * hbeta / hθ') • u''
  have hp :
      ⟪L • p + r1, M (L • p + r1)⟫_ℝ + 2 * ⟪(-1 : ℝ) • p + x, M (L • p + r1)⟫_ℝ +
          2 * ⟪(-U) • p + r3, M ((1 : ℝ) • p + (-pp))⟫_ℝ +
          (θ / 2) * ⟪(1 : ℝ) • p + r5, M ((1 : ℝ) • p + r5)⟫_ℝ +
          (U * G * hbeta / 2) * ⟪(1 : ℝ) • p + r6, M ((1 : ℝ) • p + r6)⟫_ℝ +
          (L * G * hbeta / 2) * ⟪(-1 : ℝ) • p + y, M ((-1 : ℝ) • p + y)⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v, M v⟫_ℝ =
        ⟪r1, M r1⟫_ℝ + 2 * ⟪x, M r1⟫_ℝ + 2 * ⟪r3, M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5, M r5⟫_ℝ + (U * G * hbeta / 2) * ⟪r6, M r6⟫_ℝ +
          (L * G * hbeta / 2) * ⟪y, M y⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v, M v⟫_ℝ := by
    rw [inner_M_decomp hM L L p r1 r1, inner_M_decomp hM (-1) L p x r1,
      inner_M_decomp hM (-U) 1 p r3 (-pp), inner_M_decomp hM 1 1 p r5 r5,
      inner_M_decomp hM 1 1 p r6 r6, inner_M_decomp hM (-1) (-1) p y y]
    have hdiag : (L * L + 2 * ((-1 : ℝ) * L) + 2 * ((-U) * 1) + θ / 2 * (1 * 1) +
        U * G * hbeta / 2 * (1 * 1) + L * G * hbeta / 2 * ((-1 : ℝ) * (-1))) = 0 := by
      rw [hθ_eq]; ring
    let s : H := (2 * L) • r1 + (2 : ℝ) • ((-1 : ℝ) • r1 + L • x) +
      (2 : ℝ) • ((-U) • (-pp) + (1 : ℝ) • r3) + (θ / 2) • ((1 : ℝ) • r5 + (1 : ℝ) • r5) +
      (U * G * hbeta / 2) • ((1 : ℝ) • r6 + (1 : ℝ) • r6) +
      (L * G * hbeta / 2) • ((-1 : ℝ) • y + (-1 : ℝ) • y)
    have hs : s = 0 := by
      rw [show s = (-2 * (L - 1) * L + 2 * U - θ * (2 * bθ / θ)) • z +
          (θ * (tθ / θ) - U * G * hbeta - L * G * hbeta) • y +
          (2 * L - θ * (2 * L / θ)) • x +
          (2 * U - θ * ((2 - G * hbeta) * U / θ) - U * G * hbeta) • pp +
          (2 * (L - 1) * (L * G * α) + 2 * (-G * U + L * G * α) +
            θ * (2 * bθ * G * α / θ)) • w +
          (-(θ * (tθ * α / θ)) + U * G * hbeta) • yp by dsimp only [s, r1, r3, r5, r6]; module]
      refine linComb6_eq_zero ?_ ?_ ?_ ?_ ?_ ?_ z y x pp w yp
      · field_simp [hθ]; simp only [hbθ_eq]; ring
      · field_simp [hθ]; simp only [htθ_eq]; ring
      · field_simp [hθ]; ring
      · field_simp [hθ]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [htθ_eq]; ring
    have hlin_inner :
        ⟪p, M (L • r1 + L • r1)⟫_ℝ + 2 * ⟪p, M ((-1 : ℝ) • r1 + L • x)⟫_ℝ +
            2 * ⟪p, M ((-U) • (-pp) + (1 : ℝ) • r3)⟫_ℝ +
            (θ / 2) * ⟪p, M ((1 : ℝ) • r5 + (1 : ℝ) • r5)⟫_ℝ +
            (U * G * hbeta / 2) * ⟪p, M ((1 : ℝ) • r6 + (1 : ℝ) • r6)⟫_ℝ +
            (L * G * hbeta / 2) * ⟪p, M ((-1 : ℝ) • y + (-1 : ℝ) • y)⟫_ℝ = 0 := by
      rw [show ⟪p, M (L • r1 + L • r1)⟫_ℝ + 2 * ⟪p, M ((-1 : ℝ) • r1 + L • x)⟫_ℝ +
          2 * ⟪p, M ((-U) • (-pp) + (1 : ℝ) • r3)⟫_ℝ +
          (θ / 2) * ⟪p, M ((1 : ℝ) • r5 + (1 : ℝ) • r5)⟫_ℝ +
          (U * G * hbeta / 2) * ⟪p, M ((1 : ℝ) • r6 + (1 : ℝ) • r6)⟫_ℝ +
          (L * G * hbeta / 2) * ⟪p, M ((-1 : ℝ) • y + (-1 : ℝ) • y)⟫_ℝ = ⟪p, M s⟫_ℝ by
        dsimp only [s]; simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]; ring,
        hs, map_zero, inner_zero_right]
    linarith [show (L * L + 2 * ((-1 : ℝ) * L) + 2 * ((-U) * 1) + θ / 2 * (1 * 1) +
        U * G * hbeta / 2 * (1 * 1) + L * G * hbeta / 2 * ((-1 : ℝ) * (-1))) * ⟪p, M p⟫_ℝ = 0 by
      rw [hdiag, zero_mul]]
  have hz :
      ⟪r1, M r1⟫_ℝ + 2 * ⟪x, M r1⟫_ℝ + 2 * ⟪r3, M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5, M r5⟫_ℝ + (U * G * hbeta / 2) * ⟪r6, M r6⟫_ℝ +
          (L * G * hbeta / 2) * ⟪y, M y⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v, M v⟫_ℝ =
        ⟪r1', M r1'⟫_ℝ + 2 * ⟪x, M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5', M r5'⟫_ℝ + (U * G * hbeta / 2) * ⟪r6, M r6⟫_ℝ +
          (L * G * hbeta / 2) * ⟪y, M y⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v', M v'⟫_ℝ := by
    have hr1 : r1 = (-L) • z + r1' := rfl
    have hx1 : 2 * ⟪x, M r1⟫_ℝ = 2 * ((-L) * ⟪z, M x⟫_ℝ + ⟪x, M r1'⟫_ℝ) := by
      rw [hr1, map_add, map_smul, inner_add_right, real_inner_smul_right, hM.inner_comm x z]
    have hr3 : r3 = U • z + r3' := rfl
    have hp3 : 2 * ⟪r3, M (-pp)⟫_ℝ = 2 * ((-U) * ⟪z, M pp⟫_ℝ + ⟪r3', M (-pp)⟫_ℝ) := by
      rw [hr3, inner_add_left, real_inner_smul_left, map_neg, inner_neg_right, inner_neg_right]
      ring
    have hr5 : r5 = (-(2 * bθ / θ)) • z + r5' := by dsimp only [r5, r5']; module
    have hv : v = (1 : ℝ) • z + v' := by dsimp only [v, v']; module
    rw [hx1, hp3, hr1, inner_M_decomp hM (-L) (-L) z r1' r1',
      hr5, inner_M_decomp hM (-(2 * bθ / θ)) (-(2 * bθ / θ)) z r5' r5',
      hv, inner_M_decomp hM 1 1 z v' v']
    have hdiag : (-L) * (-L) + (θ / 2) * (-(2 * bθ / θ) * -(2 * bθ / θ)) -
        ((L + U) * hθ' / θ) * (1 * 1) = 0 := by
      field_simp [hθ]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
    let s : H := ((-L) • r1' + (-L) • r1') + (-2 * L) • x + (-2 * U) • pp +
      (θ / 2) • ((-(2 * bθ / θ)) • r5' + (-(2 * bθ / θ)) • r5') -
      ((L + U) * hθ' / θ) • ((1 : ℝ) • v' + (1 : ℝ) • v')
    have hs : s = 0 := by
      rw [show s =
          (-θ * (2 * bθ / θ) * (tθ / θ) + 2 * (L + U) * hθ' / θ * (bθ * G * hbeta / hθ')) • y +
          (-2 * L + θ * (2 * bθ / θ) * (2 * L / θ) +
            2 * (L + U) * hθ' / θ * (1 - α) * (1 - bθ * G * hbeta / hθ')) • x +
          (-2 * U + θ * (2 * bθ / θ) * ((2 - G * hbeta) * U / θ) +
            2 * (L + U) * hθ' / θ * α) • pp +
          (-2 * L * (L * G * α) - θ * (2 * bθ / θ) * (2 * bθ * G * α / θ) +
            2 * (L + U) * hθ' / θ * (G * α)) • w +
          (θ * (2 * bθ / θ) * (tθ * α / θ) -
            2 * (L + U) * hθ' / θ * (bθ * G * hbeta / hθ') * α) • yp by
        dsimp only [s, r1', r5', v', u]; module]
      refine linComb5_eq_zero ?_ ?_ ?_ ?_ ?_ y x pp w yp
      · field_simp [hθ, hhθ]; simp only [htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · field_simp [hθ, hhθ]; simp only [htθ_eq]; ring
    have hlin_inner :
        ⟪z, M ((-L) • r1' + (-L) • r1')⟫_ℝ + 2 * ((-L) * ⟪z, M x⟫_ℝ) + 2 * ((-U) * ⟪z, M pp⟫_ℝ) +
            (θ / 2) * ⟪z, M ((-(2 * bθ / θ)) • r5' + (-(2 * bθ / θ)) • r5')⟫_ℝ -
            ((L + U) * hθ' / θ) * ⟪z, M ((1 : ℝ) • v' + (1 : ℝ) • v')⟫_ℝ = 0 := by
      rw [show ⟪z, M ((-L) • r1' + (-L) • r1')⟫_ℝ + 2 * ((-L) * ⟪z, M x⟫_ℝ) +
          2 * ((-U) * ⟪z, M pp⟫_ℝ) +
          (θ / 2) * ⟪z, M ((-(2 * bθ / θ)) • r5' + (-(2 * bθ / θ)) • r5')⟫_ℝ -
          ((L + U) * hθ' / θ) * ⟪z, M ((1 : ℝ) • v' + (1 : ℝ) • v')⟫_ℝ = ⟪z, M s⟫_ℝ by
        dsimp only [s]
        simp only [map_sub, map_add, map_smul, inner_sub_right, inner_add_right,
          real_inner_smul_right]; field_simp [hθ],
        hs, map_zero, inner_zero_right]
    linarith [show ((-L) * (-L) + (θ / 2) * (-(2 * bθ / θ) * -(2 * bθ / θ)) -
        ((L + U) * hθ' / θ) * (1 * 1)) * ⟪z, M z⟫_ℝ = 0 by rw [hdiag, zero_mul]]
  have hy :
      ⟪r1', M r1'⟫_ℝ + 2 * ⟪x, M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5', M r5'⟫_ℝ + (U * G * hbeta / 2) * ⟪r6, M r6⟫_ℝ +
          (L * G * hbeta / 2) * ⟪y, M y⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u, M u⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v', M v'⟫_ℝ =
        ⟪r1', M r1'⟫_ℝ + 2 * ⟪x, M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5'', M r5''⟫_ℝ + (U * G * hbeta / 2) * ⟪r6', M r6'⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u', M u'⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v'', M v''⟫_ℝ := by
    have hr5 : r5' = (tθ / θ) • y + r5'' := by dsimp only [r5', r5'']; module
    have hr6 : r6 = (-1 : ℝ) • y + r6' := by dsimp only [r6, r6']; rw [neg_one_smul]; abel
    have hu : u = (1 : ℝ) • y + u' := by dsimp only [u, u']; module
    have hv : v' = (-(bθ * G * hbeta / hθ')) • y + v'' := by dsimp only [v', v'', u, u']; module
    rw [hr5, inner_M_decomp hM (tθ / θ) (tθ / θ) y r5'' r5'',
      hr6, inner_M_decomp hM (-1) (-1) y r6' r6',
      hu, inner_M_decomp hM 1 1 y u' u',
      hv, inner_M_decomp hM (-(bθ * G * hbeta / hθ')) (-(bθ * G * hbeta / hθ')) y v'' v'']
    have hdiag : (θ / 2) * ((tθ / θ) * (tθ / θ)) + U * G * hbeta / 2 * ((-1 : ℝ) * (-1)) +
        L * G * hbeta / 2 - ((L + U) * tθ / hθ') * (1 * 1) -
        ((L + U) * hθ' / θ) * (-(bθ * G * hbeta / hθ') * -(bθ * G * hbeta / hθ')) = 0 := by
      field_simp [hθ, hhθ]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
    let s : H := (θ / 2) • ((tθ / θ) • r5'' + (tθ / θ) • r5'') +
      (U * G * hbeta / 2) • ((-1 : ℝ) • r6' + (-1 : ℝ) • r6') -
      ((L + U) * tθ / hθ') • ((1 : ℝ) • u' + (1 : ℝ) • u') -
      ((L + U) * hθ' / θ) • ((-(bθ * G * hbeta / hθ')) • v'' +
        (-(bθ * G * hbeta / hθ')) • v'')
    have hs : s = 0 := by
      rw [show s = (-θ * (tθ / θ) * (2 * L / θ) + 2 * ((L + U) * tθ / hθ') * (1 - α) -
            2 * ((L + U) * hθ' / θ) * (bθ * G * hbeta / hθ') * (1 - α) *
              (1 - bθ * G * hbeta / hθ')) • x +
          (-θ * (tθ / θ) * ((2 - G * hbeta) * U / θ) + U * G * hbeta -
            2 * ((L + U) * hθ' / θ) * (bθ * G * hbeta / hθ') * α) • pp +
          (θ * (tθ / θ) * (2 * bθ * G * α / θ) -
            2 * ((L + U) * hθ' / θ) * (bθ * G * hbeta / hθ') * (G * α)) • w +
          (-θ * (tθ / θ) * (tθ * α / θ) - U * G * hbeta + 2 * ((L + U) * tθ / hθ') * α +
            2 * ((L + U) * hθ' / θ) * (bθ * G * hbeta / hθ') * (bθ * G * hbeta / hθ') *
              α) • yp by dsimp only [s, r5'', r6', u', v'']; module]
      refine linComb4_eq_zero ?_ ?_ ?_ ?_ x pp w yp
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hbθ_eq, htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hbθ_eq, htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
    have hlin_inner :
        (θ / 2) * ⟪y, M ((tθ / θ) • r5'' + (tθ / θ) • r5'')⟫_ℝ +
            (U * G * hbeta / 2) * ⟪y, M ((-1 : ℝ) • r6' + (-1 : ℝ) • r6')⟫_ℝ -
            ((L + U) * tθ / hθ') * ⟪y, M ((1 : ℝ) • u' + (1 : ℝ) • u')⟫_ℝ -
            ((L + U) * hθ' / θ) *
              ⟪y, M ((-(bθ * G * hbeta / hθ')) • v'' + (-(bθ * G * hbeta / hθ')) • v'')⟫_ℝ = 0 := by
      rw [show (θ / 2) * ⟪y, M ((tθ / θ) • r5'' + (tθ / θ) • r5'')⟫_ℝ +
          (U * G * hbeta / 2) * ⟪y, M ((-1 : ℝ) • r6' + (-1 : ℝ) • r6')⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪y, M ((1 : ℝ) • u' + (1 : ℝ) • u')⟫_ℝ -
          ((L + U) * hθ' / θ) * ⟪y, M ((-(bθ * G * hbeta / hθ')) • v'' +
            (-(bθ * G * hbeta / hθ')) • v'')⟫_ℝ = ⟪y, M s⟫_ℝ by
        dsimp only [s]
        simp only [map_sub, map_add, map_smul, inner_sub_right, inner_add_right,
          real_inner_smul_right],
        hs, map_zero, inner_zero_right]
    linarith [show ((θ / 2) * ((tθ / θ) * (tθ / θ)) + U * G * hbeta / 2 * ((-1 : ℝ) * (-1)) +
        L * G * hbeta / 2 - ((L + U) * tθ / hθ') * (1 * 1) -
        ((L + U) * hθ' / θ) * (-(bθ * G * hbeta / hθ') * -(bθ * G * hbeta / hθ'))) *
        ⟪y, M y⟫_ℝ = 0 by rw [hdiag, zero_mul]]
  have hx :
      ⟪r1', M r1'⟫_ℝ + 2 * ⟪x, M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5'', M r5''⟫_ℝ + (U * G * hbeta / 2) * ⟪r6', M r6'⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u', M u'⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v'', M v''⟫_ℝ =
        ⟪r1', M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5''', M r5'''⟫_ℝ + (U * G * hbeta / 2) * ⟪r6', M r6'⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u'', M u''⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v''', M v'''⟫_ℝ := by
    have hr5 : r5'' = (-(2 * L / θ)) • x + r5''' := by dsimp only [r5'', r5''']; module
    have hu : u' = (-(1 - α)) • x + u'' := by dsimp only [u', u'']; module
    have hv : v'' = (-(1 - α) * (1 - bθ * G * hbeta / hθ')) • x + v''' := by
      dsimp only [v'', v''', u', u'']; module
    rw [hr5, inner_M_decomp hM (-(2 * L / θ)) (-(2 * L / θ)) x r5''' r5''',
      hu, inner_M_decomp hM (-(1 - α)) (-(1 - α)) x u'' u'',
      hv, inner_M_decomp hM (-(1 - α) * (1 - bθ * G * hbeta / hθ'))
        (-(1 - α) * (1 - bθ * G * hbeta / hθ')) x v''' v''']
    have hdiag : (θ / 2) * (-(2 * L / θ) * -(2 * L / θ)) -
        ((L + U) * tθ / hθ') * (-(1 - α) * -(1 - α)) -
        ((L + U) * hθ' / θ) * ((-(1 - α) * (1 - bθ * G * hbeta / hθ')) *
          (-(1 - α) * (1 - bθ * G * hbeta / hθ'))) = 0 := by
      rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
    let s : H := (2 : ℝ) • r1' + (θ / 2) • ((-(2 * L / θ)) • r5''' + (-(2 * L / θ)) • r5''') -
      ((L + U) * tθ / hθ') • ((-(1 - α)) • u'' + (-(1 - α)) • u'') -
      ((L + U) * hθ' / θ) • ((-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''' +
        (-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''')
    have hs : s = 0 := by
      rw [show s = (θ * (2 * L / θ) * ((2 - G * hbeta) * U / θ) -
            2 * ((L + U) * hθ' / θ) * (1 - α) * (1 - bθ * G * hbeta / hθ') * α) • pp +
          (2 * (L * G * α) - θ * (2 * L / θ) * (2 * bθ * G * α / θ) -
            2 * ((L + U) * hθ' / θ) * (1 - α) * (1 - bθ * G * hbeta / hθ') * (G * α)) • w +
          (θ * (2 * L / θ) * (tθ * α / θ) - 2 * ((L + U) * tθ / hθ') * (1 - α) * α +
            2 * ((L + U) * hθ' / θ) * (1 - α) * (1 - bθ * G * hbeta / hθ') *
              (bθ * G * hbeta / hθ') * α) • yp by dsimp only [s, r1', r5''', u'', v''']; module]
      refine linComb3_eq_zero ?_ ?_ ?_ pp w yp
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
    have hlin_inner :
        2 * ⟪x, M r1'⟫_ℝ + (θ / 2) * ⟪x, M ((-(2 * L / θ)) • r5''' + (-(2 * L / θ)) • r5''')⟫_ℝ -
            ((L + U) * tθ / hθ') * ⟪x, M ((-(1 - α)) • u'' + (-(1 - α)) • u'')⟫_ℝ -
            ((L + U) * hθ' / θ) *
              ⟪x, M ((-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''' +
                (-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''')⟫_ℝ = 0 := by
      rw [show 2 * ⟪x, M r1'⟫_ℝ +
          (θ / 2) * ⟪x, M ((-(2 * L / θ)) • r5''' + (-(2 * L / θ)) • r5''')⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪x, M ((-(1 - α)) • u'' + (-(1 - α)) • u'')⟫_ℝ -
          ((L + U) * hθ' / θ) * ⟪x, M ((-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''' +
            (-(1 - α) * (1 - bθ * G * hbeta / hθ')) • v''')⟫_ℝ = ⟪x, M s⟫_ℝ by
        dsimp only [s]
        simp only [map_sub, map_add, map_smul, inner_sub_right, inner_add_right,
          real_inner_smul_right],
        hs, map_zero, inner_zero_right]
    linarith [show ((θ / 2) * (-(2 * L / θ) * -(2 * L / θ)) -
        ((L + U) * tθ / hθ') * (-(1 - α) * -(1 - α)) -
        ((L + U) * hθ' / θ) * ((-(1 - α) * (1 - bθ * G * hbeta / hθ')) *
          (-(1 - α) * (1 - bθ * G * hbeta / hθ')))) * ⟪x, M x⟫_ℝ = 0 by
      rw [hdiag, zero_mul]]
  have hprev :
      ⟪r1', M r1'⟫_ℝ + 2 * ⟪r3', M (-pp)⟫_ℝ +
          (θ / 2) * ⟪r5''', M r5'''⟫_ℝ + (U * G * hbeta / 2) * ⟪r6', M r6'⟫_ℝ -
          (L * G * α * hbeta / 2) * ⟪yp - pp, M (yp - pp)⟫_ℝ -
          ((L + U) * tθ / hθ') * ⟪u'', M u''⟫_ℝ - ((L + U) * hθ' / θ) * ⟪v''', M v'''⟫_ℝ = 0 := by
    have hw_pp : ⟪pp, M w⟫_ℝ = ⟪w, M pp⟫_ℝ := (hM.inner_comm pp w).symm
    have hyp_pp : ⟪pp, M yp⟫_ℝ = ⟪yp, M pp⟫_ℝ := (hM.inner_comm pp yp).symm
    have hyp_w : ⟪w, M yp⟫_ℝ = ⟪yp, M w⟫_ℝ := (hM.inner_comm w yp).symm
    dsimp only [r1', r3', r5''', r6', u'', v''']
    simp only [map_sub, map_add, map_neg, map_smul, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, hw_pp, hyp_pp, hyp_w]
    have h6 : ∀ (c1 c2 c3 c4 c5 c6 : ℝ),
        c1 = 0 → c2 = 0 → c3 = 0 → c4 = 0 → c5 = 0 → c6 = 0 →
          c1 * ⟪pp, M pp⟫_ℝ + c2 * ⟪w, M w⟫_ℝ + c3 * ⟪yp, M yp⟫_ℝ +
            c4 * ⟪w, M pp⟫_ℝ + c5 * ⟪yp, M pp⟫_ℝ + c6 * ⟪yp, M w⟫_ℝ = 0 := by
      rintro c1 c2 c3 c4 c5 c6 rfl rfl rfl rfl rfl rfl; ring
    trans (((θ / 2) * ((2 - G * hbeta) * U / θ) ^ 2 + U * G * hbeta / 2 - L * G * α * hbeta / 2 -
          ((L + U) * hθ' / θ) * α ^ 2) * ⟪pp, M pp⟫_ℝ +
        ((L * G * α) ^ 2 + (θ / 2) * (2 * bθ * G * α / θ) ^ 2 -
          ((L + U) * hθ' / θ) * (G * α) ^ 2) * ⟪w, M w⟫_ℝ +
        ((θ / 2) * (tθ * α / θ) ^ 2 + U * G * hbeta / 2 - L * G * α * hbeta / 2 -
          ((L + U) * tθ / hθ') * α ^ 2 -
          ((L + U) * hθ' / θ) * (bθ * G * hbeta * α / hθ') ^ 2) * ⟪yp, M yp⟫_ℝ +
        (-2 * (-G * U + L * G * α) -
          θ * ((2 - G * hbeta) * U / θ) * (2 * bθ * G * α / θ) -
          2 * ((L + U) * hθ' / θ) * α * (G * α)) * ⟪w, M pp⟫_ℝ +
        (θ * ((2 - G * hbeta) * U / θ) * (tθ * α / θ) - U * G * hbeta + L * G * α * hbeta +
          2 * ((L + U) * hθ' / θ) * α ^ 2 * (bθ * G * hbeta / hθ')) * ⟪yp, M pp⟫_ℝ +
        (-θ * (2 * bθ * G * α / θ) * (tθ * α / θ) +
          2 * ((L + U) * hθ' / θ) * (G * α) * α * (bθ * G * hbeta / hθ')) * ⟪yp, M w⟫_ℝ)
    · ring
    · refine h6 _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hα]; field_simp [hθ, hsum]; simp only [hθ_eq, hhθ_eq]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq, htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hsum]; simp only [hθ_eq, hhθ_eq, hbθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hbθ_eq, htθ_eq]; ring
      · rw [hα]; field_simp [hθ, hhθ, hsum]; simp only [hθ_eq, hbθ_eq, htθ_eq]; ring
  exact hp.trans <| hz.trans <| hy.trans <| hx.trans hprev

/-- **Fundamental Lyapunov identity** for `algState`: for all `n : ℕ` and any `xs : H`,
$V_{n+1} + 2\gamma_n(\lambda_n - \bar{\alpha}_{n+1}\lambda_{n+1})\phi_n + \ell_{n-1} =
V_n + (\lambda_n + \mu_n)\bigl(\frac{\tilde{\theta}_n}{\hat{\theta}_n}\|u_n\|_M^2 +
\frac{\hat{\theta}_n}{\theta_n}\|v_n\|_M^2\bigr)$. -/
theorem lyapunov_identity (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ lam mu : ℕ → ℝ) (hbeta : ℝ) (u v : ℕ → H) (xs : H) {n : ℕ}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hγ : γ n ≠ 0) (hsum : lam n + mu n ≠ 0)
    (hsum1 : lam (n + 1) + mu (n + 1) ≠ 0) (hθ : algTheta γ lam mu hbeta n ≠ 0)
    (hhθ : algHtheta γ lam mu hbeta n ≠ 0) :
    algLyap hM A C x₀ γ lam mu hbeta u v xs (n + 1) +
        2 * γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) *
          algPhi hM A C x₀ γ lam mu hbeta u v xs n +
        algEllPrev hM A C x₀ γ lam mu hbeta u v n =
      algLyap hM A C x₀ γ lam mu hbeta u v xs n +
        (lam n + mu n) *
          ((algTtheta γ lam mu hbeta n / algHtheta γ lam mu hbeta n) * metricNorm M (u n) ^ 2 +
            (algHtheta γ lam mu hbeta n / algTheta γ lam mu hbeta n) * metricNorm M (v n) ^ 2) := by
  have hphi_comb : ∀ Φ : ℝ,
      2 * lam (n + 1) * γ (n + 1) * algAlpha lam mu (n + 1) * Φ +
          2 * γ n * (lam n - algBalpha γ lam mu (n + 1) * lam (n + 1)) * Φ =
        2 * γ n * lam n * Φ := fun Φ ↦ by
    have hm := mul_algBalpha_succ hγ hsum1
    linear_combination 2 * lam (n + 1) * Φ * hm.symm
  cases n with
  | zero =>
    let p0 := algP hM A C x₀ γ lam mu hbeta u v 0
    have hy0 : algY hM A C x₀ γ lam mu hbeta u v 0 = x₀ :=
      algY_zero_of_u_zero hM A C x₀ γ lam mu hbeta hu0
    have hz0 : algZ hM A C x₀ γ lam mu hbeta u v 0 = x₀ :=
      algZ_zero_of_u_v_zero hM A C x₀ γ lam mu hbeta hu0 hv0
    have hx1 : algX hM A C x₀ γ lam mu hbeta u v 1 = x₀ + lam 0 • (p0 - x₀) := by
      rw [algX_succ, algX_zero, algZPrev_zero, algPPrev_zero, hz0, sub_self, smul_zero, add_zero]
    have hev0 : algEllVec hM A C x₀ γ lam mu hbeta u v 0 = p0 - x₀ := by
      rw [algEllVec_def, algX_zero, algPPrev_zero, hu0, hv0, sub_self, smul_zero, add_zero,
        smul_zero, add_zero, smul_zero, sub_zero]
    have hell0 : algEll hM A C x₀ γ lam mu hbeta u v 0 =
        (algTheta γ lam mu hbeta 0 / 2 - 2 * mu 0 + mu 0 * γ 0 * hbeta / 2) *
          metricNorm M (p0 - x₀) ^ 2 := by
      rw [algEll_def, hev0, hz0, hy0, algZPrev_zero, algPPrev_zero, algYPrev_zero, prevReal_zero,
        sub_self, smul_zero, sub_zero, sub_zero, real_inner_smul_left,
        show (p0 - x₀ : H) = -(x₀ - p0) by abel, map_neg, inner_neg_right,
        ← metricNorm_sq hM (x₀ - p0), metricNorm_neg]
      have hmul : 2 * mu 0 * γ 0 * ((1 / γ 0) * -metricNorm M (x₀ - p0) ^ 2) =
          -(2 * mu 0 * metricNorm M (x₀ - p0) ^ 2) := by field_simp [hγ]
      rw [hmul, show x₀ - p0 = -(p0 - x₀) by abel, metricNorm_neg]; ring
    have hphi0 : 2 * γ 0 * lam 0 * algPhi hM A C x₀ γ lam mu hbeta u v xs 0 =
        2 * lam 0 * ⟪x₀ - p0, M (p0 - xs)⟫_ℝ +
          (lam 0 * γ 0 * hbeta / 2) * metricNorm M (p0 - x₀) ^ 2 := by
      rw [algPhi_def, hz0, hy0, real_inner_smul_left, show x₀ - p0 = -(p0 - x₀) by abel,
        metricNorm_neg]
      have h1 : 2 * γ 0 * lam 0 * ((1 / γ 0) * ⟪-(p0 - x₀), M (p0 - xs)⟫_ℝ +
          hbeta / 4 * metricNorm M (p0 - x₀) ^ 2) =
          2 * lam 0 * ⟪-(p0 - x₀), M (p0 - xs)⟫_ℝ +
            (lam 0 * γ 0 * hbeta / 2) * metricNorm M (p0 - x₀) ^ 2 := by
        field_simp [hγ]; ring
      rw [h1]
    have hx1_sq : metricNorm M (algX hM A C x₀ γ lam mu hbeta u v 1 - xs) ^ 2 =
        metricNorm M (x₀ - xs) ^ 2 + 2 * lam 0 * ⟪x₀ - xs, M (p0 - x₀)⟫_ℝ +
          lam 0 ^ 2 * metricNorm M (p0 - x₀) ^ 2 := by
      rw [hx1, show x₀ + lam 0 • (p0 - x₀) - xs = (x₀ - xs) + lam 0 • (p0 - x₀) by abel,
        metricNorm_add_sq hM, map_smul, real_inner_smul_right, metricNorm_smul, mul_pow, sq_abs]
      ring
    have hinner_diff : ⟪x₀ - xs, M (p0 - x₀)⟫_ℝ + ⟪x₀ - p0, M (p0 - xs)⟫_ℝ =
        -metricNorm M (p0 - x₀) ^ 2 := by
      rw [show x₀ - xs = (x₀ - p0) + (p0 - xs) by abel, inner_add_left,
        show x₀ - p0 = -(p0 - x₀) by abel, inner_neg_left, inner_neg_left,
        ← metricNorm_sq hM (p0 - x₀), hM.inner_comm (p0 - xs) (p0 - x₀)]
      ring
    rw [algLyap_succ, algLyap_zero, algEllPrev_zero, add_zero, hu0, hv0, metricNorm_zero,
      zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, mul_zero, add_zero]
    have hlhs :
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v 1 - xs) ^ 2 +
            2 * lam 1 * γ 1 * algAlpha lam mu 1 * algPhi hM A C x₀ γ lam mu hbeta u v xs 0 +
            algEll hM A C x₀ γ lam mu hbeta u v 0 +
            2 * γ 0 * (lam 0 - algBalpha γ lam mu 1 * lam 1) *
              algPhi hM A C x₀ γ lam mu hbeta u v xs 0 =
          metricNorm M (algX hM A C x₀ γ lam mu hbeta u v 1 - xs) ^ 2 +
            2 * γ 0 * lam 0 * algPhi hM A C x₀ γ lam mu hbeta u v xs 0 +
            algEll hM A C x₀ γ lam mu hbeta u v 0 := by
      linear_combination hphi_comb (algPhi hM A C x₀ γ lam mu hbeta u v xs 0)
    rw [hlhs, hx1_sq, hphi0, hell0]
    have hcomb :
        metricNorm M (x₀ - xs) ^ 2 + 2 * lam 0 * ⟪x₀ - xs, M (p0 - x₀)⟫_ℝ +
            lam 0 ^ 2 * metricNorm M (p0 - x₀) ^ 2 +
            (2 * lam 0 * ⟪x₀ - p0, M (p0 - xs)⟫_ℝ +
              lam 0 * γ 0 * hbeta / 2 * metricNorm M (p0 - x₀) ^ 2) +
            (algTheta γ lam mu hbeta 0 / 2 - 2 * mu 0 + mu 0 * γ 0 * hbeta / 2) *
              metricNorm M (p0 - x₀) ^ 2 =
          metricNorm M (x₀ - xs) ^ 2 +
            2 * lam 0 * (⟪x₀ - xs, M (p0 - x₀)⟫_ℝ + ⟪x₀ - p0, M (p0 - xs)⟫_ℝ) +
            (lam 0 ^ 2 + lam 0 * γ 0 * hbeta / 2 + algTheta γ lam mu hbeta 0 / 2 - 2 * mu 0 +
              mu 0 * γ 0 * hbeta / 2) * metricNorm M (p0 - x₀) ^ 2 := by ring
    rw [hcomb, hinner_diff]
    have hcoef0 : lam 0 ^ 2 - 2 * lam 0 + lam 0 * γ 0 * hbeta / 2 +
        algTheta γ lam mu hbeta 0 / 2 - 2 * mu 0 + mu 0 * γ 0 * hbeta / 2 = 0 := by
      simp only [algTheta_def]; ring
    linear_combination metricNorm M (p0 - x₀) ^ 2 * hcoef0
  | succ k =>
    let L := lam (k + 1)
    let U := mu (k + 1)
    let G := γ (k + 1)
    let α := algAlpha lam mu (k + 1)
    let bα := algBalpha γ lam mu (k + 1)
    let θ := algTheta γ lam mu hbeta (k + 1)
    let hθ' := algHtheta γ lam mu hbeta (k + 1)
    let bθ := algBtheta lam mu (k + 1)
    let tθ := algTtheta γ lam mu hbeta (k + 1)
    let p := algP hM A C x₀ γ lam mu hbeta u v (k + 1)
    let z := algZ hM A C x₀ γ lam mu hbeta u v (k + 1)
    let y := algY hM A C x₀ γ lam mu hbeta u v (k + 1)
    let x := algX hM A C x₀ γ lam mu hbeta u v (k + 1)
    let pp := algP hM A C x₀ γ lam mu hbeta u v k
    let zp := algZ hM A C x₀ γ lam mu hbeta u v k
    let yp := algY hM A C x₀ γ lam mu hbeta u v k
    let w := (1 / γ k) • (zp - pp)
    have hbw : bα • (zp - pp) = (G * α) • w := by
      dsimp only [w]; rw [smul_smul]; congr 1
      simp only [bα, α, G, algBalpha_def, algAlpha_def, prevReal_succ, div_eq_mul_inv, mul_inv_rev]
      ring
    have hx_next : algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1) =
        x + L • (p - z) + (L * G * α) • w := by
      rw [algX_succ, algZPrev_succ, algPPrev_succ, show bα * L = L * bα by ring, ← smul_smul,
        hbw, smul_smul, ← mul_assoc]
    have hu_eq : u (k + 1) = y - (1 - α) • x - α • yp := by
      have hy := algY_eq hM A C x₀ γ lam mu hbeta u v (k + 1)
      rw [algYPrev_succ] at hy
      change y = x + α • (yp - x) + u (k + 1) at hy
      rw [hy]; module
    have hv_eq : v (k + 1) =
        z - (1 - α) • x - α • pp - (G * α) • w - (bθ * G * hbeta / hθ') • u (k + 1) := by
      have hz := algZ_eq hM A C x₀ γ lam mu hbeta u v (k + 1)
      rw [algZPrev_succ, algPPrev_succ] at hz
      change z = x + α • (pp - x) + bα • (zp - pp) +
        (bθ * G * hbeta / hθ') • u (k + 1) + v (k + 1) at hz
      rw [hz, hbw]; module
    have hell_vec_eq : algEllVec hM A C x₀ γ lam mu hbeta u v (k + 1) =
        p - (2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
          ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp := by
      rw [lemma_ell_n_eq_ii hM A C x₀ γ lam mu hbeta u v hsum hθ hhθ,
        algPPrev_succ, algZPrev_succ, algYPrev_succ]
      change p - (2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
          (algPtheta γ lam mu hbeta (k + 1) / θ) • pp + (2 * bθ * bα / θ) • zp -
          (tθ * α / θ) • yp = _
      rw [show algPtheta γ lam mu hbeta (k + 1) = (2 - G * hbeta) * U + 2 * bα * bθ from
        algPtheta_def ..,
        show p - (2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
            (((2 - G * hbeta) * U + 2 * bα * bθ) / θ) • pp + (2 * bθ * bα / θ) • zp -
            (tθ * α / θ) • yp =
          p - (2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
            ((2 - G * hbeta) * U / θ) • pp + (2 * bθ / θ) • (bα • (zp - pp)) -
            (tθ * α / θ) • yp by module,
        hbw, smul_smul, show (2 * bθ / θ) * (G * α) = 2 * bθ * G * α / θ by ring]
    have hxs_elim :
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1) - xs) ^ 2 -
            metricNorm M (x - xs) ^ 2 + 2 * G * L * ⟪(1 / G) • (z - p), M (p - xs)⟫_ℝ -
            2 * L * G * α * ⟪w, M (pp - xs)⟫_ℝ =
          metricNorm M (L • (p - z) + (L * G * α) • w) ^ 2 +
            2 * ⟪x - p, M (L • (p - z) + (L * G * α) • w)⟫_ℝ -
            2 * L * G * α * ⟪w, M (pp - p)⟫_ℝ := by
      have hG : G ≠ 0 := hγ
      have h1 : 2 * G * L * ⟪(1 / G) • (z - p), M (p - xs)⟫_ℝ =
          2 * L * ⟪z - p, M (p - xs)⟫_ℝ := by
        rw [real_inner_smul_left (z - p) (M (p - xs)) (1 / G),
          show 2 * G * L * ((1 / G) * ⟪z - p, M (p - xs)⟫_ℝ) =
            2 * L * (G * (1 / G)) * ⟪z - p, M (p - xs)⟫_ℝ by ring,
          mul_one_div_cancel hG, mul_one]
      have hsm : ⟪L • (z - p) - (L * G * α) • w, M (p - xs)⟫_ℝ =
          L * ⟪z - p, M (p - xs)⟫_ℝ - (L * G * α) * ⟪w, M (p - xs)⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left (z - p) (M (p - xs)) L,
          real_inner_smul_left w (M (p - xs)) (L * G * α)]
      have h2 : 2 * L * ⟪z - p, M (p - xs)⟫_ℝ - 2 * L * G * α * ⟪w, M (pp - xs)⟫_ℝ =
          2 * ⟪x - algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1), M (p - xs)⟫_ℝ -
            2 * L * G * α * ⟪w, M (pp - p)⟫_ℝ := by
        rw [hx_next, show x - (x + L • (p - z) + (L * G * α) • w) =
            L • (z - p) - (L * G * α) • w by module,
          hsm, show pp - xs = (pp - p) + (p - xs) by abel, map_add, inner_add_right]; ring
      have h3 := metricNorm_sub_sq_add_two_inner hM x
        (algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1)) p xs
      have h4 : metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1) - p) ^ 2 -
          metricNorm M (x - p) ^ 2 =
          metricNorm M (L • (p - z) + (L * G * α) • w) ^ 2 +
            2 * ⟪x - p, M (L • (p - z) + (L * G * α) • w)⟫_ℝ := by
        rw [hx_next, show x + L • (p - z) + (L * G * α) • w - p =
            (x - p) + (L • (p - z) + (L * G * α) • w) by abel, metricNorm_add_sq hM]; ring
      linear_combination h1 + h2 + h3 + h4
    rw [algLyap_succ, algLyap_succ, algEllPrev_succ]
    have hlhs_simp :
        metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1) - xs) ^ 2 +
            2 * lam (k + 1 + 1) * γ (k + 1 + 1) * algAlpha lam mu (k + 1 + 1) *
              algPhi hM A C x₀ γ lam mu hbeta u v xs (k + 1) +
            algEll hM A C x₀ γ lam mu hbeta u v (k + 1) +
            2 * γ (k + 1) * (lam (k + 1) - algBalpha γ lam mu (k + 1 + 1) * lam (k + 1 + 1)) *
              algPhi hM A C x₀ γ lam mu hbeta u v xs (k + 1) +
            algEll hM A C x₀ γ lam mu hbeta u v k -
          (metricNorm M (x - xs) ^ 2 +
              2 * L * G * α * algPhi hM A C x₀ γ lam mu hbeta u v xs k +
              algEll hM A C x₀ γ lam mu hbeta u v k +
              (L + U) * ((tθ / hθ') * metricNorm M (u (k + 1)) ^ 2 +
                (hθ' / θ) * metricNorm M (v (k + 1)) ^ 2)) =
          (metricNorm M (algX hM A C x₀ γ lam mu hbeta u v (k + 1 + 1) - xs) ^ 2 -
              metricNorm M (x - xs) ^ 2 +
              2 * G * L * ⟪(1 / G) • (z - p), M (p - xs)⟫_ℝ -
              2 * L * G * α * ⟪w, M (pp - xs)⟫_ℝ) +
            2 * G * L * (hbeta / 4 * metricNorm M (y - p) ^ 2) -
            2 * L * G * α * (hbeta / 4 * metricNorm M (yp - pp) ^ 2) +
            algEll hM A C x₀ γ lam mu hbeta u v (k + 1) -
            (L + U) * ((tθ / hθ') * metricNorm M (u (k + 1)) ^ 2 +
              (hθ' / θ) * metricNorm M (v (k + 1)) ^ 2) := by
      have hphi_n := hphi_comb (algPhi hM A C x₀ γ lam mu hbeta u v xs (k + 1))
      have hfn : algPhi hM A C x₀ γ lam mu hbeta u v xs (k + 1) =
          ⟪(1 / G) • (z - p), M (p - xs)⟫_ℝ + hbeta / 4 * metricNorm M (y - p) ^ 2 :=
        algPhi_def ..
      have hfk : algPhi hM A C x₀ γ lam mu hbeta u v xs k =
          ⟪w, M (pp - xs)⟫_ℝ + hbeta / 4 * metricNorm M (yp - pp) ^ 2 :=
        algPhi_def ..
      linear_combination hphi_n + 2 * G * L * hfn - 2 * L * G * α * hfk
    rw [← sub_eq_zero, hlhs_simp, hxs_elim]
    have hell_rw : algEll hM A C x₀ γ lam mu hbeta u v (k + 1) =
        (θ / 2) * metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v (k + 1)) ^ 2 +
          2 * ⟪U • (z - p) - (G * U) • w, M (p - pp)⟫_ℝ +
          (U * G * hbeta / 2) * metricNorm M (p - y - (pp - yp)) ^ 2 := by
      rw [algEll_def, algPPrev_succ, algZPrev_succ, algYPrev_succ, prevReal_succ]
      have hG : G ≠ 0 := hγ
      have hsub1 : ⟪U • (z - p) - (G * U) • w, M (p - pp)⟫_ℝ =
          U * ⟪z - p, M (p - pp)⟫_ℝ - (G * U) * ⟪w, M (p - pp)⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left (z - p) (M (p - pp)) U,
          real_inner_smul_left w (M (p - pp)) (G * U)]
      have hsub2 : ⟪(1 / G) • (z - p) - w, M (p - pp)⟫_ℝ =
          (1 / G) * ⟪z - p, M (p - pp)⟫_ℝ - ⟪w, M (p - pp)⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left (z - p) (M (p - pp)) (1 / G)]
      change (θ / 2) * metricNorm M (algEllVec hM A C x₀ γ lam mu hbeta u v (k + 1)) ^ 2 +
          2 * U * G * ⟪(1 / G) • (z - p) - w, M (p - pp)⟫_ℝ +
          (U * G * hbeta / 2) * metricNorm M (p - y - (pp - yp)) ^ 2 = _
      rw [hsub1, hsub2,
        show 2 * U * G * ((1 / G) * ⟪z - p, M (p - pp)⟫_ℝ - ⟪w, M (p - pp)⟫_ℝ) =
          2 * (U * (G * (1 / G)) * ⟪z - p, M (p - pp)⟫_ℝ - G * U * ⟪w, M (p - pp)⟫_ℝ) by ring,
        mul_one_div_cancel hG, mul_one]
    rw [hell_rw, hell_vec_eq, hv_eq, hu_eq]
    have hstep := quad_step_eq_zero hM (L := L) (U := U) (G := G) (hbeta := hbeta) (α := α)
      (θ := θ) (hθ' := hθ') (bθ := bθ) (tθ := tθ) hsum hθ hhθ rfl rfl rfl rfl rfl p z y x pp w yp
    dsimp only at hstep
    rw [← hstep]
    simp only [metricNorm_sq hM]
    have hterm1 : L • (p - z) + (L * G * α) • w = L • p + ((-L) • z + (L * G * α) • w) := by module
    have hterm2 : x - p = (-1 : ℝ) • p + x := by module
    have hterm3 :
        2 * ⟪U • (z - p) - (G * U) • w, M (p - pp)⟫_ℝ - 2 * L * G * α * ⟪w, M (pp - p)⟫_ℝ =
          2 * ⟪(-U) • p + (U • z + (-G * U + L * G * α) • w), M ((1 : ℝ) • p + (-pp))⟫_ℝ := by
      rw [show pp - p = -(p - pp) by abel, map_neg, inner_neg_right,
        show (-U) • p + (U • z + (-G * U + L * G * α) • w) =
          (U • (z - p) - (G * U) • w) + (L * G * α) • w by module,
        show (1 : ℝ) • p + (-pp) = p - pp by module, inner_add_left]
      have hlin : L * G * α * ⟪w, M (p - pp)⟫_ℝ = ⟪(L * G * α) • w, M (p - pp)⟫_ℝ :=
        (real_inner_smul_left w (M (p - pp)) (L * G * α)).symm
      linear_combination 2 * hlin
    have hterm5 : p - (2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
          ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp =
        (1 : ℝ) • p + (-(2 * bθ / θ) • z + (tθ / θ) • y - (2 * L / θ) • x -
          ((2 - G * hbeta) * U / θ) • pp + (2 * bθ * G * α / θ) • w - (tθ * α / θ) • yp) := by
      module
    have hterm6 : p - y - (pp - yp) = (1 : ℝ) • p + (-y - pp + yp) := by module
    have hterm7 : y - p = (-1 : ℝ) • p + y := by module
    rw [hterm1, hterm2, hterm5, hterm6, hterm7]
    linear_combination hterm3

end LyapunovIdentity

end Papers.arxiv_2208_05498

