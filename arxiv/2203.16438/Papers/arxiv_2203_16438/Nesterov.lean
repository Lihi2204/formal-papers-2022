module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy, "Accelerated Performance and Accelerated Learning with
Discrete-Time High-Order Tuners", arXiv:2203.16438, https://arxiv.org/abs/2203.16438. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_16438.Formulation

/-!
# Accelerated Learning with Nesterov's Acceleration

This module formalizes Section 4 (*Main Result 2: Accelerated Learning with Nesterov's
Acceleration*) of Yingnan Cui and Anuradha M. Annaswamy, "Accelerated Performance and Accelerated
Learning with Discrete-Time High-Order Tuners" (`arXiv:2203.16438`), proved under standard Lean
axioms. It covers the classical Nesterov-type high-order tuner update, the stability-preserving
two-state Nesterov acceleration (NA) high-order tuner, its Lyapunov function, the one-step and
sliding-window Lyapunov inequalities, the step-size threshold discrepancy in `Eq. (26)` and
`Theorem 4.1` (`main.tex:380-406`), and exponential parameter convergence under persistent
excitation.

## Main declarations

- **Algorithms and Lyapunov function**: `Papers.arxiv_2203_16438.nesterovClassicalStep`,
  `Papers.arxiv_2203_16438.nesterovClassicalStep_def`,
  `Papers.arxiv_2203_16438.nesterovClassicalStep_apply`,
  `Papers.arxiv_2203_16438.nesterovBarTheta`, `Papers.arxiv_2203_16438.nesterovBarTheta_def`,
  `Papers.arxiv_2203_16438.nesterovBarTheta_apply`, `Papers.arxiv_2203_16438.nesterovStep`,
  `Papers.arxiv_2203_16438.nesterovStep_def`, `Papers.arxiv_2203_16438.nesterovStep_fst`,
  `Papers.arxiv_2203_16438.nesterovStep_snd`, `Papers.arxiv_2203_16438.nesterovTrajectory`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_zero`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_succ`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_fst_succ`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_snd_succ`, `Papers.arxiv_2203_16438.naLyapunov`,
  `Papers.arxiv_2203_16438.naLyapunov_def`, `Papers.arxiv_2203_16438.naLyapunov_apply`,
  `Papers.arxiv_2203_16438.naLyapunov_nonneg`.
- **Rate constants and step-size threshold**: `Papers.arxiv_2203_16438.naC3`,
  `Papers.arxiv_2203_16438.naC3_def`, `Papers.arxiv_2203_16438.naC4`,
  `Papers.arxiv_2203_16438.naC4_def`, `Papers.arxiv_2203_16438.naEps2`,
  `Papers.arxiv_2203_16438.naEps2_def`, `Papers.arxiv_2203_16438.naEps2_apply`,
  `Papers.arxiv_2203_16438.naEps2_pos`, `Papers.arxiv_2203_16438.naXi`,
  `Papers.arxiv_2203_16438.naXi_def`, `Papers.arxiv_2203_16438.naXi_apply`,
  `Papers.arxiv_2203_16438.naXi_pos_iff`, `Papers.arxiv_2203_16438.naXi_pos`,
  `Papers.arxiv_2203_16438.errata_naXi_neg_counterexample`,
  `Papers.arxiv_2203_16438.errata_naXi_denom_discrepancy`,
  `Papers.arxiv_2203_16438.naMu1`, `Papers.arxiv_2203_16438.naMu1_def`,
  `Papers.arxiv_2203_16438.naMu1_apply`, `Papers.arxiv_2203_16438.naMu2`,
  `Papers.arxiv_2203_16438.naMu2_def`, `Papers.arxiv_2203_16438.naMu2_apply`,
  `Papers.arxiv_2203_16438.naMu3`, `Papers.arxiv_2203_16438.naMu3_def`,
  `Papers.arxiv_2203_16438.naMu3_apply`, `Papers.arxiv_2203_16438.naMu4`,
  `Papers.arxiv_2203_16438.naMu4_def`, `Papers.arxiv_2203_16438.naMu4_apply`,
  `Papers.arxiv_2203_16438.naMu`, `Papers.arxiv_2203_16438.naMu_def`,
  `Papers.arxiv_2203_16438.naMu_apply`, `Papers.arxiv_2203_16438.naMu_pos`.
- **Lyapunov descent, window sums, and Theorem 4.1 (labeled Theorem 2)**:
  `Papers.arxiv_2203_16438.nesterovStep_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_lyapunov_antitone`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_lyapunov_memℓp_infty`,
  `Papers.arxiv_2203_16438.naW1`, `Papers.arxiv_2203_16438.naW1_def`,
  `Papers.arxiv_2203_16438.naW1_apply`, `Papers.arxiv_2203_16438.naW2`,
  `Papers.arxiv_2203_16438.naW2_def`, `Papers.arxiv_2203_16438.naW2_apply`,
  `Papers.arxiv_2203_16438.naW3`, `Papers.arxiv_2203_16438.naW3_def`,
  `Papers.arxiv_2203_16438.naW3_apply`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_window_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_window_contraction`,
  `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence`,
  `Papers.arxiv_2203_16438.nesterov_paramError_exp_bound`.

## Source correspondence

Anchored to `main.tex`:

- `Eq. (22)` (`main.tex:350-353`): `Papers.arxiv_2203_16438.nesterovClassicalStep`.
- `Eq. (23)` (`main.tex:355-362`): `Papers.arxiv_2203_16438.nesterovBarTheta`,
  `Papers.arxiv_2203_16438.nesterovStep`, `Papers.arxiv_2203_16438.nesterovTrajectory`.
- `Eq. (12)` (`main.tex:185-188`): `Papers.arxiv_2203_16438.naLyapunov`.
- `Eqs. (24)–(27)` (`main.tex:365-399`):
  `Papers.arxiv_2203_16438.naC3`, `Papers.arxiv_2203_16438.naC4`,
  `Papers.arxiv_2203_16438.naEps2`, `Papers.arxiv_2203_16438.naXi`,
  `Papers.arxiv_2203_16438.naMu1`, `Papers.arxiv_2203_16438.naMu2`,
  `Papers.arxiv_2203_16438.naMu3`, `Papers.arxiv_2203_16438.naMu4`, and
  `Papers.arxiv_2203_16438.naMu`.
- `Eq. (28)` and `Eq. (29)`–`Eq. (34)` (`main.tex:492-617`):
  `Papers.arxiv_2203_16438.naW1`, `Papers.arxiv_2203_16438.naW2`,
  `Papers.arxiv_2203_16438.naW3`, and
  `Papers.arxiv_2203_16438.nesterovTrajectory_window_lyapunov_sub_le`.
- `Theorem 4.1` (`main.tex:402-406`):
  `Papers.arxiv_2203_16438.nesterovTrajectory_lyapunov_antitone`,
  `Papers.arxiv_2203_16438.nesterovTrajectory_window_contraction`,
  `Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence`, and
  `Papers.arxiv_2203_16438.nesterov_paramError_exp_bound`.

## Formalization Notes

1. In `Eq. (26)` (`main.tex:380-383`), the printed upper bound on `\zeta` is
   `0 < \zeta < \frac{1 - \gamma\beta}{\gamma(1 + \beta - \gamma\beta)}`. However, multiplying the
   numerator of `\xi` by `1 - \gamma\beta > 0` yields
   `\Delta T(1 - \gamma\beta) - \zeta\gamma(\Delta T(1 + \beta - \gamma\beta) + \beta)`, whose
   denominator has an extra `+\beta` term arising from `(1 + \Delta T)` in the `W_3` bound
   (`main.tex:579`). `Papers.arxiv_2203_16438.errata_naXi_neg_counterexample` proves that at
   `\Delta T = 1`, `\beta = 1 / 2`, `\gamma = 1 / 16`, `\zeta = 9`, all Theorem 4.1 step-size
   hypotheses and the literal `Eq. (26)` inequality hold while `naXi 1 (1 / 2) (1 / 16) 9 < 0`.
   `Papers.arxiv_2203_16438.naXi_pos_iff` establishes the sharp threshold
   `\zeta < \frac{\Delta T(1 - \gamma\beta)}{\gamma(\Delta T(1 + \beta - \gamma\beta) + \beta)}`.
2. In the display defining `\xi` above `Theorem 4.1` (`main.tex:398`), the denominator is printed
   with an extra factor of `\zeta` on the last term
   (`+ \zeta\gamma\beta\frac{1 + \Delta T}{1 - \gamma\beta}`), whereas the derivation in the proof
   of `Theorem 4.1` (`main.tex:604`) yields `+ \gamma\beta\frac{1 + \Delta T}{1 - \gamma\beta}`
   without `\zeta`. `Papers.arxiv_2203_16438.naXi` uses the derived denominator so the Case 2(b)
   lower bound `W_1 \geq \xi \|\theta_{k-\Delta T} - \vartheta_{k-\Delta T}\|` holds for all
   `0 < \zeta` below the sharp threshold, while
   `Papers.arxiv_2203_16438.errata_naXi_denom_discrepancy` exhibits the discrepancy for
   `0 < \zeta < 1`.
3. `Theorem 4.1` (`main.tex:370, 402-406`) writes `\epsilon_2 = \epsilon / \max_k \{ \sqrt{N_k} \}`,
   implicitly assuming bounded regressors (`\phi \in \ell^\infty`, matching BIBO stability in
   Section 2, `main.tex:116`). The formalization states `Memℓp φ ∞` explicitly and uses `sSup`
   (`Optimization.supSqrtNormalizingSignal`) in place of `max_k`.
-/

public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2203_16438

/-! ### 1. Nesterov high-order tuner algorithms and Lyapunov function -/

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical Nesterov-accelerated second-order parameter update
`θ_{k+1} = θ_k - (γBar / N_k) • ∇L_k(θ_k + βBar • (θ_k - θ_{k-1})) + βBar • (θ_k - θ_{k-1})`. -/
@[nolint defsWithUnderscore]
noncomputable def nesterovClassicalStep (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) : E :=
  θCurr - (γBar / Optimization.normalizingSignal φ k) •
    sqLossGrad φ θstar k (θCurr + βBar • (θCurr - θPrev)) + βBar • (θCurr - θPrev)

/-- Definitional equality for `Papers.arxiv_2203_16438.nesterovClassicalStep`. -/
theorem nesterovClassicalStep_def (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) :
    nesterovClassicalStep φ θstar γBar βBar k θCurr θPrev =
      θCurr - (γBar / Optimization.normalizingSignal φ k) •
        sqLossGrad φ θstar k (θCurr + βBar • (θCurr - θPrev)) +
        βBar • (θCurr - θPrev) := by rfl

@[simp, grind =]
theorem nesterovClassicalStep_apply (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) :
    nesterovClassicalStep φ θstar γBar βBar k θCurr θPrev =
      θCurr - (γBar / Optimization.normalizingSignal φ k) •
        sqLossGrad φ θstar k (θCurr + βBar • (θCurr - θPrev)) +
        βBar • (θCurr - θPrev) := by rfl

/-- Intermediate gradient-corrected state
`θBar_k = θ_k - (γ * β / N_k) • ∇L_k(θ_k)` in the stability-preserving Nesterov tuner. -/
@[nolint defsWithUnderscore]
noncomputable def nesterovBarTheta (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (θ : E) : E :=
  θ - (γ * β / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ

/-- Definitional equality for `Papers.arxiv_2203_16438.nesterovBarTheta`. -/
theorem nesterovBarTheta_def (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (θ : E) :
    nesterovBarTheta φ θstar β γ k θ =
      θ - (γ * β / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ := by rfl

@[simp, grind =]
theorem nesterovBarTheta_apply (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (θ : E) :
    nesterovBarTheta φ θstar β γ k θ =
      θ - (γ * β / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ := by rfl

/-- One step `(ϑ_k, θ_k) ↦ (ϑ_{k+1}, θ_{k+1})` of the stability-preserving Nesterov acceleration
(NA) high-order tuner. -/
@[nolint defsWithUnderscore]
noncomputable def nesterovStep (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) : E × E :=
  let θBar := nesterovBarTheta φ θstar β γ k p.2
  let θNext := θBar - β • (θBar - p.1)
  let ϑNext := p.1 - (γ / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θNext
  (ϑNext, θNext)

/-- Definitional equality for `Papers.arxiv_2203_16438.nesterovStep`. -/
theorem nesterovStep_def (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    nesterovStep φ θstar β γ k p =
      (p.1 - (γ / Optimization.normalizingSignal φ k) •
        sqLossGrad φ θstar k
          (nesterovBarTheta φ θstar β γ k p.2 - β • (nesterovBarTheta φ θstar β γ k p.2 - p.1)),
       nesterovBarTheta φ θstar β γ k p.2 - β • (nesterovBarTheta φ θstar β γ k p.2 - p.1)) := by
  rfl

@[simp, grind =]
theorem nesterovStep_fst (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    (nesterovStep φ θstar β γ k p).1 =
      p.1 - (γ / Optimization.normalizingSignal φ k) •
        sqLossGrad φ θstar k
          (nesterovBarTheta φ θstar β γ k p.2 -
            β • (nesterovBarTheta φ θstar β γ k p.2 - p.1)) := by rfl

@[simp, grind =]
theorem nesterovStep_snd (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    (nesterovStep φ θstar β γ k p).2 =
      nesterovBarTheta φ θstar β γ k p.2 - β • (nesterovBarTheta φ θstar β γ k p.2 - p.1) := by rfl

/-- State trajectory `k ↦ (ϑ_k, θ_k)` generated by iterating
`Papers.arxiv_2203_16438.nesterovStep` from initial state `(ϑ₀, θ₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def nesterovTrajectory (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) : ℕ → E × E
  | 0 => (ϑ₀, θ₀)
  | k + 1 => nesterovStep φ θstar β γ k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k)

@[simp, grind =]
theorem nesterovTrajectory_zero (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) :
    nesterovTrajectory φ θstar β γ ϑ₀ θ₀ 0 = (ϑ₀, θ₀) := by rfl

@[simp, grind =]
theorem nesterovTrajectory_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    nesterovTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1) =
      nesterovStep φ θstar β γ k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k) := by rfl

@[grind =]
theorem nesterovTrajectory_fst_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).1 =
      (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1 -
        (γ / Optimization.normalizingSignal φ k) •
          sqLossGrad φ θstar k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).2 := by rfl

@[grind =]
theorem nesterovTrajectory_snd_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).2 =
      nesterovBarTheta φ θstar β γ k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
        β • (nesterovBarTheta φ θstar β γ k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
          (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1) := by rfl

/-- Composite Lyapunov function `V(ϑ, θ) = (1 / γ) * ‖ϑ - θ^*‖^2 + (1 / γ) * ‖θ - ϑ‖^2` used for
high-order tuner stability and exponential convergence analysis. -/
@[nolint defsWithUnderscore] noncomputable def naLyapunov (θstar : E) (γ : ℝ) (p : E × E) : ℝ :=
  (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_2203_16438.naLyapunov`. -/
theorem naLyapunov_def (θstar : E) (γ : ℝ) (p : E × E) :
    naLyapunov θstar γ p = (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2 := by rfl

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem naLyapunov_apply (θstar : E) (γ : ℝ) (p : E × E) :
    naLyapunov θstar γ p = (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2 := by rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `Papers.arxiv_2203_16438.naLyapunov` when `0 < γ`. -/
theorem naLyapunov_nonneg (θstar : E) {γ : ℝ} (hγ : 0 < γ) (p : E × E) :
    0 ≤ naLyapunov θstar γ p := by
  rw [naLyapunov_apply]
  positivity

end Algorithms

/-! ### 2. Rate constants, contraction parameters, and step-size erratum -/

section Parameters

/-- Lyapunov dissipation constant `c_3 = 7 / 4` in the Nesterov acceleration analysis. -/
@[nolint defsWithUnderscore] noncomputable def naC3 : ℝ :=
  7 / 4

/-- Definitional equality for `Papers.arxiv_2203_16438.naC3`. -/
theorem naC3_def : naC3 = 7 / 4 := by rfl

/-- Lyapunov dissipation constant `c_4 = 9 / 16` in the Nesterov acceleration analysis. -/
@[nolint defsWithUnderscore] noncomputable def naC4 : ℝ :=
  9 / 16

/-- Definitional equality for `Papers.arxiv_2203_16438.naC4`. -/
theorem naC4_def : naC4 = 9 / 16 := by rfl

/-- Normalized persistent-excitation level `ε₂ = ε / sup_k √(N_k)` for the Nesterov tuner. -/
@[nolint defsWithUnderscore]
noncomputable def naEps2 {E : Type*} [NormedAddCommGroup E] (φ : ℕ → E) (ε : ℝ) : ℝ :=
  ε / Optimization.supSqrtNormalizingSignal φ

/-- Definitional equality for `Papers.arxiv_2203_16438.naEps2`. -/
theorem naEps2_def {E : Type*} [NormedAddCommGroup E] (φ : ℕ → E) (ε : ℝ) :
    naEps2 φ ε = ε / Optimization.supSqrtNormalizingSignal φ := by rfl

@[simp, grind =]
theorem naEps2_apply {E : Type*} [NormedAddCommGroup E] (φ : ℕ → E) (ε : ℝ) :
    naEps2 φ ε = ε / Optimization.supSqrtNormalizingSignal φ := by rfl

/-- Positivity of `Papers.arxiv_2203_16438.naEps2` when `φ ∈ ℓ^∞` and `0 < ε`. -/
theorem naEps2_pos {E : Type*} [NormedAddCommGroup E] {φ : ℕ → E} (hφ : Memℓp φ ∞) {ε : ℝ}
    (hε : 0 < ε) : 0 < naEps2 φ ε :=
  div_pos hε (Optimization.supSqrtNormalizingSignal_pos hφ)

/-- Window lower-bound factor `ξ` relating `W₁` to `‖θ_{k-ΔT} - ϑ_{k-ΔT}‖` in Case 2(b) of the
Nesterov convergence proof (with the derived denominator from the proof of Theorem 2). -/
@[nolint defsWithUnderscore] noncomputable def naXi (ΔT : ℕ) (β γ ζ : ℝ) : ℝ :=
  ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) /
    (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) + γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β)))

/-- Definitional equality for `Papers.arxiv_2203_16438.naXi`. -/
theorem naXi_def (ΔT : ℕ) (β γ ζ : ℝ) :
    naXi ΔT β γ ζ =
      ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) /
        (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) + γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β))) := by
  rfl

@[simp, grind =]
theorem naXi_apply (ΔT : ℕ) (β γ ζ : ℝ) :
    naXi ΔT β γ ζ =
      ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) /
        (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) + γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β))) := by
  rfl

private lemma step_size_aux {β γ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ)
    (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2)) :
    γ < 1 / 8 ∧ 0 < 1 - γ * β ∧ 0 < 1 + β - γ * β := by
  have hβ_prod : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (1 - β)]
  have hdenom : (8 : ℝ) < 8 + β ^ 2 := by nlinarith [sq_pos_of_pos hβ₀]
  have hγ_lt : γ < 1 / 8 := by
    calc γ ≤ β * (2 - β) / (8 + β ^ 2) := hγ_le
      _ ≤ 1 / (8 + β ^ 2) := div_le_div_of_nonneg_right hβ_prod (by positivity)
      _ < 1 / 8 := div_lt_div_of_pos_left zero_lt_one (by norm_num) hdenom
  have hγβ_lt : γ * β < 1 := by nlinarith
  exact ⟨hγ_lt, by linarith, by linarith⟩

/-- Sharp positivity equivalence for `Papers.arxiv_2203_16438.naXi`: under the step-size
hypotheses `0 < ΔT`, `0 < β < 1`, and `0 < γ ≤ β * (2 - β) / (8 + β ^ 2)`,
`0 < naXi ΔT β γ ζ` holds if and only if
`ζ < ΔT * (1 - γ * β) / (γ * (ΔT * (1 + β - γ * β) + β))`. -/
theorem naXi_pos_iff {ΔT : ℕ} (hΔT : 0 < ΔT) {β γ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2)) (ζ : ℝ) :
    0 < naXi ΔT β γ ζ ↔
      ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β)) := by
  obtain ⟨_, h1γβ, h1βγβ⟩ := step_size_aux hβ₀ hβ₁ hγ₀ hγ_le
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hden_pos :
      0 < 1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) + γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β)) := by
    have h1 : 0 < γ * (1 - β) * (ΔT : ℝ) := mul_pos (mul_pos hγ₀ (by linarith)) hΔT_pos
    have h2 : 0 < β * (ΔT : ℝ) := mul_pos hβ₀ hΔT_pos
    have h3 : 0 < γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β)) :=
      mul_pos (mul_pos hγ₀ hβ₀) (div_pos (by linarith) h1γβ)
    linarith
  have hfac_pos : 0 < γ * ((ΔT : ℝ) * (1 + β - γ * β) + β) :=
    mul_pos hγ₀ (by nlinarith)
  rw [naXi_apply, div_pos_iff_of_pos_right hden_pos, lt_div_iff₀ hfac_pos]
  have hnum_id :
      ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) * (1 - γ * β) =
        (ΔT : ℝ) * (1 - γ * β) - ζ * (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β)) := by
    field_simp [h1γβ.ne']
    ring
  constructor
  · intro hnum
    have hmul : 0 < ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) -
        ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) * (1 - γ * β) := mul_pos hnum h1γβ
    linarith
  · intro hζ_lt
    have hmul : 0 < ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) -
        ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) * (1 - γ * β) := by linarith
    exact pos_of_mul_pos_left hmul h1γβ.le

/-- Positivity of `Papers.arxiv_2203_16438.naXi` under the sharp upper bound on `ζ`. -/
theorem naXi_pos {ΔT : ℕ} (hΔT : 0 < ΔT) {β γ ζ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (hζ_lt : ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β))) :
    0 < naXi ΔT β γ ζ :=
  (naXi_pos_iff hΔT hβ₀ hβ₁ hγ₀ hγ_le ζ).mpr hζ_lt

/-- Counterexample to the literal printed step-size condition `Eq. (26)` (`main.tex:380-383`): at
`ΔT = 1`, `β = 1 / 2`, `γ = 1 / 16`, and `ζ = 9`, all Theorem 4.1 step-size bounds and the literal
printed inequality `0 < ζ < (1 - γ * β) / (γ * (1 + β - γ * β))` hold, yet `naXi` is strictly
negative (`naXi 1 (1 / 2) (1 / 16) 9 < 0`). -/
theorem errata_naXi_neg_counterexample :
    let ΔT : ℕ := 1;
    let β : ℝ := 1 / 2;
    let γ : ℝ := 1 / 16;
    let ζ : ℝ := 9;
    0 < ΔT ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ ≤ β * (2 - β) / (8 + β ^ 2) ∧
      0 < ζ ∧ ζ < (1 - γ * β) / (γ * (1 + β - γ * β)) ∧
      naXi ΔT β γ ζ < 0 := by
  intro ΔT β γ ζ
  dsimp only [ΔT, β, γ, ζ]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rw [naXi_apply]
  norm_num

/-- Discrepancy witness for the denominator of `ξ` above `Theorem 4.1` (`main.tex:398`): at
`ΔT = 1`, `β = 1 / 2`, `γ = 1 / 16`, `ζ = 1 / 2`, inserting the stray `ζ` factor into the
denominator of `ξ` produces a strictly larger value than the derived
`naXi 1 (1 / 2) (1 / 16) (1 / 2)`. -/
theorem errata_naXi_denom_discrepancy :
    let ΔT : ℕ := 1;
    let β : ℝ := 1 / 2;
    let γ : ℝ := 1 / 16;
    let ζ : ℝ := 1 / 2;
    let printedXi : ℝ :=
      ((ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)) /
        (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) + ζ * γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β)));
    naXi ΔT β γ ζ < printedXi := by
  intro ΔT β γ ζ printedXi
  dsimp only [printedXi, ΔT, β, γ, ζ]
  rw [naXi_apply]
  norm_num

/-- Contraction branch rate `μ₁ = c_3 * λ * γ * η^2 / ΔT` (Case 1a). -/
@[nolint defsWithUnderscore] noncomputable def naMu1 (ΔT : ℕ) (γ lam η : ℝ) : ℝ :=
  naC3 * lam * γ * η ^ 2 / (ΔT : ℝ)

/-- Definitional equality for `Papers.arxiv_2203_16438.naMu1`. -/
theorem naMu1_def (ΔT : ℕ) (γ lam η : ℝ) :
    naMu1 ΔT γ lam η = naC3 * lam * γ * η ^ 2 / (ΔT : ℝ) := by rfl

@[simp, grind =]
theorem naMu1_apply (ΔT : ℕ) (γ lam η : ℝ) :
    naMu1 ΔT γ lam η = naC3 * lam * γ * η ^ 2 / (ΔT : ℝ) := by rfl

/-- Contraction branch rate `μ₂ = c_4 * ΔT * (ε₂ - γ * η * (1 - β))^2 * λ * γ / (1 + γ * ΔT)^2`
(Case 1b). -/
@[nolint defsWithUnderscore] noncomputable def naMu2 (ΔT : ℕ) (β γ ε₂ lam η : ℝ) : ℝ :=
  naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2

/-- Definitional equality for `Papers.arxiv_2203_16438.naMu2`. -/
theorem naMu2_def (ΔT : ℕ) (β γ ε₂ lam η : ℝ) :
    naMu2 ΔT β γ ε₂ lam η =
      naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2 := by rfl

@[simp, grind =]
theorem naMu2_apply (ΔT : ℕ) (β γ ε₂ lam η : ℝ) :
    naMu2 ΔT β γ ε₂ lam η =
      naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2 := by rfl

/-- Contraction branch rate `μ₃ = c_4 * γ * ζ^2 * (1 - λ) / ΔT` (Case 2a). -/
@[nolint defsWithUnderscore] noncomputable def naMu3 (ΔT : ℕ) (γ lam ζ : ℝ) : ℝ :=
  naC4 * γ * ζ ^ 2 * (1 - lam) / (ΔT : ℝ)

/-- Definitional equality for `Papers.arxiv_2203_16438.naMu3`. -/
theorem naMu3_def (ΔT : ℕ) (γ lam ζ : ℝ) :
    naMu3 ΔT γ lam ζ = naC4 * γ * ζ ^ 2 * (1 - lam) / (ΔT : ℝ) := by rfl

@[simp, grind =]
theorem naMu3_apply (ΔT : ℕ) (γ lam ζ : ℝ) :
    naMu3 ΔT γ lam ζ = naC4 * γ * ζ ^ 2 * (1 - lam) / (ΔT : ℝ) := by rfl

/-- Contraction branch rate `μ₄ = c_3 * ξ^2 * (1 - λ) * γ / ΔT` (Case 2b). -/
@[nolint defsWithUnderscore] noncomputable def naMu4 (ΔT : ℕ) (β γ lam ζ : ℝ) : ℝ :=
  naC3 * naXi ΔT β γ ζ ^ 2 * (1 - lam) * γ / (ΔT : ℝ)

/-- Definitional equality for `Papers.arxiv_2203_16438.naMu4`. -/
theorem naMu4_def (ΔT : ℕ) (β γ lam ζ : ℝ) :
    naMu4 ΔT β γ lam ζ = naC3 * naXi ΔT β γ ζ ^ 2 * (1 - lam) * γ / (ΔT : ℝ) := by rfl

@[simp, grind =]
theorem naMu4_apply (ΔT : ℕ) (β γ lam ζ : ℝ) :
    naMu4 ΔT β γ lam ζ = naC3 * naXi ΔT β γ ζ ^ 2 * (1 - lam) * γ / (ΔT : ℝ) := by rfl

/-- Overall blockwise Lyapunov contraction rate `μ = min {μ₁, μ₂, μ₃, μ₄}` for the Nesterov
acceleration high-order tuner. -/
@[nolint defsWithUnderscore] noncomputable def naMu (ΔT : ℕ) (β γ ε₂ lam η ζ : ℝ) : ℝ :=
  min (naMu1 ΔT γ lam η) (min (naMu2 ΔT β γ ε₂ lam η)
    (min (naMu3 ΔT γ lam ζ) (naMu4 ΔT β γ lam ζ)))

/-- Definitional equality for `Papers.arxiv_2203_16438.naMu`. -/
theorem naMu_def (ΔT : ℕ) (β γ ε₂ lam η ζ : ℝ) :
    naMu ΔT β γ ε₂ lam η ζ =
      min (naMu1 ΔT γ lam η) (min (naMu2 ΔT β γ ε₂ lam η)
        (min (naMu3 ΔT γ lam ζ) (naMu4 ΔT β γ lam ζ))) := by rfl

@[simp, grind =]
theorem naMu_apply (ΔT : ℕ) (β γ ε₂ lam η ζ : ℝ) :
    naMu ΔT β γ ε₂ lam η ζ =
      min (naMu1 ΔT γ lam η) (min (naMu2 ΔT β γ ε₂ lam η)
        (min (naMu3 ΔT γ lam ζ) (naMu4 ΔT β γ lam ζ))) := by rfl

/-- Positivity of `Papers.arxiv_2203_16438.naMu` under the Theorem 2 parameter hypotheses. -/
theorem naMu_pos {ΔT : ℕ} (hΔT : 0 < ΔT) {β γ ε₂ lam η ζ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : η < ε₂ / (γ * (1 - β)))
    (hζ₀ : 0 < ζ)
    (hζ_lt : ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β))) :
    0 < naMu ΔT β γ ε₂ lam η ζ := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hc3 : 0 < naC3 := by rw [naC3_def]; norm_num
  have hc4 : 0 < naC4 := by rw [naC4_def]; norm_num
  have h1β : 0 < 1 - β := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hdiff_pos : 0 < ε₂ - γ * η * (1 - β) := by
    rw [lt_div_iff₀ (mul_pos hγ₀ h1β)] at hη_lt
    nlinarith
  have hxi_pos : 0 < naXi ΔT β γ ζ := naXi_pos hΔT hβ₀ hβ₁ hγ₀ hγ_le hζ_lt
  have hmu1 : 0 < naMu1 ΔT γ lam η := by
    rw [naMu1_apply]; positivity
  have hmu2 : 0 < naMu2 ΔT β γ ε₂ lam η := by
    rw [naMu2_apply]; positivity
  have hmu3 : 0 < naMu3 ΔT γ lam ζ := by
    rw [naMu3_apply]; positivity
  have hmu4 : 0 < naMu4 ΔT β γ lam ζ := by
    rw [naMu4_apply]; positivity
  rw [naMu_apply]
  exact lt_min hmu1 (lt_min hmu2 (lt_min hmu3 hmu4))

end Parameters

/-! ### 3. One-step Lyapunov dissipation and monotonicity -/

section OneStepLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nesterov_scalar_poly_bound {β γ s x y e₀ e₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ_lt : γ < 1 / 8) (hs₀ : 0 ≤ s)
    (he₁ : e₁ = (1 - β) * x + y)
    (he₀ : (1 + s) * e₀ = (1 + s) * e₁ + (1 + s) * β * x + γ * β * s * e₀) :
    -(1 + s) * (25 / 4 + β ^ 2) * x ^ 2 +
      (2 * γ * s * e₁ ^ 2 - 2 * (1 + s) * e₁ * y + 2 * (1 + s) * (1 - β) * e₁ * x -
        2 * (1 + s) * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) +
      (9 / 16 : ℝ) * (1 + s) * y ^ 2 ≤ 0 := by
  set N : ℝ := 1 + s
  have hN_pos : 0 < N := by linarith
  have hγs_le : 8 * (γ * s) ≤ N := by nlinarith
  have hβ_sq_le : β ^ 2 ≤ β := by nlinarith
  have hquad_x : (-(33 / 2 : ℝ) * β + (33 / 4 : ℝ) * β ^ 2) * N + γ * s * β ^ 2 ≤ 0 := by
    have h1 : (-(33 / 2 : ℝ) * β + (33 / 4 : ℝ) * β ^ 2) * N ≤ -(33 / 4 : ℝ) * β * N := by nlinarith
    have h2 : γ * s * β ^ 2 ≤ N * β := by nlinarith [sq_nonneg β]
    have h3 : 0 ≤ (29 / 4 : ℝ) * β * N := by positivity
    linarith [show -(33 / 4 : ℝ) * β * N + N * β = -(29 / 4 : ℝ) * β * N by ring]
  have he₀_sub : N * β * e₀ = N * β * e₁ + N * β ^ 2 * x + γ * β ^ 2 * s * e₀ := by
    calc N * β * e₀ = β * (N * e₀) := by ring
      _ = β * (N * e₁ + N * β * x + γ * β * s * e₀) := by rw [he₀]
      _ = N * β * e₁ + N * β ^ 2 * x + γ * β ^ 2 * s * e₀ := by ring
  have hpoly :
      -N * (25 / 4 + β ^ 2) * x ^ 2 +
        (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
          2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) +
        (9 / 16 : ℝ) * N * y ^ 2 =
      -N * (e₁ - 2 * (1 - (3 / 2) * β) * x) ^ 2 -
        (1 / 4 : ℝ) * (N - 8 * (γ * s)) * e₁ ^ 2 -
        (3 / 4 : ℝ) * N * (2 * (1 - β) * x + (1 / 2 : ℝ) * y) ^ 2 -
        γ * s * β ^ 2 * (e₀ + x) ^ 2 +
        ((-(33 / 2 : ℝ) * β + (33 / 4 : ℝ) * β ^ 2) * N + γ * s * β ^ 2) * x ^ 2 := by
    rw [he₁] at he₀_sub
    rw [he₁]
    linear_combination -2 * x * he₀_sub
  have ht1 : 0 ≤ N * (e₁ - 2 * (1 - (3 / 2) * β) * x) ^ 2 := by positivity
  have ht2 : 0 ≤ (1 / 4 : ℝ) * (N - 8 * (γ * s)) * e₁ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg e₁)
  have ht3 : 0 ≤ (3 / 4 : ℝ) * N * (2 * (1 - β) * x + (1 / 2 : ℝ) * y) ^ 2 := by positivity
  have ht4 : 0 ≤ γ * s * β ^ 2 * (e₀ + x) ^ 2 := by positivity
  have ht5 : ((-(33 / 2 : ℝ) * β + (33 / 4 : ℝ) * β ^ 2) * N + γ * s * β ^ 2) * x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hquad_x (sq_nonneg x)
  linarith

/-- One-step Lyapunov dissipation inequality for the Nesterov acceleration high-order tuner:
for `0 < β < 1` and `0 < γ ≤ β * (2 - β) / (8 + β ^ 2)`,
`V(ϑ_{k+1}, θ_{k+1}) - V(ϑ_k, θ_k) ≤ -c_3 * ‖θBar_k - ϑ_k‖^2 - (c_4 / N_k) * ⟪φ_k, ϑ_k - θ^*⟫^2`. -/
theorem nesterovStep_lyapunov_sub_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (k : ℕ) (p : E × E) :
    naLyapunov θstar γ (nesterovStep φ θstar β γ k p) - naLyapunov θstar γ p ≤
      -naC3 * ‖nesterovBarTheta φ θstar β γ k p.2 - p.1‖ ^ 2 -
        (naC4 / Optimization.normalizingSignal φ k) * ⟪φ k, p.1 - θstar⟫_ℝ ^ 2 := by
  set ϑ : E := p.1
  set θ : E := p.2
  set θBar : E := nesterovBarTheta φ θstar β γ k θ
  set θNext : E := θBar - β • (θBar - ϑ)
  set N : ℝ := Optimization.normalizingSignal φ k
  set g₀ : E := sqLossGrad φ θstar k θ
  set g₁ : E := sqLossGrad φ θstar k θNext
  set ϑNext : E := ϑ - (γ / N) • g₁
  have hN_pos : 0 < N := Optimization.normalizingSignal_pos φ k
  have hN_def : N = 1 + ‖φ k‖ ^ 2 := Optimization.normalizingSignal_apply φ k
  have hstep_eq : nesterovStep φ θstar β γ k p = (ϑNext, θNext) := rfl
  have hϑ_sub : ϑNext - θstar = (ϑ - θstar) - (γ / N) • g₁ := by
    simp only [ϑNext, sub_right_comm]
  have hθ_sub : θNext - ϑNext = (1 - β) • (θBar - ϑ) + (γ / N) • g₁ := by
    simp only [θNext, ϑNext, one_smul, sub_smul]; abel
  have hθϑ_eq : θ - ϑ = (θBar - ϑ) + (γ * β / N) • g₀ := by
    simp only [θBar, nesterovBarTheta_apply, g₀]; abel
  have hn1 : ‖ϑNext - θstar‖ ^ 2 - ‖ϑ - θstar‖ ^ 2 =
      -2 * (γ / N) * ⟪ϑ - θstar, g₁⟫_ℝ + (γ / N) ^ 2 * ‖g₁‖ ^ 2 := by
    rw [hϑ_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hn2 : ‖θNext - ϑNext‖ ^ 2 =
      (1 - β) ^ 2 * ‖θBar - ϑ‖ ^ 2 + 2 * (1 - β) * (γ / N) * ⟪θBar - ϑ, g₁⟫_ℝ +
        (γ / N) ^ 2 * ‖g₁‖ ^ 2 := by
    rw [hθ_sub, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hn3 : ‖θ - ϑ‖ ^ 2 =
      ‖θBar - ϑ‖ ^ 2 + 2 * (γ * β / N) * ⟪θBar - ϑ, g₀⟫_ℝ + (γ * β / N) ^ 2 * ‖g₀‖ ^ 2 := by
    rw [hθϑ_eq, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  set x : ℝ := ⟪φ k, θBar - ϑ⟫_ℝ
  set y : ℝ := ⟪φ k, ϑ - θstar⟫_ℝ
  set e₀ : ℝ := predError φ θstar θ k
  set e₁ : ℝ := predError φ θstar θNext k
  set s : ℝ := ‖φ k‖ ^ 2
  have hg₁_y : ⟪ϑ - θstar, g₁⟫_ℝ = e₁ * y := by
    simp only [g₁, sqLossGrad_apply, real_inner_smul_right, real_inner_comm (ϑ - θstar), e₁, y]
  have hg₁_x : ⟪θBar - ϑ, g₁⟫_ℝ = e₁ * x := by
    simp only [g₁, sqLossGrad_apply, real_inner_smul_right, real_inner_comm (θBar - ϑ), e₁, x]
  have hg₀_x : ⟪θBar - ϑ, g₀⟫_ℝ = e₀ * x := by
    simp only [g₀, sqLossGrad_apply, real_inner_smul_right, real_inner_comm (θBar - ϑ), e₀, x]
  have hng₁ : ‖g₁‖ ^ 2 = s * e₁ ^ 2 := norm_sqLossGrad_sq φ θstar k θNext
  have hng₀ : ‖g₀‖ ^ 2 = s * e₀ ^ 2 := norm_sqLossGrad_sq φ θstar k θ
  have he₁_rel : e₁ = (1 - β) * x + y := by
    have hvec : θNext - θstar = (1 - β) • (θBar - ϑ) + (ϑ - θstar) := by
      simp only [θNext, one_smul, sub_smul]; abel
    simp only [e₁, predError_apply, hvec, inner_add_right, real_inner_smul_right, x, y]
  have he₀_rel : (1 + s) * e₀ = (1 + s) * e₁ + (1 + s) * β * x + γ * β * s * e₀ := by
    have hvec : θ - θstar = (θNext - θstar) + β • (θBar - ϑ) + (γ * β / N) • g₀ := by
      simp only [θNext, θBar, nesterovBarTheta_apply, g₀]; abel
    have hinner : e₀ = e₁ + β * x + (γ * β / N) * (e₀ * s) := by
      have hg₀_inner : ⟪φ k, g₀⟫_ℝ = e₀ * s := by
        simp only [g₀, sqLossGrad_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, e₀, s]
      calc e₀ = ⟪φ k, θ - θstar⟫_ℝ := predError_apply φ θstar θ k
        _ = ⟪φ k, (θNext - θstar) + β • (θBar - ϑ) + (γ * β / N) • g₀⟫_ℝ := by rw [hvec]
        _ = ⟪φ k, θNext - θstar⟫_ℝ + β * ⟪φ k, θBar - ϑ⟫_ℝ + (γ * β / N) * ⟪φ k, g₀⟫_ℝ := by
            simp only [inner_add_right, real_inner_smul_right]
        _ = e₁ + β * x + (γ * β / N) * (e₀ * s) := by
            rw [hg₀_inner]
            simp only [e₁, predError_apply, x]
    have hN_eq : N = 1 + s := hN_def
    calc (1 + s) * e₀ = N * e₀ := by rw [← hN_eq]
      _ = N * (e₁ + β * x + (γ * β / N) * (e₀ * s)) := by conv_lhs => rw [hinner]
      _ = (1 + s) * e₁ + (1 + s) * β * x + γ * β * s * e₀ := by
          field_simp [hN_pos.ne']; rw [hN_eq]; ring
  have hcs_x : x ^ 2 ≤ s * ‖θBar - ϑ‖ ^ 2 := by
    have h1 : |x| ≤ ‖φ k‖ * ‖θBar - ϑ‖ := abs_real_inner_le_norm (φ k) (θBar - ϑ)
    have h2 : |x| ^ 2 ≤ (‖φ k‖ * ‖θBar - ϑ‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg x) h1 2
    rw [sq_abs] at h2
    calc x ^ 2 ≤ (‖φ k‖ * ‖θBar - ϑ‖) ^ 2 := h2
      _ = s * ‖θBar - ϑ‖ ^ 2 := by simp only [s]; ring
  have hγ_bound : (8 + β ^ 2) * γ ≤ β * (2 - β) := by
    rw [le_div_iff₀ (by positivity)] at hγ_le
    linarith
  have hcoef_step : -(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2 ≤ -(8 + β ^ 2) * ‖θBar - ϑ‖ ^ 2 := by
    have hdiv : 8 + β ^ 2 ≤ β * (2 - β) / γ := (le_div_iff₀ hγ₀).mpr hγ_bound
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hΔV_exp : naLyapunov θstar γ (ϑNext, θNext) - naLyapunov θstar γ p =
      -(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2 +
        (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
          2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) / N ^ 2 := by
    rw [naLyapunov_apply, naLyapunov_apply]
    dsimp only [ϑ, θ]
    have hsplit : (1 / γ) * ‖ϑNext - θstar‖ ^ 2 + (1 / γ) * ‖θNext - ϑNext‖ ^ 2 -
        ((1 / γ) * ‖ϑ - θstar‖ ^ 2 + (1 / γ) * ‖θ - ϑ‖ ^ 2) =
        (1 / γ) * (‖ϑNext - θstar‖ ^ 2 - ‖ϑ - θstar‖ ^ 2) +
          (1 / γ) * (‖θNext - ϑNext‖ ^ 2 - ‖θ - ϑ‖ ^ 2) := by ring
    rw [hsplit, hn1, hn2, hn3, hg₁_y, hg₁_x, hg₀_x, hng₁, hng₀]
    field_simp [hγ₀.ne', hN_pos.ne']
    ring
  rw [hstep_eq, hΔV_exp, naC3_def, naC4_def]
  have hN_sq_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
  obtain ⟨hγ_lt, _, _⟩ := step_size_aux hβ₀ hβ₁ hγ₀ hγ_le
  have hpoly := nesterov_scalar_poly_bound hβ₀ hβ₁ hγ₀ hγ_lt (sq_nonneg ‖φ k‖) he₁_rel he₀_rel
  have hstep_cs :
      -N * (25 / 4 + β ^ 2) * (s * ‖θBar - ϑ‖ ^ 2) ≤ -N * (25 / 4 + β ^ 2) * x ^ 2 := by
    have hfac : 0 ≤ N * (25 / 4 + β ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcs_x hfac
    linarith
  have hrem_nonneg : 0 ≤ N * (25 / 4 + β ^ 2) * ‖θBar - ϑ‖ ^ 2 := by positivity
  rw [← sub_nonpos]
  have hkey : N ^ 2 * (-(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2 +
      (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
        2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) / N ^ 2 -
      (-(7 / 4 : ℝ) * ‖θBar - ϑ‖ ^ 2 - (9 / 16 : ℝ) / N * y ^ 2)) ≤ 0 := by
    have hlin : N ^ 2 * (-(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2 +
        (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
          2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) / N ^ 2 -
        (-(7 / 4 : ℝ) * ‖θBar - ϑ‖ ^ 2 - (9 / 16 : ℝ) / N * y ^ 2)) =
        N ^ 2 * (-(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2) +
          (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
            2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) +
          (7 / 4 : ℝ) * N ^ 2 * ‖θBar - ϑ‖ ^ 2 + (9 / 16 : ℝ) * N * y ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    have hstep1 : N ^ 2 * (-(β * (2 - β) / γ) * ‖θBar - ϑ‖ ^ 2) ≤
        N ^ 2 * (-(8 + β ^ 2) * ‖θBar - ϑ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcoef_step hN_sq_pos.le
    have hN_split : N ^ 2 * (-(8 + β ^ 2) * ‖θBar - ϑ‖ ^ 2) + (7 / 4 : ℝ) * N ^ 2 * ‖θBar - ϑ‖ ^ 2 =
        -N * (25 / 4 + β ^ 2) * (s * ‖θBar - ϑ‖ ^ 2) - N * (25 / 4 + β ^ 2) * ‖θBar - ϑ‖ ^ 2 := by
      have hN_eq : N = 1 + s := hN_def
      rw [hN_eq]
      ring
    rw [hlin]
    change -N * (25 / 4 + β ^ 2) * x ^ 2 +
      (2 * γ * s * e₁ ^ 2 - 2 * N * e₁ * y + 2 * N * (1 - β) * e₁ * x -
        2 * N * β * e₀ * x - γ * β ^ 2 * s * e₀ ^ 2) +
      (9 / 16 : ℝ) * N * y ^ 2 ≤ 0 at hpoly
    linarith
  exact nonpos_of_mul_nonpos_right hkey hN_sq_pos

/-- Monotonicity of `Papers.arxiv_2203_16438.naLyapunov` along the Nesterov acceleration
trajectory (`V_{k+1} ≤ V_k`). -/
theorem nesterovTrajectory_lyapunov_antitone (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (ϑ₀ θ₀ : E) (k : ℕ) :
    naLyapunov θstar γ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)) ≤
      naLyapunov θstar γ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k) := by
  rw [nesterovTrajectory_succ]
  have hstep := nesterovStep_lyapunov_sub_le φ θstar hβ₀ hβ₁ hγ₀ hγ_le k
    (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k)
  have hc3 : 0 ≤ naC3 := by rw [naC3_def]; norm_num
  have hc4 : 0 ≤ naC4 := by rw [naC4_def]; norm_num
  have hN_pos : 0 < Optimization.normalizingSignal φ k := Optimization.normalizingSignal_pos φ k
  have h1 : 0 ≤ naC3 *
      ‖nesterovBarTheta φ θstar β γ k (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
        (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1‖ ^ 2 := by positivity
  have h2 : 0 ≤ (naC4 / Optimization.normalizingSignal φ k) *
      ⟪φ k, (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1 - θstar⟫_ℝ ^ 2 := by positivity
  linarith

/-- Uniform `ℓ^∞` boundedness of `ϑ_k - θ^*` and `θ_k - ϑ_k` along the Nesterov acceleration
trajectory under the Lyapunov step-size condition (Theorem 2 (i)). -/
theorem nesterovTrajectory_lyapunov_memℓp_infty (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (ϑ₀ θ₀ : E) :
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1 - θstar) ∞ ∧
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
      (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1) ∞ := by
  set traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀
  set V : ℕ → ℝ := fun k ↦ naLyapunov θstar γ (traj k)
  have hanti : Antitone V :=
    antitone_nat_of_succ_le (nesterovTrajectory_lyapunov_antitone φ θstar hβ₀ hβ₁ hγ₀ hγ_le ϑ₀ θ₀)
  have hV0_nonneg : 0 ≤ V 0 := naLyapunov_nonneg θstar hγ₀ (traj 0)
  set C : ℝ := Real.sqrt (γ * V 0)
  refine ⟨Optimization.memℓp_infty_of_norm_le (C := C) fun k ↦ ?_,
    Optimization.memℓp_infty_of_norm_le (C := C) fun k ↦ ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 / γ) * ‖(traj k).1 - θstar‖ ^ 2 ≤ V 0 := by
      have hV :
          (1 / γ) * ‖(traj k).1 - θstar‖ ^ 2 + (1 / γ) * ‖(traj k).2 - (traj k).1‖ ^ 2 ≤ V 0 :=
        (naLyapunov_apply θstar γ (traj k)).symm.trans_le (hanti (Nat.zero_le k))
      linarith [show 0 ≤ (1 / γ) * ‖(traj k).2 - (traj k).1‖ ^ 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_left h1 hγ₀.le
    rw [← mul_assoc, mul_one_div_cancel hγ₀.ne', one_mul] at hmul
    exact hmul
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 / γ) * ‖(traj k).2 - (traj k).1‖ ^ 2 ≤ V 0 := by
      have hV :
          (1 / γ) * ‖(traj k).1 - θstar‖ ^ 2 + (1 / γ) * ‖(traj k).2 - (traj k).1‖ ^ 2 ≤ V 0 :=
        (naLyapunov_apply θstar γ (traj k)).symm.trans_le (hanti (Nat.zero_le k))
      linarith [show 0 ≤ (1 / γ) * ‖(traj k).1 - θstar‖ ^ 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_left h1 hγ₀.le
    rw [← mul_assoc, mul_one_div_cancel hγ₀.ne', one_mul] at hmul
    exact hmul

end OneStepLyapunov

/-! ### 4. Sliding-window inequalities and Theorem 2 -/

section WindowContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sliding-window sum `W₁ = ∑_{i=k-ΔT}^{k-1} ‖θBar_i - ϑ_i‖` over `[k - ΔT, k)`. -/
@[nolint defsWithUnderscore]
noncomputable def naW1 (φ ϑ θ : ℕ → E) (θstar : E) (β γ : ℝ) (k ΔT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k, ‖nesterovBarTheta φ θstar β γ i (θ i) - ϑ i‖

/-- Definitional equality for `Papers.arxiv_2203_16438.naW1`. -/
theorem naW1_def (φ ϑ θ : ℕ → E) (θstar : E) (β γ : ℝ) (k ΔT : ℕ) :
    naW1 φ ϑ θ θstar β γ k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k, ‖nesterovBarTheta φ θstar β γ i (θ i) - ϑ i‖ := by
  rfl

@[simp, grind =]
theorem naW1_apply (φ ϑ θ : ℕ → E) (θstar : E) (β γ : ℝ) (k ΔT : ℕ) :
    naW1 φ ϑ θ θstar β γ k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k, ‖nesterovBarTheta φ θstar β γ i (θ i) - ϑ i‖ := by
  rfl

/-- Sliding-window normalized regressor inner-product sum
`W₂ = ∑_{i=k-ΔT}^{k-1} |⟪φ_i, ϑ_i - θ^*⟫| / √(N_i)` over `[k - ΔT, k)`. -/
@[nolint defsWithUnderscore] noncomputable def naW2 (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k,
    |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)

/-- Definitional equality for `Papers.arxiv_2203_16438.naW2`. -/
theorem naW2_def (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    naW2 φ ϑ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
  rfl

@[simp, grind =]
theorem naW2_apply (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    naW2 φ ϑ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
  rfl

/-- Sliding-window normalized rank-one gradient norm sum
`W₃ = ∑_{i=k-ΔT}^{k-1} ‖(e_{y,i}(θ_i) / N_i) • φ_i‖` over `[k - ΔT, k)`. -/
@[nolint defsWithUnderscore] noncomputable def naW3 (φ θ : ℕ → E) (θstar : E) (k ΔT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k,
    ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖

/-- Definitional equality for `Papers.arxiv_2203_16438.naW3`. -/
theorem naW3_def (φ θ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    naW3 φ θ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖ := by
  rfl

@[simp, grind =]
theorem naW3_apply (φ θ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    naW3 φ θ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖ := by
  rfl

private lemma sum_Ico_sub_of_le {M : Type*} [AddCommGroup M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]
    abel

private lemma window_card_eq {k ΔT : ℕ} (hk : ΔT ≤ k) :
    ((Finset.Ico (k - ΔT) k).card : ℝ) = (ΔT : ℝ) := by
  rw [Nat.card_Ico, Nat.sub_sub_self hk]

private lemma sum_sq_ge_sq_div_window {k ΔT : ℕ} (hΔT : 0 < ΔT) (hk : ΔT ≤ k) (a : ℕ → ℝ) :
    (1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k, a i) ^ 2 ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k, a i ^ 2 := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (k - ΔT) k) (fun _ ↦ (1 : ℝ)) a
  have hcard : (∑ _i ∈ Finset.Ico (k - ΔT) k, (1 : ℝ) ^ 2) = (ΔT : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, window_card_eq hk, one_pow, mul_one]
  simp only [one_mul] at hcs
  rw [hcard] at hcs
  calc (1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k, a i) ^ 2
      ≤ (1 / (ΔT : ℝ)) * ((ΔT : ℝ) * ∑ i ∈ Finset.Ico (k - ΔT) k, a i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ i ∈ Finset.Ico (k - ΔT) k, a i ^ 2 := by field_simp [hΔT_pos.ne']

private lemma neg_div_mul_le_neg_mul {c d a b : ℝ} (hc : 0 ≤ c) (h : 1 / d * a ≤ b) :
    -c * b ≤ -c / d * a := by
  have hm := mul_le_mul_of_nonneg_left h hc
  linarith [show -c / d * a = -(c * (1 / d * a)) by ring]

private lemma neg_div_mul_antitone {c d a b : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a ≤ b) :
    -c / d * b ≤ -c / d * a := by
  have hm := mul_le_mul_of_nonneg_left h (div_nonneg hc hd)
  linarith [show -c / d * b = -(c / d * b) by ring, show -c / d * a = -(c / d * a) by ring]

/-- Sliding-window Lyapunov dissipation inequality: for `0 < ΔT` and `ΔT ≤ k`,
`V_k - V_{k-ΔT} ≤ -(c_3 / ΔT) * W₁^2 - (c_4 / ΔT) * W₂^2`. -/
theorem nesterovTrajectory_window_lyapunov_sub_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (ϑ₀ θ₀ : E) {k ΔT : ℕ} (hΔT : 0 < ΔT) (hk : ΔT ≤ k) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    naLyapunov θstar γ (traj k) - naLyapunov θstar γ (traj (k - ΔT)) ≤
      -naC3 / (ΔT : ℝ) * (naW1 φ (fun i ↦ (traj i).1) (fun i ↦ (traj i).2) θstar β γ k ΔT) ^ 2 -
        naC4 / (ΔT : ℝ) * (naW2 φ (fun i ↦ (traj i).1) θstar k ΔT) ^ 2 := by
  intro traj
  set V : ℕ → ℝ := fun i ↦ naLyapunov θstar γ (traj i)
  have htele : V k - V (k - ΔT) = ∑ i ∈ Finset.Ico (k - ΔT) k, (V (i + 1) - V i) :=
    (sum_Ico_sub_of_le V (Nat.sub_le k ΔT)).symm
  have hsum_le : ∑ i ∈ Finset.Ico (k - ΔT) k, (V (i + 1) - V i) ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        (-naC3 * ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ ^ 2 -
          (naC4 / Optimization.normalizingSignal φ i) * ⟪φ i, (traj i).1 - θstar⟫_ℝ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [V, traj, nesterovTrajectory_succ] using
      nesterovStep_lyapunov_sub_le φ θstar hβ₀ hβ₁ hγ₀ hγ_le i (traj i)
  have hsplit : ∑ i ∈ Finset.Ico (k - ΔT) k,
      (-naC3 * ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ ^ 2 -
        (naC4 / Optimization.normalizingSignal φ i) * ⟪φ i, (traj i).1 - θstar⟫_ℝ ^ 2) =
      -naC3 * ∑ i ∈ Finset.Ico (k - ΔT) k,
        ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ ^ 2 -
      naC4 * ∑ i ∈ Finset.Ico (k - ΔT) k,
        (|⟪φ i, (traj i).1 - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hN_pos : 0 < Optimization.normalizingSignal φ i := Optimization.normalizingSignal_pos φ i
    rw [div_pow, sq_abs, Real.sq_sqrt hN_pos.le]
    ring
  have hc3 : 0 ≤ naC3 := by rw [naC3_def]; norm_num
  have hc4 : 0 ≤ naC4 := by rw [naC4_def]; norm_num
  have hcs1 := sum_sq_ge_sq_div_window hΔT hk
    (fun i ↦ ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖)
  have hcs2 := sum_sq_ge_sq_div_window hΔT hk
    (fun i ↦ |⟪φ i, (traj i).1 - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i))
  have hmul1 : -naC3 * ∑ i ∈ Finset.Ico (k - ΔT) k,
      ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ ^ 2 ≤
      -naC3 / (ΔT : ℝ) *
        (naW1 φ (fun i ↦ (traj i).1) (fun i ↦ (traj i).2) θstar β γ k ΔT) ^ 2 :=
    neg_div_mul_le_neg_mul hc3 hcs1
  have hmul2 : -naC4 * ∑ i ∈ Finset.Ico (k - ΔT) k,
      (|⟪φ i, (traj i).1 - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2 ≤
      -naC4 / (ΔT : ℝ) * (naW2 φ (fun i ↦ (traj i).1) θstar k ΔT) ^ 2 :=
    neg_div_mul_le_neg_mul hc4 hcs2
  have hV_sub : naLyapunov θstar γ (traj k) - naLyapunov θstar γ (traj (k - ΔT)) =
      V k - V (k - ΔT) := rfl
  linarith [show -naC3 / (ΔT : ℝ) *
        (naW1 φ (fun i ↦ (traj i).1) (fun i ↦ (traj i).2) θstar β γ k ΔT) ^ 2 -
      naC4 / (ΔT : ℝ) * (naW2 φ (fun i ↦ (traj i).1) θstar k ΔT) ^ 2 =
    (-naC3 / (ΔT : ℝ)) *
        (naW1 φ (fun i ↦ (traj i).1) (fun i ↦ (traj i).2) θstar β γ k ΔT) ^ 2 +
      (-naC4 / (ΔT : ℝ)) * (naW2 φ (fun i ↦ (traj i).1) θstar k ΔT) ^ 2 by ring]

private lemma vartheta_step_norm_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₁ : β < 1) (hγ₀ : 0 < γ) (ϑ₀ θ₀ : E) (i : ℕ) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    ‖(traj (i + 1)).1 - (traj i).1‖ ≤
      γ * (1 - β) * ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ +
        γ * (|⟪φ i, (traj i).1 - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) := by
  intro traj
  set ϑi : E := (traj i).1
  set θi : E := (traj i).2
  set θBari : E := nesterovBarTheta φ θstar β γ i θi
  set θNext : E := (traj (i + 1)).2
  set N : ℝ := Optimization.normalizingSignal φ i
  have hN_pos : 0 < N := Optimization.normalizingSignal_pos φ i
  have hsN_pos : 0 < Real.sqrt N := Optimization.sqrt_normalizingSignal_pos φ i
  have h1β : 0 < 1 - β := by linarith
  have hdiff : (traj (i + 1)).1 - ϑi = (-(γ / N)) • (predError φ θstar θNext i • φ i) := by
    simp only [traj, nesterovTrajectory_fst_succ, sqLossGrad_apply, ϑi, θNext, N]
    module
  have hnorm_step : ‖(traj (i + 1)).1 - ϑi‖ ≤
      γ * |predError φ θstar θNext i| / Real.sqrt N := by
    rw [hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_div, abs_of_pos hN_pos, abs_of_pos hγ₀]
    have hratio := Optimization.norm_div_normalizingSignal_le_inv_sqrt φ i
    calc (γ / N) * (|predError φ θstar θNext i| * ‖φ i‖)
        = γ * |predError φ θstar θNext i| * (‖φ i‖ / N) := by ring
      _ ≤ γ * |predError φ θstar θNext i| * (1 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = γ * |predError φ θstar θNext i| / Real.sqrt N := by ring
  have herr_decomp : predError φ θstar θNext i =
      (1 - β) * ⟪φ i, θBari - ϑi⟫_ℝ + ⟪φ i, ϑi - θstar⟫_ℝ := by
    have hvec : θNext - θstar = (1 - β) • (θBari - ϑi) + (ϑi - θstar) := by
      simp only [θNext, traj, nesterovTrajectory_snd_succ, θBari, ϑi, θi, one_smul, sub_smul]
      abel
    simp only [predError_apply, hvec, inner_add_right, real_inner_smul_right]
  have habs_err : |predError φ θstar θNext i| ≤
      (1 - β) * |⟪φ i, θBari - ϑi⟫_ℝ| + |⟪φ i, ϑi - θstar⟫_ℝ| := by
    rw [herr_decomp]
    calc |(1 - β) * ⟪φ i, θBari - ϑi⟫_ℝ + ⟪φ i, ϑi - θstar⟫_ℝ|
        ≤ |(1 - β) * ⟪φ i, θBari - ϑi⟫_ℝ| + |⟪φ i, ϑi - θstar⟫_ℝ| := abs_add_le _ _
      _ = (1 - β) * |⟪φ i, θBari - ϑi⟫_ℝ| + |⟪φ i, ϑi - θstar⟫_ℝ| := by
          rw [abs_mul, abs_of_pos h1β]
  have hcs_bar : |⟪φ i, θBari - ϑi⟫_ℝ| / Real.sqrt N ≤ ‖θBari - ϑi‖ :=
    Optimization.abs_inner_div_sqrt_normalizingSignal_le φ i (θBari - ϑi)
  calc ‖(traj (i + 1)).1 - ϑi‖
      ≤ γ * |predError φ θstar θNext i| / Real.sqrt N := hnorm_step
    _ ≤ γ * ((1 - β) * |⟪φ i, θBari - ϑi⟫_ℝ| + |⟪φ i, ϑi - θstar⟫_ℝ|) / Real.sqrt N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs_err hγ₀.le) hsN_pos.le
    _ = γ * (1 - β) * (|⟪φ i, θBari - ϑi⟫_ℝ| / Real.sqrt N) +
          γ * (|⟪φ i, ϑi - θstar⟫_ℝ| / Real.sqrt N) := by ring
    _ ≤ γ * (1 - β) * ‖θBari - ϑi‖ + γ * (|⟪φ i, ϑi - θstar⟫_ℝ| / Real.sqrt N) := by
        gcongr

private lemma vartheta_window_drift_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₁ : β < 1) (hγ₀ : 0 < γ) (ϑ₀ θ₀ : E) {k ΔT i : ℕ} (hi : i ∈ Finset.Ico (k - ΔT) k) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    ‖(traj i).1 - (traj (k - ΔT)).1‖ ≤
      γ * (1 - β) * naW1 φ (fun j ↦ (traj j).1) (fun j ↦ (traj j).2) θstar β γ k ΔT +
        γ * naW2 φ (fun j ↦ (traj j).1) θstar k ΔT := by
  intro traj
  rw [Finset.mem_Ico] at hi
  have htele : (traj i).1 - (traj (k - ΔT)).1 =
      ∑ j ∈ Finset.Ico (k - ΔT) i, ((traj (j + 1)).1 - (traj j).1) :=
    (sum_Ico_sub_of_le (fun j ↦ (traj j).1) hi.1).symm
  have hsub : Finset.Ico (k - ΔT) i ⊆ Finset.Ico (k - ΔT) k :=
    Finset.Ico_subset_Ico_right hi.2.le
  calc ‖(traj i).1 - (traj (k - ΔT)).1‖
      ≤ ∑ j ∈ Finset.Ico (k - ΔT) i, ‖(traj (j + 1)).1 - (traj j).1‖ := by
        rw [htele]; exact norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico (k - ΔT) k, ‖(traj (j + 1)).1 - (traj j).1‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ j ∈ Finset.Ico (k - ΔT) k,
          (γ * (1 - β) * ‖nesterovBarTheta φ θstar β γ j (traj j).2 - (traj j).1‖ +
            γ * (|⟪φ j, (traj j).1 - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j))) :=
        Finset.sum_le_sum fun j _ ↦ vartheta_step_norm_le φ θstar hβ₁ hγ₀ ϑ₀ θ₀ j
    _ = γ * (1 - β) * naW1 φ (fun j ↦ (traj j).1) (fun j ↦ (traj j).2) θstar β γ k ΔT +
          γ * naW2 φ (fun j ↦ (traj j).1) θstar k ΔT := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, naW1_apply, naW2_apply]

private lemma theta_step_norm_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (ϑ₀ θ₀ : E) (i : ℕ) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    ‖(traj (i + 1)).2 - (traj i).2‖ ≤
      β * ‖nesterovBarTheta φ θstar β γ i (traj i).2 - (traj i).1‖ +
        γ * β * ‖(predError φ θstar (traj i).2 i / Optimization.normalizingSignal φ i) • φ i‖ := by
  intro traj
  set ϑi : E := (traj i).1
  set θi : E := (traj i).2
  set θBari : E := nesterovBarTheta φ θstar β γ i θi
  set N : ℝ := Optimization.normalizingSignal φ i
  have hdiff : (traj (i + 1)).2 - θi =
      -(β • (θBari - ϑi)) -
        (γ * β) • ((predError φ θstar θi i / N) • φ i) := by
    simp only [traj, nesterovTrajectory_snd_succ, θBari, nesterovBarTheta_apply, sqLossGrad_apply,
      ϑi, θi, N, smul_smul]
    have hmul : (γ * β) * (predError φ θstar θi i / N) =
        γ * β / N * predError φ θstar θi i := by ring
    rw [hmul]; abel
  rw [hdiff]
  calc ‖-(β • (θBari - ϑi)) - (γ * β) • ((predError φ θstar θi i / N) • φ i)‖
      ≤ ‖-(β • (θBari - ϑi))‖ + ‖(γ * β) • ((predError φ θstar θi i / N) • φ i)‖ :=
        norm_sub_le _ _
    _ = β * ‖θBari - ϑi‖ + γ * β * ‖(predError φ θstar θi i / N) • φ i‖ := by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hβ₀.le,
          Real.norm_of_nonneg (mul_nonneg hγ₀.le hβ₀.le)]

private lemma theta_window_drift_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (ϑ₀ θ₀ : E) {k ΔT i : ℕ} (hi : i ∈ Finset.Ico (k - ΔT) k) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    ‖(traj i).2 - (traj (k - ΔT)).2‖ ≤
      β * naW1 φ (fun j ↦ (traj j).1) (fun j ↦ (traj j).2) θstar β γ k ΔT +
        γ * β * naW3 φ (fun j ↦ (traj j).2) θstar k ΔT := by
  intro traj
  rw [Finset.mem_Ico] at hi
  have htele : (traj i).2 - (traj (k - ΔT)).2 =
      ∑ j ∈ Finset.Ico (k - ΔT) i, ((traj (j + 1)).2 - (traj j).2) :=
    (sum_Ico_sub_of_le (fun j ↦ (traj j).2) hi.1).symm
  have hsub : Finset.Ico (k - ΔT) i ⊆ Finset.Ico (k - ΔT) k :=
    Finset.Ico_subset_Ico_right hi.2.le
  calc ‖(traj i).2 - (traj (k - ΔT)).2‖
      ≤ ∑ j ∈ Finset.Ico (k - ΔT) i, ‖(traj (j + 1)).2 - (traj j).2‖ := by
        rw [htele]; exact norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico (k - ΔT) k, ‖(traj (j + 1)).2 - (traj j).2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ j ∈ Finset.Ico (k - ΔT) k,
          (β * ‖nesterovBarTheta φ θstar β γ j (traj j).2 - (traj j).1‖ +
            γ * β *
              ‖(predError φ θstar (traj j).2 j / Optimization.normalizingSignal φ j) • φ j‖) :=
        Finset.sum_le_sum fun j _ ↦ theta_step_norm_le φ θstar hβ₀ hγ₀ ϑ₀ θ₀ j
    _ = β * naW1 φ (fun j ↦ (traj j).1) (fun j ↦ (traj j).2) θstar β γ k ΔT +
          γ * β * naW3 φ (fun j ↦ (traj j).2) θstar k ΔT := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, naW1_apply, naW3_apply]

private lemma naW3_le_sum (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hγβ_lt : γ * β < 1) (ϑ₀ θ₀ : E) (k ΔT : ℕ) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    naW3 φ (fun i ↦ (traj i).2) θstar k ΔT ≤
      (1 / (1 - γ * β)) *
        (naW1 φ (fun i ↦ (traj i).1) (fun i ↦ (traj i).2) θstar β γ k ΔT +
          naW2 φ (fun i ↦ (traj i).1) θstar k ΔT) := by
  intro traj
  set ϑ : ℕ → E := fun i ↦ (traj i).1
  set θ : ℕ → E := fun i ↦ (traj i).2
  set W₁ : ℝ := naW1 φ ϑ θ θstar β γ k ΔT
  set W₂ : ℝ := naW2 φ ϑ θstar k ΔT
  set W₃ : ℝ := naW3 φ θ θstar k ΔT
  have hterm : ∀ i : ℕ,
      ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖ ≤
        |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) +
          ‖nesterovBarTheta φ θstar β γ i (θ i) - ϑ i‖ +
          γ * β * ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖ := by
    intro i
    set N : ℝ := Optimization.normalizingSignal φ i
    set θBari : E := nesterovBarTheta φ θstar β γ i (θ i)
    have hN_pos : 0 < N := Optimization.normalizingSignal_pos φ i
    have hsN_pos : 0 < Real.sqrt N := Optimization.sqrt_normalizingSignal_pos φ i
    have hproj := Optimization.norm_inner_smul_div_normalizingSignal_le φ i (θ i - θstar)
    have hvec : θ i - θstar = (ϑ i - θstar) + (θBari - ϑ i) +
        (γ * β / N) • (predError φ θstar (θ i) i • φ i) := by
      simp only [θBari, nesterovBarTheta_apply, sqLossGrad_apply, N]; abel
    have hinner_eq : ⟪φ i, θ i - θstar⟫_ℝ =
        ⟪φ i, ϑ i - θstar⟫_ℝ + ⟪φ i, θBari - ϑ i⟫_ℝ +
          (γ * β) * (predError φ θstar (θ i) i * ‖φ i‖ ^ 2 / N) := by
      simp only [hvec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have habs_le : |⟪φ i, θ i - θstar⟫_ℝ| ≤
        |⟪φ i, ϑ i - θstar⟫_ℝ| + |⟪φ i, θBari - ϑ i⟫_ℝ| +
          (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N) := by
      rw [hinner_eq]
      have h1 := abs_add_le (⟪φ i, ϑ i - θstar⟫_ℝ + ⟪φ i, θBari - ϑ i⟫_ℝ)
        ((γ * β) * (predError φ θstar (θ i) i * ‖φ i‖ ^ 2 / N))
      have h2 := abs_add_le (⟪φ i, ϑ i - θstar⟫_ℝ) (⟪φ i, θBari - ϑ i⟫_ℝ)
      have h3 : |(γ * β) * (predError φ θstar (θ i) i * ‖φ i‖ ^ 2 / N)| =
          (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N) := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hγ₀, abs_of_pos hβ₀, abs_of_pos hN_pos,
          abs_of_nonneg (sq_nonneg ‖φ i‖)]
      linarith
    have hcs_bar : |⟪φ i, θBari - ϑ i⟫_ℝ| / Real.sqrt N ≤ ‖θBari - ϑ i‖ :=
      Optimization.abs_inner_div_sqrt_normalizingSignal_le φ i (θBari - ϑ i)
    have hthird : (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N) / Real.sqrt N ≤
        γ * β * ‖(predError φ θstar (θ i) i / N) • φ i‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
      have hφ_le := Optimization.norm_le_sqrt_normalizingSignal φ i
      have hnonneg : 0 ≤ (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ / N) := by positivity
      calc (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N) / Real.sqrt N
          = ((γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ / N)) * (‖φ i‖ / Real.sqrt N) := by ring
        _ ≤ ((γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ / N)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hsN_pos).mpr hφ_le) hnonneg
        _ = γ * β * (|predError φ θstar (θ i) i| / N * ‖φ i‖) := by ring
    calc ‖(predError φ θstar (θ i) i / N) • φ i‖
        ≤ |⟪φ i, θ i - θstar⟫_ℝ| / Real.sqrt N := by
          simpa only [predError_apply] using hproj
      _ ≤ (|⟪φ i, ϑ i - θstar⟫_ℝ| + |⟪φ i, θBari - ϑ i⟫_ℝ| +
            (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N)) / Real.sqrt N :=
          div_le_div_of_nonneg_right habs_le hsN_pos.le
      _ = |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt N + |⟪φ i, θBari - ϑ i⟫_ℝ| / Real.sqrt N +
            (γ * β) * (|predError φ θstar (θ i) i| * ‖φ i‖ ^ 2 / N) / Real.sqrt N := by ring
      _ ≤ |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt N + ‖θBari - ϑ i‖ +
            γ * β * ‖(predError φ θstar (θ i) i / N) • φ i‖ := by linarith
  have hsum : W₃ ≤ W₂ + W₁ + γ * β * W₃ := by
    have hs := Finset.sum_le_sum (s := Finset.Ico (k - ΔT) k) fun i _ ↦ hterm i
    simpa only [W₁, W₂, W₃, naW1_apply, naW2_apply, naW3_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum] using hs
  have h1γβ : 0 < 1 - γ * β := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ h1γβ]
  linarith

/-- Blockwise Lyapunov contraction across every window `[k - ΔT, k)` (`k ≥ ΔT`) for the Nesterov
acceleration high-order tuner (`V_k ≤ (1 - μ) * V_{k-ΔT}`), covering Cases 1(a), 1(b), 2(a), and
2(b) of Theorem 2. -/
theorem nesterovTrajectory_window_contraction
    {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η ζ : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε)
    (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (hlam₁ : lam < 1) (hη₀ : 0 < η) (hη_lt : η < naEps2 φ ε / (γ * (1 - β)))
    (hζ₀ : 0 < ζ)
    (hζ_lt : ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β)))
    (θstar ϑ₀ θ₀ : E) {k : ℕ} (hk : ΔT ≤ k) :
    let traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀;
    naLyapunov θstar γ (traj k) ≤
      (1 - naMu ΔT β γ (naEps2 φ ε) lam η ζ) * naLyapunov θstar γ (traj (k - ΔT)) := by
  intro traj
  have hΔT : 0 < ΔT := hpe.pos_window
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  obtain ⟨_, h1γβ, _⟩ := step_size_aux hβ₀ hβ₁ hγ₀ hγ_le
  have h1β : 0 < 1 - β := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hc3 : 0 < naC3 := by rw [naC3_def]; norm_num
  have hc4 : 0 < naC4 := by rw [naC4_def]; norm_num
  set ϑ : ℕ → E := fun i ↦ (traj i).1
  set θ : ℕ → E := fun i ↦ (traj i).2
  set V : ℕ → ℝ := fun i ↦ naLyapunov θstar γ (traj i)
  set W₁ : ℝ := naW1 φ ϑ θ θstar β γ k ΔT
  set W₂ : ℝ := naW2 φ ϑ θstar k ΔT
  set W₃ : ℝ := naW3 φ θ θstar k ΔT
  set ε₂ : ℝ := naEps2 φ ε
  set μ : ℝ := naMu ΔT β γ ε₂ lam η ζ
  have hV_nonneg : 0 ≤ V (k - ΔT) := naLyapunov_nonneg θstar hγ₀ (traj (k - ΔT))
  have hub := nesterovTrajectory_window_lyapunov_sub_le φ θstar hβ₀ hβ₁ hγ₀ hγ_le ϑ₀ θ₀ hΔT hk
  change V k - V (k - ΔT) ≤ -naC3 / (ΔT : ℝ) * W₁ ^ 2 - naC4 / (ΔT : ℝ) * W₂ ^ 2 at hub
  have hub1 : V k - V (k - ΔT) ≤ -naC3 / (ΔT : ℝ) * W₁ ^ 2 := by
    have h2 : (-naC4 / (ΔT : ℝ)) * W₂ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔT_pos.le)
        (sq_nonneg _)
    linarith [show -naC3 / (ΔT : ℝ) * W₁ ^ 2 - naC4 / (ΔT : ℝ) * W₂ ^ 2 =
      (-naC3 / (ΔT : ℝ)) * W₁ ^ 2 + (-naC4 / (ΔT : ℝ)) * W₂ ^ 2 by ring]
  have hub2 : V k - V (k - ΔT) ≤ -naC4 / (ΔT : ℝ) * W₂ ^ 2 := by
    have h1 : (-naC3 / (ΔT : ℝ)) * W₁ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔT_pos.le)
        (sq_nonneg _)
    linarith [show -naC3 / (ΔT : ℝ) * W₁ ^ 2 - naC4 / (ΔT : ℝ) * W₂ ^ 2 =
      (-naC3 / (ΔT : ℝ)) * W₁ ^ 2 + (-naC4 / (ΔT : ℝ)) * W₂ ^ 2 by ring]
  have hμ1 : μ ≤ naMu1 ΔT γ lam η := min_le_left _ _
  have hμ2 : μ ≤ naMu2 ΔT β γ ε₂ lam η := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ naMu3 ΔT γ lam ζ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ4 : μ ≤ naMu4 ΔT β γ lam ζ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hcase : lam * γ * V (k - ΔT) ≤ ‖ϑ (k - ΔT) - θstar‖ ^ 2
  · by_cases h1a : η * ‖ϑ (k - ΔT) - θstar‖ ≤ W₁
    · -- Case 1(a)
      have hsq : (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤ W₁ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hη₀.le (norm_nonneg _)) h1a 2
      have hsub : V k - V (k - ΔT) ≤ -naMu1 ΔT γ lam η * V (k - ΔT) := by
        rw [naMu1_apply]
        calc V k - V (k - ΔT)
            ≤ -naC3 / (ΔT : ℝ) * W₁ ^ 2 := hub1
          _ ≤ -naC3 / (ΔT : ℝ) * (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 :=
              neg_div_mul_antitone hc3.le hΔT_pos.le hsq
          _ = -(naC3 * η ^ 2) / (ΔT : ℝ) * ‖ϑ (k - ΔT) - θstar‖ ^ 2 := by ring
          _ ≤ -(naC3 * η ^ 2) / (ΔT : ℝ) * (lam * γ * V (k - ΔT)) :=
              neg_div_mul_antitone (by positivity) hΔT_pos.le hcase
          _ = -(naC3 * lam * γ * η ^ 2 / (ΔT : ℝ)) * V (k - ΔT) := by ring
      have hμ_mul : μ * V (k - ΔT) ≤ naMu1 ΔT γ lam η * V (k - ΔT) :=
        mul_le_mul_of_nonneg_right hμ1 hV_nonneg
      linarith [show (1 - μ) * V (k - ΔT) = V (k - ΔT) - μ * V (k - ΔT) by ring]
    · -- Case 1(b)
      push Not at h1a
      have hpe_lb := hpe.le_sum_abs_inner_div_sqrt hφ hk (ϑ (k - ΔT) - θstar)
      have hW2_tri : (ΔT : ℝ) * ε₂ * ‖ϑ (k - ΔT) - θstar‖ ≤
          W₂ + ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ := by
        have hterm : ∀ i ∈ Finset.Ico (k - ΔT) k,
            |⟪φ i, ϑ (k - ΔT) - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) ≤
              |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) +
                ‖ϑ i - ϑ (k - ΔT)‖ := by
          intro i _
          have hsN_pos : 0 < Real.sqrt (Optimization.normalizingSignal φ i) :=
            Optimization.sqrt_normalizingSignal_pos φ i
          have hvec : ϑ (k - ΔT) - θstar = (ϑ i - θstar) - (ϑ i - ϑ (k - ΔT)) := by abel
          have habs : |⟪φ i, ϑ (k - ΔT) - θstar⟫_ℝ| ≤
              |⟪φ i, ϑ i - θstar⟫_ℝ| + |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| := by
            rw [hvec, inner_sub_right]
            exact abs_sub _ _
          have hcs := Optimization.abs_inner_div_sqrt_normalizingSignal_le φ i (ϑ i - ϑ (k - ΔT))
          calc |⟪φ i, ϑ (k - ΔT) - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)
              ≤ (|⟪φ i, ϑ i - θstar⟫_ℝ| + |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ|) /
                  Real.sqrt (Optimization.normalizingSignal φ i) :=
                div_le_div_of_nonneg_right habs hsN_pos.le
            _ = |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) +
                  |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
                ring
            _ ≤ |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) +
                  ‖ϑ i - ϑ (k - ΔT)‖ := by linarith
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib] at hsum
        simpa only [ε₂, naEps2_apply, W₂, naW2_apply] using hpe_lb.trans hsum
      have hdrift_sum : ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ ≤
          (ΔT : ℝ) * (γ * (1 - β) * W₁ + γ * W₂) := by
        calc ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖
            ≤ ∑ _i ∈ Finset.Ico (k - ΔT) k, (γ * (1 - β) * W₁ + γ * W₂) :=
              Finset.sum_le_sum fun i hi ↦ vartheta_window_drift_le φ θstar hβ₁ hγ₀ ϑ₀ θ₀ hi
          _ = (ΔT : ℝ) * (γ * (1 - β) * W₁ + γ * W₂) := by
              rw [Finset.sum_const, nsmul_eq_mul, window_card_eq hk]
      have hdiff_pos : 0 < ε₂ - γ * η * (1 - β) := by
        rw [lt_div_iff₀ (mul_pos hγ₀ h1β)] at hη_lt
        linarith [show γ * (1 - β) * η = γ * η * (1 - β) by ring]
      have hW1_scaled : (ΔT : ℝ) * γ * (1 - β) * W₁ ≤
          (ΔT : ℝ) * γ * (1 - β) * (η * ‖ϑ (k - ΔT) - θstar‖) :=
        mul_le_mul_of_nonneg_left h1a.le (by positivity)
      have hW2_lin : (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) * ‖ϑ (k - ΔT) - θstar‖ ≤
          (1 + γ * (ΔT : ℝ)) * W₂ := by
        linarith [show (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) * ‖ϑ (k - ΔT) - θstar‖ =
          (ΔT : ℝ) * ε₂ * ‖ϑ (k - ΔT) - θstar‖ -
            (ΔT : ℝ) * γ * (1 - β) * (η * ‖ϑ (k - ΔT) - θstar‖) by ring,
          show (ΔT : ℝ) * (γ * (1 - β) * W₁ + γ * W₂) =
            (ΔT : ℝ) * γ * (1 - β) * W₁ + (γ * (ΔT : ℝ)) * W₂ by ring,
          show (1 + γ * (ΔT : ℝ)) * W₂ = W₂ + (γ * (ΔT : ℝ)) * W₂ by ring]
      have hW2_lb : (ΔT : ℝ) / (1 + γ * (ΔT : ℝ)) * (ε₂ - γ * η * (1 - β)) *
          ‖ϑ (k - ΔT) - θstar‖ ≤ W₂ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [show (1 + γ * (ΔT : ℝ)) * W₂ = W₂ * (1 + γ * (ΔT : ℝ)) by ring]
      have hW2_sq : ((ΔT : ℝ) / (1 + γ * (ΔT : ℝ)) * (ε₂ - γ * η * (1 - β)) *
          ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤ W₂ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hW2_lb 2
      have hsub : V k - V (k - ΔT) ≤ -naMu2 ΔT β γ ε₂ lam η * V (k - ΔT) := by
        rw [naMu2_apply]
        calc V k - V (k - ΔT)
            ≤ -naC4 / (ΔT : ℝ) * W₂ ^ 2 := hub2
          _ ≤ -naC4 / (ΔT : ℝ) *
                ((ΔT : ℝ) / (1 + γ * (ΔT : ℝ)) * (ε₂ - γ * η * (1 - β)) *
                  ‖ϑ (k - ΔT) - θstar‖) ^ 2 :=
              neg_div_mul_antitone hc4.le hΔT_pos.le hW2_sq
          _ = -(naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2) / (1 + γ * (ΔT : ℝ)) ^ 2 *
                ‖ϑ (k - ΔT) - θstar‖ ^ 2 := by field_simp [hΔT_pos.ne']
          _ ≤ -(naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2) / (1 + γ * (ΔT : ℝ)) ^ 2 *
                (lam * γ * V (k - ΔT)) :=
              neg_div_mul_antitone (by positivity) (by positivity) hcase
          _ = -(naC4 * (ΔT : ℝ) * (ε₂ - γ * η * (1 - β)) ^ 2 * lam * γ /
                (1 + γ * (ΔT : ℝ)) ^ 2) * V (k - ΔT) := by ring
      have hμ_mul : μ * V (k - ΔT) ≤ naMu2 ΔT β γ ε₂ lam η * V (k - ΔT) :=
        mul_le_mul_of_nonneg_right hμ2 hV_nonneg
      linarith [show (1 - μ) * V (k - ΔT) = V (k - ΔT) - μ * V (k - ΔT) by ring]
  · -- Case 2: ‖ϑ (k - ΔT) - θstar‖ ^ 2 < lam * γ * V (k - ΔT)
    push Not at hcase
    have hdiff_lb : (1 - lam) * γ * V (k - ΔT) ≤ ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
      have hV_eq : V (k - ΔT) =
          (1 / γ) * ‖ϑ (k - ΔT) - θstar‖ ^ 2 + (1 / γ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 :=
        naLyapunov_apply θstar γ (traj (k - ΔT))
      have hmul : γ * V (k - ΔT) =
          ‖ϑ (k - ΔT) - θstar‖ ^ 2 + ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
        calc γ * V (k - ΔT)
            = γ * ((1 / γ) * ‖ϑ (k - ΔT) - θstar‖ ^ 2 +
                (1 / γ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2) := by rw [hV_eq]
          _ = ‖ϑ (k - ΔT) - θstar‖ ^ 2 + ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
              field_simp [hγ₀.ne']
      linarith [show (1 - lam) * γ * V (k - ΔT) = γ * V (k - ΔT) - lam * γ * V (k - ΔT) by ring]
    by_cases h2a : ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤ W₂
    · -- Case 2(a)
      have hsq : (ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) ^ 2 ≤ W₂ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hζ₀.le (norm_nonneg _)) h2a 2
      have hsub : V k - V (k - ΔT) ≤ -naMu3 ΔT γ lam ζ * V (k - ΔT) := by
        rw [naMu3_apply]
        calc V k - V (k - ΔT)
            ≤ -naC4 / (ΔT : ℝ) * W₂ ^ 2 := hub2
          _ ≤ -naC4 / (ΔT : ℝ) * (ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) ^ 2 :=
              neg_div_mul_antitone hc4.le hΔT_pos.le hsq
          _ = -(naC4 * ζ ^ 2) / (ΔT : ℝ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by ring
          _ ≤ -(naC4 * ζ ^ 2) / (ΔT : ℝ) * ((1 - lam) * γ * V (k - ΔT)) :=
              neg_div_mul_antitone (by positivity) hΔT_pos.le hdiff_lb
          _ = -(naC4 * γ * ζ ^ 2 * (1 - lam) / (ΔT : ℝ)) * V (k - ΔT) := by ring
      have hμ_mul : μ * V (k - ΔT) ≤ naMu3 ΔT γ lam ζ * V (k - ΔT) :=
        mul_le_mul_of_nonneg_right hμ3 hV_nonneg
      linarith [show (1 - μ) * V (k - ΔT) = V (k - ΔT) - μ * V (k - ΔT) by ring]
    · -- Case 2(b)
      push Not at h2a
      have hW3_le := naW3_le_sum φ θstar hβ₀ hγ₀ (by linarith) ϑ₀ θ₀ k ΔT
      dsimp only at hW3_le
      have hterm_w1 : ∀ i ∈ Finset.Ico (k - ΔT) k,
          ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤
            ‖nesterovBarTheta φ θstar β γ i (θ i) - ϑ i‖ +
              ‖ϑ i - ϑ (k - ΔT)‖ + ‖θ i - θ (k - ΔT)‖ +
              γ * β * ‖(predError φ θstar (θ i) i / Optimization.normalizingSignal φ i) • φ i‖ := by
        intro i _
        set θBari : E := nesterovBarTheta φ θstar β γ i (θ i)
        set N : ℝ := Optimization.normalizingSignal φ i
        have hvec : θ (k - ΔT) - ϑ (k - ΔT) =
            (θBari - ϑ i) + (ϑ i - ϑ (k - ΔT)) - (θ i - θ (k - ΔT)) +
              (γ * β) • ((predError φ θstar (θ i) i / N) • φ i) := by
          simp only [θBari, nesterovBarTheta_apply, sqLossGrad_apply, N, smul_smul]
          have hmul : (γ * β) * (predError φ θstar (θ i) i / N) =
              γ * β / N * predError φ θstar (θ i) i := by ring
          rw [hmul]
          abel
        rw [hvec]
        calc ‖(θBari - ϑ i) + (ϑ i - ϑ (k - ΔT)) - (θ i - θ (k - ΔT)) +
              (γ * β) • ((predError φ θstar (θ i) i / N) • φ i)‖
            ≤ ‖(θBari - ϑ i) + (ϑ i - ϑ (k - ΔT)) - (θ i - θ (k - ΔT))‖ +
                ‖(γ * β) • ((predError φ θstar (θ i) i / N) • φ i)‖ := norm_add_le _ _
          _ ≤ ‖(θBari - ϑ i) + (ϑ i - ϑ (k - ΔT))‖ + ‖θ i - θ (k - ΔT)‖ +
                ‖(γ * β) • ((predError φ θstar (θ i) i / N) • φ i)‖ := by
              linarith [norm_sub_le ((θBari - ϑ i) + (ϑ i - ϑ (k - ΔT))) (θ i - θ (k - ΔT))]
          _ ≤ ‖θBari - ϑ i‖ + ‖ϑ i - ϑ (k - ΔT)‖ + ‖θ i - θ (k - ΔT)‖ +
                γ * β * ‖(predError φ θstar (θ i) i / N) • φ i‖ := by
              rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hγ₀.le hβ₀.le)]
              linarith [norm_add_le (θBari - ϑ i) (ϑ i - ϑ (k - ΔT))]
      have hsum_w1 : (ΔT : ℝ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤
          W₁ + ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ +
            ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - θ (k - ΔT)‖ + γ * β * W₃ := by
        have hs := Finset.sum_le_sum hterm_w1
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum] at hs
        rw [window_card_eq hk] at hs
        dsimp only [W₁, W₃]
        rw [naW1_apply, naW3_apply]
        linarith
      have hdrift_ϑ : ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ ≤
          (ΔT : ℝ) * (γ * (1 - β) * W₁ + γ * W₂) := by
        calc ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖
            ≤ ∑ _i ∈ Finset.Ico (k - ΔT) k, (γ * (1 - β) * W₁ + γ * W₂) :=
              Finset.sum_le_sum fun i hi ↦ vartheta_window_drift_le φ θstar hβ₁ hγ₀ ϑ₀ θ₀ hi
          _ = (ΔT : ℝ) * (γ * (1 - β) * W₁ + γ * W₂) := by
              rw [Finset.sum_const, nsmul_eq_mul, window_card_eq hk]
      have hdrift_θ : ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - θ (k - ΔT)‖ ≤
          (ΔT : ℝ) * (β * W₁ + γ * β * W₃) := by
        calc ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - θ (k - ΔT)‖
            ≤ ∑ _i ∈ Finset.Ico (k - ΔT) k, (β * W₁ + γ * β * W₃) :=
              Finset.sum_le_sum fun i hi ↦ theta_window_drift_le φ θstar hβ₀ hγ₀ ϑ₀ θ₀ hi
          _ = (ΔT : ℝ) * (β * W₁ + γ * β * W₃) := by
              rw [Finset.sum_const, nsmul_eq_mul, window_card_eq hk]
      set D : ℝ := 1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ) +
        γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β))
      set Nxi : ℝ := (ΔT : ℝ) - γ * ζ * (ΔT : ℝ) - ζ * γ * β * (1 + (ΔT : ℝ)) / (1 - γ * β)
      have hD_pos : 0 < D := by
        have h1 : 0 < γ * (1 - β) * (ΔT : ℝ) := mul_pos (mul_pos hγ₀ h1β) hΔT_pos
        have h2 : 0 < β * (ΔT : ℝ) := mul_pos hβ₀ hΔT_pos
        have h3 : 0 < γ * β * ((1 + (ΔT : ℝ)) / (1 - γ * β)) :=
          mul_pos (mul_pos hγ₀ hβ₀) (div_pos (by linarith) h1γβ)
        dsimp only [D]
        linarith
      have hxi_pos : 0 < naXi ΔT β γ ζ := naXi_pos hΔT hβ₀ hβ₁ hγ₀ hγ_le hζ_lt
      have hW3_fac_nonneg : 0 ≤ γ * β * (1 + (ΔT : ℝ)) := by positivity
      have hW2_fac_nonneg : 0 ≤ γ * (ΔT : ℝ) + γ * β * (1 + (ΔT : ℝ)) * (1 / (1 - γ * β)) := by
        have : 0 < 1 - γ * β := h1γβ
        positivity
      have hD_W1 : Nxi * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤ D * W₁ := by
        have hcomb1 : (ΔT : ℝ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤
            (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ)) * W₁ +
              γ * (ΔT : ℝ) * W₂ + γ * β * (1 + (ΔT : ℝ)) * W₃ := by linarith
        have hcomb2 : γ * β * (1 + (ΔT : ℝ)) * W₃ ≤
            γ * β * (1 + (ΔT : ℝ)) * ((1 / (1 - γ * β)) * (W₁ + W₂)) :=
          mul_le_mul_of_nonneg_left hW3_le hW3_fac_nonneg
        have hcomb3 : (γ * (ΔT : ℝ) + γ * β * (1 + (ΔT : ℝ)) * (1 / (1 - γ * β))) * W₂ ≤
            (γ * (ΔT : ℝ) + γ * β * (1 + (ΔT : ℝ)) * (1 / (1 - γ * β))) *
              (ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) :=
          mul_le_mul_of_nonneg_left h2a.le hW2_fac_nonneg
        have hid1 : D * W₁ = (1 + γ * (1 - β) * (ΔT : ℝ) + β * (ΔT : ℝ)) * W₁ +
            γ * β * (1 + (ΔT : ℝ)) * ((1 / (1 - γ * β)) * W₁) := by dsimp only [D]; ring
        have hid2 : Nxi * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ =
            (ΔT : ℝ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ -
              (γ * (ΔT : ℝ) + γ * β * (1 + (ΔT : ℝ)) * (1 / (1 - γ * β))) *
                (ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) := by dsimp only [Nxi]; ring
        linarith
      have hW1_lb : naXi ΔT β γ ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤ W₁ := by
        have hxi_eq : naXi ΔT β γ ζ = Nxi / D := naXi_apply ΔT β γ ζ
        rw [hxi_eq, div_mul_eq_mul_div, div_le_iff₀ hD_pos]
        linarith
      have hW1_sq : (naXi ΔT β γ ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) ^ 2 ≤ W₁ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hxi_pos.le (norm_nonneg _)) hW1_lb 2
      have hsub : V k - V (k - ΔT) ≤ -naMu4 ΔT β γ lam ζ * V (k - ΔT) := by
        rw [naMu4_apply]
        calc V k - V (k - ΔT)
            ≤ -naC3 / (ΔT : ℝ) * W₁ ^ 2 := hub1
          _ ≤ -naC3 / (ΔT : ℝ) * (naXi ΔT β γ ζ * ‖θ (k - ΔT) - ϑ (k - ΔT)‖) ^ 2 :=
              neg_div_mul_antitone hc3.le hΔT_pos.le hW1_sq
          _ = -(naC3 * naXi ΔT β γ ζ ^ 2) / (ΔT : ℝ) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by ring
          _ ≤ -(naC3 * naXi ΔT β γ ζ ^ 2) / (ΔT : ℝ) * ((1 - lam) * γ * V (k - ΔT)) :=
              neg_div_mul_antitone (by positivity) hΔT_pos.le hdiff_lb
          _ = -(naC3 * naXi ΔT β γ ζ ^ 2 * (1 - lam) * γ / (ΔT : ℝ)) * V (k - ΔT) := by ring
      have hμ_mul : μ * V (k - ΔT) ≤ naMu4 ΔT β γ lam ζ * V (k - ΔT) :=
        mul_le_mul_of_nonneg_right hμ4 hV_nonneg
      linarith [show (1 - μ) * V (k - ΔT) = V (k - ΔT) - μ * V (k - ΔT) by ring]

/-- **Theorem 2**: Under persistent excitation
`Optimization.IsPersistentlyExciting φ ΔT ε` with bounded regressors `Memℓp φ ∞` and step sizes
`0 < β < 1`, `0 < γ ≤ β * (2 - β) / (8 + β ^ 2)`, `0 < λ < 1`, `0 < η < ε₂ / (γ * (1 - β))`, and
the sharp bound `0 < ζ < ΔT * (1 - γ * β) / (γ * (ΔT * (1 + β - γ * β) + β))`, the Nesterov
acceleration high-order tuner produces uniformly bounded error trajectories `ϑ_k - θ^* ∈ ℓ^∞` and
`θ_k - ϑ_k ∈ ℓ^∞` and achieves exponential Lyapunov convergence
`V_k ≤ exp(-μ * ⌊k / ΔT⌋) * V_0`. -/
theorem nesterov_bounded_and_exp_convergence
    {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η ζ : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε)
    (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : η < naEps2 φ ε / (γ * (1 - β)))
    (hζ₀ : 0 < ζ)
    (hζ_lt : ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β)))
    (θstar ϑ₀ θ₀ : E) :
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1 - θstar) ∞ ∧
    Memℓp (fun k ↦ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
      (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k).1) ∞ ∧
    0 < naMu ΔT β γ (naEps2 φ ε) lam η ζ ∧
    ∀ k : ℕ, naLyapunov θstar γ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ k) ≤
      Real.exp (-naMu ΔT β γ (naEps2 φ ε) lam η ζ *
        (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) *
        naLyapunov θstar γ (ϑ₀, θ₀) := by
  obtain ⟨hbdd1, hbdd2⟩ :=
    nesterovTrajectory_lyapunov_memℓp_infty φ θstar hβ₀ hβ₁ hγ₀ hγ_le ϑ₀ θ₀
  refine ⟨hbdd1, hbdd2,
    naMu_pos hpe.pos_window hβ₀ hβ₁ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt hζ₀ hζ_lt, fun k ↦ ?_⟩
  simpa only [nesterovTrajectory_zero] using
    Optimization.block_linear_descent_le_exp_floor hpe.pos_window
      (fun j ↦ naLyapunov_nonneg θstar hγ₀ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ j))
      (nesterovTrajectory_lyapunov_antitone φ θstar hβ₀ hβ₁ hγ₀ hγ_le ϑ₀ θ₀)
      (fun j hj ↦ nesterovTrajectory_window_contraction hpe hφ hβ₀ hβ₁ hγ₀ hγ_le
        hlam₁ hη₀ hη_lt hζ₀ hζ_lt θstar ϑ₀ θ₀ hj) k

/-- Exponential squared-norm convergence of the parameter estimation error `θ̃_k = θ_k - θ^*`
along the Nesterov acceleration trajectory under the hypotheses of
`Papers.arxiv_2203_16438.nesterov_bounded_and_exp_convergence`. -/
theorem nesterov_paramError_exp_bound
    {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η ζ : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε)
    (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / (8 + β ^ 2))
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : η < naEps2 φ ε / (γ * (1 - β)))
    (hζ₀ : 0 < ζ)
    (hζ_lt : ζ < (ΔT : ℝ) * (1 - γ * β) / (γ * ((ΔT : ℝ) * (1 + β - γ * β) + β)))
    (θstar ϑ₀ θ₀ : E) (k : ℕ) :
    ‖paramError θstar (fun j ↦ (nesterovTrajectory φ θstar β γ ϑ₀ θ₀ j).2) k‖ ^ 2 ≤
      2 * γ * Real.exp (-naMu ΔT β γ (naEps2 φ ε) lam η ζ *
        (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) *
        naLyapunov θstar γ (ϑ₀, θ₀) := by
  set traj := nesterovTrajectory φ θstar β γ ϑ₀ θ₀
  have hhexp := (nesterov_bounded_and_exp_convergence hpe hφ hβ₀ hβ₁ hγ₀ hγ_le
    hlam₀ hlam₁ hη₀ hη_lt hζ₀ hζ_lt θstar ϑ₀ θ₀).2.2.2 k
  have hdecomp : paramError θstar (fun j ↦ (traj j).2) k =
      ((traj k).2 - (traj k).1) + ((traj k).1 - θstar) := by rw [paramError_apply]; abel
  have hnorm_sq : ‖paramError θstar (fun j ↦ (traj j).2) k‖ ^ 2 ≤
      2 * γ * naLyapunov θstar γ (traj k) := by
    rw [hdecomp, naLyapunov_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le ((traj k).2 - (traj k).1) ((traj k).1 - θstar)) 2
    have hcancel : 2 * γ * ((1 / γ) * ‖(traj k).1 - θstar‖ ^ 2 +
        (1 / γ) * ‖(traj k).2 - (traj k).1‖ ^ 2) =
        2 * ‖(traj k).1 - θstar‖ ^ 2 + 2 * ‖(traj k).2 - (traj k).1‖ ^ 2 := by
      field_simp [hγ₀.ne']
    linarith [sq_nonneg (‖(traj k).2 - (traj k).1‖ - ‖(traj k).1 - θstar‖),
      show (‖(traj k).2 - (traj k).1‖ + ‖(traj k).1 - θstar‖) ^ 2 +
        (‖(traj k).2 - (traj k).1‖ - ‖(traj k).1 - θstar‖) ^ 2 =
        2 * ‖(traj k).1 - θstar‖ ^ 2 + 2 * ‖(traj k).2 - (traj k).1‖ ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hhexp (by positivity : 0 ≤ 2 * γ)
  linarith [show 2 * γ * (Real.exp (-naMu ΔT β γ (naEps2 φ ε) lam η ζ *
      (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * naLyapunov θstar γ (ϑ₀, θ₀)) =
    2 * γ * Real.exp (-naMu ΔT β γ (naEps2 φ ε) lam η ζ *
      (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * naLyapunov θstar γ (ϑ₀, θ₀) by ring]

end WindowContraction

end Papers.arxiv_2203_16438
