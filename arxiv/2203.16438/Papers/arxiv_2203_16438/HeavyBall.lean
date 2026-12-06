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
# Accelerated Learning with the Heavy Ball High-Order Tuner

This module formalizes Section 3 (*Main Result 1: Accelerated Learning with Heavy Ball Method*,
`main.tex:169-345`) of Yingnan Cui and Anuradha M. Annaswamy, "Accelerated Performance and
Accelerated Learning with Discrete-Time High-Order Tuners" (`arXiv:2203.16438`), covering the
second-order momentum recurrence and its coupled first-order high-order tuner state-space
realization, the quadratic Lyapunov function, one-step dissipation, window-sum contraction under
persistent excitation, and boundedness plus exponential convergence.

## Main declarations

- **Heavy Ball high-order tuner algorithms**: `Papers.arxiv_2203_16438.hbMomentumStep`,
  `Papers.arxiv_2203_16438.hbMomentumStep_def`, `Papers.arxiv_2203_16438.hbMomentumStep_apply`,
  `Papers.arxiv_2203_16438.hbStep`, `Papers.arxiv_2203_16438.hbStep_def`,
  `Papers.arxiv_2203_16438.hbStep_fst`, `Papers.arxiv_2203_16438.hbStep_snd`,
  `Papers.arxiv_2203_16438.hbTrajectory`, `Papers.arxiv_2203_16438.hbTrajectory_zero`,
  `Papers.arxiv_2203_16438.hbTrajectory_succ`,
  `Papers.arxiv_2203_16438.hbTrajectory_fst_succ`,
  `Papers.arxiv_2203_16438.hbTrajectory_snd_succ`,
  `Papers.arxiv_2203_16438.hbTrajectory_second_order_eq`,
  `Papers.arxiv_2203_16438.hbTrajectory_second_order_eq_momentumStep`.
- **Lyapunov function and step-size constants**: `Papers.arxiv_2203_16438.htLyapunov`,
  `Papers.arxiv_2203_16438.htLyapunov_def`, `Papers.arxiv_2203_16438.htLyapunov_apply`,
  `Papers.arxiv_2203_16438.htLyapunov_nonneg`,
  `Papers.arxiv_2203_16438.norm_sub_sq_le_gamma_mul_htLyapunov`,
  `Papers.arxiv_2203_16438.norm_diff_sq_le_gamma_mul_htLyapunov`,
  `Papers.arxiv_2203_16438.hbC1`, `Papers.arxiv_2203_16438.hbC1_def`,
  `Papers.arxiv_2203_16438.hbC2`, `Papers.arxiv_2203_16438.hbC2_def`,
  `Papers.arxiv_2203_16438.hbEps1`, `Papers.arxiv_2203_16438.hbEps1_def`,
  `Papers.arxiv_2203_16438.hbEps1_apply`, `Papers.arxiv_2203_16438.hbEps1_pos`,
  `Papers.arxiv_2203_16438.hbMu1`, `Papers.arxiv_2203_16438.hbMu1_def`,
  `Papers.arxiv_2203_16438.hbMu1_apply`, `Papers.arxiv_2203_16438.hbMu2`,
  `Papers.arxiv_2203_16438.hbMu2_def`, `Papers.arxiv_2203_16438.hbMu2_apply`,
  `Papers.arxiv_2203_16438.hbMu3`, `Papers.arxiv_2203_16438.hbMu3_def`,
  `Papers.arxiv_2203_16438.hbMu3_apply`, `Papers.arxiv_2203_16438.hbMu`,
  `Papers.arxiv_2203_16438.hbMu_def`, `Papers.arxiv_2203_16438.hbMu_apply`,
  `Papers.arxiv_2203_16438.hb_eta_cond_iff_div`,
  `Papers.arxiv_2203_16438.hbMu_pos`, `Papers.arxiv_2203_16438.hbMu_lt_one`.
- **One-step dissipation, window contraction, and convergence**:
  `Papers.arxiv_2203_16438.hbStep_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.hbStep_lyapunov_le`,
  `Papers.arxiv_2203_16438.hbTrajectory_lyapunov_antitone`,
  `Papers.arxiv_2203_16438.hbW1`, `Papers.arxiv_2203_16438.hbW1_def`,
  `Papers.arxiv_2203_16438.hbW1_apply`, `Papers.arxiv_2203_16438.hbW2`,
  `Papers.arxiv_2203_16438.hbW2_def`, `Papers.arxiv_2203_16438.hbW2_apply`,
  `Papers.arxiv_2203_16438.hbTrajectory_window_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.hbTrajectory_window_contraction`,
  `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence`,
  `Papers.arxiv_2203_16438.heavyBall_paramError_memℓp_infty`,
  `Papers.arxiv_2203_16438.heavyBall_paramError_exp_bound`.

## Source correspondence

Anchored to `main.tex`:

- `Eq. (10)` (`main.tex:172-175`): `Papers.arxiv_2203_16438.hbMomentumStep`.
- `Eq. (11)` (`main.tex:177-183`): `Papers.arxiv_2203_16438.hbStep`,
  `Papers.arxiv_2203_16438.hbTrajectory`, `Papers.arxiv_2203_16438.hbTrajectory_second_order_eq`,
  and `Papers.arxiv_2203_16438.hbTrajectory_second_order_eq_momentumStep`.
- `Eq. (12)` (`main.tex:185-188`): `Papers.arxiv_2203_16438.htLyapunov` and its nonnegativity
  and component norm bounds.
- `Eqs. (13)–(15)` (`main.tex:191-221`):
  `Papers.arxiv_2203_16438.hbC1`, `Papers.arxiv_2203_16438.hbC2`,
  `Papers.arxiv_2203_16438.hbEps1`, `Papers.arxiv_2203_16438.hbMu1`,
  `Papers.arxiv_2203_16438.hbMu2`, `Papers.arxiv_2203_16438.hbMu3`,
  `Papers.arxiv_2203_16438.hbMu`, and `Papers.arxiv_2203_16438.hb_eta_cond_iff_div`.
- `Theorem 3.1` and `Eqs. (16)–(21)` (`main.tex:223-342`):
  `Papers.arxiv_2203_16438.hbStep_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.hbTrajectory_window_lyapunov_sub_le`,
  `Papers.arxiv_2203_16438.hbTrajectory_window_contraction`,
  `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence`, and
  `Papers.arxiv_2203_16438.heavyBall_paramError_exp_bound`.

## Formalization Notes

1. `Theorem 3.1` (`main.tex:196, 223-227`) writes `\epsilon_1 = \epsilon / \max_k \{ \sqrt{N_k} \}`,
   implicitly assuming bounded regressors (`\phi \in \ell^\infty`, matching BIBO stability in
   Section 2, `main.tex:116`). The formalization states `Memℓp φ ∞` explicitly and uses
   `sSup` (`Optimization.supSqrtNormalizingSignal`) in place of `max_k`.
2. `Eq. (14)` (`main.tex:203`) writes `0 < \eta < \epsilon_1 / (\gamma |1 - \beta|)`;
   `Papers.arxiv_2203_16438.heavyBall_bounded_and_exp_convergence` uses the equivalent
   division-free inequality `γ * η * |1 - β| < hbEps1 φ ε` so that `β = 1` (permitted by
   `0 < β < 2`) remains valid (`Papers.arxiv_2203_16438.hb_eta_cond_iff_div` establishes
   equivalence for all `β ≠ 1`).
-/

public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2203_16438

/-! ### 1. Heavy Ball high-order tuner algorithms -/

section HeavyBallAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Heavy Ball momentum update
`θCurr - (γBar / normalizingSignal φ k) • sqLossGrad φ θstar k θCurr + βBar • (θCurr - θPrev)`. -/
@[nolint defsWithUnderscore]
noncomputable def hbMomentumStep (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) : E :=
  θCurr - (γBar / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θCurr +
    βBar • (θCurr - θPrev)

/-- Definitional equality for `Papers.arxiv_2203_16438.hbMomentumStep`. -/
theorem hbMomentumStep_def (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) :
    hbMomentumStep φ θstar γBar βBar k θCurr θPrev =
      θCurr - (γBar / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θCurr +
        βBar • (θCurr - θPrev) := by
  rfl

@[simp, grind =]
theorem hbMomentumStep_apply (φ : ℕ → E) (θstar : E) (γBar βBar : ℝ) (k : ℕ)
    (θCurr θPrev : E) :
    hbMomentumStep φ θstar γBar βBar k θCurr θPrev =
      θCurr - (γBar / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θCurr +
        βBar • (θCurr - θPrev) := by
  rfl

/-- Coupled first-order Heavy Ball high-order tuner step on state `(ϑ, θ) : E × E`:
first updates `θNext = θ - β • (θ - ϑ)` and then updates
`ϑNext = ϑ - (γ / normalizingSignal φ k) • sqLossGrad φ θstar k θNext`. -/
@[nolint defsWithUnderscore]
noncomputable def hbStep (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) : E × E :=
  let θNext := p.2 - β • (p.2 - p.1)
  let ϑNext := p.1 - (γ / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θNext
  (ϑNext, θNext)

/-- Definitional equality for `Papers.arxiv_2203_16438.hbStep`. -/
theorem hbStep_def (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    hbStep φ θstar β γ k p =
      let θNext := p.2 - β • (p.2 - p.1)
      let ϑNext := p.1 - (γ / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θNext
      (ϑNext, θNext) := by
  rfl

@[simp, grind =]
theorem hbStep_fst (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    (hbStep φ θstar β γ k p).1 =
      p.1 - (γ / Optimization.normalizingSignal φ k) •
        sqLossGrad φ θstar k (p.2 - β • (p.2 - p.1)) := by
  rfl

@[simp, grind =]
theorem hbStep_snd (φ : ℕ → E) (θstar : E) (β γ : ℝ) (k : ℕ) (p : E × E) :
    (hbStep φ θstar β γ k p).2 = p.2 - β • (p.2 - p.1) := by
  rfl

/-- State trajectory `(ϑ_k, θ_k)` generated by iterating
`Papers.arxiv_2203_16438.hbStep` from initial state `(ϑ₀, θ₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def hbTrajectory (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) : ℕ → E × E
  | 0 => (ϑ₀, θ₀)
  | k + 1 => hbStep φ θstar β γ k (hbTrajectory φ θstar β γ ϑ₀ θ₀ k)

@[simp, grind =]
theorem hbTrajectory_zero (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) :
    hbTrajectory φ θstar β γ ϑ₀ θ₀ 0 = (ϑ₀, θ₀) := by
  rfl

@[simp, grind =]
theorem hbTrajectory_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1) =
      hbStep φ θstar β γ k (hbTrajectory φ θstar β γ ϑ₀ θ₀ k) := by
  rfl

@[grind =]
theorem hbTrajectory_fst_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).1 =
      (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1 -
        (γ / Optimization.normalizingSignal φ k) •
          sqLossGrad φ θstar k (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).2 := by
  rfl

@[grind =]
theorem hbTrajectory_snd_succ (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).2 =
      (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
        β • ((hbTrajectory φ θstar β γ ϑ₀ θ₀ k).2 - (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1) := by
  rfl

/-- Eliminating `ϑ` from the coupled Heavy Ball trajectory yields the second-order momentum
recurrence for `θ_k` with effective learning rate `β * γ` and momentum coefficient `1 - β`. -/
theorem hbTrajectory_second_order_eq (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E) (k : ℕ) :
    let θ := fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2
    θ (k + 2) = θ (k + 1) -
      ((β * γ) / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k (θ (k + 1)) +
      (1 - β) • (θ (k + 1) - θ k) := by
  dsimp only
  set ϑk : E := (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1
  set θk : E := (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).2
  set θk1 : E := (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).2
  set g : E := sqLossGrad φ θstar k θk1
  set N : ℝ := Optimization.normalizingSignal φ k
  have hθk1 : θk1 = θk - β • (θk - ϑk) := rfl
  have hϑk1 : (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).1 = ϑk - (γ / N) • g := rfl
  have hθk2 : (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 2)).2 =
      θk1 - β • (θk1 - (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)).1) := rfl
  rw [hθk2, hϑk1, hθk1]
  simp only [smul_sub, sub_smul, one_smul, smul_smul]
  have hscalar : (β * (γ / N)) • g = ((β * γ) / N) • g := by
    congr 1
    ring
  rw [hscalar]
  module

/-- Equivalent formulation of `Papers.arxiv_2203_16438.hbTrajectory_second_order_eq` in terms
of `Papers.arxiv_2203_16438.hbMomentumStep`. -/
theorem hbTrajectory_second_order_eq_momentumStep (φ : ℕ → E) (θstar : E) (β γ : ℝ) (ϑ₀ θ₀ : E)
    (k : ℕ) :
    let θ := fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2
    θ (k + 2) = hbMomentumStep φ θstar (β * γ) (1 - β) k (θ (k + 1)) (θ k) := by
  dsimp only
  have h := hbTrajectory_second_order_eq φ θstar β γ ϑ₀ θ₀ k
  dsimp only at h
  rw [h, hbMomentumStep_apply]

end HeavyBallAlgorithm

/-! ### 2. Quadratic Lyapunov function -/

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic Lyapunov function `V(ϑ, θ) = (1 / γ) * ‖ϑ - θstar‖ ^ 2 + (1 / γ) * ‖θ - ϑ‖ ^ 2`
for the Heavy Ball high-order tuner. -/
@[nolint defsWithUnderscore]
noncomputable def htLyapunov (θstar : E) (γ : ℝ) (p : E × E) : ℝ :=
  (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_2203_16438.htLyapunov`. -/
theorem htLyapunov_def (θstar : E) (γ : ℝ) (p : E × E) :
    htLyapunov θstar γ p = (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2 := by
  rfl

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem htLyapunov_apply (θstar : E) (γ : ℝ) (p : E × E) :
    htLyapunov θstar γ p = (1 / γ) * ‖p.1 - θstar‖ ^ 2 + (1 / γ) * ‖p.2 - p.1‖ ^ 2 := by
  rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `Papers.arxiv_2203_16438.htLyapunov` for `0 < γ`. -/
theorem htLyapunov_nonneg {γ : ℝ} (hγ : 0 < γ) (θstar : E) (p : E × E) :
    0 ≤ htLyapunov θstar γ p := by
  rw [htLyapunov_apply]
  positivity

omit [InnerProductSpace ℝ E] in
/-- Upper bound on `‖p.1 - θstar‖ ^ 2` in terms of `Papers.arxiv_2203_16438.htLyapunov`. -/
theorem norm_sub_sq_le_gamma_mul_htLyapunov {γ : ℝ} (hγ : 0 < γ) (θstar : E) (p : E × E) :
    ‖p.1 - θstar‖ ^ 2 ≤ γ * htLyapunov θstar γ p := by
  rw [htLyapunov_apply]
  have h1 : γ * ((1 / γ) * ‖p.1 - θstar‖ ^ 2) = ‖p.1 - θstar‖ ^ 2 := by
    field_simp [hγ.ne']
  have h2 : 0 ≤ γ * ((1 / γ) * ‖p.2 - p.1‖ ^ 2) := by positivity
  linarith

omit [InnerProductSpace ℝ E] in
/-- Upper bound on `‖p.2 - p.1‖ ^ 2` in terms of `Papers.arxiv_2203_16438.htLyapunov`. -/
theorem norm_diff_sq_le_gamma_mul_htLyapunov {γ : ℝ} (hγ : 0 < γ) (θstar : E) (p : E × E) :
    ‖p.2 - p.1‖ ^ 2 ≤ γ * htLyapunov θstar γ p := by
  rw [htLyapunov_apply]
  have h1 : 0 ≤ γ * ((1 / γ) * ‖p.1 - θstar‖ ^ 2) := by positivity
  have h2 : γ * ((1 / γ) * ‖p.2 - p.1‖ ^ 2) = ‖p.2 - p.1‖ ^ 2 := by
    field_simp [hγ.ne']
  linarith

end Lyapunov

/-! ### 3. Dissipation constants and contraction rate parameters -/

section Parameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First Lyapunov dissipation constant `c₁ = 11 / 8`. -/
@[nolint defsWithUnderscore]
noncomputable def hbC1 : ℝ := 11 / 8

/-- Definitional equality for `Papers.arxiv_2203_16438.hbC1`. -/
theorem hbC1_def : hbC1 = 11 / 8 := by
  rfl

/-- Second Lyapunov dissipation constant `c₂ = 21 / 32`. -/
@[nolint defsWithUnderscore]
noncomputable def hbC2 : ℝ := 21 / 32

/-- Definitional equality for `Papers.arxiv_2203_16438.hbC2`. -/
theorem hbC2_def : hbC2 = 21 / 32 := by
  rfl

/-- Normalized excitation level `ε₁ = ε / supSqrtNormalizingSignal φ`. -/
@[nolint defsWithUnderscore]
noncomputable def hbEps1 (φ : ℕ → E) (ε : ℝ) : ℝ :=
  ε / Optimization.supSqrtNormalizingSignal φ

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_2203_16438.hbEps1`. -/
theorem hbEps1_def (φ : ℕ → E) (ε : ℝ) :
    hbEps1 φ ε = ε / Optimization.supSqrtNormalizingSignal φ := by
  rfl

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem hbEps1_apply (φ : ℕ → E) (ε : ℝ) :
    hbEps1 φ ε = ε / Optimization.supSqrtNormalizingSignal φ := by
  rfl

omit [InnerProductSpace ℝ E] in
/-- Positivity of `Papers.arxiv_2203_16438.hbEps1` when `Memℓp φ ∞` and `0 < ε`. -/
theorem hbEps1_pos {φ : ℕ → E} (hφ : Memℓp φ ∞) {ε : ℝ} (hε : 0 < ε) :
    0 < hbEps1 φ ε :=
  div_pos hε (Optimization.supSqrtNormalizingSignal_pos hφ)

/-- First window contraction rate `μ₁ = c₁ * λ * γ * η ^ 2 / ΔT`. -/
@[nolint defsWithUnderscore]
noncomputable def hbMu1 (ΔT : ℕ) (γ lam η : ℝ) : ℝ :=
  hbC1 * lam * γ * η ^ 2 / (ΔT : ℝ)

/-- Definitional equality for `Papers.arxiv_2203_16438.hbMu1`. -/
theorem hbMu1_def (ΔT : ℕ) (γ lam η : ℝ) :
    hbMu1 ΔT γ lam η = hbC1 * lam * γ * η ^ 2 / (ΔT : ℝ) := by
  rfl

@[simp, grind =]
theorem hbMu1_apply (ΔT : ℕ) (γ lam η : ℝ) :
    hbMu1 ΔT γ lam η = hbC1 * lam * γ * η ^ 2 / (ΔT : ℝ) := by
  rfl

/-- Second window contraction rate
`μ₂ = c₂ * ΔT * (ε₁ - γ * η * |1 - β|) ^ 2 * λ * γ / (1 + γ * ΔT) ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def hbMu2 (ΔT : ℕ) (β γ ε₁ lam η : ℝ) : ℝ :=
  hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2

/-- Definitional equality for `Papers.arxiv_2203_16438.hbMu2`. -/
theorem hbMu2_def (ΔT : ℕ) (β γ ε₁ lam η : ℝ) :
    hbMu2 ΔT β γ ε₁ lam η =
      hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2 := by
  rfl

@[simp, grind =]
theorem hbMu2_apply (ΔT : ℕ) (β γ ε₁ lam η : ℝ) :
    hbMu2 ΔT β γ ε₁ lam η =
      hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2 := by
  rfl

/-- Third window contraction rate `μ₃ = c₁ * (1 / ΔT) * (1 - λ) * γ`. -/
@[nolint defsWithUnderscore]
noncomputable def hbMu3 (ΔT : ℕ) (γ lam : ℝ) : ℝ :=
  hbC1 * (1 / (ΔT : ℝ)) * (1 - lam) * γ

/-- Definitional equality for `Papers.arxiv_2203_16438.hbMu3`. -/
theorem hbMu3_def (ΔT : ℕ) (γ lam : ℝ) :
    hbMu3 ΔT γ lam = hbC1 * (1 / (ΔT : ℝ)) * (1 - lam) * γ := by
  rfl

@[simp, grind =]
theorem hbMu3_apply (ΔT : ℕ) (γ lam : ℝ) :
    hbMu3 ΔT γ lam = hbC1 * (1 / (ΔT : ℝ)) * (1 - lam) * γ := by
  rfl

/-- Overall Heavy Ball window contraction rate `μ = min μ₁ (min μ₂ μ₃)`. -/
@[nolint defsWithUnderscore]
noncomputable def hbMu (ΔT : ℕ) (β γ ε₁ lam η : ℝ) : ℝ :=
  min (hbMu1 ΔT γ lam η) (min (hbMu2 ΔT β γ ε₁ lam η) (hbMu3 ΔT γ lam))

/-- Definitional equality for `Papers.arxiv_2203_16438.hbMu`. -/
theorem hbMu_def (ΔT : ℕ) (β γ ε₁ lam η : ℝ) :
    hbMu ΔT β γ ε₁ lam η =
      min (hbMu1 ΔT γ lam η) (min (hbMu2 ΔT β γ ε₁ lam η) (hbMu3 ΔT γ lam)) := by
  rfl

@[simp, grind =]
theorem hbMu_apply (ΔT : ℕ) (β γ ε₁ lam η : ℝ) :
    hbMu ΔT β γ ε₁ lam η =
      min (hbMu1 ΔT γ lam η) (min (hbMu2 ΔT β γ ε₁ lam η) (hbMu3 ΔT γ lam)) := by
  rfl

/-- Whenever `β ≠ 1` and `0 < γ`, the product condition `0 < η ∧ γ * η * |1 - β| < ε₁` is
equivalent to the division condition `0 < η ∧ η < ε₁ / (γ * |1 - β|)`. -/
theorem hb_eta_cond_iff_div {β γ ε₁ η : ℝ} (hβ : β ≠ 1) (hγ : 0 < γ) :
    (0 < η ∧ γ * η * |1 - β| < ε₁) ↔ (0 < η ∧ η < ε₁ / (γ * |1 - β|)) := by
  have habs : 0 < |1 - β| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hβ))
  have hden : 0 < γ * |1 - β| := mul_pos hγ habs
  rw [lt_div_iff₀ hden]
  have hmul : η * (γ * |1 - β|) = γ * η * |1 - β| := by ring
  rw [hmul]

/-- Positivity of `Papers.arxiv_2203_16438.hbMu` under the Heavy Ball parameter assumptions. -/
theorem hbMu_pos {ΔT : ℕ} (hΔT : 0 < ΔT) {β γ ε₁ lam η : ℝ} (hγ₀ : 0 < γ)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hη₀ : 0 < η) (hη_lt : γ * η * |1 - β| < ε₁) :
    0 < hbMu ΔT β γ ε₁ lam η := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hc1 : 0 < hbC1 := by norm_num [hbC1]
  have hc2 : 0 < hbC2 := by norm_num [hbC2]
  have hdiff : 0 < ε₁ - γ * η * |1 - β| := sub_pos.mpr hη_lt
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hmu1 : 0 < hbMu1 ΔT γ lam η := by
    rw [hbMu1_apply]
    positivity
  have hmu2 : 0 < hbMu2 ΔT β γ ε₁ lam η := by
    rw [hbMu2_apply]
    positivity
  have hmu3 : 0 < hbMu3 ΔT γ lam := by
    rw [hbMu3_apply]
    positivity
  rw [hbMu_apply]
  exact lt_min hmu1 (lt_min hmu2 hmu3)

/-- Strict upper bound `hbMu ΔT β γ ε₁ lam η < 1` under the Heavy Ball step-size bounds. -/
theorem hbMu_lt_one {ΔT : ℕ} (hΔT : 0 < ΔT) {β γ ε₁ lam η : ℝ} (hγ₀ : 0 < γ)
    (hγ_le : γ ≤ β * (2 - β) / 8) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    hbMu ΔT β γ ε₁ lam η < 1 := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hΔT_ge_one : (1 : ℝ) ≤ (ΔT : ℝ) := Nat.one_le_cast.mpr hΔT
  have hinv_le : 1 / (ΔT : ℝ) ≤ 1 := (div_le_one hΔT_pos).mpr hΔT_ge_one
  have hβ_prod : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  have hγ_le_eighth : γ ≤ 1 / 8 := by linarith
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam₁
  have h1lam_le : 1 - lam ≤ 1 := by linarith
  have hmu3_lt : hbMu3 ΔT γ lam < 1 := by
    rw [hbMu3_apply, hbC1]
    have hprod1 : (11 / 8 : ℝ) * (1 / (ΔT : ℝ)) ≤ 11 / 8 := by nlinarith
    have hprod2 : (11 / 8 : ℝ) * (1 / (ΔT : ℝ)) * (1 - lam) ≤ 11 / 8 := by nlinarith
    nlinarith
  rw [hbMu_apply]
  exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) hmu3_lt

end Parameters

/-! ### 4. One-step Lyapunov inequality and trajectory monotonicity -/

section OneStepLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hb_quadratic_form_nonpos {α x y : ℝ} (hα_sq : α ^ 2 ≤ 1) :
    -(35 / 32 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * α * x * y -
      ((53 / 8 : ℝ) - (9 / 4 : ℝ) * α ^ 2) * x ^ 2 ≤ 0 := by
  have h1 : 0 ≤ (35 / 32 : ℝ) * (y - (8 / 35 : ℝ) * α * x) ^ 2 := by positivity
  have h2 : 0 ≤ ((53 / 8 : ℝ) - (323 / 140 : ℝ) * α ^ 2) * x ^ 2 := by
    have hcoeff : 0 ≤ (53 / 8 : ℝ) - (323 / 140 : ℝ) * α ^ 2 := by linarith
    exact mul_nonneg hcoeff (sq_nonneg x)
  have hid :
      -(35 / 32 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * α * x * y -
        ((53 / 8 : ℝ) - (9 / 4 : ℝ) * α ^ 2) * x ^ 2 =
      -(35 / 32 : ℝ) * (y - (8 / 35 : ℝ) * α * x) ^ 2 -
        ((53 / 8 : ℝ) - (323 / 140 : ℝ) * α ^ 2) * x ^ 2 := by
    ring
  linarith

/-- One-step Lyapunov dissipation inequality for `Papers.arxiv_2203_16438.hbStep`:
for `0 < β < 2` and `0 < γ ≤ β * (2 - β) / 8`, the Lyapunov variation is bounded above by
`-hbC1 * ‖p.2 - p.1‖ ^ 2 - (hbC2 / normalizingSignal φ k) * ⟪φ k, p.1 - θstar⟫_ℝ ^ 2`. -/
theorem hbStep_lyapunov_sub_le (φ : ℕ → E) (θstar : E) {β γ : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8) (k : ℕ) (p : E × E) :
    htLyapunov θstar γ (hbStep φ θstar β γ k p) - htLyapunov θstar γ p ≤
      -hbC1 * ‖p.2 - p.1‖ ^ 2 -
        (hbC2 / Optimization.normalizingSignal φ k) * ⟪φ k, p.1 - θstar⟫_ℝ ^ 2 := by
  set N : ℝ := Optimization.normalizingSignal φ k
  have hN_ge_one : 1 ≤ N := Optimization.one_le_normalizingSignal φ k
  have hN_pos : 0 < N := Optimization.normalizingSignal_pos φ k
  set s : ℝ := ‖φ k‖ ^ 2
  have hs_nonneg : 0 ≤ s := sq_nonneg ‖φ k‖
  have hs_le_N : s ≤ N := Optimization.norm_sq_le_normalizingSignal φ k
  set d : E := p.2 - p.1
  set u : E := p.1 - θstar
  set α : ℝ := 1 - β
  set θNext : E := p.2 - β • d
  set g : E := sqLossGrad φ θstar k θNext
  set x : ℝ := ⟪φ k, d⟫_ℝ
  set y : ℝ := ⟪φ k, u⟫_ℝ
  set e : ℝ := predError φ θstar θNext k
  have hθNext_sub : θNext - θstar = α • d + u := by
    dsimp [θNext, α, d, u]
    module
  have he_eq : e = α * x + y := by
    dsimp [e]
    rw [predError_apply, hθNext_sub, inner_add_right, real_inner_smul_right]
  have hϑNext_sub : (hbStep φ θstar β γ k p).1 - θstar = u - (γ / N) • g := by
    rw [hbStep_fst]
    dsimp [u, d, g, θNext, N]
    module
  have hdiffNext : (hbStep φ θstar β γ k p).2 - (hbStep φ θstar β γ k p).1 =
      α • d + (γ / N) • g := by
    rw [hbStep_snd, hbStep_fst]
    dsimp [α, d, g, θNext, N]
    module
  have hterm1 : (1 / γ) * ‖(hbStep φ θstar β γ k p).1 - θstar‖ ^ 2 - (1 / γ) * ‖u‖ ^ 2 =
      -(2 / N) * ⟪u, g⟫_ℝ + (γ / N ^ 2) * ‖g‖ ^ 2 := by
    rw [hϑNext_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp [hγ₀.ne', hN_pos.ne']
    ring
  have hterm2 : (1 / γ) * ‖(hbStep φ θstar β γ k p).2 - (hbStep φ θstar β γ k p).1‖ ^ 2 -
      (1 / γ) * ‖d‖ ^ 2 =
      ((α ^ 2 - 1) / γ) * ‖d‖ ^ 2 + (2 * α / N) * ⟪d, g⟫_ℝ + (γ / N ^ 2) * ‖g‖ ^ 2 := by
    rw [hdiffNext, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hγ₀.ne', hN_pos.ne']
    ring
  have hinner_ug : ⟪u, g⟫_ℝ = ⟪θNext - θstar, g⟫_ℝ - α * ⟪d, g⟫_ℝ := by
    have hu_eq : u = (θNext - θstar) - α • d := by
      rw [hθNext_sub]
      module
    rw [hu_eq, inner_sub_left, real_inner_smul_left]
  have hinner_θg : ⟪θNext - θstar, g⟫_ℝ = e ^ 2 := inner_sub_sqLossGrad φ θstar k θNext
  have hinner_dg : ⟪d, g⟫_ℝ = e * x := by
    rw [show g = e • φ k from sqLossGrad_apply φ θstar k θNext, real_inner_smul_right,
      real_inner_comm]
  have hnorm_g : ‖g‖ ^ 2 = s * e ^ 2 := norm_sqLossGrad_sq φ θstar k θNext
  have hΔV : htLyapunov θstar γ (hbStep φ θstar β γ k p) - htLyapunov θstar γ p =
      -(β * (2 - β) / γ) * ‖d‖ ^ 2 - (2 * (1 - γ * s / N) / N) * e ^ 2 +
        (4 * α / N) * (e * x) := by
    rw [htLyapunov_apply, htLyapunov_apply]
    have hsplit : (1 / γ) * ‖(hbStep φ θstar β γ k p).1 - θstar‖ ^ 2 +
        (1 / γ) * ‖(hbStep φ θstar β γ k p).2 - (hbStep φ θstar β γ k p).1‖ ^ 2 -
        ((1 / γ) * ‖u‖ ^ 2 + (1 / γ) * ‖d‖ ^ 2) =
        ((1 / γ) * ‖(hbStep φ θstar β γ k p).1 - θstar‖ ^ 2 - (1 / γ) * ‖u‖ ^ 2) +
        ((1 / γ) * ‖(hbStep φ θstar β γ k p).2 - (hbStep φ θstar β γ k p).1‖ ^ 2 -
          (1 / γ) * ‖d‖ ^ 2) := by ring
    rw [hsplit, hterm1, hterm2, hinner_ug, hinner_θg, hinner_dg, hnorm_g]
    have hα_id : α ^ 2 - 1 = -(β * (2 - β)) := by
      dsimp [α]
      ring
    rw [hα_id]
    field_simp [hγ₀.ne', hN_pos.ne']
    ring
  have hβ_prod_pos : 0 < β * (2 - β) := mul_pos hβ₀ (sub_pos.mpr hβ₂)
  have hβ_prod_le_one : β * (2 - β) ≤ 1 := by nlinarith [sq_nonneg (β - 1)]
  have hγ_le_eighth : γ ≤ 1 / 8 := by linarith
  have h_eight_le : 8 ≤ β * (2 - β) / γ := by
    rw [le_div_iff₀ hγ₀]
    linarith
  have hγs_le_N : γ * s ≤ (1 / 8) * N := by
    calc γ * s ≤ (1 / 8) * s := mul_le_mul_of_nonneg_right hγ_le_eighth hs_nonneg
      _ ≤ (1 / 8) * N := mul_le_mul_of_nonneg_left hs_le_N (by norm_num)
  have hx_sq_le : x ^ 2 ≤ N * ‖d‖ ^ 2 := by
    have hcs : |x| ≤ ‖φ k‖ * ‖d‖ := abs_real_inner_le_norm (φ k) d
    have hsq : x ^ 2 ≤ s * ‖d‖ ^ 2 := by
      rw [← sq_abs]
      calc |x| ^ 2 ≤ (‖φ k‖ * ‖d‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hcs 2
        _ = s * ‖d‖ ^ 2 := by
          dsimp [s]
          ring
    exact hsq.trans (mul_le_mul_of_nonneg_right hs_le_N (sq_nonneg ‖d‖))
  have hα_sq_le : α ^ 2 ≤ 1 := by
    have hα_eq : α ^ 2 = 1 - β * (2 - β) := by
      dsimp [α]
      ring
    linarith
  have hquad := hb_quadratic_form_nonpos (x := x) (y := y) hα_sq_le
  have h_e_bound : -(2 * (1 - γ * s / N) / N) * e ^ 2 ≤ -(7 / (4 * N)) * e ^ 2 := by
    have hcoeff : 7 / (4 * N) ≤ 2 * (1 - γ * s / N) / N := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      have hid_lhs : 2 * (1 - γ * s / N) * (4 * N) = 8 * N - 8 * (γ * s) := by
        field_simp [hN_pos.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)
    linarith
  have h_d_bound : -(β * (2 - β) / γ) * ‖d‖ ^ 2 ≤
      -hbC1 * ‖d‖ ^ 2 - ((53 / 8 : ℝ) / N) * x ^ 2 := by
    have hd1 : -(β * (2 - β) / γ) * ‖d‖ ^ 2 ≤ -8 * ‖d‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_eight_le (sq_nonneg ‖d‖)
      linarith
    have hd2 : ((53 / 8 : ℝ) / N) * x ^ 2 ≤ (53 / 8 : ℝ) * ‖d‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      have := mul_le_mul_of_nonneg_left hx_sq_le (show (0 : ℝ) ≤ 53 / 8 by norm_num)
      linarith [show (53 / 8 : ℝ) * (N * ‖d‖ ^ 2) = (53 / 8 : ℝ) * ‖d‖ ^ 2 * N by ring]
    rw [hbC1]
    linarith
  have h_alg : -(7 / (4 * N)) * e ^ 2 + (4 * α / N) * (e * x) - ((53 / 8 : ℝ) / N) * x ^ 2 +
      (hbC2 / N) * y ^ 2 =
      (1 / N) * (-(35 / 32 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * α * x * y -
        ((53 / 8 : ℝ) - (9 / 4 : ℝ) * α ^ 2) * x ^ 2) := by
    rw [he_eq, hbC2]
    field_simp [hN_pos.ne']
    ring
  have h_nonpos : (1 / N) * (-(35 / 32 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * α * x * y -
      ((53 / 8 : ℝ) - (9 / 4 : ℝ) * α ^ 2) * x ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hN_pos.le) hquad
  linarith

/-- Non-expansiveness of `Papers.arxiv_2203_16438.htLyapunov` under a single Heavy Ball step. -/
theorem hbStep_lyapunov_le (φ : ℕ → E) (θstar : E) {β γ : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8) (k : ℕ) (p : E × E) :
    htLyapunov θstar γ (hbStep φ θstar β γ k p) ≤ htLyapunov θstar γ p := by
  have hsub := hbStep_lyapunov_sub_le φ θstar hβ₀ hβ₂ hγ₀ hγ_le k p
  have hN_pos : 0 < Optimization.normalizingSignal φ k := Optimization.normalizingSignal_pos φ k
  have hc1 : 0 ≤ hbC1 * ‖p.2 - p.1‖ ^ 2 := by
    rw [hbC1]
    positivity
  have hc2 : 0 ≤ (hbC2 / Optimization.normalizingSignal φ k) * ⟪φ k, p.1 - θstar⟫_ℝ ^ 2 := by
    rw [hbC2]
    positivity
  linarith

/-- Monotonicity of `Papers.arxiv_2203_16438.htLyapunov` along the Heavy Ball trajectory. -/
theorem hbTrajectory_lyapunov_antitone (φ : ℕ → E) (θstar : E) {β γ : ℝ} (hβ₀ : 0 < β)
    (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8) (ϑ₀ θ₀ : E) (k : ℕ) :
    htLyapunov θstar γ (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k + 1)) ≤
      htLyapunov θstar γ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k) := by
  rw [hbTrajectory_succ]
  exact hbStep_lyapunov_le φ θstar hβ₀ hβ₂ hγ₀ hγ_le k _

end OneStepLyapunov

/-! ### 5. Window-sum contraction and exponential convergence -/

section WindowContractionAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sliding-window sum `W₁ = ∑_{i=k-ΔT}^{k-1} ‖θ i - ϑ i‖` of iterate discrepancies. -/
@[nolint defsWithUnderscore]
def hbW1 (ϑ θ : ℕ → E) (k ΔT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_2203_16438.hbW1`. -/
theorem hbW1_def (ϑ θ : ℕ → E) (k ΔT : ℕ) :
    hbW1 ϑ θ k ΔT = ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖ := by
  rfl

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem hbW1_apply (ϑ θ : ℕ → E) (k ΔT : ℕ) :
    hbW1 ϑ θ k ΔT = ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖ := by
  rfl

omit [InnerProductSpace ℝ E] in
private lemma hbW1_nonneg (ϑ θ : ℕ → E) (k ΔT : ℕ) : 0 ≤ hbW1 ϑ θ k ΔT :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Sliding-window sum
`W₂ = ∑_{i=k-ΔT}^{k-1} |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (normalizingSignal φ i)`
of normalized prediction errors. -/
@[nolint defsWithUnderscore]
noncomputable def hbW2 (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k,
    |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)

/-- Definitional equality for `Papers.arxiv_2203_16438.hbW2`. -/
theorem hbW2_def (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    hbW2 φ ϑ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
  rfl

@[simp, grind =]
theorem hbW2_apply (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) :
    hbW2 φ ϑ θstar k ΔT =
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
  rfl

private lemma hbW2_nonneg (φ ϑ : ℕ → E) (θstar : E) (k ΔT : ℕ) : 0 ≤ hbW2 φ ϑ θstar k ΔT :=
  Finset.sum_nonneg fun _ _ ↦
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have ha : a = b + 1 := by omega
      subst ha
      simp

private lemma ico_sum_sq_ge_div {k ΔT : ℕ} (hΔT : 0 < ΔT) (hk : ΔT ≤ k) (f : ℕ → ℝ) :
    (1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k, f i) ^ 2 ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k, f i ^ 2 := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (k - ΔT) k) (fun _ ↦ (1 : ℝ)) f
  have hcard : (∑ _i ∈ Finset.Ico (k - ΔT) k, (1 : ℝ) ^ 2) = (ΔT : ℝ) := by
    simp [Nat.card_Ico, Nat.sub_sub_self hk]
  simp only [one_mul] at hcs
  rw [hcard] at hcs
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hΔT_pos]
  linarith

/-- Window Lyapunov drop inequality over `[k - ΔT, k)` via telescoping and Cauchy--Schwarz. -/
theorem hbTrajectory_window_lyapunov_sub_le (φ : ℕ → E) (θstar : E) {β γ : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8)
    (ϑ₀ θ₀ : E) {k ΔT : ℕ} (hΔT : 0 < ΔT) (hk : ΔT ≤ k) :
    let traj := hbTrajectory φ θstar β γ ϑ₀ θ₀
    let ϑ := fun m ↦ (traj m).1
    let θ := fun m ↦ (traj m).2
    htLyapunov θstar γ (traj k) - htLyapunov θstar γ (traj (k - ΔT)) ≤
      -(hbC1 / (ΔT : ℝ)) * (hbW1 ϑ θ k ΔT) ^ 2 -
        (hbC2 / (ΔT : ℝ)) * (hbW2 φ ϑ θstar k ΔT) ^ 2 := by
  dsimp only
  set traj := hbTrajectory φ θstar β γ ϑ₀ θ₀
  set ϑ := fun m ↦ (traj m).1
  set θ := fun m ↦ (traj m).2
  set V := fun m ↦ htLyapunov θstar γ (traj m)
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have htele : V k - V (k - ΔT) = ∑ i ∈ Finset.Ico (k - ΔT) k, (V (i + 1) - V i) :=
    (sum_Ico_sub_succ V (Nat.sub_le k ΔT)).symm
  have hstep_sum : ∑ i ∈ Finset.Ico (k - ΔT) k, (V (i + 1) - V i) ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k,
        (-hbC1 * ‖θ i - ϑ i‖ ^ 2 -
          (hbC2 / Optimization.normalizingSignal φ i) * ⟪φ i, ϑ i - θstar⟫_ℝ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact hbStep_lyapunov_sub_le φ θstar hβ₀ hβ₂ hγ₀ hγ_le i (traj i)
  have hsum_rew : ∑ i ∈ Finset.Ico (k - ΔT) k,
      (-hbC1 * ‖θ i - ϑ i‖ ^ 2 -
        (hbC2 / Optimization.normalizingSignal φ i) * ⟪φ i, ϑ i - θstar⟫_ℝ ^ 2) =
      -hbC1 * (∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖ ^ 2) -
        hbC2 * (∑ i ∈ Finset.Ico (k - ΔT) k,
          (|⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2) := by
    have hneg1 : ∑ i ∈ Finset.Ico (k - ΔT) k, -hbC1 * ‖θ i - ϑ i‖ ^ 2 =
        -hbC1 * ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖ ^ 2 := by
      rw [Finset.mul_sum]
    have hpos2 : ∑ i ∈ Finset.Ico (k - ΔT) k,
        (hbC2 / Optimization.normalizingSignal φ i) * ⟪φ i, ϑ i - θstar⟫_ℝ ^ 2 =
        hbC2 * ∑ i ∈ Finset.Ico (k - ΔT) k,
          (|⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hN_nonneg : 0 ≤ Optimization.normalizingSignal φ i :=
        (Optimization.normalizingSignal_pos φ i).le
      rw [div_pow, sq_abs, Real.sq_sqrt hN_nonneg]
      ring
    rw [Finset.sum_sub_distrib, hneg1, hpos2]
  have hcs1 := ico_sum_sq_ge_div (k := k) (ΔT := ΔT) hΔT hk (fun i ↦ ‖θ i - ϑ i‖)
  have hcs2 := ico_sum_sq_ge_div (k := k) (ΔT := ΔT) hΔT hk
    (fun i ↦ |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i))
  have hc1_pos : 0 ≤ hbC1 := by norm_num [hbC1]
  have hc2_pos : 0 ≤ hbC2 := by norm_num [hbC2]
  have h1 : -(hbC1 * ∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖ ^ 2) ≤
      -(hbC1 / (ΔT : ℝ)) * (hbW1 ϑ θ k ΔT) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs1 hc1_pos
    rw [hbW1_apply]
    linarith [show hbC1 * ((1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖) ^ 2) =
      (hbC1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k, ‖θ i - ϑ i‖) ^ 2 by ring]
  have h2 : -(hbC2 * ∑ i ∈ Finset.Ico (k - ΔT) k,
      (|⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2) ≤
      -(hbC2 / (ΔT : ℝ)) * (hbW2 φ ϑ θstar k ΔT) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs2 hc2_pos
    rw [hbW2_apply]
    linarith [show hbC2 * ((1 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k,
      |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2) =
      (hbC2 / (ΔT : ℝ)) * (∑ i ∈ Finset.Ico (k - ΔT) k,
      |⟪φ i, ϑ i - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i)) ^ 2 by ring]
  linarith

omit [InnerProductSpace ℝ E] in
private lemma norm_sub_le_sum_Ico_succ (ϑ : ℕ → E) {a i : ℕ} (hai : a ≤ i) :
    ‖ϑ i - ϑ a‖ ≤ ∑ j ∈ Finset.Ico a i, ‖ϑ (j + 1) - ϑ j‖ := by
  induction i with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hai
    subst ha
    simp
  | succ i ih =>
    by_cases h : a ≤ i
    · rw [Finset.sum_Ico_succ_top h]
      have htri : ‖ϑ (i + 1) - ϑ a‖ ≤ ‖ϑ i - ϑ a‖ + ‖ϑ (i + 1) - ϑ i‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ϑ i - ϑ a) (ϑ (i + 1) - ϑ i)
      linarith [ih h]
    · have ha : a = i + 1 := by omega
      subst ha
      simp

private lemma hb_case1b_w2_lower {φ : ℕ → E} {ΔT : ℕ} {ε β γ η : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞)
    (hγ₀ : 0 < γ) (θstar ϑ₀ θ₀ : E) {k : ℕ} (hk : ΔT ≤ k)
    (hW1 : hbW1 (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).1)
      (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) k ΔT ≤
      η * ‖(hbTrajectory φ θstar β γ ϑ₀ θ₀ (k - ΔT)).1 - θstar‖) :
    ((ΔT : ℝ) * (hbEps1 φ ε - γ * η * |1 - β|) / (1 + γ * (ΔT : ℝ))) *
        ‖(hbTrajectory φ θstar β γ ϑ₀ θ₀ (k - ΔT)).1 - θstar‖ ≤
      hbW2 φ (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).1) θstar k ΔT := by
  set traj := hbTrajectory φ θstar β γ ϑ₀ θ₀
  set ϑ := fun m ↦ (traj m).1
  set θ := fun m ↦ (traj m).2
  set W1 : ℝ := hbW1 ϑ θ k ΔT
  set W2 : ℝ := hbW2 φ ϑ θstar k ΔT
  have hΔT : 0 < ΔT := hpe.pos_window
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hpe_win := hpe.le_sum_abs_inner_div_sqrt hφ hk (ϑ (k - ΔT) - θstar)
  have htri_sum : ∑ i ∈ Finset.Ico (k - ΔT) k,
      |⟪φ i, ϑ (k - ΔT) - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) ≤
      W2 + ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) := by
    dsimp [W2]
    rw [hbW2_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_pos : 0 < Real.sqrt (Optimization.normalizingSignal φ i) :=
      Optimization.sqrt_normalizingSignal_pos φ i
    have hvec : ϑ (k - ΔT) - θstar = (ϑ i - θstar) - (ϑ i - ϑ (k - ΔT)) := by module
    have habs : |⟪φ i, ϑ (k - ΔT) - θstar⟫_ℝ| ≤
        |⟪φ i, ϑ i - θstar⟫_ℝ| + |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| := by
      rw [hvec, inner_sub_right]
      exact abs_sub _ _
    simp only [Optimization.normalizingSignal_apply]
    rw [← add_div]
    exact div_le_div_of_nonneg_right habs hs_pos.le
  have hdrift_sum : ∑ i ∈ Finset.Ico (k - ΔT) k,
      |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) ≤
      (ΔT : ℝ) * ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖ := by
    have hstep1 : ∑ i ∈ Finset.Ico (k - ΔT) k,
        |⟪φ i, ϑ i - ϑ (k - ΔT)⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ i) ≤
        ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ :=
      Finset.sum_le_sum fun i _ ↦
        Optimization.abs_inner_div_sqrt_normalizingSignal_le φ i (ϑ i - ϑ (k - ΔT))
    have hstep2 : ∑ i ∈ Finset.Ico (k - ΔT) k, ‖ϑ i - ϑ (k - ΔT)‖ ≤
        ∑ _i ∈ Finset.Ico (k - ΔT) k, ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      refine (norm_sub_le_sum_Ico_succ ϑ hi.1).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right hi.2.le) (fun _ _ _ ↦ norm_nonneg _)
    have hcard : (∑ _i ∈ Finset.Ico (k - ΔT) k,
        ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖) =
        (ΔT : ℝ) * ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖ := by
      simp [Nat.card_Ico, Nat.sub_sub_self hk]
    linarith
  have hinc_bound : ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖ ≤
      γ * W2 + γ * |1 - β| * W1 := by
    have hterm : ∀ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖ ≤
        γ * (|⟪φ j, ϑ j - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j)) +
        γ * |1 - β| * ‖θ j - ϑ j‖ := by
      intro j _
      have hdiff : ϑ (j + 1) - ϑ j =
          -(γ • ((⟪φ j, θ (j + 1) - θstar⟫_ℝ / Optimization.normalizingSignal φ j) • φ j)) := by
        have hsucc : ϑ (j + 1) = ϑ j -
            (γ / Optimization.normalizingSignal φ j) • sqLossGrad φ θstar j (θ (j + 1)) :=
          hbTrajectory_fst_succ φ θstar β γ ϑ₀ θ₀ j
        rw [hsucc, sqLossGrad_apply, predError_apply, smul_smul]
        have hscal : γ / Optimization.normalizingSignal φ j * ⟪φ j, θ (j + 1) - θstar⟫_ℝ =
            γ * (⟪φ j, θ (j + 1) - θstar⟫_ℝ / Optimization.normalizingSignal φ j) := by ring
        rw [hscal]
        module
      have hnorm_eq : ‖ϑ (j + 1) - ϑ j‖ =
          γ * ‖(⟪φ j, θ (j + 1) - θstar⟫_ℝ / Optimization.normalizingSignal φ j) • φ j‖ := by
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ₀.le]
      have hproj := Optimization.norm_inner_smul_div_normalizingSignal_le φ j (θ (j + 1) - θstar)
      have hsplit_vec : θ (j + 1) - θstar = (ϑ j - θstar) + (1 - β) • (θ j - ϑ j) := by
        have hθsucc : θ (j + 1) = θ j - β • (θ j - ϑ j) :=
          hbTrajectory_snd_succ φ θstar β γ ϑ₀ θ₀ j
        rw [hθsucc]
        module
      have hs_pos : 0 < Real.sqrt (Optimization.normalizingSignal φ j) :=
        Optimization.sqrt_normalizingSignal_pos φ j
      have habs_split : |⟪φ j, θ (j + 1) - θstar⟫_ℝ| /
          Real.sqrt (Optimization.normalizingSignal φ j) ≤
          |⟪φ j, ϑ j - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j) +
          |1 - β| * ‖θ j - ϑ j‖ := by
        rw [hsplit_vec, inner_add_right, real_inner_smul_right]
        have habs_tri : |⟪φ j, ϑ j - θstar⟫_ℝ + (1 - β) * ⟪φ j, θ j - ϑ j⟫_ℝ| ≤
            |⟪φ j, ϑ j - θstar⟫_ℝ| + |1 - β| * |⟪φ j, θ j - ϑ j⟫_ℝ| := by
          rw [← abs_mul]
          exact abs_add_le _ _
        have hdiv_tri : |⟪φ j, ϑ j - θstar⟫_ℝ + (1 - β) * ⟪φ j, θ j - ϑ j⟫_ℝ| /
            Real.sqrt (Optimization.normalizingSignal φ j) ≤
            |⟪φ j, ϑ j - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j) +
            |1 - β| * (|⟪φ j, θ j - ϑ j⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j)) := by
          rw [← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right habs_tri hs_pos.le
        have hcs_j := Optimization.abs_inner_div_sqrt_normalizingSignal_le φ j (θ j - ϑ j)
        nlinarith [abs_nonneg (1 - β)]
      nlinarith
    calc ∑ j ∈ Finset.Ico (k - ΔT) k, ‖ϑ (j + 1) - ϑ j‖
        ≤ ∑ j ∈ Finset.Ico (k - ΔT) k,
            (γ * (|⟪φ j, ϑ j - θstar⟫_ℝ| / Real.sqrt (Optimization.normalizingSignal φ j)) +
              γ * |1 - β| * ‖θ j - ϑ j‖) := Finset.sum_le_sum hterm
      _ = γ * W2 + γ * |1 - β| * W1 := by
          dsimp [W1, W2]
          rw [hbW1_apply, hbW2_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          simp only [Optimization.normalizingSignal_apply]
  have hcomb : (ΔT : ℝ) * hbEps1 φ ε * ‖ϑ (k - ΔT) - θstar‖ ≤
      (1 + γ * (ΔT : ℝ)) * W2 + γ * (ΔT : ℝ) * |1 - β| * W1 := by
    rw [hbEps1_apply]
    have hmul := mul_le_mul_of_nonneg_left hinc_bound hΔT_pos.le
    linarith [show (ΔT : ℝ) * (γ * W2 + γ * |1 - β| * W1) =
      γ * (ΔT : ℝ) * W2 + γ * (ΔT : ℝ) * |1 - β| * W1 by ring]
  have hW1_sub : γ * (ΔT : ℝ) * |1 - β| * W1 ≤
      γ * (ΔT : ℝ) * |1 - β| * (η * ‖ϑ (k - ΔT) - θstar‖) :=
    mul_le_mul_of_nonneg_left hW1 (by positivity)
  have hfinal_mul : (ΔT : ℝ) * (hbEps1 φ ε - γ * η * |1 - β|) * ‖ϑ (k - ΔT) - θstar‖ ≤
      (1 + γ * (ΔT : ℝ)) * W2 := by
    linarith [show (ΔT : ℝ) * (hbEps1 φ ε - γ * η * |1 - β|) * ‖ϑ (k - ΔT) - θstar‖ =
      (ΔT : ℝ) * hbEps1 φ ε * ‖ϑ (k - ΔT) - θstar‖ -
        γ * (ΔT : ℝ) * |1 - β| * (η * ‖ϑ (k - ΔT) - θstar‖) by ring]
  have hden_pos : 0 < 1 + γ * (ΔT : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- One-window contraction of `Papers.arxiv_2203_16438.htLyapunov` for `k ≥ ΔT` under
persistent excitation and the Heavy Ball parameter assumptions. -/
theorem hbTrajectory_window_contraction {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : γ * η * |1 - β| < hbEps1 φ ε)
    (θstar ϑ₀ θ₀ : E) {k : ℕ} (hk : ΔT ≤ k) :
    htLyapunov θstar γ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k) ≤
      (1 - hbMu ΔT β γ (hbEps1 φ ε) lam η) *
        htLyapunov θstar γ (hbTrajectory φ θstar β γ ϑ₀ θ₀ (k - ΔT)) := by
  set traj := hbTrajectory φ θstar β γ ϑ₀ θ₀
  set ϑ := fun m ↦ (traj m).1
  set θ := fun m ↦ (traj m).2
  set V := fun m ↦ htLyapunov θstar γ (traj m)
  set ε₁ : ℝ := hbEps1 φ ε
  set μ : ℝ := hbMu ΔT β γ ε₁ lam η
  have hΔT : 0 < ΔT := hpe.pos_window
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hΔT
  have hV_nonneg : 0 ≤ V (k - ΔT) := htLyapunov_nonneg hγ₀ θstar (traj (k - ΔT))
  have hupper := hbTrajectory_window_lyapunov_sub_le φ θstar hβ₀ hβ₂ hγ₀ hγ_le ϑ₀ θ₀ hΔT hk
  have hc1_pos : 0 < hbC1 := by norm_num [hbC1]
  have hc2_pos : 0 < hbC2 := by norm_num [hbC2]
  rcases le_total (lam * γ * V (k - ΔT)) (‖ϑ (k - ΔT) - θstar‖ ^ 2) with hcase1 | hcase2
  · rcases le_total (η * ‖ϑ (k - ΔT) - θstar‖) (hbW1 ϑ θ k ΔT) with hW1a | hW1b
    · have hW1_sq : (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤ (hbW1 ϑ θ k ΔT) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hW1a 2
      have hdrop2 : 0 ≤ (hbC2 / (ΔT : ℝ)) * (hbW2 φ ϑ θstar k ΔT) ^ 2 := by
        have := hbW2_nonneg φ ϑ θstar k ΔT
        positivity
      have hsub1 : V k - V (k - ΔT) ≤ -hbMu1 ΔT γ lam η * V (k - ΔT) := by
        have hstep1 : -(hbC1 / (ΔT : ℝ)) * (hbW1 ϑ θ k ΔT) ^ 2 ≤
            -(hbC1 / (ΔT : ℝ)) * (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 := by
          nlinarith [div_nonneg hc1_pos.le hΔT_pos.le]
        have hstep2 : -(hbC1 / (ΔT : ℝ)) * (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤
            -hbMu1 ΔT γ lam η * V (k - ΔT) := by
          rw [hbMu1_apply]
          have hmul := mul_le_mul_of_nonneg_left hcase1
            (show 0 ≤ (hbC1 / (ΔT : ℝ)) * η ^ 2 by positivity)
          linarith [show (hbC1 / (ΔT : ℝ)) * (η * ‖ϑ (k - ΔT) - θstar‖) ^ 2 =
            (hbC1 / (ΔT : ℝ)) * η ^ 2 * ‖ϑ (k - ΔT) - θstar‖ ^ 2 by ring,
            show (hbC1 / (ΔT : ℝ)) * η ^ 2 * (lam * γ * V (k - ΔT)) =
            hbC1 * lam * γ * η ^ 2 / (ΔT : ℝ) * V (k - ΔT) by ring]
        linarith
      have hμ_le : μ ≤ hbMu1 ΔT γ lam η := min_le_left _ _
      nlinarith
    · have hw2_low := hb_case1b_w2_lower hpe hφ hγ₀ θstar ϑ₀ θ₀ hk hW1b
      have hdiff_pos : 0 < ε₁ - γ * η * |1 - β| := sub_pos.mpr hη_lt
      have hden_pos : 0 < 1 + γ * (ΔT : ℝ) := by positivity
      have hw2_sq :
          (((ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) / (1 + γ * (ΔT : ℝ))) *
            ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤ (hbW2 φ ϑ θstar k ΔT) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hw2_low 2
      have hdrop1 : 0 ≤ (hbC1 / (ΔT : ℝ)) * (hbW1 ϑ θ k ΔT) ^ 2 := by
        have := hbW1_nonneg ϑ θ k ΔT
        positivity
      have hsub2 : V k - V (k - ΔT) ≤ -hbMu2 ΔT β γ ε₁ lam η * V (k - ΔT) := by
        have hstep1 : -(hbC2 / (ΔT : ℝ)) * (hbW2 φ ϑ θstar k ΔT) ^ 2 ≤
            -(hbC2 / (ΔT : ℝ)) *
              (((ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) / (1 + γ * (ΔT : ℝ))) *
                ‖ϑ (k - ΔT) - θstar‖) ^ 2 := by
          nlinarith [div_nonneg hc2_pos.le hΔT_pos.le]
        have hfactor_eq : -(hbC2 / (ΔT : ℝ)) *
            (((ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) / (1 + γ * (ΔT : ℝ))) *
              ‖ϑ (k - ΔT) - θstar‖) ^ 2 =
            -((hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 / (1 + γ * (ΔT : ℝ)) ^ 2) *
              ‖ϑ (k - ΔT) - θstar‖ ^ 2) := by
          field_simp [hΔT_pos.ne', hden_pos.ne']
        have hstep2 : -(hbC2 / (ΔT : ℝ)) *
            (((ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) / (1 + γ * (ΔT : ℝ))) *
              ‖ϑ (k - ΔT) - θstar‖) ^ 2 ≤
            -hbMu2 ΔT β γ ε₁ lam η * V (k - ΔT) := by
          rw [hfactor_eq, hbMu2_apply]
          have hmul := mul_le_mul_of_nonneg_left hcase1
            (show 0 ≤ hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 / (1 + γ * (ΔT : ℝ)) ^ 2 by
              positivity)
          linarith [show (hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 / (1 + γ * (ΔT : ℝ)) ^ 2) *
              (lam * γ * V (k - ΔT)) =
            hbC2 * (ΔT : ℝ) * (ε₁ - γ * η * |1 - β|) ^ 2 * lam * γ / (1 + γ * (ΔT : ℝ)) ^ 2 *
              V (k - ΔT) by ring]
        linarith
      have hμ_le : μ ≤ hbMu2 ΔT β γ ε₁ lam η :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      nlinarith
  · have hV_eq : γ * V (k - ΔT) = ‖ϑ (k - ΔT) - θstar‖ ^ 2 + ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
      dsimp [V, ϑ, θ]
      rw [htLyapunov_apply]
      field_simp [hγ₀.ne']
    have hdiff_ge : (1 - lam) * γ * V (k - ΔT) ≤ ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
      linarith [show (1 - lam) * γ * V (k - ΔT) = γ * V (k - ΔT) - lam * γ * V (k - ΔT) by ring]
    have hmem : k - ΔT ∈ Finset.Ico (k - ΔT) k :=
      Finset.mem_Ico.mpr ⟨le_rfl, Nat.sub_lt_self hΔT hk⟩
    have hW1_ge : ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ≤ hbW1 ϑ θ k ΔT := by
      rw [hbW1_apply]
      exact Finset.single_le_sum (f := fun i ↦ ‖θ i - ϑ i‖) (fun _ _ ↦ norm_nonneg _) hmem
    have hW1_sq : ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 ≤ (hbW1 ϑ θ k ΔT) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hW1_ge 2
    have hdrop2 : 0 ≤ (hbC2 / (ΔT : ℝ)) * (hbW2 φ ϑ θstar k ΔT) ^ 2 := by
      have := hbW2_nonneg φ ϑ θstar k ΔT
      positivity
    have hsub3 : V k - V (k - ΔT) ≤ -hbMu3 ΔT γ lam * V (k - ΔT) := by
      have hstep1 : -(hbC1 / (ΔT : ℝ)) * (hbW1 ϑ θ k ΔT) ^ 2 ≤
          -(hbC1 / (ΔT : ℝ)) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 := by
        nlinarith [div_nonneg hc1_pos.le hΔT_pos.le]
      have hstep2 : -(hbC1 / (ΔT : ℝ)) * ‖θ (k - ΔT) - ϑ (k - ΔT)‖ ^ 2 ≤
          -hbMu3 ΔT γ lam * V (k - ΔT) := by
        rw [hbMu3_apply]
        have hmul := mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg hc1_pos.le hΔT_pos.le)
        linarith [show (hbC1 / (ΔT : ℝ)) * ((1 - lam) * γ * V (k - ΔT)) =
          hbC1 * (1 / (ΔT : ℝ)) * (1 - lam) * γ * V (k - ΔT) by ring]
      linarith
    have hμ_le : μ ≤ hbMu3 ΔT γ lam :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith

/-- Boundedness and exponential convergence of the Heavy Ball high-order tuner:
under persistent excitation of `φ`, `Memℓp φ ∞`, `0 < β < 2`, `0 < γ ≤ β * (2 - β) / 8`,
`0 < lam < 1`, `0 < η`, and `γ * η * |1 - β| < hbEps1 φ ε`, both error sequences
`k ↦ ϑ_k - θstar` and `k ↦ θ_k - ϑ_k` belong to `ℓ^∞` and `htLyapunov` decays exponentially
in `Nat.floor (k / ΔT)` with rate `hbMu`. -/
theorem heavyBall_bounded_and_exp_convergence {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : γ * η * |1 - β| < hbEps1 φ ε)
    (θstar ϑ₀ θ₀ : E) :
    Memℓp (fun k ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1 - θstar) ∞ ∧
    Memℓp (fun k ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).2 -
      (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1) ∞ ∧
    ∀ k : ℕ, htLyapunov θstar γ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k) ≤
      Real.exp (-hbMu ΔT β γ (hbEps1 φ ε) lam η * (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) *
        htLyapunov θstar γ (ϑ₀, θ₀) := by
  set traj := hbTrajectory φ θstar β γ ϑ₀ θ₀
  set V := fun k ↦ htLyapunov θstar γ (traj k)
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦ htLyapunov_nonneg hγ₀ θstar (traj k)
  have hV_anti : ∀ k, V (k + 1) ≤ V k :=
    fun k ↦ hbTrajectory_lyapunov_antitone φ θstar hβ₀ hβ₂ hγ₀ hγ_le ϑ₀ θ₀ k
  have hV_le_zero : ∀ k, V k ≤ V 0 := fun k ↦ (antitone_nat_of_succ_le hV_anti) (Nat.zero_le k)
  refine ⟨?_, ?_, ?_⟩
  · refine Optimization.memℓp_infty_of_norm_le (C := Real.sqrt (γ * V 0)) fun k ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖(traj k).1 - θstar‖ ^ 2 ≤ γ * V k := norm_sub_sq_le_gamma_mul_htLyapunov hγ₀ θstar _
      _ ≤ γ * V 0 := mul_le_mul_of_nonneg_left (hV_le_zero k) hγ₀.le
  · refine Optimization.memℓp_infty_of_norm_le (C := Real.sqrt (γ * V 0)) fun k ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖(traj k).2 - (traj k).1‖ ^ 2 ≤ γ * V k :=
          norm_diff_sq_le_gamma_mul_htLyapunov hγ₀ θstar _
      _ ≤ γ * V 0 := mul_le_mul_of_nonneg_left (hV_le_zero k) hγ₀.le
  · exact Optimization.block_linear_descent_le_exp_floor hpe.pos_window hV_nonneg hV_anti
      (fun k hk ↦ hbTrajectory_window_contraction hpe hφ hβ₀ hβ₂ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt
        θstar ϑ₀ θ₀ hk)

/-- Uniform `ℓ^∞` boundedness of the Heavy Ball parameter estimation error
`paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2)`. -/
theorem heavyBall_paramError_memℓp_infty {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : γ * η * |1 - β| < hbEps1 φ ε)
    (θstar ϑ₀ θ₀ : E) :
    Memℓp (paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2)) ∞ := by
  obtain ⟨h1, h2, _⟩ := heavyBall_bounded_and_exp_convergence
    hpe hφ hβ₀ hβ₂ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt θstar ϑ₀ θ₀
  have hsum : paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) =
      (fun k ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).2 - (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1) +
        (fun k ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ k).1 - θstar) := by
    ext k
    simp only [paramError_apply, Pi.add_apply]
    module
  rw [hsum]
  exact h2.add h1

/-- Exponential squared-norm convergence bound on the Heavy Ball parameter estimation error
`paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) k`. -/
theorem heavyBall_paramError_exp_bound {φ : ℕ → E} {ΔT : ℕ} {ε β γ lam η : ℝ}
    (hpe : Optimization.IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hγ₀ : 0 < γ) (hγ_le : γ ≤ β * (2 - β) / 8)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hη₀ : 0 < η) (hη_lt : γ * η * |1 - β| < hbEps1 φ ε)
    (θstar ϑ₀ θ₀ : E) (k : ℕ) :
    ‖paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) k‖ ^ 2 ≤
      2 * γ * Real.exp (-hbMu ΔT β γ (hbEps1 φ ε) lam η *
        (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * htLyapunov θstar γ (ϑ₀, θ₀) := by
  obtain ⟨_, _, hexp⟩ := heavyBall_bounded_and_exp_convergence
    hpe hφ hβ₀ hβ₂ hγ₀ hγ_le hlam₀ hlam₁ hη₀ hη_lt θstar ϑ₀ θ₀
  set p := hbTrajectory φ θstar β γ ϑ₀ θ₀ k
  have hsplit : paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) k =
      (p.2 - p.1) + (p.1 - θstar) := by
    simp only [paramError_apply, p]
    module
  have hsq : ‖paramError θstar (fun m ↦ (hbTrajectory φ θstar β γ ϑ₀ θ₀ m).2) k‖ ^ 2 ≤
      2 * γ * htLyapunov θstar γ p := by
    rw [hsplit]
    have htri : ‖(p.2 - p.1) + (p.1 - θstar)‖ ≤ ‖p.2 - p.1‖ + ‖p.1 - θstar‖ :=
      norm_add_le _ _
    have hpow : ‖(p.2 - p.1) + (p.1 - θstar)‖ ^ 2 ≤ (‖p.2 - p.1‖ + ‖p.1 - θstar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have htwo : (‖p.2 - p.1‖ + ‖p.1 - θstar‖) ^ 2 ≤
        2 * ‖p.2 - p.1‖ ^ 2 + 2 * ‖p.1 - θstar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.2 - p.1‖ - ‖p.1 - θstar‖)]
    have hlyap : 2 * ‖p.2 - p.1‖ ^ 2 + 2 * ‖p.1 - θstar‖ ^ 2 = 2 * γ * htLyapunov θstar γ p := by
      rw [htLyapunov_apply]
      field_simp [hγ₀.ne']
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hexp k) (show 0 ≤ 2 * γ by positivity)
  linarith [show 2 * γ * (Real.exp (-hbMu ΔT β γ (hbEps1 φ ε) lam η *
    (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * htLyapunov θstar γ (ϑ₀, θ₀)) =
    2 * γ * Real.exp (-hbMu ΔT β γ (hbEps1 φ ε) lam η *
    (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * htLyapunov θstar γ (ϑ₀, θ₀) by ring]

end WindowContractionAndConvergence

end Papers.arxiv_2203_16438
