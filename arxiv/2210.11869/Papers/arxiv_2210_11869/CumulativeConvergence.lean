module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_11869.CumulativeSVRG

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multi-Step Scaled L-SVRG Trajectory Convergence and Harmonic Smoothness Averaging

Formalization of the multi-step `Scaled L-SVRG` stochastic trajectory expectation, reachable
state invariant, end-to-end harmonic-average convergence theorem (`Theorem \ref{convergence}`),
best-iteration corollary, adaptive momentum schedules controlling cumulative preconditioner
variation, prefactor counterexample, and anisotropic `Fin 2` witness from Section 3
(`short_sections/cumulative.tex`) and Appendix B.6 (`short_sections/omitted_proofs.tex`,
lines 78–131) of Dmitry A. Pasechnyuk, Alexander Gasnikov, and Martin Takáč, *"Effects of
momentum scaling for SGD"* (`arXiv:2210.11869v1`).

## Main declarations

* `scaledLsvrg_convergence_harmonicAvg`, `scaledLsvrg_min_grad_le_harmonicAvg`:
  algebraic harmonic-average telescoping lemmas for Lyapunov recursions.
* `lsvrgStepExpect`, `lsvrgTrajExpect`, `LsvrgReachable`, `lsvrgReachable_precond_inv`,
  `lsvrgStepExpect_lyapunov_le`, `scaledLsvrg_trajectory_convergence_harmonicAvg`,
  `scaledLsvrg_trajectory_min_grad_le_harmonicAvg`: multi-step `Scaled L-SVRG` Markov trajectory
  expectation on `(x, y, P)`, diagonal positive-definite preconditioner invariant, and genuine
  end-to-end Theorem `\ref{convergence}` wired directly to `lsvrgGrad`, `scaledSgdStep`,
  `momentumPrecondStep`, and `scaledLsvrg_one_step_lyapunov_le`.
* `adaptiveBetaFiniteHorizon`, `scaledLsvrg_finiteHorizon_error_le`,
  `adaptiveBetaSummable`, `scaledLsvrg_summable_error_le`: finite-horizon and anytime summable
  adaptive $\beta_t$ schedules bounding the cumulative preconditioner-variation error.
* `exists_convergence_thm_prefactor_counterexample`, `exists_scaledLsvrg_harmonicAvg_witness`:
  strict counterexample refuting the printed `4 / (α * p)` prefactor in `Theorem \ref{convergence}`
  and genuine end-to-end anisotropic `Fin 2` witness with `L = ![3, 2]` and
  `harmonicAvg L = 12 / 5 < 5 / 2`.

## Source correspondence

* `short_sections/cumulative.tex` (`\label{convergence}`, lines 6–14, 20–43) &
  `short_sections/omitted_proofs.tex` (lines 118–131): `scaledLsvrg_convergence_harmonicAvg`,
  `scaledLsvrg_min_grad_le_harmonicAvg`, `lsvrgStepExpect`, `lsvrgTrajExpect`,
  `scaledLsvrg_trajectory_convergence_harmonicAvg`,
  `scaledLsvrg_trajectory_min_grad_le_harmonicAvg`,
  `exists_convergence_thm_prefactor_counterexample`, `exists_scaledLsvrg_harmonicAvg_witness`.
* `short_sections/cumulative.tex` (line 46): `adaptiveBetaFiniteHorizon`,
  `scaledLsvrg_finiteHorizon_error_le`, `adaptiveBetaSummable`,
  `scaledLsvrg_summable_error_le`.

## Formalization notes

* `short_sections/cumulative.tex` (lines 6–13, `Theorem \ref{convergence}`): the printed
  prefactor $4 / (\alpha p)$ is strictly too small when the step size is capped by the
  second branch $\min\{\frac{\alpha p}{3}, \frac{3}{4}\frac{p}{5p+1}\} \frac{1}{L_t}$.
  The true prefactor is $4 / c$ (`scaledLsvrg_trajectory_convergence_harmonicAvg`), and the
  printed prefactor is strictly violated by `exists_convergence_thm_prefactor_counterexample`.
  Note also that `lsvrgStepExpect` follows the proof's convention (`omitted_proofs.tex:98`) where
  $y_{t+1} = x_t$ with probability $p$ and $y_{t+1} = y_t$ with probability $1 - p$.
-/

@[expose] public section

open InnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

/-! ### Algebraic Harmonic-Average Telescoping Lemmas -/

section AlgebraicTelescoping

/-- **Theorem `\ref{convergence}` (algebraic harmonic-average telescoping form)**
(`short_sections/cumulative.tex`, lines 6–13; `short_sections/omitted_proofs.tex`,
  lines 118–131). -/
theorem scaledLsvrg_convergence_harmonicAvg {T : ℕ} [NeZero T]
    {p α Γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α)
    {L β grad_sq ref_dist_sq : Fin T → ℝ} (hL : ∀ t, 0 < L t)
    {V : ℕ → ℝ} (hVT : 0 ≤ V T)
    (hstep : ∀ t : Fin T,
      let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
      let η_t := c / L t
      V (t.val + 1) ≤ V t.val - (η_t / 4) * grad_sq t +
        2 * L t * Γ * (1 - β t) * ref_dist_sq t) :
    let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
    let η : Fin T → ℝ := fun t ↦ c / L t
    (1 / ∑ t : Fin T, η t) * ∑ t : Fin T, η t * grad_sq t ≤
      (4 / c) * (harmonicAvg L / (T : ℝ)) *
        (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) * ref_dist_sq t) := by
  dsimp only; set c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  set η : Fin T → ℝ := fun t ↦ c / L t
  have h5p : 0 < 5 * p + 1 := by linarith
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hsum_η_pos : 0 < ∑ t : Fin T, η t :=
    Finset.sum_pos (fun t _ ↦ div_pos hc_pos (hL t)) Finset.univ_nonempty
  have hsum_step : ∑ t : Fin T, (η t / 4) * grad_sq t ≤ ∑ t : Fin T, (V t.val - V (t.val + 1)) +
      ∑ t : Fin T, 2 * L t * Γ * (1 - β t) * ref_dist_sq t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ by have hs := hstep t; dsimp only at hs; linarith
  have hV_tele : ∑ t : Fin T, (V t.val - V (t.val + 1)) = V 0 - V T := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ V k - V (k + 1)), Finset.sum_range_sub' V T]
  have herr_factor : ∑ t : Fin T, 2 * L t * Γ * (1 - β t) * ref_dist_sq t =
      2 * Γ * ∑ t : Fin T, L t * (1 - β t) * ref_dist_sq t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ t : Fin T, (η t / 4) * grad_sq t = (1 / 4 : ℝ) * ∑ t : Fin T, η t * grad_sq t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_grad : ∑ t : Fin T, η t * grad_sq t ≤
      4 * (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) * ref_dist_sq t) := by linarith
  have hsum_η_eq : ∑ t : Fin T, η t = c * ∑ t : Fin T, (1 / L t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ div_eq_mul_one_div c (L t)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hsum_L_pos : 0 < ∑ t : Fin T, (1 / L t) :=
    Finset.sum_pos (fun t _ ↦ one_div_pos.mpr (hL t)) Finset.univ_nonempty
  have hinv_sum : (1 / ∑ t : Fin T, η t) * 4 = (4 / c) * (harmonicAvg L / (T : ℝ)) := by
    rw [hsum_η_eq, harmonicAvg_def]; field_simp [hc_pos.ne', hT_pos.ne', hsum_L_pos.ne']
  calc (1 / ∑ t : Fin T, η t) * ∑ t : Fin T, η t * grad_sq t
      ≤ (1 / ∑ t : Fin T, η t) * (4 * (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) *
          ref_dist_sq t)) := mul_le_mul_of_nonneg_left hsum_grad (by positivity)
    _ = ((1 / ∑ t : Fin T, η t) * 4) * (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) *
          ref_dist_sq t) := by ring
    _ = (4 / c) * (harmonicAvg L / (T : ℝ)) * (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) *
          ref_dist_sq t) := by rw [hinv_sum]

/-- **Best-iteration corollary (algebraic telescoping form)**
(`short_sections/omitted_proofs.tex`, line 128). -/
theorem scaledLsvrg_min_grad_le_harmonicAvg {T : ℕ} [NeZero T]
    {p α Γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α)
    {L β grad_sq ref_dist_sq : Fin T → ℝ} (hL : ∀ t, 0 < L t)
    {V : ℕ → ℝ} (hVT : 0 ≤ V T)
    (hstep : ∀ t : Fin T,
      let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
      let η_t := c / L t
      V (t.val + 1) ≤ V t.val - (η_t / 4) * grad_sq t +
        2 * L t * Γ * (1 - β t) * ref_dist_sq t) :
    let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
    Finset.univ.inf' Finset.univ_nonempty grad_sq ≤
      (4 / c) * (harmonicAvg L / (T : ℝ)) *
        (V 0 + 2 * Γ * ∑ t : Fin T, L t * (1 - β t) * ref_dist_sq t) := by
  dsimp only; set c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  set η : Fin T → ℝ := fun t ↦ c / L t
  have h5p : 0 < 5 * p + 1 := by linarith
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hη_pos : ∀ t : Fin T, 0 < η t := fun t ↦ div_pos hc_pos (hL t)
  have hsum_η_pos : 0 < ∑ t : Fin T, η t :=
    Finset.sum_pos (fun t _ ↦ hη_pos t) Finset.univ_nonempty
  have hinf_le_avg : Finset.univ.inf' Finset.univ_nonempty grad_sq ≤
      (1 / ∑ t : Fin T, η t) * ∑ t : Fin T, η t * grad_sq t := by
    rw [one_div_mul_eq_div, le_div_iff₀ hsum_η_pos, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ (mul_le_mul_of_nonneg_right
      (Finset.inf'_le grad_sq (Finset.mem_univ t)) (hη_pos t).le).trans_eq (mul_comm _ _)
  exact hinf_le_avg.trans (scaledLsvrg_convergence_harmonicAvg hp0 hp1 hα hL hVT hstep)

end AlgebraicTelescoping

/-! ### Multi-Step `Scaled L-SVRG` Stochastic Trajectory Expectation -/

section TrajectoryExpectation

variable {m n : ℕ}

/-- **One-step conditional expectation operator for `Scaled L-SVRG`** on state tuples
`(x, y, P)`: samples `i : Fin m` uniformly, updates `x' = scaledSgdStep x η P (lsvrgGrad f x y i)`
and `P' = momentumPrecondStep β P (d_update x')`, and resets `y' = x` with probability `p` or
keeps `y' = y` with probability `1 - p`. -/
noncomputable def lsvrgStepExpect
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p η β : ℝ)
    (d_update : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    let x' := scaledSgdStep s.1 η s.2.2 (lsvrgGrad f s.1 s.2.1 i)
    let P' := momentumPrecondStep β s.2.2 (d_update x')
    p * φ (x', s.1, P') + (1 - p) * φ (x', s.2.1, P')

theorem lsvrgStepExpect_def
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p η β : ℝ)
    (d_update : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgStepExpect f p η β d_update φ s =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        let x' := scaledSgdStep s.1 η s.2.2 (lsvrgGrad f s.1 s.2.1 i)
        let P' := momentumPrecondStep β s.2.2 (d_update x')
        p * φ (x', s.1, P') + (1 - p) * φ (x', s.2.1, P') := rfl

private lemma lsvrgStepExpect_linear (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p η β a b : ℝ)
    (d_update : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgStepExpect f p η β d_update (fun u ↦ a * φ u + b * ψ u) s =
      a * lsvrgStepExpect f p η β d_update φ s + b * lsvrgStepExpect f p η β d_update ψ s := by
  rw [lsvrgStepExpect_def, lsvrgStepExpect_def, lsvrgStepExpect_def, ← mul_assoc,
    mul_comm a (1 / (m : ℝ)), mul_assoc, ← mul_assoc b, mul_comm b (1 / (m : ℝ)), mul_assoc,
    ← mul_add]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; ring

/-- `lsvrgStepExpect` preserves constants when `m ≠ 0`. -/
theorem lsvrgStepExpect_const [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p η β c : ℝ)
    (d_update : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgStepExpect f p η β d_update (fun _ ↦ c) s = c := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [lsvrgStepExpect_def]
  have hsum : ∑ i : Fin m, (let x' := scaledSgdStep s.1 η s.2.2 (lsvrgGrad f s.1 s.2.1 i)
      let _ := momentumPrecondStep β s.2.2 (d_update x'); p * c + (1 - p) * c) = (m : ℝ) * c := by
    have hpt : ∀ i ∈ Finset.univ, (let x' := scaledSgdStep s.1 η s.2.2 (lsvrgGrad f s.1 s.2.1 i)
        let _ := momentumPrecondStep β s.2.2 (d_update x'); p * c + (1 - p) * c) = c :=
      fun _ _ ↦ by dsimp only; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, ← mul_assoc, one_div_mul_cancel hm, one_mul]

/-- **Multi-step stochastic trajectory expectation for `Scaled L-SVRG`** defined via the
Markov semigroup recursion `E_{k+1}[φ](s₀) = E_k[E[φ(S_{k+1}) | S_k]](s₀)`. -/
noncomputable def lsvrgTrajExpect
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (η β : ℕ → ℝ)
    (d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
  | 0, φ, s => φ s
  | k + 1, φ, s =>
    lsvrgTrajExpect f p η β d_update k (lsvrgStepExpect f p (η k) (β k) (d_update k) φ) s

section TrajAPI
variable (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (η β : ℕ → ℝ)
  (d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =]
theorem lsvrgTrajExpect_zero
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update 0 φ s = φ s := rfl

@[simp, grind =]
theorem lsvrgTrajExpect_succ (k : ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update (k + 1) φ s =
      lsvrgTrajExpect f p η β d_update k (lsvrgStepExpect f p (η k) (β k) (d_update k) φ) s := rfl

/-- Linearity of `lsvrgTrajExpect` in observables. -/
theorem lsvrgTrajExpect_linear (k : ℕ) (a b : ℝ)
    (φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update k (fun u ↦ a * φ u + b * ψ u) s =
      a * lsvrgTrajExpect f p η β d_update k φ s + b * lsvrgTrajExpect f p η β d_update k ψ s := by
  induction k generalizing φ ψ with
  | zero => rfl
  | succ k ih =>
    simp only [lsvrgTrajExpect_succ]
    rw [show lsvrgStepExpect f p (η k) (β k) (d_update k) (fun u ↦ a * φ u + b * ψ u) = fun u ↦
        a * lsvrgStepExpect f p (η k) (β k) (d_update k) φ u +
          b * lsvrgStepExpect f p (η k) (β k) (d_update k) ψ u from
      funext fun u ↦ lsvrgStepExpect_linear f p (η k) (β k) a b (d_update k) φ ψ u, ih]

/-- Additivity of `lsvrgTrajExpect`. -/
theorem lsvrgTrajExpect_add (k : ℕ)
    (φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update k (fun u ↦ φ u + ψ u) s =
      lsvrgTrajExpect f p η β d_update k φ s + lsvrgTrajExpect f p η β d_update k ψ s := by
  simpa only [one_mul] using lsvrgTrajExpect_linear f p η β d_update k 1 1 φ ψ s

/-- Subtractivity of `lsvrgTrajExpect`. -/
theorem lsvrgTrajExpect_sub (k : ℕ)
    (φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update k (fun u ↦ φ u - ψ u) s =
      lsvrgTrajExpect f p η β d_update k φ s - lsvrgTrajExpect f p η β d_update k ψ s := by
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
    lsvrgTrajExpect_linear f p η β d_update k 1 (-1) φ ψ s

/-- Homogeneity of `lsvrgTrajExpect` under scalar multiplication. -/
theorem lsvrgTrajExpect_const_mul (k : ℕ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update k (fun u ↦ c * φ u) s =
      c * lsvrgTrajExpect f p η β d_update k φ s := by
  simpa only [zero_mul, add_zero] using lsvrgTrajExpect_linear f p η β d_update k c 0 φ φ s

/-- `lsvrgTrajExpect` preserves constants when `m ≠ 0`. -/
theorem lsvrgTrajExpect_const [NeZero m] (k : ℕ) (c : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    lsvrgTrajExpect f p η β d_update k (fun _ ↦ c) s = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lsvrgTrajExpect_succ]
    rw [show lsvrgStepExpect f p (η k) (β k) (d_update k) (fun _ ↦ c) = fun _ ↦ c from
      funext fun u ↦ lsvrgStepExpect_const f p (η k) (β k) c (d_update k) u, ih]

end TrajAPI

/-- **Reachable states of `Scaled L-SVRG`** at step `k` starting from `s₀`: the exact support of
the `k`-step stochastic trajectory distribution. -/
inductive LsvrgReachable
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (η β : ℕ → ℝ)
    (d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → Prop
  | zero : LsvrgReachable f η β d_update s₀ 0 s₀
  | step_reset {k s} (hs : LsvrgReachable f η β d_update s₀ k s) (i : Fin m) :
      LsvrgReachable f η β d_update s₀ (k + 1)
        (scaledSgdStep s.1 (η k) s.2.2 (lsvrgGrad f s.1 s.2.1 i), s.1,
          momentumPrecondStep (β k) s.2.2
            (d_update k (scaledSgdStep s.1 (η k) s.2.2 (lsvrgGrad f s.1 s.2.1 i))))
  | step_keep {k s} (hs : LsvrgReachable f η β d_update s₀ k s) (i : Fin m) :
      LsvrgReachable f η β d_update s₀ (k + 1)
        (scaledSgdStep s.1 (η k) s.2.2 (lsvrgGrad f s.1 s.2.1 i), s.2.1,
          momentumPrecondStep (β k) s.2.2
            (d_update k (scaledSgdStep s.1 (η k) s.2.2 (lsvrgGrad f s.1 s.2.1 i))))

section TrajOrder
variable {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} {η β : ℕ → ℝ}
  {d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ} {k : ℕ}

/-- Monotonicity of `lsvrgTrajExpect` restricted to reachable states (`0 ≤ p ≤ 1`). -/
theorem lsvrgTrajExpect_mono_on (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hle : ∀ s, LsvrgReachable f η β d_update s₀ k s → φ s ≤ ψ s) :
    lsvrgTrajExpect f p η β d_update k φ s₀ ≤ lsvrgTrajExpect f p η β d_update k ψ s₀ := by
  induction k generalizing φ ψ with
  | zero => exact hle s₀ .zero
  | succ k ih =>
    refine ih fun s hs ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (hle _ (.step_reset hs i)) hp0)
      (mul_le_mul_of_nonneg_left (hle _ (.step_keep hs i)) (sub_nonneg.mpr hp1))

/-- Global monotonicity of `lsvrgTrajExpect` (`0 ≤ p ≤ 1`). -/
theorem lsvrgTrajExpect_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hle : ∀ s, φ s ≤ ψ s) :
    lsvrgTrajExpect f p η β d_update k φ s₀ ≤ lsvrgTrajExpect f p η β d_update k ψ s₀ :=
  lsvrgTrajExpect_mono_on hp0 hp1 fun s _ ↦ hle s

/-- Congruence of `lsvrgTrajExpect` on reachable states (`0 ≤ p ≤ 1`). -/
theorem lsvrgTrajExpect_congr_on (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (heq : ∀ s, LsvrgReachable f η β d_update s₀ k s → φ s = ψ s) :
    lsvrgTrajExpect f p η β d_update k φ s₀ = lsvrgTrajExpect f p η β d_update k ψ s₀ :=
  le_antisymm (lsvrgTrajExpect_mono_on hp0 hp1 fun s hs ↦ (heq s hs).le)
    (lsvrgTrajExpect_mono_on hp0 hp1 fun s hs ↦ (heq s hs).symm.le)

/-- Nonnegativity of `lsvrgTrajExpect` for nonnegative observables (`0 ≤ p ≤ 1`). -/
theorem lsvrgTrajExpect_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hnn : ∀ s, 0 ≤ φ s) :
    0 ≤ lsvrgTrajExpect f p η β d_update k φ s₀ := by
  have h0 : lsvrgTrajExpect f p η β d_update k (fun _ ↦ (0 : ℝ)) s₀ = 0 := by
    simpa only [zero_mul] using lsvrgTrajExpect_const_mul f p η β d_update k 0 (fun _ ↦ 0) s₀
  exact h0 ▸ lsvrgTrajExpect_mono hp0 hp1 hnn

end TrajOrder

/-- **Preconditioner invariant along `Scaled L-SVRG` trajectories**: diagonal positive definiteness
and the uniform diagonal bound `|P i i| ≤ Γ` are preserved along all reachable states up to
horizon `T`. -/
theorem lsvrgReachable_precond_inv
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {η β : ℕ → ℝ}
    {d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ} {T : ℕ}
    (hP₀_pd : s₀.2.2.PosDef) (hP₀_diag : s₀.2.2.IsDiag) (hP₀_bd : ∀ i, |s₀.2.2 i i| ≤ Γ)
    (hβ_pos : ∀ k < T, 0 < β k) (hβ_le : ∀ k < T, β k ≤ 1)
    (hd_diag : ∀ k < T, ∀ x, (d_update k x).IsDiag)
    (hd_psd : ∀ k < T, ∀ x, (d_update k x).PosSemidef)
    (hd_bd : ∀ k < T, ∀ x i, |d_update k x i i| ≤ Γ)
    {k : ℕ} (hk : k ≤ T)
    {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ}
    (hs : LsvrgReachable f η β d_update s₀ k s) :
    s.2.2.PosDef ∧ s.2.2.IsDiag ∧ ∀ i, |s.2.2 i i| ≤ Γ := by
  induction hs with
  | zero => exact ⟨hP₀_pd, hP₀_diag, hP₀_bd⟩
  | @step_reset k' s' _ i ih | @step_keep k' s' _ i ih =>
    have hk' : k' < T := Nat.lt_of_succ_le hk; obtain ⟨hpd, hdiag, hbd⟩ := ih hk'.le
    set x' := scaledSgdStep s'.1 (η k') s'.2.2 (lsvrgGrad f s'.1 s'.2.1 i)
    exact ⟨posDef_momentumPrecondStep_of_pos (hβ_pos k' hk') (hβ_le k' hk') hpd
        (hd_psd k' hk' x'),
      isDiag_momentumPrecondStep (β k') hdiag (hd_diag k' hk' x'),
      abs_momentumPrecondStep_apply_le (hβ_pos k' hk').le (hβ_le k' hk') hbd (hd_bd k' hk' x')⟩

/-- **One-step `lsvrgStepExpect` Lyapunov descent** with iterate-dependent curvature update
`d_update x'`: wires `scaledLsvrg_one_step_lyapunov_le` and
`precondQuad_momentumPrecondStep_sub_le` directly to `lsvrgStepExpect`. -/
theorem lsvrgStepExpect_lyapunov_le [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {d_update : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ}
    {x_star : EuclideanSpace ℝ (Fin n)} {Γ β_next L_t a_t p α η_t : ℝ}
    (hPt_pd : s.2.2.PosDef) (hPt_diag : s.2.2.IsDiag) (hPt_bd : ∀ i, |s.2.2 i i| ≤ Γ)
    (hβ0 : 0 ≤ β_next) (hβ1 : β_next ≤ 1)
    (hd_diag : ∀ x, (d_update x).IsDiag) (hd_psd : ∀ x, (d_update x).PosSemidef)
    (hd_bd : ∀ x i, |d_update x i i| ≤ Γ) (hf_diff : ∀ i, Differentiable ℝ (f i))
    (hp0 : 0 < p) (hp1 : p < 1) (hL : 0 < L_t)
    (hα_ratio : α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + a_t / L_t) (hη_pos : 0 < η_t)
    (hη_le : η_t ≤ min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) * (1 / L_t))
    (hseg_smooth : ∀ i : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let x_next := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
      precondDualNorm s.2.2
        (gradient (finiteSumObj f) (s.1 + u • (x_next - s.1)) - gradient (finiteSumObj f) s.1) ≤
        L_t * precondNorm s.2.2 ((s.1 + u • (x_next - s.1)) - s.1))
    (hlip_comp : ∀ i : Fin m,
      precondDualNorm s.2.2 (gradient (f i) s.1 - gradient (f i) s.2.1) ≤
        L_t * precondNorm s.2.2 (s.1 - s.2.1)) :
    lsvrgStepExpect f p η_t β_next d_update
        (fun u ↦ scaledLsvrgLyapunov (finiteSumObj f) u.1 x_star u.2.1 L_t u.2.2) s ≤
      scaledLsvrgLyapunov (finiteSumObj f) s.1 x_star s.2.1 a_t s.2.2 -
        (η_t / 4) * precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2 +
        2 * L_t * Γ * (1 - β_next) *
          lsvrgStepExpect f p η_t β_next d_update (fun u ↦ ‖u.1 - u.2.1‖ ^ 2) s := by
  have hfixed := scaledLsvrg_one_step_lyapunov_le hPt_pd hPt_diag hPt_diag hPt_pd.posSemidef
    zero_le_one le_rfl hPt_bd hPt_bd (x_star := x_star) hf_diff hp0 hp1 hL hα_ratio hη_pos hη_le
    hseg_smooth hlip_comp
  have hP1 : momentumPrecondStep (1 : ℝ) s.2.2 s.2.2 = s.2.2 := by
    rw [momentumPrecondStep_def]; simp
  dsimp only at hfixed; rw [hP1, sub_self, mul_zero, zero_mul, add_zero] at hfixed
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hdiff_i : ∀ i : Fin m,
      let x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
      let P' := momentumPrecondStep β_next s.2.2 (d_update x')
      (p * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.1 L_t P' +
        (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.2.1 L_t P') ≤
      (p * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.1 L_t s.2.2 +
        (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.2.1 L_t s.2.2) +
      2 * L_t * Γ * (1 - β_next) * (p * ‖x' - s.1‖ ^ 2 + (1 - p) * ‖x' - s.2.1‖ ^ 2) :=
    fun i ↦ by
      dsimp only
      set x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
      set P' := momentumPrecondStep β_next s.2.2 (d_update x')
      have hP'_psd := posSemidef_momentumPrecondStep hβ0 hβ1 hPt_pd.posSemidef (hd_psd x')
      have hshift : ∀ v, precondNorm P' v ^ 2 ≤ precondNorm s.2.2 v ^ 2 +
          2 * Γ * (1 - β_next) * ‖v‖ ^ 2 := fun v ↦ by
        rw [sq_precondNorm hP'_psd, sq_precondNorm hPt_pd.posSemidef]
        linarith [precondQuad_momentumPrecondStep_sub_le hβ1 hPt_diag (hd_diag x') hPt_bd
          (hd_bd x') v]
      simp only [scaledLsvrgLyapunov_def]
      linarith [mul_le_mul_of_nonneg_left (hshift (x' - s.1)) (mul_nonneg hp0.le hL.le),
        mul_le_mul_of_nonneg_left (hshift (x' - s.2.1)) (mul_nonneg h1p hL.le)]
  have hsum_step : ∑ i : Fin m, (let x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
      let P' := momentumPrecondStep β_next s.2.2 (d_update x')
      p * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.1 L_t P' +
        (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.2.1 L_t P') ≤
      (∑ i : Fin m, (p * scaledLsvrgLyapunov (finiteSumObj f)
          (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.1 L_t s.2.2 +
        (1 - p) * scaledLsvrgLyapunov (finiteSumObj f)
          (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.2.1 L_t s.2.2)) +
      (2 * L_t * Γ * (1 - β_next)) * ∑ i : Fin m,
        (p * ‖scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i) - s.1‖ ^ 2 +
          (1 - p) * ‖scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i) - s.2.1‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ hdiff_i i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum_step (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  simp only [lsvrgStepExpect_def]
  calc (1 / (m : ℝ)) * ∑ i : Fin m, (let x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
        let P' := momentumPrecondStep β_next s.2.2 (d_update x')
        p * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.1 L_t P' +
          (1 - p) * scaledLsvrgLyapunov (finiteSumObj f) x' x_star s.2.1 L_t P')
      ≤ (1 / (m : ℝ)) * ((∑ i : Fin m, (p * scaledLsvrgLyapunov (finiteSumObj f)
            (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.1 L_t s.2.2 +
          (1 - p) * scaledLsvrgLyapunov (finiteSumObj f)
            (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.2.1 L_t s.2.2)) +
          (2 * L_t * Γ * (1 - β_next)) * ∑ i : Fin m,
            (p * ‖scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i) - s.1‖ ^ 2 +
              (1 - p) * ‖scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i) - s.2.1‖ ^ 2)) :=
        hmul
    _ = (1 / (m : ℝ)) * ∑ i : Fin m, (p * scaledLsvrgLyapunov (finiteSumObj f)
            (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.1 L_t s.2.2 +
          (1 - p) * scaledLsvrgLyapunov (finiteSumObj f)
            (scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)) x_star s.2.1 L_t s.2.2) +
          2 * L_t * Γ * (1 - β_next) * ((1 / (m : ℝ)) * ∑ i : Fin m,
            (let x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
             let _ := momentumPrecondStep β_next s.2.2 (d_update x')
             p * ‖x' - s.1‖ ^ 2 + (1 - p) * ‖x' - s.2.1‖ ^ 2)) := by dsimp only; ring
    _ ≤ scaledLsvrgLyapunov (finiteSumObj f) s.1 x_star s.2.1 a_t s.2.2 -
          (η_t / 4) * precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2 +
          2 * L_t * Γ * (1 - β_next) * ((1 / (m : ℝ)) * ∑ i : Fin m,
            (let x' := scaledSgdStep s.1 η_t s.2.2 (lsvrgGrad f s.1 s.2.1 i)
             let _ := momentumPrecondStep β_next s.2.2 (d_update x')
             p * ‖x' - s.1‖ ^ 2 + (1 - p) * ‖x' - s.2.1‖ ^ 2)) := by linarith [hfixed]

section TrajectoryMain

variable {T : ℕ} [NeZero m] [NeZero T] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ x_star : EuclideanSpace ℝ (Fin n)} {p α Γ : ℝ} {L : Fin T → ℝ} {η β : ℕ → ℝ}
  {d_update : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}

/-- **Theorem `\ref{convergence}` (genuine end-to-end `Scaled L-SVRG` trajectory convergence)**
(`short_sections/cumulative.tex`, lines 6–14, 20–43; `short_sections/omitted_proofs.tex`,
lines 78–131): starting from `s₀ = (x₀, x₀, 1)` (`P₀ = I`, `y₀ = x₀`), with step sizes
`η t = c / L t` where `c = min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))`, diagonal positive
semidefinite curvature updates `d_update t x` bounded by `Γ ≥ 1`, momentum weights
`0 < β t ≤ 1`, and local `L t`-smoothness along reachable trajectories, the step-size-weighted
expected squared dual gradient norm along the `Scaled L-SVRG` stochastic trajectory satisfies
the harmonic-average bound with sharp prefactor `4 / c`. -/
theorem scaledLsvrg_trajectory_convergence_harmonicAvg
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hΓ : 1 ≤ Γ)
    (hL : ∀ t : Fin T, 0 < L t) (hβ_pos : ∀ k < T, 0 < β k) (hβ_le : ∀ k < T, β k ≤ 1)
    (hη : ∀ t : Fin T, η t.val = min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) / L t)
    (hα_ratio : ∀ (t : Fin T) (ht : 0 < t.val),
      α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + L ⟨t.val - 1, by omega⟩ / L t)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hmin : ∀ x : EuclideanSpace ℝ (Fin n), finiteSumObj f x_star ≤ finiteSumObj f x)
    (hd_diag : ∀ k < T, ∀ x, (d_update k x).IsDiag)
    (hd_psd : ∀ k < T, ∀ x, (d_update k x).PosSemidef)
    (hd_bd : ∀ k < T, ∀ x i, |d_update k x i i| ≤ Γ)
    (hseg_smooth : ∀ (t : Fin T) (s) (_ : LsvrgReachable f η β d_update (x₀, x₀, 1) t.val s)
      (i : Fin m) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        let x_next := scaledSgdStep s.1 (η t.val) s.2.2 (lsvrgGrad f s.1 s.2.1 i)
        precondDualNorm s.2.2 (gradient (finiteSumObj f) (s.1 + u • (x_next - s.1)) -
          gradient (finiteSumObj f) s.1) ≤
            L t * precondNorm s.2.2 ((s.1 + u • (x_next - s.1)) - s.1))
    (hlip_comp : ∀ (t : Fin T) (s) (_ : LsvrgReachable f η β d_update (x₀, x₀, 1) t.val s)
      (i : Fin m), precondDualNorm s.2.2 (gradient (f i) s.1 - gradient (f i) s.2.1) ≤
        L t * precondNorm s.2.2 (s.1 - s.2.1)) :
    let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
    let s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
      (x₀, x₀, 1)
    (1 / ∑ t : Fin T, η t.val) * ∑ t : Fin T, η t.val * lsvrgTrajExpect f p η β d_update t.val
          (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) s₀ ≤
      (4 / c) * (harmonicAvg L / (T : ℝ)) *
        ((finiteSumObj f x₀ - finiteSumObj f x_star) +
          2 * Γ * ∑ t : Fin T, L t * (1 - β t.val) *
            lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) s₀) := by
  dsimp only; set c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  set s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
    (x₀, x₀, 1)
  have h5p : 0 < 5 * p + 1 := by linarith
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hP₀_bd : ∀ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i i| ≤ Γ := fun i ↦ by
    simpa only [Matrix.one_apply_eq, abs_one] using hΓ
  let a : ℕ → ℝ := fun k ↦ if _ : k = 0 then L ⟨0, NeZero.pos T⟩ * (1 + α ^ 2 * p ^ 2)
    else if hk' : k - 1 < T then L ⟨k - 1, hk'⟩ else 0
  let V : ℕ → ℝ := fun k ↦ lsvrgTrajExpect f p η β d_update k
    (fun s ↦ scaledLsvrgLyapunov (finiteSumObj f) s.1 x_star s.2.1 (a k) s.2.2) s₀
  let grad_sq : Fin T → ℝ := fun t ↦ lsvrgTrajExpect f p η β d_update t.val
    (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) s₀
  let ref_dist_sq : Fin T → ℝ := fun t ↦
    lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) s₀
  have hV0 : V 0 = finiteSumObj f x₀ - finiteSumObj f x_star := by
    simp only [V, lsvrgTrajExpect_zero, s₀, scaledLsvrgLyapunov_self]
  have hVT : 0 ≤ V T := by
    have hT_sub : T - 1 < T := Nat.sub_lt (NeZero.pos T) Nat.one_pos
    have haT : 0 < a T := by
      simp only [a, NeZero.ne T, ↓reduceDIte, hT_sub]; exact hL ⟨T - 1, hT_sub⟩
    refine lsvrgTrajExpect_nonneg hp0.le hp1.le fun s ↦ ?_; rw [scaledLsvrgLyapunov_def]
    linarith [sub_nonneg.mpr (hmin s.1),
      mul_nonneg haT.le (sq_nonneg (precondNorm s.2.2 (s.1 - s.2.1)))]
  have hstep : ∀ t : Fin T, V (t.val + 1) ≤ V t.val - (c / L t / 4) * grad_sq t +
        2 * L t * Γ * (1 - β t.val) * ref_dist_sq t := fun t ↦ by
    have ha_succ : a (t.val + 1) = L t := by
      simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, t.isLt, Fin.eta]
    have hα_t : α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + a t.val / L t := by
      by_cases ht0 : t.val = 0
      · simp only [a, ht0, ↓reduceDIte]
        rw [show t = ⟨0, NeZero.pos T⟩ from Fin.ext ht0,
          mul_div_cancel_left₀ _ (hL ⟨0, NeZero.pos T⟩).ne']
        nlinarith [sq_nonneg p]
      · have ht_sub : t.val - 1 < T := by omega
        simp only [a, ht0, ↓reduceDIte, ht_sub]; exact hα_ratio t (Nat.pos_of_ne_zero ht0)
    have hη_eq : η t.val = c / L t := hη t
    have hmono := lsvrgTrajExpect_mono_on hp0.le hp1.le (k := t.val) fun s hs ↦ by
      obtain ⟨hpd, hdiag, hbd⟩ := lsvrgReachable_precond_inv (s₀ := s₀) Matrix.PosDef.one
        Matrix.isDiag_one hP₀_bd hβ_pos hβ_le hd_diag hd_psd hd_bd t.isLt.le hs
      exact lsvrgStepExpect_lyapunov_le (x_star := x_star) hpd hdiag hbd (hβ_pos t.val t.isLt).le
        (hβ_le t.val t.isLt) (hd_diag t.val t.isLt) (hd_psd t.val t.isLt) (hd_bd t.val t.isLt)
        hf_diff hp0 hp1 (hL t) hα_t (by rw [hη_eq]; exact div_pos hc_pos (hL t))
        (by rw [hη_eq, mul_one_div]) (hseg_smooth t s hs) (hlip_comp t s hs)
    rw [lsvrgTrajExpect_add, lsvrgTrajExpect_sub, lsvrgTrajExpect_const_mul,
      lsvrgTrajExpect_const_mul] at hmono
    simpa only [V, grad_sq, ref_dist_sq, ha_succ, hη_eq, lsvrgTrajExpect_succ] using hmono
  have hmain := scaledLsvrg_convergence_harmonicAvg hp0 hp1 hα hL hVT (β := fun t ↦ β t.val) hstep
  dsimp only at hmain
  have hη_sum : ∑ t : Fin T, c / L t = ∑ t : Fin T, η t.val :=
    Finset.sum_congr rfl fun t _ ↦ (hη t).symm
  have hgrad_sum : ∑ t : Fin T, (c / L t) * grad_sq t = ∑ t : Fin T, η t.val * grad_sq t :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hη t]
  rw [← hη_sum, ← hgrad_sum, ← hV0]; exact hmain

/-- **Best-iteration corollary of Theorem `\ref{convergence}` (genuine trajectory form)**
(`short_sections/omitted_proofs.tex`, line 128). -/
theorem scaledLsvrg_trajectory_min_grad_le_harmonicAvg
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hΓ : 1 ≤ Γ)
    (hL : ∀ t : Fin T, 0 < L t) (hβ_pos : ∀ k < T, 0 < β k) (hβ_le : ∀ k < T, β k ≤ 1)
    (hη : ∀ t : Fin T, η t.val = min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) / L t)
    (hα_ratio : ∀ (t : Fin T) (ht : 0 < t.val),
      α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + L ⟨t.val - 1, by omega⟩ / L t)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hmin : ∀ x : EuclideanSpace ℝ (Fin n), finiteSumObj f x_star ≤ finiteSumObj f x)
    (hd_diag : ∀ k < T, ∀ x, (d_update k x).IsDiag)
    (hd_psd : ∀ k < T, ∀ x, (d_update k x).PosSemidef)
    (hd_bd : ∀ k < T, ∀ x i, |d_update k x i i| ≤ Γ)
    (hseg_smooth : ∀ (t : Fin T) (s) (_ : LsvrgReachable f η β d_update (x₀, x₀, 1) t.val s)
      (i : Fin m) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        let x_next := scaledSgdStep s.1 (η t.val) s.2.2 (lsvrgGrad f s.1 s.2.1 i)
        precondDualNorm s.2.2 (gradient (finiteSumObj f) (s.1 + u • (x_next - s.1)) -
          gradient (finiteSumObj f) s.1) ≤
            L t * precondNorm s.2.2 ((s.1 + u • (x_next - s.1)) - s.1))
    (hlip_comp : ∀ (t : Fin T) (s) (_ : LsvrgReachable f η β d_update (x₀, x₀, 1) t.val s)
      (i : Fin m), precondDualNorm s.2.2 (gradient (f i) s.1 - gradient (f i) s.2.1) ≤
        L t * precondNorm s.2.2 (s.1 - s.2.1)) :
    let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
    let s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
      (x₀, x₀, 1)
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin T ↦ lsvrgTrajExpect f p η β d_update t.val
          (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) s₀) ≤
      (4 / c) * (harmonicAvg L / (T : ℝ)) *
        ((finiteSumObj f x₀ - finiteSumObj f x_star) +
          2 * Γ * ∑ t : Fin T, L t * (1 - β t.val) *
            lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) s₀) := by
  dsimp only; set c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  have h5p : 0 < 5 * p + 1 := by linarith
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hη_pos : ∀ t : Fin T, 0 < η t.val := fun t ↦ by rw [hη t]; exact div_pos hc_pos (hL t)
  have hsum_η_pos : 0 < ∑ t : Fin T, η t.val :=
    Finset.sum_pos (fun t _ ↦ hη_pos t) Finset.univ_nonempty
  set grad_sq : Fin T → ℝ := fun t ↦ lsvrgTrajExpect f p η β d_update t.val
    (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) (x₀, x₀, 1)
  have hinf_le_avg : Finset.univ.inf' Finset.univ_nonempty grad_sq ≤
      (1 / ∑ t : Fin T, η t.val) * ∑ t : Fin T, η t.val * grad_sq t := by
    rw [one_div_mul_eq_div, le_div_iff₀ hsum_η_pos, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ (mul_le_mul_of_nonneg_right
      (Finset.inf'_le grad_sq (Finset.mem_univ t)) (hη_pos t).le).trans_eq (mul_comm _ _)
  exact hinf_le_avg.trans (scaledLsvrg_trajectory_convergence_harmonicAvg hp0 hp1 hα hΓ hL hβ_pos
    hβ_le hη hα_ratio hf_diff hmin hd_diag hd_psd hd_bd hseg_smooth hlip_comp)

end TrajectoryMain

end TrajectoryExpectation

/-! ### Adaptive Momentum Schedules Eliminating Cumulative Error -/

section AdaptiveMomentumSchedules

/-- **Finite-horizon adaptive momentum choice** $\beta_t = 1 - \frac{1}{T L_t d_t}$
(clamped to `0` when $d_t = 0$) from Section 3 (`short_sections/cumulative.tex`, line 46). -/
noncomputable def adaptiveBetaFiniteHorizon (T : ℕ) (L_t dist_sq : ℝ) : ℝ :=
  if dist_sq = 0 then 0 else 1 - 1 / ((T : ℝ) * L_t * dist_sq)

theorem adaptiveBetaFiniteHorizon_def (T : ℕ) (L_t dist_sq : ℝ) :
    adaptiveBetaFiniteHorizon T L_t dist_sq =
      if dist_sq = 0 then 0 else 1 - 1 / ((T : ℝ) * L_t * dist_sq) := rfl

/-- **Finite-horizon cumulative error bound** (`short_sections/cumulative.tex`, line 46):
with $\beta_t = \mathrm{adaptiveBetaFiniteHorizon}\,T\,L_t\,d_t$, the cumulative momentum error
$2 \Gamma \sum_{t=0}^{T-1} L_t (1 - \beta_t) d_t$ is at most $2 \Gamma$. -/
theorem scaledLsvrg_finiteHorizon_error_le {T : ℕ} [NeZero T] {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {L dist_sq : Fin T → ℝ} (hL : ∀ t, 0 < L t) (hd : ∀ t, 0 ≤ dist_sq t) :
    2 * Γ * ∑ t : Fin T, L t * (1 - adaptiveBetaFiniteHorizon T (L t) (dist_sq t)) * dist_sq t ≤
      2 * Γ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hterm : ∀ t : Fin T,
      L t * (1 - adaptiveBetaFiniteHorizon T (L t) (dist_sq t)) * dist_sq t ≤ 1 / (T : ℝ) := by
    intro t; rw [adaptiveBetaFiniteHorizon_def]; split_ifs with h0
    · simp [h0]
    · have hd_pos : 0 < dist_sq t := lt_of_le_of_ne (hd t) (Ne.symm h0)
      exact le_of_eq (by field_simp [hT_pos.ne', (hL t).ne', hd_pos.ne']; ring)
  have hsum : ∑ t : Fin T,
      L t * (1 - adaptiveBetaFiniteHorizon T (L t) (dist_sq t)) * dist_sq t ≤ 1 :=
    (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq (by simp)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * Γ)

/-- **Anytime summable adaptive momentum choice** $\beta_t = 1 - \frac{a_t}{L_t d_t}$
(clamped to `0` when $d_t = 0$) from Section 3 (`short_sections/cumulative.tex`, line 46). -/
noncomputable def adaptiveBetaSummable (a_t L_t dist_sq : ℝ) : ℝ :=
  if dist_sq = 0 then 0 else 1 - a_t / (L_t * dist_sq)

theorem adaptiveBetaSummable_def (a_t L_t dist_sq : ℝ) :
    adaptiveBetaSummable a_t L_t dist_sq =
      if dist_sq = 0 then 0 else 1 - a_t / (L_t * dist_sq) := rfl

/-- **Anytime summable cumulative error bound** (`short_sections/cumulative.tex`, line 46):
with $\beta_t = \mathrm{adaptiveBetaSummable}\,a_t\,L_t\,d_t$ where `0 < a_t` and `Summable a`,
the cumulative momentum error over any horizon `T` is bounded uniformly by
`2 * Γ * ∑' t, a t`. -/
theorem scaledLsvrg_summable_error_le {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {a L dist_sq : ℕ → ℝ} (ha_pos : ∀ t, 0 < a t) (ha_sum : Summable a)
    (hL : ∀ t, 0 < L t) (hd : ∀ t, 0 ≤ dist_sq t) (T : ℕ) :
    2 * Γ * ∑ t : Fin T,
        L t * (1 - adaptiveBetaSummable (a t) (L t) (dist_sq t)) * dist_sq t ≤
      2 * Γ * ∑' t, a t := by
  have hterm : ∀ t : Fin T,
      L t * (1 - adaptiveBetaSummable (a t) (L t) (dist_sq t)) * dist_sq t ≤ a t := by
    intro t; rw [adaptiveBetaSummable_def]; split_ifs with h0
    · simp only [h0, mul_zero]; exact (ha_pos t).le
    · have hd_pos : 0 < dist_sq t := lt_of_le_of_ne (hd t) (Ne.symm h0)
      exact le_of_eq (by field_simp [(hL t).ne', hd_pos.ne']; ring)
  have hfin_sum : ∑ t : Fin T,
      L t * (1 - adaptiveBetaSummable (a t) (L t) (dist_sq t)) * dist_sq t ≤
        ∑ t ∈ Finset.range T, a t := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_le_sum fun t _ ↦ hterm t
  exact mul_le_mul_of_nonneg_left
    (hfin_sum.trans (ha_sum.sum_le_tsum (Finset.range T) fun t _ ↦ (ha_pos t).le)) (by positivity)

end AdaptiveMomentumSchedules

/-! ### Prefactor Counterexample and End-to-End Anisotropic `Fin 2` Witness -/

section CounterexampleAndWitness

private noncomputable def coordProj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i 1)

private noncomputable def diagQuad2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * x.ofLp 0 ^ 2 + b * x.ofLp 1 ^ 2

private lemma diagQuad2_deriv_props (a b : ℝ) : Differentiable ℝ (diagQuad2 a b) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), gradient (diagQuad2 a b) x = (2 * a * x.ofLp 0) •
      EuclideanSpace.single 0 (1 : ℝ) + (2 * b * x.ofLp 1) • EuclideanSpace.single 1 (1 : ℝ)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      hessianDiag (diagQuad2 a b) x = Matrix.diagonal ![2 * a, 2 * b]) := by
  have hc : ∀ i (y : EuclideanSpace ℝ (Fin 2)), coordProj2 i y = y.ofLp i := fun i y ↦ by
    simp [coordProj2, EuclideanSpace.inner_single_left]
  have hfderiv1 : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt (diagQuad2 a b)
      ((2 * a * x.ofLp 0) • coordProj2 0 + (2 * b * x.ofLp 1) • coordProj2 1) x := fun x ↦ by
    have h0 : HasFDerivAt (fun y ↦ a • (coordProj2 0 y * coordProj2 0 y))
        ((2 * a * x.ofLp 0) • coordProj2 0) x := by
      convert (((coordProj2 0).hasFDerivAt (x := x)).mul
        ((coordProj2 0).hasFDerivAt (x := x))).const_smul a using 1
      ext v; simp [hc]; ring
    have h1 : HasFDerivAt (fun y ↦ b • (coordProj2 1 y * coordProj2 1 y))
        ((2 * b * x.ofLp 1) • coordProj2 1) x := by
      convert (((coordProj2 1).hasFDerivAt (x := x)).mul
        ((coordProj2 1).hasFDerivAt (x := x))).const_smul b using 1
      ext v; simp [hc]; ring
    convert h0.add h1 using 1; ext y; simp [diagQuad2, hc, sq]
  have hfd_eq : fderiv ℝ (diagQuad2 a b) = fun x ↦
      ((2 * a) * coordProj2 0 x) • coordProj2 0 + ((2 * b) * coordProj2 1 x) • coordProj2 1 := by
    ext x v; rw [(hfderiv1 x).fderiv]; simp [hc]
  refine ⟨fun x ↦ (hfderiv1 x).differentiableAt, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hfderiv1 x).fderiv, map_add, map_smul, map_smul]; ext v; simp [coordProj2]
  · rw [hessianDiag_def]
    have hfd2 : HasFDerivAt (fderiv ℝ (diagQuad2 a b))
        (((2 * a) • coordProj2 0).smulRight (coordProj2 0) +
          ((2 * b) • coordProj2 1).smulRight (coordProj2 1)) x := by
      rw [hfd_eq]; exact (((coordProj2 0).hasFDerivAt (x := x)).const_smul (2 * a)).smul_const
        (coordProj2 0) |>.add
        ((((coordProj2 1).hasFDerivAt (x := x)).const_smul (2 * b)).smul_const (coordProj2 1))
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hessianMatrix_apply,
        iteratedFDeriv_two_apply, hfd2.fderiv]
      fin_cases i <;> simp [hc, EuclideanSpace.single]
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma diagQuad2_lip_le {a b M r L : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) (hr : 0 < r) (hML : 2 * M / r ≤ L)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    precondDualNorm (r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (gradient (diagQuad2 a b) u - gradient (diagQuad2 a b) v) ≤
      L * precondNorm (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (u - v) := by
  have hgrad := (diagQuad2_deriv_props a b).2.1
  have hnorm_le : ‖gradient (diagQuad2 a b) u - gradient (diagQuad2 a b) v‖ ≤
      (2 * M) * ‖u - v‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, hgrad u, hgrad v]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, mul_one, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add]
    have ha2 : (2 * a) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
    have hb2 : (2 * b) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
    have h0 : (2 * a * u.ofLp 0 - 2 * a * v.ofLp 0) ^ 2 =
        (2 * a) ^ 2 * (u.ofLp 0 - v.ofLp 0) ^ 2 := by ring
    have h1 : (2 * b * u.ofLp 1 - 2 * b * v.ofLp 1) ^ 2 =
        (2 * b) ^ 2 * (u.ofLp 1 - v.ofLp 1) ^ 2 := by ring
    rw [h0, h1]; nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
  have hinv : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = r⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', mul_one, one_smul])
  have hsqrt_pos : 0 < √r := Real.sqrt_pos.mpr hr
  rw [precondDualNorm_def, hinv, precondQuad_smul_left, precondQuad_one_eq_norm_sq,
    Real.sqrt_mul (inv_nonneg.mpr hr.le), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _),
    precondNorm_def, precondQuad_smul_left, precondQuad_one_eq_norm_sq,
    Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg _)]
  have hlip1 : (√r)⁻¹ * ‖gradient (diagQuad2 a b) u - gradient (diagQuad2 a b) v‖ ≤
      (2 * M / r) * (√r * ‖u - v‖) := by
    calc (√r)⁻¹ * ‖gradient (diagQuad2 a b) u - gradient (diagQuad2 a b) v‖
        ≤ (√r)⁻¹ * ((2 * M) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hsqrt_pos.le)
      _ = (2 * M / r) * (√r * ‖u - v‖) := by
          field_simp [hsqrt_pos.ne', hr.ne']; rw [Real.sq_sqrt hr.le]; ring
  exact hlip1.trans (mul_le_mul_of_nonneg_right hML (by positivity))

private lemma geom_sum_fin_mul_sub (r : ℝ) (N : ℕ) :
    (1 - r) * ∑ k : Fin N, r ^ k.val = 1 - r ^ N := by
  induction N with | zero => simp | succ N ih =>
    rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma mat2_eq_smul_one {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h00 : M 0 0 = c) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h11 : M 1 1 = c) :
    M = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma diagQuad2_2_lip_hyp {f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf0 : f 0 = diagQuad2 1 (1 / 2)) (hf1 : f 1 = diagQuad2 (1 / 2) 1)
    {P : Matrix (Fin 2) (Fin 2) ℝ} {r L_t : ℝ} (hP : P = r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hr : 0 < r) (h2L : 2 / r ≤ L_t) (i : Fin 2) (u v : EuclideanSpace ℝ (Fin 2)) :
    precondDualNorm P (gradient (f i) u - gradient (f i) v) ≤ L_t * precondNorm P (u - v) := by
  rw [hP]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hf0]; exact diagQuad2_lip_le (by norm_num) le_rfl (by norm_num) (by norm_num) hr
      (by simpa only [mul_one] using h2L) u v
  · rw [hf1]; exact diagQuad2_lip_le (by norm_num) (by norm_num) (by norm_num) le_rfl hr
      (by simpa only [mul_one] using h2L) u v

/-- **Counterexample to the printed `4 / (α * p)` prefactor in Theorem `\ref{convergence}`**
(`short_sections/cumulative.tex`, lines 6–13): on `EuclideanSpace ℝ (Fin 2)` with `m = 1`,
`f _ x = (1 / 2) * ‖x‖ ^ 2`, `x₀ = e₀`, `x_star = 0`, `P₀ = I`, `d_update _ x = hessianDiag f x`,
`p = 1 / 2`, `α = 1`, `Γ = 1`, `L _ = 1`, `β _ = 1 - 1 / 1000`, `T = 10`, and the maximal
permitted step size `η t = min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1))) / L t = 3 / 28`,
every standing hypothesis of `scaledLsvrg_trajectory_convergence_harmonicAvg` holds and the
printed `4 / (α * p)` bound is **strictly violated**. -/
theorem exists_convergence_thm_prefactor_counterexample :
    ∃ (f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin 2)) (L : Fin 10 → ℝ) (η β : ℕ → ℝ)
      (d_update : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (p α Γ : ℝ),
      let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
      let s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          Matrix (Fin 2) (Fin 2) ℝ := (x₀, x₀, 1)
      0 < p ∧ p < 1 ∧ 0 < α ∧ 1 ≤ Γ ∧
      (∀ t : Fin 10, 0 < L t) ∧ (∀ k < 10, 0 < β k ∧ β k < 1) ∧
      (∀ t : Fin 10, η t.val = c / L t) ∧
      (∀ (t : Fin 10) (ht : 0 < t.val),
        α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + L ⟨t.val - 1, by omega⟩ / L t) ∧
      (∀ i : Fin 1, Differentiable ℝ (f i)) ∧
      (∀ x, finiteSumObj f x_star ≤ finiteSumObj f x) ∧
      finiteSumObj f x_star < finiteSumObj f x₀ ∧
      (∀ k < 10, ∀ x, d_update k x = hessianDiag (finiteSumObj f) x ∧
        (d_update k x).IsDiag ∧ (d_update k x).PosSemidef ∧ ∀ i, |d_update k x i i| ≤ Γ) ∧
      (∀ (t : Fin 10) (s) (_ : LsvrgReachable f η β d_update s₀ t.val s)
        (i : Fin 1) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
          let x_next := scaledSgdStep s.1 (η t.val) s.2.2 (lsvrgGrad f s.1 s.2.1 i)
          precondDualNorm s.2.2 (gradient (finiteSumObj f) (s.1 + u • (x_next - s.1)) -
            gradient (finiteSumObj f) s.1) ≤
              L t * precondNorm s.2.2 ((s.1 + u • (x_next - s.1)) - s.1)) ∧
      (∀ (t : Fin 10) (s) (_ : LsvrgReachable f η β d_update s₀ t.val s) (i : Fin 1),
        precondDualNorm s.2.2 (gradient (f i) s.1 - gradient (f i) s.2.1) ≤
          L t * precondNorm s.2.2 (s.1 - s.2.1)) ∧
      (4 / (α * p)) * (harmonicAvg L / (10 : ℝ)) *
        ((finiteSumObj f x₀ - finiteSumObj f x_star) +
          2 * Γ * ∑ t : Fin 10, L t * (1 - β t.val) *
            lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) s₀) <
      (1 / ∑ t : Fin 10, η t.val) *
        ∑ t : Fin 10, η t.val * lsvrgTrajExpect f p η β d_update t.val
          (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) s₀ := by
  let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : Fin 10 → ℝ := fun _ ↦ 1; let p : ℝ := 1 / 2; let α : ℝ := 1; let Γ : ℝ := 1
  let c : ℝ := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  let η : ℕ → ℝ := fun _ ↦ c; let β : ℕ → ℝ := fun _ ↦ 1 - 1 / 1000
  let d_update : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ x ↦ hessianDiag (finiteSumObj f) x
  have hc_eq : c = 3 / 28 := by simp only [c, α, p]; norm_num
  have hf_eq_dq : ∀ i : Fin 1, f i = diagQuad2 (1 / 2) (1 / 2) := fun _ ↦ by
    ext x; simp only [f, diagQuad2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hF_eq : finiteSumObj f = diagQuad2 (1 / 2) (1 / 2) := by
    ext x; simp only [finiteSumObj_def, Fin.sum_univ_one, hf_eq_dq 0, Nat.cast_one, div_one,
      one_mul]
  have hgrad_F : ∀ x : EuclideanSpace ℝ (Fin 2), gradient (finiteSumObj f) x = x := fun x ↦ by
    rw [hF_eq, (diagQuad2_deriv_props (1 / 2) (1 / 2)).2.1 x]
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hgrad_f : ∀ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)), gradient (f i) x = x := fun i x ↦ by
    rw [hf_eq_dq i, ← hF_eq, hgrad_F x]
  have hd_eq : ∀ k x, d_update k x = 1 := fun k x ↦ by
    simp only [d_update, hF_eq, (diagQuad2_deriv_props (1 / 2) (1 / 2)).2.2 x]
    exact (mat2_eq_smul_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      (one_smul _ _)
  have hstep_xP : ∀ (k' : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 1),
      x = ((25 / 28 : ℝ) ^ k') • x₀ →
        scaledSgdStep x (η k') 1 (lsvrgGrad f x y i) = ((25 / 28 : ℝ) ^ (k' + 1)) • x₀ ∧
        momentumPrecondStep (β k') 1 (d_update k'
          (scaledSgdStep x (η k') 1 (lsvrgGrad f x y i))) = 1 := fun k' x y i hx ↦ by
    have hg : lsvrgGrad f x y i = x := by
      rw [lsvrgGrad_def, hgrad_f i, hgrad_f i, hgrad_F]; abel
    have hpow_step : (25 / 28 : ℝ) ^ k' - (3 / 28 : ℝ) * (25 / 28 : ℝ) ^ k' =
        (25 / 28 : ℝ) ^ (k' + 1) := by ring
    have hx' : scaledSgdStep x (η k') 1 (lsvrgGrad f x y i) =
        ((25 / 28 : ℝ) ^ (k' + 1)) • x₀ := by
      rw [scaledSgdStep_def, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, hg, hx,
        show η k' = 3 / 28 from hc_eq, smul_smul, ← sub_smul, hpow_step]
    exact ⟨hx', by rw [hd_eq k', momentumPrecondStep_def, ← add_smul, add_sub_cancel, one_smul]⟩
  have hreach_inv : ∀ k s, LsvrgReachable f η β d_update (x₀, x₀, 1) k s →
      s.2.2 = 1 ∧ s.1 = ((25 / 28 : ℝ) ^ k) • x₀ ∧
        ∃ r ∈ Set.Icc (0 : ℝ) 1, s.2.1 = r • x₀ := fun k s hs ↦ by
    induction hs with
    | zero => exact ⟨rfl, by simp, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
    | @step_reset k' s' _ i ih =>
      obtain ⟨hP, hx, _⟩ := ih; obtain ⟨hx', hP'⟩ := hstep_xP k' s'.1 s'.2.1 i hx
      exact ⟨hP ▸ hP', hP ▸ hx', (25 / 28 : ℝ) ^ k',
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, hx⟩
    | @step_keep k' s' _ i ih =>
      obtain ⟨hP, hx, r, hr, hy⟩ := ih; obtain ⟨hx', hP'⟩ := hstep_xP k' s'.1 s'.2.1 i hx
      exact ⟨hP ▸ hP', hP ▸ hx', r, hr, hy⟩
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, EuclideanSpace.single, PiLp.norm_single]
  refine ⟨f, x₀, 0, L, η, β, d_update, p, α, Γ, by norm_num [p], by norm_num [p], by norm_num [α],
    by norm_num [Γ], fun _ ↦ by norm_num [L], fun _ _ ↦ by norm_num [β], fun _ ↦ by simp [η, L, c],
    fun _ _ ↦ by norm_num [α, p, L], fun i ↦ hf_eq_dq i ▸ (diagQuad2_deriv_props _ _).1,
    fun x ↦ by simp only [hF_eq, diagQuad2, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]; positivity,
    by simp [hF_eq, diagQuad2, x₀, EuclideanSpace.single],
    fun k _ x ↦ ⟨rfl, hd_eq k x ▸ Matrix.isDiag_one, hd_eq k x ▸ Matrix.PosDef.one.posSemidef,
      fun i ↦ by rw [hd_eq k x, Matrix.one_apply_eq]; norm_num [Γ]⟩,
    fun t s hs i u _ ↦ by
      obtain ⟨hP, _, _⟩ := hreach_inv t.val s hs
      dsimp only; rw [hP, precondDualNorm_one, precondNorm_one, hgrad_F, hgrad_F]; simp [L],
    fun t s hs i ↦ by
      obtain ⟨hP, _, _⟩ := hreach_inv t.val s hs
      rw [hP, precondDualNorm_one, precondNorm_one, hgrad_f i, hgrad_f i]; simp [L], ?_⟩
  have hgrad_exp : ∀ t : Fin 10, lsvrgTrajExpect f p η β d_update t.val
      (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) (x₀, x₀, 1) =
      (625 / 784 : ℝ) ^ t.val := fun t ↦ by
    rw [lsvrgTrajExpect_congr_on (by norm_num [p]) (by norm_num [p])
      (ψ := fun _ ↦ (625 / 784 : ℝ) ^ t.val) fun s hs ↦ ?_,
      lsvrgTrajExpect_const f p η β d_update t.val _ _]
    obtain ⟨hP, hx, _⟩ := hreach_inv t.val s hs
    rw [hP, precondDualNorm_one, hgrad_F, hx, norm_smul, hx₀_norm, mul_one,
      Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm t.val 2, pow_mul]; norm_num
  have hdist_le : ∀ t : Fin 10, lsvrgTrajExpect f p η β d_update (t.val + 1)
      (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) (x₀, x₀, 1) ≤ 1 := fun t ↦
    (lsvrgTrajExpect_mono_on (by norm_num [p]) (by norm_num [p]) (ψ := fun _ ↦ (1 : ℝ))
      fun s hs ↦ by
        obtain ⟨_, hx, r, ⟨hr0, hr1⟩, hy⟩ := hreach_inv (t.val + 1) s hs
        rw [hx, hy, ← sub_smul, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
        have hpow0 : (0 : ℝ) ≤ (25 / 28 : ℝ) ^ (t.val + 1) := by positivity
        have hpow1 : (25 / 28 : ℝ) ^ (t.val + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith).trans_eq (lsvrgTrajExpect_const f p η β d_update (t.val + 1) 1 _)
  have hlhs_le : (4 / (α * p)) * (harmonicAvg L / (10 : ℝ)) *
      ((finiteSumObj f x₀ - finiteSumObj f 0) + 2 * Γ * ∑ t : Fin 10, L t * (1 - β t.val) *
        lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2)
          (x₀, x₀, 1)) ≤ 416 / 1000 := by
    have hH : harmonicAvg L = 1 := harmonicAvg_const one_ne_zero
    have hf0 : finiteSumObj f x₀ - finiteSumObj f 0 = 1 / 2 := by
      simp [hF_eq, diagQuad2, x₀, EuclideanSpace.single]
    have hsum_dist : ∑ t : Fin 10, L t * (1 - β t.val) * lsvrgTrajExpect f p η β d_update
        (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) (x₀, x₀, 1) ≤ 10 / 1000 := by
      have hsum10 : (∑ _ : Fin 10, (1 / 1000 : ℝ)) = 10 / 1000 := by simp; norm_num
      refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq hsum10
      have h1 := hdist_le t
      have hLb : L t * (1 - β t.val) = 1 / 1000 := by dsimp [L, β]; norm_num
      rw [hLb]; linarith
    have hpref : (4 / (α * p)) * (harmonicAvg L / (10 : ℝ)) = 4 / 5 := by
      rw [hH]; dsimp [α, p]; norm_num
    have hG : (2 : ℝ) * Γ = 2 := by dsimp [Γ]; norm_num
    rw [hpref, hf0, hG]
    have hinner : (1 / 2 : ℝ) + 2 * ∑ t : Fin 10, L t * (1 - β t.val) *
        lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2)
          (x₀, x₀, 1) ≤ 1 / 2 + 2 * (10 / 1000) := by linarith
    exact (mul_le_mul_of_nonneg_left hinner (by norm_num)).trans_eq (by norm_num)
  have hrhs_eq : (1 / ∑ t : Fin 10, η t.val) * ∑ t : Fin 10, η t.val *
      lsvrgTrajExpect f p η β d_update t.val (fun s ↦ precondDualNorm s.2.2
        (gradient (finiteSumObj f) s.1) ^ 2) (x₀, x₀, 1) =
      (1 / 10 : ℝ) * ∑ t : Fin 10, (625 / 784 : ℝ) ^ t.val := by
    simp_rw [hgrad_exp]; have hc_val : ∀ t : Fin 10, η t.val = 3 / 28 := fun _ ↦ hc_eq
    simp_rw [hc_val, ← Finset.mul_sum]; simp; ring
  have hgeom : (42 / 100 : ℝ) < (1 / 10 : ℝ) * ∑ t : Fin 10, (625 / 784 : ℝ) ^ t.val := by
    have hg := geom_sum_fin_mul_sub (625 / 784 : ℝ) 10
    have hnum : (42 / 10 : ℝ) * (1 - 625 / 784) < 1 - (625 / 784 : ℝ) ^ 10 := by norm_num
    nlinarith
  rw [hrhs_eq]; linarith

/-- **Genuine end-to-end anisotropic `Fin 2` witness for `Scaled L-SVRG` harmonic-average
convergence**: on `EuclideanSpace ℝ (Fin 2)` with `m = 2` distinct anisotropic quadratic
components `f₀(x) = x₀² + (1/2) x₁²` and `f₁(x) = (1/2) x₀² + x₁²` (`finiteSumObj f 0 = 0`,
global minimum at `0`, `x₀ = e₀ + e₁`), a `T = 2` horizon with varying local smoothness constants
`L = ![3, 2]` (`harmonicAvg L = 12 / 5 < 5 / 2`), `p = 1 / 2`, `α = 1`, `β _ = 1 / 2`, `Γ = 2`,
and `d_update _ x = hessianDiag (finiteSumObj f) x` instantiates
`scaledLsvrg_trajectory_convergence_harmonicAvg`. -/
theorem exists_scaledLsvrg_harmonicAvg_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (L : Fin 2 → ℝ) (η β : ℕ → ℝ)
      (d_update : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (p α Γ : ℝ),
      let c := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
      let s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          Matrix (Fin 2) (Fin 2) ℝ := (x₀, x₀, 1)
      finiteSumObj f 0 = 0 ∧ (∀ x, finiteSumObj f 0 ≤ finiteSumObj f x) ∧
      finiteSumObj f 0 < finiteSumObj f x₀ ∧ f 0 ≠ f 1 ∧
      0 < p ∧ p < 1 ∧ 0 < α ∧ 1 ≤ Γ ∧ (∀ t : Fin 2, 0 < L t) ∧
      harmonicAvg L < (1 / 2 : ℝ) * ∑ t : Fin 2, L t ∧
      (∀ k < 2, 0 < β k ∧ β k ≤ 1) ∧ (∀ t : Fin 2, η t.val = c / L t) ∧
      (∀ k < 2, ∀ x, d_update k x = hessianDiag (finiteSumObj f) x) ∧
      (1 / ∑ t : Fin 2, η t.val) *
          ∑ t : Fin 2, η t.val * lsvrgTrajExpect f p η β d_update t.val
            (fun s ↦ precondDualNorm s.2.2 (gradient (finiteSumObj f) s.1) ^ 2) s₀ ≤
        (4 / c) * (harmonicAvg L / (2 : ℝ)) *
          ((finiteSumObj f x₀ - finiteSumObj f 0) +
            2 * Γ * ∑ t : Fin 2, L t * (1 - β t.val) *
              lsvrgTrajExpect f p η β d_update (t.val + 1) (fun s ↦ ‖s.1 - s.2.1‖ ^ 2) s₀) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then diagQuad2 1 (1 / 2) x else diagQuad2 (1 / 2) 1 x
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let L : Fin 2 → ℝ := ![3, 2]; let p : ℝ := 1 / 2; let α : ℝ := 1; let Γ : ℝ := 2
  let c : ℝ := min ((α * p) / 3) ((3 / 4) * (p / (5 * p + 1)))
  let η : ℕ → ℝ := fun k ↦ if hk : k < 2 then c / L ⟨k, hk⟩ else 0
  let β : ℕ → ℝ := fun _ ↦ 1 / 2
  let d_update : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ x ↦ hessianDiag (finiteSumObj f) x
  have hf0 : f 0 = diagQuad2 1 (1 / 2) := funext fun x ↦ by simp [f]
  have hf1 : f 1 = diagQuad2 (1 / 2) 1 := funext fun x ↦ by simp [f]
  have hF_eq : finiteSumObj f = diagQuad2 (3 / 4) (3 / 4) := by
    ext x; simp only [finiteSumObj_def, Fin.sum_univ_two, f, diagQuad2, ↓reduceIte, one_ne_zero,
      Nat.cast_ofNat]; ring
  have hd_eq : ∀ k x, d_update k x = (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k x ↦ by
    simp only [d_update, hF_eq, (diagQuad2_deriv_props (3 / 4) (3 / 4)).2.2 x]
    exact mat2_eq_smul_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ s, LsvrgReachable f η β d_update (x₀, x₀, 1) 0 s →
      s.2.2 = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by intro s hs; cases hs; simp
  have hP1 : ∀ s, LsvrgReachable f η β d_update (x₀, x₀, 1) 1 s →
      s.2.2 = (5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun s hs ↦ by
    cases hs with | step_reset hs0 _ | step_keep hs0 _ =>
      cases hs0; simp only [hd_eq, momentumPrecondStep_def, β]
      exact mat2_eq_smul_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmin : ∀ x, finiteSumObj f 0 ≤ finiteSumObj f x := fun x ↦ by
    simp only [hF_eq, diagQuad2, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]; positivity
  have hL_pos : ∀ t : Fin 2, 0 < L t := fun t ↦ by fin_cases t <;> simp [L]
  have hη_eq : ∀ t : Fin 2, η t.val = c / L t := fun t ↦ by
    simp only [η, t.isLt, ↓reduceDIte, Fin.eta]
  have hf0_lt : finiteSumObj f 0 < finiteSumObj f x₀ := by
    simp [hF_eq, diagQuad2, x₀, EuclideanSpace.single]
  have hf_ne : f 0 ≠ f 1 := fun heq ↦ by
    have h := congr_fun heq (EuclideanSpace.single 0 1)
    simp [f, diagQuad2, EuclideanSpace.single] at h
  have hharm : harmonicAvg L < (1 / 2 : ℝ) * ∑ t : Fin 2, L t := by
    rw [harmonicAvg_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]; norm_num
  have hα_ratio : ∀ (t : Fin 2) (_ : 0 < t.val),
      α ^ 2 * p ^ 2 ≤ p ^ 2 - 1 + L ⟨t.val - 1, by omega⟩ / L t := fun t ht ↦ by
    have ht1 : t = 1 := Fin.ext (by omega); subst ht1; norm_num [α, p, L]
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (f i) := fun i ↦ by
    fin_cases i; exacts [(diagQuad2_deriv_props 1 (1 / 2)).1, (diagQuad2_deriv_props (1 / 2) 1).1]
  have hd_diag : ∀ k < 2, ∀ x, (d_update k x).IsDiag := fun k _ x ↦
    hd_eq k x ▸ Matrix.isDiag_one.smul _
  have hd_psd : ∀ k < 2, ∀ x, (d_update k x).PosSemidef := fun k _ x ↦
    hd_eq k x ▸ Matrix.PosDef.one.posSemidef.smul (by norm_num)
  have hd_bd : ∀ k < 2, ∀ x i, |d_update k x i i| ≤ Γ := fun k _ x i ↦ by
    rw [hd_eq k x, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; norm_num [Γ]
  exact ⟨f, x₀, L, η, β, d_update, p, α, Γ, by simp [hF_eq, diagQuad2], hmin, hf0_lt, hf_ne,
    by norm_num [p], by norm_num [p], by norm_num [α], by norm_num [Γ], hL_pos, hharm,
    fun _ _ ↦ by norm_num [β], hη_eq, fun _ _ _ ↦ rfl,
    scaledLsvrg_trajectory_convergence_harmonicAvg (by norm_num [p]) (by norm_num [p])
      (by norm_num [α]) (by norm_num [Γ]) hL_pos (fun _ _ ↦ by norm_num [β])
      (fun _ _ ↦ by norm_num [β]) hη_eq hα_ratio hf_diff hmin hd_diag hd_psd hd_bd
      (fun t s hs i u _ ↦ by
        dsimp only; rw [hF_eq]; fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] at hs ⊢
        · rw [hP0 s hs]
          exact diagQuad2_lip_le (M := 3 / 4) (by norm_num) le_rfl (by norm_num) le_rfl one_pos
            (by norm_num [L]) _ s.1
        · rw [hP1 s hs]
          exact diagQuad2_lip_le (M := 3 / 4) (by norm_num) le_rfl (by norm_num) le_rfl
            (by norm_num) (by norm_num [L]) _ s.1)
      (fun t s hs i ↦ by
        fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] at hs ⊢
        · exact diagQuad2_2_lip_hyp hf0 hf1 (hP0 s hs) one_pos (by norm_num [L]) i s.1 s.2.1
        · exact diagQuad2_2_lip_hyp hf0 hf1 (hP1 s hs) (by norm_num) (by norm_num [L]) i s.1 s.2.1)⟩

end CounterexampleAndWitness

end Papers.arxiv_2210_11869
