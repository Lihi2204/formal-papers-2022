module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v3),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2206_08195.FGBFI

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FGBFI Algorithm 1, Time Reversal, Asymptotics, and Lorenz/Tangent Applications

Formalization of Algorithm 1 (Section 2), forward/backward cancellation (Section 3),
step-size asymptotics (Section 4), tangent asymptote localization (Section 1),
and Lorenz uniform compact trapping (Section 1) in Alexander N. Pchelintsev,
"On a High-Precision Method for Studying Attractors of Dynamical Systems and Systems of Explosive
Type" (`arXiv:2206.08195v3`):

1. **Algorithm 1 (Section 2)**: stopping index `fgbfiStopIndex`, variable-step advance
   `fgbfiStep`, full trajectory iterator `fgbfiRun`, uniform step lower bound on balls, finite
   termination (`fgbfiRun_terminates`), forward/backward time-reversal symmetry, and `O(‖x‖⁻²)`
   step-size asymptotic when `0 < S.mu`.
2. **Tangent asymptote localization (Section 1) & Lorenz dissipation**:
   explicit `tan` solution and vertical asymptote at `π / 2`, proof that every FGBFI step from
   `t₀ ∈ [0, π / 2)` stays strictly below `π / 2` (`fgbfiTau_tanExplosionODE_add_lt_pi_div_two`),
   and global forward existence and uniform compact trapping for `lorenzODE` (`σ > 0`, `b > 0`).

## Main declarations

- `Papers.arxiv_2206_08195.fgbfiStopIndex`, `Papers.arxiv_2206_08195.fgbfiStep`,
  `Papers.arxiv_2206_08195.fgbfiRun`, `Papers.arxiv_2206_08195.fgbfiRun_terminates`,
  `Papers.arxiv_2206_08195.fgbfiRun_termination_spec`,
  `Papers.arxiv_2206_08195.fgbfiSeries_backward_forward_cancel`,
  `Papers.arxiv_2206_08195.fgbfiSeries_forward_backward_cancel`,
  `Papers.arxiv_2206_08195.fgbfiTau_isBigO`: Algorithm 1, time reversal, and `O(‖x‖⁻²)`
  asymptotic.
- `Papers.arxiv_2206_08195.isQuadraticODESolAt_tanExplosionODE_tan`,
  `Papers.arxiv_2206_08195.hasVerticalAsymptoteAt_tan_pi_div_two`,
  `Papers.arxiv_2206_08195.fgbfiTau_tanExplosionODE_add_lt_pi_div_two`: tangent explosion
  localization.
- `Papers.arxiv_2206_08195.lorenzODE_existsUnique_globalForward_bounded`,
  `Papers.arxiv_2206_08195.lorenzODE_uniform_absorbing`: Lorenz global trapping and uniform
  absorbing ball.

## Source correspondence

- Section 1 (Lorenz system, line 111): `lorenzODE_existsUnique_globalForward_bounded`,
  `lorenzODE_uniform_absorbing`.
- Section 1 (tangent test equation & asymptote): `isQuadraticODESolAt_tanExplosionODE_tan`,
  `hasVerticalAsymptoteAt_tan_pi_div_two`, `eqOn_tan_of_isQuadraticODESolOn_tanExplosionODE`.
- Section 2 (convergence estimate & Algorithm 1): `fgbfiStopIndex`, `fgbfiStep`, `fgbfiRun`,
  `fgbfiRun_terminates`, `fgbfiRun_termination_spec`.
- Section 3 (line 280): `fgbfiSeries_backward_forward_cancel`,
  `fgbfiSeries_forward_backward_cancel`.
- Section 4 (lines 562–570): `fgbfiTau_isBigO`, `fgbfiTau_tanExplosionODE_add_lt_pi_div_two`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Matrix Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_08195

/-! ### 1. Algorithm 1, Time Reversal, Asymptotics, Tangent Localization & Lorenz Trapping -/

section AlgorithmAndApplications

variable {n : ℕ}

/-- Stopping degree `i* ≥ 1`: the least `i ≥ 1` satisfying
`‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i < epsPw` (defaulting to `1` if none exists). -/
def fgbfiStopIndex (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    (Δt epsPw : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 1 ≤ i ∧ ‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i < epsPw then
    Nat.find h
  else 1

/-- `fgbfiStopIndex` is always at least `1`. -/
theorem one_le_fgbfiStopIndex (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    (Δt epsPw : ℝ) :
    1 ≤ fgbfiStopIndex S x₀ Δt epsPw := by
  classical
  dsimp only [fgbfiStopIndex]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Under `0 < δ`, `0 < epsPw`, and `|Δt| ≤ fgbfiTau S x₀ δ`, `fgbfiStopIndex S x₀ Δt epsPw`
satisfies `1 ≤ i*` and `‖fgbfiCoeff S x₀ i*‖ * |Δt| ^ i* < epsPw`. -/
theorem fgbfiStopIndex_spec (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ epsPw Δt : ℝ} (hδ : 0 < δ) (heps : 0 < epsPw) (hΔt : |Δt| ≤ fgbfiTau S x₀ δ) :
    1 ≤ fgbfiStopIndex S x₀ Δt epsPw ∧
      ‖fgbfiCoeff S x₀ (fgbfiStopIndex S x₀ Δt epsPw)‖ * |Δt| ^ (fgbfiStopIndex S x₀ Δt epsPw) <
        epsPw := by
  classical
  obtain ⟨N, hN1, hN⟩ := exists_fgbfi_stopping_index S x₀ hδ heps hΔt
  have hex : ∃ i : ℕ, 1 ≤ i ∧ ‖fgbfiCoeff S x₀ i‖ * |Δt| ^ i < epsPw := ⟨N, hN1, (hN N le_rfl).1⟩
  have hspec := Nat.find_spec hex
  have hdef : fgbfiStopIndex S x₀ Δt epsPw = Nat.find hex := by
    simp only [fgbfiStopIndex, dite_eq_left hex]
  rwa [← hdef] at hspec

/-- Single integration step `(ct, x) ↦ (ct', x')` clamping `Δt = min (fgbfiTau S x δ) (T - ct)`
and taking signed step `way * Δt`. -/
def fgbfiStep (S : QuadraticODE n) (δ epsPw T way : ℝ)
    (ct : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  let dt0 := fgbfiTau S x δ
  let Δt := if dt0 > T - ct then T - ct else dt0
  let ct' := if dt0 > T - ct then T else ct + dt0
  let stop := fgbfiStopIndex S x Δt epsPw
  (ct', fgbfiPartialSum S x stop (way * Δt))

/-- Defining formula for `fgbfiStep`. -/
theorem fgbfiStep_def (S : QuadraticODE n) (δ epsPw T way : ℝ) :
    fgbfiStep S δ epsPw T way = fun ct x ↦
      let dt0 := fgbfiTau S x δ
      let Δt := if dt0 > T - ct then T - ct else dt0
      let ct' := if dt0 > T - ct then T else ct + dt0
      (ct', fgbfiPartialSum S x (fgbfiStopIndex S x Δt epsPw) (way * Δt)) :=
  rfl

/-- Exact time advance of `fgbfiStep`: `(fgbfiStep ... ct x).1 = ct + min (τ(x)) (T - ct)`. -/
theorem fgbfiStep_fst_eq (S : QuadraticODE n) (δ epsPw T way ct : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fgbfiStep S δ epsPw T way ct x).1 = ct + min (fgbfiTau S x δ) (T - ct) := by
  simp only [fgbfiStep_def]
  split_ifs with h
  · rw [min_eq_right h.le]
    ring
  · rw [min_eq_left (not_lt.mp h)]

/-- Step truncation error of `fgbfiStep` relative to the exact ODE series solution. -/
theorem fgbfiStep_error_le (S : QuadraticODE n) {δ epsPw T way ct : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hδ : 0 < δ) (hct : ct ≤ T) (hway : |way| = 1) :
    let Δt := min (fgbfiTau S x δ) (T - ct)
    let N := fgbfiStopIndex S x Δt epsPw
    ‖(fgbfiStep S δ epsPw T way ct x).2 - fgbfiSeries S x (way * Δt)‖ ≤
      (Δt * fgbfiH2 S x) ^ (N + 1) / (1 - Δt * fgbfiH2 S x) := by
  intro Δt N
  have hdt_nn : 0 ≤ Δt := le_min (fgbfiTau_pos S x hδ).le (sub_nonneg.mpr hct)
  have hdt_le : Δt ≤ fgbfiTau S x δ := min_le_left _ _
  have habs : |way * Δt| = Δt := by rw [abs_mul, hway, one_mul, abs_of_nonneg hdt_nn]
  have hmul : |way * Δt| * fgbfiH2 S x < 1 := by
    rw [habs]
    exact (mul_le_mul_of_nonneg_right hdt_le (fgbfiH2_nonneg S x)).trans_lt
      (fgbfiTau_mul_fgbfiH2_lt_one S x hδ)
  have hstep_snd : (fgbfiStep S δ epsPw T way ct x).2 = fgbfiPartialSum S x N (way * Δt) := by
    simp only [fgbfiStep_def, Δt, N]
    split_ifs with h
    · rw [min_eq_right h.le]
    · rw [min_eq_left (not_lt.mp h)]
  rw [hstep_snd, norm_sub_rev]
  have hbound := norm_fgbfiSeries_sub_partialSum_le S x N hmul
  rwa [habs] at hbound

/-- Multi-step state trajectory `(ct, X_l, ended)` iterating `fgbfiStep` until `R < ‖next.2‖` or
`next.1 = T`. -/
def fgbfiRun (S : QuadraticODE n) (δ epsPw T way R : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → ℝ × EuclideanSpace ℝ (Fin n) × Bool
  | 0 => (0, x₀, false)
  | l + 1 => by
    classical
    exact
      let prev := fgbfiRun S δ epsPw T way R x₀ l
      if prev.2.2 then prev
      else
        let next := fgbfiStep S δ epsPw T way prev.1 prev.2.1
        (next.1, next.2, if R < ‖next.2‖ ∨ next.1 = T then true else false)

/-- Finite termination of `fgbfiRun`: for any `0 < δ`, `0 ≤ T`, and `x₀ ∈ closedBall 0 R`,
`fgbfiRun S δ epsPw T way R x₀` reaches `ended = true` in finitely many steps. -/
theorem fgbfiRun_terminates (S : QuadraticODE n) {δ epsPw T R : ℝ} (way : ℝ)
    (hδ : 0 < δ) (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ∃ L : ℕ, (fgbfiRun S δ epsPw T way R x₀ L).2.2 = true := by
  let denom : ℝ := ‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * max R 1 +
    S.mu * (max R 1) ^ 2 + δ
  have hdenom : 0 < denom := by
    have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
    have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
    have hmu : 0 ≤ S.mu := S.mu_nonneg
    have hR1 : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right R 1)
    dsimp only [denom]
    positivity
  set τmin : ℝ := 1 / denom
  have hτmin : 0 < τmin := div_pos zero_lt_one hdenom
  have hinv : ∀ l : ℕ,
      (fgbfiRun S δ epsPw T way R x₀ l).2.2 = false →
        (l : ℝ) * τmin ≤ (fgbfiRun S δ epsPw T way R x₀ l).1 ∧
          (fgbfiRun S δ epsPw T way R x₀ l).1 ≤ T ∧
          (fgbfiRun S δ epsPw T way R x₀ l).2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · simp [fgbfiRun]
      · simpa [fgbfiRun] using hT
      · simpa [fgbfiRun] using hx₀
    | succ l ih =>
      intro hfalse
      by_cases hprev_end : (fgbfiRun S δ epsPw T way R x₀ l).2.2 = true
      · simp [fgbfiRun, hprev_end] at hfalse
      · have hprev_false : (fgbfiRun S δ epsPw T way R x₀ l).2.2 = false :=
          Bool.eq_false_iff.mpr (by simp [hprev_end])
        obtain ⟨hl_time, hl_leT, hl_ball⟩ := ih hprev_false
        set prev := fgbfiRun S δ epsPw T way R x₀ l
        set next := fgbfiStep S δ epsPw T way prev.1 prev.2.1
        have hrun_eq :
            fgbfiRun S δ epsPw T way R x₀ (l + 1) =
              (next.1, next.2, if R < ‖next.2‖ ∨ next.1 = T then true else false) := by
          classical
          simp [fgbfiRun, prev, next, hprev_false]
        rw [hrun_eq] at hfalse ⊢
        have hnot_cond : ¬ (R < ‖next.2‖ ∨ next.1 = T) := by
          intro hc
          simp [hc] at hfalse
        have hnorm_le : ‖next.2‖ ≤ R := not_lt.mp (fun h ↦ hnot_cond (Or.inl h))
        have hne_T : next.1 ≠ T := fun h ↦ hnot_cond (Or.inr h)
        have hstep_eq : next.1 = prev.1 + min (fgbfiTau S prev.2.1 δ) (T - prev.1) :=
          fgbfiStep_fst_eq S δ epsPw T way prev.1 prev.2.1
        have hle_T : next.1 ≤ T := by
          rw [hstep_eq]
          linarith [min_le_right (fgbfiTau S prev.2.1 δ) (T - prev.1)]
        have htau_ge : τmin ≤ fgbfiTau S prev.2.1 δ :=
          fgbfiTau_ge_of_mem_closedBall S hδ hl_ball
        have hmin_ge : τmin ≤ min (fgbfiTau S prev.2.1 δ) (T - prev.1) := by
          rcases le_total (fgbfiTau S prev.2.1 δ) (T - prev.1) with hle | hlt
          · rwa [min_eq_left hle]
          · exfalso
            apply hne_T
            rw [hstep_eq, min_eq_right hlt]
            ring
        refine ⟨?_, hle_T, ?_⟩
        · push_cast
          nlinarith [hstep_eq]
        · rwa [mem_closedBall_zero_iff]
  obtain ⟨L, hL⟩ := exists_nat_gt (T / τmin)
  refine ⟨L, ?_⟩
  by_contra hnot
  have hfalse : (fgbfiRun S δ epsPw T way R x₀ L).2.2 = false := Bool.eq_false_iff.mpr hnot
  obtain ⟨hL_lo, hL_hi, -⟩ := hinv L hfalse
  have hTL : T < (L : ℝ) * τmin := (div_lt_iff₀ hτmin).mp hL
  linarith

/-- Termination state characterization for `fgbfiRun`: under `0 < δ`, `0 ≤ T`, and
`x₀ ∈ closedBall 0 R`, the first terminating iterate `L` satisfies `ended = true`, `ct ≤ T`,
and either `R < ‖X_L‖` or `ct = T`. -/
theorem fgbfiRun_termination_spec (S : QuadraticODE n) {δ epsPw T R : ℝ} (way : ℝ)
    (hδ : 0 < δ) (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    ∃ L : ℕ,
      (fgbfiRun S δ epsPw T way R x₀ L).2.2 = true ∧
      (fgbfiRun S δ epsPw T way R x₀ L).1 ≤ T ∧
      (R < ‖(fgbfiRun S δ epsPw T way R x₀ L).2.1‖ ∨
        (fgbfiRun S δ epsPw T way R x₀ L).1 = T) := by
  classical
  have hex : ∃ L : ℕ, (fgbfiRun S δ epsPw T way R x₀ L).2.2 = true :=
    fgbfiRun_terminates S way hδ hT hx₀
  set L : ℕ := Nat.find hex
  have hL_true : (fgbfiRun S δ epsPw T way R x₀ L).2.2 = true := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · have h0 : (fgbfiRun S δ epsPw T way R x₀ 0).2.2 = false := rfl
    rw [hL0, h0] at hL_true
    exact absurd hL_true Bool.false_ne_true
  · obtain ⟨l, hLl⟩ : ∃ l : ℕ, L = l + 1 := ⟨L - 1, (Nat.sub_add_cancel hLpos).symm⟩
    have hlt : l < Nat.find hex := by
      change l < L
      rw [hLl]
      exact Nat.lt_succ_self l
    have hl_not : (fgbfiRun S δ epsPw T way R x₀ l).2.2 ≠ true :=
      Nat.find_min hex hlt
    have hl_false : (fgbfiRun S δ epsPw T way R x₀ l).2.2 = false :=
      Bool.eq_false_iff.mpr hl_not
    set prev := fgbfiRun S δ epsPw T way R x₀ l
    set next := fgbfiStep S δ epsPw T way prev.1 prev.2.1
    have hrun_eq :
        fgbfiRun S δ epsPw T way R x₀ (l + 1) =
          (next.1, next.2, if R < ‖next.2‖ ∨ next.1 = T then true else false) := by
      simp [fgbfiRun, prev, next, hl_false]
    rw [hLl] at hL_true
    refine ⟨l + 1, hL_true, ?_, ?_⟩
    · rw [hrun_eq, fgbfiStep_fst_eq]
      linarith [min_le_right (fgbfiTau S prev.2.1 δ) (T - prev.1)]
    · rw [hrun_eq] at hL_true ⊢
      by_contra hnot
      simp [hnot] at hL_true

/-- Forward-then-backward time-reversal identity: for `0 ≤ Δt` with `Δt ≤ fgbfiTau S x₀ δ` and
`Δt ≤ fgbfiTau S (fgbfiSeries S x₀ Δt) δ` (`0 < δ`), reversing by `-Δt` recovers `x₀`. -/
theorem fgbfiSeries_backward_forward_cancel (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {δ Δt : ℝ} (hδ : 0 < δ) (hΔt_nn : 0 ≤ Δt)
    (hfwd : Δt ≤ fgbfiTau S x₀ δ)
    (hbwd : Δt ≤ fgbfiTau S (fgbfiSeries S x₀ Δt) δ) :
    fgbfiSeries S (fgbfiSeries S x₀ Δt) (-Δt) = x₀ := by
  let x₁ := fgbfiSeries S x₀ Δt
  have hsol₁ : IsQuadraticODESolOn S (fgbfiSeries S x₀) (Icc 0 Δt) := by
    have h := isQuadraticODESolOn_fgbfiSeries S x₀ (t₀ := 0) hδ
    intro t ht
    have hsub : Icc 0 Δt ⊆ Icc (0 - fgbfiTau S x₀ δ) (0 + fgbfiTau S x₀ δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, hfwd], by linarith [hs.2, hfwd]⟩
    simpa only [sub_zero] using (h t (hsub ht)).mono hsub
  have hsol₂ : IsQuadraticODESolOn S (fun t ↦ fgbfiSeries S x₁ (t - Δt)) (Icc 0 Δt) := by
    have h := isQuadraticODESolOn_fgbfiSeries S x₁ (t₀ := Δt) hδ
    intro t ht
    have hsub : Icc 0 Δt ⊆ Icc (Δt - fgbfiTau S x₁ δ) (Δt + fgbfiTau S x₁ δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, hbwd], by linarith [hs.2, hbwd]⟩
    exact (h t (hsub ht)).mono hsub
  have heq : EqOn (fgbfiSeries S x₀) (fun t ↦ fgbfiSeries S x₁ (t - Δt)) (Icc 0 Δt) :=
    ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (right_mem_Icc.mpr hΔt_nn)
      (by simp [x₁])
      (fun t ht ↦ (hsol₁ t ht).continuousWithinAt)
      (fun t ht ↦ (hsol₂ t ht).continuousWithinAt)
      hsol₁ hsol₂ (fun t _ ↦ S.analyticAt_eval _)
  have h0 := heq (left_mem_Icc.mpr hΔt_nn)
  simpa [x₁, zero_sub] using h0.symm

/-- Backward-then-forward time-reversal identity: for `0 ≤ Δt` with `Δt ≤ fgbfiTau S x₀ δ` and
`Δt ≤ fgbfiTau S (fgbfiSeries S x₀ (-Δt)) δ` (`0 < δ`), integrating forward by `Δt` recovers
`x₀`. -/
theorem fgbfiSeries_forward_backward_cancel (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {δ Δt : ℝ} (hδ : 0 < δ) (hΔt_nn : 0 ≤ Δt)
    (hbwd : Δt ≤ fgbfiTau S x₀ δ)
    (hfwd : Δt ≤ fgbfiTau S (fgbfiSeries S x₀ (-Δt)) δ) :
    fgbfiSeries S (fgbfiSeries S x₀ (-Δt)) Δt = x₀ := by
  let x₁ := fgbfiSeries S x₀ (-Δt)
  have hsol₁ : IsQuadraticODESolOn S (fgbfiSeries S x₀) (Icc (-Δt) 0) := by
    have h := isQuadraticODESolOn_fgbfiSeries S x₀ (t₀ := 0) hδ
    intro t ht
    have hsub : Icc (-Δt) 0 ⊆ Icc (0 - fgbfiTau S x₀ δ) (0 + fgbfiTau S x₀ δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, hbwd], by linarith [hs.2, hbwd]⟩
    simpa only [sub_zero] using (h t (hsub ht)).mono hsub
  have hsol₂ : IsQuadraticODESolOn S (fun t ↦ fgbfiSeries S x₁ (t - (-Δt))) (Icc (-Δt) 0) := by
    have h := isQuadraticODESolOn_fgbfiSeries S x₁ (t₀ := -Δt) hδ
    intro t ht
    have hsub : Icc (-Δt) 0 ⊆ Icc (-Δt - fgbfiTau S x₁ δ) (-Δt + fgbfiTau S x₁ δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, hfwd], by linarith [hs.2, hfwd]⟩
    exact (h t (hsub ht)).mono hsub
  have heq : EqOn (fgbfiSeries S x₀) (fun t ↦ fgbfiSeries S x₁ (t - (-Δt))) (Icc (-Δt) 0) :=
    ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (left_mem_Icc.mpr (neg_nonpos.mpr hΔt_nn))
      (by simp [x₁])
      (fun t ht ↦ (hsol₁ t ht).continuousWithinAt)
      (fun t ht ↦ (hsol₂ t ht).continuousWithinAt)
      hsol₁ hsol₂ (fun t _ ↦ S.analyticAt_eval _)
  have h0 := heq (right_mem_Icc.mpr (neg_nonpos.mpr hΔt_nn))
  simpa [x₁] using h0.symm

/-- Asymptotic step bound `fgbfiTau S x₀ δ ≤ (S.mu * ‖x₀‖ ^ 2)⁻¹` for `1 < ‖x₀‖` when `0 < S.mu`
and `0 ≤ δ`. -/
theorem fgbfiTau_le_inv_mu_mul_norm_sq (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hmu : 0 < S.mu) (hδ : 0 ≤ δ) (hx : 1 < ‖x₀‖) :
    fgbfiTau S x₀ δ ≤ (S.mu * ‖x₀‖ ^ 2)⁻¹ := by
  have hx_pos : 0 < ‖x₀‖ := zero_lt_one.trans hx
  have hmu_sq : 0 < S.mu * ‖x₀‖ ^ 2 := by positivity
  have hden : S.mu * ‖x₀‖ ^ 2 ≤ fgbfiH2 S x₀ + δ := by
    rw [fgbfiH2_of_one_lt S hx]
    have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
    have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
    nlinarith
  rw [fgbfiTau_apply, one_div]
  exact inv_anti₀ hmu_sq hden

/-- Big-O step-size decay `fgbfiTau S x₀ δ =O[comap norm atTop] (‖x₀‖ ^ 2)⁻¹` when `0 < S.mu`
and `0 ≤ δ`. -/
theorem fgbfiTau_isBigO (S : QuadraticODE n) {δ : ℝ} (hmu : 0 < S.mu) (hδ : 0 ≤ δ) :
    (fun x₀ : EuclideanSpace ℝ (Fin n) ↦ fgbfiTau S x₀ δ)
      =O[Filter.comap norm atTop] (fun x₀ ↦ (‖x₀‖ ^ 2)⁻¹) := by
  refine IsBigO.of_bound (S.mu⁻¹) ?_
  filter_upwards [Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (1 : ℝ))] with x₀ hx
  have h1 : 1 < ‖x₀‖ := hx
  have hx_pos : 0 < ‖x₀‖ := zero_lt_one.trans h1
  have htau_pos : 0 < fgbfiTau S x₀ δ := by
    rw [fgbfiTau_apply]
    have hden : 0 < S.mu * ‖x₀‖ ^ 2 := by positivity
    have hle : S.mu * ‖x₀‖ ^ 2 ≤ fgbfiH2 S x₀ + δ := by
      rw [fgbfiH2_of_one_lt S h1]
      have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
      have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
      nlinarith
    exact div_pos zero_lt_one (lt_of_lt_of_le hden hle)
  rw [Real.norm_of_nonneg htau_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    fgbfiTau S x₀ δ ≤ (S.mu * ‖x₀‖ ^ 2)⁻¹ :=
      fgbfiTau_le_inv_mu_mul_norm_sq S x₀ hmu hδ h1
    _ = S.mu⁻¹ * (‖x₀‖ ^ 2)⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]

/-- On `(-π / 2, π / 2)`, `t ↦ vec1 (Real.tan t)` is a solution of `tanExplosionODE`. -/
theorem isQuadraticODESolAt_tanExplosionODE_tan :
    IsQuadraticODESolAt tanExplosionODE (fun t ↦ vec1 (Real.tan t)) (Ioo (-(π / 2)) (π / 2)) := by
  intro t ht
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  have htan : HasDerivAt Real.tan (1 + (Real.tan t) ^ 2) t := by
    have h := Real.hasDerivAt_tan_of_mem_Ioo ht
    have hval : 1 / Real.cos t ^ 2 = 1 + (Real.tan t) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcos_pos.ne']
      linarith [Real.sin_sq_add_cos_sq t]
    rwa [hval] at h
  have hvec : HasDerivAt (fun s ↦ vec1 (Real.tan s)) (vec1 (1 + (Real.tan t) ^ 2)) t := by
    let incl : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
    have hincl : ∀ x : ℝ, incl x = vec1 x := fun x ↦ by
      ext i
      fin_cases i
      rfl
    simpa only [Function.comp_def, incl, hincl] using (incl.hasFDerivAt.comp_hasDerivAt t htan)
  refine hvec.congr_deriv ?_
  ext i
  fin_cases i
  simp [tanExplosionODE_eval_zero, vec1_zero]

/-- `Real.tan` has a vertical asymptote at `π / 2`. -/
theorem hasVerticalAsymptoteAt_tan_pi_div_two :
    HasVerticalAsymptoteAt Real.tan (π / 2) := by
  refine ⟨Real.pi_div_two_pos, fun t ht ↦ ?_, Or.inl ?_⟩
  · have hmem : t ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩
    exact (Real.hasDerivAt_tan_of_mem_Ioo hmem).continuousAt.continuousWithinAt
  · have hsin_tend : Tendsto Real.sin (𝓝[<] (π / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
    have hcos_tend : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
        exact Real.cos_pos_of_mem_Ioo
          ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩
    have hdiv := hsin_tend.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_tend)
    refine hdiv.congr fun t ↦ ?_
    rw [Function.comp_apply, ← div_eq_mul_inv, Real.tan_eq_sin_div_cos]

/-- Uniqueness of the `tan` solution for `tanExplosionODE` with `X 0 = 0` on `[0, π / 2)`. -/
theorem eqOn_tan_of_isQuadraticODESolOn_tanExplosionODE {X : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hX0 : X 0 = 0) {T : ℝ} (hT : T < π / 2) (hT0 : 0 ≤ T)
    (hX : IsQuadraticODESolOn tanExplosionODE X (Icc 0 T)) :
    EqOn X (fun t ↦ vec1 (Real.tan t)) (Icc 0 T) := by
  refine ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (left_mem_Icc.mpr hT0)
    (by rw [hX0]; ext i; fin_cases i; simp)
    (fun t ht ↦ (hX t ht).continuousWithinAt)
    (fun t ht ↦ (isQuadraticODESolAt_tanExplosionODE_tan t
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1,
        lt_of_le_of_lt ht.2 hT⟩).continuousAt.continuousWithinAt)
    hX
    (fun t ht ↦ (isQuadraticODESolAt_tanExplosionODE_tan t
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1,
        lt_of_le_of_lt ht.2 hT⟩).hasDerivWithinAt)
    (fun t _ ↦ tanExplosionODE.analyticAt_eval _)

private lemma tanExplosionODE_params :
    ‖tanExplosionODE.b0‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) tanExplosionODE.b1‖ = 0 ∧
      tanExplosionODE.mu = 1 := by
  have hb0 : ‖tanExplosionODE.b0‖ = 1 := by
    rw [tanExplosionODE_b0, norm_vec1, abs_one]
  have hb1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) tanExplosionODE.b1‖ = 0 := by
    rw [tanExplosionODE_b1, map_zero, norm_zero]
  have hq0 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tanExplosionODE.q 0)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hc : (Matrix.toEuclideanCLM (𝕜 := ℝ) (tanExplosionODE.q 0) x) 0 = x 0 := by
        rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one, tanExplosionODE_q_apply, one_mul]
      rw [hc]
    · have h1 : ‖vec1 1‖ = 1 := by rw [norm_vec1, abs_one]
      have h2 := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (tanExplosionODE.q 0)) (vec1 1)
      have hval : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tanExplosionODE.q 0) (vec1 1)‖ = 1 := by
        have hc : (Matrix.toEuclideanCLM (𝕜 := ℝ) (tanExplosionODE.q 0) (vec1 1)) 0 = 1 := by
          rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_one, tanExplosionODE_q_apply,
            vec1_zero, one_mul]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, hc, norm_one, one_pow, Real.sqrt_one]
      rw [h1, hval, mul_one] at h2
      exact h2
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    fin_cases i
    simp
  have hmu : tanExplosionODE.mu = 1 := by
    rw [QuadraticODE.mu_def, Nat.cast_one, one_mul, huniv, Finset.sup_singleton, coe_nnNorm]
    exact hq0
  exact ⟨hb0, hb1, hmu⟩

/-- Asymptote localization for `tanExplosionODE`: for any `t₀ ∈ [0, π / 2)` and any `δ > 0`,
the FGBFI step from `vec1 (Real.tan t₀)` satisfies
`t₀ + fgbfiTau tanExplosionODE (vec1 (Real.tan t₀)) δ < π / 2`. -/
theorem fgbfiTau_tanExplosionODE_add_lt_pi_div_two {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ico 0 (π / 2))
    (hδ : 0 < δ) :
    t₀ + fgbfiTau tanExplosionODE (vec1 (Real.tan t₀)) δ < π / 2 := by
  obtain ⟨hb0, hb1, hmu⟩ := tanExplosionODE_params
  have htan_nn : 0 ≤ Real.tan t₀ :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht₀.1 ht₀.2.le
  have hnorm : ‖vec1 (Real.tan t₀)‖ = Real.tan t₀ := by
    rw [norm_vec1, abs_of_nonneg htan_nn]
  by_cases hle1 : Real.tan t₀ ≤ 1
  · have hnorm_le : ‖vec1 (Real.tan t₀)‖ ≤ 1 := hnorm.symm ▸ hle1
    have hh2 : fgbfiH2 tanExplosionODE (vec1 (Real.tan t₀)) = 2 := by
      rw [fgbfiH2_of_le_one tanExplosionODE hnorm_le, hb0, hb1, hmu]
      norm_num
    have htau_lt : fgbfiTau tanExplosionODE (vec1 (Real.tan t₀)) δ < 1 / 2 := by
      rw [fgbfiTau_apply, hh2, one_div_lt_one_div (by linarith) (by norm_num)]
      linarith
    have htan_lt : t₀ ≤ π / 4 := by
      have htan_pi4 : Real.tan (π / 4) = 1 := Real.tan_pi_div_four
      by_contra hnot
      push Not at hnot
      have hgt := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht₀.1, ht₀.2⟩ hnot
      linarith
    have hpi : (2 : ℝ) < π := by linarith [Real.pi_gt_three]
    linarith
  · push Not at hle1
    have hnorm_gt : 1 < ‖vec1 (Real.tan t₀)‖ := hnorm.symm ▸ hle1
    have hh2 : fgbfiH2 tanExplosionODE (vec1 (Real.tan t₀)) = (1 + Real.tan t₀) ^ 2 := by
      rw [fgbfiH2_of_one_lt tanExplosionODE hnorm_gt, hnorm, hb0, hb1, hmu]
      ring
    set u : ℝ := π / 2 - t₀
    have hu_pos : 0 < u := sub_pos.mpr ht₀.2
    have hu_lt : u < π / 4 := by
      have htan_le : t₀ > π / 4 := by
        by_contra hle_pi4
        push Not at hle_pi4
        have hmem1 : t₀ ∈ Ioo (-(π / 2)) (π / 2) :=
          ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht₀.1, ht₀.2⟩
        have hmem2 : π / 4 ∈ Ioo (-(π / 2)) (π / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hle := Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 hle_pi4
        rw [Real.tan_pi_div_four] at hle
        linarith
      dsimp only [u]
      linarith
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hu_pos, by linarith [Real.pi_pos]⟩
    have htan_eq : Real.tan t₀ = Real.cos u / Real.sin u := by
      rw [show t₀ = π / 2 - u by dsimp only [u]; ring, Real.tan_eq_sin_div_cos,
        Real.sin_pi_div_two_sub u, Real.cos_pi_div_two_sub u]
    have hcos_gt : 1 / 2 < Real.cos u := by
      have h1 := Real.strictAntiOn_cos ⟨hu_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_lt
      rw [Real.cos_pi_div_four] at h1
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have htan_u_lt : Real.tan u < 2 * u := by
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]; nlinarith [Real.sin_lt hu_pos]
    have htan_u_pos : 0 < Real.tan u := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
    have hquad : (Real.tan u) ^ 2 / (1 + Real.tan u) ^ 2 ≤ Real.tan u / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (1 - Real.tan u)]
    have htau_lt_u : fgbfiTau tanExplosionODE (vec1 (Real.tan t₀)) δ < u := by
      have h1 : fgbfiTau tanExplosionODE (vec1 (Real.tan t₀)) δ < ((1 + Real.tan t₀) ^ 2)⁻¹ := by
        rw [fgbfiTau_apply, hh2, one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)
      have h2 : ((1 + Real.tan t₀) ^ 2)⁻¹ = (Real.tan u) ^ 2 / (1 + Real.tan u) ^ 2 := by
        rw [htan_eq, Real.tan_eq_sin_div_cos]; field_simp [hsin_pos.ne', hcos_pos.ne']; ring
      linarith
    dsimp only [u] at htau_lt_u; linarith

private lemma lorenzODE_lyapunov_inner_le (σ r b : ℝ) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let c₀ : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (σ + r)
    let κ : ℝ := min σ (min 1 (b / 2))
    ⟪x - c₀, (lorenzODE σ r b).eval x⟫_ℝ ≤ -κ * ‖x - c₀‖ ^ 2 + (b * (σ + r) ^ 2) / 2 := by
  intro c₀ κ
  have hinner : ⟪x - c₀, (lorenzODE σ r b).eval x⟫_ℝ =
      -(σ * (x 0) ^ 2) - (x 1) ^ 2 - b * (x 2) ^ 2 + b * (σ + r) * x 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, c₀, vec3_zero, vec3_one, vec3_two, lorenzODE_eval_zero,
      lorenzODE_eval_one, lorenzODE_eval_two, RCLike.inner_apply', conj_trivial]; ring
  have hnorm_sq : ‖x - c₀‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2 - (σ + r)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, c₀, vec3_zero, vec3_one, vec3_two, Real.norm_eq_abs, sq_abs]; ring
  have hsplit_z :
      -(σ * (x 0) ^ 2) - (x 1) ^ 2 - b * (x 2) ^ 2 + b * (σ + r) * x 2 =
        -(σ * (x 0) ^ 2) - (x 1) ^ 2 - (b / 2) * (x 2) ^ 2 -
          (b / 2) * (x 2 - (σ + r)) ^ 2 + (b * (σ + r) ^ 2) / 2 := by ring
  have hκ_le_σ : κ ≤ σ := min_le_left _ _
  have hκ_le_1 : κ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_le_b2 : κ ≤ b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hz_sq_nn : 0 ≤ (b / 2) * (x 2) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  rw [hinner, hnorm_sq, hsplit_z]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2 - (σ + r))]

/-- Uniform global forward existence, uniqueness, and compact ball trapping for `lorenzODE σ r b`
whenever `σ > 0` and `b > 0`. -/
theorem lorenzODE_existsUnique_globalForward_bounded {σ r b : ℝ} (hσ : 0 < σ) (hb : 0 < b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let c₀ : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (σ + r)
    let κ : ℝ := min σ (min 1 (b / 2))
    let R : ℝ := Real.sqrt (max (‖x₀ - c₀‖ ^ 2) (b * (σ + r) ^ 2 / (2 * κ)))
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), ‖γ t - c₀‖ ≤ R ∧ HasDerivAt γ ((lorenzODE σ r b).eval (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3), δ 0 = x₀ →
        IsQuadraticODESolOn (lorenzODE σ r b) δ (Ici 0) → EqOn δ γ (Ici 0) := by
  intro c₀ κ R
  have hκ : 0 < κ := lt_min hσ (lt_min zero_lt_one (half_pos hb))
  have hR_sq : R ^ 2 = max (‖x₀ - c₀‖ ^ 2) (b * (σ + r) ^ 2 / (2 * κ)) :=
    Real.sq_sqrt (le_trans (sq_nonneg _) (le_max_left _ _))
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall c₀ R
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
        HasDerivWithinAt γ ((lorenzODE σ r b).eval (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    let W : ℝ → ℝ := fun s ↦ ‖γ s - c₀‖ ^ 2
    let W' : ℝ → ℝ := fun s ↦ 2 * ⟪γ s - c₀, (lorenzODE σ r b).eval (γ s)⟫_ℝ
    have hc : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      (hγ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
    have hW_cont : ContinuousOn W (Ico 0 T) := ((hc.sub continuousOn_const).norm).pow 2
    have hW_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt W (W' s) (Ici s) s := by
      intro s hs
      have hu : HasDerivWithinAt (fun u ↦ γ u - c₀) ((lorenzODE σ r b).eval (γ s)) (Ici s) s :=
        ((hγ s hs).2.sub_const c₀).mono (Ici_subset_Ici.mpr hs.1)
      have hinner := HasDerivWithinAt.inner ℝ hu hu
      rw [show (fun u ↦ ⟪γ u - c₀, γ u - c₀⟫_ℝ) = W from
        funext fun u ↦ real_inner_self_eq_norm_sq _] at hinner
      refine hinner.congr_deriv ?_
      dsimp only [W']; rw [real_inner_comm ((lorenzODE σ r b).eval (γ s)) (γ s - c₀), two_mul]
    have hW0 : W 0 ≤ R ^ 2 := by dsimp only [W]; rw [hγ0, hR_sq]; exact le_max_left _ _
    have hdec : ∀ s ∈ Ico 0 T, R ^ 2 < W s → W' s ≤ 0 := by
      intro s _ hs
      have hbound := lorenzODE_lyapunov_inner_le σ r b hb (γ s)
      have hB_le : b * (σ + r) ^ 2 / (2 * κ) ≤ R ^ 2 := hR_sq ▸ le_max_right _ _
      have hκW : b * (σ + r) ^ 2 / 2 < κ * W s := by
        have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hB_le hs) hκ
        have heq : κ * (b * (σ + r) ^ 2 / (2 * κ)) = b * (σ + r) ^ 2 / 2 := by
          field_simp [hκ.ne']
        linarith
      dsimp only [W', W] at hbound ⊢; linarith
    have hW_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hW_cont hW_deriv hW0 hdec t ht
    dsimp only [K]; rw [mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hR_sq ▸ by simpa only [W] using hW_le)
  obtain ⟨γ, hγ0, hγ, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (lorenzODE σ r b).contDiffOn_eval_univ (mem_univ x₀)
    (isCompact_closedBall c₀ R) (subset_univ _) htrap
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)⟩
  have hmem : γ t ∈ K := (hγ t ht).2.1
  dsimp only [K] at hmem; rw [mem_closedBall, dist_eq_norm] at hmem
  exact ⟨hmem, (hγ t ht).2.2⟩

/-- Uniform exponential convergence into an `x₀`-independent compact absorbing ball for
`lorenzODE σ r b` whenever `σ > 0` and `b > 0`. -/
theorem lorenzODE_uniform_absorbing {σ r b : ℝ} (hσ : 0 < σ) (hb : 0 < b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let c₀ : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (σ + r)
    let κ : ℝ := min σ (min 1 (b / 2))
    let B : ℝ := b * (σ + r) ^ 2 / (2 * κ)
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt γ ((lorenzODE σ r b).eval (γ t)) t ∧
        ‖γ t - c₀‖ ^ 2 ≤ Real.exp (-2 * κ * t) * ‖x₀ - c₀‖ ^ 2 + B) ∧
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀, ‖γ t - c₀‖ ≤ Real.sqrt (B + 1) := by
  intro c₀ κ B
  have hκ : 0 < κ := lt_min hσ (lt_min zero_lt_one (half_pos hb))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨γ, hγ0, hγ, -⟩ := lorenzODE_existsUnique_globalForward_bounded hσ hb x₀
  have hexp_bound : ∀ t ∈ Ici (0 : ℝ),
      ‖γ t - c₀‖ ^ 2 ≤ Real.exp (-2 * κ * t) * ‖x₀ - c₀‖ ^ 2 + B := by
    intro t ht
    let W : ℝ → ℝ := fun s ↦ ‖γ s - c₀‖ ^ 2 - B
    let W' : ℝ → ℝ := fun s ↦ 2 * ⟪γ s - c₀, (lorenzODE σ r b).eval (γ s)⟫_ℝ
    let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * W s
    let φ' : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * (2 * κ * W s + W' s)
    have hφ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt φ (φ' s) s := by
      intro s hs
      have hu : HasDerivAt (fun u ↦ γ u - c₀) ((lorenzODE σ r b).eval (γ s)) s :=
        (hγ s hs).2.sub_const c₀
      have hinner : HasDerivAt (fun u ↦ ‖γ u - c₀‖ ^ 2) (W' s) s := by
        have h1 := HasDerivAt.inner ℝ hu hu
        rw [show (fun u ↦ ⟪γ u - c₀, γ u - c₀⟫_ℝ) = fun u ↦ ‖γ u - c₀‖ ^ 2 from
          funext fun u ↦ real_inner_self_eq_norm_sq _] at h1
        refine h1.congr_deriv ?_
        dsimp only [W']
        rw [real_inner_comm ((lorenzODE σ r b).eval (γ s)) (γ s - c₀), two_mul]
      have hW : HasDerivAt W (W' s) s := hinner.sub_const B
      have hexp : HasDerivAt (fun u ↦ Real.exp (2 * κ * u))
          (2 * κ * Real.exp (2 * κ * s)) s := by
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * κ * s)).comp s
          ((hasDerivAt_id' s).const_mul (2 * κ))
      refine (hexp.mul hW).congr_deriv ?_
      dsimp only [φ']
      ring
    have hφ_nonpos : ∀ s ∈ Ici (0 : ℝ), φ' s ≤ 0 := by
      intro s _
      have hbound := lorenzODE_lyapunov_inner_le σ r b hb (γ s)
      have h2κB : 2 * κ * B = b * (σ + r) ^ 2 := by
        dsimp only [B]
        field_simp [hκ.ne']
      have hinner_nonpos : 2 * κ * W s + W' s ≤ 0 := by
        dsimp only [W, W'] at hbound ⊢
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner_nonpos
    have hφ_anti : AntitoneOn φ (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (f' := φ') ?_ ?_ ?_
      · exact fun s hs ↦ (hφ_deriv s (Icc_subset_Ici_self hs)).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hφ_deriv s hs.1.le).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact hφ_nonpos s hs.1.le
    have hle := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hφ0 : φ 0 = ‖x₀ - c₀‖ ^ 2 - B := by
      simp [φ, W, hγ0]
    rw [hφ0] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * κ * t)).le
    have hexp_cancel : Real.exp (-2 * κ * t) * φ t = ‖γ t - c₀‖ ^ 2 - B := by
      dsimp only [φ]
      rw [← mul_assoc, ← Real.exp_add, show -2 * κ * t + 2 * κ * t = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    have hsub_le : ‖x₀ - c₀‖ ^ 2 - B ≤ ‖x₀ - c₀‖ ^ 2 := sub_le_self _ hB_nn
    have hmul2 := mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos (-2 * κ * t)).le
    linarith
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2, hexp_bound t ht⟩,
    max 0 (‖x₀ - c₀‖ ^ 2 / (2 * κ)), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht_div : ‖x₀ - c₀‖ ^ 2 / (2 * κ) ≤ t := (le_max_right _ _).trans ht
  have h2κ : 0 < 2 * κ := by positivity
  have hnorm_le_2κt : ‖x₀ - c₀‖ ^ 2 ≤ 2 * κ * t := by
    have h1 := (div_le_iff₀ h2κ).mp ht_div
    linarith
  have hexp_ge : ‖x₀ - c₀‖ ^ 2 ≤ Real.exp (2 * κ * t) := by
    linarith [Real.add_one_le_exp (2 * κ * t)]
  have hexp_mul_le : Real.exp (-2 * κ * t) * ‖x₀ - c₀‖ ^ 2 ≤ 1 := by
    calc Real.exp (-2 * κ * t) * ‖x₀ - c₀‖ ^ 2
        ≤ Real.exp (-2 * κ * t) * Real.exp (2 * κ * t) :=
          mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -2 * κ * t + 2 * κ * t = 0 by ring, Real.exp_zero]
  have hsq_le : ‖γ t - c₀‖ ^ 2 ≤ B + 1 := by
    linarith [hexp_bound t ht0]
  exact Real.le_sqrt_of_sq_le hsq_le

end AlgorithmAndApplications

end Papers.arxiv_2206_08195

end
