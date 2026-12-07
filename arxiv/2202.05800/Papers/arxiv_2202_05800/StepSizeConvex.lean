module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2202_05800.GlobalConvergence

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Bounded Renewal Delay, Linear-Quadratic Error Bound, and Unit Step Acceptance

Formalization of the bounded Hessian-renewal delay assumption, heuristic Fibonacci and
gradient-norm event-triggered renewal schedules (`Fib-SHED` and `GN-SHED`), the one-step
linear-quadratic estimation-error bound for SHED, unit step-size acceptance near the global
minimizer, and a 30-agent counterexample clarifying the averaged strong-convexity constant in the
unit-step threshold (`arXiv:2202.05800v2`).

## Main declarations

* **Bounded renewal delay and schedules**: `HasBoundedRenewalDelay`,
  `hasBoundedRenewalDelay_iff_exists_gt_le`, `hasBoundedRenewalDelay_range_of_succ_le`,
  `tendsto_lastRenewal_atTop`, `tendsto_norm_shedTrajectory_lastRenewal_sub_minimizer`,
  `fibRenewalGap`, `fibRenewalSeq`, `fibRenewalSet`, `fibRenewalSeq_eq_sum_fib_of_lt`,
  `hasBoundedRenewalDelay_fibRenewalSet`, `gnLastRenewal`, `gnRenewalSet`,
  `lastRenewal_gnRenewalSet`, `hasBoundedRenewalDelay_gnRenewalSet`, `GNShedState`, `gnShedStep`,
  `gnShedState`, `gnShedTrajectory`, `gnShedGradNorm`, `gnShedRenewalSet`,
  `gnShedTrajectory_eq_shedTrajectory`, `hasBoundedRenewalDelay_gnShedRenewalSet`,
  `gnShed_tendsto_minimizer`.
* **One-step linear-quadratic bound**: `norm_gradient_sub_hessianMat_mulVec_le`,
  `shedLinearCoeff`, `shedQuadCoeff`, `l2_opNorm_one_sub_shedStepSize_inv_mul_hessian_le`,
  `norm_shedTrajectory_succ_sub_minimizer_le`,
  `norm_shedTrajectory_succ_sub_minimizer_le_of_step_eq_one`.
* **Unit step-size acceptance and counterexample**: `shedDelayMaxError`,
  `tendsto_shedDelayMaxError_zero`, `ntCubicUpperBound`, `ntOutdatedHessianQuadBound`,
  `shed_hessianQuad_le`, `armijoCond_one_of_grad_cond`, `shed_armijoCond_one_of_grad_cond`,
  `shedStepSize_eq_one_of_cond_of_smoothBound`, `shedStepSize_eq_one_of_cond`,
  `shedStepSize_eq_one_of_div_cond_of_smoothBound`, `shedStepSize_eq_one_of_div_cond`,
  `sumKappaCounterexampleCost`, `shedStepSize_sumKappa_counterexample`.

## Source correspondence

Corresponds to `JMLR/section_5.tex` and `JMLR/Appendix_A.tex` (`arXiv:2202.05800v2`):
* Assumption 3 (`section_5.tex:73–75`) and Section 5.1 (`section_5.tex:149–158`):
  `HasBoundedRenewalDelay`, `fibRenewalSet`, `gnRenewalSet`, `gnShedTrajectory`, `gnShedRenewalSet`.
* Theorem 9 and Eqs. (31)–(32) (`section_5.tex:79–113`): `shedLinearCoeff`, `shedQuadCoeff`,
  `l2_opNorm_one_sub_shedStepSize_inv_mul_hessian_le`,
  `norm_shedTrajectory_succ_sub_minimizer_le`.
* Lemma 12 and Eq. (41) (`Appendix_A.tex:20–28, 82–149`):
  `shedDelayMaxError`, `ntCubicUpperBound`, `ntOutdatedHessianQuadBound`,
  `shedStepSize_eq_one_of_cond`, `shedStepSize_eq_one_of_div_cond`.

## Formalization Notes

* **`Appendix_A.tex:21` strong-convexity constant in Lemma 12**:
  `Appendix_A.tex:21` writes $\bar{\kappa} = \sum_{i=1}^M \kappa_i$ (omitting the $1/M$ factor
  from `section_5.tex:117`). Under $\sum_{i=1}^M \kappa_i$, Eq. (41) fails to imply $\eta_t = 1$:
  see `shedStepSize_sumKappa_counterexample` (`M = 30`, `n = 1`,
  $f^{(i)}(\theta) = \theta_0^2 - \cos(\theta_0) + 1$). Using `avgKappa κ` validates Eq. (41)
  (`shedStepSize_eq_one_of_cond`, `shedStepSize_eq_one_of_div_cond`).
-/

public section

namespace Papers.arxiv_2202_05800

open Filter InnerProductSpace Matrix MeasureTheory Optimization Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### Bounded Renewal Delay and Heuristic Renewal Schedules -/

section RenewalSchedules

/-- Every element of the renewal set `I` is a fixed point of `lastRenewal I`. -/
theorem lastRenewal_eq_self_of_mem {I : Set ℕ} {t : ℕ} (ht : t ∈ I) : lastRenewal I t = t := by
  rcases t with _ | m; · rfl
  exact lastRenewal_succ_of_mem ht

/-- Any renewal index `m ∈ I` with `m ≤ t` is at most `lastRenewal I t`. -/
theorem le_lastRenewal_of_mem {I : Set ℕ} {m t : ℕ} (hm : m ∈ I) (hmt : m ≤ t) :
    m ≤ lastRenewal I t := by
  simpa only [lastRenewal_eq_self_of_mem hm] using lastRenewal_monotone I hmt

/-- Any strictly positive output of `lastRenewal I` belongs to `I`. -/
theorem lastRenewal_mem_of_pos {I : Set ℕ} : ∀ {t : ℕ}, 0 < lastRenewal I t → lastRenewal I t ∈ I
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | t + 1, h => by
      classical by_cases ht : t + 1 ∈ I
      · rwa [lastRenewal_succ_of_mem ht]
      · rw [lastRenewal_succ_of_not_mem ht] at h ⊢; exact lastRenewal_mem_of_pos h

/-- Uniform upper bound `t - lastRenewal I t ≤ lBar` on Hessian staleness delay across `t : ℕ`. -/
@[expose]
def HasBoundedRenewalDelay (I : Set ℕ) (lBar : ℕ) : Prop := ∀ t : ℕ, t - lastRenewal I t ≤ lBar

/-- Definitional expansion of `HasBoundedRenewalDelay`. -/
theorem hasBoundedRenewalDelay_def (I : Set ℕ) (lBar : ℕ) :
    HasBoundedRenewalDelay I lBar = ∀ t : ℕ, t - lastRenewal I t ≤ lBar := rfl

@[simp, grind =] theorem hasBoundedRenewalDelay_iff (I : Set ℕ) (lBar : ℕ) :
    HasBoundedRenewalDelay I lBar ↔ ∀ t : ℕ, t - lastRenewal I t ≤ lBar := Iff.rfl

/-- Monotonicity of `HasBoundedRenewalDelay` in the delay bound. -/
theorem HasBoundedRenewalDelay.mono {I : Set ℕ} {l₁ l₂ : ℕ}
    (h : HasBoundedRenewalDelay I l₁) (hl : l₁ ≤ l₂) : HasBoundedRenewalDelay I l₂ :=
  fun t ↦ (h t).trans hl

/-- Bounded staleness delay `t - lastRenewal I t ≤ lBar` is equivalent to the existence of a
renewal index in `(t, t + lBar + 1]` for every `t : ℕ`. -/
theorem hasBoundedRenewalDelay_iff_exists_gt_le (I : Set ℕ) (lBar : ℕ) :
    HasBoundedRenewalDelay I lBar ↔ ∀ t : ℕ, ∃ m ∈ I, t < m ∧ m ≤ t + (lBar + 1) := by
  refine ⟨fun h t ↦ ?_, fun h s ↦ ?_⟩
  · have hs : (t + (lBar + 1)) - lastRenewal I (t + (lBar + 1)) ≤ lBar := h (t + (lBar + 1))
    have hle := lastRenewal_le I (t + (lBar + 1))
    have hgt : t < lastRenewal I (t + (lBar + 1)) := by omega
    exact ⟨lastRenewal I (t + (lBar + 1)), lastRenewal_mem_of_pos (by omega), hgt, hle⟩
  · by_cases hs : s ≤ lBar; · omega
    obtain ⟨m, hmI, htm, hms⟩ := h (s - (lBar + 1))
    have hm_ren : m ≤ lastRenewal I s := le_lastRenewal_of_mem hmI (by omega)
    omega

/-- Any unbounded renewal sequence `C : ℕ → ℕ` with `C 0 = 0` and consecutive step gaps
`C (j + 1) ≤ C j + lBar` has renewal delay at most `lBar - 1`. -/
theorem hasBoundedRenewalDelay_range_of_succ_le {C : ℕ → ℕ} {lBar : ℕ}
    (hC0 : C 0 = 0) (hunb : ∀ t : ℕ, ∃ j : ℕ, t ≤ C j) (hgap : ∀ j : ℕ, C (j + 1) ≤ C j + lBar) :
    HasBoundedRenewalDelay (Set.range C) (lBar - 1) := fun t ↦ by
  have hex : ∃ j : ℕ, t + 1 ≤ C j := hunb (t + 1)
  have hj₀_spec : t + 1 ≤ C (Nat.find hex) := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hj0 | hj_pos
  · rw [hj0, hC0] at hj₀_spec; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hCk_le : C k ≤ t :=
      Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (Nat.find_min hex (by omega : k < Nat.find hex)))
    have hCk_ren : C k ≤ lastRenewal (Set.range C) t := le_lastRenewal_of_mem ⟨k, rfl⟩ hCk_le
    have hsucc : t + 1 ≤ C k + lBar := by rw [hk] at hj₀_spec; exact hj₀_spec.trans (hgap k)
    omega

/-- Under bounded renewal delay, the last-renewal index tends to infinity with `t`. -/
theorem tendsto_lastRenewal_atTop {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) :
    Tendsto (lastRenewal I) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + lBar, fun t _ ↦ by have hd := hI t; omega⟩

/-- Under bounded delay, `‖θ t - θStar‖ → 0` implies `‖θ (lastRenewal I t) - θStar‖ → 0`. -/
theorem tendsto_norm_lastRenewal_sub {E : Type*} [SeminormedAddCommGroup E]
    {I : Set ℕ} {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar)
    {θ : ℕ → E} {θStar : E} (hθ : Tendsto (fun t ↦ ‖θ t - θStar‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖θ (lastRenewal I t) - θStar‖) atTop (𝓝 0) :=
  hθ.comp (tendsto_lastRenewal_atTop hI)

/-- Under bounded renewal delay, the outdated SHED iterate converges in norm to `θStar`. -/
theorem tendsto_norm_shedTrajectory_lastRenewal_sub_minimizer {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) {I : Set ℕ} {lBar : ℕ}
    (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Tendsto (fun t ↦ ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) - θStar‖) atTop (𝓝 0) :=
  tendsto_norm_lastRenewal_sub hI (shed_tendsto_minimizer hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀).1

/-- Cumulative renewal sequence for `Fib-SHED` (`section_5.tex:151`): accumulates Fibonacci steps
`F_{j+1}` from `0` while `< n - 1`, and advances by `n - 1` once `n - 1 ≤ C_j`. -/
@[expose] def fibRenewalSeq (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      if n - 1 ≤ fibRenewalSeq n j then fibRenewalSeq n j + (n - 1)
      else fibRenewalSeq n j + Nat.fib (j + 1)

@[simp] theorem fibRenewalSeq_zero (n : ℕ) : fibRenewalSeq n 0 = 0 := rfl

/-- Step gap `C_{j+1} - C_j` for the `Fib-SHED` renewal schedule: equals `Nat.fib (j + 1)` while
`fibRenewalSeq n j < n - 1`, and `n - 1` once `n - 1 ≤ fibRenewalSeq n j`. -/
@[expose] def fibRenewalGap (n j : ℕ) : ℕ :=
  if n - 1 ≤ fibRenewalSeq n j then n - 1 else Nat.fib (j + 1)

/-- Definitional expansion of `fibRenewalGap`. -/
theorem fibRenewalGap_def (n j : ℕ) :
    fibRenewalGap n j = if n - 1 ≤ fibRenewalSeq n j then n - 1 else Nat.fib (j + 1) := rfl

theorem fibRenewalSeq_succ (n j : ℕ) :
    fibRenewalSeq n (j + 1) = fibRenewalSeq n j + fibRenewalGap n j := by
  rw [fibRenewalSeq, fibRenewalGap_def]; split_ifs <;> rfl

/-- `fibRenewalSeq n` is monotone for every `n : ℕ`. -/
theorem fibRenewalSeq_mono (n : ℕ) : Monotone (fibRenewalSeq n) :=
  monotone_nat_of_le_succ fun j ↦ by rw [fibRenewalSeq_succ]; exact Nat.le_add_right _ _

/-- While `fibRenewalSeq n j < n - 1`, it equals `Nat.fib (j + 2) - 1`. -/
theorem fibRenewalSeq_eq_fib_add_two_sub_one_of_lt {n : ℕ} :
    ∀ {j : ℕ}, fibRenewalSeq n j < n - 1 → fibRenewalSeq n j = Nat.fib (j + 2) - 1
  | 0, _ => by simp
  | j + 1, hlt => by
      have hj_le : fibRenewalSeq n j ≤ fibRenewalSeq n (j + 1) :=
        fibRenewalSeq_mono n (Nat.le_succ j)
      have hj_lt : fibRenewalSeq n j < n - 1 := hj_le.trans_lt hlt
      have ih := fibRenewalSeq_eq_fib_add_two_sub_one_of_lt hj_lt
      rw [fibRenewalSeq]
      split_ifs with hcond
      · exact absurd hj_lt (not_lt_of_ge hcond)
      · rw [ih]
        have hfib_pos : 1 ≤ Nat.fib (j + 2) := Nat.fib_pos.mpr (by omega)
        have hadd : Nat.fib (j + 2) - 1 + Nat.fib (j + 1) =
            Nat.fib (j + 2) + Nat.fib (j + 1) - 1 := by omega
        have hfib3 : Nat.fib (j + 2) + Nat.fib (j + 1) = Nat.fib (j + 3) := by
          rw [add_comm, ← Nat.fib_add_two]
        rw [hadd, hfib3]

/-- While `fibRenewalSeq n j < n - 1`, it equals the partial Fibonacci sum
`∑ k ∈ Finset.range j, Nat.fib (k + 1)`. -/
theorem fibRenewalSeq_eq_sum_fib_of_lt {n : ℕ} :
    ∀ {j : ℕ}, fibRenewalSeq n j < n - 1 →
      fibRenewalSeq n j = ∑ k ∈ Finset.range j, Nat.fib (k + 1)
  | 0, _ => by simp
  | j + 1, hlt => by
      have hj_lt : fibRenewalSeq n j < n - 1 :=
        (fibRenewalSeq_mono n (Nat.le_succ j)).trans_lt hlt
      rw [fibRenewalSeq]
      split_ifs with hcond
      · exact absurd hj_lt (not_lt_of_ge hcond)
      · rw [fibRenewalSeq_eq_sum_fib_of_lt hj_lt, Finset.sum_range_succ]

/-- Renewal index set `Set.range (fibRenewalSeq n)` for `Fib-SHED`. -/
@[expose] def fibRenewalSet (n : ℕ) : Set ℕ := Set.range (fibRenewalSeq n)

/-- Definitional expansion of `fibRenewalSet`. -/
theorem fibRenewalSet_def (n : ℕ) : fibRenewalSet n = Set.range (fibRenewalSeq n) := rfl

/-- Iteration `0` belongs to `fibRenewalSet n`. -/
theorem zero_mem_fibRenewalSet (n : ℕ) : 0 ∈ fibRenewalSet n := ⟨0, fibRenewalSeq_zero n⟩

/-- When `2 ≤ n`, every Fibonacci renewal gap is strictly positive. -/
theorem fibRenewalGap_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : 0 < fibRenewalGap n j := by
  rw [fibRenewalGap_def]; split_ifs
  · omega
  · exact Nat.fib_pos.mpr (Nat.succ_pos j)

/-- Every Fibonacci renewal gap is bounded above by `n - 1`. -/
theorem fibRenewalGap_le (n j : ℕ) : fibRenewalGap n j ≤ n - 1 := by
  rw [fibRenewalGap_def]; split_ifs with h
  · exact le_rfl
  · have hlt : fibRenewalSeq n j < n - 1 := Nat.lt_of_not_ge h
    rcases j with _ | m
    · simp only [Nat.zero_add, Nat.fib_one]; rw [fibRenewalSeq_zero] at hlt; omega
    · have heq := fibRenewalSeq_eq_fib_add_two_sub_one_of_lt hlt
      have hfib_m1 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
      have hfib_sum : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
        rw [Nat.fib_add_two]
      rw [show m + 1 + 1 = m + 2 by omega]
      omega

/-- When `2 ≤ n`, `fibRenewalSeq n` is strictly increasing. -/
theorem fibRenewalSeq_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (fibRenewalSeq n) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [fibRenewalSeq_succ]; exact Nat.lt_add_of_pos_right (fibRenewalGap_pos hn j)

/-- Once `n - 1 ≤ fibRenewalSeq n j`, the next step equals `fibRenewalSeq n j + (n - 1)`. -/
theorem fibRenewalSeq_succ_of_le {n j : ℕ} (hle : n - 1 ≤ fibRenewalSeq n j) :
    fibRenewalSeq n (j + 1) = fibRenewalSeq n j + (n - 1) := by
  rw [fibRenewalSeq_succ, fibRenewalGap_def]; simp only [hle, ↓reduceIte]

/-- For all `j ≥ n`, the Fibonacci renewal sequence advances with constant period `n - 1`. -/
theorem fibRenewalSeq_succ_eq_add_pred_of_le (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    fibRenewalSeq n (j + 1) = fibRenewalSeq n j + (n - 1) := by
  by_cases hn : 2 ≤ n
  · have hle : j ≤ fibRenewalSeq n j := (fibRenewalSeq_strictMono hn).id_le j
    exact fibRenewalSeq_succ_of_le (by omega)
  · exact fibRenewalSeq_succ_of_le (by omega)

/-- Sample verification at `n = 5`: `C_3 = 4 ≥ 5 - 1` triggers `C_4 = 4 + 4 = 8`. -/
theorem fibRenewalSeq_five_prefix :
    fibRenewalSeq 5 3 = 4 ∧ fibRenewalSeq 5 4 = 8 := by
  decide

/-- For `2 ≤ n`, `fibRenewalSet n` has bounded renewal delay `n - 2`. -/
theorem hasBoundedRenewalDelay_fibRenewalSet_sub_two {n : ℕ} (hn : 2 ≤ n) :
    HasBoundedRenewalDelay (fibRenewalSet n) (n - 2) := by
  have h := hasBoundedRenewalDelay_range_of_succ_le (fibRenewalSeq_zero n)
    (fun t ↦ ⟨t, (fibRenewalSeq_strictMono hn).id_le t⟩)
    (fun j ↦ by rw [fibRenewalSeq_succ]; exact Nat.add_le_add_left (fibRenewalGap_le n j) _)
  simpa only [fibRenewalSet_def, show (n - 1) - 1 = n - 2 by omega] using h

/-- For `2 ≤ n`, `fibRenewalSet n` has bounded renewal delay `n - 1`. -/
theorem hasBoundedRenewalDelay_fibRenewalSet {n : ℕ} (hn : 2 ≤ n) :
    HasBoundedRenewalDelay (fibRenewalSet n) (n - 1) :=
  (hasBoundedRenewalDelay_fibRenewalSet_sub_two hn).mono (by omega)

/-- Recursive last-renewal tracker for the gradient-norm event-triggered schedule (`GN-SHED`). -/
@[expose] noncomputable def gnLastRenewal (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => by
      classical exact if (2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
        n ≤ (t + 1) - gnLastRenewal gnorm b n t then t + 1 else gnLastRenewal gnorm b n t

@[simp]
theorem gnLastRenewal_zero (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) : gnLastRenewal gnorm b n 0 = 0 := rfl

theorem gnLastRenewal_succ (gnorm : ℕ → ℝ) (b : ℝ) (n t : ℕ) :
    gnLastRenewal gnorm b n (t + 1) = by
      classical exact if (2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
        n ≤ (t + 1) - gnLastRenewal gnorm b n t then t + 1 else gnLastRenewal gnorm b n t := rfl

/-- Renewal set for the gradient-norm event-triggered schedule (`GN-SHED`). -/
@[expose] def gnRenewalSet (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) : Set ℕ :=
  {t : ℕ | t = 0 ∨ (2 ≤ t ∧ gnorm t - gnorm (t - 1) < b * (gnorm (t - 1) - gnorm (t - 2))) ∨
    n ≤ t - gnLastRenewal gnorm b n (t - 1)}

/-- Definitional expansion of `gnRenewalSet`. -/
theorem gnRenewalSet_def (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    gnRenewalSet gnorm b n = {t : ℕ | t = 0 ∨
      (2 ≤ t ∧ gnorm t - gnorm (t - 1) < b * (gnorm (t - 1) - gnorm (t - 2))) ∨
        n ≤ t - gnLastRenewal gnorm b n (t - 1)} := rfl

/-- Iteration `0` belongs to `gnRenewalSet gnorm b n`. -/
@[simp] theorem zero_mem_gnRenewalSet (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    0 ∈ gnRenewalSet gnorm b n := Or.inl rfl

private lemma succ_mem_gnRenewalSet_iff_aux (gnorm : ℕ → ℝ) (b : ℝ) (n t : ℕ) :
    t + 1 ∈ gnRenewalSet gnorm b n ↔
      (2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
        n ≤ (t + 1) - gnLastRenewal gnorm b n t := by
  simp [gnRenewalSet_def, show (t + 1) - 2 = t - 1 by omega]

/-- `lastRenewal (gnRenewalSet gnorm b n)` agrees identically with `gnLastRenewal gnorm b n`. -/
theorem lastRenewal_gnRenewalSet (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    ∀ t : ℕ, lastRenewal (gnRenewalSet gnorm b n) t = gnLastRenewal gnorm b n t
  | 0 => rfl
  | t + 1 => by
      classical rw [gnLastRenewal_succ]; split_ifs with hc
      · exact lastRenewal_succ_of_mem ((succ_mem_gnRenewalSet_iff_aux gnorm b n t).mpr hc)
      · rw [lastRenewal_succ_of_not_mem (mt (succ_mem_gnRenewalSet_iff_aux gnorm b n t).mp hc),
          lastRenewal_gnRenewalSet gnorm b n t]

/-- Event-trigger characterization of `t + 1 ∈ gnRenewalSet gnorm b n` via `lastRenewal`. -/
theorem succ_mem_gnRenewalSet_iff (gnorm : ℕ → ℝ) (b : ℝ) (n t : ℕ) :
    t + 1 ∈ gnRenewalSet gnorm b n ↔
      (2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
        n ≤ (t + 1) - lastRenewal (gnRenewalSet gnorm b n) t := by
  rw [lastRenewal_gnRenewalSet, succ_mem_gnRenewalSet_iff_aux]

/-- `gnRenewalSet gnorm b n` enforces bounded renewal delay `n - 1`. -/
theorem hasBoundedRenewalDelay_gnRenewalSet_pred (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    HasBoundedRenewalDelay (gnRenewalSet gnorm b n) (n - 1) := fun t ↦ by
  rw [lastRenewal_gnRenewalSet]; rcases t with _ | m; · simp
  classical rw [gnLastRenewal_succ]; split_ifs with htrig; · simp
  push Not at htrig; have hlt : (m + 1) - gnLastRenewal gnorm b n m < n := htrig.2; omega

/-- `gnRenewalSet gnorm b n` enforces bounded renewal delay `n`. -/
theorem hasBoundedRenewalDelay_gnRenewalSet (gnorm : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    HasBoundedRenewalDelay (gnRenewalSet gnorm b n) n :=
  (hasBoundedRenewalDelay_gnRenewalSet_pred gnorm b n).mono (Nat.sub_le n 1)

/-- Internal state carried across iterations by the coupled gradient-norm event-triggered SHED
schedule (`GN-SHED`, `section_5.tex:151`): current iterate, most recent renewal iteration and
iterate, cumulative EEP counts, and current/previous gradient norms. -/
structure GNShedState (M n : ℕ) where
  /-- Current parameter iterate $\boldsymbol{\theta}^t$. -/
  iterate : EuclideanSpace ℝ (Fin n)
  /-- Most recent Hessian-renewal iteration $k_t \le t$. -/
  renewalIter : ℕ
  /-- Iterate $\boldsymbol{\theta}^{k_t}$ at the most recent renewal. -/
  renewalPoint : EuclideanSpace ℝ (Fin n)
  /-- Cumulative shared eigenpair counts $q_t^{(i)}$ since `renewalIter`. -/
  eepCount : Fin M → ℕ
  /-- Gradient norm $\|\mathbf{g}_t\|$ at the current iterate. -/
  gradNorm : ℝ
  /-- Gradient norm $\|\mathbf{g}_{t-1}\|$ at the previous iterate (`0` at `t = 0`). -/
  prevGradNorm : ℝ

/-- One-step coupled state transition for `GN-SHED`: advances the SHED Newton-type step from
state `s` at iteration `t` and evaluates the gradient-norm event trigger / `n`-step renewal cap at
iteration `t + 1`. -/
noncomputable def gnShedStep {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (t : ℕ) (s : GNShedState M n) : GNShedState M n := by
  classical
  let Hhat := cvxGlobalApprox (fun i ↦ hessianMat (f i) s.renewalPoint)
    (fun i ↦ (hf i).posDef_hessianMat s.renewalPoint) s.eepCount
  let gt := gradient (fedCost f) s.iterate
  let pt := WithLp.toLp 2 (Hhat⁻¹ *ᵥ gt.ofLp)
  let ηt := armijoBacktrackingStep (fedCost f) s.iterate pt gt α β
  let θnext := ntUpdate (fedCost f) Hhat ηt s.iterate
  let gnext := ‖gradient (fedCost f) θnext‖
  let trig := (2 ≤ t + 1 ∧ gnext - s.gradNorm < b * (s.gradNorm - s.prevGradNorm)) ∨
    n ≤ (t + 1) - s.renewalIter
  exact
    { iterate := θnext
      renewalIter := if trig then t + 1 else s.renewalIter
      renewalPoint := if trig then θnext else s.renewalPoint
      eepCount := fun i ↦ (if trig then 0 else s.eepCount i) + d (t + 1) i
      gradNorm := gnext
      prevGradNorm := s.gradNorm }

/-- Coupled state sequence for `GN-SHED` starting from initial point `θ₀`. -/
noncomputable def gnShedState {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → GNShedState M n
  | 0 =>
      { iterate := θ₀
        renewalIter := 0
        renewalPoint := θ₀
        eepCount := d 0
        gradNorm := ‖gradient (fedCost f) θ₀‖
        prevGradNorm := 0 }
  | t + 1 => gnShedStep hf d α β b t (gnShedState hf d α β b θ₀ t)

/-- Coupled iterate trajectory $\boldsymbol{\theta}^t$ generated by `GN-SHED`. -/
noncomputable def gnShedTrajectory {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (gnShedState hf d α β b θ₀ t).iterate

/-- Global gradient norm $\|\mathbf{g}_t\|$ along the coupled `GN-SHED` trajectory. -/
@[expose] noncomputable def gnShedGradNorm {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  ‖gradient (fedCost f) (gnShedTrajectory hf d α β b θ₀ t)‖

/-- Renewal index set $\mathcal{I}$ induced by the coupled `GN-SHED` gradient-norm trajectory. -/
noncomputable def gnShedRenewalSet {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) : Set ℕ :=
  gnRenewalSet (gnShedGradNorm hf d α β b θ₀) b n

/-- Definitional expansion of `gnShedGradNorm`. -/
theorem gnShedGradNorm_eq {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gnShedGradNorm hf d α β b θ₀ t =
      ‖gradient (fedCost f) (gnShedTrajectory hf d α β b θ₀ t)‖ := rfl

private lemma shedStep_congr {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (α β : ℝ)
    {θ₁ θ₂ θk₁ θk₂ : EuclideanSpace ℝ (Fin n)} {q₁ q₂ : Fin M → ℕ}
    (hθ : θ₁ = θ₂) (hθk : θk₁ = θk₂) (hq : q₁ = q₂) :
    ntUpdate (fedCost f)
      (cvxGlobalApprox (fun i ↦ hessianMat (f i) θk₁)
        (fun i ↦ (hf i).posDef_hessianMat θk₁) q₁)
      (armijoBacktrackingStep (fedCost f) θ₁
        (WithLp.toLp 2
          ((cvxGlobalApprox (fun i ↦ hessianMat (f i) θk₁)
            (fun i ↦ (hf i).posDef_hessianMat θk₁) q₁)⁻¹ *ᵥ
            (gradient (fedCost f) θ₁).ofLp))
        (gradient (fedCost f) θ₁) α β)
      θ₁ =
    ntUpdate (fedCost f)
      (cvxGlobalApprox (fun i ↦ hessianMat (f i) θk₂)
        (fun i ↦ (hf i).posDef_hessianMat θk₂) q₂)
      (armijoBacktrackingStep (fedCost f) θ₂
        (WithLp.toLp 2
          ((cvxGlobalApprox (fun i ↦ hessianMat (f i) θk₂)
            (fun i ↦ (hf i).posDef_hessianMat θk₂) q₂)⁻¹ *ᵥ
            (gradient (fedCost f) θ₂).ofLp))
        (gradient (fedCost f) θ₂) α β)
      θ₂ := by
  subst hθ; subst hθk; subst hq; rfl

private lemma gnShedState_invariant {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ t : ℕ,
      let s := gnShedState hf d α β b θ₀ t
      let gnorm := gnShedGradNorm hf d α β b θ₀
      let I := gnShedRenewalSet hf d α β b θ₀
      s.gradNorm = gnorm t ∧
        (0 < t → s.prevGradNorm = gnorm (t - 1)) ∧
        s.renewalIter = gnLastRenewal gnorm b n t ∧
        s.renewalPoint = gnShedTrajectory hf d α β b θ₀ (gnLastRenewal gnorm b n t) ∧
        s.eepCount = shedEEPCount I d t ∧
        ∀ m ≤ t, gnShedTrajectory hf d α β b θ₀ m = shedTrajectory hf I d α β θ₀ m := by
  intro t
  induction t with
  | zero =>
      refine ⟨rfl, fun h ↦ False.elim (Nat.lt_irrefl 0 h), rfl, rfl, rfl, fun m hm ↦ ?_⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact (shedTrajectory_zero hf _ d α β θ₀).symm
  | succ t ih =>
      dsimp only at ih ⊢
      obtain ⟨ih_gn, ih_pgn, ih_ri, ih_rp, ih_eep, ih_traj⟩ := ih
      set s := gnShedState hf d α β b θ₀ t
      set gnorm := gnShedGradNorm hf d α β b θ₀
      set I := gnShedRenewalSet hf d α β b θ₀
      have hθt : s.iterate = shedTrajectory hf I d α β θ₀ t := ih_traj t le_rfl
      have hren_eq : lastRenewal I t = gnLastRenewal gnorm b n t :=
        lastRenewal_gnRenewalSet gnorm b n t
      have hθk : s.renewalPoint = shedTrajectory hf I d α β θ₀ (lastRenewal I t) := by
        rw [ih_rp, ← hren_eq]
        exact ih_traj (lastRenewal I t) (lastRenewal_le I t)
      have hnext_traj :
          (gnShedStep hf d α β b t s).iterate = shedTrajectory hf I d α β θ₀ (t + 1) := by
        rw [shedTrajectory_succ, shedStepSize_def, shedHessianApprox_def]
        exact shedStep_congr hf α β hθt hθk ih_eep
      have htrig_iff :
          ((2 ≤ t + 1 ∧ ‖gradient (fedCost f) (gnShedStep hf d α β b t s).iterate‖ - s.gradNorm <
              b * (s.gradNorm - s.prevGradNorm)) ∨ n ≤ (t + 1) - s.renewalIter) ↔
            ((2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
              n ≤ (t + 1) - gnLastRenewal gnorm b n t) := by
        have hgn_succ : ‖gradient (fedCost f) (gnShedStep hf d α β b t s).iterate‖ =
            gnorm (t + 1) := rfl
        rw [hgn_succ, ih_gn, ih_ri]
        by_cases h2 : 2 ≤ t + 1
        · rw [ih_pgn (by omega)]
        · simp [h2]
      dsimp only [gnShedStep] at htrig_iff
      have hstep_gn : (gnShedStep hf d α β b t s).gradNorm = gnorm (t + 1) := rfl
      have hstep_pgn : 0 < t + 1 → (gnShedStep hf d α β b t s).prevGradNorm = gnorm t :=
        fun _ ↦ ih_gn
      have hstep_ri :
          (gnShedStep hf d α β b t s).renewalIter = gnLastRenewal gnorm b n (t + 1) := by
        dsimp only [gnShedStep]; rw [gnLastRenewal_succ]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (htrig_iff.mp h1) h2
        · exact absurd (htrig_iff.mpr h3) h1
        · exact ih_ri
      have hstep_rp : (gnShedStep hf d α β b t s).renewalPoint =
          gnShedTrajectory hf d α β b θ₀ (gnLastRenewal gnorm b n (t + 1)) := by
        dsimp only [gnShedStep]; rw [gnLastRenewal_succ]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (htrig_iff.mp h1) h2
        · exact absurd (htrig_iff.mpr h3) h1
        · exact ih_rp
      have hstep_eep : (gnShedStep hf d α β b t s).eepCount = shedEEPCount I d (t + 1) := by
        ext i; dsimp only [gnShedStep]
        have hmem_iff : t + 1 ∈ I ↔
            (2 ≤ t + 1 ∧ gnorm (t + 1) - gnorm t < b * (gnorm t - gnorm (t - 1))) ∨
              n ≤ (t + 1) - gnLastRenewal gnorm b n t :=
          succ_mem_gnRenewalSet_iff_aux gnorm b n t
        by_cases hmem : t + 1 ∈ I
        · rw [shedEEPCount_succ_of_mem d hmem i]
          split_ifs with h1
          · exact zero_add _
          · exact absurd (hmem_iff.mp hmem) (fun h ↦ h1 (htrig_iff.mpr h))
        · rw [shedEEPCount_succ_of_not_mem d hmem i]
          split_ifs with h1
          · exact absurd (hmem_iff.mpr (htrig_iff.mp h1)) hmem
          · rw [ih_eep]
      refine ⟨hstep_gn, hstep_pgn, hstep_ri, hstep_rp, hstep_eep, fun m hm ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hm with hm_lt | rfl
      · exact ih_traj m (Nat.lt_succ_iff.mp hm_lt)
      · exact hnext_traj

/-- Exact equivalence between the coupled `GN-SHED` trajectory and `shedTrajectory` evaluated at
the induced renewal set `gnShedRenewalSet`. -/
theorem gnShedTrajectory_eq_shedTrajectory {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gnShedTrajectory hf d α β b θ₀ t =
      shedTrajectory hf (gnShedRenewalSet hf d α β b θ₀) d α β θ₀ t :=
  (gnShedState_invariant hf d α β b θ₀ t).2.2.2.2.2 t le_rfl

/-- Event-trigger characterization of renewals along the coupled `GN-SHED` trajectory. -/
theorem succ_mem_gnShedRenewalSet_iff {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    t + 1 ∈ gnShedRenewalSet hf d α β b θ₀ ↔
      (2 ≤ t + 1 ∧
        gnShedGradNorm hf d α β b θ₀ (t + 1) - gnShedGradNorm hf d α β b θ₀ t <
          b * (gnShedGradNorm hf d α β b θ₀ t - gnShedGradNorm hf d α β b θ₀ (t - 1))) ∨
        n ≤ (t + 1) - lastRenewal (gnShedRenewalSet hf d α β b θ₀) t :=
  succ_mem_gnRenewalSet_iff (gnShedGradNorm hf d α β b θ₀) b n t

/-- The coupled `GN-SHED` renewal set enforces bounded renewal delay `n - 1`. -/
theorem hasBoundedRenewalDelay_gnShedRenewalSet_pred {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    HasBoundedRenewalDelay (gnShedRenewalSet hf d α β b θ₀) (n - 1) :=
  hasBoundedRenewalDelay_gnRenewalSet_pred _ b n

/-- The coupled `GN-SHED` renewal set enforces bounded renewal delay `n`. -/
theorem hasBoundedRenewalDelay_gnShedRenewalSet {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    (α β b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    HasBoundedRenewalDelay (gnShedRenewalSet hf d α β b θ₀) n :=
  hasBoundedRenewalDelay_gnRenewalSet _ b n

/-- Global convergence of coupled `GN-SHED` to the unique global minimizer of `fedCost f`. -/
theorem gnShed_tendsto_minimizer {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (b : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Tendsto (fun t ↦ ‖gnShedTrajectory hf d α β b θ₀ t - θStar‖) atTop (𝓝 0) ∧
      Tendsto (gnShedTrajectory hf d α β b θ₀) atTop (𝓝 θStar) := by
  have htraj : gnShedTrajectory hf d α β b θ₀ =
      shedTrajectory hf (gnShedRenewalSet hf d α β b θ₀) d α β θ₀ :=
    funext (gnShedTrajectory_eq_shedTrajectory hf d α β b θ₀)
  rw [htraj]
  exact shed_tendsto_minimizer hf (gnShedRenewalSet hf d α β b θ₀) d hα₀ hα₁ hβ₀ hβ₁ θ₀

end RenewalSchedules

/-! ### One-Step Linear-Quadratic Error Bound -/

section LinearQuadraticBound

private lemma dotProduct_self_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma dotProduct_smul_one_mulVec {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp]

private lemma l2_opNorm_le_of_isSymm_abs_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin n), |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]; intro j
  let v := hHerm.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one j
  have hvv : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hHerm.eigenvalues j := by
    rw [hHerm.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, hv,
      one_pow, mul_one]
  rw [Real.norm_eq_abs, ← hvv]; simpa [hv] using hquad v

private lemma abs_dotProduct_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  have hinner : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪v, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  rw [hinner]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg v)).trans_eq (by ring))

private lemma intervalIntegral_quad (a b c t : ℝ) :
    (∫ s in (0 : ℝ)..t, (a + s * b + s ^ 2 * c)) = a * t + t ^ 2 * (b / 2) + t ^ 3 * (c / 3) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ a * u + u ^ 2 * (b / 2) + u ^ 3 * (c / 3))
        (a + s * b + s ^ 2 * c) s := fun s _ ↦
    ((((hasDerivAt_id s).const_mul a).add (((hasDerivAt_id s).pow 2).mul_const (b / 2))).add
      (((hasDerivAt_id s).pow 3).mul_const (c / 3))).congr_deriv (by dsimp; ring)
  have hcont : Continuous fun s : ℝ ↦ a + s * b + s ^ 2 * c := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]; ring

/-- Operator-norm error bound `‖averageHessianMat g θ θ' - hessianMat g θ‖ ≤ (L₀ / 2) * ‖θ - θ'‖`
under `L₀`-Lipschitz Hessian continuity. -/
theorem IsLocalSmoothStronglyConvex.l2_opNorm_averageHessianMat_sub_hessianMat_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    ‖averageHessianMat g θ θ' - hessianMat g θ‖ ≤ (L₀ / 2) * ‖θ - θ'‖ := by
  have hsymm : (averageHessianMat g θ θ' - hessianMat g θ).IsSymm :=
    (isSymm_averageHessianMat hg.contDiff θ θ').sub (isSymm_hessianMat hg.contDiff.contDiffAt)
  refine l2_opNorm_le_of_isSymm_abs_quad hsymm
    (mul_nonneg (div_nonneg hg.L_nonneg zero_le_two) (norm_nonneg _)) fun v ↦ ?_
  have hm := (continuous_hessianMat hg.contDiff).comp
    (by fun_prop : Continuous fun t : ℝ ↦ θ + t • (θ' - θ))
  have hcont : Continuous fun t : ℝ ↦
      v.ofLp ⬝ᵥ ((hessianMat g (θ + t • (θ' - θ)) - hessianMat g θ) *ᵥ v.ofLp) :=
    continuous_const.dotProduct ((hm.sub continuous_const).matrix_mulVec continuous_const)
  have hint_eq : v.ofLp ⬝ᵥ ((averageHessianMat g θ θ' - hessianMat g θ) *ᵥ v.ofLp) =
      ∫ t in (0 : ℝ)..1,
        v.ofLp ⬝ᵥ ((hessianMat g (θ + t • (θ' - θ)) - hessianMat g θ) *ᵥ v.ofLp) := by
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ v.ofLp ⬝ᵥ (hessianMat g (θ + t • (θ' - θ)) *ᵥ v.ofLp)) volume 0 1 :=
      (continuous_const.dotProduct (hm.matrix_mulVec continuous_const)).intervalIntegrable 0 1
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_averageHessianMat_mulVec hg.contDiff]
    conv_lhs => rhs; rw [show v.ofLp ⬝ᵥ (hessianMat g θ *ᵥ v.ofLp) =
      ∫ _ in (0 : ℝ)..1, v.ofLp ⬝ᵥ (hessianMat g θ *ᵥ v.ofLp) by simp]
    rw [← intervalIntegral.integral_sub hi1 intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hint_eq]; let B := L₀ * ‖θ - θ'‖ * ‖v‖ ^ 2
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |v.ofLp ⬝ᵥ ((hessianMat g (θ + t • (θ' - θ)) - hessianMat g θ) *ᵥ v.ofLp)| ≤
        0 + t * B + t ^ 2 * 0 := fun t ht ↦ by
    have h1 := abs_dotProduct_mulVec_le (hessianMat g (θ + t • (θ' - θ)) - hessianMat g θ) v
    have h2 := hg.hessian_lipschitz (θ + t • (θ' - θ)) θ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev θ' θ] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)
    dsimp [B]
    linarith [show L₀ * (t * ‖θ - θ'‖) * ‖v‖ ^ 2 = t * (L₀ * ‖θ - θ'‖ * ‖v‖ ^ 2) by ring]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t : ℝ ↦
    v.ofLp ⬝ᵥ ((hessianMat g (θ + t • (θ' - θ)) - hessianMat g θ) *ᵥ v.ofLp)) zero_le_one
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont.abs.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ ↦ 0 + t * B + t ^ 2 * 0).intervalIntegrable 0 1) hpt
  have heval := intervalIntegral_quad 0 B 0 1
  dsimp [B] at hmono heval; linarith

/-- Quadratic Taylor remainder bound for the gradient of an `IsLocalSmoothStronglyConvex`
objective: `‖gradient g θ - gradient g θ' - H(θ) (θ - θ')‖ ≤ (L₀ / 2) * ‖θ - θ'‖ ^ 2`. -/
theorem norm_gradient_sub_hessianMat_mulVec_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ θ' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient g θ - gradient g θ' -
        WithLp.toLp 2 (hessianMat g θ *ᵥ (θ - θ').ofLp)‖ ≤ (L₀ / 2) * ‖θ - θ'‖ ^ 2 := by
  have hgrad := gradient_ofLp_eq_add_averageHessianMat_mulVec hg.contDiff θ' θ
  have hrew : gradient g θ - gradient g θ' - WithLp.toLp 2 (hessianMat g θ *ᵥ (θ - θ').ofLp) =
      WithLp.toLp 2 ((averageHessianMat g θ θ' - hessianMat g θ) *ᵥ (θ - θ').ofLp) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hgrad,
      add_sub_cancel_left, averageHessianMat_comm g θ θ', Matrix.sub_mulVec]
  rw [hrew]
  exact ((averageHessianMat g θ θ' - hessianMat g θ).l2_opNorm_mulVec (θ - θ')).trans
    ((mul_le_mul_of_nonneg_right (hg.l2_opNorm_averageHessianMat_sub_hessianMat_le θ θ')
      (norm_nonneg _)).trans_eq (by ring))

/-- Quadratic Taylor remainder bound centered at `minimizerOfStrongConvex g hg`. -/
theorem norm_gradient_sub_hessianMat_mulVec_minimizer_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖gradient g θ -
        WithLp.toLp 2 (hessianMat g θ *ᵥ (θ - minimizerOfStrongConvex g hg).ofLp)‖ ≤
      (L₀ / 2) * ‖θ - minimizerOfStrongConvex g hg‖ ^ 2 := by
  simpa [gradient_minimizerOfStrongConvex] using
    norm_gradient_sub_hessianMat_mulVec_le hg θ (minimizerOfStrongConvex g hg)

private lemma inv_mul_lin_eq {ρ lam L₀ d₀ η h : ℝ} (hρ : ρ ≠ 0) :
    ρ⁻¹ * ((ρ - lam) + L₀ * d₀ + (1 - η) * h) =
      (1 - lam / ρ) + (L₀ / ρ) * d₀ + (1 - η) * (h / ρ) := by
  simp only [div_eq_mul_inv]; linear_combination inv_mul_cancel₀ hρ

private lemma ntUpdate_sub_eq {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat Ht : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (θ θStar : EuclideanSpace ℝ (Fin n)) :
    ntUpdate g Hhat η θ - θStar =
      WithLp.toLp 2 (((1 : Matrix (Fin n) (Fin n) ℝ) - η • Hhat⁻¹ * Ht) *ᵥ (θ - θStar).ofLp) -
        η • WithLp.toLp 2 (Hhat⁻¹ *ᵥ
          (gradient g θ - WithLp.toLp 2 (Ht *ᵥ (θ - θStar).ofLp)).ofLp) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [ntUpdate_ofLp, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

section ShedLinearQuad

variable {M n : ℕ} [NeZero n] {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}

/-- Linear error-contraction coefficient $c_{1,t}$ of SHED at iteration `t`. -/
@[expose] noncomputable def shedLinearCoeff (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  (1 - shedMinEigBar hf I d α β θ₀ t / shedRhoBar hf I d α β θ₀ t) +
    (avgLip L / shedRhoBar hf I d α β θ₀ t) *
      ‖shedTrajectory hf I d α β θ₀ t - shedTrajectory hf I d α β θ₀ (lastRenewal I t)‖ +
    (1 - shedStepSize hf I d α β θ₀ t) *
      (‖hessianMat (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ / shedRhoBar hf I d α β θ₀ t)

/-- Definitional expansion of `shedLinearCoeff`. -/
theorem shedLinearCoeff_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedLinearCoeff hf I d α β θ₀ t =
      (1 - shedMinEigBar hf I d α β θ₀ t / shedRhoBar hf I d α β θ₀ t) +
        (avgLip L / shedRhoBar hf I d α β θ₀ t) *
          ‖shedTrajectory hf I d α β θ₀ t - shedTrajectory hf I d α β θ₀ (lastRenewal I t)‖ +
        (1 - shedStepSize hf I d α β θ₀ t) *
          (‖hessianMat (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ /
            shedRhoBar hf I d α β θ₀ t) := rfl

/-- Quadratic error coefficient $c_{2,t} = \eta_t \bar{L} / (2 \bar{\rho}_t)$ of SHED. -/
@[expose] noncomputable def shedQuadCoeff (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  shedStepSize hf I d α β θ₀ t * avgLip L / (2 * shedRhoBar hf I d α β θ₀ t)

/-- Definitional expansion of `shedQuadCoeff`. -/
theorem shedQuadCoeff_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedQuadCoeff hf I d α β θ₀ t =
      shedStepSize hf I d α β θ₀ t * avgLip L / (2 * shedRhoBar hf I d α β θ₀ t) := rfl

private lemma l2_opNorm_one_sub_inv_mul_hessian_le_of_step_le_one [NeZero M]
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hstep : shedStepSize hf I d α β θ₀ t ≤ 1) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) -
        shedStepSize hf I d α β θ₀ t • (shedHessianApprox hf I d α β θ₀ t)⁻¹ *
          hessianMat (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ ≤
      shedLinearCoeff hf I d α β θ₀ t := by
  let θt := shedTrajectory hf I d α β θ₀ t
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  let Hhat := shedHessianApprox hf I d α β θ₀ t; let Ht := hessianMat (fedCost f) θt
  let Hk := hessianMat (fedCost f) θk; let ηt := shedStepSize hf I d α β θ₀ t
  let ρbar := shedRhoBar hf I d α β θ₀ t; let lamBar := shedMinEigBar hf I d α β θ₀ t
  have hρ_pos : 0 < ρbar := shedRhoBar_pos hf I d α β θ₀ t
  have hfac : (1 : Matrix (Fin n) (Fin n) ℝ) - ηt • Hhat⁻¹ * Ht =
      Hhat⁻¹ * ((Hhat - Ht) + (1 - ηt) • Ht) := by
    rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (shedHessianApprox_posDef hf I d α β θ₀ t).isUnit), sub_smul, one_smul]; abel
  have htrunc : ‖Hhat - Hk‖ ≤ ρbar - lamBar := by
    dsimp [Hhat, Hk, ρbar, lamBar]
    rw [shedHessianApprox_def, shedRhoBar_def, shedMinEigBar_def,
      hessianMat_fedCost (fun i ↦ (hf i).contDiff) θk]
    exact l2_opNorm_cvxGlobalApprox_sub_le _ _ _
  have hlip : ‖Hk - Ht‖ ≤ avgLip L * ‖θt - θk‖ := by
    rw [norm_sub_rev]; exact hf.isLocalSmoothStronglyConvex.hessian_lipschitz θt θk
  have hdiff : ‖Hhat - Ht‖ ≤ (ρbar - lamBar) + avgLip L * ‖θt - θk‖ :=
    (by congr 1; abel : ‖Hhat - Ht‖ = ‖(Hhat - Hk) + (Hk - Ht)‖).trans_le
      ((norm_add_le _ _).trans (add_le_add htrunc hlip))
  have hsmul : ‖(1 - ηt) • Ht‖ = (1 - ηt) * ‖Ht‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hstep)]
  have hsum : ‖(Hhat - Ht) + (1 - ηt) • Ht‖ ≤
      (ρbar - lamBar) + avgLip L * ‖θt - θk‖ + (1 - ηt) * ‖Ht‖ :=
    (norm_add_le _ _).trans (by rw [hsmul]; linarith)
  rw [hfac]
  exact (norm_mul_le _ _).trans ((mul_le_mul (l2_opNorm_cvxGlobalApprox_inv_le _ _ _) hsum
    (norm_nonneg _) (inv_nonneg.mpr hρ_pos.le)).trans_eq (inv_mul_lin_eq hρ_pos.ne'))

/-- Operator-norm bound on `1 - η_t • Hhat_t⁻¹ * H(θ_t)` in terms of `shedLinearCoeff`. -/
theorem l2_opNorm_one_sub_shedStepSize_inv_mul_hessian_le [NeZero M]
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) -
        shedStepSize hf I d α β θ₀ t • (shedHessianApprox hf I d α β θ₀ t)⁻¹ *
          hessianMat (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ ≤
      shedLinearCoeff hf I d α β θ₀ t :=
  l2_opNorm_one_sub_inv_mul_hessian_le_of_step_le_one hf I d α β θ₀ t
    (shedStepSize_le_one hf I d hβ₀ hβ₁ θ₀ t)

private lemma norm_shedTrajectory_succ_sub_minimizer_le_of_step_bounds [NeZero M]
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hη_nonneg : 0 ≤ shedStepSize hf I d α β θ₀ t) (hη_le : shedStepSize hf I d α β θ₀ t ≤ 1) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
      shedLinearCoeff hf I d α β θ₀ t * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ +
        shedQuadCoeff hf I d α β θ₀ t * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ^ 2 := by
  intro θStar
  let θt := shedTrajectory hf I d α β θ₀ t; let Hhat := shedHessianApprox hf I d α β θ₀ t
  let Ht := hessianMat (fedCost f) θt; let ηt := shedStepSize hf I d α β θ₀ t
  let r : EuclideanSpace ℝ (Fin n) :=
    gradient (fedCost f) θt - WithLp.toLp 2 (Ht *ᵥ (θt - θStar).ofLp)
  have hr_le : ‖r‖ ≤ (avgLip L / 2) * ‖θt - θStar‖ ^ 2 :=
    norm_gradient_sub_hessianMat_mulVec_minimizer_le hf.isLocalSmoothStronglyConvex θt
  have hlin := l2_opNorm_one_sub_inv_mul_hessian_le_of_step_le_one hf I d α β θ₀ t hη_le
  have hinv : ‖Hhat⁻¹‖ ≤ (shedRhoBar hf I d α β θ₀ t)⁻¹ := l2_opNorm_cvxGlobalApprox_inv_le _ _ _
  have hρ_pos := shedRhoBar_pos hf I d α β θ₀ t; have hL_nonneg := avgLip_nonneg hf
  have hquad : ηt * (‖Hhat⁻¹‖ * ((avgLip L / 2) * ‖θt - θStar‖ ^ 2)) ≤
      shedQuadCoeff hf I d α β θ₀ t * ‖θt - θStar‖ ^ 2 := by
    rw [shedQuadCoeff_def]
    calc ηt * (‖Hhat⁻¹‖ * ((avgLip L / 2) * ‖θt - θStar‖ ^ 2))
        = (ηt * avgLip L * ‖Hhat⁻¹‖ / 2) * ‖θt - θStar‖ ^ 2 := by ring
      _ ≤ (ηt * avgLip L * (shedRhoBar hf I d α β θ₀ t)⁻¹ / 2) * ‖θt - θStar‖ ^ 2 := by gcongr
      _ = (ηt * avgLip L / (2 * shedRhoBar hf I d α β θ₀ t)) * ‖θt - θStar‖ ^ 2 := by
        congr 1; field_simp [hρ_pos.ne']
  rw [shedTrajectory_succ, ntUpdate_sub_eq (fedCost f) Hhat Ht ηt θt θStar]
  refine (norm_sub_le _ _).trans (add_le_add
    ((((1 : Matrix (Fin n) (Fin n) ℝ) - ηt • Hhat⁻¹ * Ht).l2_opNorm_mulVec _).trans
      (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))) ?_)
  rw [norm_smul, Real.norm_of_nonneg hη_nonneg]
  exact ((mul_le_mul_of_nonneg_left (Hhat⁻¹.l2_opNorm_mulVec r) hη_nonneg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le (norm_nonneg _))
      hη_nonneg)).trans hquad

/-- One-step linear-quadratic estimation-error bound for SHED across all iterations `t : ℕ`:
`‖θ_{t+1} - θ*‖ ≤ c_{1,t} ‖θ_t - θ*‖ + c_{2,t} ‖θ_t - θ*‖ ^ 2`. -/
theorem norm_shedTrajectory_succ_sub_minimizer_le [NeZero M]
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
      shedLinearCoeff hf I d α β θ₀ t * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ +
        shedQuadCoeff hf I d α β θ₀ t * ‖shedTrajectory hf I d α β θ₀ t - θStar‖ ^ 2 :=
  norm_shedTrajectory_succ_sub_minimizer_le_of_step_bounds hf I d α β θ₀ t
    (shedStepSize_pos hf I d hβ₀ θ₀ t).le (shedStepSize_le_one hf I d hβ₀.le hβ₁ θ₀ t)

/-- Specialization of the one-step linear-quadratic error bound at `shedStepSize ... t = 1`. -/
theorem norm_shedTrajectory_succ_sub_minimizer_le_of_step_eq_one [NeZero M]
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hstep : shedStepSize hf I d α β θ₀ t = 1) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    let θt := shedTrajectory hf I d α β θ₀ t
    let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
    let ρbar := shedRhoBar hf I d α β θ₀ t; let lamBar := shedMinEigBar hf I d α β θ₀ t
    ‖shedTrajectory hf I d α β θ₀ (t + 1) - θStar‖ ≤
      ((1 - lamBar / ρbar) + (avgLip L / ρbar) * ‖θt - θk‖ +
        (avgLip L / (2 * ρbar)) * ‖θt - θStar‖) * ‖θt - θStar‖ := by
  intro θStar θt θk ρbar lamBar
  have hmain := norm_shedTrajectory_succ_sub_minimizer_le_of_step_bounds hf I d α β θ₀ t
    (by linarith : 0 ≤ shedStepSize hf I d α β θ₀ t) (by linarith)
  dsimp only at hmain; rw [shedLinearCoeff_def, shedQuadCoeff_def, hstep] at hmain
  exact hmain.trans_eq (by ring)

end ShedLinearQuad

end LinearQuadraticBound

/-! ### Unit Step-Size Acceptance Near the Minimizer and Unaveraged-Kappa Counterexample -/

section UnitStepAcceptance

private lemma nt_dir_properties {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) {Hhat : Matrix (Fin n) (Fin n) ℝ} (hH : Hhat.PosDef)
    (hμH : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat) (θ : EuclideanSpace ℝ (Fin n)) :
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient g θ).ofLp)
    let σBarSq := ⟪p, gradient g θ⟫_ℝ
    0 ≤ σBarSq ∧ p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) = σBarSq ∧ μ * ‖p‖ ^ 2 ≤ σBarSq ∧
      ‖p‖ ≤ Real.sqrt σBarSq / Real.sqrt μ ∧
      Real.sqrt μ * Real.sqrt σBarSq ≤ ‖gradient g θ‖ := by
  intro p σBarSq
  have hdet : IsUnit Hhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hHp : Hhat *ᵥ p.ofLp = (gradient g θ).ofLp := by
    dsimp [p]; rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hquad_eq : p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) = σBarSq := by
    dsimp [σBarSq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hHp, dotProduct_comm]
  have hμ_le : μ * ‖p‖ ^ 2 ≤ σBarSq := by
    rw [← hquad_eq]; simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner hμH p.ofLp
  have hσ_nonneg : 0 ≤ σBarSq := (mul_nonneg hμ.le (sq_nonneg ‖p‖)).trans hμ_le
  have hp_norm : ‖p‖ ≤ Real.sqrt σBarSq / Real.sqrt μ := by
    rw [← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_div hσ_nonneg μ]
    exact Real.sqrt_le_sqrt ((le_div_iff₀' hμ).mpr hμ_le)
  have hσ_cs : σBarSq ≤ ‖p‖ * ‖gradient g θ‖ := real_inner_le_norm p (gradient g θ)
  have hμσ_le_grad_sq : μ * σBarSq ≤ ‖gradient g θ‖ ^ 2 := by
    rcases eq_or_lt_of_le hσ_nonneg with h0 | hσ_pos
    · rw [← h0, mul_zero]; exact sq_nonneg _
    · have hsq1 : σBarSq ^ 2 ≤ ‖p‖ ^ 2 * ‖gradient g θ‖ ^ 2 :=
        (pow_le_pow_left₀ hσ_nonneg hσ_cs 2).trans_eq (by ring)
      have hsq2 : μ * σBarSq ^ 2 ≤ σBarSq * ‖gradient g θ‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq1 hμ.le).trans
          ((by ring : μ * (‖p‖ ^ 2 * ‖gradient g θ‖ ^ 2) = (μ * ‖p‖ ^ 2) * ‖gradient g θ‖ ^ 2) ▸
            mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _))
      exact le_of_mul_le_mul_left
        (by linarith : σBarSq * (μ * σBarSq) ≤ σBarSq * ‖gradient g θ‖ ^ 2) hσ_pos
  refine ⟨hσ_nonneg, hquad_eq, hμ_le, hp_norm, ?_⟩
  rw [← Real.sqrt_mul hμ.le, ← Real.sqrt_sq (norm_nonneg (gradient g θ))]
  exact Real.sqrt_le_sqrt hμσ_le_grad_sq

/-- Cubic upper bound along the preconditioned Newton-type ray `η ↦ g (θ - η • p)` for `0 ≤ η`. -/
theorem ntCubicUpperBound {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) {Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hhat.PosDef) (hμH : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat)
    (θ : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 ≤ η) :
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient g θ).ofLp)
    let σBarSq := ⟪p, gradient g θ⟫_ℝ; let σSq := p.ofLp ⬝ᵥ (hessianMat g θ *ᵥ p.ofLp)
    g (θ - η • p) ≤ g θ - η * σBarSq + (η ^ 2 / 2) * σSq +
      (η ^ 3 / 6) * L₀ * (Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3) := by
  intro p σBarSq σSq
  obtain ⟨_, _, _, hp_norm, _⟩ := nt_dir_properties hg.κ_pos hH hμH θ
  let C : ℝ := L₀ * (Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3)
  have hp_cube : ‖p‖ ^ 3 ≤ Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg p) hp_norm 3).trans_eq (div_pow _ _ 3)
  let φ : ℝ → ℝ := fun t ↦ g (θ - t • p); let φ' : ℝ → ℝ := fun t ↦ -⟪p, gradient g (θ - t • p)⟫_ℝ
  let φ'' : ℝ → ℝ := fun t ↦ p.ofLp ⬝ᵥ (hessianMat g (θ - t • p) *ᵥ p.ofLp)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θ - s • p) (-p) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const p).const_sub θ
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hd := (hg.contDiff.differentiable (by norm_num) (θ - t • p)).hasGradientAt.hasFDerivAt
    simpa only [φ, φ', Function.comp_def, toDual_apply_apply, inner_neg_right, real_inner_comm]
      using hd.comp_hasDerivAt t (hγ t)
  have hderiv2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hgrad_d := (hg.contDiff.contDiffAt (x := θ - t • p)).hasDerivAt_gradient_comp (hγ t)
    have hp_d := ((innerSL ℝ (-p)).hasFDerivAt.comp_hasDerivAt t hgrad_d).congr_deriv (by
      rw [innerSL_apply_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hessianMat_mulVec,
        dotProduct_comm])
    rwa [show (⇑(innerSL ℝ (-p)) ∘ fun s : ℝ ↦ gradient g (θ - s • p)) = φ' from
      funext fun s ↦ by simp [φ']] at hp_d
  have hcont1 : Continuous φ' :=
    (continuous_const.inner
      ((hg.contDiff.continuous_gradient (by norm_num)).comp (by fun_prop))).neg
  have hcont2 : Continuous φ'' :=
    continuous_const.dotProduct (((continuous_hessianMat hg.contDiff).comp
      (by fun_prop : Continuous fun t : ℝ ↦ θ - t • p)).matrix_mulVec continuous_const)
  have hφ''_bound : ∀ s : ℝ, 0 ≤ s → φ'' s ≤ σSq + s * C + s ^ 2 * 0 := fun s hs ↦ by
    have hdiff : φ'' s - σSq =
        p.ofLp ⬝ᵥ ((hessianMat g (θ - s • p) - hessianMat g θ) *ᵥ p.ofLp) := by
      dsimp [φ'', σSq]; rw [Matrix.sub_mulVec, dotProduct_sub]
    have h1 :=
      le_of_abs_le (abs_dotProduct_mulVec_le (hessianMat g (θ - s • p) - hessianMat g θ) p)
    have h2 := hg.hessian_lipschitz (θ - s • p) θ
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs] at h2
    have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖p‖)
    have h4 := mul_le_mul_of_nonneg_left hp_cube (mul_nonneg hs hg.L_nonneg)
    dsimp [C]; linarith [show L₀ * (s * ‖p‖) * ‖p‖ ^ 2 = s * L₀ * ‖p‖ ^ 3 by ring,
      show s * L₀ * (Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3) =
        s * (L₀ * (Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3)) by ring]
  have hφ'_bound : ∀ t ∈ Icc (0 : ℝ) η, φ' t ≤ -σBarSq + t * σSq + t ^ 2 * (C / 2) :=
    fun t ht ↦ by
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hderiv2 s) (hcont2.intervalIntegrable 0 t)
      have hpoly1 : Continuous fun s : ℝ ↦ σSq + s * C + s ^ 2 * 0 := by fun_prop
      have hmono1 := intervalIntegral.integral_mono_on (μ := volume) ht.1
        (hcont2.intervalIntegrable 0 t) (hpoly1.intervalIntegrable 0 t)
        (fun s hs ↦ hφ''_bound s hs.1)
      have heval1 := intervalIntegral_quad σSq C 0 t
      have hφ'0 : φ' 0 = -σBarSq := by simp [φ', σBarSq]
      linarith
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv1 t) (hcont1.intervalIntegrable 0 η)
  have hpoly2 : Continuous fun t : ℝ ↦ -σBarSq + t * σSq + t ^ 2 * (C / 2) := by fun_prop
  have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hη
    (hcont1.intervalIntegrable 0 η) (hpoly2.intervalIntegrable 0 η) hφ'_bound
  have heval2 := intervalIntegral_quad (-σBarSq) σSq (C / 2) η
  have hφ0 : φ 0 = g θ := by simp [φ]
  dsimp [C, φ] at heval2 hftc2; linarith

/-- Outdated-Hessian quadratic-form bound `p^T H(θ) p ≤ σBarSq + (L₀ * σBarSq / μ) * ‖θ - θk‖`. -/
theorem ntOutdatedHessianQuadBound {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) {Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hhat.PosDef) (hμH : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat)
    {θ θk : EuclideanSpace ℝ (Fin n)} (hHk : hessianMat g θk ≤ Hhat) :
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient g θ).ofLp); let σBarSq := ⟪p, gradient g θ⟫_ℝ
    p.ofLp ⬝ᵥ (hessianMat g θ *ᵥ p.ofLp) ≤ σBarSq + (L₀ * σBarSq / μ) * ‖θ - θk‖ := by
  intro p σBarSq
  obtain ⟨_, hquad_eq, hμ_le, _, _⟩ := nt_dir_properties hg.κ_pos hH hμH θ
  change p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) = σBarSq at hquad_eq
  have hdecomp : p.ofLp ⬝ᵥ (hessianMat g θ *ᵥ p.ofLp) =
      p.ofLp ⬝ᵥ (hessianMat g θk *ᵥ p.ofLp) +
        p.ofLp ⬝ᵥ ((hessianMat g θ - hessianMat g θk) *ᵥ p.ofLp) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
  have h1 : p.ofLp ⬝ᵥ (hessianMat g θk *ᵥ p.ofLp) ≤ σBarSq := by
    rw [← hquad_eq]; exact Matrix.dotProduct_mulVec_le_of_loewner hHk p.ofLp
  have habs := le_of_abs_le (abs_dotProduct_mulVec_le (hessianMat g θ - hessianMat g θk) p)
  have hlip := mul_le_mul_of_nonneg_right (hg.hessian_lipschitz θ θk) (sq_nonneg ‖p‖)
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀' hg.κ_pos).mpr hμ_le)
    (mul_nonneg hg.L_nonneg (norm_nonneg (θ - θk)))
  linarith [show L₀ * ‖θ - θk‖ * (σBarSq / μ) = (L₀ * σBarSq / μ) * ‖θ - θk‖ by ring]

/-- Intermediate gradient-norm sufficient condition for unit-step Armijo acceptance. -/
theorem armijoCond_one_of_grad_cond {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) {Hhat : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hhat.PosDef) (hμH : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat)
    {θ θk θStar : EuclideanSpace ℝ (Fin n)} (hHk : hessianMat g θk ≤ Hhat) {α : ℝ}
    (hcond : L₀ * (3 * μ * (‖θ - θStar‖ + ‖θk - θStar‖) + ‖gradient g θ‖) ≤
      3 * μ ^ 2 * (1 - 2 * α)) :
    armijoCond g θ (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient g θ).ofLp)) (gradient g θ) α 1 := by
  let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient g θ).ofLp); let σBarSq := ⟪p, gradient g θ⟫_ℝ
  let σSq := p.ofLp ⬝ᵥ (hessianMat g θ *ᵥ p.ofLp); have hμ : 0 < μ := hg.κ_pos
  obtain ⟨hσ_nonneg, _, _, _, hsqrt_grad⟩ := nt_dir_properties hμ hH hμH θ
  change 0 ≤ σBarSq at hσ_nonneg
  change Real.sqrt μ * Real.sqrt σBarSq ≤ ‖gradient g θ‖ at hsqrt_grad
  have hcubic := ntCubicUpperBound hg hH hμH θ zero_le_one
  have hquad := ntOutdatedHessianQuadBound hg hH hμH (θ := θ) hHk; dsimp only at hquad
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hcube_rew : Real.sqrt σBarSq ^ 3 / Real.sqrt μ ^ 3 =
      σBarSq * ((Real.sqrt μ * Real.sqrt σBarSq) / μ ^ 2) := by
    rw [pow_succ', Real.sq_sqrt hσ_nonneg, pow_succ', Real.sq_sqrt hμ.le]
    field_simp [hμ.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hμ.le]
  have htri : ‖θ - θk‖ ≤ ‖θ - θStar‖ + ‖θk - θStar‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (θ - θStar) (θk - θStar)
  have ht1 : (L₀ / (2 * μ)) * ‖θ - θk‖ ≤ (L₀ / (2 * μ)) * (‖θ - θStar‖ + ‖θk - θStar‖) :=
    mul_le_mul_of_nonneg_left htri (div_nonneg hg.L_nonneg (by positivity))
  have ht2 : (L₀ / 6) * ((Real.sqrt μ * Real.sqrt σBarSq) / μ ^ 2) ≤
      (L₀ / 6) * (‖gradient g θ‖ / μ ^ 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt_grad (sq_nonneg μ))
      (div_nonneg hg.L_nonneg (by norm_num))
  have hid : (L₀ / (2 * μ)) * (‖θ - θStar‖ + ‖θk - θStar‖) +
        (L₀ / 6) * (‖gradient g θ‖ / μ ^ 2) =
      (L₀ * (3 * μ * (‖θ - θStar‖ + ‖θk - θStar‖) + ‖gradient g θ‖)) / (6 * μ ^ 2) := by
    field_simp [hμ.ne']; ring
  have hpen_div : (L₀ * (3 * μ * (‖θ - θStar‖ + ‖θk - θStar‖) + ‖gradient g θ‖)) /
      (6 * μ ^ 2) ≤ 1 / 2 - α := by
    have hdiv := div_le_div_of_nonneg_right hcond (by positivity : 0 ≤ 6 * μ ^ 2)
    rwa [show (3 * μ ^ 2 * (1 - 2 * α)) / (6 * μ ^ 2) = 1 / 2 - α by field_simp [hμ.ne']; ring]
      at hdiv
  have hpen_mul := mul_le_mul_of_nonneg_left
    (show (L₀ / (2 * μ)) * ‖θ - θk‖ + (L₀ / 6) * ((Real.sqrt μ * Real.sqrt σBarSq) / μ ^ 2) ≤
      1 / 2 - α by linarith) hσ_nonneg
  rw [armijoCond_iff]; change g (θ - (1 : ℝ) • p) ≤ g θ - α * 1 * σBarSq
  dsimp only at hcubic; rw [hcube_rew] at hcubic
  linarith [show (1 ^ 2 / 2 : ℝ) * (σBarSq + (L₀ * σBarSq / μ) * ‖θ - θk‖) +
      (1 ^ 3 / 6) * L₀ * (σBarSq * ((Real.sqrt μ * Real.sqrt σBarSq) / μ ^ 2)) =
    σBarSq / 2 + σBarSq * ((L₀ / (2 * μ)) * ‖θ - θk‖ +
      (L₀ / 6) * ((Real.sqrt μ * Real.sqrt σBarSq) / μ ^ 2)) by ring]

private lemma armijoBacktrackingStep_eq_one_of_armijoCond_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (harm1 : armijoCond f θ p g α 1) : armijoBacktrackingStep f θ p g α β = 1 := by
  have hex : ∃ k : ℕ, armijoCond f θ p g α (β ^ k) := ⟨0, by simpa using harm1⟩
  rcases armijoBacktrackingStep_spec hex with ⟨k, hstep, -, hmin⟩
  have hk0 : k = 0 := Nat.eq_zero_of_not_pos fun hk_pos ↦ hmin 0 hk_pos (by simpa using harm1)
  simp [hstep, hk0]

section ShedUnitStep

variable {M n : ℕ} [NeZero M] [NeZero n]
  {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}

/-- Maximum estimation error `max ‖θ_t - θ*‖ ‖θ_{k_t} - θ*‖` at step `t` of SHED. -/
@[expose] noncomputable def shedDelayMaxError (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  max ‖shedTrajectory hf I d α β θ₀ t - θStar‖
    ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) - θStar‖

/-- Definitional expansion of `shedDelayMaxError`. -/
theorem shedDelayMaxError_def (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ)
    (d : ℕ → Fin M → ℕ) (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedDelayMaxError hf I d α β θ₀ t =
      max ‖shedTrajectory hf I d α β θ₀ t -
            minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖
        ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) -
            minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ := rfl

/-- Under bounded renewal delay, `shedDelayMaxError hf I d α β θ₀ t → 0` as `t → ∞`. -/
theorem tendsto_shedDelayMaxError_zero (hf : IsFedSmoothStronglyConvex f κ K L) {I : Set ℕ}
    {lBar : ℕ} (hI : HasBoundedRenewalDelay I lBar) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (shedDelayMaxError hf I d α β θ₀) atTop (𝓝 0) := by
  have h1 := (shed_tendsto_minimizer hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀).1
  have h2 := tendsto_norm_shedTrajectory_lastRenewal_sub_minimizer hf hI d hα₀ hα₁ hβ₀ hβ₁ θ₀
  have hfun : shedDelayMaxError hf I d α β θ₀ = fun t ↦
      max ‖shedTrajectory hf I d α β θ₀ t -
            minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖
        ‖shedTrajectory hf I d α β θ₀ (lastRenewal I t) -
            minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex‖ := rfl
  rw [hfun]; simpa only [max_self] using h1.max h2

variable (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)

omit [NeZero M] in
private lemma shed_loewner_bounds (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    avgKappa κ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ shedHessianApprox hf I d α β θ₀ t ∧
      hessianMat (fedCost f) (shedTrajectory hf I d α β θ₀ (lastRenewal I t)) ≤
        shedHessianApprox hf I d α β θ₀ t := by
  refine ⟨?_, ?_⟩
  · have h1 : avgKappa κ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        shedRhoBar hf I d α β θ₀ t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (avgKappa_le_shedRhoBar hf I d α β θ₀ t))
    exact h1.trans (smul_le_cvxGlobalApprox _ _ _)
  · rw [hessianMat_fedCost (fun i ↦ (hf i).contDiff), shedHessianApprox_def]
    exact fedAvgMatrix_le_cvxGlobalApprox _ _ _

/-- SHED specialization of the outdated-Hessian quadratic-form bound at iteration `t`. -/
theorem shed_hessianQuad_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let θt := shedTrajectory hf I d α β θ₀ t
    let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
    let pt := WithLp.toLp 2
      ((shedHessianApprox hf I d α β θ₀ t)⁻¹ *ᵥ (gradient (fedCost f) θt).ofLp)
    let σBarSq := ⟪pt, gradient (fedCost f) θt⟫_ℝ
    pt.ofLp ⬝ᵥ (hessianMat (fedCost f) θt *ᵥ pt.ofLp) ≤
      σBarSq + (avgLip L * σBarSq / avgKappa κ) * ‖θt - θk‖ := by
  obtain ⟨hμH, hHk⟩ := shed_loewner_bounds hf I d α β θ₀ t
  exact ntOutdatedHessianQuadBound hf.isLocalSmoothStronglyConvex
    (shedHessianApprox_posDef hf I d α β θ₀ t) hμH hHk

/-- SHED specialization of the gradient-norm condition for unit-step Armijo acceptance. -/
theorem shed_armijoCond_one_of_grad_cond (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
      avgLip L * (3 * avgKappa κ * (‖θt - θStar‖ + ‖θk - θStar‖) +
        ‖gradient (fedCost f) θt‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α)) :
    let θt := shedTrajectory hf I d α β θ₀ t; let gt := gradient (fedCost f) θt
    armijoCond (fedCost f) θt
      (WithLp.toLp 2 ((shedHessianApprox hf I d α β θ₀ t)⁻¹ *ᵥ gt.ofLp)) gt α 1 := by
  obtain ⟨hμH, hHk⟩ := shed_loewner_bounds hf I d α β θ₀ t
  exact armijoCond_one_of_grad_cond hf.isLocalSmoothStronglyConvex
    (shedHessianApprox_posDef hf I d α β θ₀ t) hμH hHk hcond

/-- Unit-step Armijo acceptance at step `t` of SHED for any global smoothness bound `K_glob`
under the cleared-denominator proximity condition (valid for all `0 ≤ avgLip L`). -/
theorem shed_armijoCond_one_of_cond_of_smoothBound (α β : ℝ) {K_glob : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖) +
        K_glob * ‖θt - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α)) :
    let θt := shedTrajectory hf I d α β θ₀ t; let gt := gradient (fedCost f) θt
    armijoCond (fedCost f) θt
      (WithLp.toLp 2 ((shedHessianApprox hf I d α β θ₀ t)⁻¹ *ᵥ gt.ofLp)) gt α 1 := by
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  let θt := shedTrajectory hf I d α β θ₀ t
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  have hg_K : IsLocalSmoothStronglyConvex (fedCost f) (avgKappa κ) K_glob (avgLip L) :=
    { hf.isLocalSmoothStronglyConvex with hessian_upper := hK_glob }
  have hgrad_le : ‖gradient (fedCost f) θt‖ ≤ K_glob * ‖θt - θStar‖ := by
    simpa [θStar, gradient_minimizerOfStrongConvex] using hg_K.norm_gradient_sub_le θStar θt
  have hk : ‖θk - θStar‖ ≤ shedDelayMaxError hf I d α β θ₀ t := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : ‖θt - θStar‖ + ‖θk - θStar‖ ≤
      shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖)
    (mul_nonneg zero_le_three (avgKappa_pos hf).le)
  exact shed_armijoCond_one_of_grad_cond hf I d α β θ₀ t
    ((mul_le_mul_of_nonneg_left (by linarith) (avgLip_nonneg hf)).trans hcond)

/-- Cleared-denominator unit step-size guarantee `shedStepSize ... t = 1` for any global
smoothness bound `K_glob` of `fedCost f` (valid for all `0 ≤ avgLip L`). -/
theorem shedStepSize_eq_one_of_cond_of_smoothBound (α β : ℝ) {K_glob : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖) +
        K_glob * ‖θt - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α)) :
    shedStepSize hf I d α β θ₀ t = 1 :=
  armijoBacktrackingStep_eq_one_of_armijoCond_one
    (shed_armijoCond_one_of_cond_of_smoothBound hf I d α β θ₀ t hK_glob hcond)

/-- Cleared-denominator unit step-size guarantee `shedStepSize ... t = 1` using `avgSmooth K`
(valid for all `0 ≤ avgLip L`, including `avgLip L = 0`). -/
theorem shedStepSize_eq_one_of_cond (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      avgLip L * (3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖) +
        avgSmooth K * ‖θt - θStar‖) ≤ 3 * avgKappa κ ^ 2 * (1 - 2 * α)) :
    shedStepSize hf I d α β θ₀ t = 1 :=
  shedStepSize_eq_one_of_cond_of_smoothBound hf I d α β θ₀ t
    hf.isLocalSmoothStronglyConvex.hessian_upper hcond

/-- Division-form unit step-size guarantee `shedStepSize ... t = 1` for any global smoothness
bound `K_glob` of `fedCost f` when `0 < avgLip L`. -/
theorem shedStepSize_eq_one_of_div_cond_of_smoothBound (α β : ℝ) {K_glob : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hL : 0 < avgLip L)
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖) +
        K_glob * ‖θt - θStar‖ ≤ (3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α)) :
    shedStepSize hf I d α β θ₀ t = 1 := by
  refine shedStepSize_eq_one_of_cond_of_smoothBound hf I d α β θ₀ t hK_glob ?_
  dsimp only at hcond ⊢; have hm := mul_le_mul_of_nonneg_left hcond hL.le
  linarith [show avgLip L * ((3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α)) =
    3 * avgKappa κ ^ 2 * (1 - 2 * α) by field_simp [hL.ne']]

/-- Division-form unit step-size guarantee `shedStepSize ... t = 1` using `avgSmooth K` and
`avgKappa κ` when `0 < avgLip L`. -/
theorem shedStepSize_eq_one_of_div_cond (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hL : 0 < avgLip L)
    (hcond : let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
      let θt := shedTrajectory hf I d α β θ₀ t
      3 * avgKappa κ * (shedDelayMaxError hf I d α β θ₀ t + ‖θt - θStar‖) +
        avgSmooth K * ‖θt - θStar‖ ≤ (3 * avgKappa κ ^ 2 / avgLip L) * (1 - 2 * α)) :
    shedStepSize hf I d α β θ₀ t = 1 :=
  shedStepSize_eq_one_of_div_cond_of_smoothBound hf I d α β θ₀ t
    hf.isLocalSmoothStronglyConvex.hessian_upper hL hcond

end ShedUnitStep

/-! ### Counterexample to Unaveraged Strong-Convexity Sum (`M = 30`, `n = 1`) -/

/-- Homogeneous 30-agent strongly convex smooth Hessian-Lipschitz family on `ℝ¹` with
$f^{(i)}(\theta) = \theta_0^2 - \cos(\theta_0) + 1$ (`κ_i = 1`, `K_i = 3`, `L_i = 1`). -/
noncomputable def sumKappaCounterexampleCost (_ : Fin 30) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  θ 0 ^ 2 - Real.cos (θ 0) + 1

private lemma coord0_fin1_eq_inner : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) =
    ⇑(innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
  funext fun θ ↦ by simp [EuclideanSpace.inner_single_left]
private lemma norm_fin1_eq_abs (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
  rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.real_norm_sq_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma cosQuad1D_contDiff :
    ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 ^ 2 - Real.cos (θ 0) + 1) := by
  have hc : ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 :=
    coord0_fin1_eq_inner ▸ (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).contDiff
  exact ((hc.pow 2).sub (Real.contDiff_cos.comp hc)).add contDiff_const
private lemma hasFDerivAt_coord0_fin1 (θ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) θ :=
  coord0_fin1_eq_inner ▸ (innerSL ℝ _).hasFDerivAt
private lemma hasGradientAt_cosQuad1D (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1)
      ((2 * θ 0 + Real.sin (θ 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) θ := by
  have h1d : HasDerivAt (fun x : ℝ ↦ x ^ 2 - Real.cos x + 1) (2 * θ 0 + Real.sin (θ 0)) (θ 0) :=
    ((((hasDerivAt_id (θ 0)).pow 2).sub (Real.hasDerivAt_cos (θ 0))).add_const 1).congr_deriv
      (by dsimp; ring)
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1)
      ((2 * θ 0 + Real.sin (θ 0)) • innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) θ := by
    simpa only [Function.comp_def] using h1d.comp_hasFDerivAt θ (hasFDerivAt_coord0_fin1 θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hcomp.congr_fderiv (by ext v; simp [toDual_apply_apply])
private lemma hessianMat_cosQuad1D (θ : EuclideanSpace ℝ (Fin 1)) :
    hessianMat (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1) θ =
      (2 + Real.cos (θ 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hgrad_fun : gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1) =
      fun w ↦ (2 * w 0 + Real.sin (w 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    funext fun w ↦ (hasGradientAt_cosQuad1D w).gradient
  have h1d : HasDerivAt (fun x : ℝ ↦ 2 * x + Real.sin x) (2 + Real.cos (θ 0)) (θ 0) :=
    (((hasDerivAt_id (θ 0)).const_mul 2).add (Real.hasDerivAt_sin (θ 0))).congr_deriv (by simp)
  have hscalar : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 2 * w 0 + Real.sin (w 0))
      ((2 + Real.cos (θ 0)) • innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) θ := by
    simpa only [Function.comp_def] using h1d.comp_hasFDerivAt θ (hasFDerivAt_coord0_fin1 θ)
  have hop : TauCeti.hessianOperator
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1) θ =
      ((2 + Real.cos (θ 0)) • innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    rw [← TauCeti.fderiv_gradient, hgrad_fun]; exact (hscalar.smul_const _).fderiv
  ext i j; rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left, hop]
  fin_cases i; fin_cases j; simp [EuclideanSpace.inner_single_right]

/-- `sumKappaCounterexampleCost` satisfies `IsFedSmoothStronglyConvex` (`κ = 1, K = 3, L = 1`). -/
theorem sumKappaCounterexampleCost_isFedSmoothStronglyConvex :
    IsFedSmoothStronglyConvex sumKappaCounterexampleCost
      (fun _ ↦ 1) (fun _ ↦ 3) (fun _ ↦ 1) := fun _ ↦ by
  change IsLocalSmoothStronglyConvex (fun θ ↦ θ 0 ^ 2 - Real.cos (θ 0) + 1) 1 3 1
  refine ⟨cosQuad1D_contDiff, one_pos, zero_le_one, fun θ ↦ ?_, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · rw [hessianMat_cosQuad1D, Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith [Real.neg_one_le_cos (θ 0)])
  · rw [hessianMat_cosQuad1D, Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith [Real.cos_le_one (θ 0)])
  · rw [hessianMat_cosQuad1D, hessianMat_cosQuad1D, ← sub_smul, norm_smul, Real.norm_eq_abs,
      one_mul]
    have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 :=
      l2_opNorm_le_of_isSymm_abs_quad Matrix.isSymm_one zero_le_one fun v ↦ by
        rw [Matrix.one_mulVec, dotProduct_self_ofLp, abs_of_nonneg (sq_nonneg ‖v‖), one_mul]
    rw [show 2 + Real.cos (θ 0) - (2 + Real.cos (θ' 0)) =
      Real.cos (θ 0) - Real.cos (θ' 0) by ring]
    exact ((mul_le_mul_of_nonneg_left hone (abs_nonneg _)).trans
      (by simpa only [mul_one] using Real.abs_cos_sub_cos_le (θ 0) (θ' 0))).trans_eq
        (by rw [norm_fin1_eq_abs]; rfl)

/-- Counterexample showing that replacing `avgKappa κ = 1` by the unaveraged sum `∑ i, 1 = 30`
invalidates unit step-size acceptance: at `θ₀ = ![π]` with `α = 1/4`, `β = 1/2`, `I = {0}`, and
`d = 0`, the unaveraged threshold inequality holds while `armijoCond` fails at `η = 1` and
`shedStepSize ... 0 < 1`. -/
theorem shedStepSize_sumKappa_counterexample :
    let hf := sumKappaCounterexampleCost_isFedSmoothStronglyConvex
    let I : Set ℕ := {0}; let d : ℕ → Fin 30 → ℕ := fun _ _ ↦ 0
    let α : ℝ := 1 / 4; let β : ℝ := 1 / 2
    let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
    let θStar := minimizerOfStrongConvex (fedCost sumKappaCounterexampleCost)
      hf.isLocalSmoothStronglyConvex; let κSum : ℝ := ∑ _ : Fin 30, (1 : ℝ)
    0 < α ∧ α < 1 / 2 ∧ 0 < β ∧ β < 1 ∧
      3 * κSum * (shedDelayMaxError hf I d α β θ₀ 0 + ‖θ₀ - θStar‖) + 3 * ‖θ₀ - θStar‖ ≤
        (3 * κSum ^ 2 / 1) * (1 - 2 * α) ∧
      ¬ armijoCond (fedCost sumKappaCounterexampleCost) θ₀
        (WithLp.toLp 2 ((shedHessianApprox hf I d α β θ₀ 0)⁻¹ *ᵥ
          (gradient (fedCost sumKappaCounterexampleCost) θ₀).ofLp))
        (gradient (fedCost sumKappaCounterexampleCost) θ₀) α 1 ∧
      shedStepSize hf I d α β θ₀ 0 < 1 := by
  intro hf I d α β θ₀ θStar κSum
  have hθ₀0 : θ₀ 0 = Real.pi := rfl
  have hfed_eq : fedCost sumKappaCounterexampleCost =
      fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1 := by
    ext w; simp only [fedCost_def, sumKappaCounterexampleCost, Finset.sum_const, Finset.card_fin]
    norm_num; ring
  have hgrad_zero : gradient (fedCost sumKappaCounterexampleCost) 0 = 0 := by
    rw [hfed_eq, (hasGradientAt_cosQuad1D 0).gradient]; simp
  have hθStar : θStar = 0 :=
    (eq_minimizerOfStrongConvex_of_gradient_eq_zero
      hf.isLocalSmoothStronglyConvex hgrad_zero).symm
  have hnorm_θ₀ : ‖θ₀ - θStar‖ = Real.pi := by
    rw [hθStar, sub_zero, norm_fin1_eq_abs]; simp [θ₀, abs_of_pos Real.pi_pos]
  have hM0 : shedDelayMaxError hf I d α β θ₀ 0 = Real.pi := by
    rw [shedDelayMaxError_def, lastRenewal_zero, shedTrajectory_zero, max_self, hnorm_θ₀]
  have hκSum : κSum = 30 := by dsimp [κSum]; norm_num
  have hcond_sum :
      3 * κSum * (shedDelayMaxError hf I d α β θ₀ 0 + ‖θ₀ - θStar‖) + 3 * ‖θ₀ - θStar‖ ≤
        (3 * κSum ^ 2 / 1) * (1 - 2 * α) := by
    rw [hκSum, hM0, hnorm_θ₀]; dsimp [α]; linarith [Real.pi_lt_four]
  have hH_loc : ∀ i : Fin 30, hessianMat (sumKappaCounterexampleCost i) θ₀ =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ by
    change hessianMat (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 ^ 2 - Real.cos (w 0) + 1) θ₀ = 1
    rw [hessianMat_cosQuad1D, hθ₀0, Real.cos_pi]; norm_num
  have hloc_approx : ∀ i : Fin 30,
      cvxLocalApprox (hessianMat (sumKappaCounterexampleCost i) θ₀)
        ((hf i).posDef_hessianMat θ₀) 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun i ↦ by
    have hlo : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ cvxLocalApprox
        (hessianMat (sumKappaCounterexampleCost i) θ₀) ((hf i).posDef_hessianMat θ₀) 0 := by
      simpa only [hH_loc i] using le_cvxLocalApprox
        (hessianMat (sumKappaCounterexampleCost i) θ₀) ((hf i).posDef_hessianMat θ₀) 0
    have h1 : hessianMat (sumKappaCounterexampleCost i) θ₀ ≤
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [hH_loc i, one_smul]
    have hhi := cvxLocalApprox_le_smul
      (hessianMat (sumKappaCounterexampleCost i) θ₀) ((hf i).posDef_hessianMat θ₀) 0 h1
    rw [one_smul] at hhi; exact le_antisymm hhi hlo
  have hshedH : shedHessianApprox hf I d α β θ₀ 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [shedHessianApprox_def, cvxGlobalApprox_def, lastRenewal_zero, shedTrajectory_zero,
      shedEEPCount_zero]; dsimp [d]; simp_rw [hloc_approx]; exact fedAvgMatrix_const _
  have hgrad_θ₀ : gradient (fedCost sumKappaCounterexampleCost) θ₀ =
      WithLp.toLp 2 ![2 * Real.pi] := by
    rw [hfed_eq, (hasGradientAt_cosQuad1D θ₀).gradient]
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; simp [hθ₀0, Real.sin_pi]
  let p₀ : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 ((shedHessianApprox hf I d α β θ₀ 0)⁻¹ *ᵥ
      (gradient (fedCost sumKappaCounterexampleCost) θ₀).ofLp)
  have hp₀ : p₀ = WithLp.toLp 2 ![2 * Real.pi] := by
    dsimp [p₀]; rw [hshedH, inv_one, Matrix.one_mulVec, hgrad_θ₀]
  have hnot_arm : ¬ armijoCond (fedCost sumKappaCounterexampleCost) θ₀ p₀
      (gradient (fedCost sumKappaCounterexampleCost) θ₀) α 1 := by
    rw [armijoCond_iff, hp₀, hgrad_θ₀, one_smul]
    have hsub : θ₀ - WithLp.toLp 2 ![2 * Real.pi] = WithLp.toLp 2 ![-Real.pi] := by
      apply WithLp.ofLp_injective 2; ext j; fin_cases j; simp [θ₀]; ring
    have hinner : ⟪(WithLp.toLp 2 ![2 * Real.pi] : EuclideanSpace ℝ (Fin 1)),
        WithLp.toLp 2 ![2 * Real.pi]⟫_ℝ = 4 * Real.pi ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; simp; ring
    rw [hsub, hinner, hfed_eq]; simp only [α, Matrix.cons_val_zero, hθ₀0, Real.cos_neg]
    intro hle; linarith [sq_pos_of_pos Real.pi_pos]
  have hex : ∃ k : ℕ, armijoCond (fedCost sumKappaCounterexampleCost) θ₀ p₀
      (gradient (fedCost sumKappaCounterexampleCost) θ₀) α (β ^ k) := by
    dsimp [p₀]; simpa only [shedTrajectory_zero] using
      exists_pow_armijoCond_of_posDef (shedHessianApprox_posDef hf I d α β θ₀ 0)
        (hf.isLocalSmoothStronglyConvex.contDiff.differentiable (by norm_num) θ₀)
        (by norm_num : α < 1) (by norm_num : 0 < β) (by norm_num : β < 1)
  have hne_one : shedStepSize hf I d α β θ₀ 0 ≠ 1 := fun heq ↦ by
    rw [shedStepSize_def, shedTrajectory_zero] at heq
    exact hnot_arm ((armijoBacktrackingStep_eq_one_iff (by norm_num : 0 < β)
      (by norm_num : β < 1) hex).mp heq)
  have hlt_one : shedStepSize hf I d α β θ₀ 0 < 1 :=
    lt_of_le_of_ne (shedStepSize_le_one hf I d (by norm_num) (by norm_num) θ₀ 0) hne_one
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcond_sum, hnot_arm, hlt_one⟩

end UnitStepAcceptance

end Papers.arxiv_2202_05800
