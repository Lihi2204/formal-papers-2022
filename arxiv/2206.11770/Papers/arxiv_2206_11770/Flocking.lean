module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "Asymptotic flocking for
   the Cucker-Smale model with time variable time delays", arXiv:2206.11770,
   https://arxiv.org/abs/2206.11770, DOI: https://doi.org/10.1007/s10440-023-00625-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11770.Counterexample
public import Papers.arxiv_2206_11770.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Cucker–Smale Flocking Model: Lyapunov Argument and Unconditional Flocking

This module formalizes Section 3 and the main unconditional flocking theorem (Theorem 1.1) of
Elisa Continelli, *Asymptotic flocking for the Cucker-Smale model with time variable time delays*
(`arXiv:2206.11770`).

## Main declarations

* **Piecewise velocity envelope and Lyapunov functional**: `lyapunovVelDiam`,
  `lyapunovVelDiam_def`, `lyapunovVelDiam_eq_of_le_two_mul`, `lyapunovVelDiam_grid`,
  `lyapunovVelDiam_eq_on_Icc`, `lyapunovVelDiam_grid_succ`, `lyapunovVelDiam_pos`,
  `lyapunovVelDiam_nonneg`, `continuousOn_lyapunovVelDiam`, `antitoneOn_lyapunovVelDiam`,
  `lyapunovFunctional`, `lyapunovFunctional_def`.
* **Stepwise domination and Lyapunov dissipation**:
  `one_sub_exp_mul_integral_flockingPhi_le_div`, `velStepDiameter_le_lyapunovVelDiam`,
  `runningSpaceDiamMax_sub_le_integral_velocityDiameter`, `lyapunovFunctional_le_two_mul`.
* **Explicit decay rate and unconditional flocking**: `flockingDecayRate`,
  `flockingDecayRate_def`, `flockingDecayRate_pos`, `lyapunovVelDiam_grid_le_exp`,
  `unconditionalFlocking_explicit`, `unconditionalFlocking`, `unconditionalFlocking_of_antitone`,
  `unconditionalFlocking_posDelay_witness`.

## Source correspondence

* `main.tex`, Section 1 & Section 3:
  * `\label{uf}`, `\label{infint}`, `\label{posbound}`, `\label{vel}`:
    `unconditionalFlocking_explicit`, `unconditionalFlocking`, `unconditionalFlocking_of_antitone`.
  * `\label{int}`: `one_sub_exp_mul_integral_flockingPhi_le_div`.
  * `\label{boundIn}`: `velStepDiameter_le_lyapunovVelDiam`.
  * `\label{max}`: `runningSpaceDiamMax_sub_le_integral_velocityDiameter`.
  * `\label{negder}`, `\label{2tau1}`, `\label{lim}`, `\label{lim2}`, `\label{firstcond}`:
    `lyapunovFunctional`, `lyapunovFunctional_le_two_mul`.
  * `\label{phi*}`, `\label{C}`, `\label{seccond}`: `flockingDecayRate`, `flockingDecayRate_pos`,
    `lyapunovVelDiam_grid_le_exp`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2206_11770

/-! ### 1. Piecewise Velocity Envelope $\mathcal{D}(t)$ -/

section LyapunovVelDiam

/-- Piecewise continuous velocity diameter majorant $\mathcal{D} : [-\bar{\tau}, \infty) \to
[0, \infty)$ equal to $D_0$ on $[-\bar{\tau}, 2\bar{\tau}]$ and satisfying
$\mathcal{D}(t) =
\mathcal{D}(n\bar{\tau})(1 - e^{-K\bar{\tau}}\int_{n\bar{\tau}}^t \phi(s)\,ds)^{1/3}$
on $[n\bar{\tau}, (n+1)\bar{\tau}]$ for $n \ge 2$. -/
noncomputable def lyapunovVelDiam {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if t ≤ 2 * τBar then velStepDiameter τBar v 0
  else
    let n := ⌊t / τBar⌋₊
    velStepDiameter τBar v 0 *
      (∏ k ∈ Finset.Ico 2 n,
        (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar),
            flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3)) *
      (1 - Real.exp (-influenceSupNorm ψ * τBar) *
        ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3)

/-- Definitional expansion of `lyapunovVelDiam`. -/
theorem lyapunovVelDiam_def {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lyapunovVelDiam ψ τBar x v t =
      if t ≤ 2 * τBar then velStepDiameter τBar v 0
      else
        let n := ⌊t / τBar⌋₊
        velStepDiameter τBar v 0 *
          (∏ k ∈ Finset.Ico 2 n,
            (1 - Real.exp (-influenceSupNorm ψ * τBar) *
              ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar),
                flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3)) *
          (1 - Real.exp (-influenceSupNorm ψ * τBar) *
            ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) := by
  unfold lyapunovVelDiam; rfl

/-- On $[-\bar{\tau}, 2\bar{\tau}]$ (and whenever $t \le 2\bar{\tau}$), $\mathcal{D}(t) = D_0$. -/
theorem lyapunovVelDiam_eq_of_le_two_mul {N d : ℕ} (ψ : ℝ → ℝ) {τBar t : ℝ}
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (ht : t ≤ 2 * τBar) :
    lyapunovVelDiam ψ τBar x v t = velStepDiameter τBar v 0 := by
  simp [lyapunovVelDiam_def, ht]

/-- Grid-point evaluation $\mathcal{D}(n\bar{\tau})$ for $n \ge 2$ when $0 < \bar{\tau}$. -/
theorem lyapunovVelDiam_grid {N d : ℕ} (ψ : ℝ → ℝ) {τBar : ℝ} (hτBar : 0 < τBar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 2 ≤ n) :
    lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) =
      velStepDiameter τBar v 0 *
        ∏ k ∈ Finset.Ico 2 n,
          (1 - Real.exp (-influenceSupNorm ψ * τBar) *
            ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar),
              flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [lyapunovVelDiam_eq_of_le_two_mul]
  · have hnot : ¬ ((n : ℝ) * τBar ≤ 2 * τBar) := by
      have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hgt
      nlinarith
    have hfl : ⌊((n : ℝ) * τBar) / τBar⌋₊ = n := by
      rw [mul_div_cancel_right₀ _ hτBar.ne', Nat.floor_natCast]
    simp only [lyapunovVelDiam_def, hnot, ↓reduceIte, hfl, intervalIntegral.integral_same,
      mul_zero, sub_zero, Real.one_rpow, mul_one]

/-- Interval formula
$\mathcal{D}(t) =
\mathcal{D}(n\bar{\tau})(1 - e^{-K\bar{\tau}}\int_{n\bar{\tau}}^t \phi(s)\,ds)^{1/3}$
on $[n\bar{\tau}, (n + 1)\bar{\tau}]$ for every $n \ge 2$. -/
theorem lyapunovVelDiam_eq_on_Icc {N d : ℕ} (ψ : ℝ → ℝ) {τBar : ℝ} (hτBar : 0 < τBar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) :
    lyapunovVelDiam ψ τBar x v t =
      lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) *
        (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) := by
  rw [lyapunovVelDiam_grid ψ hτBar x v hn]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [← lyapunovVelDiam_grid ψ hτBar x v hn,
      lyapunovVelDiam_grid ψ hτBar x v (by omega : 2 ≤ n + 1), Finset.prod_Ico_succ_top hn,
      ← mul_assoc, ← lyapunovVelDiam_grid ψ hτBar x v hn]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [intervalIntegral.integral_same, mul_zero, sub_zero, Real.one_rpow, mul_one,
        ← lyapunovVelDiam_grid ψ hτBar x v hn]
    · have hnot : ¬ t ≤ 2 * τBar := by nlinarith
      have hdiv_lo : (n : ℝ) ≤ t / τBar := (le_div_iff₀ hτBar).mpr ht.1
      have hdiv_hi : t / τBar < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hτBar).mpr hlt
      have hfl : ⌊t / τBar⌋₊ = n := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hdiv_lo)]
        simpa [Nat.cast_add, Nat.cast_one] using And.intro hdiv_lo hdiv_hi
      simp only [lyapunovVelDiam_def, hnot, ↓reduceIte, hfl]

/-- Grid step identity
$\mathcal{D}((n + 1)\bar{\tau}) =
\mathcal{D}(n\bar{\tau})(1 - e^{-K\bar{\tau}}\int_{n\bar{\tau}}^{(n+1)\bar{\tau}}
\phi(s)\,ds)^{1/3}$ for $n \ge 2$. -/
theorem lyapunovVelDiam_grid_succ {N d : ℕ} (ψ : ℝ → ℝ) {τBar : ℝ} (hτBar : 0 < τBar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 2 ≤ n) :
    lyapunovVelDiam ψ τBar x v (((n + 1 : ℕ) : ℝ) * τBar) =
      lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) *
        (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((n : ℝ) * τBar)..(((n + 1 : ℕ) : ℝ) * τBar),
            flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) :=
  lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn ⟨by push_cast; linarith, le_rfl⟩

private lemma step_integral_bounds {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) :
    0 ≤ Real.exp (-influenceSupNorm ψ * τBar) *
        ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s ∧
      Real.exp (-influenceSupNorm ψ * τBar) *
        ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s ≤
        Real.exp (-3 * influenceSupNorm ψ * τBar) ∧
      Real.exp (-3 * influenceSupNorm ψ * τBar) < 1 := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hn0 : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar.le
  have hcont : ContinuousOn (flockingPhi ψ τBar x v) (Set.Icc ((n : ℝ) * τBar) t) :=
    (continuousOn_flockingPhi hτBar.le hψ_cont hx v).mono fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1]
  have hint_nonneg : 0 ≤ ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      (flockingPhi_pos hτBar hψ_cont hψ_pos x v s).le
  have hint_le : ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s ≤
      Real.exp (-2 * K * τBar) := by
    calc
      ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s
          ≤ ∫ _s in ((n : ℝ) * τBar)..t, Real.exp (-2 * K * τBar) / τBar :=
        intervalIntegral.integral_mono_on ht.1 (hcont.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun s _ ↦ flockingPhi_le_exp_div ψ τBar x v s
      _ = (t - (n : ℝ) * τBar) * (Real.exp (-2 * K * τBar) / τBar) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ τBar * (Real.exp (-2 * K * τBar) / τBar) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.exp_pos _).le hτBar.le)
        have hup : t ≤ (n : ℝ) * τBar + τBar := by
          simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht.2
        linarith
      _ = Real.exp (-2 * K * τBar) := mul_div_cancel₀ _ hτBar.ne'
  refine ⟨mul_nonneg (Real.exp_pos _).le hint_nonneg, ?_, ?_⟩
  · calc
      Real.exp (-K * τBar) * ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s
          ≤ Real.exp (-K * τBar) * Real.exp (-2 * K * τBar) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = Real.exp (-3 * K * τBar) := by
        rw [← Real.exp_add]; congr 1; ring
  · rw [Real.exp_lt_one_iff]
    nlinarith

private lemma step_rpow_bounds {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) :
    0 < (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) ∧
      (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx n ht
  refine ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)⟩

/-- Positivity $0 < \mathcal{D}(t)$ on $[-\bar{\tau}, \infty)$ whenever $0 < D_0$. -/
theorem lyapunovVelDiam_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (hD0 : 0 < velStepDiameter τBar v 0) (t : ℝ) :
    0 < lyapunovVelDiam ψ τBar x v t := by
  by_cases ht : t ≤ 2 * τBar
  · rwa [lyapunovVelDiam_eq_of_le_two_mul ψ x v ht]
  · have hpos_t : 0 < t := by linarith
    set n := ⌊t / τBar⌋₊
    have hdiv_nonneg : 0 ≤ t / τBar := div_nonneg hpos_t.le hτBar.le
    have hmem : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar) := by
      refine ⟨(le_div_iff₀ hτBar).mp (Nat.floor_le hdiv_nonneg), ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using
        ((div_lt_iff₀ hτBar).mp (Nat.lt_floor_add_one (t / τBar))).le
    simp only [lyapunovVelDiam_def, ht, ↓reduceIte]
    refine mul_pos (mul_pos hD0 (Finset.prod_pos fun k _ ↦ ?_))
      (step_rpow_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx n hmem).1
    exact (step_rpow_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx k ⟨by push_cast; linarith, le_rfl⟩).1

/-- Nonnegativity $0 \le \mathcal{D}(t)$ on $\mathbb{R}$. -/
theorem lyapunovVelDiam_nonneg {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) (t : ℝ) :
    0 ≤ lyapunovVelDiam ψ τBar x v t := by
  rcases eq_or_lt_of_le (velStepDiameter_nonneg τBar v 0) with h0 | hpos
  · by_cases ht : t ≤ 2 * τBar
    · rw [lyapunovVelDiam_eq_of_le_two_mul ψ x v ht, ← h0]
    · simp only [lyapunovVelDiam_def, ht, ↓reduceIte, ← h0, zero_mul, le_refl]
  · exact (lyapunovVelDiam_pos hτBar hψ_cont hψ_pos hψ_bdd hx hpos t).le

/-- Continuity of $t \mapsto \mathcal{D}(t)$ on $[-\bar{\tau}, \infty)$. -/
theorem continuousOn_lyapunovVelDiam {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    ContinuousOn (lyapunovVelDiam ψ τBar x v) (Set.Ici (-τBar)) := by
  have hstep_cont : ∀ n : ℕ, 2 ≤ n →
      ContinuousOn (lyapunovVelDiam ψ τBar x v)
        (Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) := by
    intro n hn
    let I := Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)
    have hcongr : Set.EqOn (lyapunovVelDiam ψ τBar x v)
        (fun t ↦ lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) *
          (1 - Real.exp (-influenceSupNorm ψ * τBar) *
            ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3)) I :=
      fun t ht ↦ lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn ht
    refine ContinuousOn.congr ?_ hcongr
    have hφ_cont : ContinuousOn (flockingPhi ψ τBar x v) I :=
      (continuousOn_flockingPhi hτBar.le hψ_cont hx v).mono fun s hs ↦ by
        simp only [Set.mem_Ici]
        have hn0 : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar.le
        linarith [hs.1]
    have hint_cont :
        ContinuousOn (fun t ↦ ∫ s in ((n : ℝ) * τBar)..t, flockingPhi ψ τBar x v s) I := by
      rw [Metric.continuousOn_iff]
      set M := Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar
      have hM_pos : 0 < M := div_pos (Real.exp_pos _) hτBar
      intro t₁ ht₁ ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun t₂ ht₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hint1 : IntervalIntegrable (flockingPhi ψ τBar x v) volume ((n : ℝ) * τBar) t₁ :=
        (hφ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).intervalIntegrable_of_Icc ht₁.1
      have hint2 : IntervalIntegrable (flockingPhi ψ τBar x v) volume ((n : ℝ) * τBar) t₂ :=
        (hφ_cont.mono (Set.Icc_subset_Icc_right ht₂.2)).intervalIntegrable_of_Icc ht₂.1
      have hsub_eq : (∫ s in ((n : ℝ) * τBar)..t₂, flockingPhi ψ τBar x v s) -
          (∫ s in ((n : ℝ) * τBar)..t₁, flockingPhi ψ τBar x v s) =
          ∫ s in t₁..t₂, flockingPhi ψ τBar x v s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1
          ((hφ_cont.mono (Set.uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable),
          add_sub_cancel_left]
      rw [hsub_eq]
      have hnorm : ‖∫ s in t₁..t₂, flockingPhi ψ τBar x v s‖ ≤ M * |t₂ - t₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (flockingPhi_pos hτBar hψ_cont hψ_pos x v s)]
          exact flockingPhi_le_exp_div ψ τBar x v s
      rw [Real.norm_eq_abs] at hnorm
      have hmul : M * |t₂ - t₁| < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
      rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
      exact hnorm.trans_lt hmul
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl ?_)
    · exact continuousOn_const.sub (continuousOn_const.mul hint_cont)
    · obtain ⟨_, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx n ht
      linarith
  have hIcc : ∀ m : ℕ, 2 ≤ m →
      ContinuousOn (lyapunovVelDiam ψ τBar x v) (Set.Icc (-τBar) ((m : ℝ) * τBar)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine (continuousOn_const (c := velStepDiameter τBar v 0)).congr fun t ht ↦ ?_
      exact lyapunovVelDiam_eq_of_le_two_mul ψ x v (by simpa using ht.2)
    | succ k hk ih =>
      have hunion : Set.Icc (-τBar) (((k + 1 : ℕ) : ℝ) * τBar) =
          Set.Icc (-τBar) ((k : ℝ) * τBar) ∪
            Set.Icc ((k : ℝ) * τBar) (((k + 1 : ℕ) : ℝ) * τBar) := by
        ext t
        simp only [Set.mem_Icc, Set.mem_union]
        have hk0 : 0 ≤ (k : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg k) hτBar.le
        have hkk1 : (k : ℝ) * τBar ≤ ((k + 1 : ℕ) : ℝ) * τBar := by push_cast; linarith
        exact ⟨fun h ↦ (le_total t ((k : ℝ) * τBar)).imp (fun hle ↦ ⟨h.1, hle⟩)
          (fun hge ↦ ⟨hge, h.2⟩),
          by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith⟩
      rw [hunion]
      exact ih.union_of_isClosed (hstep_cont k hk) isClosed_Icc isClosed_Icc
  intro t ht
  set m := max 2 (⌊t / τBar⌋₊ + 1)
  have hm2 : 2 ≤ m := le_max_left 2 _
  have ht_lt : t < ((m : ℝ) * τBar) := by
    have hfl : t / τBar < ((⌊t / τBar⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / τBar)
    have hle : ((⌊t / τBar⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_lt_iff₀ hτBar).mp (hfl.trans_le hle)
  have hmem : Set.Icc (-τBar) ((m : ℝ) * τBar) ∈ 𝓝[Set.Ici (-τBar)] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio ((m : ℝ) * τBar), isOpen_Iio, ht_lt,
      fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  exact (hIcc m hm2 t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hmem

/-- Antitonicity of $t \mapsto \mathcal{D}(t)$ on $[-\bar{\tau}, \infty)$. -/
theorem antitoneOn_lyapunovVelDiam {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    AntitoneOn (lyapunovVelDiam ψ τBar x v) (Set.Ici (-τBar)) := by
  have hstep_anti : ∀ n : ℕ, 2 ≤ n →
      AntitoneOn (lyapunovVelDiam ψ τBar x v)
        (Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) := by
    intro n hn t₁ ht₁ t₂ ht₂ hle
    rw [lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn ht₁,
      lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn ht₂]
    refine mul_le_mul_of_nonneg_left ?_
      (lyapunovVelDiam_nonneg hτBar hψ_cont hψ_pos hψ_bdd hx ((n : ℝ) * τBar))
    have hcont : ContinuousOn (flockingPhi ψ τBar x v) (Set.Icc ((n : ℝ) * τBar) t₂) :=
      (continuousOn_flockingPhi hτBar.le hψ_cont hx v).mono fun s hs ↦ by
        simp only [Set.mem_Ici]
        have hn0 : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar.le
        linarith [hs.1]
    have hint_le : ∫ s in ((n : ℝ) * τBar)..t₁, flockingPhi ψ τBar x v s ≤
        ∫ s in ((n : ℝ) * τBar)..t₂, flockingPhi ψ τBar x v s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Set.Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc ht₁.1)
        ((hcont.mono (Set.Icc_subset_Icc_left ht₁.1)).intervalIntegrable_of_Icc hle)]
      have hnonneg : 0 ≤ ∫ s in t₁..t₂, flockingPhi ψ τBar x v s :=
        intervalIntegral.integral_nonneg hle fun s _ ↦
          (flockingPhi_pos hτBar hψ_cont hψ_pos x v s).le
      linarith
    obtain ⟨_, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx n ht₂
    refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-influenceSupNorm ψ * τBar)).le
    linarith
  have hIcc : ∀ m : ℕ, 2 ≤ m →
      AntitoneOn (lyapunovVelDiam ψ τBar x v) (Set.Icc (-τBar) ((m : ℝ) * τBar)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro t₁ ht₁ t₂ ht₂ _
      have ht₁' : t₁ ≤ 2 * τBar := by
        have h := ht₁.2; norm_num at h; exact h
      have ht₂' : t₂ ≤ 2 * τBar := by
        have h := ht₂.2; norm_num at h; exact h
      rw [lyapunovVelDiam_eq_of_le_two_mul ψ x v ht₁',
        lyapunovVelDiam_eq_of_le_two_mul ψ x v ht₂']
    | succ k hk ih =>
      intro t₁ ht₁ t₂ ht₂ hle
      have hk0 : 0 ≤ (k : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg k) hτBar.le
      rcases le_or_gt t₂ ((k : ℝ) * τBar) with h2 | h2
      · exact ih ⟨ht₁.1, hle.trans h2⟩ ⟨ht₂.1, h2⟩ hle
      · rcases le_or_gt ((k : ℝ) * τBar) t₁ with h1 | h1
        · exact hstep_anti k hk ⟨h1, ht₁.2⟩ ⟨h2.le, ht₂.2⟩ hle
        · exact (hstep_anti k hk ⟨le_rfl, by push_cast; linarith⟩ ⟨h2.le, ht₂.2⟩ h2.le).trans
            (ih ⟨ht₁.1, h1.le⟩ ⟨by linarith, le_rfl⟩ h1.le)
  intro t₁ ht₁ t₂ ht₂ hle
  set m := max 2 (⌊t₂ / τBar⌋₊ + 1)
  have hm2 : 2 ≤ m := le_max_left 2 _
  have ht₂_le : t₂ ≤ (m : ℝ) * τBar := by
    have hfl : t₂ / τBar ≤ ((⌊t₂ / τBar⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one (t₂ / τBar)).le
    have hle_m : ((⌊t₂ / τBar⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_le_iff₀ hτBar).mp (hfl.trans hle_m)
  exact hIcc m hm2 ⟨ht₁, hle.trans ht₂_le⟩ ⟨ht₂, ht₂_le⟩ hle

end LyapunovVelDiam

/-! ### 2. Three-Step Ratio Bound and Stepwise Envelope Domination -/

section StepwiseDomination

private lemma integral_flockingPhi_shift_le {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    {m k : ℕ} (hmk : m ≤ k) :
    ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s ≤
      ∫ s in ((m : ℝ) * τBar)..(((m + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s := by
  set δ := ((k - m : ℕ) : ℝ) * τBar
  have hδ : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) hτBar.le
  have hshift_a : (m : ℝ) * τBar + δ = (k : ℝ) * τBar := by
    dsimp only [δ]; rw [Nat.cast_sub hmk]; ring
  have hshift_b : ((m + 1 : ℕ) : ℝ) * τBar + δ = ((k + 1 : ℕ) : ℝ) * τBar := by
    dsimp only [δ]; rw [Nat.cast_sub hmk]; push_cast; ring
  have hcomp := intervalIntegral.integral_comp_add_right (flockingPhi ψ τBar x v) δ
    (a := (m : ℝ) * τBar) (b := ((m + 1 : ℕ) : ℝ) * τBar)
  rw [hshift_a, hshift_b] at hcomp
  rw [← hcomp]
  have hm0 : 0 ≤ (m : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg m) hτBar.le
  have hcont : ContinuousOn (flockingPhi ψ τBar x v) (Set.Ici (-τBar)) :=
    continuousOn_flockingPhi hτBar.le hψ_cont hx v
  have hanti : AntitoneOn (flockingPhi ψ τBar x v) (Set.Ici (-τBar)) :=
    antitoneOn_flockingPhi hτBar.le hψ_cont hx v
  refine intervalIntegral.integral_mono_on (by push_cast; linarith)
    ((hcont.comp (continuous_id.add continuous_const).continuousOn
      fun s hs ↦ by
        simp only [Set.mem_Ici, Function.id_def, Pi.add_apply]
        linarith [hm0, hs.1]).intervalIntegrable_of_Icc (by push_cast; linarith))
    ((hcont.mono fun s hs ↦ by simp only [Set.mem_Ici]; linarith [hm0, hs.1])
      |>.intervalIntegrable_of_Icc (by push_cast; linarith))
    fun s hs ↦ hanti (by simp only [Set.mem_Ici]; linarith [hm0, hs.1])
      (by simp only [Set.mem_Ici]; linarith [hm0, hs.1]) (by linarith)

/-- Three-step ratio bound
$1 - e^{-K\bar{\tau}} \int_{n\bar{\tau} - 2\bar{\tau}}^{n\bar{\tau} - \bar{\tau}} \phi(s)\,ds
\le \frac{\mathcal{D}((n + 1)\bar{\tau})}{\mathcal{D}((n - 2)\bar{\tau})}$ for all $n \ge 2$ when
$0 < D_0$. -/
theorem one_sub_exp_mul_integral_flockingPhi_le_div {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    (hτBar : 0 < τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (hD0 : 0 < velStepDiameter τBar v 0) {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.exp (-influenceSupNorm ψ * τBar) *
        ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar),
          flockingPhi ψ τBar x v s ≤
      lyapunovVelDiam ψ τBar x v (((n + 1 : ℕ) : ℝ) * τBar) /
        lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar) := by
  set K := influenceSupNorm ψ
  let I : ℕ → ℝ := fun k ↦
    1 - Real.exp (-K * τBar) *
      ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s
  have hI_mem : ∀ k : ℕ, 0 < I k ∧ I k ≤ 1 := fun k ↦ by
    obtain ⟨h0, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx k
      ⟨by push_cast; linarith, le_rfl⟩
    dsimp only [I]
    exact ⟨by linarith, by linarith⟩
  have hcast_a : ((n - 2 : ℕ) : ℝ) * τBar = (n : ℝ) * τBar - 2 * τBar := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hcast_b : (((n - 2 + 1 : ℕ)) : ℝ) * τBar = (n : ℝ) * τBar - τBar := by
    rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hIn2_eq : 1 - Real.exp (-K * τBar) *
      ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar),
        flockingPhi ψ τBar x v s = I (n - 2) := by
    dsimp only [I]; rw [hcast_a, hcast_b]
  have hIn2_pos : 0 < I (n - 2) := (hI_mem (n - 2)).1
  have hmono : ∀ k : ℕ, n - 2 ≤ k → I (n - 2) ≤ I k := fun k hk ↦ by
    dsimp only [I]
    have hint := @integral_flockingPhi_shift_le N d ψ τBar hτBar hψ_cont x v hx (n - 2) k hk
    have hmul := mul_le_mul_of_nonneg_left hint (Real.exp_pos (-K * τBar)).le
    linarith
  have hcube : I (n - 2) ≤
      (I (n - 2)) ^ ((1 : ℝ) / 3) * (I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3) := by
    have h1 : (I (n - 2)) ^ ((1 : ℝ) / 3) ≤ (I (n - 1)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hIn2_pos.le (hmono (n - 1) (by omega)) (by norm_num)
    have h2 : (I (n - 2)) ^ ((1 : ℝ) / 3) ≤ (I n) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hIn2_pos.le (hmono n (by omega)) (by norm_num)
    have hp0 : 0 ≤ (I (n - 2)) ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos hIn2_pos _).le
    have hp1 : 0 ≤ (I (n - 1)) ^ ((1 : ℝ) / 3) :=
      (Real.rpow_pos_of_pos (hI_mem (n - 1)).1 _).le
    calc
      I (n - 2) = (I (n - 2)) ^ ((1 : ℝ) / 3 + (1 : ℝ) / 3 + (1 : ℝ) / 3) := by norm_num
      _ = (I (n - 2)) ^ ((1 : ℝ) / 3) * (I (n - 2)) ^ ((1 : ℝ) / 3) *
            (I (n - 2)) ^ ((1 : ℝ) / 3) := by
        rw [Real.rpow_add hIn2_pos, Real.rpow_add hIn2_pos]
      _ ≤ (I (n - 2)) ^ ((1 : ℝ) / 3) * (I (n - 1)) ^ ((1 : ℝ) / 3) *
            (I n) ^ ((1 : ℝ) / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hp0) h2 hp0 (mul_nonneg hp0 hp1)
  have hle_quot : (I (n - 2)) ^ ((1 : ℝ) / 3) * (I (n - 1)) ^ ((1 : ℝ) / 3) *
      (I n) ^ ((1 : ℝ) / 3) ≤
      lyapunovVelDiam ψ τBar x v (((n + 1 : ℕ) : ℝ) * τBar) /
        lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar) := by
    have hden_pos : 0 < lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar) :=
      lyapunovVelDiam_pos hτBar hψ_cont hψ_pos hψ_bdd hx hD0 _
    rw [le_div_iff₀ hden_pos]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have h0_eq : lyapunovVelDiam ψ τBar x v (((2 - 2 : ℕ) : ℝ) * τBar) =
          lyapunovVelDiam ψ τBar x v ((2 : ℝ) * τBar) := by
        rw [lyapunovVelDiam_eq_of_le_two_mul ψ x v (by simp; linarith),
          lyapunovVelDiam_eq_of_le_two_mul ψ x v le_rfl]
      rw [h0_eq, lyapunovVelDiam_grid_succ ψ hτBar x v (by omega : 2 ≤ 2),
        lyapunovVelDiam_grid ψ hτBar x v (by omega : 2 ≤ 2), Finset.Ico_self, Finset.prod_empty,
        mul_one, lyapunovVelDiam_eq_of_le_two_mul ψ x v le_rfl]
      have hI01 : (I 0) ^ ((1 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (hI_mem 0).1.le (hI_mem 0).2 (by norm_num)
      have hI11 : (I 1) ^ ((1 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (hI_mem 1).1.le (hI_mem 1).2 (by norm_num)
      have hprod1 : (I 0) ^ ((1 : ℝ) / 3) * (I 1) ^ ((1 : ℝ) / 3) ≤ 1 := by
        calc
          (I 0) ^ ((1 : ℝ) / 3) * (I 1) ^ ((1 : ℝ) / 3) ≤ 1 * 1 :=
            mul_le_mul hI01 hI11 (Real.rpow_nonneg (hI_mem 1).1.le _) zero_le_one
          _ = 1 := one_mul 1
      have hnonneg : 0 ≤ (I 2) ^ ((1 : ℝ) / 3) * velStepDiameter τBar v 0 :=
        mul_nonneg (Real.rpow_nonneg (hI_mem 2).1.le _) hD0.le
      calc
        (I (2 - 2)) ^ ((1 : ℝ) / 3) * (I (2 - 1)) ^ ((1 : ℝ) / 3) * (I 2) ^ ((1 : ℝ) / 3) *
            velStepDiameter τBar v 0
            = ((I 0) ^ ((1 : ℝ) / 3) * (I 1) ^ ((1 : ℝ) / 3)) *
                ((I 2) ^ ((1 : ℝ) / 3) * velStepDiameter τBar v 0) := by ring
        _ ≤ 1 * ((I 2) ^ ((1 : ℝ) / 3) * velStepDiameter τBar v 0) :=
          mul_le_mul_of_nonneg_right hprod1 hnonneg
        _ = velStepDiameter τBar v 0 * (I 2) ^ ((1 : ℝ) / 3) := by ring
    · have hn3 : 3 ≤ n := hgt
      have h1 : lyapunovVelDiam ψ τBar x v (((n + 1 : ℕ) : ℝ) * τBar) =
          lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) * (I n) ^ ((1 : ℝ) / 3) :=
        lyapunovVelDiam_grid_succ ψ hτBar x v hn
      have h2 : lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) =
          lyapunovVelDiam ψ τBar x v (((n - 1 : ℕ) : ℝ) * τBar) * (I (n - 1)) ^ ((1 : ℝ) / 3) := by
        dsimp only [I, K]
        rw [show n = n - 1 + 1 by omega]
        exact lyapunovVelDiam_grid_succ ψ hτBar x v (by omega : 2 ≤ n - 1)
      have h3 :
          lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar) * (I (n - 2)) ^ ((1 : ℝ) / 3) ≤
            lyapunovVelDiam ψ τBar x v (((n - 1 : ℕ) : ℝ) * τBar) := by
        rcases eq_or_lt_of_le hn3 with rfl | hn4
        · have hD2 : lyapunovVelDiam ψ τBar x v (((3 - 1 : ℕ) : ℝ) * τBar) =
              velStepDiameter τBar v 0 :=
            lyapunovVelDiam_eq_of_le_two_mul ψ x v (by norm_num)
          have hD1 : lyapunovVelDiam ψ τBar x v (((3 - 2 : ℕ) : ℝ) * τBar) =
              velStepDiameter τBar v 0 :=
            lyapunovVelDiam_eq_of_le_two_mul ψ x v (by push_cast; linarith)
          rw [hD2, hD1]
          have hI11 : (I (3 - 2)) ^ ((1 : ℝ) / 3) ≤ 1 :=
            Real.rpow_le_one (hI_mem (3 - 2)).1.le (hI_mem (3 - 2)).2 (by norm_num)
          calc
            velStepDiameter τBar v 0 * (I (3 - 2)) ^ ((1 : ℝ) / 3)
                ≤ velStepDiameter τBar v 0 * 1 :=
              mul_le_mul_of_nonneg_left hI11 hD0.le
            _ = velStepDiameter τBar v 0 := mul_one _
        · dsimp only [I, K]
          rw [show n - 1 = n - 2 + 1 by omega]
          exact (lyapunovVelDiam_grid_succ ψ hτBar x v (by omega : 2 ≤ n - 2)).ge
      rw [h1, h2]
      have hprod_nonneg : 0 ≤ (I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3) :=
        mul_nonneg (Real.rpow_nonneg (hI_mem (n - 1)).1.le _)
          (Real.rpow_nonneg (hI_mem n).1.le _)
      calc
        (I (n - 2)) ^ ((1 : ℝ) / 3) * (I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3) *
            lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar)
            = (lyapunovVelDiam ψ τBar x v (((n - 2 : ℕ) : ℝ) * τBar) *
                (I (n - 2)) ^ ((1 : ℝ) / 3)) *
                ((I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ lyapunovVelDiam ψ τBar x v (((n - 1 : ℕ) : ℝ) * τBar) *
              ((I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right h3 hprod_nonneg
        _ = lyapunovVelDiam ψ τBar x v (((n - 1 : ℕ) : ℝ) * τBar) *
              (I (n - 1)) ^ ((1 : ℝ) / 3) * (I n) ^ ((1 : ℝ) / 3) := by ring
  rw [hIn2_eq]
  exact hcube.trans hle_quot

/-- Stepwise envelope domination $D_n \le \mathcal{D}(t)$ for all $n \in \mathbb{N}_0$ and all
$t \in [-\bar{\tau}, n\bar{\tau}]$. -/
theorem velStepDiameter_le_lyapunovVelDiam {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-τBar) ((n : ℝ) * τBar)) :
    velStepDiameter τBar v n ≤ lyapunovVelDiam ψ τBar x v t := by
  rcases eq_or_lt_of_le (velStepDiameter_nonneg τBar v 0) with hD0 | hD0
  · have hDn0 : velStepDiameter τBar v n ≤ 0 := by
      rw [hD0]
      exact velStepDiameter_antitone hN hτBar hτ hψ_pos hψ_bdd hSol (Nat.zero_le n)
    exact hDn0.trans
      (lyapunovVelDiam_nonneg hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos t)
  · induction n using Nat.strong_induction_on generalizing t with
    | ind n ih =>
      by_cases hn2 : n ≤ 2
      · have ht2 : t ≤ 2 * τBar := by
          have hn_le : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
          nlinarith [ht.2]
        rw [lyapunovVelDiam_eq_of_le_two_mul ψ x v ht2]
        exact velStepDiameter_antitone hN hτBar hτ hψ_pos hψ_bdd hSol (Nat.zero_le n)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm2 : 2 ≤ m := by omega
        rcases le_or_gt t ((m : ℝ) * τBar) with hle | hgt
        · exact (velStepDiameter_succ_le hN hτBar hτ hψ_pos hψ_bdd hSol m).trans
            (ih m (by omega) ⟨ht.1, hle⟩)
        · have h3step := velStepDiameter_succ_le_one_sub_exp_mul_integral_flockingPhi_mul
            hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol hm2
          have hratio := one_sub_exp_mul_integral_flockingPhi_le_div
            hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos hD0 hm2
          have hm2_mem : ((m - 2 : ℕ) : ℝ) * τBar ∈
              Set.Icc (-τBar) (((m - 2 : ℕ) : ℝ) * τBar) :=
            ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (m - 2)], le_rfl⟩
          have hDm2 := ih (m - 2) (by omega) hm2_mem
          have hfactor_nonneg : 0 ≤ 1 - Real.exp (-influenceSupNorm ψ * τBar) *
              ∫ s in ((m : ℝ) * τBar - 2 * τBar)..((m : ℝ) * τBar - τBar),
                flockingPhi ψ τBar x v s := by
            obtain ⟨h0, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v
              hSol.continuousOn_pos (m - 2) ⟨by push_cast; linarith, le_rfl⟩
            have ha : ((m - 2 : ℕ) : ℝ) * τBar = (m : ℝ) * τBar - 2 * τBar := by
              rw [Nat.cast_sub hm2]; push_cast; ring
            have hb : (((m - 2 + 1 : ℕ)) : ℝ) * τBar = (m : ℝ) * τBar - τBar := by
              rw [show m - 2 + 1 = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m)]
              push_cast; ring
            rw [ha, hb] at h1
            linarith
          have hden_pos : 0 < lyapunovVelDiam ψ τBar x v (((m - 2 : ℕ) : ℝ) * τBar) :=
            lyapunovVelDiam_pos hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos hD0 _
          have hgrid_le : velStepDiameter τBar v (m + 1) ≤
              lyapunovVelDiam ψ τBar x v (((m + 1 : ℕ) : ℝ) * τBar) := by
            calc
              velStepDiameter τBar v (m + 1)
                  ≤ (1 - Real.exp (-influenceSupNorm ψ * τBar) *
                      ∫ s in ((m : ℝ) * τBar - 2 * τBar)..((m : ℝ) * τBar - τBar),
                        flockingPhi ψ τBar x v s) *
                      velStepDiameter τBar v (m - 2) := h3step
              _ ≤ (lyapunovVelDiam ψ τBar x v (((m + 1 : ℕ) : ℝ) * τBar) /
                    lyapunovVelDiam ψ τBar x v (((m - 2 : ℕ) : ℝ) * τBar)) *
                    lyapunovVelDiam ψ τBar x v (((m - 2 : ℕ) : ℝ) * τBar) :=
                mul_le_mul hratio hDm2 (velStepDiameter_nonneg _ _ _)
                  (div_nonneg (lyapunovVelDiam_nonneg hτBar hψ_cont hψ_pos hψ_bdd
                    hSol.continuousOn_pos _) hden_pos.le)
              _ = lyapunovVelDiam ψ τBar x v (((m + 1 : ℕ) : ℝ) * τBar) :=
                div_mul_cancel₀ _ hden_pos.ne'
          exact hgrid_le.trans
            (antitoneOn_lyapunovVelDiam hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos
              (by simp only [Set.mem_Ici]; linarith [ht.1])
              (by simp only [Set.mem_Ici]; linarith [ht.1, ht.2]) ht.2)

end StepwiseDomination

/-! ### 3. Running Spatial Diameter Variation and Lyapunov Functional -/

section LyapunovDissipation

/-- Integral variation bound
$\max_{s \in [-\bar{\tau}, t_2]} d_X(s) - \max_{s \in [-\bar{\tau}, t_1]} d_X(s) \le
\int_{t_1}^{t_2} d_V(u)\,du$ for $0 \le t_1 \le t_2$. -/
theorem runningSpaceDiamMax_sub_le_integral_velocityDiameter {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    runningSpaceDiamMax τBar x t₂ - runningSpaceDiamMax τBar x t₁ ≤
      ∫ u in t₁..t₂, velocityDiameter v u := by
  have hint_dv : IntervalIntegrable (velocityDiameter v) volume t₁ t₂ :=
    ((continuousOn_velocityDiameter hSol.continuousOn_vel).mono fun u hu ↦ by
      simp only [Set.mem_Ici]; linarith [hu.1]).intervalIntegrable_of_Icc hle
  have hdiam_step : ∀ s ∈ Set.Icc t₁ t₂,
      spaceDiameter x s ≤ spaceDiameter x t₁ + ∫ u in t₁..t₂, velocityDiameter v u := by
    intro s hs
    refine (spaceDiameter_le_iff (by omega : 1 ≤ N) x s _).mpr fun i j ↦ ?_
    have hsub_s : Set.Icc t₁ s ⊆ Set.Ici (-τBar) := fun u hu ↦ by
      simp only [Set.mem_Ici]; linarith [hu.1]
    have hftc_i : ∫ u in t₁..s, v i u = x i s - x i t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        ((hSol.continuousOn_pos i).mono hsub_s)
        (fun u hu ↦ hSol.hasDerivAt_pos i (lt_of_le_of_lt ht₁ hu.1))
        (((hSol.continuousOn_vel i).mono hsub_s).intervalIntegrable_of_Icc hs.1)
    have hftc_j : ∫ u in t₁..s, v j u = x j s - x j t₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        ((hSol.continuousOn_pos j).mono hsub_s)
        (fun u hu ↦ hSol.hasDerivAt_pos j (lt_of_le_of_lt ht₁ hu.1))
        (((hSol.continuousOn_vel j).mono hsub_s).intervalIntegrable_of_Icc hs.1)
    have hdiff_id : x i s - x j s = (x i t₁ - x j t₁) + ∫ u in t₁..s, (v i u - v j u) := by
      rw [intervalIntegral.integral_sub
        (((hSol.continuousOn_vel i).mono hsub_s).intervalIntegrable_of_Icc hs.1)
        (((hSol.continuousOn_vel j).mono hsub_s).intervalIntegrable_of_Icc hs.1),
        hftc_i, hftc_j]
      abel
    have hnorm_int : ‖∫ u in t₁..s, (v i u - v j u)‖ ≤ ∫ u in t₁..s, velocityDiameter v u := by
      calc
        ‖∫ u in t₁..s, (v i u - v j u)‖ ≤ ∫ u in t₁..s, ‖v i u - v j u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ u in t₁..s, velocityDiameter v u :=
          intervalIntegral.integral_mono_on hs.1
            (((((hSol.continuousOn_vel i).sub (hSol.continuousOn_vel j)).norm).mono
              hsub_s).intervalIntegrable_of_Icc hs.1)
            (hint_dv.mono_set (by
              rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hle]
              exact Set.Icc_subset_Icc_right hs.2))
            fun u _ ↦ norm_sub_le_velocityDiameter v i j u
    have hpart : ∫ u in t₁..s, velocityDiameter v u ≤ ∫ u in t₁..t₂, velocityDiameter v u := by
      have hsub₁ : Set.uIcc t₁ s ⊆ Set.uIcc t₁ t₂ := by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hle]
        exact Set.Icc_subset_Icc_right hs.2
      have hsub₂ : Set.uIcc s t₂ ⊆ Set.uIcc t₁ t₂ := by
        rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le hle]
        exact Set.Icc_subset_Icc_left hs.1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_dv.mono_set hsub₁) (hint_dv.mono_set hsub₂)]
      have htail : 0 ≤ ∫ u in s..t₂, velocityDiameter v u :=
        intervalIntegral.integral_nonneg hs.2 fun u _ ↦ velocityDiameter_nonneg v u
      linarith
    calc
      ‖x i s - x j s‖ ≤ ‖x i t₁ - x j t₁‖ + ‖∫ u in t₁..s, (v i u - v j u)‖ := by
        rw [hdiff_id]; exact norm_add_le _ _
      _ ≤ spaceDiameter x t₁ + ∫ u in t₁..t₂, velocityDiameter v u := by
        linarith [norm_sub_le_spaceDiameter x i j t₁]
  have hmax_le : runningSpaceDiamMax τBar x t₂ ≤
      runningSpaceDiamMax τBar x t₁ + ∫ u in t₁..t₂, velocityDiameter v u := by
    rw [runningSpaceDiamMax_le_iff (by linarith) hSol.continuousOn_pos]
    intro s hs
    rcases le_or_gt s t₁ with hst₁ | hgt
    · have hnonneg_int : 0 ≤ ∫ u in t₁..t₂, velocityDiameter v u :=
        intervalIntegral.integral_nonneg hle fun u _ ↦ velocityDiameter_nonneg v u
      linarith [spaceDiameter_le_runningSpaceDiamMax hSol.continuousOn_pos ⟨hs.1, hst₁⟩]
    · have h1 := hdiam_step s ⟨hgt.le, hs.2⟩
      have h2 := self_le_runningSpaceDiamMax hSol.continuousOn_pos (by linarith : -τBar ≤ t₁)
      linarith
  linarith

/-- Lyapunov functional
$\mathcal{L}(t) := \mathcal{D}(t) + \frac{e^{-K\bar{\tau}}}{3}
\int_0^{2\bar{\tau}R_V^0 + 4M_X^0 + \max_{s \in [-\bar{\tau}, t]} d_X(s)}
\min\{e^{-K\bar{\tau}}\underline{\psi}(r), e^{-2K\bar{\tau}}/\bar{\tau}\}\,dr$. -/
noncomputable def lyapunovFunctional {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  lyapunovVelDiam ψ τBar x v t +
    (Real.exp (-influenceSupNorm ψ * τBar) / 3) *
      ∫ r in (0 : ℝ)..(2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
          runningSpaceDiamMax τBar x t),
        min (Real.exp (-influenceSupNorm ψ * τBar) * psiRunningMin ψ r)
          (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar)

/-- Definitional expansion of `lyapunovFunctional`. -/
theorem lyapunovFunctional_def {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lyapunovFunctional ψ τBar x v t =
      lyapunovVelDiam ψ τBar x v t +
        (Real.exp (-influenceSupNorm ψ * τBar) / 3) *
          ∫ r in (0 : ℝ)..(2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
              runningSpaceDiamMax τBar x t),
            min (Real.exp (-influenceSupNorm ψ * τBar) * psiRunningMin ψ r)
              (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar) := by
  unfold lyapunovFunctional; rfl

private lemma rpow_one_third_sub_ge_div_three {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) / 3 ≤ b ^ ((1 : ℝ) / 3) - a ^ ((1 : ℝ) / 3) := by
  set x := a ^ ((1 : ℝ) / 3)
  set y := b ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg ha0 _
  have hy0 : 0 ≤ y := Real.rpow_nonneg (ha0.trans hab) _
  have hxy : x ≤ y := Real.rpow_le_rpow ha0 hab (by norm_num)
  have hy1 : y ≤ 1 := Real.rpow_le_one (ha0.trans hab) hb1 (by norm_num)
  have hx3 : x ^ 3 = a := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
  have hy3 : y ^ 3 = b := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0.trans hab)]; norm_num
  have hdiff : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  have hmul : (y - x) * (y ^ 2 + y * x + x ^ 2) ≤ (y - x) * 3 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hxy)
  linarith

private lemma lyapunovFunctional_le_step_start {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar)) :
    lyapunovFunctional ψ τBar x v t ≤ lyapunovFunctional ψ τBar x v ((n : ℝ) * τBar) := by
  set K := influenceSupNorm ψ
  set a := (n : ℝ) * τBar
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hτBar.le
  let η : ℝ → ℝ := fun r ↦
    min (Real.exp (-K * τBar) * psiRunningMin ψ r) (Real.exp (-2 * K * τBar) / τBar)
  have hη_cont : ContinuousOn η (Set.Ici 0) :=
    (continuousOn_const.mul (continuousOn_psiRunningMin hψ_cont)).inf continuousOn_const
  have hη_anti : AntitoneOn η (Set.Ici 0) := fun _ hr₁ _ _ hle ↦
    min_le_min_right _ (mul_le_mul_of_nonneg_left
      (antitoneOn_psiRunningMin hψ_cont hr₁ (hr₁.trans hle) hle) (Real.exp_pos _).le)
  let R : ℝ → ℝ := fun s ↦
    2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + runningSpaceDiamMax τBar x s
  have hR_nonneg : ∀ s, 0 ≤ R s := fun s ↦ by
    dsimp only [R]
    have h1 : 0 ≤ 2 * τBar * initVelRadius τBar v :=
      mul_nonneg (mul_nonneg (by norm_num) hτBar.le) (initVelRadius_nonneg τBar v)
    have h2 : 0 ≤ 4 * initPosBound τBar x := mul_nonneg (by norm_num) (initPosBound_nonneg τBar x)
    linarith [runningSpaceDiamMax_nonneg τBar x s]
  have hηR : ∀ s, η (R s) = flockingPhi ψ τBar x v s := fun _ ↦ rfl
  have hsub_inc : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc a t → s₂ ∈ Set.Icc a t → s₁ ≤ s₂ →
      lyapunovFunctional ψ τBar x v s₂ - lyapunovFunctional ψ τBar x v s₁ ≤
        (Real.exp (-K * τBar) / 3) * lyapunovVelDiam ψ τBar x v a *
          (flockingPhi ψ τBar x v s₁ - flockingPhi ψ τBar x v s₂) * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hsle
    have hs₁_Ici : s₁ ∈ Set.Ici (-τBar) := by simp only [Set.mem_Ici]; linarith [hs₁.1]
    have hs₂_Ici : s₂ ∈ Set.Ici (-τBar) := by simp only [Set.mem_Ici]; linarith [hs₂.1]
    have hRs : R s₁ ≤ R s₂ := by
      dsimp only [R]
      linarith [monotoneOn_runningSpaceDiamMax hSol.continuousOn_pos hs₁_Ici hs₂_Ici hsle]
    have hint_R : (∫ r in (0 : ℝ)..(R s₂), η r) - (∫ r in (0 : ℝ)..(R s₁), η r) ≤
        flockingPhi ψ τBar x v s₁ *
          (runningSpaceDiamMax τBar x s₂ - runningSpaceDiamMax τBar x s₁) := by
      have hη_Icc : ContinuousOn η (Set.Icc (R s₁) (R s₂)) :=
        hη_cont.mono fun r hr ↦ Set.mem_Ici.mpr ((hR_nonneg s₁).trans hr.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hη_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc (hR_nonneg s₁))
        (hη_Icc.intervalIntegrable_of_Icc hRs),
        add_sub_cancel_left]
      calc
        ∫ r in (R s₁)..(R s₂), η r ≤ ∫ _r in (R s₁)..(R s₂), η (R s₁) :=
          intervalIntegral.integral_mono_on hRs
            (hη_Icc.intervalIntegrable_of_Icc hRs)
            intervalIntegrable_const fun r hr ↦
              hη_anti (hR_nonneg s₁) ((hR_nonneg s₁).trans hr.1) hr.1
        _ = (R s₂ - R s₁) * η (R s₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = flockingPhi ψ τBar x v s₁ *
              (runningSpaceDiamMax τBar x s₂ - runningSpaceDiamMax τBar x s₁) := by
          rw [hηR]; dsimp only [R]; ring
    have hmx_le : runningSpaceDiamMax τBar x s₂ - runningSpaceDiamMax τBar x s₁ ≤
        lyapunovVelDiam ψ τBar x v a * (s₂ - s₁) := by
      have h1 := runningSpaceDiamMax_sub_le_integral_velocityDiameter hN hτBar hSol
        (ha0.trans hs₁.1) hsle
      have hdv_bound :
          ∀ u ∈ Set.Icc s₁ s₂, velocityDiameter v u ≤ lyapunovVelDiam ψ τBar x v a := by
        intro u hu
        have hu_step :
            u ∈ Set.Icc (((n + 1 : ℕ) : ℝ) * τBar - τBar) (((n + 1 : ℕ) : ℝ) * τBar) := by
          refine ⟨?_, (hu.2.trans hs₂.2).trans ht.2⟩
          have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = a := by dsimp only [a]; push_cast; ring
          linarith [hs₁.1, hu.1]
        have ha_mem : a ∈ Set.Icc (-τBar) (((n + 1 : ℕ) : ℝ) * τBar) :=
          ⟨by linarith, by dsimp only [a]; push_cast; linarith⟩
        exact (velocityDiameter_le_velStepDiameter hτBar.le hSol.continuousOn_vel hu_step).trans
          (velStepDiameter_le_lyapunovVelDiam hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol (n + 1) ha_mem)
      have h2 : ∫ u in s₁..s₂, velocityDiameter v u ≤ lyapunovVelDiam ψ τBar x v a * (s₂ - s₁) := by
        calc
          ∫ u in s₁..s₂, velocityDiameter v u
              ≤ ∫ _u in s₁..s₂, lyapunovVelDiam ψ τBar x v a :=
            intervalIntegral.integral_mono_on hsle
              (((continuousOn_velocityDiameter hSol.continuousOn_vel).mono fun u hu ↦ by
                simp only [Set.mem_Ici]; linarith [ha0, hs₁.1, hu.1])
                |>.intervalIntegrable_of_Icc hsle)
              intervalIntegrable_const hdv_bound
          _ = lyapunovVelDiam ψ τBar x v a * (s₂ - s₁) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact h1.trans h2
    have hD_dec : (Real.exp (-K * τBar) / 3) * lyapunovVelDiam ψ τBar x v a *
        flockingPhi ψ τBar x v s₂ * (s₂ - s₁) ≤
        lyapunovVelDiam ψ τBar x v s₁ - lyapunovVelDiam ψ τBar x v s₂ := by
      have hs₁_step : s₁ ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar) :=
        ⟨hs₁.1, hs₁.2.trans ht.2⟩
      have hs₂_step : s₂ ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar) :=
        ⟨hs₂.1, hs₂.2.trans ht.2⟩
      rw [lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn hs₁_step,
        lyapunovVelDiam_eq_on_Icc ψ hτBar x v hn hs₂_step]
      set g₁ := 1 - Real.exp (-K * τBar) *
        ∫ u in ((n : ℝ) * τBar)..s₁, flockingPhi ψ τBar x v u
      set g₂ := 1 - Real.exp (-K * τBar) *
        ∫ u in ((n : ℝ) * τBar)..s₂, flockingPhi ψ τBar x v u
      obtain ⟨_, hg₂_hi, hg₂_lt1⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v
        hSol.continuousOn_pos n hs₂_step
      have hφ_Icc : ContinuousOn (flockingPhi ψ τBar x v) (Set.Icc ((n : ℝ) * τBar) s₂) :=
        (continuousOn_flockingPhi hτBar.le hψ_cont hSol.continuousOn_pos v).mono fun u hu ↦ by
          simp only [Set.mem_Ici]; linarith [ha0, hu.1]
      have hint_split : (∫ u in ((n : ℝ) * τBar)..s₂, flockingPhi ψ τBar x v u) -
          (∫ u in ((n : ℝ) * τBar)..s₁, flockingPhi ψ τBar x v u) =
          ∫ u in s₁..s₂, flockingPhi ψ τBar x v u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hφ_Icc.mono (Set.Icc_subset_Icc_right hsle)).intervalIntegrable_of_Icc hs₁.1)
          ((hφ_Icc.mono (Set.Icc_subset_Icc_left hs₁.1)).intervalIntegrable_of_Icc hsle),
          add_sub_cancel_left]
      have hint_lb : flockingPhi ψ τBar x v s₂ * (s₂ - s₁) ≤
          ∫ u in s₁..s₂, flockingPhi ψ τBar x v u := by
        calc
          flockingPhi ψ τBar x v s₂ * (s₂ - s₁)
              = ∫ _u in s₁..s₂, flockingPhi ψ τBar x v s₂ := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ u in s₁..s₂, flockingPhi ψ τBar x v u :=
            intervalIntegral.integral_mono_on hsle intervalIntegrable_const
              ((hφ_Icc.mono (Set.Icc_subset_Icc_left hs₁.1)).intervalIntegrable_of_Icc hsle)
              fun u hu ↦ antitoneOn_flockingPhi hτBar.le hψ_cont hSol.continuousOn_pos v
                (by simp only [Set.mem_Ici]; linarith [ha0, hs₁.1, hu.1]) hs₂_Ici hu.2
      have hg_diff : Real.exp (-K * τBar) * flockingPhi ψ τBar x v s₂ * (s₂ - s₁) ≤ g₁ - g₂ := by
        have hscaled := congrArg (Real.exp (-K * τBar) * ·) hint_split
        have h1 : g₁ - g₂ = Real.exp (-K * τBar) * ∫ u in s₁..s₂, flockingPhi ψ τBar x v u := by
          dsimp only [g₁, g₂]; linarith
        rw [h1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hint_lb (Real.exp_pos _).le
      have hg₂_nonneg : 0 ≤ g₂ := by dsimp only [g₂]; linarith
      have hg₁_le1 : g₁ ≤ 1 := by
        obtain ⟨hg₁_0, _, _⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v
          hSol.continuousOn_pos n hs₁_step
        dsimp only [g₁]; linarith
      have hg₂_le_g₁ : g₂ ≤ g₁ := by
        have hprod_nonneg :
            0 ≤ Real.exp (-K * τBar) * flockingPhi ψ τBar x v s₂ * (s₂ - s₁) :=
          mul_nonneg
            (mul_nonneg (Real.exp_pos _).le (flockingPhi_pos hτBar hψ_cont hψ_pos x v s₂).le)
            (sub_nonneg.mpr hsle)
        linarith
      have hrpow_diff := rpow_one_third_sub_ge_div_three hg₂_nonneg hg₂_le_g₁ hg₁_le1
      have hstep_rpow : (Real.exp (-K * τBar) / 3) * flockingPhi ψ τBar x v s₂ * (s₂ - s₁) ≤
          g₁ ^ ((1 : ℝ) / 3) - g₂ ^ ((1 : ℝ) / 3) := by linarith
      have hDa_nonneg : 0 ≤ lyapunovVelDiam ψ τBar x v a :=
        lyapunovVelDiam_nonneg hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos a
      have hmul := mul_le_mul_of_nonneg_left hstep_rpow hDa_nonneg
      dsimp only [a] at hmul ⊢
      linarith
    have hφ_nonneg : 0 ≤ flockingPhi ψ τBar x v s₁ :=
      (flockingPhi_pos hτBar hψ_cont hψ_pos x v s₁).le
    have hprod1 := mul_le_mul_of_nonneg_left hmx_le hφ_nonneg
    have hprod2 := mul_le_mul_of_nonneg_left (hint_R.trans hprod1)
      (div_nonneg (Real.exp_pos (-K * τBar)).le (by norm_num : (0 : ℝ) ≤ 3))
    rw [lyapunovFunctional_def, lyapunovFunctional_def]
    linarith
  have hbound_M : ∀ M : ℕ,
      lyapunovFunctional ψ τBar x v t - lyapunovFunctional ψ τBar x v a ≤
        (Real.exp (-K * τBar) / 3) * lyapunovVelDiam ψ τBar x v a *
          (flockingPhi ψ τBar x v a - flockingPhi ψ τBar x v t) * ((t - a) / ((M : ℝ) + 1)) := by
    intro M
    have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    let h : ℝ := (t - a) / ((M : ℝ) + 1)
    let p : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr ht.1) hM_pos.le
    have hp_mem : ∀ k ≤ M + 1, p k ∈ Set.Icc a t := fun k hk ↦ by
      dsimp only [p]
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
      have hk_le : (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hk
      calc
        a + (k : ℝ) * h ≤ a + ((M : ℝ) + 1) * h := by nlinarith
        _ = t := by dsimp only [h]; field_simp [hM_pos.ne']; ring
    have hp0 : p 0 = a := by simp [p]
    have hpM1 : p (M + 1) = t := by
      dsimp only [p, h]; push_cast; field_simp [hM_pos.ne']; ring
    have htel_L : lyapunovFunctional ψ τBar x v t - lyapunovFunctional ψ τBar x v a =
        ∑ k ∈ Finset.range (M + 1),
          (lyapunovFunctional ψ τBar x v (p (k + 1)) - lyapunovFunctional ψ τBar x v (p k)) := by
      rw [Finset.sum_range_sub (fun k ↦ lyapunovFunctional ψ τBar x v (p k)), hpM1, hp0]
    have htel_φ : flockingPhi ψ τBar x v a - flockingPhi ψ τBar x v t =
        ∑ k ∈ Finset.range (M + 1),
          (flockingPhi ψ τBar x v (p k) - flockingPhi ψ τBar x v (p (k + 1))) := by
      rw [Finset.sum_range_sub' (fun k ↦ flockingPhi ψ τBar x v (p k)), hp0, hpM1]
    rw [htel_L, htel_φ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < M + 1 := Finset.mem_range.mp hk
    have hp_step : p (k + 1) - p k = h := by dsimp only [p]; push_cast; ring
    have hstep := hsub_inc (hp_mem k (by omega)) (hp_mem (k + 1) (by omega)) (by linarith)
    rw [hp_step] at hstep
    exact hstep
  have htend : Tendsto (fun M : ℕ ↦
      (Real.exp (-K * τBar) / 3) * lyapunovVelDiam ψ τBar x v a *
        (flockingPhi ψ τBar x v a - flockingPhi ψ τBar x v t) * ((t - a) / ((M : ℝ) + 1)))
      atTop (nhds 0) := by
    have hzero : Tendsto (fun M : ℕ ↦ (t - a) * (1 / ((M : ℝ) + 1))) atTop (nhds ((t - a) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_zero, ← div_eq_mul_one_div] at hzero
    simpa using tendsto_const_nhds.mul hzero
  have hle_zero : lyapunovFunctional ψ τBar x v t - lyapunovFunctional ψ τBar x v a ≤ 0 :=
    ge_of_tendsto' htend hbound_M
  linarith

/-- Global Lyapunov dissipation $\mathcal{L}(t) \le \mathcal{L}(2\bar{\tau})$ for all
$t \ge 2\bar{\tau}$. -/
theorem lyapunovFunctional_le_two_mul {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 2 * τBar ≤ t) :
    lyapunovFunctional ψ τBar x v t ≤ lyapunovFunctional ψ τBar x v (2 * τBar) := by
  have hgrid : ∀ n : ℕ, 2 ≤ n →
      lyapunovFunctional ψ τBar x v ((n : ℝ) * τBar) ≤
        lyapunovFunctional ψ τBar x v (2 * τBar) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      exact (lyapunovFunctional_le_step_start hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol hk
        ⟨by push_cast; linarith, le_rfl⟩).trans ih
  have ht_pos : 0 < t := by linarith
  set n := ⌊t / τBar⌋₊
  have hn : 2 ≤ n := Nat.le_floor ((le_div_iff₀ hτBar).mpr ht)
  have hmem : t ∈ Set.Icc ((n : ℝ) * τBar) (((n + 1 : ℕ) : ℝ) * τBar) := by
    refine ⟨(le_div_iff₀ hτBar).mp (Nat.floor_le (div_nonneg ht_pos.le hτBar.le)), ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      ((div_lt_iff₀ hτBar).mp (Nat.lt_floor_add_one (t / τBar))).le
  exact (lyapunovFunctional_le_step_start hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol hn hmem).trans
    (hgrid n hn)

end LyapunovDissipation

/-! ### 4. Coercivity, Explicit Decay Rate, and Unconditional Flocking -/

section MainTheorem

/-- Explicit exponential velocity-decay rate
$C := \frac{1}{3\bar{\tau}} \ln\left(\frac{1}{1 - e^{-K\bar{\tau}} \phi^* \bar{\tau}}\right)$
where $\phi^* := \min\{e^{-K\bar{\tau}} \underline{\psi}(d^*), e^{-2K\bar{\tau}}/\bar{\tau}\}$.
Notice that $C$ depends only on $(\psi, \bar{\tau}, d^*)$ and is completely independent of the
particle count $N$. -/
noncomputable def flockingDecayRate (ψ : ℝ → ℝ) (τBar dStar : ℝ) : ℝ :=
  let K := influenceSupNorm ψ
  let phiStar := min (Real.exp (-K * τBar) * psiRunningMin ψ dStar)
    (Real.exp (-2 * K * τBar) / τBar)
  (1 / (3 * τBar)) * Real.log (1 / (1 - Real.exp (-K * τBar) * phiStar * τBar))

/-- Definitional expansion of `flockingDecayRate`. -/
theorem flockingDecayRate_def (ψ : ℝ → ℝ) (τBar dStar : ℝ) :
    flockingDecayRate ψ τBar dStar =
      let K := influenceSupNorm ψ
      let phiStar := min (Real.exp (-K * τBar) * psiRunningMin ψ dStar)
        (Real.exp (-2 * K * τBar) / τBar)
      (1 / (3 * τBar)) * Real.log (1 / (1 - Real.exp (-K * τBar) * phiStar * τBar)) := by
  unfold flockingDecayRate; rfl

/-- Strict positivity $0 < C$ and exponential contraction identity
$(1 - e^{-K\bar{\tau}} \phi^* \bar{\tau})^{1/3} = e^{-C\bar{\tau}}$ for `flockingDecayRate`. -/
theorem flockingDecayRate_pos {ψ : ℝ → ℝ} {τBar dStar : ℝ} (hτBar : 0 < τBar) (hdStar : 0 ≤ dStar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) :
    0 < flockingDecayRate ψ τBar dStar ∧
      (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          min (Real.exp (-influenceSupNorm ψ * τBar) * psiRunningMin ψ dStar)
            (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar) * τBar) ^ ((1 : ℝ) / 3) =
        Real.exp (-flockingDecayRate ψ τBar dStar * τBar) := by
  set K := influenceSupNorm ψ
  set phiStar := min (Real.exp (-K * τBar) * psiRunningMin ψ dStar)
    (Real.exp (-2 * K * τBar) / τBar)
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hphi_pos : 0 < phiStar :=
    lt_min (mul_pos (Real.exp_pos _) (psiRunningMin_pos hdStar hψ_cont hψ_pos))
      (div_pos (Real.exp_pos _) hτBar)
  have hphi_le : phiStar ≤ Real.exp (-2 * K * τBar) / τBar := min_le_right _ _
  have hprod_pos : 0 < Real.exp (-K * τBar) * phiStar * τBar :=
    mul_pos (mul_pos (Real.exp_pos _) hphi_pos) hτBar
  have hprod_le : Real.exp (-K * τBar) * phiStar * τBar ≤ Real.exp (-3 * K * τBar) := by
    calc
      Real.exp (-K * τBar) * phiStar * τBar
          ≤ Real.exp (-K * τBar) * (Real.exp (-2 * K * τBar) / τBar) * τBar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le (Real.exp_pos _).le) hτBar.le
      _ = Real.exp (-K * τBar) * Real.exp (-2 * K * τBar) := by
        rw [mul_assoc, div_mul_cancel₀ _ hτBar.ne']
      _ = Real.exp (-3 * K * τBar) := by rw [← Real.exp_add]; congr 1; ring
  have hexp3_lt1 : Real.exp (-3 * K * τBar) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hbase_pos : 0 < 1 - Real.exp (-K * τBar) * phiStar * τBar := by linarith
  have hbase_lt1 : 1 - Real.exp (-K * τBar) * phiStar * τBar < 1 := by linarith
  have hinv_gt1 : 1 < 1 / (1 - Real.exp (-K * τBar) * phiStar * τBar) :=
    one_lt_one_div hbase_pos hbase_lt1
  have hC_pos : 0 < flockingDecayRate ψ τBar dStar :=
    mul_pos (div_pos zero_lt_one (by linarith)) (Real.log_pos hinv_gt1)
  refine ⟨hC_pos, ?_⟩
  rw [flockingDecayRate_def]
  dsimp only
  conv_rhs => simp only [neg_mul]
  have hexp_arg : -((1 / (3 * τBar)) *
      Real.log (1 / (1 - Real.exp (-K * τBar) * phiStar * τBar)) * τBar) =
      Real.log (1 - Real.exp (-K * τBar) * phiStar * τBar) * ((1 : ℝ) / 3) := by
    rw [Real.log_div one_ne_zero hbase_pos.ne', Real.log_one]
    field_simp [hτBar.ne']
    ring
  dsimp only [K, phiStar] at hexp_arg
  conv_lhs =>
    rw [← Real.exp_log hbase_pos, ← Real.exp_mul, ← hexp_arg]
  simp only [neg_mul]

/-- Grid-point exponential decay $\mathcal{D}(n\bar{\tau}) \le D_0 e^{-C(n - 2)\bar{\tau}}$ for
$n \ge 2$ whenever $2\bar{\tau}R_V^0 + 4M_X^0 + \max_{s \in [-\bar{\tau}, t]} d_X(s) \le d^*$. -/
theorem lyapunovVelDiam_grid_le_exp {N d : ℕ} {ψ : ℝ → ℝ} {τBar dStar : ℝ} (hτBar : 0 < τBar)
    (hdStar : 0 ≤ dStar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (hbdd : ∀ t ≥ -τBar,
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
        runningSpaceDiamMax τBar x t ≤ dStar)
    {n : ℕ} (hn : 2 ≤ n) :
    lyapunovVelDiam ψ τBar x v ((n : ℝ) * τBar) ≤
      velStepDiameter τBar v 0 *
        Real.exp (-flockingDecayRate ψ τBar dStar * (((n - 2 : ℕ) : ℝ) * τBar)) := by
  set K := influenceSupNorm ψ
  set phiStar := min (Real.exp (-K * τBar) * psiRunningMin ψ dStar)
    (Real.exp (-2 * K * τBar) / τBar)
  set C := flockingDecayRate ψ τBar dStar
  have hphi_le : ∀ t ≥ -τBar, phiStar ≤ flockingPhi ψ τBar x v t := fun t ht ↦ by
    dsimp only [phiStar]
    rw [flockingPhi_def]
    refine min_le_min_right _ (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine antitoneOn_psiRunningMin hψ_cont ?_ hdStar (hbdd t ht)
    have h1 : 0 ≤ 2 * τBar * initVelRadius τBar v :=
      mul_nonneg (mul_nonneg (by norm_num) hτBar.le) (initVelRadius_nonneg τBar v)
    have h2 : 0 ≤ 4 * initPosBound τBar x := mul_nonneg (by norm_num) (initPosBound_nonneg τBar x)
    have h3 : 0 ≤ runningSpaceDiamMax τBar x t := runningSpaceDiamMax_nonneg τBar x t
    change 0 ≤ 2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
      runningSpaceDiamMax τBar x t
    linarith
  have hstep_factor : ∀ k : ℕ, 2 ≤ k →
      (1 - Real.exp (-K * τBar) *
        ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar),
          flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3) ≤
        Real.exp (-C * τBar) := by
    intro k hk
    have hk0 : 0 ≤ (k : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg k) hτBar.le
    have hint_lb : phiStar * τBar ≤
        ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s := by
      calc
        phiStar * τBar = ∫ _s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), phiStar := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : ((k + 1 : ℕ) : ℝ) * τBar - (k : ℝ) * τBar = τBar := by push_cast; ring
          rw [hlen, mul_comm]
        _ ≤ ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s :=
          intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
            (((continuousOn_flockingPhi hτBar.le hψ_cont hx v).mono fun s hs ↦ by
              simp only [Set.mem_Ici]; linarith [hs.1]).intervalIntegrable_of_Icc
              (by push_cast; linarith))
            fun s hs ↦ hphi_le s (by linarith [hs.1])
    obtain ⟨_, h1, h2⟩ := step_integral_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx
      k ⟨by push_cast; linarith, le_rfl⟩
    have hmul : Real.exp (-K * τBar) * phiStar * τBar ≤
        Real.exp (-K * τBar) *
          ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s := by
      have hm := mul_le_mul_of_nonneg_left hint_lb (Real.exp_pos (-K * τBar)).le
      linarith
    dsimp only [K] at h1 hmul ⊢
    have hbase_le : 1 - Real.exp (-influenceSupNorm ψ * τBar) *
        ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar), flockingPhi ψ τBar x v s ≤
        1 - Real.exp (-influenceSupNorm ψ * τBar) * phiStar * τBar := by linarith
    have hrpow := Real.rpow_le_rpow (by linarith [h1, h2]) hbase_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hrpow.trans_eq (flockingDecayRate_pos hτBar hdStar hψ_cont hψ_pos hψ_bdd).2
  induction n, hn using Nat.le_induction with
  | base =>
    simp [lyapunovVelDiam_eq_of_le_two_mul]
  | succ k hk ih =>
    rw [lyapunovVelDiam_grid_succ ψ hτBar x v hk]
    have hpow_split : Real.exp (-C * (((k + 1 - 2 : ℕ) : ℝ) * τBar)) =
        Real.exp (-C * (((k - 2 : ℕ) : ℝ) * τBar)) * Real.exp (-C * τBar) := by
      rw [← Real.exp_add]
      congr 1
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    calc
      lyapunovVelDiam ψ τBar x v ((k : ℝ) * τBar) *
          (1 - Real.exp (-K * τBar) *
            ∫ s in ((k : ℝ) * τBar)..(((k + 1 : ℕ) : ℝ) * τBar),
              flockingPhi ψ τBar x v s) ^ ((1 : ℝ) / 3)
          ≤ (velStepDiameter τBar v 0 * Real.exp (-C * (((k - 2 : ℕ) : ℝ) * τBar))) *
              Real.exp (-C * τBar) :=
        mul_le_mul ih (hstep_factor k hk)
          (step_rpow_bounds hτBar hψ_cont hψ_pos hψ_bdd v hx k
            ⟨by push_cast; linarith, le_rfl⟩).1.le
          (mul_nonneg (velStepDiameter_nonneg τBar v 0) (Real.exp_pos _).le)
      _ = velStepDiameter τBar v 0 * Real.exp (-C * (((k + 1 - 2 : ℕ) : ℝ) * τBar)) := by
        rw [hpow_split]; ring

/-- Explicit exponential velocity decay $d_V(t) \le D_0 e^{-C(t - 2\bar{\tau})}$ for all
$t \ge -\bar{\tau}$ with $C = \mathrm{flockingDecayRate}\;\psi\;\bar{\tau}\;d^*$ whenever
$2\bar{\tau}R_V^0 + 4M_X^0 + d_X(t) \le d^*$ on $[-\bar{\tau}, \infty)$. -/
theorem unconditionalFlocking_explicit {N d : ℕ} {ψ : ℝ → ℝ} {τBar dStar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hdStar : 0 < dStar) (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (hbdd : ∀ t ≥ -τBar,
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + spaceDiameter x t ≤ dStar) :
    0 < flockingDecayRate ψ τBar dStar ∧
      ∀ t ≥ -τBar,
        velocityDiameter v t ≤
          velStepDiameter τBar v 0 *
            Real.exp (-flockingDecayRate ψ τBar dStar * (t - 2 * τBar)) := by
  set C := flockingDecayRate ψ τBar dStar
  have hC_pos : 0 < C := (flockingDecayRate_pos hτBar hdStar.le hψ_cont hψ_pos hψ_bdd).1
  have hbdd_run : ∀ t ≥ -τBar,
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
        runningSpaceDiamMax τBar x t ≤ dStar := by
    intro t ht
    obtain ⟨s, hs, heq⟩ := exists_eq_runningSpaceDiamMax ht hSol.continuousOn_pos
    rw [← heq]
    exact hbdd s hs.1
  refine ⟨hC_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t (2 * τBar) with hle | hgt
  · have hnonneg : 0 ≤ t / τBar + 1 := by
      have : -1 ≤ t / τBar := (le_div_iff₀ hτBar).mpr (by linarith)
      linarith
    have hfl_le : (⌊t / τBar + 1⌋₊ : ℝ) * τBar ≤ t + τBar := by
      have hdiv : (⌊t / τBar + 1⌋₊ : ℝ) ≤ t / τBar + 1 :=
        Nat.floor_le (a := t / τBar + 1) hnonneg
      have hmul := (le_div_iff₀ hτBar).mp (by linarith : (⌊t / τBar + 1⌋₊ : ℝ) - 1 ≤ t / τBar)
      linarith
    have hfl_ge : t ≤ (⌊t / τBar + 1⌋₊ : ℝ) * τBar := by
      have hlt := Nat.lt_floor_add_one (t / τBar + 1)
      have hdiv : t / τBar ≤ (⌊t / τBar + 1⌋₊ : ℝ) := by linarith
      exact (div_le_iff₀ hτBar).mp hdiv
    have hD0_le : velocityDiameter v t ≤ velStepDiameter τBar v 0 := by
      have h1 := velStepDiameter_le_lyapunovVelDiam hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol
        (⌊t / τBar + 1⌋₊) (t := t) ⟨ht, hfl_ge⟩
      rw [lyapunovVelDiam_eq_of_le_two_mul ψ x v hle] at h1
      have hmem : t ∈ Set.Icc
          ((⌊t / τBar + 1⌋₊ : ℝ) * τBar - τBar) ((⌊t / τBar + 1⌋₊ : ℝ) * τBar) :=
        ⟨by linarith, hfl_ge⟩
      exact (velocityDiameter_le_velStepDiameter hτBar.le hSol.continuousOn_vel hmem).trans h1
    have hexp_ge : 1 ≤ Real.exp (-C * (t - 2 * τBar)) :=
      Real.one_le_exp (by nlinarith)
    calc
      velocityDiameter v t ≤ velStepDiameter τBar v 0 * 1 := by linarith
      _ ≤ velStepDiameter τBar v 0 * Real.exp (-C * (t - 2 * τBar)) :=
        mul_le_mul_of_nonneg_left hexp_ge (velStepDiameter_nonneg τBar v 0)
  · have ht_pos : 0 < t := by linarith
    set n := ⌊t / τBar⌋₊
    have hn : 2 ≤ n := Nat.le_floor ((le_div_iff₀ hτBar).mpr hgt.le)
    have ht_step : t ∈ Set.Icc (((n + 1 : ℕ) : ℝ) * τBar - τBar) (((n + 1 : ℕ) : ℝ) * τBar) := by
      refine ⟨?_, ?_⟩
      · have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = (n : ℝ) * τBar := by push_cast; ring
        rw [hcast]
        exact (le_div_iff₀ hτBar).mp (Nat.floor_le (div_nonneg ht_pos.le hτBar.le))
      · simpa [Nat.cast_add, Nat.cast_one] using
          ((div_lt_iff₀ hτBar).mp (Nat.lt_floor_add_one (t / τBar))).le
    have hdv_Dn1 : velocityDiameter v t ≤ velStepDiameter τBar v (n + 1) :=
      velocityDiameter_le_velStepDiameter hτBar.le hSol.continuousOn_vel ht_step
    have hn1_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg _) hτBar.le
    have hDn1_D : velStepDiameter τBar v (n + 1) ≤
        lyapunovVelDiam ψ τBar x v (((n + 1 : ℕ) : ℝ) * τBar) :=
      velStepDiameter_le_lyapunovVelDiam hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol (n + 1)
        ⟨by linarith, le_rfl⟩
    have hD_exp := lyapunovVelDiam_grid_le_exp hτBar hdStar.le hψ_cont hψ_pos hψ_bdd
      hSol.continuousOn_pos hbdd_run (by omega : 2 ≤ n + 1)
    have hexp_cmp : Real.exp (-C * (((n + 1 - 2 : ℕ) : ℝ) * τBar)) ≤
        Real.exp (-C * (t - 2 * τBar)) := by
      refine Real.exp_le_exp.mpr ?_
      have hcast : ((n + 1 - 2 : ℕ) : ℝ) * τBar = ((n + 1 : ℕ) : ℝ) * τBar - 2 * τBar := by
        rw [Nat.cast_sub (by omega : 2 ≤ n + 1)]; push_cast; ring
      rw [hcast]
      nlinarith [ht_step.2]
    exact (hdv_Dn1.trans hDn1_D).trans
      (hD_exp.trans (mul_le_mul_of_nonneg_left hexp_cmp (velStepDiameter_nonneg τBar v 0)))

private lemma tendsto_integral_eta_atTop {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ)
    (hψ_div : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, psiRunningMin ψ r) atTop atTop) :
    Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R,
      min (Real.exp (-influenceSupNorm ψ * τBar) * psiRunningMin ψ r)
        (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar)) atTop atTop := by
  set K := influenceSupNorm ψ
  let η : ℝ → ℝ := fun r ↦
    min (Real.exp (-K * τBar) * psiRunningMin ψ r) (Real.exp (-2 * K * τBar) / τBar)
  have hη_cont : ContinuousOn η (Set.Ici 0) :=
    (continuousOn_const.mul (continuousOn_psiRunningMin hψ_cont)).inf continuousOn_const
  by_cases hall : ∀ r ≥ 0, Real.exp (-2 * K * τBar) / τBar ≤
      Real.exp (-K * τBar) * psiRunningMin ψ r
  · have hlin : Tendsto (fun R : ℝ ↦ R * (Real.exp (-2 * K * τBar) / τBar)) atTop atTop :=
      Tendsto.atTop_mul_const (div_pos (Real.exp_pos _) hτBar) tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    calc
      R * (Real.exp (-2 * K * τBar) / τBar)
          = ∫ _r in (0 : ℝ)..R, Real.exp (-2 * K * τBar) / τBar := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ r in (0 : ℝ)..R, η r :=
        intervalIntegral.integral_mono_on hR intervalIntegrable_const
          ((hη_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hR)
          fun r hr ↦ le_min (hall r hr.1) le_rfl
  · push Not at hall
    obtain ⟨r₀, hr₀_nonneg, hr₀_lt⟩ := hall
    have htail_eq : ∀ r ≥ r₀, η r = Real.exp (-K * τBar) * psiRunningMin ψ r := fun r hr ↦ by
      refine min_eq_left ?_
      have hanti := antitoneOn_psiRunningMin hψ_cont hr₀_nonneg (hr₀_nonneg.trans hr) hr
      have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (-K * τBar)).le
      linarith
    have hc_pos : 0 < Real.exp (-K * τBar) := Real.exp_pos _
    set I₀ := (∫ r in (0 : ℝ)..r₀, η r) -
      Real.exp (-K * τBar) * ∫ r in (0 : ℝ)..r₀, psiRunningMin ψ r
    have hdiv_scaled : Tendsto (fun R : ℝ ↦
        (Real.exp (-K * τBar) * ∫ r in (0 : ℝ)..R, psiRunningMin ψ r) + I₀) atTop atTop :=
      (Tendsto.const_mul_atTop hc_pos hψ_div).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hdiv_scaled
    filter_upwards [eventually_ge_atTop r₀] with R hR
    have hR0 : 0 ≤ R := hr₀_nonneg.trans hR
    have hsplit_η := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hη_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hr₀_nonneg)
      ((hη_cont.mono (fun r (hr : r ∈ Set.Icc r₀ R) ↦
        Set.mem_Ici.mpr (hr₀_nonneg.trans hr.1))).intervalIntegrable_of_Icc hR)
    have hsplit_ψ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (((continuousOn_psiRunningMin hψ_cont).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
        hr₀_nonneg)
      (((continuousOn_psiRunningMin hψ_cont).mono
        (fun r (hr : r ∈ Set.Icc r₀ R) ↦
          Set.mem_Ici.mpr (hr₀_nonneg.trans hr.1))).intervalIntegrable_of_Icc hR)
    have htail_int : (∫ r in r₀..R, η r) =
        Real.exp (-K * τBar) * ∫ r in r₀..R, psiRunningMin ψ r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR] at hr
      exact htail_eq r hr.1
    have hsplit_ψ_scaled :
        Real.exp (-K * τBar) * (∫ x in (0 : ℝ)..r₀, psiRunningMin ψ x) +
          Real.exp (-K * τBar) * (∫ x in r₀..R, psiRunningMin ψ x) =
        Real.exp (-K * τBar) * ∫ x in (0 : ℝ)..R, psiRunningMin ψ x := by
      rw [← mul_add, hsplit_ψ]
    change (Real.exp (-K * τBar) * ∫ r in (0 : ℝ)..R, psiRunningMin ψ r) + I₀ ≤
      ∫ r in (0 : ℝ)..R, η r
    dsimp only [I₀]
    linarith

/-- Main theorem (Theorem 1.1 of `arXiv:2206.11770v2`): for every global solution to the delayed
Cucker–Smale system with positive, bounded, continuous influence function $\psi$ satisfying
lower-envelope divergence $\int_0^\infty (\min_{\sigma \in [0, r]} \psi(\sigma))\,dr = \infty$,
there exist a positive constant $d^* > 0$ bounding $d_X(t)$ uniformly on $[-\bar{\tau}, \infty)$
and a positive constant $C = \mathrm{flockingDecayRate}\;\psi\;\bar{\tau}\;d^* > 0$ independent of
$N$ such that $d_V(t) \le D_0 e^{-C(t - 2\bar{\tau})}$ for all $t \ge -\bar{\tau}$ and asymptotic
flocking holds. -/
theorem unconditionalFlocking {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hψ_div : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, psiRunningMin ψ r) atTop atTop)
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) :
    ∃ dStar > 0,
      (BddAbove (spaceDiameter x '' Set.Ici (-τBar)) ∧
        sSup (spaceDiameter x '' Set.Ici (-τBar)) ≤ dStar) ∧
      (∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
      0 < flockingDecayRate ψ τBar dStar ∧
      (∀ t ≥ -τBar,
        velocityDiameter v t ≤
          velStepDiameter τBar v 0 * Real.exp (-flockingDecayRate ψ τBar dStar * (t - 2 * τBar))) ∧
      ExhibitsAsymptoticFlocking τBar x v := by
  set K := influenceSupNorm ψ
  let η : ℝ → ℝ := fun r ↦
    min (Real.exp (-K * τBar) * psiRunningMin ψ r) (Real.exp (-2 * K * τBar) / τBar)
  have hη_cont : ContinuousOn η (Set.Ici 0) :=
    (continuousOn_const.mul (continuousOn_psiRunningMin hψ_cont)).inf continuousOn_const
  have hη_pos : ∀ r ≥ 0, 0 < η r := fun r hr ↦
    lt_min (mul_pos (Real.exp_pos _) (psiRunningMin_pos hr hψ_cont hψ_pos))
      (div_pos (Real.exp_pos _) hτBar)
  have hcoerc := tendsto_integral_eta_atTop hτBar hψ_cont hψ_div
  set B := (3 / Real.exp (-K * τBar)) * lyapunovFunctional ψ τBar x v (2 * τBar) + 1
  obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp hcoerc B
  set dStar := max 1 R₀
  have hdStar_pos : 0 < dStar := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hdStar_int : B ≤ ∫ r in (0 : ℝ)..dStar, η r := hR₀ dStar (le_max_right 1 R₀)
  have hbound_all : ∀ t ≥ -τBar,
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + spaceDiameter x t ≤ dStar := by
    intro t ht
    set t' := max t (2 * τBar)
    have ht'_ge : 2 * τBar ≤ t' := le_max_right t (2 * τBar)
    set R := 2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
      runningSpaceDiamMax τBar x t'
    have hR0' : 0 ≤ R := by
      dsimp only [R]
      have h1 : 0 ≤ 2 * τBar * initVelRadius τBar v :=
        mul_nonneg (mul_nonneg (by norm_num) hτBar.le) (initVelRadius_nonneg τBar v)
      have h2 : 0 ≤ 4 * initPosBound τBar x := mul_nonneg (by norm_num) (initPosBound_nonneg τBar x)
      linarith [runningSpaceDiamMax_nonneg τBar x t']
    have hL_le := lyapunovFunctional_le_two_mul hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol ht'_ge
    have hD_nonneg : 0 ≤ lyapunovVelDiam ψ τBar x v t' :=
      lyapunovVelDiam_nonneg hτBar hψ_cont hψ_pos hψ_bdd hSol.continuousOn_pos t'
    have hint_R_le : ∫ r in (0 : ℝ)..R, η r ≤
        (3 / Real.exp (-K * τBar)) * lyapunovFunctional ψ τBar x v (2 * τBar) := by
      rw [lyapunovFunctional_def] at hL_le
      have h1 : (Real.exp (-K * τBar) / 3) * ∫ r in (0 : ℝ)..R, η r ≤
          lyapunovFunctional ψ τBar x v (2 * τBar) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (div_pos (by norm_num : (0 : ℝ) < 3)
        (Real.exp_pos (-K * τBar))).le
      have hcancel : (3 / Real.exp (-K * τBar)) * (Real.exp (-K * τBar) / 3) = 1 := by
        field_simp [(Real.exp_pos (-K * τBar)).ne']
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    have hR_le_dStar : R ≤ dStar := by
      by_contra! hgt
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hη_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc
          (μ := volume) hdStar_pos.le)
        ((hη_cont.mono (fun r (hr : r ∈ Set.Icc dStar R) ↦
          Set.mem_Ici.mpr (hdStar_pos.le.trans hr.1))).intervalIntegrable_of_Icc
            (μ := volume) hgt.le)
      have htail : 0 ≤ ∫ r in dStar..R, η r :=
        intervalIntegral.integral_nonneg (μ := volume) hgt.le
          fun r hr ↦ (hη_pos r (hdStar_pos.le.trans hr.1)).le
      dsimp only [B] at hdStar_int
      linarith
    have hdx_le : spaceDiameter x t ≤ runningSpaceDiamMax τBar x t' :=
      spaceDiameter_le_runningSpaceDiamMax hSol.continuousOn_pos ⟨ht, le_max_left t (2 * τBar)⟩
    dsimp only [R] at hR_le_dStar
    linarith
  obtain ⟨hC_pos, hvel_decay⟩ := unconditionalFlocking_explicit hN hτBar hdStar_pos hτ hψ_cont
    hψ_pos hψ_bdd hSol hbound_all
  have hpos_bound : ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar := fun t ht ↦ by
    have h1 : 0 ≤ 2 * τBar * initVelRadius τBar v :=
      mul_nonneg (mul_nonneg (by norm_num) hτBar.le) (initVelRadius_nonneg τBar v)
    have h2 : 0 ≤ 4 * initPosBound τBar x := mul_nonneg (by norm_num) (initPosBound_nonneg τBar x)
    linarith [hbound_all t ht]
  have ht_tendsto : Tendsto (velocityDiameter v) atTop (nhds 0) := by
    set C := flockingDecayRate ψ τBar dStar
    have hlim_exp : Tendsto (fun t : ℝ ↦
        velStepDiameter τBar v 0 * Real.exp (-C * (t - 2 * τBar))) atTop (nhds 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -C * (t - 2 * τBar)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC_pos)
          (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Eventually.of_forall fun t ↦ velocityDiameter_nonneg v t)
      (by filter_upwards [eventually_ge_atTop (-τBar)] with t ht; exact hvel_decay t ht)
  exact ⟨dStar, hdStar_pos,
    (bddAbove_and_sSup_spaceDiameter_le_iff τBar x dStar).mpr hpos_bound,
    hpos_bound, hC_pos, hvel_decay,
    ⟨⟨dStar, hdStar_pos, hpos_bound⟩, ht_tendsto⟩⟩

/-- Corollary for nonincreasing influence functions $\psi$ on $[0, \infty)$: under the original
divergence hypothesis $\int_0^\infty \psi(r)\,dr = \infty$, unconditional flocking and exponential
velocity decay hold. -/
theorem unconditionalFlocking_of_antitone {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hψ_anti : AntitoneOn ψ (Set.Ici 0))
    (hψ_div : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, ψ r) atTop atTop)
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) :
    ∃ dStar > 0,
      (BddAbove (spaceDiameter x '' Set.Ici (-τBar)) ∧
        sSup (spaceDiameter x '' Set.Ici (-τBar)) ≤ dStar) ∧
      (∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
      0 < flockingDecayRate ψ τBar dStar ∧
      (∀ t ≥ -τBar,
        velocityDiameter v t ≤
          velStepDiameter τBar v 0 * Real.exp (-flockingDecayRate ψ τBar dStar * (t - 2 * τBar))) ∧
      ExhibitsAsymptoticFlocking τBar x v := by
  have hψ_min_div : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, psiRunningMin ψ r) atTop atTop := by
    refine hψ_div.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hR] at hr
    exact (psiRunningMin_eq_of_antitoneOn hr.1 hψ_anti).symm
  exact unconditionalFlocking hN hτBar hτ hψ_cont hψ_pos hψ_bdd hψ_min_div hSol

/-- Joint intended-domain instantiation of `unconditionalFlocking` on the concrete positive-delay
trajectory `(posDelayPos, posDelayVel)` with $\bar{\tau} = (\log 2)/3 > 0$, $\psi \equiv 1$, and
strictly positive initial velocity diameter $D_0 > 0$. -/
theorem unconditionalFlocking_posDelay_witness :
    ∃ dStar > 0,
      (BddAbove (spaceDiameter posDelayPos '' Set.Ici (-(Real.log 2 / 3))) ∧
        sSup (spaceDiameter posDelayPos '' Set.Ici (-(Real.log 2 / 3))) ≤ dStar) ∧
      (∀ t ≥ -(Real.log 2 / 3), spaceDiameter posDelayPos t ≤ dStar) ∧
      0 < flockingDecayRate (fun _ ↦ 1) (Real.log 2 / 3) dStar ∧
      (∀ t ≥ -(Real.log 2 / 3),
        velocityDiameter posDelayVel t ≤
          velStepDiameter (Real.log 2 / 3) posDelayVel 0 *
            Real.exp (-flockingDecayRate (fun _ ↦ 1) (Real.log 2 / 3) dStar *
              (t - 2 * (Real.log 2 / 3)))) ∧
      ExhibitsAsymptoticFlocking (Real.log 2 / 3) posDelayPos posDelayVel := by
  have hτ_pos : 0 < Real.log 2 / 3 :=
    div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)
  exact unconditionalFlocking_of_antitone (le_rfl : 2 ≤ 2) hτ_pos
    (fun _ _ ↦ ⟨hτ_pos.le, le_rfl⟩) continuous_const (fun _ ↦ zero_lt_one)
    (bddAbove_range_abs_of_forall_le (M := 1) fun _ ↦ by simp)
    (fun _ _ _ _ _ ↦ le_rfl)
    (by simpa [Function.id_def] using (tendsto_id : Tendsto (fun R : ℝ ↦ R) atTop atTop))
    isDelayedCuckerSmaleSol_posDelay

end MainTheorem

end Papers.arxiv_2206_11770
