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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_11770.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Necessity of Lower-Envelope Divergence and Intended-Domain Witnesses

This module establishes two complementary results for the delayed Cucker–Smale system studied in
Elisa Continelli, *Asymptotic flocking for the Cucker-Smale model with time variable time delays*
(`arXiv:2206.11770v2`):

1. **Necessity of the running-minimum hypothesis**: Theorem 1.1 of `arXiv:2206.11770v2` assumes
   lower-envelope divergence $\int_0^\infty (\min_{\sigma \in [0, r]} \psi(\sigma))\,dr = \infty$.
   When $\psi$ is only assumed to be positive, bounded, continuous, and satisfy
   $\int_0^\infty \psi(r)\,dr = \infty$ without monotonicity, a two-particle delayed Cucker–Smale
   trajectory in $\mathbb{R}^1$ with delay bound $\bar{\tau} = 1/2$ and continuous variable delay
   $\tau(t) \in [0, 1/2]$ can exhibit unbounded spatial separation $d_X(t) \to \infty$ and
   velocity diameter bounded away from zero ($d_V(t) \ge 3/2$). This proves the necessity of the
   running-minimum condition in Theorem 1.1 at the Lyapunov coercivity step.
2. **Non-degenerate intended-domain witnesses**: Explicit witnesses confirming that the hypotheses
   of Theorem 1.1 admit genuinely non-monotone globally Lipschitz positive bounded influence
   functions satisfying $\int_0^\infty \underline{\psi}(r)\,dr = \infty$, as well as nontrivial
   multi-agent solutions with strictly positive delay $\bar{\tau} = (\log 2)/3 > 0$.

## Main declarations

* **Counterexample parameters and deceleration profile**: `counterexEps`, `counterexBeta`,
  `counterexDecel`, `continuous_counterexDecel`, `counterexDecel_pos`,
  `counterexDecel_le_eighth`, `le_counterexDecel_on_peak`,
  `integral_counterexDecel_nonneg`, `integral_counterexDecel_le`.
* **Scalar trajectory and variable delay**: `counterexVelScalar`, `counterexPosScalar`,
  `counterexDelay`, `continuous_counterexDelay`, `counterexDelay_mem_Icc`,
  `strictMonoOn_sub_counterexDelay`.
* **Delayed separation and influence function**: `counterexSep`, `counterexSepInv`,
  `counterexRate`, `counterexInfluence`, `continuous_counterexInfluence`,
  `counterexInfluence_pos`, `bddAbove_counterexInfluence`,
  `tendsto_integral_counterexInfluence_atTop`, `lintegral_counterexInfluence_eq_top`.
* **Two-particle counterexample and refutation of flocking**: `counterexPos`,
  `counterexVel`, `isDelayedCuckerSmaleSol_counterex`,
  `not_exists_spaceDiameter_bound_counterex`, `not_exists_exp_vel_decay_counterex`,
  `not_exhibitsAsymptoticFlocking_counterex`,
  `exists_delayedCuckerSmale_counterexample_unrepaired`.
* **Intended-domain witnesses**: `nonMonotoneInfluence`,
  `not_antitoneOn_nonMonotoneInfluence`, `lipschitzWith_nonMonotoneInfluence`,
  `tendsto_integral_psiRunningMin_nonMonotoneInfluence`, `posDelayPos`,
  `posDelayVel`, `isDelayedCuckerSmaleSol_posDelay`,
  `velocityDiameter_posDelayVel_zero_pos`, `velStepDiameter_posDelayVel_zero_pos`,
  `posDelay_trajectory_witness`.

## Source correspondence

* `main.tex` (`arXiv:2206.11770v2`), Section 1 & Section 3:
  * `\label{uf}`, `\label{infint}`, `\label{posbound}`, `\label{vel}`, `\label{unflock}`,
    `\label{lim2}`: `exists_delayedCuckerSmale_counterexample_unrepaired`,
    `nonMonotoneInfluence`, `isDelayedCuckerSmaleSol_posDelay`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2206_11770

/-! ### 1. Deceleration Profile -/

section CounterexDecel

private lemma unitPiecewise_eq_on_Icc {f₀ : ℝ} {piece : ℕ → ℝ → ℝ}
    (h0 : piece 0 0 = f₀) (h1 : ∀ k : ℕ, piece k 1 = piece (k + 1) 0) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    (if t ≤ 0 then f₀ else piece ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))) = piece k (t - (k : ℝ)) := by
  rcases ht with ⟨hkl, hku⟩
  by_cases ht0 : t ≤ 0
  · have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith
    have hteq : t = 0 := le_antisymm ht0 (by simpa [hk0] using hkl)
    simp [hteq, hk0, h0]
  · simp only [ht0, ↓reduceIte]
    rcases eq_or_lt_of_le hku with rfl | hlt
    · have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl]; push_cast
      rw [show (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 by ring, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring,
        h1 k]
    · rw [(Nat.floor_eq_iff (le_of_not_ge ht0)).mpr ⟨hkl, hlt⟩]

private lemma continuous_unitPiecewise {f₀ : ℝ} {piece : ℕ → ℝ → ℝ}
    (hcont : ∀ k : ℕ, Continuous (piece k)) (h0 : piece 0 0 = f₀)
    (h1 : ∀ k : ℕ, piece k 1 = piece (k + 1) 0) :
    Continuous (fun t : ℝ ↦ if t ≤ 0 then f₀ else piece ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))) := by
  set g : ℝ → ℝ := fun t ↦ if t ≤ 0 then f₀ else piece ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
  have hIic : ∀ N : ℕ, ContinuousOn g (Set.Iic (N : ℝ)) := fun N ↦ by
    induction N with
    | zero =>
      refine (continuousOn_const (c := f₀)).congr fun t ht ↦ ?_
      have ht0 : t ≤ 0 := by simpa using ht
      simp only [g, ht0, ↓reduceIte]
    | succ k ih =>
      have hunion :
          Set.Iic (((k + 1 : ℕ) : ℝ)) = Set.Iic (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        ext t; simp only [Nat.cast_add, Nat.cast_one, Set.mem_Iic, Set.mem_union, Set.mem_Icc]
        exact ⟨fun h ↦ (le_total t (k : ℝ)).imp id fun hge ↦ ⟨hge, h⟩,
          by rintro (h | ⟨_, h⟩) <;> linarith⟩
      rw [hunion]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      exact ((hcont k).comp (continuous_id.sub continuous_const)).continuousOn.congr
        fun t ht ↦ unitPiecewise_eq_on_Icc h0 h1 k ht
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hxlt : x < ((⌊max x 0⌋₊ + 1 : ℕ) : ℝ) :=
    (le_max_left x 0).trans_lt (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (max x 0))
  exact (hIic (⌊max x 0⌋₊ + 1)).continuousAt (Iic_mem_nhds hxlt)

/-- Spike width parameter $\varepsilon_k = \frac{1}{4(k + 1)^2}$ on $[k, k + 1]$. -/
noncomputable def counterexEps (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1) ^ 2)

/-- Definitional expansion of `counterexEps`. -/
theorem counterexEps_def (k : ℕ) : counterexEps k = 1 / (4 * ((k : ℝ) + 1) ^ 2) := rfl

/-- Strict positivity $0 < \varepsilon_k$ of the spike width parameter. -/
theorem counterexEps_pos (k : ℕ) : 0 < counterexEps k := by rw [counterexEps_def]; positivity

/-- Uniform upper bound $\varepsilon_k \le 1/4$. -/
theorem counterexEps_le_quarter (k : ℕ) : counterexEps k ≤ 1 / 4 := by
  rw [counterexEps_def]
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- Baseline deceleration level $\beta_k = \frac{1}{32(k + 1)^2}$ at $t = k$. -/
noncomputable def counterexBeta (k : ℕ) : ℝ := 1 / (32 * ((k : ℝ) + 1) ^ 2)

/-- Definitional expansion of `counterexBeta`. -/
theorem counterexBeta_def (k : ℕ) : counterexBeta k = 1 / (32 * ((k : ℝ) + 1) ^ 2) := rfl

/-- Strict positivity $0 < \beta_k$ of the baseline deceleration level. -/
theorem counterexBeta_pos (k : ℕ) : 0 < counterexBeta k := by rw [counterexBeta_def]; positivity

/-- Uniform upper bound $\beta_k \le 1/32$. -/
theorem counterexBeta_le (k : ℕ) : counterexBeta k ≤ 1 / 32 := by
  rw [counterexBeta_def]
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private noncomputable def decelPiece (k : ℕ) (u : ℝ) : ℝ :=
  if u ≤ counterexEps k / 2 then
    counterexBeta k + (1 / 8 - counterexBeta k) * (2 * u / counterexEps k)
  else if u ≤ counterexEps k then
    1 / 8 - (1 / 8 - counterexBeta (k + 1)) * (2 * (u - counterexEps k / 2) / counterexEps k)
  else counterexBeta (k + 1)

private lemma continuous_decelPiece (k : ℕ) : Continuous (decelPiece k) := by
  have hε : counterexEps k ≠ 0 := (counterexEps_pos k).ne'
  have hinner : Continuous (fun u : ℝ ↦
      if u ≤ counterexEps k then
        1 / 8 - (1 / 8 - counterexBeta (k + 1)) * (2 * (u - counterexEps k / 2) / counterexEps k)
      else counterexBeta (k + 1)) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      fun u hu ↦ ?_
    rw [hu, show counterexEps k - counterexEps k / 2 = counterexEps k / 2 by ring,
      show 2 * (counterexEps k / 2) / counterexEps k = 1 by field_simp]
    ring
  refine Continuous.if_le (by fun_prop) hinner continuous_id continuous_const fun u hu ↦ ?_
  have hle : counterexEps k / 2 ≤ counterexEps k := by linarith [counterexEps_pos k]
  simp only [hu, hle, ↓reduceIte]
  field_simp; ring

/-- Piecewise-linear positive deceleration profile $w(t)$ with narrow spikes of height $1/8$ on
$[k, k + \varepsilon_k]$ and summable total integral on $[-1/2, \infty)$. -/
noncomputable def counterexDecel (t : ℝ) : ℝ :=
  if t ≤ 0 then counterexBeta 0
  else
    let k := ⌊t⌋₊
    let u := t - (k : ℝ)
    if u ≤ counterexEps k / 2 then
      counterexBeta k + (1 / 8 - counterexBeta k) * (2 * u / counterexEps k)
    else if u ≤ counterexEps k then
      1 / 8 - (1 / 8 - counterexBeta (k + 1)) * (2 * (u - counterexEps k / 2) / counterexEps k)
    else counterexBeta (k + 1)

/-- Definitional expansion of `counterexDecel`. -/
theorem counterexDecel_def (t : ℝ) :
    counterexDecel t =
      if t ≤ 0 then counterexBeta 0
      else
        let k := ⌊t⌋₊
        let u := t - (k : ℝ)
        if u ≤ counterexEps k / 2 then
          counterexBeta k + (1 / 8 - counterexBeta k) * (2 * u / counterexEps k)
        else if u ≤ counterexEps k then
          1 / 8 - (1 / 8 - counterexBeta (k + 1)) *
            (2 * (u - counterexEps k / 2) / counterexEps k)
        else counterexBeta (k + 1) := rfl

private lemma decelPiece_zero_zero : decelPiece 0 0 = counterexBeta 0 := by
  have hle : (0 : ℝ) ≤ counterexEps 0 / 2 := by positivity [counterexEps_pos 0]
  simp [decelPiece, hle]

private lemma decelPiece_one_eq_succ_zero (k : ℕ) : decelPiece k 1 = decelPiece (k + 1) 0 := by
  have hεk := counterexEps_le_quarter k
  have hnot1 : ¬ (1 : ℝ) ≤ counterexEps k / 2 := by linarith
  have hnot2 : ¬ (1 : ℝ) ≤ counterexEps k := by linarith
  have hle0 : (0 : ℝ) ≤ counterexEps (k + 1) / 2 := by positivity [counterexEps_pos (k + 1)]
  simp [decelPiece, hnot1, hnot2, hle0]

private lemma counterexDecel_eq_decelPiece (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    counterexDecel t = decelPiece k (t - (k : ℝ)) :=
  unitPiecewise_eq_on_Icc decelPiece_zero_zero decelPiece_one_eq_succ_zero k ht

/-- Global continuity of the deceleration profile `counterexDecel`. -/
theorem continuous_counterexDecel : Continuous counterexDecel :=
  continuous_unitPiecewise continuous_decelPiece decelPiece_zero_zero decelPiece_one_eq_succ_zero

private lemma decelPiece_bounds (k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    0 < decelPiece k u ∧ decelPiece k u ≤ 1 / 8 := by
  have hε := counterexEps_pos k
  have hβk_pos := counterexBeta_pos k
  have hβk_le := counterexBeta_le k
  have hβk1_pos := counterexBeta_pos (k + 1)
  have hβk1_le := counterexBeta_le (k + 1)
  simp only [decelPiece]
  split_ifs with h1 h2
  · have hq0 : 0 ≤ 2 * u / counterexEps k := div_nonneg (by linarith) hε.le
    have hq1 : 2 * u / counterexEps k ≤ 1 := (div_le_one hε).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · have hq0 : 0 ≤ 2 * (u - counterexEps k / 2) / counterexEps k :=
      div_nonneg (by linarith) hε.le
    have hq1 : 2 * (u - counterexEps k / 2) / counterexEps k ≤ 1 :=
      (div_le_one hε).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨hβk1_pos, by linarith⟩

/-- Strict positivity $0 < w(t)$ of `counterexDecel` at every time $t \in \mathbb{R}$. -/
theorem counterexDecel_pos (t : ℝ) : 0 < counterexDecel t := by
  by_cases ht : t ≤ 0
  · simp only [counterexDecel_def, ht, ↓reduceIte]; exact counterexBeta_pos 0
  · have hmem : t ∈ Set.Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) :=
      ⟨Nat.floor_le (le_of_not_ge ht), (Nat.lt_floor_add_one t).le⟩
    rw [counterexDecel_eq_decelPiece ⌊t⌋₊ hmem]
    exact (decelPiece_bounds ⌊t⌋₊ (sub_nonneg.mpr hmem.1)).1

/-- Uniform upper bound $w(t) \le 1/8$ on `counterexDecel`. -/
theorem counterexDecel_le_eighth (t : ℝ) : counterexDecel t ≤ 1 / 8 := by
  by_cases ht : t ≤ 0
  · simp only [counterexDecel_def, ht, ↓reduceIte]; linarith [counterexBeta_le 0]
  · have hmem : t ∈ Set.Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) :=
      ⟨Nat.floor_le (le_of_not_ge ht), (Nat.lt_floor_add_one t).le⟩
    rw [counterexDecel_eq_decelPiece ⌊t⌋₊ hmem]
    exact (decelPiece_bounds ⌊t⌋₊ (sub_nonneg.mpr hmem.1)).2

/-- Lower bound $w(t) \ge 1/16$ on the middle half $[k + \varepsilon_k/4, k + 3\varepsilon_k/4]$
of the $k$-th spike. -/
theorem le_counterexDecel_on_peak (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) + counterexEps k / 4) ((k : ℝ) + 3 * counterexEps k / 4)) :
    1 / 16 ≤ counterexDecel t := by
  have hε := counterexEps_pos k
  have hε_q := counterexEps_le_quarter k
  rw [counterexDecel_eq_decelPiece k ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp only [decelPiece]
  split_ifs with h1 h2
  · have hq : 1 / 2 ≤ 2 * (t - (k : ℝ)) / counterexEps k :=
      (le_div_iff₀ hε).mpr (by linarith [ht.1])
    nlinarith [counterexBeta_pos k, counterexBeta_le k]
  · have hq : 2 * (t - (k : ℝ) - counterexEps k / 2) / counterexEps k ≤ 1 / 2 :=
      (div_le_iff₀ hε).mpr (by linarith [ht.2])
    nlinarith [counterexBeta_pos (k + 1), counterexBeta_le (k + 1)]
  · linarith [ht.2]

/-- Nonnegativity of $\int_{-1/2}^t w(s)\,ds$ for $t \ge -1/2$. -/
theorem integral_counterexDecel_nonneg {t : ℝ} (ht : -1 / 2 ≤ t) :
    0 ≤ ∫ s in (-1 / 2 : ℝ)..t, counterexDecel s :=
  intervalIntegral.integral_nonneg ht fun s _ ↦ (counterexDecel_pos s).le

private lemma integral_counterexDecel_unit_le (k : ℕ) :
    (∫ s in (k : ℝ)..((k : ℝ) + 1), counterexDecel s) ≤
      (1 / 8) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  have hε_pos := counterexEps_pos k
  have hε_le := counterexEps_le_quarter k
  have hint1 :=
    continuous_counterexDecel.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + counterexEps k)
  have hint2 :=
    continuous_counterexDecel.intervalIntegrable (μ := volume) ((k : ℝ) + counterexEps k)
      ((k : ℝ) + 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hb1 : (∫ s in (k : ℝ)..((k : ℝ) + counterexEps k), counterexDecel s) ≤
      (1 / 8) * counterexEps k := by
    calc
      (∫ s in (k : ℝ)..((k : ℝ) + counterexEps k), counterexDecel s)
          ≤ ∫ _s in (k : ℝ)..((k : ℝ) + counterexEps k), (1 / 8 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) hint1 intervalIntegrable_const
          fun s _ ↦ counterexDecel_le_eighth s
      _ = (1 / 8) * counterexEps k := by simp [mul_comm]
  have hb2 : (∫ s in ((k : ℝ) + counterexEps k)..((k : ℝ) + 1), counterexDecel s) ≤
      counterexBeta (k + 1) := by
    calc
      (∫ s in ((k : ℝ) + counterexEps k)..((k : ℝ) + 1), counterexDecel s)
          ≤ ∫ _s in ((k : ℝ) + counterexEps k)..((k : ℝ) + 1), counterexBeta (k + 1) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const
          fun s hs ↦ ?_
        rw [counterexDecel_eq_decelPiece k ⟨by linarith [hs.1], hs.2⟩]
        simp only [decelPiece]
        split_ifs with h1 h2
        · linarith [hs.1]
        · have heq : s - (k : ℝ) = counterexEps k := le_antisymm h2 (by linarith [hs.1])
          rw [heq, show counterexEps k - counterexEps k / 2 = counterexEps k / 2 by ring,
            show 2 * (counterexEps k / 2) / counterexEps k = 1 by field_simp [hε_pos.ne']]
          linarith
        · exact le_rfl
      _ = (1 - counterexEps k) * counterexBeta (k + 1) := by
        simp [show (k : ℝ) + 1 - ((k : ℝ) + counterexEps k) = 1 - counterexEps k by ring]
      _ ≤ counterexBeta (k + 1) := by nlinarith [counterexBeta_pos (k + 1)]
  have hsum : (1 / 8) * counterexEps k + counterexBeta (k + 1) ≤
      (1 / 16) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h1 : (1 / 8) * counterexEps k = (1 / 32) * (1 / ((k : ℝ) + 1) ^ 2) := by
      rw [counterexEps_def]; field_simp [hk_ne]; ring
    have h2 : counterexBeta (k + 1) ≤ (1 / 32) * (1 / ((k : ℝ) + 1) ^ 2) := by
      have heq32 : (1 / 32 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) = 1 / (32 * ((k : ℝ) + 1) ^ 2) := by
        field_simp [hk_ne]
      rw [counterexBeta_def, heq32]
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have htel : 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    rw [show 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

private lemma integral_counterexDecel_zero_to_nat (N : ℕ) :
    (∫ s in (0 : ℝ)..(N : ℝ), counterexDecel s) ≤ (1 / 8) * (1 - 1 / ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_counterexDecel.intervalIntegrable (μ := volume) 0 (k : ℝ))
      (continuous_counterexDecel.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1))
    rw [Nat.cast_add, Nat.cast_one, ← hsplit,
      show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith [integral_counterexDecel_unit_le k]

/-- Uniform total deceleration bound $\int_{-1/2}^t w(s)\,ds \le 9/64$. -/
theorem integral_counterexDecel_le (t : ℝ) :
    (∫ s in (-1 / 2 : ℝ)..t, counterexDecel s) ≤ 9 / 64 := by
  let N : ℕ := ⌊max t 0⌋₊ + 1
  have htN : t ≤ (N : ℝ) :=
    (le_max_left t 0).trans (by simpa [N, Nat.cast_add] using (Nat.lt_floor_add_one (max t 0)).le)
  have hmono : (∫ s in (-1 / 2 : ℝ)..t, counterexDecel s) ≤
      ∫ s in (-1 / 2 : ℝ)..(N : ℝ), counterexDecel s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_counterexDecel.intervalIntegrable (μ := volume) (-1 / 2) t)
      (continuous_counterexDecel.intervalIntegrable (μ := volume) t (N : ℝ))]
    have hnonneg : 0 ≤ ∫ s in t..(N : ℝ), counterexDecel s :=
      intervalIntegral.integral_nonneg htN fun s _ ↦ (counterexDecel_pos s).le
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_counterexDecel.intervalIntegrable (μ := volume) (-1 / 2) 0)
    (continuous_counterexDecel.intervalIntegrable (μ := volume) 0 (N : ℝ))
  have hinit : (∫ s in (-1 / 2 : ℝ)..0, counterexDecel s) = 1 / 64 := by
    have heq : Set.EqOn counterexDecel (fun _ ↦ counterexBeta 0) (Set.uIcc (-1 / 2 : ℝ) 0) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hs
        simp [counterexDecel_def, hs.2]
    rw [intervalIntegral.integral_congr heq]
    norm_num [counterexBeta_def]
  have hpos : 0 ≤ (1 / 8 : ℝ) * (1 / ((N : ℝ) + 1)) := by positivity
  linarith [integral_counterexDecel_zero_to_nat N]

end CounterexDecel

/-! ### 2. Scalar Trajectory and Continuous Variable Delay -/

section ScalarTrajectoryAndDelay

/-- Scalar velocity trajectory $v_1(t) := 1 - \int_{-1/2}^t w(s)\,ds$. -/
noncomputable def counterexVelScalar (t : ℝ) : ℝ :=
  1 - ∫ s in (-1 / 2 : ℝ)..t, counterexDecel s

/-- Definitional expansion of `counterexVelScalar`. -/
theorem counterexVelScalar_def (t : ℝ) :
    counterexVelScalar t = 1 - ∫ s in (-1 / 2 : ℝ)..t, counterexDecel s := rfl

/-- Time derivative $v_1'(t) = -w(t)$ of the scalar velocity trajectory. -/
theorem hasDerivAt_counterexVelScalar (t : ℝ) :
    HasDerivAt counterexVelScalar (-counterexDecel t) t :=
  (intervalIntegral.integral_hasDerivAt_right
    (continuous_counterexDecel.intervalIntegrable (μ := volume) (-1 / 2) t)
    (continuous_counterexDecel.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_counterexDecel.continuousAt).const_sub 1

/-- Global continuity of `counterexVelScalar`. -/
theorem continuous_counterexVelScalar : Continuous counterexVelScalar :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_counterexVelScalar t).continuousAt

/-- Uniform velocity bounds $3/4 \le v_1(t) \le 1$ on $[-1/2, \infty)$. -/
theorem counterexVelScalar_bounds {t : ℝ} (ht : -1 / 2 ≤ t) :
    3 / 4 ≤ counterexVelScalar t ∧ counterexVelScalar t ≤ 1 := by
  rw [counterexVelScalar_def]
  exact ⟨by linarith [integral_counterexDecel_le t],
    by linarith [integral_counterexDecel_nonneg ht]⟩

/-- Scalar position trajectory $x_1(t) := 1 + \int_0^t v_1(s)\,ds$. -/
noncomputable def counterexPosScalar (t : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..t, counterexVelScalar s

/-- Definitional expansion of `counterexPosScalar`. -/
theorem counterexPosScalar_def (t : ℝ) :
    counterexPosScalar t = 1 + ∫ s in (0 : ℝ)..t, counterexVelScalar s := rfl

/-- Time derivative $x_1'(t) = v_1(t)$ of the scalar position trajectory. -/
theorem hasDerivAt_counterexPosScalar (t : ℝ) :
    HasDerivAt counterexPosScalar (counterexVelScalar t) t :=
  (intervalIntegral.integral_hasDerivAt_right
    (continuous_counterexVelScalar.intervalIntegrable (μ := volume) 0 t)
    (continuous_counterexVelScalar.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_counterexVelScalar.continuousAt).const_add 1

/-- Global continuity of `counterexPosScalar`. -/
theorem continuous_counterexPosScalar : Continuous counterexPosScalar :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_counterexPosScalar t).continuousAt

/-- Strict monotonicity of $x_1$ on $[-1/2, \infty)$. -/
theorem strictMonoOn_counterexPosScalar : StrictMonoOn counterexPosScalar (Set.Ici (-1 / 2)) := by
  intro a ha b hb hab
  rw [counterexPosScalar_def, counterexPosScalar_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_counterexVelScalar.intervalIntegrable (μ := volume) 0 a)
    (continuous_counterexVelScalar.intervalIntegrable (μ := volume) a b)
  have hpos : 0 < ∫ s in a..b, counterexVelScalar s := by
    calc
      (0 : ℝ) < (b - a) * (3 / 4) := by linarith [Set.mem_Ici.mp hb]
      _ = ∫ _s in a..b, (3 / 4 : ℝ) := by simp; ring
      _ ≤ ∫ s in a..b, counterexVelScalar s :=
        intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (continuous_counterexVelScalar.intervalIntegrable (μ := volume) a b)
          fun s hs ↦ (counterexVelScalar_bounds (ha.trans hs.1)).1
  linarith

/-- Initial position lower bound $x_1(-1/2) \ge 1/2$. -/
theorem half_le_counterexPosScalar_neg_half : 1 / 2 ≤ counterexPosScalar (-1 / 2) := by
  rw [counterexPosScalar_def, intervalIntegral.integral_symm]
  have hle : (∫ s in (-1 / 2 : ℝ)..0, counterexVelScalar s) ≤ 1 / 2 := by
    calc
      (∫ s in (-1 / 2 : ℝ)..0, counterexVelScalar s)
          ≤ ∫ _s in (-1 / 2 : ℝ)..0, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (continuous_counterexVelScalar.intervalIntegrable (μ := volume) (-1 / 2) 0)
          intervalIntegrable_const fun s hs ↦ (counterexVelScalar_bounds hs.1).2
      _ = 1 / 2 := by norm_num
  linarith

@[simp]
theorem counterexPosScalar_zero : counterexPosScalar 0 = 1 := by simp [counterexPosScalar_def]

/-- Linear growth lower bound $x_1(t) \ge 1 + \frac{3}{4} t$ for $t \ge 0$. -/
theorem le_counterexPosScalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 + (3 / 4) * t ≤ counterexPosScalar t := by
  rw [counterexPosScalar_def]
  have hle : (3 / 4) * t ≤ ∫ s in (0 : ℝ)..t, counterexVelScalar s := by
    calc
      (3 / 4) * t = ∫ _s in (0 : ℝ)..t, (3 / 4 : ℝ) := by simp; ring
      _ ≤ ∫ s in (0 : ℝ)..t, counterexVelScalar s :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (continuous_counterexVelScalar.intervalIntegrable (μ := volume) 0 t)
          fun s hs ↦ (counterexVelScalar_bounds (by linarith [hs.1])).1
  linarith

private noncomputable def delayPiece (k : ℕ) (u : ℝ) : ℝ :=
  if u ≤ counterexEps k then (1 / 2) * (counterexEps k - u) / counterexEps k
  else (1 / 2) * (u - counterexEps k) / (1 - counterexEps k)

private lemma continuous_delayPiece (k : ℕ) : Continuous (delayPiece k) :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ hu ↦ by
    simp [hu]

private lemma delayPiece_zero_zero : delayPiece 0 0 = 1 / 2 := by
  have hε := counterexEps_pos 0
  simp only [delayPiece, hε.le, ↓reduceIte, sub_zero]; field_simp [hε.ne']

private lemma delayPiece_one_eq_succ_zero (k : ℕ) : delayPiece k 1 = delayPiece (k + 1) 0 := by
  have hεk := counterexEps_le_quarter k
  have hnot : ¬ (1 : ℝ) ≤ counterexEps k := by linarith
  have h1m : 1 - counterexEps k ≠ 0 := by linarith
  have hεk1 := counterexEps_pos (k + 1)
  simp only [delayPiece, hnot, ↓reduceIte, hεk1.le, sub_zero]; field_simp [h1m, hεk1.ne']

/-- Continuous sawtooth variable time delay $\tau(t) \in [0, 1/2]$ dropping from $1/2$ to $0$ on
$[k, k + \varepsilon_k]$ and returning linearly to $1/2$ on $[k + \varepsilon_k, k + 1]$. -/
noncomputable def counterexDelay (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 / 2
  else
    let k := ⌊t⌋₊
    let u := t - (k : ℝ)
    if u ≤ counterexEps k then (1 / 2) * (counterexEps k - u) / counterexEps k
    else (1 / 2) * (u - counterexEps k) / (1 - counterexEps k)

/-- Definitional expansion of `counterexDelay`. -/
theorem counterexDelay_def (t : ℝ) :
    counterexDelay t =
      if t ≤ 0 then 1 / 2
      else
        let k := ⌊t⌋₊
        let u := t - (k : ℝ)
        if u ≤ counterexEps k then (1 / 2) * (counterexEps k - u) / counterexEps k
        else (1 / 2) * (u - counterexEps k) / (1 - counterexEps k) := rfl

private lemma counterexDelay_eq_delayPiece (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    counterexDelay t = delayPiece k (t - (k : ℝ)) :=
  unitPiecewise_eq_on_Icc delayPiece_zero_zero delayPiece_one_eq_succ_zero k ht

/-- Global continuity of the variable delay `counterexDelay`. -/
theorem continuous_counterexDelay : Continuous counterexDelay :=
  continuous_unitPiecewise continuous_delayPiece delayPiece_zero_zero delayPiece_one_eq_succ_zero

/-- Delay range condition $\tau(t) \in [0, 1/2]$ for all $t \ge 0$. -/
theorem counterexDelay_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    counterexDelay t ∈ Set.Icc 0 (1 / 2) := by
  have hmem : t ∈ Set.Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) :=
    ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  rw [counterexDelay_eq_delayPiece ⌊t⌋₊ hmem]
  have hε_pos := counterexEps_pos ⌊t⌋₊
  have hε_le := counterexEps_le_quarter ⌊t⌋₊
  simp only [delayPiece, Set.mem_Icc]
  split_ifs with hle
  · exact ⟨div_nonneg (by linarith) hε_pos.le, (div_le_iff₀ hε_pos).mpr (by linarith [hmem.1])⟩
  · have h1m : 0 < 1 - counterexEps ⌊t⌋₊ := by linarith
    exact ⟨div_nonneg (by linarith) h1m.le, (div_le_iff₀ h1m).mpr (by linarith [hmem.2])⟩

private lemma strictMonoOn_sub_delay_unit (k : ℕ) :
    StrictMonoOn (fun t ↦ t - counterexDelay t) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  have hε_pos := counterexEps_pos k
  have hε_le := counterexEps_le_quarter k
  have hleft : StrictMonoOn (fun t ↦ t - counterexDelay t)
      (Set.Icc (k : ℝ) ((k : ℝ) + counterexEps k)) := fun a ha b hb hab ↦ by
    dsimp only
    rw [counterexDelay_eq_delayPiece k ⟨ha.1, by linarith [ha.2]⟩,
      counterexDelay_eq_delayPiece k ⟨hb.1, by linarith [hb.2]⟩]
    have hua : a - (k : ℝ) ≤ counterexEps k := by linarith [ha.2]
    have hub : b - (k : ℝ) ≤ counterexEps k := by linarith [hb.2]
    simp only [delayPiece, hua, hub, ↓reduceIte]
    have htau_ge : (1 / 2) * (counterexEps k - (b - (k : ℝ))) / counterexEps k ≤
        (1 / 2) * (counterexEps k - (a - (k : ℝ))) / counterexEps k :=
      div_le_div_of_nonneg_right (by linarith) hε_pos.le
    linarith
  have hright : StrictMonoOn (fun t ↦ t - counterexDelay t)
      (Set.Icc ((k : ℝ) + counterexEps k) ((k : ℝ) + 1)) := fun a ha b hb hab ↦ by
    dsimp only
    rw [counterexDelay_eq_delayPiece k ⟨by linarith [ha.1], ha.2⟩,
      counterexDelay_eq_delayPiece k ⟨by linarith [hb.1], hb.2⟩]
    have hval : ∀ x : ℝ, (k : ℝ) + counterexEps k ≤ x →
        delayPiece k (x - (k : ℝ)) =
          (1 / 2) * (x - (k : ℝ) - counterexEps k) / (1 - counterexEps k) := fun x hx ↦ by
      simp only [delayPiece]
      split_ifs with hle
      · simp [le_antisymm hle (by linarith)]
      · rfl
    rw [hval a ha.1, hval b hb.1]
    have h1m : 0 < 1 - counterexEps k := by linarith
    have hdiff : (b - (1 / 2) * (b - (k : ℝ) - counterexEps k) / (1 - counterexEps k)) -
        (a - (1 / 2) * (a - (k : ℝ) - counterexEps k) / (1 - counterexEps k)) =
        (b - a) * (1 - 2 * counterexEps k) / (2 * (1 - counterexEps k)) := by
      field_simp [h1m.ne']; ring
    have hpos : 0 < (b - a) * (1 - 2 * counterexEps k) / (2 * (1 - counterexEps k)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  intro a ha b hb hab
  rcases le_or_gt b ((k : ℝ) + counterexEps k) with hbm | hbm
  · exact hleft ⟨ha.1, hab.le.trans hbm⟩ ⟨hb.1, hbm⟩ hab
  · rcases le_or_gt ((k : ℝ) + counterexEps k) a with hma | hma
    · exact hright ⟨hma, ha.2⟩ ⟨hbm.le, hb.2⟩ hab
    · exact (hleft ⟨ha.1, hma.le⟩ ⟨by linarith, le_rfl⟩ hma).trans
        (hright ⟨le_rfl, by linarith⟩ ⟨hbm.le, hb.2⟩ hbm)

/-- Strict monotonicity of the delayed time argument $t \mapsto t - \tau(t)$ on $[0, \infty)$. -/
theorem strictMonoOn_sub_counterexDelay :
    StrictMonoOn (fun t ↦ t - counterexDelay t) (Set.Ici 0) := by
  have hIcc : ∀ N : ℕ, StrictMonoOn (fun t ↦ t - counterexDelay t) (Set.Icc 0 (N : ℝ)) := fun N ↦ by
    induction N with
    | zero =>
      intro a ha b hb hab
      simp only [Nat.cast_zero, Set.mem_Icc] at ha hb
      linarith
    | succ k ih =>
      intro a ha b hb hab
      rw [Nat.cast_add, Nat.cast_one] at ha hb
      rcases le_or_gt b (k : ℝ) with hbk | hbk
      · exact ih ⟨ha.1, hab.le.trans hbk⟩ ⟨hb.1, hbk⟩ hab
      · rcases le_or_gt (k : ℝ) a with hka | hka
        · exact strictMonoOn_sub_delay_unit k ⟨hka, ha.2⟩ ⟨hbk.le, hb.2⟩ hab
        · exact (ih ⟨ha.1, hka.le⟩ ⟨Nat.cast_nonneg k, le_rfl⟩ hka).trans
            (strictMonoOn_sub_delay_unit k ⟨le_rfl, by linarith⟩ ⟨hbk.le, hb.2⟩ hbk)
  intro a ha b hb hab
  have hbN : b ≤ ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add] using (Nat.lt_floor_add_one b).le
  exact hIcc (⌊b⌋₊ + 1) ⟨ha, hab.le.trans hbN⟩ ⟨hb, hbN⟩ hab

end ScalarTrajectoryAndDelay

/-! ### 3. Delayed Separation, Continuous Inverse, and Divergent Influence -/

section SeparationAndInfluence

/-- Delayed two-particle scalar separation $y(t) := x_1(t) + x_1(t - \tau(t))$. -/
noncomputable def counterexSep (t : ℝ) : ℝ :=
  counterexPosScalar t + counterexPosScalar (t - counterexDelay t)

/-- Definitional expansion of `counterexSep`. -/
theorem counterexSep_def (t : ℝ) :
    counterexSep t = counterexPosScalar t + counterexPosScalar (t - counterexDelay t) := rfl

/-- Global continuity of `counterexSep`. -/
theorem continuous_counterexSep : Continuous counterexSep :=
  continuous_counterexPosScalar.add
    (continuous_counterexPosScalar.comp (continuous_id.sub continuous_counterexDelay))

/-- Strict monotonicity of the delayed separation $y(t)$ on $[0, \infty)$. -/
theorem strictMonoOn_counterexSep : StrictMonoOn counterexSep (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  exact add_lt_add
    (strictMonoOn_counterexPosScalar (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) hab)
    (strictMonoOn_counterexPosScalar
      (Set.mem_Ici.mpr (by linarith [(counterexDelay_mem_Icc ha0).2]))
      (Set.mem_Ici.mpr (by linarith [(counterexDelay_mem_Icc hb0).2]))
      (strictMonoOn_sub_counterexDelay ha hb hab))

/-- Initial delayed separation lower bound $y(0) \ge 3/2$. -/
theorem three_halves_le_counterexSep_zero : 3 / 2 ≤ counterexSep 0 := by
  simp only [counterexSep_def, counterexPosScalar_zero, counterexDelay_def, le_rfl, ↓reduceIte,
    zero_sub]
  linarith [half_le_counterexPosScalar_neg_half]

/-- Strict positivity $0 < y(0)$ of the initial delayed separation. -/
theorem counterexSep_zero_pos : 0 < counterexSep 0 := by
  linarith [three_halves_le_counterexSep_zero]

/-- Divergence $\lim_{t \to \infty} y(t) = \infty$ of the delayed separation. -/
theorem tendsto_counterexSep_atTop : Filter.Tendsto counterexSep Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 1 (2 * B), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 (2 * B)).trans ht
  have ht0 : 0 ≤ t := by linarith
  have hdelay : 0 ≤ t - counterexDelay t := by linarith [(counterexDelay_mem_Icc ht0).2]
  rw [counterexSep_def]
  linarith [le_counterexPosScalar_of_nonneg ht0, le_counterexPosScalar_of_nonneg hdelay,
    le_max_right 1 (2 * B)]

private lemma exists_counterexSep_eq {r : ℝ} (hr : counterexSep 0 ≤ r) :
    ∃ t ∈ Set.Ici (0 : ℝ), counterexSep t = r := by
  have himg := continuous_counterexSep.continuousOn.image_Ici_of_monotoneOn
    strictMonoOn_counterexSep.monotoneOn tendsto_counterexSep_atTop
  have hmem : r ∈ counterexSep '' Set.Ici 0 := himg.symm ▸ hr
  rcases hmem with ⟨t, ht, htr⟩
  exact ⟨t, ht, htr⟩

/-- Global strictly increasing continuous extension of the right-inverse of `counterexSep` from
$[y(0), \infty)$ to $\mathbb{R}$. -/
noncomputable def counterexSepInv (r : ℝ) : ℝ :=
  if r ≤ counterexSep 0 then r - counterexSep 0 else Function.invFunOn counterexSep (Set.Ici 0) r

/-- Definitional expansion of `counterexSepInv`. -/
theorem counterexSepInv_def (r : ℝ) :
    counterexSepInv r =
      if r ≤ counterexSep 0 then r - counterexSep 0
      else Function.invFunOn counterexSep (Set.Ici 0) r := rfl

/-- Right-inverse identity $y(y^{-1}(r)) = r$ and nonnegativity $0 \le y^{-1}(r)$ for
$r \ge y(0)$. -/
theorem counterexSep_apply_counterexSepInv {r : ℝ} (hr : counterexSep 0 ≤ r) :
    counterexSep (counterexSepInv r) = r ∧ 0 ≤ counterexSepInv r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [counterexSepInv]
  · have hnot : ¬ r ≤ counterexSep 0 := not_le.mpr hlt
    simp only [counterexSepInv, hnot, ↓reduceIte]
    exact (Function.invFunOn_pos (exists_counterexSep_eq hr)).symm

/-- Left-inverse identity $y^{-1}(y(t)) = t$ for all $t \ge 0$. -/
theorem counterexSepInv_apply_counterexSep {t : ℝ} (ht : 0 ≤ t) :
    counterexSepInv (counterexSep t) = t := by
  obtain ⟨heq, hnonneg⟩ := counterexSep_apply_counterexSepInv
    (strictMonoOn_counterexSep.monotoneOn le_rfl ht ht)
  exact strictMonoOn_counterexSep.injOn hnonneg ht heq

private lemma strictMono_counterexSepInv : StrictMono counterexSepInv := by
  intro r₁ r₂ hlt
  by_cases h1 : counterexSep 0 ≤ r₁
  · obtain ⟨heq1, ht1⟩ := counterexSep_apply_counterexSepInv h1
    obtain ⟨heq2, ht2⟩ := counterexSep_apply_counterexSepInv (h1.trans hlt.le)
    by_contra! hge
    linarith [strictMonoOn_counterexSep.monotoneOn ht2 ht1 hge]
  · have hle1 : r₁ ≤ counterexSep 0 := le_of_not_ge h1
    by_cases h2 : counterexSep 0 ≤ r₂
    · have hneg : counterexSepInv r₁ < 0 := by
        simp only [counterexSepInv, hle1, ↓reduceIte]; linarith
      exact hneg.trans_le (counterexSep_apply_counterexSepInv h2).2
    · have hle2 : r₂ ≤ counterexSep 0 := le_of_not_ge h2
      simp only [counterexSepInv, hle1, hle2, ↓reduceIte]; linarith

private lemma surjective_counterexSepInv : Function.Surjective counterexSepInv := fun t ↦ by
  rcases le_or_gt 0 t with ht | ht
  · exact ⟨counterexSep t, counterexSepInv_apply_counterexSep ht⟩
  · refine ⟨t + counterexSep 0, ?_⟩
    have hle : t + counterexSep 0 ≤ counterexSep 0 := by linarith
    simp [counterexSepInv, hle]

private lemma continuous_counterexSepInv : Continuous counterexSepInv :=
  strictMono_counterexSepInv.monotone.continuous_of_surjective surjective_counterexSepInv

/-- Continuity of the right-inverse `counterexSepInv` on $[y(0), \infty)$. -/
theorem continuousOn_counterexSepInv :
    ContinuousOn counterexSepInv (Set.Ici (counterexSep 0)) :=
  continuous_counterexSepInv.continuousOn

/-- Effective interaction rate $\rho(t) := \frac{w(t)}{v_1(t) + v_1(t - \tau(t))}$. -/
noncomputable def counterexRate (t : ℝ) : ℝ :=
  counterexDecel t / (counterexVelScalar t + counterexVelScalar (t - counterexDelay t))

/-- Definitional expansion of `counterexRate`. -/
theorem counterexRate_def (t : ℝ) :
    counterexRate t =
      counterexDecel t / (counterexVelScalar t + counterexVelScalar (t - counterexDelay t)) := rfl

private lemma counterexRate_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < counterexRate t ∧ counterexRate t ≤ 1 / 12 := by
  rw [counterexRate_def]
  have hv1 := counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)
  have hv2 := counterexVelScalar_bounds
    (by linarith [(counterexDelay_mem_Icc ht).2] : -1 / 2 ≤ t - counterexDelay t)
  refine ⟨div_pos (counterexDecel_pos t) (by linarith), ?_⟩
  calc
    counterexDecel t / (counterexVelScalar t + counterexVelScalar (t - counterexDelay t))
        ≤ (1 / 8) / (3 / 2) :=
      div_le_div₀ (by norm_num) (counterexDecel_le_eighth t) (by norm_num) (by linarith)
    _ = 1 / 12 := by norm_num

private lemma continuousOn_counterexRate_Ici : ContinuousOn counterexRate (Set.Ici 0) := by
  refine continuous_counterexDecel.continuousOn.div
    (continuous_counterexVelScalar.add
      (continuous_counterexVelScalar.comp
        (continuous_id.sub continuous_counterexDelay))).continuousOn fun t ht ↦ ?_
  have ht0 : 0 ≤ t := ht
  linarith [(counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)).1,
    (counterexVelScalar_bounds
      (by linarith [(counterexDelay_mem_Icc ht0).2] : -1 / 2 ≤ t - counterexDelay t)).1]

/-- Even positive bounded continuous influence function $\psi(r)$ engineered so that
$\psi(y(t)) = \rho(t)$ for all $t \ge 0$ while $\int_0^\infty \psi(r)\,dr = \infty$. -/
noncomputable def counterexInfluence (r : ℝ) : ℝ :=
  if |r| ≤ counterexSep 0 then counterexRate 0 else counterexRate (counterexSepInv |r|)

/-- Definitional expansion of `counterexInfluence`. -/
theorem counterexInfluence_def (r : ℝ) :
    counterexInfluence r =
      if |r| ≤ counterexSep 0 then counterexRate 0 else counterexRate (counterexSepInv |r|) := rfl

private lemma counterexInfluence_eq_max_comp :
    counterexInfluence = fun r ↦ counterexRate (counterexSepInv (max |r| (counterexSep 0))) := by
  ext r; rw [counterexInfluence_def]
  split_ifs with hle
  · rw [max_eq_right hle, counterexSepInv_apply_counterexSep le_rfl]
  · rw [max_eq_left (le_of_not_ge hle)]

private lemma counterexInfluence_apply_counterexSep {t : ℝ} (ht : 0 ≤ t) :
    counterexInfluence (counterexSep t) = counterexRate t := by
  have hyt : counterexSep 0 ≤ counterexSep t :=
    strictMonoOn_counterexSep.monotoneOn le_rfl ht ht
  rw [counterexInfluence_eq_max_comp]
  dsimp only
  rw [abs_of_pos (counterexSep_zero_pos.trans_le hyt), max_eq_left hyt,
    counterexSepInv_apply_counterexSep ht]

/-- Global continuity of `counterexInfluence`. -/
theorem continuous_counterexInfluence : Continuous counterexInfluence := by
  rw [counterexInfluence_eq_max_comp]
  exact continuousOn_counterexRate_Ici.comp_continuous
    (continuous_counterexSepInv.comp (continuous_abs.max continuous_const))
    fun r ↦ (counterexSep_apply_counterexSepInv (le_max_right |r| (counterexSep 0))).2

/-- Strict positivity $0 < \psi(r)$ of `counterexInfluence` at every $r \in \mathbb{R}$. -/
theorem counterexInfluence_pos (r : ℝ) : 0 < counterexInfluence r := by
  rw [counterexInfluence_eq_max_comp]
  exact (counterexRate_bounds
    (counterexSep_apply_counterexSepInv (le_max_right |r| (counterexSep 0))).2).1

/-- Boundedness of $r \mapsto |\psi(r)|$ on $\mathbb{R}$ (uniformly bounded by $1/12$). -/
theorem bddAbove_counterexInfluence : BddAbove (Set.range fun r ↦ |counterexInfluence r|) := by
  refine bddAbove_range_abs_of_forall_le (M := 1 / 12) fun r ↦ ?_
  rw [abs_of_pos (counterexInfluence_pos r), counterexInfluence_eq_max_comp]
  exact (counterexRate_bounds
    (counterexSep_apply_counterexSepInv (le_max_right |r| (counterexSep 0))).2).2

private noncomputable def sepDerivOnPeak (k : ℕ) (t : ℝ) : ℝ :=
  counterexVelScalar t +
    counterexVelScalar (t - counterexDelay t) * (1 + 1 / (2 * counterexEps k))

private lemma hasDerivAt_counterexSep_on_spike (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + counterexEps k)) :
    HasDerivAt counterexSep (sepDerivOnPeak k t) t := by
  have hε_pos := counterexEps_pos k
  have hε_le := counterexEps_le_quarter k
  have heq : (fun s : ℝ ↦ s - counterexDelay s) =ᶠ[nhds t]
      fun s : ℝ ↦ s * (1 + 1 / (2 * counterexEps k)) -
        (1 / 2 + (k : ℝ) / (2 * counterexEps k)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    dsimp only
    have hu_le : s - (k : ℝ) ≤ counterexEps k := by linarith [hs.2]
    rw [counterexDelay_eq_delayPiece k ⟨hs.1.le, by linarith [hs.2]⟩]
    simp only [delayPiece, hu_le, ↓reduceIte]
    field_simp [hε_pos.ne']; ring
  have hd_aff : HasDerivAt
      (fun s : ℝ ↦ s * (1 + 1 / (2 * counterexEps k)) -
        (1 / 2 + (k : ℝ) / (2 * counterexEps k)))
      (1 + 1 / (2 * counterexEps k)) t := by
    simpa using ((hasDerivAt_id t).mul_const (1 + 1 / (2 * counterexEps k))).sub_const
      (1 / 2 + (k : ℝ) / (2 * counterexEps k))
  have hd_sub : HasDerivAt (fun s : ℝ ↦ s - counterexDelay s)
      (1 + 1 / (2 * counterexEps k)) t := hd_aff.congr_of_eventuallyEq heq
  have hd_comp : HasDerivAt (fun s : ℝ ↦ counterexPosScalar (s - counterexDelay s))
      (counterexVelScalar (t - counterexDelay t) * (1 + 1 / (2 * counterexEps k))) t :=
    HasDerivAt.comp (h₂ := counterexPosScalar) (h := fun s ↦ s - counterexDelay s) t
      (hasDerivAt_counterexPosScalar (t - counterexDelay t)) hd_sub
  exact (hasDerivAt_counterexPosScalar t).add hd_comp

private lemma integral_counterexInfluence_unit_ge (k : ℕ) :
    3 / 512 ≤ ∫ r in counterexSep (k : ℝ)..counterexSep ((k : ℝ) + 1), counterexInfluence r := by
  have hε_pos := counterexEps_pos k
  have hε_le := counterexEps_le_quarter k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hka : (k : ℝ) ≤ (k : ℝ) + counterexEps k / 4 := by linarith
  have hab : (k : ℝ) + counterexEps k / 4 ≤ (k : ℝ) + 3 * counterexEps k / 4 := by linarith
  have hb1 : (k : ℝ) + 3 * counterexEps k / 4 ≤ (k : ℝ) + 1 := by linarith
  have hsub :
      (∫ r in counterexSep ((k : ℝ) + counterexEps k / 4)..
          counterexSep ((k : ℝ) + 3 * counterexEps k / 4), counterexInfluence r) =
        ∫ t in ((k : ℝ) + counterexEps k / 4)..((k : ℝ) + 3 * counterexEps k / 4),
          (counterexInfluence ∘ counterexSep) t * sepDerivOnPeak k t := by
    symm
    refine intervalIntegral.integral_comp_mul_deriv ?_ ?_ continuous_counterexInfluence
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_counterexSep_on_spike k ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact (continuous_counterexVelScalar.add ((continuous_counterexVelScalar.comp
        (continuous_id.sub continuous_counterexDelay)).mul continuous_const)).continuousOn
  have hpeak_lb : 3 / 512 ≤
      ∫ r in counterexSep ((k : ℝ) + counterexEps k / 4)..
        counterexSep ((k : ℝ) + 3 * counterexEps k / 4), counterexInfluence r := by
    rw [hsub]
    calc
      (3 / 512 : ℝ) = (((k : ℝ) + 3 * counterexEps k / 4) - ((k : ℝ) + counterexEps k / 4)) *
          (3 / (256 * counterexEps k)) := by field_simp [hε_pos.ne']; ring
      _ = ∫ _t in ((k : ℝ) + counterexEps k / 4)..((k : ℝ) + 3 * counterexEps k / 4),
          3 / (256 * counterexEps k) := by simp; ring
      _ ≤ ∫ t in ((k : ℝ) + counterexEps k / 4)..((k : ℝ) + 3 * counterexEps k / 4),
          (counterexInfluence ∘ counterexSep) t * sepDerivOnPeak k t := by
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun t ht ↦ ?_
        · exact ((continuous_counterexInfluence.comp continuous_counterexSep).mul
            (continuous_counterexVelScalar.add ((continuous_counterexVelScalar.comp
              (continuous_id.sub continuous_counterexDelay)).mul
              continuous_const))).intervalIntegrable (μ := volume) _ _
        · have ht0 : 0 ≤ t := by linarith [ht.1]
          have hv1 := counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)
          have hv2 := counterexVelScalar_bounds
            (by linarith [(counterexDelay_mem_Icc ht0).2] : -1 / 2 ≤ t - counterexDelay t)
          have hrate : 1 / 32 ≤ counterexRate t := by
            rw [counterexRate_def]
            calc
              (1 / 32 : ℝ) = (1 / 16) / 2 := by norm_num
              _ ≤ counterexDecel t /
                    (counterexVelScalar t + counterexVelScalar (t - counterexDelay t)) :=
                div_le_div₀ (counterexDecel_pos t).le (le_counterexDecel_on_peak k ht)
                  (by linarith) (by linarith)
          have hderiv : 3 / (8 * counterexEps k) ≤ sepDerivOnPeak k t := by
            simp only [sepDerivOnPeak]
            have h1p : 0 ≤ 1 + 1 / (2 * counterexEps k) :=
              add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
            have hmul : (3 / 4) * (1 + 1 / (2 * counterexEps k)) ≤
                counterexVelScalar (t - counterexDelay t) * (1 + 1 / (2 * counterexEps k)) :=
              mul_le_mul_of_nonneg_right hv2.1 h1p
            have hexp : (3 / 4 : ℝ) * (1 + 1 / (2 * counterexEps k)) =
                3 / 4 + 3 / (8 * counterexEps k) := by ring
            linarith [hv1.1]
          simp only [Function.comp_apply, counterexInfluence_apply_counterexSep ht0]
          calc
            3 / (256 * counterexEps k) = (1 / 32) * (3 / (8 * counterexEps k)) := by ring
            _ ≤ counterexRate t * sepDerivOnPeak k t :=
              mul_le_mul hrate hderiv (div_nonneg (by norm_num) (by linarith))
                (counterexRate_bounds ht0).1.le
  have hya : counterexSep (k : ℝ) ≤ counterexSep ((k : ℝ) + counterexEps k / 4) :=
    strictMonoOn_counterexSep.monotoneOn (Set.mem_Ici.mpr hk0)
      (Set.mem_Ici.mpr (hk0.trans hka)) hka
  have hy1 : counterexSep ((k : ℝ) + 3 * counterexEps k / 4) ≤ counterexSep ((k : ℝ) + 1) :=
    strictMonoOn_counterexSep.monotoneOn (Set.mem_Ici.mpr (hk0.trans (hka.trans hab)))
      (Set.mem_Ici.mpr (by positivity)) hb1
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_counterexInfluence.intervalIntegrable (μ := volume)
      (counterexSep (k : ℝ)) (counterexSep ((k : ℝ) + counterexEps k / 4)))
    (continuous_counterexInfluence.intervalIntegrable (μ := volume)
      (counterexSep ((k : ℝ) + counterexEps k / 4))
      (counterexSep ((k : ℝ) + 3 * counterexEps k / 4)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_counterexInfluence.intervalIntegrable (μ := volume)
      (counterexSep (k : ℝ)) (counterexSep ((k : ℝ) + 3 * counterexEps k / 4)))
    (continuous_counterexInfluence.intervalIntegrable (μ := volume)
      (counterexSep ((k : ℝ) + 3 * counterexEps k / 4)) (counterexSep ((k : ℝ) + 1)))
  have hnonneg1 :
      0 ≤ ∫ r in counterexSep (k : ℝ)..counterexSep ((k : ℝ) + counterexEps k / 4),
        counterexInfluence r :=
    intervalIntegral.integral_nonneg hya fun r _ ↦ (counterexInfluence_pos r).le
  have hnonneg2 :
      0 ≤ ∫ r in counterexSep ((k : ℝ) + 3 * counterexEps k / 4)..counterexSep ((k : ℝ) + 1),
        counterexInfluence r :=
    intervalIntegral.integral_nonneg hy1 fun r _ ↦ (counterexInfluence_pos r).le
  linarith

private lemma integral_counterexInfluence_sep_nat_ge (M : ℕ) :
    (M : ℝ) * (3 / 512) ≤ ∫ r in (0 : ℝ)..counterexSep (M : ℝ), counterexInfluence r := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact intervalIntegral.integral_nonneg counterexSep_zero_pos.le
      fun r _ ↦ (counterexInfluence_pos r).le
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_counterexInfluence.intervalIntegrable (μ := volume) 0 (counterexSep (k : ℝ)))
      (continuous_counterexInfluence.intervalIntegrable (μ := volume) (counterexSep (k : ℝ))
        (counterexSep ((k : ℝ) + 1)))
    rw [Nat.cast_add, Nat.cast_one]
    linarith [integral_counterexInfluence_unit_ge k]

/-- Improper Riemann-type divergence $\lim_{R \to \infty} \int_0^R \psi(r)\,dr = \infty$ of
`counterexInfluence`. -/
theorem tendsto_integral_counterexInfluence_atTop :
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, counterexInfluence r)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (B * (512 / 3))
  refine ⟨counterexSep (M : ℝ), fun R hR ↦ ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_counterexInfluence.intervalIntegrable (μ := volume) 0 (counterexSep (M : ℝ)))
    (continuous_counterexInfluence.intervalIntegrable (μ := volume) (counterexSep (M : ℝ)) R)
  have htail : 0 ≤ ∫ r in counterexSep (M : ℝ)..R, counterexInfluence r :=
    intervalIntegral.integral_nonneg hR fun r _ ↦ (counterexInfluence_pos r).le
  linarith [integral_counterexInfluence_sep_nat_ge M]

/-- Lebesgue integral divergence $\int_{(0, \infty)} \psi(r)\,dr = \infty$ of
`counterexInfluence`. -/
theorem lintegral_counterexInfluence_eq_top :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (counterexInfluence r) = ⊤ := by
  by_contra hne
  let L := ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (counterexInfluence r)
  obtain ⟨R₀, hR₀⟩ := Filter.tendsto_atTop_atTop.mp tendsto_integral_counterexInfluence_atTop
    (L.toReal + 1)
  let R := max 0 R₀
  have hR0 : 0 ≤ R := le_max_left 0 R₀
  have hR_int : L.toReal + 1 ≤ ∫ r in (0 : ℝ)..R, counterexInfluence r :=
    hR₀ R (le_max_right 0 R₀)
  have hofReal : ENNReal.ofReal (L.toReal + 1) ≤ L := by
    calc
      ENNReal.ofReal (L.toReal + 1)
          ≤ ENNReal.ofReal (∫ r in (0 : ℝ)..R, counterexInfluence r) :=
        ENNReal.ofReal_le_ofReal hR_int
      _ = ENNReal.ofReal (∫ r in Set.Ioc (0 : ℝ) R, counterexInfluence r) := by
        rw [intervalIntegral.integral_of_le hR0]
      _ = ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (counterexInfluence r) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          continuous_counterexInfluence.integrableOn_Ioc
          (Filter.Eventually.of_forall fun r ↦ (counterexInfluence_pos r).le)
      _ ≤ L := MeasureTheory.lintegral_mono_set Set.Ioc_subset_Ioi_self
  have hle : L.toReal + 1 ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp hofReal
  linarith

end SeparationAndInfluence

/-! ### 4. Two-Particle Counterexample Trajectory and Failure of Flocking -/

section CounterexampleSolution

private lemma single_zero_eq_smul (c : ℝ) :
    EuclideanSpace.single (0 : Fin 1) c = c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma norm_single_zero_one :
    ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]

private lemma erase_zero_fin_two : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide

private lemma erase_one_fin_two : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

/-- Antisymmetric two-particle position trajectory $x_0(t) = x_1(t) e_0$,
$x_1(t) = -x_1(t) e_0$ in $\mathbb{R}^1$. -/
noncomputable def counterexPos (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then EuclideanSpace.single 0 (counterexPosScalar t)
  else EuclideanSpace.single 0 (-counterexPosScalar t)

/-- Definitional expansion of `counterexPos`. -/
theorem counterexPos_def (i : Fin 2) (t : ℝ) :
    counterexPos i t =
      if i = 0 then EuclideanSpace.single 0 (counterexPosScalar t)
      else EuclideanSpace.single 0 (-counterexPosScalar t) := rfl

/-- Antisymmetric two-particle velocity trajectory $v_0(t) = v_1(t) e_0$,
$v_1(t) = -v_1(t) e_0$ in $\mathbb{R}^1$. -/
noncomputable def counterexVel (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then EuclideanSpace.single 0 (counterexVelScalar t)
  else EuclideanSpace.single 0 (-counterexVelScalar t)

/-- Definitional expansion of `counterexVel`. -/
theorem counterexVel_def (i : Fin 2) (t : ℝ) :
    counterexVel i t =
      if i = 0 then EuclideanSpace.single 0 (counterexVelScalar t)
      else EuclideanSpace.single 0 (-counterexVelScalar t) := rfl

private lemma counterexPos_zero :
    counterexPos 0 = fun t ↦ counterexPosScalar t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  funext fun _ ↦ single_zero_eq_smul _

private lemma counterexPos_one :
    counterexPos 1 =
      fun t ↦ (-counterexPosScalar t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  funext fun _ ↦ single_zero_eq_smul _

private lemma counterexVel_zero :
    counterexVel 0 = fun t ↦ counterexVelScalar t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  funext fun _ ↦ single_zero_eq_smul _

private lemma counterexVel_one :
    counterexVel 1 =
      fun t ↦ (-counterexVelScalar t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  funext fun _ ↦ single_zero_eq_smul _

private lemma continuous_counterexPos (i : Fin 2) : Continuous (counterexPos i) := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [counterexPos_zero]; exact continuous_counterexPosScalar.smul continuous_const
  · rw [counterexPos_one]; exact continuous_counterexPosScalar.neg.smul continuous_const

private lemma continuous_counterexVel (i : Fin 2) : Continuous (counterexVel i) := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [counterexVel_zero]; exact continuous_counterexVelScalar.smul continuous_const
  · rw [counterexVel_one]; exact continuous_counterexVelScalar.neg.smul continuous_const

/-- Verification that `(counterexPos, counterexVel)` is a global classical solution to the
two-particle delayed Cucker–Smale system on $[-1/2, \infty)$. -/
theorem isDelayedCuckerSmaleSol_counterex :
    IsDelayedCuckerSmaleSol counterexInfluence (1 / 2) counterexDelay
      counterexPos counterexVel counterexPos counterexVel := by
  rw [isDelayedCuckerSmaleSol_iff]
  refine ⟨fun i ↦ (continuous_counterexPos i).continuousOn,
    fun i ↦ (continuous_counterexVel i).continuousOn,
    fun _ ↦ Set.eqOn_refl _ _, fun _ ↦ Set.eqOn_refl _ _, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [counterexPos_zero, counterexVel_zero]
      exact (hasDerivAt_counterexPosScalar t).smul_const _
    · rw [counterexPos_one, counterexVel_one]
      exact (hasDerivAt_counterexPosScalar t).neg.smul_const _
  · refine Fin.forall_fin_two.mpr ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht0 : 0 ≤ t := ht.le
      have hy_pos : 0 < counterexSep t :=
        counterexSep_zero_pos.trans_le (strictMonoOn_counterexSep.monotoneOn le_rfl ht0 ht0)
      have hden_ne : counterexVelScalar t + counterexVelScalar (t - counterexDelay t) ≠ 0 := by
        linarith [(counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)).1,
          (counterexVelScalar_bounds
            (by linarith [(counterexDelay_mem_Icc ht0).2] : -1 / 2 ≤ t - counterexDelay t)).1]
      rw [erase_zero_fin_two, Finset.sum_singleton, cuckerSmaleWeight_def, counterexPos_zero,
        counterexPos_one, counterexVel_zero, counterexVel_one]
      convert (hasDerivAt_counterexVelScalar t).smul_const
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) using 1
      rw [← sub_smul, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs,
        show counterexPosScalar t - -counterexPosScalar (t - counterexDelay t) =
          counterexSep t by rw [counterexSep_def]; ring,
        abs_of_pos hy_pos, counterexInfluence_apply_counterexSep ht0, counterexRate_def,
        ← sub_smul, smul_smul]
      congr 1; field_simp [hden_ne]; ring
    · have ht0 : 0 ≤ t := ht.le
      have hy_pos : 0 < counterexSep t :=
        counterexSep_zero_pos.trans_le (strictMonoOn_counterexSep.monotoneOn le_rfl ht0 ht0)
      have hden_ne : counterexVelScalar t + counterexVelScalar (t - counterexDelay t) ≠ 0 := by
        linarith [(counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)).1,
          (counterexVelScalar_bounds
            (by linarith [(counterexDelay_mem_Icc ht0).2] : -1 / 2 ≤ t - counterexDelay t)).1]
      rw [erase_one_fin_two, Finset.sum_singleton, cuckerSmaleWeight_def, counterexPos_zero,
        counterexPos_one, counterexVel_zero, counterexVel_one]
      convert (hasDerivAt_counterexVelScalar t).neg.smul_const
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) using 1
      rw [← sub_smul, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs,
        show -counterexPosScalar t - counterexPosScalar (t - counterexDelay t) =
          -counterexSep t by rw [counterexSep_def]; ring,
        abs_neg, abs_of_pos hy_pos, counterexInfluence_apply_counterexSep ht0, counterexRate_def,
        ← sub_smul, smul_smul]
      congr 1; field_simp [hden_ne]; ring

/-- Unboundedness of the spatial diameter $d_X(t)$ along `counterexPos` on $[-1/2, \infty)$. -/
theorem not_exists_spaceDiameter_bound_counterex :
    ¬ ∃ dStar > 0, ∀ t ≥ -(1 / 2 : ℝ), spaceDiameter counterexPos t ≤ dStar := by
  rintro ⟨dStar, hdStar, hbound⟩
  have hle : spaceDiameter counterexPos dStar ≤ dStar := hbound dStar (by linarith)
  have hx : 1 + (3 / 4) * dStar ≤ counterexPosScalar dStar :=
    le_counterexPosScalar_of_nonneg hdStar.le
  have hpair : 2 + (3 / 2) * dStar ≤ ‖counterexPos 0 dStar - counterexPos 1 dStar‖ := by
    rw [counterexPos_zero, counterexPos_one, ← sub_smul, norm_smul, norm_single_zero_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  linarith [norm_sub_le_spaceDiameter counterexPos 0 1 dStar]

/-- Failure of exponential velocity-diameter decay along `counterexVel`. -/
theorem not_exists_exp_vel_decay_counterex :
    ¬ ∃ C > 0, ∀ t ≥ -(1 / 2 : ℝ),
      velocityDiameter counterexVel t ≤
        velStepDiameter (1 / 2) counterexVel 0 * Real.exp (-C * (t - 2 * (1 / 2))) := by
  rintro ⟨C, hC, hdecay⟩
  let t := 1 + 2 / C
  have ht_ge : -(1 / 2 : ℝ) ≤ t := by
    have : 0 < 2 / C := div_pos (by norm_num) hC
    dsimp [t]; linarith
  have hvlb : 3 / 2 ≤ velocityDiameter counterexVel t := by
    have hv := (counterexVelScalar_bounds (by linarith : -1 / 2 ≤ t)).1
    have hnorm : 3 / 2 ≤ ‖counterexVel 0 t - counterexVel 1 t‖ := by
      rw [counterexVel_zero, counterexVel_one, ← sub_smul, norm_smul, norm_single_zero_one,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    exact hnorm.trans (norm_sub_le_velocityDiameter counterexVel 0 1 t)
  have hD0_le : velStepDiameter (1 / 2) counterexVel 0 ≤ 2 := by
    have hR : initVelRadius (1 / 2) counterexVel ≤ 1 := by
      refine initVelRadius_le_of_forall_le (by norm_num) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · intro s hs
        have hs_bds := counterexVelScalar_bounds (by linarith [hs.1] : -1 / 2 ≤ s)
        rw [counterexVel_zero, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hs_bds.1])]
        exact hs_bds.2
      · intro s hs
        have hs_bds := counterexVelScalar_bounds (by linarith [hs.1] : -1 / 2 ≤ s)
        rw [counterexVel_one, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith [hs_bds.1])]
        exact hs_bds.2
    linarith [velStepDiameter_zero_le_two_mul_initVelRadius (1 / 2) counterexVel]
  have hexp_eq : -C * (t - 2 * (1 / 2)) = -2 := by dsimp [t]; field_simp [hC.ne']; ring
  have hexp_le : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3
  have hstep := hdecay t ht_ge
  rw [hexp_eq] at hstep
  have hprod : velStepDiameter (1 / 2) counterexVel 0 * Real.exp (-2) ≤ 2 * (1 / 3) :=
    mul_le_mul hD0_le hexp_le (Real.exp_pos _).le (by norm_num)
  linarith

/-- Failure of asymptotic flocking along `(counterexPos, counterexVel)`. -/
theorem not_exhibitsAsymptoticFlocking_counterex :
    ¬ ExhibitsAsymptoticFlocking (1 / 2) counterexPos counterexVel := fun h ↦
  not_exists_spaceDiameter_bound_counterex h.exists_spaceDiameter_le

/-- Necessity of the running-minimum hypothesis in Theorem 1.1 (`arXiv:2206.11770v2`):
existence of a genuine multi-agent delayed Cucker–Smale system ($N = 2$, $d = 1$,
$\bar{\tau} = 1/2$) satisfying continuity, positivity, boundedness, and
$\int_0^\infty \psi = \infty$ (without lower-envelope divergence) for which spatial diameter
boundedness, exponential velocity-diameter decay, and asymptotic flocking all fail. -/
theorem exists_delayedCuckerSmale_counterexample_unrepaired :
    ∃ (N d : ℕ) (τBar : ℝ) (ψ τ : ℝ → ℝ)
      (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      2 ≤ N ∧ 1 ≤ d ∧ 0 < τBar ∧
      Continuous τ ∧ (∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) ∧
      Continuous ψ ∧ (∀ r, 0 < ψ r) ∧ BddAbove (Set.range fun r ↦ |ψ r|) ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, ψ r) Filter.atTop Filter.atTop ∧
      (∀ i : Fin N, ContinuousOn (x₀ i) (Set.Icc (-τBar) 0)) ∧
      (∀ i : Fin N, ContinuousOn (v₀ i) (Set.Icc (-τBar) 0)) ∧
      IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v ∧
      (¬ ∃ dStar > 0, ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
      (¬ ∃ C > 0, ∀ t ≥ -τBar,
        velocityDiameter v t ≤ velStepDiameter τBar v 0 * Real.exp (-C * (t - 2 * τBar))) ∧
      ¬ ExhibitsAsymptoticFlocking τBar x v :=
  ⟨2, 1, 1 / 2, counterexInfluence, counterexDelay,
    counterexPos, counterexVel, counterexPos, counterexVel,
    le_rfl, le_rfl, by norm_num,
    continuous_counterexDelay, fun _ ht ↦ counterexDelay_mem_Icc ht,
    continuous_counterexInfluence, counterexInfluence_pos, bddAbove_counterexInfluence,
    tendsto_integral_counterexInfluence_atTop,
    fun i ↦ (continuous_counterexPos i).continuousOn,
    fun i ↦ (continuous_counterexVel i).continuousOn,
    isDelayedCuckerSmaleSol_counterex,
    not_exists_spaceDiameter_bound_counterex,
    not_exists_exp_vel_decay_counterex,
    not_exhibitsAsymptoticFlocking_counterex⟩

end CounterexampleSolution

/-! ### 5. Non-Degenerate Intended-Domain Witnesses for the Repaired Theory -/

section RepairedWitnesses

/-- Non-monotone positive bounded globally Lipschitz influence function
$\psi(r) = \frac{2 + \sin(4r)}{1 + |r|}$ whose running minimum has divergent integral on
$[0, \infty)$. -/
noncomputable def nonMonotoneInfluence (r : ℝ) : ℝ :=
  (2 + Real.sin (4 * r)) / (1 + |r|)

/-- Definitional expansion of `nonMonotoneInfluence`. -/
theorem nonMonotoneInfluence_def (r : ℝ) :
    nonMonotoneInfluence r = (2 + Real.sin (4 * r)) / (1 + |r|) := rfl

/-- Global continuity of `nonMonotoneInfluence`. -/
theorem continuous_nonMonotoneInfluence : Continuous nonMonotoneInfluence :=
  (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div
    (continuous_const.add continuous_abs) fun r ↦ by linarith [abs_nonneg r]

/-- Strict positivity $0 < \psi(r)$ of `nonMonotoneInfluence`. -/
theorem nonMonotoneInfluence_pos (r : ℝ) : 0 < nonMonotoneInfluence r := by
  rw [nonMonotoneInfluence_def]
  exact div_pos (by linarith [Real.neg_one_le_sin (4 * r)]) (by linarith [abs_nonneg r])

/-- Uniform boundedness of $r \mapsto |\psi(r)|$ for `nonMonotoneInfluence`. -/
theorem bddAbove_nonMonotoneInfluence :
    BddAbove (Set.range fun r ↦ |nonMonotoneInfluence r|) := by
  refine bddAbove_range_abs_of_forall_le (M := 3) fun r ↦ ?_
  rw [abs_of_pos (nonMonotoneInfluence_pos r), nonMonotoneInfluence_def,
    div_le_iff₀ (by linarith [abs_nonneg r])]
  linarith [Real.sin_le_one (4 * r), abs_nonneg r]

/-- Witness that `nonMonotoneInfluence` is genuinely non-antitone on $[0, \infty)$. -/
theorem not_antitoneOn_nonMonotoneInfluence :
    ¬ AntitoneOn nonMonotoneInfluence (Set.Ici 0) := by
  intro hanti
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : nonMonotoneInfluence (5 * Real.pi / 8) ≤ nonMonotoneInfluence (3 * Real.pi / 8) :=
    hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
  have h1 : nonMonotoneInfluence (3 * Real.pi / 8) = 1 / (1 + 3 * Real.pi / 8) := by
    rw [nonMonotoneInfluence_def,
      show 4 * (3 * Real.pi / 8) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two, abs_of_pos (by positivity)]
    ring
  have h2 : nonMonotoneInfluence (5 * Real.pi / 8) = 3 / (1 + 5 * Real.pi / 8) := by
    rw [nonMonotoneInfluence_def,
      show 4 * (5 * Real.pi / 8) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, abs_of_pos (by positivity)]
    ring
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)] at hle
  linarith

/-- Global Lipschitz continuity of `nonMonotoneInfluence`. -/
theorem lipschitzWith_nonMonotoneInfluence :
    ∃ K, LipschitzWith K nonMonotoneInfluence := by
  refine ⟨7, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [NNReal.coe_ofNat, Real.dist_eq, nonMonotoneInfluence_def]
  let fx := 2 + Real.sin (4 * x)
  let fy := 2 + Real.sin (4 * y)
  let gx := 1 + |x|
  let gy := 1 + |y|
  have hgx : 1 ≤ gx := by dsimp [gx]; linarith [abs_nonneg x]
  have hgy : 1 ≤ gy := by dsimp [gy]; linarith [abs_nonneg y]
  have hgx_pos : 0 < gx := by linarith
  have hgxy_pos : 0 < gx * gy := mul_pos hgx_pos (by linarith)
  have hsplit : fx / gx - fy / gy = (fx - fy) / gx + fy * (gy - gx) / (gx * gy) := by
    field_simp [hgx_pos.ne', (by linarith : gy ≠ 0)]; ring
  have hdf : |fx - fy| ≤ 4 * |x - y| := by
    have hsin := Real.abs_sin_sub_sin_le (4 * x) (4 * y)
    rw [show 4 * x - 4 * y = 4 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsin
    simpa [fx, fy] using hsin
  have hfy : |fy| ≤ 3 := by
    have hpos : 0 < fy := by dsimp [fy]; linarith [Real.neg_one_le_sin (4 * y)]
    rw [abs_of_pos hpos]; dsimp [fy]; linarith [Real.sin_le_one (4 * y)]
  have hdg : |gy - gx| ≤ |x - y| := by
    rw [show gy - gx = |y| - |x| by dsimp [gx, gy]; ring, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub x y
  have h1 : |(fx - fy) / gx| ≤ 4 * |x - y| := by
    rw [abs_div, abs_of_pos hgx_pos]
    exact (div_le_self (abs_nonneg _) hgx).trans hdf
  have h2 : |fy * (gy - gx) / (gx * gy)| ≤ 3 * |x - y| := by
    rw [abs_div, abs_mul, abs_of_pos hgxy_pos]
    calc
      |fy| * |gy - gx| / (gx * gy) ≤ |fy| * |gy - gx| :=
        div_le_self (by positivity) (by nlinarith)
      _ ≤ 3 * |x - y| := mul_le_mul hfy hdg (abs_nonneg _) (by norm_num)
  change |fx / gx - fy / gy| ≤ 7 * |x - y|
  rw [hsplit]
  linarith [abs_add_le ((fx - fy) / gx) (fy * (gy - gx) / (gx * gy))]

/-- Lower-envelope divergence $\lim_{R \to \infty} \int_0^R \underline{\psi}(r)\,dr = \infty$ for
`nonMonotoneInfluence`. -/
theorem tendsto_integral_psiRunningMin_nonMonotoneInfluence :
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, psiRunningMin nonMonotoneInfluence r)
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun R : ℝ ↦ Real.log (1 + R)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  have hinv_int : IntervalIntegrable (fun r : ℝ ↦ (1 + r)⁻¹) volume 0 R :=
    ((Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦ 1 + r)).inv₀ fun r hr ↦ by
      rw [Set.uIcc_of_le hR] at hr; linarith [hr.1]).intervalIntegrable
  have hint_log : (∫ r in (0 : ℝ)..R, (1 + r)⁻¹) = Real.log (1 + R) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ Real.log (1 + r)) (f' := fun r : ℝ ↦ (1 + r)⁻¹) (a := 0) (b := R)
      (fun r hr ↦ by
        rw [Set.uIcc_of_le hR] at hr
        have hpos : 0 < 1 + r := by linarith [hr.1]
        simpa using ((hasDerivAt_id r).const_add 1).log hpos.ne')
      hinv_int
    simpa using hftc
  rw [← hint_log]
  refine intervalIntegral.integral_mono_on hR hinv_int
    ((continuousOn_psiRunningMin continuous_nonMonotoneInfluence).mono
      (by rw [Set.uIcc_of_le hR]; exact Set.Icc_subset_Ici_self)).intervalIntegrable fun r hr ↦ ?_
  refine le_psiRunningMin hr.1 fun s hs ↦ ?_
  rw [nonMonotoneInfluence_def, abs_of_nonneg hs.1]
  have hs_pos : 0 < 1 + s := by linarith [hs.1]
  calc
    (1 + r)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ hs_pos (by linarith [hs.2])
    _ = 1 / (1 + s) := inv_eq_one_div (1 + s)
    _ ≤ (2 + Real.sin (4 * s)) / (1 + s) :=
      div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_sin (4 * s)]) hs_pos.le

private lemma log_two_div_three_pos : 0 < Real.log 2 / 3 :=
  div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)

/-- Closed-form two-particle position trajectory
$x_0(t) = \frac{1 - e^{-3t}}{3} e_0$, $x_1(t) = -\frac{1 - e^{-3t}}{3} e_0$ for constant positive
delay $\tau = (\log 2)/3$ and unit influence $\psi \equiv 1$. -/
noncomputable def posDelayPos (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then ((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single 0 1
  else -(((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single 0 1)

/-- Definitional expansion of `posDelayPos`. -/
theorem posDelayPos_def (i : Fin 2) (t : ℝ) :
    posDelayPos i t =
      if i = 0 then ((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single 0 1
      else -(((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single 0 1) := rfl

/-- Closed-form two-particle velocity trajectory
$v_0(t) = e^{-3t} e_0$, $v_1(t) = -e^{-3t} e_0$ for constant positive delay $\tau = (\log 2)/3$ and
unit influence $\psi \equiv 1$. -/
noncomputable def posDelayVel (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if i = 0 then Real.exp (-3 * t) • EuclideanSpace.single 0 1
  else -(Real.exp (-3 * t) • EuclideanSpace.single 0 1)

/-- Definitional expansion of `posDelayVel`. -/
theorem posDelayVel_def (i : Fin 2) (t : ℝ) :
    posDelayVel i t =
      if i = 0 then Real.exp (-3 * t) • EuclideanSpace.single 0 1
      else -(Real.exp (-3 * t) • EuclideanSpace.single 0 1) := rfl

private lemma posDelayPos_zero :
    posDelayPos 0 =
      fun t ↦ ((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

private lemma posDelayPos_one :
    posDelayPos 1 =
      fun t ↦ -(((1 - Real.exp (-3 * t)) / 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl

private lemma posDelayVel_zero :
    posDelayVel 0 = fun t ↦ Real.exp (-3 * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

private lemma posDelayVel_one :
    posDelayVel 1 =
      fun t ↦ -(Real.exp (-3 * t) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl

private lemma continuous_posDelayPos (i : Fin 2) : Continuous (posDelayPos i) := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [posDelayPos_zero]; fun_prop
  · rw [posDelayPos_one]; fun_prop

private lemma continuous_posDelayVel (i : Fin 2) : Continuous (posDelayVel i) := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [posDelayVel_zero]; fun_prop
  · rw [posDelayVel_one]; fun_prop

/-- Verification that `(posDelayPos, posDelayVel)` solves the two-particle delayed Cucker–Smale
system with strictly positive constant delay $\tau \equiv (\log 2)/3 > 0$ and $\psi \equiv 1$. -/
theorem isDelayedCuckerSmaleSol_posDelay :
    IsDelayedCuckerSmaleSol (fun _ ↦ 1) (Real.log 2 / 3) (fun _ ↦ Real.log 2 / 3)
      posDelayPos posDelayVel posDelayPos posDelayVel := by
  rw [isDelayedCuckerSmaleSol_iff]
  have hd_exp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
        simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
      convert hlin.exp using 1; ring
  have hd_pos : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-3 * s)) / 3) (Real.exp (-3 * t)) t := fun t ↦ by
    convert ((hasDerivAt_const t (1 : ℝ)).sub (hd_exp t)).div_const (3 : ℝ) using 1; ring
  refine ⟨fun i ↦ (continuous_posDelayPos i).continuousOn,
    fun i ↦ (continuous_posDelayVel i).continuousOn,
    fun _ ↦ Set.eqOn_refl _ _, fun _ ↦ Set.eqOn_refl _ _, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [posDelayPos_zero, posDelayVel_zero]; exact (hd_pos t).smul_const _
    · rw [posDelayPos_one, posDelayVel_one]; exact ((hd_pos t).smul_const _).neg
  · refine Fin.forall_fin_two.mpr ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hexp_shift : Real.exp (-3 * (t - Real.log 2 / 3)) = 2 * Real.exp (-3 * t) := by
        rw [show -3 * (t - Real.log 2 / 3) = -3 * t + Real.log 2 by ring, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [erase_zero_fin_two, Finset.sum_singleton, cuckerSmaleWeight_def, posDelayVel_zero,
        posDelayVel_one]
      convert (hd_exp t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) using 1
      dsimp only
      rw [hexp_shift, ← neg_smul, ← sub_smul, smul_smul]
      congr 1; ring
    · have hexp_shift : Real.exp (-3 * (t - Real.log 2 / 3)) = 2 * Real.exp (-3 * t) := by
        rw [show -3 * (t - Real.log 2 / 3) = -3 * t + Real.log 2 by ring, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [erase_one_fin_two, Finset.sum_singleton, cuckerSmaleWeight_def, posDelayVel_zero,
        posDelayVel_one]
      convert ((hd_exp t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).neg using 1
      dsimp only
      rw [hexp_shift, ← neg_smul, ← sub_smul, smul_smul, ← neg_smul]
      congr 1; ring

/-- Strict positivity $0 < d_V(0)$ of the initial velocity diameter for `posDelayVel`. -/
theorem velocityDiameter_posDelayVel_zero_pos : 0 < velocityDiameter posDelayVel 0 := by
  have hnorm : (2 : ℝ) ≤ ‖posDelayVel 0 0 - posDelayVel 1 0‖ := by
    rw [posDelayVel_zero, posDelayVel_one]
    simp only [mul_zero, Real.exp_zero, one_smul, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      norm_single_zero_one, Real.norm_ofNat, mul_one, le_rfl]
  exact (by norm_num : (0 : ℝ) < 2).trans_le
    (hnorm.trans (norm_sub_le_velocityDiameter posDelayVel 0 1 0))

/-- Strict positivity $0 < D_0$ of the initial stepwise velocity diameter for `posDelayVel`. -/
theorem velStepDiameter_posDelayVel_zero_pos :
    0 < velStepDiameter (Real.log 2 / 3) posDelayVel 0 := by
  have hτ : 0 ≤ Real.log 2 / 3 := log_two_div_three_pos.le
  exact velocityDiameter_posDelayVel_zero_pos.trans_le
    (velocityDiameter_le_velStepDiameter hτ (fun i ↦ (continuous_posDelayVel i).continuousOn)
      ⟨by simp [hτ], by simp⟩)

/-- Joint witness that `(posDelayPos, posDelayVel)` solves the delayed Cucker–Smale system with
strictly positive delay bound $\bar{\tau} = (\log 2)/3 > 0$ and strictly positive initial velocity
diameters $0 < d_V(0)$ and $0 < D_0$. -/
theorem posDelay_trajectory_witness :
    0 < Real.log 2 / 3 ∧
    IsDelayedCuckerSmaleSol (fun _ ↦ 1) (Real.log 2 / 3) (fun _ ↦ Real.log 2 / 3)
      posDelayPos posDelayVel posDelayPos posDelayVel ∧
    0 < velocityDiameter posDelayVel 0 ∧
    0 < velStepDiameter (Real.log 2 / 3) posDelayVel 0 :=
  ⟨log_two_div_three_pos, isDelayedCuckerSmaleSol_posDelay,
    velocityDiameter_posDelayVel_zero_pos, velStepDiameter_posDelayVel_zero_pos⟩

end RepairedWitnesses

end Papers.arxiv_2206_11770
