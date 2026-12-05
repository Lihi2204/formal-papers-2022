module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.BackwardErrorSeries

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Quasi-Backward Error Bounds and Parameter Thresholds

This module formalizes the majorant series $\bar{h}_{m+l}(x)$ (`\label{2.17a}`), the maximal
threshold $\theta_{m+l}$ (`\label{2.17}`), the relative quasi-backward error identity
`\label{2.16}`, and the quasi-backward error bound `\label{2.19}` under the scaling condition
`\label{2.18}` from Section 2.2 of `arXiv:2212.02408`.

## Main declarations

- `backwardErrorMajorant` and `backwardErrorMajorant_def`: the majorant function
  $\bar{h}_{m+l}(x) = \sum_{k=m+l}^\infty |c_{k+1}| x^k$ (`\label{2.17a}`).
- `thetaThreshold` and `thetaThreshold_def`: the maximal threshold
  $\theta_{m+l} = \max\{\theta \ge 0 : \bar{h}_{m+l}(\theta) \le \mathrm{Tol}\}$ (`\label{2.17}`).
- `bddAbove_thetaThresholdSet`, `thetaThreshold_nonneg`, `le_thetaThreshold`, and
  `backwardErrorMajorant_thetaThreshold_le`: well-posedness and attainment of $\theta_{m+l}$.
- `rel_quasiBackwardError_eq`: the relative quasi-backward error identity `\label{2.16}`.
- `rel_quasiBackwardError_le_of_series` and `rel_quasiBackwardError_le`: the relative
  quasi-backward error bound `\label{2.19}` under condition `\label{2.18}`.

## Source correspondence

- `arXiv:2212.02408v2`, Section 2.2: Equations `\label{2.16}`, `\label{2.17a}`, `\label{2.17}`,
  `\label{2.18}`, and `\label{2.19}`. In `rel_quasiBackwardError_le`, the ray condition that
  the segment $[0, s^{-1}\mathcal{L}_A]$ lies inside $\{M : \|e^{-M} T_{0,m}^{(l)}(M) - 1\| < 1\}$
  is stated explicitly to exclude principal-logarithm branch-cut discontinuities.
-/

public section

namespace Papers.arxiv_2212_02408

section QuasiBackwardErrorBounds

/-- Majorant power series $\bar{h}_{m+l}(x) = \sum_{k=m+l}^\infty |c_{k+1}| x^k$
from Equation `\label{2.17a}` (reindexed by $j = k - (m + l)$). -/
noncomputable def backwardErrorMajorant (l m : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, |backwardErrorCoeff l m (j + m + l + 1)| * x ^ (j + m + l)

theorem backwardErrorMajorant_def (l m : ℕ) (x : ℝ) :
    backwardErrorMajorant l m x =
      ∑' j : ℕ, |backwardErrorCoeff l m (j + m + l + 1)| * x ^ (j + m + l) := by
  rw [backwardErrorMajorant.eq_def]

theorem backwardErrorMajorant_nonneg (l m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ backwardErrorMajorant l m x := by
  rw [backwardErrorMajorant_def]
  exact tsum_nonneg fun _ ↦ by positivity

theorem backwardErrorMajorant_zero_of_one_le (l m : ℕ) (hml : 1 ≤ m + l) :
    backwardErrorMajorant l m 0 = 0 := by
  have hne (j : ℕ) : j + m + l ≠ 0 := by omega
  rw [backwardErrorMajorant_def]
  simp [zero_pow (hne _)]

theorem backwardErrorMajorant_mono (l m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : Summable fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * y ^ (j + m + l)) :
    backwardErrorMajorant l m x ≤ backwardErrorMajorant l m y := by
  have hle : ∀ j : ℕ,
      |backwardErrorCoeff l m (j + m + l + 1)| * x ^ (j + m + l) ≤
        |backwardErrorCoeff l m (j + m + l + 1)| * y ^ (j + m + l) := fun j ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (abs_nonneg _)
  rw [backwardErrorMajorant_def, backwardErrorMajorant_def]
  exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hy).tsum_le_tsum hle hy

/-- Maximal parameter threshold
$\theta_{m+l} = \max\{\theta \ge 0 : \bar{h}_{m+l}(\theta) \le \mathrm{Tol}\}$
from Equation `\label{2.17}` (restricted to $\theta$ where the majorant series converges). -/
noncomputable def thetaThreshold (l m : ℕ) (tol : ℝ) : ℝ :=
  sSup {θ : ℝ | 0 ≤ θ ∧
    Summable (fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) ∧
    backwardErrorMajorant l m θ ≤ tol}

theorem thetaThreshold_def (l m : ℕ) (tol : ℝ) :
    thetaThreshold l m tol =
      sSup {θ : ℝ | 0 ≤ θ ∧
        Summable (fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) ∧
        backwardErrorMajorant l m θ ≤ tol} := by
  rw [thetaThreshold.eq_def]

/-- When $1 \le m + l$, the admissible set for $\theta_{m+l}$ in `\label{2.17}` is bounded above
because the leading term $|c_{m+l+1}|\theta^{m+l} = \theta^{m+l}/(m+l+1)! \le \mathrm{Tol}$. -/
theorem bddAbove_thetaThresholdSet (l m : ℕ) (hml : 1 ≤ m + l) (tol : ℝ) :
    BddAbove {θ : ℝ | 0 ≤ θ ∧
      Summable (fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) ∧
      backwardErrorMajorant l m θ ≤ tol} := by
  refine ⟨max 1 (tol * ((m + l + 1).factorial : ℝ)), fun θ ⟨hθ0, hsum, hle⟩ ↦ ?_⟩
  have h0 : |backwardErrorCoeff l m (0 + m + l + 1)| * θ ^ (0 + m + l) ≤ tol := by
    refine (hsum.le_tsum 0 fun _ _ ↦ by positivity).trans ?_
    rwa [← backwardErrorMajorant_def]
  simp only [Nat.zero_add, backwardErrorCoeff_succ_sum_deg, abs_neg, abs_inv,
    Nat.abs_cast] at h0
  have hpow : θ ^ (m + l) ≤ tol * ((m + l + 1).factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((m + l + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      θ ^ (m + l) = (((m + l + 1).factorial : ℝ)⁻¹ * θ ^ (m + l)) *
          ((m + l + 1).factorial : ℝ) := by
        rw [mul_comm (((m + l + 1).factorial : ℝ)⁻¹), mul_assoc,
          inv_mul_cancel₀ hfac_pos.ne', mul_one]
      _ ≤ tol * ((m + l + 1).factorial : ℝ) := mul_le_mul_of_nonneg_right h0 hfac_pos.le
  by_cases hθ1 : θ ≤ 1
  · exact le_trans hθ1 (le_max_left _ _)
  · push Not at hθ1
    exact le_trans ((le_self_pow₀ hθ1.le (by omega)).trans hpow) (le_max_right _ _)

theorem thetaThreshold_nonneg (l m : ℕ) (tol : ℝ) :
    0 ≤ thetaThreshold l m tol := by
  rw [thetaThreshold_def]
  exact Real.sSup_nonneg fun _ hθ ↦ hθ.1

theorem le_thetaThreshold (l m : ℕ) (hml : 1 ≤ m + l) {tol θ : ℝ} (hθ0 : 0 ≤ θ)
    (hsum : Summable fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l))
    (hle : backwardErrorMajorant l m θ ≤ tol) :
    θ ≤ thetaThreshold l m tol := by
  rw [thetaThreshold_def]
  exact le_csSup (bddAbove_thetaThresholdSet l m hml tol) ⟨hθ0, hsum, hle⟩

private lemma thetaThreshold_mem_set (l m : ℕ) (hml : 1 ≤ m + l) {tol : ℝ} (htol : 0 ≤ tol) :
    Summable (fun j : ℕ ↦
        |backwardErrorCoeff l m (j + m + l + 1)| * thetaThreshold l m tol ^ (j + m + l)) ∧
      backwardErrorMajorant l m (thetaThreshold l m tol) ≤ tol := by
  set S : Set ℝ := {θ : ℝ | 0 ≤ θ ∧
    Summable (fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) ∧
    backwardErrorMajorant l m θ ≤ tol}
  have h0S : (0 : ℝ) ∈ S := by
    have hne (j : ℕ) : j + m + l ≠ 0 := by omega
    refine ⟨le_refl 0, ?_, ?_⟩
    · simp [zero_pow (hne _)]
    · rw [backwardErrorMajorant_zero_of_one_le l m hml]; exact htol
  have hBdd : BddAbove S := bddAbove_thetaThresholdSet l m hml tol
  have hθ0 : 0 ≤ thetaThreshold l m tol := thetaThreshold_nonneg l m tol
  have hpart (N : ℕ) :
      ∑ j ∈ Finset.range N,
        |backwardErrorCoeff l m (j + m + l + 1)| * thetaThreshold l m tol ^ (j + m + l) ≤ tol := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let P : ℝ → ℝ := fun θ ↦
      ∑ j ∈ Finset.range N, |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)
    have hP_cont : Continuous P :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.pow _)
    have hev := (Metric.tendsto_nhds.mp (hP_cont.tendsto (thetaThreshold l m tol))) ε hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    have hlt : thetaThreshold l m tol - δ < sSup S := by
      rw [← thetaThreshold_def]; linarith
    obtain ⟨θ, hθS, hθ_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
    have hθ_nonneg : 0 ≤ θ := hθS.1
    have hθ_le : θ ≤ thetaThreshold l m tol := by
      rw [thetaThreshold_def]; exact le_csSup hBdd hθS
    have hdist : dist θ (thetaThreshold l m tol) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hθ_le)]; linarith
    have hP_close := hδ hdist
    rw [Real.dist_eq] at hP_close
    have hPθ_le : P θ ≤ tol := by
      refine (hθS.2.1.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans ?_
      rw [← backwardErrorMajorant_def]; exact hθS.2.2
    change P (thetaThreshold l m tol) ≤ tol + ε
    linarith [neg_le_abs (P θ - P (thetaThreshold l m tol))]
  refine ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hpart, ?_⟩
  rw [backwardErrorMajorant_def]
  exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hpart

/-- Attainment of the upper bound in `\label{2.17}` / `\label{2.19}`:
$\bar{h}_{m+l}(\theta_{m+l}) \le \mathrm{Tol}$ whenever $1 \le m + l$ and $0 \le \mathrm{Tol}$. -/
theorem backwardErrorMajorant_thetaThreshold_le (l m : ℕ) (hml : 1 ≤ m + l)
    {tol : ℝ} (htol : 0 ≤ tol) :
    backwardErrorMajorant l m (thetaThreshold l m tol) ≤ tol :=
  (thetaThreshold_mem_set l m hml htol).2

/-- Relative quasi-backward error identity from Equation `\label{2.16}`:
$\frac{\|\Delta \mathcal{L}_A\|}{\|\mathcal{L}_A\|} =
\frac{\|h_{m+l}(s^{-1}\mathcal{L}_A)\|}{\|s^{-1}\mathcal{L}_A\|}$
for $\Delta \mathcal{L}_A = s\,h_{m+l}(s^{-1}\mathcal{L}_A)$ (`\label{2.15}`) and $s > 0$. -/
theorem rel_quasiBackwardError_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (l m : ℕ) {s : ℝ} (hs : 0 < s) (L : 𝔸) :
    ‖s • backwardErrorH l m ((s⁻¹ : ℝ) • L)‖ / ‖L‖ =
      ‖backwardErrorH l m ((s⁻¹ : ℝ) • L)‖ / ‖(s⁻¹ : ℝ) • L‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), div_mul_eq_div_div_swap, div_inv_eq_mul]
  ring

/-- Relative quasi-backward error bound from the power series `\label{2.10}`: if
$h_{m+l}(M) = \sum_{k=0}^\infty c_{k+m+l+1} M^{k+m+l+1}$ holds and $\|M^k\| \le \theta^k$ for all
$k \ge m + l$, then $\|h_{m+l}(M)\| \le \bar{h}_{m+l}(\theta) \|M\|$. -/
theorem rel_quasiBackwardError_le_of_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (l m : ℕ) {M : 𝔸} {θ : ℝ}
    (hser : HasSum (fun k : ℕ ↦ backwardErrorCoeff l m (k + m + l + 1) • (M ^ (k + m + l + 1)))
      (backwardErrorH l m M))
    (hpow : ∀ k : ℕ, m + l ≤ k → ‖M ^ k‖ ≤ θ ^ k)
    (hmaj : Summable fun j : ℕ ↦ |backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) :
    ‖backwardErrorH l m M‖ ≤ backwardErrorMajorant l m θ * ‖M‖ := by
  have hterm_le (j : ℕ) :
      ‖backwardErrorCoeff l m (j + m + l + 1) • (M ^ (j + m + l + 1))‖ ≤
        (|backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) * ‖M‖ := by
    rw [norm_smul, Real.norm_eq_abs, pow_succ]
    calc
      |backwardErrorCoeff l m (j + m + l + 1)| * ‖M ^ (j + m + l) * M‖
        ≤ |backwardErrorCoeff l m (j + m + l + 1)| * (‖M ^ (j + m + l)‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
      _ ≤ |backwardErrorCoeff l m (j + m + l + 1)| * (θ ^ (j + m + l) * ‖M‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hpow (j + m + l) (by omega)) (norm_nonneg M))
            (abs_nonneg _)
      _ = (|backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) * ‖M‖ := by ring
  have hsum_norm : Summable fun j : ℕ ↦
      ‖backwardErrorCoeff l m (j + m + l + 1) • (M ^ (j + m + l + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hmaj.mul_right ‖M‖)
  calc
    ‖backwardErrorH l m M‖
      = ‖∑' j : ℕ, backwardErrorCoeff l m (j + m + l + 1) • (M ^ (j + m + l + 1))‖ := by
        rw [hser.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖backwardErrorCoeff l m (j + m + l + 1) • (M ^ (j + m + l + 1))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, (|backwardErrorCoeff l m (j + m + l + 1)| * θ ^ (j + m + l)) * ‖M‖ :=
        hsum_norm.tsum_le_tsum hterm_le (hmaj.mul_right ‖M‖)
    _ = backwardErrorMajorant l m θ * ‖M‖ := by rw [tsum_mul_right, backwardErrorMajorant_def]

/-- Relative quasi-backward error bound from Equations `\label{2.18}` and `\label{2.19}`:
if $s > 0$, $L \ne 0$, $1 \le m + l$, $0 \le \mathrm{Tol}$, the segment $[0, s^{-1}L]$ stays
inside $\{M : \|e^{-M} T_{0,m}^{(l)}(M) - 1\| < 1\}$, and
$s^{-1}\|L^k\|^{1/k} \le \theta_{m+l}$ for all $k \ge m + l$ (`\label{2.18}`), then
$\frac{\|\Delta L\|}{\|L\|} \le \bar{h}_{m+l}(\theta_{m+l}) \le \mathrm{Tol}$ (`\label{2.19}`). -/
theorem rel_quasiBackwardError_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (l m : ℕ) (hml : 1 ≤ m + l) {s tol : ℝ} (hs : 0 < s) (htol : 0 ≤ tol)
    {L : 𝔸} (hL : L ≠ 0)
    (hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖NormedSpace.exp (-(t • ((s⁻¹ : ℝ) • L))) *
        taylorExp l m (t • ((s⁻¹ : ℝ) • L)) - 1‖ < 1)
    (h218 : ∀ k : ℕ, m + l ≤ k →
      (s : ℝ)⁻¹ * ‖L ^ k‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ thetaThreshold l m tol) :
    ‖s • backwardErrorH l m ((s⁻¹ : ℝ) • L)‖ / ‖L‖ ≤
        backwardErrorMajorant l m (thetaThreshold l m tol) ∧
      backwardErrorMajorant l m (thetaThreshold l m tol) ≤ tol := by
  set M : 𝔸 := (s⁻¹ : ℝ) • L
  set θ : ℝ := thetaThreshold l m tol
  have ⟨hmaj, hmaj_le⟩ := thetaThreshold_mem_set l m hml htol
  have hpow : ∀ k : ℕ, m + l ≤ k → ‖M ^ k‖ ≤ θ ^ k := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : ((s⁻¹ : ℝ) * ‖L ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) ^ k ≤ θ ^ k :=
      pow_le_pow_left₀ (by positivity) (h218 k hk) k
    have hrpow : (‖L ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) ^ k = ‖L ^ k‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rw [mul_pow, hrpow] at hstep
    dsimp [M]
    rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact hstep
  have hsum_M : Summable fun k : ℕ ↦
      ‖backwardErrorCoeff l m (k + m + l + 1) • (M ^ (k + m + l + 1))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hmaj.mul_right ‖M‖)
    rw [norm_smul, Real.norm_eq_abs, pow_succ]
    calc
      |backwardErrorCoeff l m (k + m + l + 1)| * ‖M ^ (k + m + l) * M‖
        ≤ |backwardErrorCoeff l m (k + m + l + 1)| * (‖M ^ (k + m + l)‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
      _ ≤ |backwardErrorCoeff l m (k + m + l + 1)| * (θ ^ (k + m + l) * ‖M‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hpow (k + m + l) (by omega)) (norm_nonneg M))
            (abs_nonneg _)
      _ = (|backwardErrorCoeff l m (k + m + l + 1)| * θ ^ (k + m + l)) * ‖M‖ := by ring
  have hser : HasSum (fun k : ℕ ↦ backwardErrorCoeff l m (k + m + l + 1) • (M ^ (k + m + l + 1)))
      (backwardErrorH l m M) :=
    hasSum_backwardErrorH_of_ray l m hray hsum_M
  have hM_pos : 0 < ‖M‖ := by
    dsimp [M]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact mul_pos (inv_pos.mpr hs) (norm_pos_iff.mpr hL)
  refine ⟨?_, hmaj_le⟩
  rw [rel_quasiBackwardError_eq l m hs L]
  exact (div_le_iff₀ hM_pos).mpr
    (rel_quasiBackwardError_le_of_series l m hser hpow hmaj)

end QuasiBackwardErrorBounds

end Papers.arxiv_2212_02408
