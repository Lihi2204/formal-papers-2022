/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import «Papers».arxiv_2208_14116.Convergence
public import «Papers».arxiv_2208_14116.Percolation
public import «Papers».arxiv_2208_14116.Quantization

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5 Simulation Models, Parameter Verification, and End-to-End Witness

This module formalizes the numerical simulation setup of `arXiv:2208.14116v1` (Section 5,
`sec_sim` and `fig_graphs`–`fig_x`) together with a complete end-to-end convergence witness for
Theorem 1 (`thm_conv`):

1. **Random-network & packet-drop parameters (`sec_sim`)**:
   - `section5_er_parameters`: Erdős–Rényi network of $n = 20$ nodes with link probability
     $p = 0.3 > 1 / (n - 1) = 1 / 19$ ($n p = 6 > 1$) and mean degree $\langle \mathcal{N} \rangle =
     5.6$ (`erdosRenyiThreshold (56 / 10) = 5 / 28 ≈ 0.1786`, reported as $p_c = 0.177$).
   - `section5_drop_horizons`: verifies the five link-removal probabilities
     $p_l = [0.64, 0.71, 0.79, 0.86, 0.93]$ against packet-drop rates
     $p_d = [0.4, 0.46, 0.54, 0.62, 0.73]$ via `linkRemovalProb` (`Eq. eq_pl`) and proves that the
     corresponding union horizons $B^* = [3, 5, 7, 11, 23]$ satisfy $(2 p_d - p_d^2)^{B^* + 1} <
     0.177$ (`Eq. eq_B*`), so $B \ge 23$ covers all five regimes.
2. **Non-quadratic penalized local cost (`Eq. eq_f_quad2`)**:
   - `section5Cost` and `section5CostDeriv`, incorporating the quadratic term
     $\frac{a_i}{2}(x_i - c_i)^2$, the smooth logistic log-exponential term
     $\log(1 + \exp(l_i(x_i - d_i)))$, and the box-constraint penalty
     $\max\{x_i - M_i, 0\}^2 + \max\{m_i - x_i, 0\}^2$ for $m_i \le M_i$.
   - `section5Cost_hasDerivAt`, `section5Cost_stronglyConvex`, and `section5Cost_repairedAss`:
     proves global $C^1$-differentiability, strong convexity, global Lipschitz gradient, and global
     existence of an optimal allocation on $\sum_{i=1}^n x_i = b$ (including $n = 20, b = 100,
     m_i = 2, M_i = 7$).
3. **Nonlinearities & logarithmic quantizer (`sec_sim` / `sec_alloc`)**:
   - `cubicLinearNodeMap` ($g_n(z) = z + z^3$), `logQuantizer`
     ($q_l(z) = \mathrm{sgn}(z)\exp(\rho\,\mathrm{round}(\log|z|/\rho))$), exact sector bounds
     $\exp(-\rho/2) \le q_l(z)/z \le \exp(\rho/2)$ (`logQuantizer_sector_bounds`), and the
     Section 5 $\rho = 1/256$ bounds $0.998 \le q_l(z)/z \le 1.002$ (`logQuantizer_rho_256_bounds`).
4. **End-to-end Theorem 1 witness (`end_to_end_allocation_witness`)**:
   instantiates `thm_conv` on a concrete $3$-agent time-varying disconnected non-stochastic
   network ($B = 1$, switching between two disconnected $1$-edge symmetric matrices whose union is
   connected) with non-quadratic `section5Cost` objectives and smooth sector-bounded node and link
   nonlinearities, establishing `UniformSpectralBounds` via
   `exists_uniformSpectralBounds_of_finite_range`, `StronglyConvexObjectiveAss`,
   `RepairedNonlinearityAss`, and convergence to $\mathbf{x}^*$.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

/-! ### 1. Section 5 Network and Packet-Drop Parameters -/

section SectionFiveParameters

/-- Section 5 Erdős–Rényi network parameters ($n = 20$, link probability $p = 0.3 > 1/(n - 1)$,
mean degree $\langle \mathcal{N} \rangle = 5.6$, and percolation threshold $p_c = 0.177$). -/
theorem section5_er_parameters :
    let n : ℕ := 20
    let p : ℝ := 3 / 10
    let meanDeg : ℝ := 56 / 10
    let p_c_reported : ℝ := 177 / 1000
    (1 : ℝ) / ((n : ℝ) - 1) < p ∧
      1 < (n : ℝ) * p ∧
      erdosRenyiThreshold meanDeg = 5 / 28 ∧
      |erdosRenyiThreshold meanDeg - p_c_reported| < 2 / 1000 := by
  norm_num [erdosRenyiThreshold]

/-- Section 5 packet-drop rates $p_d = [0.4, 0.46, 0.54, 0.62, 0.73]$, link-removal rates
$p_l = [0.64, 0.71, 0.79, 0.86, 0.93]$, and union horizons $B^* = [3, 5, 7, 11, 23]$ satisfying
$(2 p_d - p_d^2)^{B^* + 1} < p_c = 0.177$ (`Eq. eq_pl` and `Eq. eq_B*`). -/
theorem section5_drop_horizons :
    let p_c : ℝ := 177 / 1000
    (linkRemovalProb (40 / 100) = 64 / 100 ∧
      (2 * (40 / 100 : ℝ) - (40 / 100) ^ 2) ^ (3 + 1) < p_c ∧
      p_c < (2 * (40 / 100 : ℝ) - (40 / 100) ^ 2) ^ 3) ∧
    (|linkRemovalProb (46 / 100) - 71 / 100| < 2 / 1000 ∧
      (2 * (46 / 100 : ℝ) - (46 / 100) ^ 2) ^ (5 + 1) < p_c ∧
      p_c < (2 * (46 / 100 : ℝ) - (46 / 100) ^ 2) ^ 5) ∧
    (|linkRemovalProb (54 / 100) - 79 / 100| < 2 / 1000 ∧
      (2 * (54 / 100 : ℝ) - (54 / 100) ^ 2) ^ (7 + 1) < p_c ∧
      p_c < (2 * (54 / 100 : ℝ) - (54 / 100) ^ 2) ^ 7) ∧
    (|linkRemovalProb (62 / 100) - 86 / 100| < 5 / 1000 ∧
      (2 * (62 / 100 : ℝ) - (62 / 100) ^ 2) ^ (11 + 1) < p_c ∧
      p_c < (2 * (62 / 100 : ℝ) - (62 / 100) ^ 2) ^ 11) ∧
    (|linkRemovalProb (73 / 100) - 93 / 100| < 3 / 1000 ∧
      (2 * (73 / 100 : ℝ) - (73 / 100) ^ 2) ^ (23 + 1) < p_c ∧
      p_c < (93 / 100 : ℝ) ^ 23) := by
  norm_num [linkRemovalProb]

end SectionFiveParameters

/-! ### 2. Non-Quadratic Log-Sum-Exp Objective with Box-Constraint Penalty (`Eq. eq_f_quad2`) -/

section SectionFiveObjective

private def posPartSq (t : ℝ) : ℝ :=
  (max t 0) ^ 2

private lemma hasDerivAt_posPartSq (t : ℝ) : HasDerivAt posPartSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : posPartSq =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with x hx
      simp [posPartSq, max_eq_right (le_of_lt hx)]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max t 0) t := by
      simpa [max_eq_right ht_neg.le] using hasDerivAt_const t (0 : ℝ)
    exact h0.congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      tendsto_zero_iff_abs_tendsto_zero]
    have hlim : Filter.Tendsto (fun h : ℝ ↦ |h|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ abs_nonneg _) (fun h ↦ ?_)
    simp only [Function.comp_apply, zero_add, posPartSq, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    rcases le_or_gt h 0 with hh | hh
    · simp [max_eq_right hh]
    · rw [max_eq_left hh.le, abs_of_pos hh, abs_of_pos (sq_pos_of_pos hh)]
      calc h⁻¹ * h ^ 2 = h := by field_simp
        _ ≤ h := le_rfl
  · have hev : posPartSq =ᶠ[nhds t] fun x : ℝ ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht_pos] with x hx
      simp [posPartSq, max_eq_left (le_of_lt hx)]
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * max t 0) t := by
      simpa [max_eq_left ht_pos.le] using hasDerivAt_pow 2 t
    exact hp.congr_of_eventuallyEq hev

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left y 0, le_abs_self (x - y)])
      (by linarith [le_max_right y 0, abs_nonneg (x - y)]))
  · exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left x 0, neg_le_abs (x - y)])
      (by linarith [le_max_right x 0, abs_nonneg (x - y)]))

/-- Local objective function of Section 5 (`Eq. eq_f_quad2` with box-constraint penalties):
$$f_i(x) = \frac{a}{2}(x - c)^2 + \log(1 + \exp(l(x - d))) +
  \max\{x - M, 0\}^2 + \max\{m - x, 0\}^2.$$ -/
noncomputable def section5Cost (a c l d m M x : ℝ) : ℝ :=
  (a / 2) * (x - c) ^ 2 + Real.log (1 + Real.exp (l * (x - d))) +
    (max (x - M) 0) ^ 2 + (max (m - x) 0) ^ 2

/-- Exact global derivative of `section5Cost a c l d m M` on $\mathbb{R}$. -/
noncomputable def section5CostDeriv (a c l d m M x : ℝ) : ℝ :=
  a * (x - c) + l * Real.exp (l * (x - d)) / (1 + Real.exp (l * (x - d))) +
    2 * max (x - M) 0 - 2 * max (m - x) 0

/-- Everywhere differentiability of `section5Cost a c l d m M` with derivative
`section5CostDeriv a c l d m M`. -/
theorem section5Cost_hasDerivAt (a c l d m M x : ℝ) :
    HasDerivAt (section5Cost a c l d m M) (section5CostDeriv a c l d m M x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (a / 2) * (t - c) ^ 2) (a * (x - c)) x := by
    have hd := ((hasDerivAt_pow 2 (x - c)).comp_of_eq x
      ((hasDerivAt_id x).sub_const c) rfl).const_mul (a / 2)
    exact hd.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (l * (t - d))))
      (l * Real.exp (l * (x - d)) / (1 + Real.exp (l * (x - d)))) x := by
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (l * (t - d)))
        (Real.exp (l * (x - d)) * l) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ l * (t - d)) l x := by
        have := ((hasDerivAt_id x).sub_const d).const_mul l
        exact this.congr_deriv (by ring)
      simpa using ha.exp.const_add 1
    have hpos : 1 + Real.exp (l * (x - d)) ≠ 0 := by positivity
    have hlog := (Real.hasDerivAt_log hpos).comp_of_eq x hexp rfl
    exact hlog.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ posPartSq (t - M)) (2 * max (x - M) 0) x := by
    have hd := (hasDerivAt_posPartSq (x - M)).comp_of_eq x
      ((hasDerivAt_id x).sub_const M) rfl
    exact hd.congr_deriv (by ring)
  have h4 : HasDerivAt (fun t : ℝ ↦ posPartSq (m - t)) (-(2 * max (m - x) 0)) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ m - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub m
    have hd := (hasDerivAt_posPartSq (m - x)).comp_of_eq x hsub rfl
    exact hd.congr_deriv (by ring)
  have hsum := ((h1.add h2).add h3).add h4
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [section5Cost, posPartSq]
  · simp [section5CostDeriv]; ring

private lemma logTerm_deriv_bounds (l d x y : ℝ) (hxy : x ≤ y) :
    0 ≤ l * Real.exp (l * (y - d)) / (1 + Real.exp (l * (y - d))) -
        l * Real.exp (l * (x - d)) / (1 + Real.exp (l * (x - d))) ∧
      l * Real.exp (l * (y - d)) / (1 + Real.exp (l * (y - d))) -
        l * Real.exp (l * (x - d)) / (1 + Real.exp (l * (x - d))) ≤
        (l ^ 2 / 4) * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ l * Real.exp (l * (t - d)) / (1 + Real.exp (l * (t - d)))
    let g' : ℝ → ℝ := fun t ↦ l ^ 2 * Real.exp (l * (t - d)) / (1 + Real.exp (l * (t - d))) ^ 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ ↦ l * (s - d)) l t :=
        (((hasDerivAt_id t).sub_const d).const_mul l).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (l * (s - d)))
          (Real.exp (l * (t - d)) * l) t := by
        simpa using ha.exp.const_add 1
      have hpos : 1 + Real.exp (l * (t - d)) ≠ 0 := by positivity
      exact ((ha.exp.const_mul l).div hexp hpos).congr_deriv (by dsimp [g']; ring)
    have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont.continuousOn fun t _ ↦ hg_deriv t
    have hdiff : g y - g x = g' c * (y - x) := ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc).symm
    have h0 : 0 ≤ g' c := by dsimp [g']; positivity
    have hle : g' c ≤ l ^ 2 / 4 := by
      dsimp [g']
      have hden : 0 < (1 + Real.exp (l * (c - d))) ^ 2 := by positivity
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith [sq_nonneg (1 - Real.exp (l * (c - d))), sq_nonneg l]
    change 0 ≤ g y - g x ∧ g y - g x ≤ (l ^ 2 / 4) * (y - x)
    rw [hdiff]
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hxy)⟩

private lemma section5CostDeriv_bounds_of_le (a c l d m M : ℝ) {v u : ℝ}
    (hva : 2 * v ≤ a) (hau : a + l ^ 2 / 4 + 4 ≤ 2 * u) {x y : ℝ} (hxy : x ≤ y) :
    2 * v * (y - x) ≤ section5CostDeriv a c l d m M y - section5CostDeriv a c l d m M x ∧
      section5CostDeriv a c l d m M y - section5CostDeriv a c l d m M x ≤ 2 * u * (y - x) := by
  have hdx : 0 ≤ y - x := sub_nonneg.mpr hxy
  obtain ⟨hlog0, hlog_up⟩ := logTerm_deriv_bounds l d x y hxy
  have hM_low : 0 ≤ max (y - M) 0 - max (x - M) 0 :=
    sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hxy M))
  have hm_low : 0 ≤ max (m - x) 0 - max (m - y) 0 :=
    sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_left hxy m))
  have hM_up : max (y - M) 0 - max (x - M) 0 ≤ y - x := by
    have h1 := (le_abs_self _).trans (abs_max_zero_sub_le (y - M) (x - M))
    have h2 : |(y - M) - (x - M)| = y - x := by
      rw [show (y - M) - (x - M) = y - x by ring, abs_of_nonneg hdx]
    linarith
  have hm_up : max (m - x) 0 - max (m - y) 0 ≤ y - x := by
    have h1 := (le_abs_self _).trans (abs_max_zero_sub_le (m - x) (m - y))
    have h2 : |(m - x) - (m - y)| = y - x := by
      rw [show (m - x) - (m - y) = y - x by ring, abs_of_nonneg hdx]
    linarith
  have ha_low : 2 * v * (y - x) ≤ a * (y - x) := mul_le_mul_of_nonneg_right hva hdx
  have hau_mul : (a + l ^ 2 / 4 + 4) * (y - x) ≤ 2 * u * (y - x) :=
    mul_le_mul_of_nonneg_right hau hdx
  dsimp [section5CostDeriv]
  constructor <;> linarith

/-- For any nonempty agent set `V` with positive quadratic curvature $2 v \le a_i$ ($v > 0$)
and uniform upper curvature bound $a_i + \frac{l_i^2}{4} + 4 \le 2 u$, the Section 5 penalized
objective family `section5Cost (a i) (c i) (l i) (d i) (m i) (M i)` satisfies
`StronglyConvexObjectiveAss`. -/
theorem section5Cost_stronglyConvex {V : Type*} [Nonempty V] (a c l d m M : V → ℝ)
    {v u : ℝ} (hv : 0 < v) (hva : ∀ i : V, 2 * v ≤ a i)
    (hau : ∀ i : V, a i + l i ^ 2 / 4 + 4 ≤ 2 * u) :
    StronglyConvexObjectiveAss
      (fun i x ↦ section5Cost (a i) (c i) (l i) (d i) (m i) (M i) x)
      (fun i x ↦ section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) x) v u := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hvu : v ≤ u := by linarith [hva i₀, hau i₀, sq_nonneg (l i₀)]
  refine ⟨hv, hvu, fun i x ↦ section5Cost_hasDerivAt (a i) (c i) (l i) (d i) (m i) (M i) x,
    fun i x y hxy ↦ (section5CostDeriv_bounds_of_le (a i) (c i) (l i) (d i) (m i) (M i)
      (hva i) (hau i) hxy).1,
    fun i x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨hlow, hup⟩ := section5CostDeriv_bounds_of_le (a i) (c i) (l i) (d i) (m i) (M i)
      (hva i) (hau i) hxy
    have hnn : 0 ≤ section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) y -
        section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) x :=
      (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)).trans hlow
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hup
  · obtain ⟨hlow, hup⟩ := section5CostDeriv_bounds_of_le (a i) (c i) (l i) (d i) (m i) (M i)
      (hva i) (hau i) hyx
    have hnn : 0 ≤ section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) x -
        section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) y :=
      (mul_nonneg (by positivity) (sub_nonneg.mpr hyx)).trans hlow
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hup

/-- Under the hypotheses of `section5Cost_stronglyConvex`, the Section 5 penalized objective family
satisfies `RepairedLocalObjectiveAss` for every resource demand $b \in \mathbb{R}$. -/
theorem section5Cost_repairedAss {V : Type*} [Fintype V] [Nonempty V] (a c l d m M : V → ℝ)
    (b : ℝ) {v u : ℝ} (hv : 0 < v) (hva : ∀ i : V, 2 * v ≤ a i)
    (hau : ∀ i : V, a i + l i ^ 2 / 4 + 4 ≤ 2 * u) :
    RepairedLocalObjectiveAss
      (fun i x ↦ section5Cost (a i) (c i) (l i) (d i) (m i) (M i) x)
      (fun i x ↦ section5CostDeriv (a i) (c i) (l i) (d i) (m i) (M i) x) b u := by
  refine stronglyConvexObjectiveAss_to_repaired
    (section5Cost_stronglyConvex a c l d m M hv hva hau)
    ⟨fun _ ↦ b / (Fintype.card V : ℝ), ?_⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [IsFeasibleAllocation, mul_div_cancel₀ _ hcard]

end SectionFiveObjective

/-! ### 3. Section 5 Nonlinearities and Logarithmic Quantizer -/

section SectionFiveNonlinearities

/-- Section 5 cubic-plus-linear node nonlinearity $g_n(z) = z + z^3$ (`drop_comm.tex` line 355). -/
def cubicLinearNodeMap (z : ℝ) : ℝ :=
  z + z ^ 3

/-- On any bounded interval $|z| \le R$, `cubicLinearNodeMap` is odd, vanishes at `0`, and satisfies
the sector bounds $1 \le g_n(z) / z \le 1 + R^2$; for $R \le \sqrt{146}$, $1 \le g_n(z) / z \le 147$
as reported in Section 5 (`drop_comm.tex` line 355). -/
theorem cubicLinearNodeMap_section5_bounds :
    (∀ z : ℝ, cubicLinearNodeMap (-z) = -cubicLinearNodeMap z) ∧
      cubicLinearNodeMap 0 = 0 ∧
      (∀ z : ℝ, z ≠ 0 → z ^ 2 ≤ 146 →
        1 ≤ cubicLinearNodeMap z / z ∧ cubicLinearNodeMap z / z ≤ 147) := by
  refine ⟨fun z ↦ by dsimp [cubicLinearNodeMap]; ring, by simp [cubicLinearNodeMap],
    fun z hz hsq ↦ ?_⟩
  have hdiv : cubicLinearNodeMap z / z = 1 + z ^ 2 := by
    dsimp [cubicLinearNodeMap]; field_simp
  rw [hdiv]
  exact ⟨by linarith [sq_nonneg z], by linarith⟩

/-- Uniform quantizer $q_u(z) = \rho \, \mathrm{round}(z / \rho)$ (`drop_comm.tex` line 224). -/
noncomputable def uniformQuantizer (ρ z : ℝ) : ℝ :=
  ρ * (round (z / ρ) : ℝ)

/-- Logarithmic quantizer $q_l(z) = \mathrm{sgn}(z)\exp(q_u(\log |z|))$ (`drop_comm.tex` line 223).
-/
noncomputable def logQuantizer (ρ z : ℝ) : ℝ :=
  if z = 0 then 0
  else (if 0 < z then 1 else -1) * Real.exp (uniformQuantizer ρ (Real.log |z|))

/-- For any quantization step $\rho > 0$, `logQuantizer ρ` satisfies `LiteralNonlinearityAss` with
exact sector bounds $\exp(-\rho / 2) \le q_l(z) / z \le \exp(\rho / 2)$. -/
theorem logQuantizer_sector_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    LiteralNonlinearityAss (logQuantizer ρ) (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) := by
  have hquot : ∀ z : ℝ, z ≠ 0 →
      logQuantizer ρ z / z = Real.exp (uniformQuantizer ρ (Real.log |z|) - Real.log |z|) := by
    intro z hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hnot : ¬(0 < z) := not_lt.mpr hneg.le
      have habs : |z| = -z := abs_of_neg hneg
      have hz_exp : Real.exp (Real.log |z|) = -z := by
        rw [Real.exp_log (abs_pos.mpr hz), habs]
      have hdiv : (-1 * Real.exp (uniformQuantizer ρ (Real.log |z|))) / z =
          Real.exp (uniformQuantizer ρ (Real.log |z|)) / Real.exp (Real.log |z|) := by
        rw [hz_exp]
        ring
      simp only [logQuantizer, hz, ↓reduceIte, hnot]
      rw [hdiv, ← Real.exp_sub]
    · have habs : |z| = z := abs_of_pos hpos
      have hz_eq : z = Real.exp (Real.log |z|) := by
        rw [Real.exp_log (abs_pos.mpr hz), habs]
      simp only [logQuantizer, hz, ↓reduceIte, hpos, one_mul]
      rw [Real.exp_sub, ← hz_eq]
  have herr : ∀ u : ℝ, -ρ / 2 ≤ uniformQuantizer ρ u - u ∧ uniformQuantizer ρ u - u ≤ ρ / 2 := by
    intro u
    have hround : |u / ρ - (round (u / ρ) : ℝ)| ≤ 1 / 2 := abs_sub_round (u / ρ)
    have hmul := mul_le_mul_of_nonneg_left hround hρ.le
    have hdiff : ρ * |u / ρ - (round (u / ρ) : ℝ)| = |u - uniformQuantizer ρ u| := by
      have h1 : u - uniformQuantizer ρ u = ρ * (u / ρ - (round (u / ρ) : ℝ)) := by
        dsimp [uniformQuantizer]
        field_simp [hρ.ne']
      rw [h1, abs_mul, abs_of_pos hρ]
    rw [hdiff, abs_sub_comm, abs_le] at hmul
    exact ⟨by linarith [hmul.1], by linarith [hmul.2]⟩
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), fun z ↦ ?_, by simp [logQuantizer],
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz : z = 0
    · subst hz; simp [logQuantizer]
    · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have h1 : 0 < -z := neg_pos.mpr hneg
        have h2 : ¬(0 < z) := not_lt.mpr hneg.le
        simp [logQuantizer, hz, hnz, h1, h2]
      · have h1 : ¬(0 < -z) := not_lt.mpr (neg_nonpos.mpr hpos.le)
        simp [logQuantizer, hz, hnz, hpos, h1]
  · have hq := hquot z hz
    have hpos : 0 < logQuantizer ρ z / z := hq ▸ Real.exp_pos _
    have hprod : logQuantizer ρ z * z = (logQuantizer ρ z / z) * z ^ 2 := by
      field_simp
    rw [hprod]
    exact mul_pos hpos (sq_pos_of_ne_zero hz)
  · rw [hquot z hz]
    obtain ⟨h1, h2⟩ := herr (Real.log |z|)
    exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩

/-- Uniform quantization error bound: for any $\rho > 0$ and $z \in \mathbb{R}$,
$|q_u(z) - z| \le \rho / 2$ (`drop_comm.tex` line 224). -/
theorem uniformQuantizer_error_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    |uniformQuantizer ρ z - z| ≤ ρ / 2 := by
  have hround : |z / ρ - (round (z / ρ) : ℝ)| ≤ 1 / 2 := abs_sub_round (z / ρ)
  have hmul := mul_le_mul_of_nonneg_left hround hρ.le
  have hdiff : ρ * |z / ρ - (round (z / ρ) : ℝ)| = |z - uniformQuantizer ρ z| := by
    have h1 : z - uniformQuantizer ρ z = ρ * (z / ρ - (round (z / ρ) : ℝ)) := by
      dsimp [uniformQuantizer]
      field_simp [hρ.ne']
    rw [h1, abs_mul, abs_of_pos hρ]
  rw [hdiff, abs_sub_comm] at hmul
  linarith

/-- **Uniform-quantization neighborhood convergence** (`drop_comm.tex` line 224):
instantiating `quantized_neighborhood_convergence` with the paper's uniform link quantizer
`uniformQuantizer ρ` ($\rho > 0$, $\Delta = \rho / 2$, approximating $g_l = \mathrm{id}$),
there exist a unique optimizer $\mathbf{x}^*$ and a uniform constant $C_{\mathrm{err}} \ge 0$
(independent of $\rho$ and $\mathbf{x}_0$) such that for every resolution $\rho > 0$ and feasible
initialization $\mathbf{x}_0$, trajectories remain primal-feasible for all $k$ and enter the
$C_{\mathrm{err}} (\rho / 2)^2 + \varepsilon$ neighborhood of the optimal cost $F(\mathbf{x}^*)$
in finite time for every $\varepsilon > 0$. -/
theorem uniformQuantizer_neighborhood_convergence {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ}
    {b v u : ℝ} (hsc : StronglyConvexObjectiveAss f f' v u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n : ℝ → ℝ} {κ_n K_n : ℝ}
    (hgn : NodeNonlinearityAss g_n κ_n K_n)
    (hgn_lip : ∀ a b : ℝ, |g_n a - g_n b| ≤ K_n * |a - b|)
    (η : ℝ) (hη_pos : 0 < η)
    (hη_lt : η * ((B : ℝ) + 1) < stepSizeThreshold κ_n K_n 1 1 u lam2 lamn) :
    ∃ (x_star : V → ℝ) (C_err : ℝ), IsOptimalAllocation f b x_star ∧ 0 ≤ C_err ∧
      ∀ (ρ : ℝ), 0 < ρ → ∀ (x₀ : V → ℝ), IsFeasibleAllocation b x₀ →
        (∀ k : ℕ, IsFeasibleAllocation b
          (allocSeq f' W_seq g_n (uniformQuantizer ρ) η x₀ k)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          totalObjective f (allocSeq f' W_seq g_n (uniformQuantizer ρ) η x₀ k) -
            totalObjective f x_star ≤ C_err * (ρ / 2) ^ 2 + ε) := by
  obtain ⟨x_star, C_err, hx_star, hC_nn, hall⟩ :=
    quantized_neighborhood_convergence (g_l := id) hsc hspec
      ⟨hgn, ⟨zero_lt_one, le_rfl, fun _ ↦ rfl, rfl,
        fun a b hab ↦ by simp [div_self (sub_ne_zero.mpr hab)]⟩⟩
      hgn_lip η hη_pos hη_lt
  exact ⟨x_star, C_err, hx_star, hC_nn, fun ρ hρ x₀ hx₀ ↦
    hall (uniformQuantizer ρ) (ρ / 2) (by positivity) (uniformQuantizer_error_le hρ) x₀ hx₀⟩

/-- Section 5 logarithmic quantization sector bounds for $\rho = 1 / 256$
(`drop_comm.tex` line 355): `logQuantizer (1 / 256)` satisfies `LiteralNonlinearityAss` with
$\kappa_l = 0.998 \le e^{-1/512}$ and $\mathcal{K}_l = 1.002 \ge e^{1/512}$. -/
theorem logQuantizer_rho_256_bounds :
    let ρ : ℝ := 1 / 256
    LiteralNonlinearityAss (logQuantizer ρ) (998 / 1000) (1002 / 1000) := by
  intro ρ
  obtain ⟨_, _, hodd, h0, hsign, hsec⟩ := logQuantizer_sector_bounds (ρ := ρ) (by norm_num [ρ])
  have hneg_exp : (511 / 512 : ℝ) ≤ Real.exp (-ρ / 2) := by
    have h1 := Real.add_one_le_exp (-ρ / 2)
    have hval : -ρ / 2 + 1 = 511 / 512 := by dsimp [ρ]; norm_num
    linarith
  have hlow : (998 / 1000 : ℝ) ≤ Real.exp (-ρ / 2) := by linarith
  have hhigh : Real.exp (ρ / 2) ≤ 1002 / 1000 := by
    have hprod : Real.exp (-ρ / 2) * Real.exp (ρ / 2) = 1 := by
      rw [← Real.exp_add, show -ρ / 2 + ρ / 2 = 0 by ring, Real.exp_zero]
    have hmul : (511 / 512 : ℝ) * Real.exp (ρ / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg_exp (Real.exp_pos (ρ / 2)).le
      linarith
    linarith
  exact ⟨by norm_num, by norm_num, hodd, h0, hsign,
    fun z hz ↦ ⟨hlow.trans (hsec z hz).1, (hsec z hz).2.trans hhigh⟩⟩

end SectionFiveNonlinearities

/-! ### 4. End-to-End Convergence Witness on a Switching Disconnected Lossy Network -/

section EndToEndWitness

/-- Smooth odd incrementally sector-bounded nonlinearity $g(z) = 2 z + \frac{z}{1 + z^2}$,
satisfying $1 \le \frac{g(a) - g(b)}{a - b} \le 3$ for all $a \ne b$. Used in
`end_to_end_allocation_witness` to demonstrate Theorem 1 with genuinely nonlinear node and link
mappings. -/
noncomputable def smoothSectorMap (z : ℝ) : ℝ :=
  2 * z + z / (1 + z ^ 2)

/-- `smoothSectorMap` satisfies `RepairedNonlinearityAss` (both `NodeNonlinearityAss` and
`LinkNonlinearityAss`) with sector constants $\kappa = 1, \mathcal{K} = 3$. -/
theorem smoothSectorMap_repairedNonlinearityAss :
    RepairedNonlinearityAss smoothSectorMap smoothSectorMap 1 3 1 3 := by
  have hodd : ∀ z : ℝ, smoothSectorMap (-z) = -smoothSectorMap z := fun z ↦ by
    dsimp [smoothSectorMap]; ring
  have h0 : smoothSectorMap 0 = 0 := by simp [smoothSectorMap]
  have hinc : ∀ a b : ℝ, a ≠ b →
      1 ≤ (smoothSectorMap a - smoothSectorMap b) / (a - b) ∧
        (smoothSectorMap a - smoothSectorMap b) / (a - b) ≤ 3 := by
    intro a b hab
    have hda : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hdb : (0 : ℝ) < 1 + b ^ 2 := by positivity
    have hden : (0 : ℝ) < (1 + a ^ 2) * (1 + b ^ 2) := mul_pos hda hdb
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    have heq : (smoothSectorMap a - smoothSectorMap b) / (a - b) =
        2 + (1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      dsimp [smoothSectorMap]
      field_simp
      ring
    rw [heq]
    have hlow : -1 ≤ (1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a * b)]
    have hhigh : (1 - a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (a + b), sq_nonneg (a * b)]
    exact ⟨by linarith, by linarith⟩
  have hnode : NodeNonlinearityAss smoothSectorMap 1 3 :=
    ⟨zero_lt_one, by norm_num, hodd, h0, fun w hw ↦ by
      simpa [h0] using hinc w 0 hw⟩
  exact ⟨hnode, ⟨zero_lt_one, by norm_num, hodd, h0, hinc⟩⟩

/-- First 1-edge symmetric non-stochastic weight matrix on `Fin 3` (edge $\{0, 1\}$ of weight `2`;
node `2` is isolated). -/
def lossyEdgeMatrix01 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0

/-- Second 1-edge symmetric non-stochastic weight matrix on `Fin 3` (edge $\{1, 2\}$ of weight `3`;
node `0` is isolated). -/
def lossyEdgeMatrix12 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3 else 0

/-- Periodic switching network `lossySwitchingSeq k` alternating between `lossyEdgeMatrix01` and
`lossyEdgeMatrix12`. At every single step `k`, the network is disconnected and non-stochastic, but
over every $B + 1 = 2$ steps ($B = 1$) the union network is connected. -/
def lossySwitchingSeq (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k % 2 = 0 then lossyEdgeMatrix01 else lossyEdgeMatrix12

/-- **End-to-end Theorem 1 witness (`end_to_end_allocation_witness`)**:
On `V = Fin 3`, the time-varying lossy network `lossySwitchingSeq` satisfies
`UniformSpectralBounds lossySwitchingSeq 1 lam2 lamn` for positive spectral bounds
$0 < \lambda_2 \le \lambda_n$, the non-quadratic penalized Section 5 objectives
`f i x := section5Cost 2 i 1 0 2 7 x` satisfy `RepairedLocalObjectiveAss f f' 15 4`, and the
genuinely nonlinear odd mapping `smoothSectorMap` satisfies `RepairedNonlinearityAss` with
$\kappa_n = \kappa_l = 1$ and $\mathcal{K}_n = \mathcal{K}_l = 3$. For any step size $0 < \eta$
with $2 \eta < \overline{\eta}$, Algorithm 1 starting from $x_0 = (5, 5, 5)$ maintains all-time
feasibility $\sum_{i=0}^2 x_i(k) = 15$ and converges to the unique global minimizer
$\mathbf{x}^*$. -/
theorem end_to_end_allocation_witness :
    let f : Fin 3 → ℝ → ℝ := fun i x ↦ section5Cost 2 (i.val : ℝ) 1 0 2 7 x
    let f' : Fin 3 → ℝ → ℝ := fun i x ↦ section5CostDeriv 2 (i.val : ℝ) 1 0 2 7 x
    let g : ℝ → ℝ := smoothSectorMap
    let x₀ : Fin 3 → ℝ := fun _ ↦ 5
    RepairedLocalObjectiveAss f f' 15 4 ∧
      RepairedNonlinearityAss g g 1 3 1 3 ∧
      IsFeasibleAllocation 15 x₀ ∧
      ∃ lam2 lamn : ℝ,
        UniformSpectralBounds lossySwitchingSeq 1 lam2 lamn ∧
        0 < stepSizeThreshold 1 3 1 3 4 lam2 lamn ∧
        ∀ η : ℝ, 0 < η → η * ((1 : ℝ) + 1) < stepSizeThreshold 1 3 1 3 4 lam2 lamn →
          ∃ x_star : Fin 3 → ℝ, IsOptimalAllocation f 15 x_star ∧
            (∀ y : Fin 3 → ℝ, IsOptimalAllocation f 15 y → y = x_star) ∧
            (∀ k : ℕ, IsFeasibleAllocation 15 (allocSeq f' lossySwitchingSeq g g η x₀ k)) ∧
            Antitone (fun k : ℕ ↦ totalObjective f (allocSeq f' lossySwitchingSeq g g η x₀ k)) ∧
            (∀ i : Fin 3,
              Filter.Tendsto (fun k : ℕ ↦ allocSeq f' lossySwitchingSeq g g η x₀ k i)
                Filter.atTop (nhds (x_star i))) ∧
            Filter.Tendsto
              (fun k : ℕ ↦ totalObjective f (allocSeq f' lossySwitchingSeq g g η x₀ k))
              Filter.atTop (nhds (totalObjective f x_star)) := by
  intro f f' g x₀
  have hloc : RepairedLocalObjectiveAss f f' 15 4 :=
    section5Cost_repairedAss (fun _ : Fin 3 ↦ (2 : ℝ)) (fun i : Fin 3 ↦ (i.val : ℝ))
      (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ))
      (fun _ : Fin 3 ↦ (7 : ℝ)) 15 (v := 1) (u := 4) zero_lt_one
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hnonlin : RepairedNonlinearityAss g g 1 3 1 3 := smoothSectorMap_repairedNonlinearityAss
  have hx₀ : IsFeasibleAllocation 15 x₀ := by
    simp [IsFeasibleAllocation, x₀]; norm_num
  have hnonneg : ∀ k : ℕ, ∀ i j : Fin 3, 0 ≤ lossySwitchingSeq k i j := by
    intro k i j
    by_cases hk : k % 2 = 0 <;>
      simp [lossySwitchingSeq, lossyEdgeMatrix01, lossyEdgeMatrix12, hk] <;>
      split_ifs <;> norm_num
  have hsymm : ∀ k : ℕ, (lossySwitchingSeq k).IsSymm := by
    intro k
    ext i j
    dsimp [lossySwitchingSeq, lossyEdgeMatrix01, lossyEdgeMatrix12]
    split_ifs with hk <;> fin_cases i <;> fin_cases j <;> rfl
  have hunion_eq : ∀ k : ℕ,
      ∑ s : Fin 2, lossySwitchingSeq (k + s.val) = lossyEdgeMatrix01 + lossyEdgeMatrix12 := by
    intro k
    rw [Fin.sum_univ_two]
    dsimp [lossySwitchingSeq]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp [hk0, hk1']
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp [hk1, hk0', add_comm]
  have hfin : (Set.range fun k : ℕ ↦ ∑ s : Fin 2, lossySwitchingSeq (k + s.val)).Finite := by
    refine (Set.finite_singleton (lossyEdgeMatrix01 + lossyEdgeMatrix12)).subset ?_
    rintro _ ⟨k, rfl⟩
    exact Set.mem_singleton_iff.mpr (hunion_eq k)
  have hconn : ∀ k : ℕ,
      (∑ s : Fin 2, lossySwitchingSeq (k + s.val)).supportSimpleGraph.Connected := by
    intro k
    rw [hunion_eq k]
    let G := (lossyEdgeMatrix01 + lossyEdgeMatrix12).supportSimpleGraph
    have hadj01 : G.Adj 0 1 := by
      rw [Matrix.supportSimpleGraph_adj]
      refine ⟨by decide, ?_, ?_⟩ <;> simp [lossyEdgeMatrix01, lossyEdgeMatrix12]
    have hadj21 : G.Adj 2 1 := by
      rw [Matrix.supportSimpleGraph_adj]
      refine ⟨by decide, ?_, ?_⟩ <;> simp [lossyEdgeMatrix01, lossyEdgeMatrix12]
    have hreach1 : ∀ u : Fin 3, G.Reachable u 1 := by
      intro u
      fin_cases u
      · exact hadj01.reachable
      · exact .refl 1
      · exact hadj21.reachable
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach1 u).trans (hreach1 v).symm
  obtain ⟨lam2, lamn, hspec⟩ :=
    exists_uniformSpectralBounds_of_finite_range lossySwitchingSeq 1 hnonneg hsymm hfin hconn
  have hthresh : 0 < stepSizeThreshold 1 3 1 3 4 lam2 lamn :=
    stepSizeThreshold_pos zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      hspec.1 hspec.2.1
  refine ⟨hloc, hnonlin, hx₀, lam2, lamn, hspec, hthresh, fun η hη_pos hη_lt ↦ ?_⟩
  exact thm_conv hloc hspec hnonlin x₀ hx₀ η hη_pos (by simpa using hη_lt)

end EndToEndWitness

end Papers.arxiv_2208_14116
