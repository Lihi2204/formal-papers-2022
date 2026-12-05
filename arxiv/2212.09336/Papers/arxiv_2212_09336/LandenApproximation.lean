module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2212_09336.GrotzschModulus
public import Papers.arxiv_2212_09336.HerschPflugerBounds
public import Papers.arxiv_2212_09336.LandenSequence

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic

/-!
# Landen Approximations for $\mu$, $\mu^{-1}$, and $\varphi_K$

This module formalizes Section 3 of Rahim Kargar, Oona Rainio, and Matti
Vuorinen, *Landen transformations applied to approximation* (`arXiv:2212.09336`), developing
two-sided Landen approximations for the Grötzsch ring modulus $\mu(r)$, its inverse
$\mu^{-1}(y)$, and the Hersch–Pfluger distortion function $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$.

## Main declarations

* `Papers.arxiv_2212_09336.grotzschMu_add_log_strictAntiOn_and_range`,
  `Papers.arxiv_2212_09336.two_zpow_mul_log_inv_lt_grotzschMu_lt`,
  `Papers.arxiv_2212_09336.grotzschMu_bounds_p_one`: Lemma 3.1.
* `Papers.arxiv_2212_09336.tendsto_two_zpow_mul_bound_grotzschMu`,
  `Papers.arxiv_2212_09336.tendsto_two_zpow_mul_u2_v2_grotzschMu`: asymptotic convergence
  $\lim_{p \to -\infty} 2^p u(L(r, p)) = \lim_{p \to -\infty} 2^p v(L(r, p)) = \mu(r)$
  (Proposition 3.2 `\label{prop lim for 2 p u}` and Remark 3.3).
* `Papers.arxiv_2212_09336.landenSeq_inv_bounds_grotzschMuInv`: general Landen enclosure
  $L(u^{-1}(2^{-p} y), -p) < \mu^{-1}(y) < L(v^{-1}(2^{-p} y), -p)$ (Proposition 3.4
  `\label{prop ineq for L}`).
* `Papers.arxiv_2212_09336.muInvLowerApprox1`–`muInvUpperApprox3` and their enclosure theorems:
  the six explicit Landen approximations $f_1, g_1, f_2, g_2, f_3, g_3$ for $\mu^{-1}(y)$
  (Remark 3.5 `\label{rem application}`).
* `Papers.arxiv_2212_09336.muInvUpperApprox3_neg_one`,
  `Papers.arxiv_2212_09336.muInvUpperApprox3_neg_two`,
  `Papers.arxiv_2212_09336.grotzschMu_upper_p_one`,
  `Papers.arxiv_2212_09336.grotzschMu_upper_p_two`: closed-form formulas for $p = 1, 2$
  (Table 6 `\label{PhiFunc}`).
* `Papers.arxiv_2212_09336.landenPhiApprox`,
  `Papers.arxiv_2212_09336.grotzschMuInv_div_eq_landenSeq`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_eq_landenSeq`,
  `Papers.arxiv_2212_09336.grotzschMuInv_div_lt_landenPhiApprox`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_lt_landenPhiApprox`,
  `Papers.arxiv_2212_09336.herschPflugerPhi_lt_landenPhiApprox_one`,
  `Papers.arxiv_2212_09336.landenPhiApprox_zero`,
  `Papers.arxiv_2212_09336.landenPhiApprox_one`,
  `Papers.arxiv_2212_09336.landenMuPhiApprox`: the Landen approximation $L_\varphi(K, r, p)$
  (Eq. `\eqref{varphi approx}`, Table 7 `\label{PhiApp}`) and $LM(K, r, p)$
  (Eq. `\eqref{varphi approx 2}`).
* `Papers.arxiv_2212_09336.landenPhiApprox_eq_exp_log`,
  `Papers.arxiv_2212_09336.landenPhiApprox_one_lt_rpow`,
  `Papers.arxiv_2212_09336.landenPhiApprox_one_not_well_defined_witness`: equivalence with
  the exponential-logarithmic formula `LPhi[K, r, p]`, comparison
  $L_\varphi(K, r, 1) < 4^{1 - 1/K} r^{1/K}$ (`\eqref{basic}`), and breakdown of
  $4^{1 - 1/K} L(r, -1)^{1/K} < 1$ at $K = 2, r = 9/10$ (Remark `\label{rmkLPhi}`).

## Source correspondence

* `pafa-KRV20240520.tex`:
  * Lemma 3.1 (`\label{muMonot}`, lines 664–683): `grotzschMu_add_log_strictAntiOn_and_range`,
    `two_zpow_mul_log_inv_lt_grotzschMu_lt`, `grotzschMu_bounds_p_one`.
  * Proposition 3.2 (`\label{prop lim for 2 p u}`, lines 692–708) & Remark 3.3 (lines 710–712):
    `tendsto_two_zpow_mul_bound_grotzschMu`, `tendsto_two_zpow_mul_u2_v2_grotzschMu`.
  * Proposition 3.4 (`\label{prop ineq for L}`, lines 717–730):
    `landenSeq_inv_bounds_grotzschMuInv`.
  * Remark 3.5 (`\label{rem application}`, lines 732–774):
    `muInvLowerApprox1`–`muInvUpperApprox3` and enclosure theorems.
  * Table 6 (`\label{PhiFunc}`, lines 850–870): `muInvUpperApprox3_neg_one`,
    `muInvUpperApprox3_neg_two`, `grotzschMu_upper_p_one`, `grotzschMu_upper_p_two`.
  * Nonsec 3.6 (`\label{varphi fun sec}` & Table 7 `\label{PhiApp}`, lines 874–909):
    `landenPhiApprox`, `grotzschMuInv_div_eq_landenSeq`, `herschPflugerPhi_eq_landenSeq`,
    `grotzschMuInv_div_lt_landenPhiApprox`, `herschPflugerPhi_lt_landenPhiApprox`,
    `herschPflugerPhi_lt_landenPhiApprox_one`, `landenPhiApprox_zero`, `landenPhiApprox_one`,
    `landenMuPhiApprox`, `landenMuPhiApprox_mem_Ioc`, `landenMuPhiApprox_mem_Ioo`.
  * Nonsec 3.7 (`\label{rmkLPhi}`, lines 911–937): `landenPhiApprox_eq_exp_log`,
    `landenPhiApprox_one_lt_rpow`, `landenPhiApprox_one_not_well_defined_witness`.

## Formalization Notes

* Table 6 (`\label{PhiFunc}`, `pafa-KRV20240520.tex`, lines 850–870): the middle column header
  is printed as $\mu^{-1}(y)$ while rows $p = 1, 2$ write $\max\{2r, \log 4\}$ and
  $\max\{4r, \log 4\}$ with $r$ in place of $y$. `muInvUpperApprox3_neg_one` and
  `muInvUpperApprox3_neg_two` formalize the closed-form expressions in $y$ (see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set
open scoped Topology

/-! ### Lemma 3.1: Monotonicity of $\mu(r) + \log r$ and two-sided Landen bounds -/

/-- Lemma 3.1(1): $r \mapsto \mu(r) + \log r$ is strictly decreasing on
$(0, 1)$ and maps $(0, 1)$ onto $(0, \log 4)$. -/
theorem grotzschMu_add_log_strictAntiOn_and_range :
    StrictAntiOn (fun r : ℝ ↦ grotzschMu r + log r) (Ioo (0 : ℝ) 1) ∧
      (fun r : ℝ ↦ grotzschMu r + log r) '' Ioo (0 : ℝ) 1 = Ioo 0 (log 4) :=
  ⟨strictAntiOn_grotzschMu_add_log, image_grotzschMu_add_log⟩

/-- Lemma 3.1(2): for $r \in (0, 1)$ and $p \in \mathbb{Z}$,
$2^{-p} \log \frac{1}{L(r, -p)} < \mu(r) < 2^{-p} \log \frac{4}{L(r, -p)}$. -/
theorem two_zpow_mul_log_inv_lt_grotzschMu_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    (2 : ℝ) ^ (-p) * log (1 / landenSeq r (-p)) < grotzschMu r ∧
      grotzschMu r < (2 : ℝ) ^ (-p) * log (4 / landenSeq r (-p)) := by
  have hs : landenSeq r (-p) ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr (-p)
  have hlow : log (1 / landenSeq r (-p)) < grotzschMu (landenSeq r (-p)) :=
    lowerBoundU4_lt_grotzschMu hs
  have hup : grotzschMu (landenSeq r (-p)) < log (4 / landenSeq r (-p)) :=
    grotzschMu_lt_upperBoundV3 hs
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-p) := zpow_pos zero_lt_two (-p)
  have hmu : grotzschMu r = (2 : ℝ) ^ (-p) * grotzschMu (landenSeq r (-p)) :=
    grotzschMu_eq_two_zpow_mul hr (-p)
  rw [hmu]
  exact ⟨mul_lt_mul_of_pos_left hlow hp, mul_lt_mul_of_pos_left hup hp⟩

/-- Closed-form lower bound of Lemma 3.1(2) at $p = 1$:
$2^{-1} \log(1 / L(r, -1)) = u_5(r) = \log \frac{1 + r'}{r}$ for $r \in (0, 1)$. -/
theorem grotzschMu_lower_p_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ (-(1 : ℤ)) * log (1 / landenSeq r (-(1 : ℤ))) = lowerBoundU5 r := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hden : 0 < 1 + √(1 - r ^ 2) := by positivity
  rw [landenSeq_neg_one]
  have harg : 1 / (r ^ 2 / (1 + √(1 - r ^ 2)) ^ 2) = ((1 + √(1 - r ^ 2)) / r) ^ 2 := by
    field_simp [hr.1.ne', hden.ne']
  rw [harg, log_pow]
  change (2 : ℝ) ^ (-(1 : ℤ)) * (↑(2 : ℕ) * log ((1 + √(1 - r ^ 2)) / r)) =
    log ((1 + √(1 - r ^ 2)) / r)
  norm_num
  linarith

/-- Closed-form upper bound of Lemma 3.1(2) at $p = 1$ (and Table 5 row $p = 1$):
$2^{-1} \log(4 / L(r, -1)) = v_2(r) = \log \frac{2(1 + r')}{r}$ for $r \in (0, 1)$. -/
theorem grotzschMu_upper_p_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ (-(1 : ℤ)) * log (4 / landenSeq r (-(1 : ℤ))) =
      log (2 * (1 + √(1 - r ^ 2)) / r) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hden : 0 < 1 + √(1 - r ^ 2) := by positivity
  rw [landenSeq_neg_one]
  have harg : 4 / (r ^ 2 / (1 + √(1 - r ^ 2)) ^ 2) = (2 * (1 + √(1 - r ^ 2)) / r) ^ 2 := by
    field_simp [hr.1.ne', hden.ne']; ring
  rw [harg, log_pow]
  norm_num
  linarith

/-- Lemma 3.1(2) specialization at $p = 1$: $u_5(r) < \mu(r) < v_2(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_bounds_p_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU5 r < grotzschMu r ∧ grotzschMu r < upperBoundV2 r := by
  obtain ⟨hlow, hup⟩ := two_zpow_mul_log_inv_lt_grotzschMu_lt hr 1
  rw [grotzschMu_lower_p_one hr] at hlow
  rw [grotzschMu_upper_p_one hr] at hup
  exact ⟨hlow, hup⟩

/-! ### Proposition 3.2 and Remark 3.3: Asymptotic convergence as $p \to -\infty$ -/

private lemma tendsto_two_zpow_atBot : Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p) atBot (𝓝 0) := by
  have htoNat : Tendsto (fun p : ℤ ↦ (-p).toNat) atBot atTop :=
    Filter.tendsto_atBot_atTop.2 fun b ↦ ⟨-(b : ℤ), fun a ha ↦ by omega⟩
  have hpow : Tendsto (fun p : ℤ ↦ (1 / 2 : ℝ) ^ (-p).toNat) atBot (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp htoNat
  refine hpow.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℤ)] with p hp
  have heq : (p : ℤ) = -(((-p).toNat : ℕ) : ℤ) := by omega
  conv_rhs => rw [heq]
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Proposition 3.2: if $u, v : (0, 1) \to \mathbb{R}$ satisfy
$u(s) < \mu(s) < v(s)$ and $|u(s) - v(s)| < M$ for all $s \in (0, 1)$, then
$\lim_{p \to -\infty} 2^p u(L(r, p)) = \lim_{p \to -\infty} 2^p v(L(r, p)) = \mu(r)$
for every $r \in (0, 1)$. -/
theorem tendsto_two_zpow_mul_bound_grotzschMu {u v : ℝ → ℝ} {M : ℝ}
    (hbounds : ∀ s ∈ Ioo (0 : ℝ) 1, u s < grotzschMu s ∧ grotzschMu s < v s)
    (hdiff : ∀ s ∈ Ioo (0 : ℝ) 1, |u s - v s| < M) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * u (landenSeq r p)) atBot (𝓝 (grotzschMu r)) ∧
      Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * v (landenSeq r p)) atBot (𝓝 (grotzschMu r)) := by
  have hM : Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * M) atBot (𝓝 0) := by
    simpa using tendsto_two_zpow_atBot.mul_const M
  have hlow_err : Tendsto (fun p : ℤ ↦ grotzschMu r - (2 : ℝ) ^ p * u (landenSeq r p))
      atBot (𝓝 0) := by
    refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) hM
    · have hs := landenSeq_mem_Ioo hr p
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos zero_lt_two p
      rw [grotzschMu_eq_two_zpow_mul hr p, ← mul_sub]
      exact mul_nonneg h2p.le (sub_nonneg.2 (hbounds _ hs).1.le)
    · have hs := landenSeq_mem_Ioo hr p
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos zero_lt_two p
      obtain ⟨hu, hv⟩ := hbounds _ hs
      have hvu : v (landenSeq r p) - u (landenSeq r p) < M := by
        have habs := hdiff _ hs
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hu.trans hv))] at habs
        exact habs
      rw [grotzschMu_eq_two_zpow_mul hr p, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) h2p.le
  have hup_err : Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * v (landenSeq r p) - grotzschMu r)
      atBot (𝓝 0) := by
    refine squeeze_zero (fun p ↦ ?_) (fun p ↦ ?_) hM
    · have hs := landenSeq_mem_Ioo hr p
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos zero_lt_two p
      rw [grotzschMu_eq_two_zpow_mul hr p, ← mul_sub]
      exact mul_nonneg h2p.le (sub_nonneg.2 (hbounds _ hs).2.le)
    · have hs := landenSeq_mem_Ioo hr p
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos zero_lt_two p
      obtain ⟨hu, hv⟩ := hbounds _ hs
      have hvu : v (landenSeq r p) - u (landenSeq r p) < M := by
        have habs := hdiff _ hs
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hu.trans hv))] at habs
        exact habs
      rw [grotzschMu_eq_two_zpow_mul hr p, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) h2p.le
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := grotzschMu r)).sub hlow_err
  · simpa using hup_err.add (tendsto_const_nhds (x := grotzschMu r))

/-- Remark 3.3: specialization of Proposition 3.2 to $u_2(r)$ and $v_2(r)$ from Tables 2 and 3. -/
theorem tendsto_two_zpow_mul_u2_v2_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * lowerBoundU2 (landenSeq r p)) atBot (𝓝 (grotzschMu r)) ∧
      Tendsto (fun p : ℤ ↦ (2 : ℝ) ^ p * upperBoundV2 (landenSeq r p))
        atBot (𝓝 (grotzschMu r)) := by
  refine tendsto_two_zpow_mul_bound_grotzschMu (M := log 4)
    (fun s hs ↦ ⟨lowerBoundU2_lt_grotzschMu hs, grotzschMu_lt_upperBoundV2 hs⟩)
    (fun s hs ↦ ?_) hr
  obtain ⟨h43, h32, h2mu, hmuv2, hv23⟩ := grotzschMu_bounds_one hs
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  have hdiff4 : upperBoundV3 s - lowerBoundU4 s = log 4 := by
    change log (4 / s) - log (1 / s) = log 4
    rw [log_div (by norm_num) hs.1.ne', one_div, log_inv]
    ring
  linarith

/-! ### Proposition 3.4: General Landen enclosure for $\mu^{-1}(y)$ -/

/-- Proposition 3.4: if $u, v : (0, 1) \simeq_t (0, \infty)$ are
strictly decreasing homeomorphisms with $u(r) < \mu(r) < v(r)$ for all $r \in (0, 1)$, then
$L(u^{-1}(2^{-p} y), -p) < \mu^{-1}(y) < L(v^{-1}(2^{-p} y), -p)$ for all $y > 0$ and
$p \in \mathbb{Z}$. -/
theorem landenSeq_inv_bounds_grotzschMuInv (u v : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ))
    (hu_anti : StrictAnti u) (hv_anti : StrictAnti v)
    (hbounds : ∀ r : Ioo (0 : ℝ) 1, (u r : ℝ) < grotzschMu r.1 ∧ grotzschMu r.1 < (v r : ℝ))
    {y : ℝ} (hy : 0 < y) (p : ℤ) :
    landenSeq (u.symm ⟨(2 : ℝ) ^ (-p) * y, mul_pos (zpow_pos zero_lt_two (-p)) hy⟩).1 (-p) <
        grotzschMuInv y ∧
      grotzschMuInv y <
        landenSeq (v.symm ⟨(2 : ℝ) ^ (-p) * y, mul_pos (zpow_pos zero_lt_two (-p)) hy⟩).1 (-p) := by
  have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
  set r := grotzschMuInv y
  have hr : r ∈ Ioo (0 : ℝ) 1 := grotzschMuInv_mem_Ioo hy
  set s := landenSeq r p
  have hs : s ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr p
  have hmu_s : grotzschMu s = (2 : ℝ) ^ (-p) * y := by
    have h1 : y = (2 : ℝ) ^ p * grotzschMu s := by
      rw [← grotzschMu_grotzschMuInv hy]
      exact grotzschMu_eq_two_zpow_mul hr p
    rw [h1, ← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have hinv_s : landenSeq s (-p) = r := by
    dsimp only [s]
    rw [← landenSeq_add hr p (-p), add_neg_cancel, landenSeq_zero]
  set a := u.symm ⟨(2 : ℝ) ^ (-p) * y, hy_p⟩
  set b := v.symm ⟨(2 : ℝ) ^ (-p) * y, hy_p⟩
  have ha_lt : a.1 < s := by
    have hua : u a = ⟨(2 : ℝ) ^ (-p) * y, hy_p⟩ := u.apply_symm_apply _
    have hus_lt : u ⟨s, hs⟩ < u a := by
      rw [← Subtype.coe_lt_coe, hua]
      have h1 := (hbounds ⟨s, hs⟩).1
      rwa [hmu_s] at h1
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have : (⟨s, hs⟩ : Ioo (0 : ℝ) 1) = a := Subtype.ext heq
      rw [this] at hus_lt
      exact lt_irrefl _ hus_lt
    · exact lt_asymm hus_lt (hu_anti hlt)
  have hb_gt : s < b.1 := by
    have hvb : v b = ⟨(2 : ℝ) ^ (-p) * y, hy_p⟩ := v.apply_symm_apply _
    have hvb_lt : v b < v ⟨s, hs⟩ := by
      rw [← Subtype.coe_lt_coe, hvb]
      have h2 := (hbounds ⟨s, hs⟩).2
      rwa [hmu_s] at h2
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have : b = (⟨s, hs⟩ : Ioo (0 : ℝ) 1) := Subtype.ext heq
      rw [this] at hvb_lt
      exact lt_irrefl _ hvb_lt
    · exact lt_asymm hvb_lt (hv_anti hlt)
  refine ⟨?_, ?_⟩
  · rw [← hinv_s]
    exact strictMonoOn_landenSeq (-p) a.2 hs ha_lt
  · rw [← hinv_s]
    exact strictMonoOn_landenSeq (-p) hs b.2 hb_gt

/-! ### Remark 3.5 and Table 5: Six Landen approximations for $\mu^{-1}(y)$ -/

/-- Lower Landen approximation $f_1(y, p) = L(u_1^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvLowerApprox1 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (lowerBoundU1Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Upper Landen approximation $g_1(y, p) = L(v_1^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvUpperApprox1 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (upperBoundV1Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Lower Landen approximation $f_2(y, p) = L(u_3^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvLowerApprox2 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (lowerBoundU3Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Upper Landen approximation $g_2(y, p) = L(v_2^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvUpperApprox2 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (upperBoundV2Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Lower Landen approximation $f_3(y, p) = L(u_4^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvLowerApprox3 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (lowerBoundU4Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Upper Landen approximation $g_3(y, p) = L(v_3^{-1}(2^{-p} y), -p)$ (Remark 3.5). -/
noncomputable def muInvUpperApprox3 (y : ℝ) (p : ℤ) : ℝ :=
  landenSeq (upperBoundV3Inv ((2 : ℝ) ^ (-p) * y)) (-p)

/-- Scaling identity $\mu^{-1}(2^{-p} y) = L(\mu^{-1}(y), p)$ for $y > 0$ and $p \in \mathbb{Z}$. -/
theorem grotzschMuInv_two_zpow_mul {y : ℝ} (hy : 0 < y) (p : ℤ) :
    grotzschMuInv ((2 : ℝ) ^ (-p) * y) = landenSeq (grotzschMuInv y) p := by
  set r0 := grotzschMuInv y
  have hr : r0 ∈ Ioo (0 : ℝ) 1 := grotzschMuInv_mem_Ioo hy
  have hs := landenSeq_mem_Ioo hr p
  have hmu : grotzschMu (landenSeq r0 p) = (2 : ℝ) ^ (-p) * y := by
    have h1 := grotzschMu_eq_two_zpow_mul hr p
    have hr0_mu : grotzschMu r0 = y := grotzschMu_grotzschMuInv hy
    rw [hr0_mu] at h1
    rw [h1, ← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  rw [← hmu, grotzschMuInv_grotzschMu hs]

/-- Remark 3.5: $f_1(y, p) < \mu^{-1}(y) < g_1(y, p)$ for all $y > 0$ and $p \in \mathbb{Z}$. -/
theorem muInvLowerApprox1_lt_grotzschMuInv_lt_muInvUpperApprox1 {y : ℝ} (hy : 0 < y) (p : ℤ) :
    muInvLowerApprox1 y p < grotzschMuInv y ∧ grotzschMuInv y < muInvUpperApprox1 y p := by
  have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
  have hr := grotzschMuInv_mem_Ioo hy
  have hinv : landenSeq (grotzschMuInv ((2 : ℝ) ^ (-p) * y)) (-p) = grotzschMuInv y := by
    rw [grotzschMuInv_two_zpow_mul hy p, ← landenSeq_add hr p (-p), add_neg_cancel, landenSeq_zero]
  refine ⟨?_, ?_⟩
  · unfold muInvLowerApprox1
    rw [← hinv]
    exact strictMonoOn_landenSeq (-p) (lowerBoundU1Inv_mem_Ioo hy_p)
      (grotzschMuInv_mem_Ioo hy_p) (lowerBoundU1Inv_lt_grotzschMuInv hy_p)
  · unfold muInvUpperApprox1
    rw [← hinv]
    exact strictMonoOn_landenSeq (-p) (grotzschMuInv_mem_Ioo hy_p)
      (upperBoundV1Inv_mem_Ioo hy_p) (grotzschMuInv_lt_upperBoundV1Inv hy_p)

/-- Remark 3.5: $f_2(y, p) < \mu^{-1}(y)$ for all $y > 0$ and $p \in \mathbb{Z}$. -/
theorem muInvLowerApprox2_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) (p : ℤ) :
    muInvLowerApprox2 y p < grotzschMuInv y := by
  have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
  have hr := grotzschMuInv_mem_Ioo hy
  have hinv : landenSeq (grotzschMuInv ((2 : ℝ) ^ (-p) * y)) (-p) = grotzschMuInv y := by
    rw [grotzschMuInv_two_zpow_mul hy p, ← landenSeq_add hr p (-p), add_neg_cancel, landenSeq_zero]
  unfold muInvLowerApprox2
  rw [← hinv]
  exact strictMonoOn_landenSeq (-p) (lowerBoundU3Inv_mem_Ioo hy_p)
    (grotzschMuInv_mem_Ioo hy_p) (lowerBoundU3Inv_lt_grotzschMuInv hy_p)

private lemma landenSeq_one_left (q : ℤ) : landenSeq 1 q = 1 := by
  have hup : ∀ n : ℕ, landenStepUp^[n] 1 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, landenStepUp_def]; norm_num
  have hdown : ∀ n : ℕ, landenStepDown^[n] 1 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, landenStepDown_def]; norm_num
  cases q with
  | ofNat n => exact hup n
  | negSucc n => exact hdown (n + 1)

/-- Remark 3.5: $\mu^{-1}(y) < g_2(y, p)$ for all $y > 0$ and $p \in \mathbb{Z}$. -/
theorem grotzschMuInv_lt_muInvUpperApprox2 {y : ℝ} (hy : 0 < y) (p : ℤ) :
    grotzschMuInv y < muInvUpperApprox2 y p := by
  rcases le_or_gt ((2 : ℝ) ^ (-p) * y) (log 2) with hle | hlog
  · unfold muInvUpperApprox2
    have hclamp : upperBoundV2Inv ((2 : ℝ) ^ (-p) * y) = 1 := by
      change 4 * exp (max ((2 : ℝ) ^ (-p) * y) (log 2)) /
        (4 + exp (2 * max ((2 : ℝ) ^ (-p) * y) (log 2))) = 1
      rw [max_eq_right hle, two_mul, exp_add, exp_log zero_lt_two]; norm_num
    rw [hclamp, landenSeq_one_left]
    exact (grotzschMuInv_mem_Ioo hy).2
  · have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
    have hr := grotzschMuInv_mem_Ioo hy
    have hinv : landenSeq (grotzschMuInv ((2 : ℝ) ^ (-p) * y)) (-p) = grotzschMuInv y := by
      rw [grotzschMuInv_two_zpow_mul hy p, ← landenSeq_add hr p (-p), add_neg_cancel,
        landenSeq_zero]
    unfold muInvUpperApprox2
    rw [← hinv]
    exact strictMonoOn_landenSeq (-p) (grotzschMuInv_mem_Ioo hy_p)
      (upperBoundV2Inv_mem_Ioo hlog) (grotzschMuInv_lt_upperBoundV2Inv hy_p)

/-- Remark 3.5: $f_3(y, p) < \mu^{-1}(y)$ for all $y > 0$ and $p \in \mathbb{Z}$. -/
theorem muInvLowerApprox3_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) (p : ℤ) :
    muInvLowerApprox3 y p < grotzschMuInv y := by
  have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
  have hr := grotzschMuInv_mem_Ioo hy
  have hinv : landenSeq (grotzschMuInv ((2 : ℝ) ^ (-p) * y)) (-p) = grotzschMuInv y := by
    rw [grotzschMuInv_two_zpow_mul hy p, ← landenSeq_add hr p (-p), add_neg_cancel, landenSeq_zero]
  unfold muInvLowerApprox3
  rw [← hinv]
  exact strictMonoOn_landenSeq (-p) (lowerBoundU4Inv_mem_Ioo hy_p)
    (grotzschMuInv_mem_Ioo hy_p) (lowerBoundU4Inv_lt_grotzschMuInv hy_p)

/-- Remark 3.5: $\mu^{-1}(y) < g_3(y, p)$ for all $y > 0$ and $p \in \mathbb{Z}$. -/
theorem grotzschMuInv_lt_muInvUpperApprox3 {y : ℝ} (hy : 0 < y) (p : ℤ) :
    grotzschMuInv y < muInvUpperApprox3 y p := by
  rcases le_or_gt ((2 : ℝ) ^ (-p) * y) (log 4) with hle | hlog
  · unfold muInvUpperApprox3
    have hclamp : upperBoundV3Inv ((2 : ℝ) ^ (-p) * y) = 1 := by
      change 4 * exp (-max ((2 : ℝ) ^ (-p) * y) (log 4)) = 1
      rw [max_eq_right hle, exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    rw [hclamp, landenSeq_one_left]
    exact (grotzschMuInv_mem_Ioo hy).2
  · have hy_p : 0 < (2 : ℝ) ^ (-p) * y := mul_pos (zpow_pos zero_lt_two (-p)) hy
    have hr := grotzschMuInv_mem_Ioo hy
    have hinv : landenSeq (grotzschMuInv ((2 : ℝ) ^ (-p) * y)) (-p) = grotzschMuInv y := by
      rw [grotzschMuInv_two_zpow_mul hy p, ← landenSeq_add hr p (-p), add_neg_cancel,
        landenSeq_zero]
    unfold muInvUpperApprox3
    rw [← hinv]
    exact strictMonoOn_landenSeq (-p) (grotzschMuInv_mem_Ioo hy_p)
      (upperBoundV3Inv_mem_Ioo hlog) (grotzschMuInv_lt_upperBoundV3Inv hy_p)

/-- Table 6 (`\label{PhiFunc}`, row $p = 1$): closed-form formula for $g_3(y, -1)$. -/
theorem muInvUpperApprox3_neg_one (y : ℝ) :
    muInvUpperApprox3 y (-1) =
      4 * √(exp (-max (2 * y) (log 4))) / (1 + 4 * exp (-max (2 * y) (log 4))) := by
  unfold muInvUpperApprox3
  change landenSeq (4 * exp (-max ((2 : ℝ) ^ (-(-1 : ℤ)) * y) (log 4))) (-(-1 : ℤ)) = _
  have hexp_eq : (2 : ℝ) ^ (-(-1 : ℤ)) * y = 2 * y := by norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hexp_eq]
  change 2 * √(4 * exp (-max (2 * y) (log 4))) / (1 + 4 * exp (-max (2 * y) (log 4))) = _
  rw [sqrt_mul (by norm_num), hsqrt4]
  ring

/-- Table 6 (`\label{PhiFunc}`, row $p = 2$): closed-form formula for $g_3(y, -2)$. -/
theorem muInvUpperApprox3_neg_two (y : ℝ) :
    let e := exp (-max (4 * y) (log 4))
    muInvUpperApprox3 y (-2) =
      4 * √(√e / (1 + 4 * e)) / (1 + 4 * √e / (1 + 4 * e)) := by
  dsimp only
  unfold muInvUpperApprox3
  change landenSeq (4 * exp (-max ((2 : ℝ) ^ (-(-2 : ℤ)) * y) (log 4))) (-(-2 : ℤ)) = _
  have hexp_eq : (2 : ℝ) ^ (-(-2 : ℤ)) * y = 4 * y := by norm_num
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hexp_eq]
  set e := exp (-max (4 * y) (log 4))
  change 2 * √(2 * √(4 * e) / (1 + 4 * e)) / (1 + 2 * √(4 * e) / (1 + 4 * e)) = _
  have h1 : 2 * √(4 * e) = 4 * √e := by
    rw [sqrt_mul (by norm_num), hsqrt4]; ring
  have h2 : √(4 * √e / (1 + 4 * e)) = 2 * √(√e / (1 + 4 * e)) := by
    rw [show 4 * √e / (1 + 4 * e) = 4 * (√e / (1 + 4 * e)) by ring,
      sqrt_mul (by norm_num), hsqrt4]
  rw [h1, h2]
  ring

/-- Table 6 (`\label{PhiFunc}`, row $p = 2$): closed-form formula for the upper bound
$2^{-2} \log(4 / L(r, -2))$ of Lemma 3.1(2). -/
theorem grotzschMu_upper_p_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let r' := √(1 - r ^ 2)
    let w := 1 - r ^ 4 / (1 + r') ^ 4
    (2 : ℝ) ^ (-(2 : ℤ)) * log (4 / landenSeq r (-(2 : ℤ))) =
      (1 / 4) * log (4 * (1 + r') ^ 4 * (1 + √w) ^ 2 / r ^ 4) := by
  dsimp only
  rw [landenSeq_neg_two]
  set r' := √(1 - r ^ 2)
  set w := 1 - r ^ 4 / (1 + r') ^ 4
  have h1r' : 0 < 1 + r' := by positivity
  have h1w : 0 < 1 + √w := by positivity
  have harg : 4 / (r ^ 4 / ((1 + √w) ^ 2 * (1 + r') ^ 4)) =
      4 * (1 + r') ^ 4 * (1 + √w) ^ 2 / r ^ 4 := by
    field_simp [hr.1.ne', h1r'.ne', h1w.ne']
  rw [harg]
  norm_num

/-! ### Nonsec 3.6 and Table 7: Landen approximations for $\varphi_K(r)$ -/

/-- Landen approximation $L_\varphi(K, r, p) = L(4^{1 - 1/K} L(r, -p)^{1/K}, p)$ for the
Hersch–Pfluger distortion function $\varphi_K(r) = \mu^{-1}(\mu(r) / K)$
(`\eqref{varphi approx}`). -/
noncomputable def landenPhiApprox (K r : ℝ) (p : ℤ) : ℝ :=
  landenSeq ((4 : ℝ) ^ (1 - 1 / K) * landenSeq r (-p) ^ (1 / K)) p

/-- Exact Landen invariance (`\eqref{varphi approx}`):
$\varphi_K(r) = L(\varphi_K(L(r, -p)), p)$ for $K > 0$, $r \in (0, 1)$, and $p \in \mathbb{Z}$. -/
theorem grotzschMuInv_div_eq_landenSeq {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    grotzschMuInv (grotzschMu r / K) =
      landenSeq (grotzschMuInv (grotzschMu (landenSeq r (-p)) / K)) p := by
  have hs := landenSeq_mem_Ioo hr (-p)
  have hmu_div : grotzschMu r / K = (2 : ℝ) ^ (-p) * (grotzschMu (landenSeq r (-p)) / K) := by
    rw [grotzschMu_eq_two_zpow_mul hr (-p), mul_div_assoc]
  rw [hmu_div, grotzschMuInv_two_zpow_mul (div_pos (grotzschMu_pos hs) hK) p]

/-- Exact Landen invariance for $\varphi_K$ (`\eqref{varphi approx}`):
$\varphi_K(r) = L(\varphi_K(L(r, -p)), p)$ for $K > 0$, $r \in (0, 1)$, and $p \in \mathbb{Z}$. -/
theorem herschPflugerPhi_eq_landenSeq {K r : ℝ} (hK : 0 < K) (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    herschPflugerPhi K r = landenSeq (herschPflugerPhi K (landenSeq r (-p))) p := by
  rw [herschPflugerPhi_of_mem_Ioo hr, herschPflugerPhi_of_mem_Ioo (landenSeq_mem_Ioo hr (-p))]
  exact grotzschMuInv_div_eq_landenSeq hK hr p

/-- Majorant property of $L_\varphi(K, r, p)$ (line 898): for $K > 1$, $r \in (0, 1)$, and
$p \in \mathbb{Z}$ with $4^{1 - 1/K} L(r, -p)^{1/K} < 1$, we have
$\varphi_K(r) < L_\varphi(K, r, p)$. -/
theorem grotzschMuInv_div_lt_landenPhiApprox {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1)
    {p : ℤ} (hlt1 : (4 : ℝ) ^ (1 - 1 / K) * landenSeq r (-p) ^ (1 / K) < 1) :
    grotzschMuInv (grotzschMu r / K) < landenPhiApprox K r p := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hs := landenSeq_mem_Ioo hr (-p)
  set w := (4 : ℝ) ^ (1 - 1 / K) * landenSeq r (-p) ^ (1 / K)
  have hw : w ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos hs.1 _), hlt1⟩
  have hphi_s : grotzschMuInv (grotzschMu (landenSeq r (-p)) / K) ∈ Ioo (0 : ℝ) 1 :=
    grotzschMuInv_mem_Ioo (div_pos (grotzschMu_pos hs) hK0)
  have hlt_s : grotzschMuInv (grotzschMu (landenSeq r (-p)) / K) < w := by
    rw [← herschPflugerPhi_of_mem_Ioo hs]
    exact (rpow_lt_herschPflugerPhi_lt hK hs).2
  rw [grotzschMuInv_div_eq_landenSeq hK0 hr p]
  exact strictMonoOn_landenSeq p hphi_s hw hlt_s

/-- Majorant property of $L_\varphi(K, r, p)$ stated directly on $\varphi_K$ (line 898): for
$K > 1$, $r \in (0, 1)$, and $p \in \mathbb{Z}$ with $4^{1 - 1/K} L(r, -p)^{1/K} < 1$, we have
$\varphi_K(r) < L_\varphi(K, r, p)$. -/
theorem herschPflugerPhi_lt_landenPhiApprox {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1)
    {p : ℤ} (hlt1 : (4 : ℝ) ^ (1 - 1 / K) * landenSeq r (-p) ^ (1 / K) < 1) :
    herschPflugerPhi K r < landenPhiApprox K r p := by
  rw [herschPflugerPhi_of_mem_Ioo hr]
  exact grotzschMuInv_div_lt_landenPhiApprox hK hr hlt1

/-- Specialization of the majorant property at $p = 1$: $\varphi_K(r) < L_\varphi(K, r, 1)$
whenever $K > 1$, $r \in (0, 1)$, and $4^{1 - 1/K} L(r, -1)^{1/K} < 1$. -/
theorem herschPflugerPhi_lt_landenPhiApprox_one {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hlt1 : (4 : ℝ) ^ (1 - 1 / K) * landenSeq r (-1) ^ (1 / K) < 1) :
    herschPflugerPhi K r < landenPhiApprox K r 1 :=
  herschPflugerPhi_lt_landenPhiApprox hK hr hlt1

/-- Table 7 (`\label{PhiApp}`, row $p = 0$): $L_\varphi(K, r, 0) = 4^{1 - 1/K} r^{1/K}$. -/
@[simp]
theorem landenPhiApprox_zero (K r : ℝ) :
    landenPhiApprox K r 0 = (4 : ℝ) ^ (1 - 1 / K) * r ^ (1 / K) := rfl

/-- Table 7 (`\label{PhiApp}`, row $p = 1$): explicit formula for $L_\varphi(K, r, 1)$. -/
theorem landenPhiApprox_one (K r : ℝ) :
    landenPhiApprox K r 1 =
      2 * √((4 : ℝ) ^ (1 - 1 / K) * ((r / (1 + √(1 - r ^ 2))) ^ 2) ^ (1 / K)) /
        (1 + (4 : ℝ) ^ (1 - 1 / K) * ((r / (1 + √(1 - r ^ 2))) ^ 2) ^ (1 / K)) := rfl

/-- Landen–upper-bound approximation $LM(K, r, p) = g_3(2^{-p} \log(4 / L(r, -p)) / K, -5)$
for $\varphi_K(r)$ (`\eqref{varphi approx 2}`). -/
noncomputable def landenMuPhiApprox (K r : ℝ) (p : ℤ) : ℝ :=
  muInvUpperApprox3 ((2 : ℝ) ^ (-p) * log (4 / landenSeq r (-p)) / K) (-5)

/-- Range membership $LM(K, r, p) \in (0, 1]$ for all $K > 1$, $r \in (0, 1)$, and
$p \in \mathbb{Z}$. -/
theorem landenMuPhiApprox_mem_Ioc {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenMuPhiApprox K r p ∈ Ioc (0 : ℝ) 1 := by
  have hs := landenSeq_mem_Ioo hr (-p)
  have hlog : 0 < log (4 / landenSeq r (-p)) :=
    log_pos (by rw [lt_div_iff₀ hs.1]; linarith [hs.2])
  have hy : 0 < (2 : ℝ) ^ (-p) * log (4 / landenSeq r (-p)) / K :=
    div_pos (mul_pos (zpow_pos zero_lt_two (-p)) hlog) (zero_lt_one.trans hK)
  unfold landenMuPhiApprox muInvUpperApprox3
  set z := (2 : ℝ) ^ (-(-5 : ℤ)) * ((2 : ℝ) ^ (-p) * log (4 / landenSeq r (-p)) / K)
  change landenSeq (4 * exp (-max z (log 4))) (-(-5 : ℤ)) ∈ Ioc (0 : ℝ) 1
  set x := 4 * exp (-max z (log 4))
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    have hle : exp (-max z (log 4)) ≤ exp (-log 4) := exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    conv_rhs at hle => rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
    dsimp only [x]
    linarith
  rcases hx1.eq_or_lt with hxeq | hxlt
  · rw [hxeq, landenSeq_one_left]
    exact right_mem_Ioc.2 zero_lt_one
  · exact Ioo_subset_Ioc_self (landenSeq_mem_Ioo ⟨hx0, hxlt⟩ (-(-5 : ℤ)))

/-- Strict range membership $LM(K, r, p) \in (0, 1)$ whenever
$2^5 \cdot (2^{-p} \log(4 / L(r, -p)) / K) > \log 4$. -/
theorem landenMuPhiApprox_mem_Ioo {K r : ℝ} {p : ℤ}
    (hlog : log 4 < (2 : ℝ) ^ (5 : ℤ) * ((2 : ℝ) ^ (-p) * log (4 / landenSeq r (-p)) / K)) :
    landenMuPhiApprox K r p ∈ Ioo (0 : ℝ) 1 := by
  unfold landenMuPhiApprox muInvUpperApprox3
  exact landenSeq_mem_Ioo (upperBoundV3Inv_mem_Ioo hlog) (-(-5 : ℤ))

/-! ### Nonsec 3.7: Comparison `\eqref{basic}` and domain restriction at $K = 2, r = 0.9$ -/

/-- Remark `\label{rmkLPhi}` (line 916): the exponential-logarithmic formula
$L(4 \exp((1 / K) \log(L(r, -p) / 4)), p)$ agrees with $L_\varphi(K, r, p)$ for all
$K \in \mathbb{R}$, $r \in (0, 1)$, and $p \in \mathbb{Z}$. -/
theorem landenPhiApprox_eq_exp_log (K : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenPhiApprox K r p =
      landenSeq (4 * exp ((1 / K) * log (landenSeq r (-p) / 4))) p := by
  have hs : 0 < landenSeq r (-p) := (landenSeq_mem_Ioo hr (-p)).1
  have h4 : (0 : ℝ) < 4 := by norm_num
  unfold landenPhiApprox
  congr 1
  rw [log_div hs.ne' h4.ne', mul_sub, exp_sub, rpow_def_of_pos h4, rpow_def_of_pos hs,
    mul_sub, mul_one, exp_sub, exp_log h4, mul_comm (log 4) (1 / K),
    mul_comm (log (landenSeq r (-p))) (1 / K)]
  ring

/-- Remark `\label{rmkLPhi}` (`\eqref{basic}`):
$L_\varphi(K, r, 1) < 4^{1 - 1/K} r^{1/K}$ for all $K > 1$ and $r \in (0, 1)$. -/
theorem landenPhiApprox_one_lt_rpow {K r : ℝ} (hK : 1 < K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenPhiApprox K r 1 < (4 : ℝ) ^ (1 - 1 / K) * r ^ (1 / K) := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have h1K_pos : 0 < 1 / K := one_div_pos.2 hK0
  have h1K_lt : 1 / K < 1 := (div_lt_one hK0).2 hK
  have h1mK_pos : 0 < 1 - 1 / K := sub_pos.2 h1K_lt
  set s := (r / (1 + √(1 - r ^ 2))) ^ 2
  have hs : s ∈ Ioo (0 : ℝ) 1 := landenStepDown_mem_Ioo hr
  have hs_eq : s = (1 - √(1 - r ^ 2)) / (1 + √(1 - r ^ 2)) :=
    landenStepDown_eq_one_sub_div_one_add hr.1 hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr'0 : 0 < √(1 - r ^ 2) := sqrt_pos.2 h1r2
  have hr'1 : √(1 - r ^ 2) < 1 := by
    calc √(1 - r ^ 2) < √1 := sqrt_lt_sqrt h1r2.le (by nlinarith [hr.1])
      _ = 1 := sqrt_one
  have h1ps : 1 + s = 2 / (1 + √(1 - r ^ 2)) := by
    rw [hs_eq]
    field_simp [(by positivity : 1 + √(1 - r ^ 2) ≠ 0)]
    ring
  have h1ps_gt1 : 1 < 1 + s := by linarith [hs.1]
  have h1ps_rpow_lt : (1 + s) ^ (1 / K) < 1 + s := by
    simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt h1ps_gt1 h1K_lt
  set x := (4 : ℝ) ^ (1 - 1 / K) * s ^ (1 / K)
  have hx_pos : 0 < x := mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos hs.1 _)
  have hs_lt_x : s < x := by
    have h4 : (1 : ℝ) < (4 : ℝ) ^ (1 - 1 / K) := one_lt_rpow (by norm_num) h1mK_pos
    have hsr : s < s ^ (1 / K) := by
      simpa only [rpow_one] using rpow_lt_rpow_of_exponent_gt hs.1 hs.2 h1K_lt
    calc s = 1 * s := (one_mul s).symm
      _ < (4 : ℝ) ^ (1 - 1 / K) * s ^ (1 / K) := mul_lt_mul'' h4 hsr zero_le_one hs.1.le
  have hden_lt : (1 + s) ^ (1 / K) < 1 + x := by linarith
  have hr_eq : r = 2 * √s / (1 + s) := by
    have hsqrts : √s = r / (1 + √(1 - r ^ 2)) :=
      sqrt_sq (div_nonneg hr.1.le (by positivity))
    rw [hsqrts, h1ps]
    field_simp [(by positivity : 1 + √(1 - r ^ 2) ≠ 0)]
  have hnum_eq : 2 * √x = ((4 : ℝ) ^ (1 - 1 / K) * r ^ (1 / K)) * (1 + s) ^ (1 / K) := by
    have h4sqrt : √((4 : ℝ) ^ (1 - 1 / K)) = (2 : ℝ) ^ (1 - 1 / K) := by
      rw [sqrt_eq_rpow, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hssqrt : √(s ^ (1 / K)) = √s ^ (1 / K) := by
      rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hs.1.le, ← rpow_mul hs.1.le]
      congr 1
      ring
    have hr_rpow : r ^ (1 / K) = (2 : ℝ) ^ (1 / K) * √s ^ (1 / K) / (1 + s) ^ (1 / K) := by
      rw [hr_eq, div_rpow (by positivity) (by positivity),
        mul_rpow (by norm_num) (sqrt_nonneg s)]
    dsimp only [x]
    rw [sqrt_mul (rpow_nonneg (by norm_num) _), h4sqrt, hssqrt, hr_rpow]
    have h1ps_ne : (1 + s) ^ (1 / K) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
    have h4_eq : (4 : ℝ) ^ (1 - 1 / K) = (2 : ℝ) ^ (2 * (1 - 1 / K)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow2 : (2 : ℝ) ^ (2 * (1 - 1 / K)) * (2 : ℝ) ^ (1 / K) =
        2 * (2 : ℝ) ^ (1 - 1 / K) := by
      rw [← rpow_add (by norm_num : (0 : ℝ) < 2),
        show 2 * (1 - 1 / K) + 1 / K = 1 + (1 - 1 / K) by ring,
        rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
    rw [h4_eq, mul_div_assoc', div_mul_cancel₀ _ h1ps_ne]
    calc 2 * ((2 : ℝ) ^ (1 - 1 / K) * √s ^ (1 / K))
        = ((2 : ℝ) ^ (1 - 1 / K) * 2) * √s ^ (1 / K) := by ring
      _ = (2 * (2 : ℝ) ^ (1 - 1 / K)) * √s ^ (1 / K) := by ring
      _ = ((2 : ℝ) ^ (2 * (1 - 1 / K)) * (2 : ℝ) ^ (1 / K)) * √s ^ (1 / K) := by rw [hpow2]
      _ = (2 : ℝ) ^ (2 * (1 - 1 / K)) * ((2 : ℝ) ^ (1 / K) * √s ^ (1 / K)) := by ring
  rw [landenPhiApprox_one]
  change 2 * √x / (1 + x) < (4 : ℝ) ^ (1 - 1 / K) * r ^ (1 / K)
  rw [hnum_eq, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left hden_lt
    (mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos hr.1 _))

/-- Remark `\label{rmkLPhi}` (line 935): at $K = 2$ and $r = 9 / 10$, the inner argument
$4^{1 - 1/K} L(r, -1)^{1/K}$ of $L_\varphi(K, r, 1)$ equals $18 / (10 + \sqrt{19}) > 1$ and lies
in $(1.25357, 1.25359)$, so it leaves $(0, 1)$. -/
theorem landenPhiApprox_one_not_well_defined_witness :
    (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) * landenSeq (9 / 10) (-1) ^ (1 / (2 : ℝ)) =
        18 / (10 + √19) ∧
      1 < (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) * landenSeq (9 / 10) (-1) ^ (1 / (2 : ℝ)) ∧
      (125357 : ℝ) / 100000 < 18 / (10 + √19) ∧
      18 / (10 + √19) < (125359 : ℝ) / 100000 := by
  have h1 : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  have h4 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [← sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hsub : 1 - (9 / 10 : ℝ) ^ 2 = 19 / 100 := by norm_num
  have hsqrt100 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hsqrt : √(19 / 100 : ℝ) = √19 / 10 := by
    rw [sqrt_div (by norm_num), hsqrt100]
  have hL : landenSeq (9 / 10) (-1) = (9 / (10 + √19)) ^ 2 := by
    rw [landenSeq_neg_one, hsub, hsqrt]
    have hden : 10 + √19 ≠ 0 := by positivity
    field_simp [hden]
  have hL_rpow : landenSeq (9 / 10) (-1) ^ (1 / (2 : ℝ)) = 9 / (10 + √19) := by
    rw [← sqrt_eq_rpow, hL, sqrt_sq (by positivity)]
  have heq : (4 : ℝ) ^ (1 - 1 / (2 : ℝ)) * landenSeq (9 / 10) (-1) ^ (1 / (2 : ℝ)) =
      18 / (10 + √19) := by
    rw [h1, h4, hL_rpow]
    ring
  have hs19_lt : √19 < 546430 / 125357 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hs19_gt : 546410 / 125359 < √19 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hlo : (125357 : ℝ) / 100000 < 18 / (10 + √19) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hhi : 18 / (10 + √19) < (125359 : ℝ) / 100000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨heq, ?_, hlo, hhi⟩
  rw [heq]
  linarith

end Papers.arxiv_2212_09336
