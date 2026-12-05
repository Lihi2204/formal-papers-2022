module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v1), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.GeneralConstruction
public import Papers.arxiv_2211_07085.StabilityThreshold
public import Papers.arxiv_2211_07085.TwoDegreeBlock

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Threshold Improvement and Unequal Error Protection in Two-Degree LDPC Codes (`arXiv:2211.07085v1`)

Exact ensemble specialization from the general two-degree family to the anti-diagonal two-block
construction, closed-form two-type density evolution recursions, unequal error protection (UEP)
degree ordering and high-degree recovery beyond the overall capacity bound $1 / G = 1 / 3$, and
strict decoding-threshold improvement under negative degree-degree correlation for Hsiao-Wen Yu,
Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree Correlated
Low-density Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v1`), formalized
under standard Lean axioms.

## Main declarations

- **General-to-block ensemble identity**:
  `twoDegreeGeneralEnsemble_eq_twoDegreeBivariateEnsemble`.
- **Closed-form two-degree density evolution**:
  `beta_twoDegree_swap_succ_mul`, `beta_twoDegree_swap_succ_two_mul`,
  `alpha_twoDegree_swap_succ_self`, `alpha_twoDegree_swap_succ_two_mul`,
  `gammaDeg_twoDegree_swap_self`, `gammaDeg_twoDegree_swap_two_mul`,
  `gamma_twoDegree_swap`, `gammaLimit_twoDegree_swap`.
- **UEP degree ordering & high-degree decoding above $1 / G = 1 / 3$**:
  `alpha_twoDegree_swap_two_mul_le_self`, `beta_twoDegree_swap_mul_le_two_mul`,
  `gammaDeg_twoDegree_swap_self_le_two_mul`, `alphaLimit_twoDegree_swap_two_mul_le_self`,
  `gammaDegLimit_twoDegree_swap_self_le_two_mul`, `threshold_twoDegree33_le_one_third`,
  `not_tendsto_gamma_twoDegree33_seven_twentieths`, `tendsto_gammaDeg_twoDegree33_one_six`,
  `gammaDegLimit_twoDegree33_one_bounds`, `gammaDegLimit_twoDegree33_four_fifths_bounds`.
- **Strict threshold improvement & unimodal decoupling**:
  `threshold_le_of_not_tendsto_gamma`, `threshold_twoDegree33_zero_le`,
  `le_threshold_twoDegree33_zero`, `le_threshold_twoDegree33_negCorr`,
  `threshold_twoDegree33_one_le`, `threshold_twoDegree33_zero_lt_negCorr`,
  `threshold_twoDegree33_one_lt_zero_and_negCorr`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v1`):
- Appendix A (`\label{eq:twodb5555}`, lines 1641–1642) and Example 1:
  `twoDegreeGeneralEnsemble_eq_twoDegreeBivariateEnsemble`.
- Section IV-A (`\label{sec:blocknum}`, lines 1265–1296, Figure 2 `mtep.png`):
  closed-form recursions, `threshold_twoDegree33_zero_le`, `le_threshold_twoDegree33_zero`,
  `le_threshold_twoDegree33_negCorr`, `threshold_twoDegree33_zero_lt_negCorr`,
  `threshold_twoDegree33_one_le`, `threshold_twoDegree33_one_lt_zero_and_negCorr`.
- Appendix C (`\label{sec:appsimulation}`, lines 1809–1818, Figure 5 `UEP.png`):
  UEP degree ordering and high-degree recovery at $\delta = 7 / 20 > 1 / 3$ for $q = 1$ and
  $q = 4 / 5$.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators Topology
open Filter Finset

/-! ### 1. Exact Ensemble Equality Between General Two-Degree and Block Constructions -/

/-- Specializing `twoDegreeGeneralEnsemble` to $d_1 = 2 d$, $d_2 = d$, $p_1 = (1 - q) / 4$, and
$p_2 = (1 + q) / 4$ recovers `twoDegreeBivariateEnsemble` under `Equiv.swap 0 1` at the full
bivariate ensemble level. -/
theorem twoDegreeGeneralEnsemble_eq_twoDegreeBivariateEnsemble (d G : ℕ)
    (hd : 0 < d) (hG : 0 < G) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    twoDegreeGeneralEnsemble (2 * d) d G (by omega) hd (by omega) hG
      ((1 - q) / 4) ((1 + q) / 4) (by linarith) (by linarith) (by linarith) =
      twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 (Equiv.swap 0 1) := by
  have hmul : G * (2 * d) = 2 * G * d := by ring
  refine BivariateEdgeEnsemble.ext
    (by rw [twoDegreeGeneralEnsemble_varDegs, varDegs_twoDegreeBivariateEnsemble])
    (by rw [twoDegreeGeneralEnsemble_checkDegs, checkDegs_twoDegreeBivariateEnsemble, hmul])
    (funext fun x ↦ funext fun y ↦ ?_)
  rw [twoDegreeGeneralEnsemble_jointProb_eq, jointProb_twoDegree_swap_eq, hmul,
    show 1 - (1 - q) / 4 - 2 * ((1 + q) / 4) = (1 - q) / 4 by ring]

/-! ### 2. Closed-Form Two-Type Density Evolution Equations -/

private lemma convex_nonneg {w₁ w₂ x y : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ w₁ * x + w₂ * y :=
  add_nonneg (mul_nonneg hw₁ hx) (mul_nonneg hw₂ hy)

private lemma convex_le {w₁ w₂ x y u v : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hx : x ≤ u) (hy : y ≤ v) : w₁ * x + w₂ * y ≤ w₁ * u + w₂ * v :=
  add_le_add (mul_le_mul_of_nonneg_left hx hw₁) (mul_le_mul_of_nonneg_left hy hw₂)

private lemma half_sub_add_le_one {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) : (1 - q) / 2 * x + (1 + q) / 2 * y ≤ 1 :=
  (convex_le (by linarith) (by linarith) hx hy).trans_eq (by ring)

private lemma half_add_sub_le_one {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) : (1 + q) / 2 * x + (1 - q) / 2 * y ≤ 1 :=
  (convex_le (by linarith) (by linarith) hx hy).trans_eq (by ring)

section TwoDegreeClosedForm

variable (d G : ℕ) (hd : 0 < d) (hG : 0 < G) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)

local notation "Bswap" => twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 (Equiv.swap 0 1)

/-- Closed-form check-node message recursion for $\beta_{G d}^{(i + 1)}$ under `Equiv.swap 0 1`. -/
theorem beta_twoDegree_swap_succ_mul (δ : ℝ) (i : ℕ) :
    beta (Bswap) δ (i + 1) (G * d) =
      1 - (1 - ((1 - q) / 2 * alpha (Bswap) δ i d +
        (1 + q) / 2 * alpha (Bswap) δ i (2 * d))) ^ (G * d - 1) := by
  have hneX : 2 * d ≠ d := by omega
  obtain ⟨_, _, hc2, hc1⟩ := condVarGivenCheck_twoDegree_swap d G hd hG q hq0 hq1
  rw [beta_succ, varDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneX, hc2, hc1]
  congr 2; ring

/-- Closed-form check-node message recursion for $\beta_{2 G d}^{(i + 1)}$ under
`Equiv.swap 0 1`. -/
theorem beta_twoDegree_swap_succ_two_mul (δ : ℝ) (i : ℕ) :
    beta (Bswap) δ (i + 1) (2 * G * d) =
      1 - (1 - ((1 + q) / 2 * alpha (Bswap) δ i d +
        (1 - q) / 2 * alpha (Bswap) δ i (2 * d))) ^ (2 * G * d - 1) := by
  have hneX : 2 * d ≠ d := by omega
  obtain ⟨hc2, hc1, _, _⟩ := condVarGivenCheck_twoDegree_swap d G hd hG q hq0 hq1
  rw [beta_succ, varDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneX, hc2, hc1]
  congr 2; ring

/-- Closed-form variable-node message recursion for $\alpha_d^{(i + 1)}$ under `Equiv.swap 0 1`. -/
theorem alpha_twoDegree_swap_succ_self (δ : ℝ) (i : ℕ) :
    alpha (Bswap) δ (i + 1) d =
      δ * ((1 - q) / 2 * beta (Bswap) δ (i + 1) (G * d) +
        (1 + q) / 2 * beta (Bswap) δ (i + 1) (2 * G * d)) ^ (d - 1) := by
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  obtain ⟨_, hv2, _, hv1⟩ := condCheckGivenVar_twoDegree_swap d G hd hG q hq0 hq1
  rw [alpha_succ, checkDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneY, hv2, hv1]
  congr 2; ring

/-- Closed-form variable-node message recursion for $\alpha_{2 d}^{(i + 1)}$ under
`Equiv.swap 0 1`. -/
theorem alpha_twoDegree_swap_succ_two_mul (δ : ℝ) (i : ℕ) :
    alpha (Bswap) δ (i + 1) (2 * d) =
      δ * ((1 + q) / 2 * beta (Bswap) δ (i + 1) (G * d) +
        (1 - q) / 2 * beta (Bswap) δ (i + 1) (2 * G * d)) ^ (2 * d - 1) := by
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  obtain ⟨hv2, _, hv1, _⟩ := condCheckGivenVar_twoDegree_swap d G hd hG q hq0 hq1
  rw [alpha_succ, checkDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneY, hv2, hv1]
  congr 2; ring

/-- Closed-form degree-`d` decoding probability $\gamma_d^{(i)}$ under `Equiv.swap 0 1`. -/
theorem gammaDeg_twoDegree_swap_self (δ : ℝ) (i : ℕ) :
    gammaDeg (Bswap) δ i d =
      1 - δ * ((1 - q) / 2 * beta (Bswap) δ i (G * d) +
        (1 + q) / 2 * beta (Bswap) δ i (2 * G * d)) ^ d := by
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  obtain ⟨_, hv2, _, hv1⟩ := condCheckGivenVar_twoDegree_swap d G hd hG q hq0 hq1
  rw [gammaDeg_apply, checkDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneY, hv2, hv1]
  congr 3; ring

/-- Closed-form degree-`2 * d` decoding probability $\gamma_{2 d}^{(i)}$ under `Equiv.swap 0 1`. -/
theorem gammaDeg_twoDegree_swap_two_mul (δ : ℝ) (i : ℕ) :
    gammaDeg (Bswap) δ i (2 * d) =
      1 - δ * ((1 + q) / 2 * beta (Bswap) δ i (G * d) +
        (1 - q) / 2 * beta (Bswap) δ i (2 * G * d)) ^ (2 * d) := by
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  obtain ⟨hv2, _, hv1, _⟩ := condCheckGivenVar_twoDegree_swap d G hd hG q hq0 hq1
  rw [gammaDeg_apply, checkDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneY, hv2, hv1]
  congr 3; ring

/-- Overall variable-node decoding probability
$\gamma^{(i)} = \frac{2}{3} \gamma_d^{(i)} + \frac{1}{3} \gamma_{2 d}^{(i)}$ under
`Equiv.swap 0 1`. -/
theorem gamma_twoDegree_swap (δ : ℝ) (i : ℕ) :
    gamma (Bswap) δ i =
      (2 / 3) * gammaDeg (Bswap) δ i d + (1 / 3) * gammaDeg (Bswap) δ i (2 * d) := by
  have hneX : 2 * d ≠ d := by omega
  rw [gamma_apply, varDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneX,
    varNodeDist_twoDegree_eq, varNodeDist_twoDegree_eq]
  simp only [↓reduceIte, ite_eq_right_iff.mpr fun h : d = 2 * d ↦ absurd h.symm hneX]; ring

/-- Asymptotic overall decoding probability decomposition
$\gamma^{(\infty)} = \frac{2}{3} \gamma_d^{(\infty)} + \frac{1}{3} \gamma_{2 d}^{(\infty)}$ for
$\delta \in [0, 1]$. -/
theorem gammaLimit_twoDegree_swap {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    gammaLimit (Bswap) δ =
      (2 / 3) * gammaDegLimit (Bswap) δ d + (1 / 3) * gammaDegLimit (Bswap) δ (2 * d) := by
  have hsum : Tendsto (gamma (Bswap) δ) atTop
      (𝓝 ((2 / 3) * gammaDegLimit (Bswap) δ d + (1 / 3) * gammaDegLimit (Bswap) δ (2 * d))) := by
    rw [funext (gamma_twoDegree_swap d G hd hG q hq0 hq1 δ)]
    exact ((tendsto_gammaDeg_gammaDegLimit (Bswap) hδ0 hδ1 d).const_mul (2 / 3)).add
      ((tendsto_gammaDeg_gammaDegLimit (Bswap) hδ0 hδ1 (2 * d)).const_mul (1 / 3))
  exact tendsto_nhds_unique (tendsto_gamma_gammaLimit (Bswap) hδ0 hδ1) hsum

/-! ### 3. Unequal Error Protection Degree Ordering -/

private lemma alpha_beta_twoDegree_swap_order {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ i : ℕ, alpha (Bswap) δ i (2 * d) ≤ alpha (Bswap) δ i d ∧
      beta (Bswap) δ i (G * d) ≤ beta (Bswap) δ i (2 * G * d)
  | 0 => ⟨by simp, by simp⟩
  | i + 1 => by
    obtain ⟨ihα, _⟩ := alpha_beta_twoDegree_swap_order hδ0 hδ1 i
    let c₁ := (1 - q) / 2 * alpha (Bswap) δ i d + (1 + q) / 2 * alpha (Bswap) δ i (2 * d)
    let c₂ := (1 + q) / 2 * alpha (Bswap) δ i d + (1 - q) / 2 * alpha (Bswap) δ i (2 * d)
    have hc_le : c₁ ≤ c₂ := by
      have hdiff : c₂ - c₁ = q * (alpha (Bswap) δ i d - alpha (Bswap) δ i (2 * d)) := by
        dsimp [c₁, c₂]; ring
      linarith [mul_nonneg hq0 (sub_nonneg.mpr ihα)]
    have hc₂_le : c₂ ≤ 1 := half_add_sub_le_one hq0 hq1
      ((alpha_le_delta (Bswap) hδ0 hδ1 i d).trans hδ1)
      ((alpha_le_delta (Bswap) hδ0 hδ1 i (2 * d)).trans hδ1)
    have hc₁_nn : 0 ≤ c₁ := convex_nonneg (by linarith) (by linarith)
      (alpha_nonneg (Bswap) hδ0 hδ1 i d) (alpha_nonneg (Bswap) hδ0 hδ1 i (2 * d))
    have hGd_le : G * d - 1 ≤ 2 * G * d - 1 := Nat.sub_le_sub_right
      (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left (G * d) (by decide)) 1
    have hpow_c : (1 - c₂) ^ (2 * G * d - 1) ≤ (1 - c₁) ^ (G * d - 1) :=
      (pow_le_pow_of_le_one (by linarith) (by linarith) hGd_le).trans
        (pow_le_pow_left₀ (by linarith) (by linarith) (G * d - 1))
    have hβ_le : beta (Bswap) δ (i + 1) (G * d) ≤ beta (Bswap) δ (i + 1) (2 * G * d) := by
      rw [beta_twoDegree_swap_succ_mul, beta_twoDegree_swap_succ_two_mul]
      exact sub_le_sub_left hpow_c 1
    let v₁ := (1 - q) / 2 * beta (Bswap) δ (i + 1) (G * d) +
      (1 + q) / 2 * beta (Bswap) δ (i + 1) (2 * G * d)
    let v₂ := (1 + q) / 2 * beta (Bswap) δ (i + 1) (G * d) +
      (1 - q) / 2 * beta (Bswap) δ (i + 1) (2 * G * d)
    have hv_le : v₂ ≤ v₁ := by
      have hdiff : v₁ - v₂ =
          q * (beta (Bswap) δ (i + 1) (2 * G * d) - beta (Bswap) δ (i + 1) (G * d)) := by
        dsimp [v₁, v₂]; ring
      linarith [mul_nonneg hq0 (sub_nonneg.mpr hβ_le)]
    have hv₂_nn : 0 ≤ v₂ := convex_nonneg (by linarith) (by linarith)
      (beta_nonneg (Bswap) hδ0 hδ1 (i + 1) (G * d))
      (beta_nonneg (Bswap) hδ0 hδ1 (i + 1) (2 * G * d))
    have hv₂_le : v₂ ≤ 1 := half_add_sub_le_one hq0 hq1
      (beta_le_one (Bswap) hδ0 hδ1 (i + 1) (G * d))
      (beta_le_one (Bswap) hδ0 hδ1 (i + 1) (2 * G * d))
    have hpow_v : v₂ ^ (2 * d - 1) ≤ v₁ ^ (d - 1) :=
      (pow_le_pow_of_le_one hv₂_nn hv₂_le (by omega : d - 1 ≤ 2 * d - 1)).trans
        (pow_le_pow_left₀ hv₂_nn hv_le (d - 1))
    refine ⟨?_, hβ_le⟩
    rw [alpha_twoDegree_swap_succ_two_mul, alpha_twoDegree_swap_succ_self]
    exact mul_le_mul_of_nonneg_left hpow_v hδ0

/-- UEP variable-message degree ordering $\alpha_{2 d}^{(i)} \le \alpha_d^{(i)}$ for all
$i \in \mathbb{N}$ and $\delta \in [0, 1]$ under `Equiv.swap 0 1`. -/
theorem alpha_twoDegree_swap_two_mul_le_self {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    alpha (Bswap) δ i (2 * d) ≤ alpha (Bswap) δ i d :=
  (alpha_beta_twoDegree_swap_order d G hd hG q hq0 hq1 hδ0 hδ1 i).1

/-- Check-message ordering $\beta_{G d}^{(i)} \le \beta_{2 G d}^{(i)}$ for all $i \in \mathbb{N}$
and $\delta \in [0, 1]$ under `Equiv.swap 0 1`. -/
theorem beta_twoDegree_swap_mul_le_two_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    beta (Bswap) δ i (G * d) ≤ beta (Bswap) δ i (2 * G * d) :=
  (alpha_beta_twoDegree_swap_order d G hd hG q hq0 hq1 hδ0 hδ1 i).2

/-- UEP node-decoding degree ordering $\gamma_d^{(i)} \le \gamma_{2 d}^{(i)}$ for all
$i \in \mathbb{N}$ and $\delta \in [0, 1]$ under `Equiv.swap 0 1`. -/
theorem gammaDeg_twoDegree_swap_self_le_two_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) :
    gammaDeg (Bswap) δ i d ≤ gammaDeg (Bswap) δ i (2 * d) := by
  have hβ_le := beta_twoDegree_swap_mul_le_two_mul d G hd hG q hq0 hq1 hδ0 hδ1 i
  let v₁ := (1 - q) / 2 * beta (Bswap) δ i (G * d) + (1 + q) / 2 * beta (Bswap) δ i (2 * G * d)
  let v₂ := (1 + q) / 2 * beta (Bswap) δ i (G * d) + (1 - q) / 2 * beta (Bswap) δ i (2 * G * d)
  have hv_le : v₂ ≤ v₁ := by
    have hdiff : v₁ - v₂ = q * (beta (Bswap) δ i (2 * G * d) - beta (Bswap) δ i (G * d)) := by
      dsimp [v₁, v₂]; ring
    linarith [mul_nonneg hq0 (sub_nonneg.mpr hβ_le)]
  have hv₂_nn : 0 ≤ v₂ := convex_nonneg (by linarith) (by linarith)
    (beta_nonneg (Bswap) hδ0 hδ1 i (G * d)) (beta_nonneg (Bswap) hδ0 hδ1 i (2 * G * d))
  have hv₂_le : v₂ ≤ 1 := half_add_sub_le_one hq0 hq1
    (beta_le_one (Bswap) hδ0 hδ1 i (G * d)) (beta_le_one (Bswap) hδ0 hδ1 i (2 * G * d))
  have hpow : v₂ ^ (2 * d) ≤ v₁ ^ d :=
    (pow_le_pow_of_le_one hv₂_nn hv₂_le (by omega : d ≤ 2 * d)).trans
      (pow_le_pow_left₀ hv₂_nn hv_le d)
  rw [gammaDeg_twoDegree_swap_self, gammaDeg_twoDegree_swap_two_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hpow hδ0) 1

/-- Asymptotic UEP variable-message ordering $\alpha_{2 d}^{(\infty)} \le \alpha_d^{(\infty)}$ for
$\delta \in [0, 1]$ under `Equiv.swap 0 1`. -/
theorem alphaLimit_twoDegree_swap_two_mul_le_self {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    alphaLimit (Bswap) δ (2 * d) ≤ alphaLimit (Bswap) δ d :=
  le_of_tendsto_of_tendsto (tendsto_alpha_alphaLimit (Bswap) hδ0 hδ1 (2 * d))
    (tendsto_alpha_alphaLimit (Bswap) hδ0 hδ1 d)
    (Filter.Eventually.of_forall
      (alpha_twoDegree_swap_two_mul_le_self d G hd hG q hq0 hq1 hδ0 hδ1))

/-- Asymptotic UEP node-decoding ordering $\gamma_d^{(\infty)} \le \gamma_{2 d}^{(\infty)}$ for
$\delta \in [0, 1]$ under `Equiv.swap 0 1`. -/
theorem gammaDegLimit_twoDegree_swap_self_le_two_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    gammaDegLimit (Bswap) δ d ≤ gammaDegLimit (Bswap) δ (2 * d) :=
  le_of_tendsto_of_tendsto (tendsto_gammaDeg_gammaDegLimit (Bswap) hδ0 hδ1 d)
    (tendsto_gammaDeg_gammaDegLimit (Bswap) hδ0 hδ1 (2 * d))
    (Filter.Eventually.of_forall
      (gammaDeg_twoDegree_swap_self_le_two_mul d G hd hG q hq0 hq1 hδ0 hδ1))

end TwoDegreeClosedForm

/-! ### 4. High-Degree Decoding Beyond $1 / G = 1 / 3$ and Strict Threshold Improvement -/

/-- Upper-bound criterion: if $\delta \ge 0$ and $\gamma^{(i)}(\delta)$ does not converge to `1`,
then $\delta^* \le \delta$. -/
theorem threshold_le_of_not_tendsto_gamma (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hnot : ¬ Tendsto (gamma B δ) atTop (𝓝 1)) : threshold B ≤ δ := by
  by_contra! hlt
  exact hnot (tendsto_gamma_of_lt_threshold B hδ0 hlt)

private lemma not_tendsto_one_of_succ_le {f : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hle : ∀ i : ℕ, f (i + 1) ≤ c) : ¬ Tendsto f atTop (𝓝 1) := fun ht ↦
  hc.not_ge (le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (Filter.Eventually.of_forall hle))

section TwoDegree33

local notation "B33" => twoDegreeBivariateEnsemble 3 3 (by decide) (by decide)
local notation "Bs" q:max hq0:max hq1:max =>
  twoDegreeBivariateEnsemble 3 3 (by decide) (by decide) q hq0 hq1 (Equiv.swap 0 1)

private lemma beta9_succ_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    beta (Bs q hq0 hq1) δ (i + 1) 9 = 1 - (1 - ((1 - q) / 2 * alpha (Bs q hq0 hq1) δ i 3 +
      (1 + q) / 2 * alpha (Bs q hq0 hq1) δ i 6)) ^ 8 := by
  simpa using beta_twoDegree_swap_succ_mul 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma beta18_succ_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    beta (Bs q hq0 hq1) δ (i + 1) 18 = 1 - (1 - ((1 + q) / 2 * alpha (Bs q hq0 hq1) δ i 3 +
      (1 - q) / 2 * alpha (Bs q hq0 hq1) δ i 6)) ^ 17 := by
  simpa using beta_twoDegree_swap_succ_two_mul 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma alpha3_succ_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    alpha (Bs q hq0 hq1) δ (i + 1) 3 = δ * ((1 - q) / 2 * beta (Bs q hq0 hq1) δ (i + 1) 9 +
      (1 + q) / 2 * beta (Bs q hq0 hq1) δ (i + 1) 18) ^ 2 := by
  simpa using alpha_twoDegree_swap_succ_self 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma alpha6_succ_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    alpha (Bs q hq0 hq1) δ (i + 1) 6 = δ * ((1 + q) / 2 * beta (Bs q hq0 hq1) δ (i + 1) 9 +
      (1 - q) / 2 * beta (Bs q hq0 hq1) δ (i + 1) 18) ^ 5 := by
  simpa using alpha_twoDegree_swap_succ_two_mul 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma gammaDeg3_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    gammaDeg (Bs q hq0 hq1) δ i 3 = 1 - δ * ((1 - q) / 2 * beta (Bs q hq0 hq1) δ i 9 +
      (1 + q) / 2 * beta (Bs q hq0 hq1) δ i 18) ^ 3 := by
  simpa using gammaDeg_twoDegree_swap_self 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma gammaDeg6_33 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (δ : ℝ) (i : ℕ) :
    gammaDeg (Bs q hq0 hq1) δ i 6 = 1 - δ * ((1 + q) / 2 * beta (Bs q hq0 hq1) δ i 9 +
      (1 - q) / 2 * beta (Bs q hq0 hq1) δ i 18) ^ 6 := by
  simpa using gammaDeg_twoDegree_swap_two_mul 3 3 (by decide) (by decide) q hq0 hq1 δ i

private lemma step33 {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (b₁ b₂ u₁' u₂' : ℝ) {u₁ u₂ : ℝ} {i : ℕ}
    (hu : alpha (Bs q hq0 hq1) δ i 3 ≤ u₁ ∧ alpha (Bs q hq0 hq1) δ i 6 ≤ u₂)
    (hstep : u₁ ≤ 1 ∧ u₂ ≤ 1 ∧
      1 - (1 - ((1 - q) / 2 * u₁ + (1 + q) / 2 * u₂)) ^ 8 ≤ b₁ ∧
      1 - (1 - ((1 + q) / 2 * u₁ + (1 - q) / 2 * u₂)) ^ 17 ≤ b₂ ∧
      δ * ((1 - q) / 2 * b₁ + (1 + q) / 2 * b₂) ^ 2 ≤ u₁' ∧
      δ * ((1 + q) / 2 * b₁ + (1 - q) / 2 * b₂) ^ 5 ≤ u₂') :
    alpha (Bs q hq0 hq1) δ (i + 1) 3 ≤ u₁' ∧ alpha (Bs q hq0 hq1) δ (i + 1) 6 ≤ u₂' := by
  obtain ⟨hu₁, hu₂⟩ := hu
  obtain ⟨hu₁1, hu₂1, hb₁, hb₂, hv₁, hv₂⟩ := hstep
  have h1q : 0 ≤ (1 - q) / 2 := by linarith
  have h2q : 0 ≤ (1 + q) / 2 := by linarith
  have hβ9 : beta (Bs q hq0 hq1) δ (i + 1) 9 ≤ b₁ := by
    rw [beta9_succ_33]
    exact (sub_le_sub_left (pow_le_pow_left₀
      (sub_nonneg.mpr (half_sub_add_le_one hq0 hq1 hu₁1 hu₂1))
      (sub_le_sub_left (convex_le h1q h2q hu₁ hu₂) 1) 8) 1).trans hb₁
  have hβ18 : beta (Bs q hq0 hq1) δ (i + 1) 18 ≤ b₂ := by
    rw [beta18_succ_33]
    exact (sub_le_sub_left (pow_le_pow_left₀
      (sub_nonneg.mpr (half_add_sub_le_one hq0 hq1 hu₁1 hu₂1))
      (sub_le_sub_left (convex_le h2q h1q hu₁ hu₂) 1) 17) 1).trans hb₂
  have hb9_nn := beta_nonneg (Bs q hq0 hq1) hδ0 hδ1 (i + 1) 9
  have hb18_nn := beta_nonneg (Bs q hq0 hq1) hδ0 hδ1 (i + 1) 18
  refine ⟨?_, ?_⟩
  · rw [alpha3_succ_33]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (convex_nonneg h1q h2q hb9_nn hb18_nn)
      (convex_le h1q h2q hβ9 hβ18) 2) hδ0).trans hv₁
  · rw [alpha6_succ_33]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (convex_nonneg h2q h1q hb9_nn hb18_nn)
      (convex_le h2q h1q hβ9 hβ18) 5) hδ0).trans hv₂

private lemma gammaDeg3_succ_le_of_invariant {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c₁ c₂ b₁ b₂ v : ℝ)
    (hinv : c₁ ≤ δ ∧ c₂ ≤ δ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ v ∧
      b₁ ≤ 1 - (1 - ((1 - q) / 2 * c₁ + (1 + q) / 2 * c₂)) ^ 8 ∧
      b₂ ≤ 1 - (1 - ((1 + q) / 2 * c₁ + (1 - q) / 2 * c₂)) ^ 17 ∧
      v ≤ (1 - q) / 2 * b₁ + (1 + q) / 2 * b₂ ∧ c₁ ≤ δ * v ^ 2 ∧
      c₂ ≤ δ * ((1 + q) / 2 * b₁ + (1 - q) / 2 * b₂) ^ 5) :
    ∀ i : ℕ, gammaDeg (Bs q hq0 hq1) δ (i + 1) 3 ≤ 1 - δ * v ^ 3 := by
  obtain ⟨hc₁δ, hc₂δ, hb₁0, hb₂0, hv0, hb₁, hb₂, hv, hc₁_s, hc₂_s⟩ := hinv
  have h1q : 0 ≤ (1 - q) / 2 := by linarith
  have h2q : 0 ≤ (1 + q) / 2 := by linarith
  have hb_step : ∀ j : ℕ,
      c₁ ≤ alpha (Bs q hq0 hq1) δ j 3 ∧ c₂ ≤ alpha (Bs q hq0 hq1) δ j 6 →
      b₁ ≤ beta (Bs q hq0 hq1) δ (j + 1) 9 ∧ b₂ ≤ beta (Bs q hq0 hq1) δ (j + 1) 18 :=
    fun j ⟨hj1, hj2⟩ ↦ by
      have ha3_le := (alpha_le_delta (Bs q hq0 hq1) hδ0 hδ1 j 3).trans hδ1
      have ha6_le := (alpha_le_delta (Bs q hq0 hq1) hδ0 hδ1 j 6).trans hδ1
      refine ⟨?_, ?_⟩
      · rw [beta9_succ_33]
        exact hb₁.trans (sub_le_sub_left (pow_le_pow_left₀
          (sub_nonneg.mpr (half_sub_add_le_one hq0 hq1 ha3_le ha6_le))
          (sub_le_sub_left (convex_le h1q h2q hj1 hj2) 1) 8) 1)
      · rw [beta18_succ_33]
        exact hb₂.trans (sub_le_sub_left (pow_le_pow_left₀
          (sub_nonneg.mpr (half_add_sub_le_one hq0 hq1 ha3_le ha6_le))
          (sub_le_sub_left (convex_le h2q h1q hj1 hj2) 1) 17) 1)
  have ha_ge : ∀ j : ℕ, c₁ ≤ alpha (Bs q hq0 hq1) δ j 3 ∧ c₂ ≤ alpha (Bs q hq0 hq1) δ j 6 :=
    Nat.rec ⟨by simpa using hc₁δ, by simpa using hc₂δ⟩ fun j ih ↦ by
      obtain ⟨hb9, hb18⟩ := hb_step j ih
      refine ⟨by rw [alpha3_succ_33]; exact hc₁_s.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hv0 (hv.trans (convex_le h1q h2q hb9 hb18)) 2) hδ0),
        by rw [alpha6_succ_33]; exact hc₂_s.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (convex_nonneg h2q h1q hb₁0 hb₂0)
            (convex_le h2q h1q hb9 hb18) 5) hδ0)⟩
  intro i; obtain ⟨hb9, hb18⟩ := hb_step i (ha_ge i)
  rw [gammaDeg3_33]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv0 (hv.trans (convex_le h1q h2q hb9 hb18)) 3) hδ0) 1

private lemma threshold_le_of_invariant {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c₁ c₂ b₁ b₂ v : ℝ) (hpos : 0 < δ * v ^ 3)
    (hinv : c₁ ≤ δ ∧ c₂ ≤ δ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ v ∧
      b₁ ≤ 1 - (1 - ((1 - q) / 2 * c₁ + (1 + q) / 2 * c₂)) ^ 8 ∧
      b₂ ≤ 1 - (1 - ((1 + q) / 2 * c₁ + (1 - q) / 2 * c₂)) ^ 17 ∧
      v ≤ (1 - q) / 2 * b₁ + (1 + q) / 2 * b₂ ∧ c₁ ≤ δ * v ^ 2 ∧
      c₂ ≤ δ * ((1 + q) / 2 * b₁ + (1 - q) / 2 * b₂) ^ 5) :
    threshold (Bs q hq0 hq1) ≤ δ := by
  have hg3 := gammaDeg3_succ_le_of_invariant hq0 hq1 hδ0 hδ1 c₁ c₂ b₁ b₂ v hinv
  refine threshold_le_of_not_tendsto_gamma _ hδ0
    (not_tendsto_one_of_succ_le (c := 1 - (2 / 3) * (δ * v ^ 3)) (by linarith) fun i ↦ ?_)
  have hg3_i := hg3 i
  have hg6_i := gammaDeg_le_one (Bs q hq0 hq1) hδ0 hδ1 (i + 1) 6
  have hg_eq : gamma (Bs q hq0 hq1) δ (i + 1) =
      (2 / 3) * gammaDeg (Bs q hq0 hq1) δ (i + 1) 3 +
        (1 / 3) * gammaDeg (Bs q hq0 hq1) δ (i + 1) 6 := by
    simpa using gamma_twoDegree_swap 3 3 (by decide) (by decide) q hq0 hq1 δ (i + 1)
  rw [hg_eq]; linarith

private lemma le_threshold_twoDegree33_of_small {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 3 / 10) {i₀ : ℕ}
    (hsmall : alpha (Bs q hq0 hq1) δ i₀ 3 ≤ 1 / 100 ∧ alpha (Bs q hq0 hq1) δ i₀ 6 ≤ 1 / 100) :
    δ ≤ threshold (Bs q hq0 hq1) := by
  have hδ1 : δ ≤ 1 := by linarith
  have hmax_i₀ : alphaMax (Bs q hq0 hq1) δ i₀ ≤ 1 / 100 := by
    rw [alphaMax_apply]; refine Finset.sup'_le _ _ fun x hx ↦ ?_
    rw [varDegs_twoDegreeBivariateEnsemble] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hsmall.2
    · exact Finset.mem_singleton.mp hx1 ▸ hsmall.1
  have hmax_le : ∀ k : ℕ, alphaMax (Bs q hq0 hq1) δ (i₀ + k) ≤ 1 / 100 := fun k ↦ by
    rw [alphaMax_apply]; refine Finset.sup'_le _ _ fun x hx ↦ ?_
    exact (antitone_alpha _ hδ0 hδ1 x (Nat.le_add_right i₀ k)).trans
      ((le_alphaMax _ δ i₀ hx).trans hmax_i₀)
  have hdc : ((Bs q hq0 hq1).maxCheckDeg : ℝ) - 1 = 17 := by
    rw [maxCheckDeg_twoDegreeBivariateEnsemble]; norm_num
  have hcontract : ∀ j : ℕ, alphaMax (Bs q hq0 hq1) δ j ≤ 1 / 100 →
      alphaMax (Bs q hq0 hq1) δ (j + 1) ≤ (9 / 10) * alphaMax (Bs q hq0 hq1) δ j := fun j hj ↦ by
    have hb_le : ∀ y ∈ (Bs q hq0 hq1).checkDegs,
        beta (Bs q hq0 hq1) δ (j + 1) y ≤ 17 * alphaMax (Bs q hq0 hq1) δ j := fun y hy ↦ by
      have h := beta_le_maxCheckDeg_sub_one_mul_alphaMax _ hδ0 hδ1 (Nat.succ_pos j) hy
      rw [Nat.succ_sub_one, hdc] at h; exact h
    have hb9 := hb_le 9 (by rw [checkDegs_twoDegreeBivariateEnsemble]; decide)
    have hb18 := hb_le 18 (by rw [checkDegs_twoDegreeBivariateEnsemble]; decide)
    have hm0 := alphaMax_nonneg (Bs q hq0 hq1) hδ0 hδ1 j
    have hw_nn := convex_nonneg (by linarith : 0 ≤ (1 - q) / 2) (by linarith : 0 ≤ (1 + q) / 2)
      (beta_nonneg (Bs q hq0 hq1) hδ0 hδ1 (j + 1) 9) (beta_nonneg (Bs q hq0 hq1) hδ0 hδ1 (j + 1) 18)
    have hw_le : (1 - q) / 2 * beta (Bs q hq0 hq1) δ (j + 1) 9 +
        (1 + q) / 2 * beta (Bs q hq0 hq1) δ (j + 1) 18 ≤ 17 * alphaMax (Bs q hq0 hq1) δ j :=
      (convex_le (by linarith) (by linarith) hb9 hb18).trans_eq (by ring)
    have ha3 : alpha (Bs q hq0 hq1) δ (j + 1) 3 ≤ (9 / 10) * alphaMax (Bs q hq0 hq1) δ j := by
      rw [alpha3_succ_33]
      calc δ * ((1 - q) / 2 * beta (Bs q hq0 hq1) δ (j + 1) 9 +
            (1 + q) / 2 * beta (Bs q hq0 hq1) δ (j + 1) 18) ^ 2
          ≤ δ * (17 * alphaMax (Bs q hq0 hq1) δ j) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_nn hw_le 2) hδ0
        _ = (289 * δ * alphaMax (Bs q hq0 hq1) δ j) * alphaMax (Bs q hq0 hq1) δ j := by ring
        _ ≤ (9 / 10) * alphaMax (Bs q hq0 hq1) δ j := by
            have h1 : 289 * δ ≤ 867 / 10 := by linarith
            have h2 := mul_le_mul h1 hj hm0 (by norm_num)
            exact mul_le_mul_of_nonneg_right (by linarith) hm0
    have ha6 := (alpha_twoDegree_swap_two_mul_le_self 3 3 (by decide) (by decide) q hq0 hq1
      hδ0 hδ1 (j + 1)).trans ha3
    rw [alphaMax_apply]; refine Finset.sup'_le _ _ fun x hx ↦ ?_
    rw [varDegs_twoDegreeBivariateEnsemble] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ha6
    · exact Finset.mem_singleton.mp hx1 ▸ ha3
  have hgeom : ∀ k : ℕ, alphaMax (Bs q hq0 hq1) δ (i₀ + k) ≤ (9 / 10 : ℝ) ^ k * (1 / 100) :=
    Nat.rec (by simpa using hmax_i₀) fun k ih ↦ by
      rw [Nat.add_succ]
      exact (hcontract (i₀ + k) (hmax_le k)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))
  refine le_threshold_of_tendsto_alpha_zero _ hδ0 hδ1 fun x hx ↦ ?_
  have ht0 : Tendsto (fun k : ℕ ↦ (9 / 10 : ℝ) ^ k * (1 / 100)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      (1 / 100 : ℝ)
  exact (tendsto_add_atTop_iff_nat i₀).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun k ↦ alpha_nonneg _ hδ0 hδ1 (k + i₀) x)
      (fun k ↦ by rw [Nat.add_comm]; exact (le_alphaMax _ δ (i₀ + k) hx).trans (hgeom k)))

/-- Area-potential capacity upper bound $\delta^* \le 1 / 3$ for the $d = 3, G = 3$ two-degree
ensemble at every $q \in [0, 1]$ and block permutation $\pi$. -/
theorem threshold_twoDegree33_le_one_third (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm (Fin 2)) :
    threshold (B33 q hq0 hq1 π) ≤ 1 / 3 := by
  have h := threshold_le_inv_normalizedLoad (B33 q hq0 hq1 π)
  rwa [normalizedLoad_twoDegreeBivariateEnsemble, Nat.cast_ofNat] at h

/-- Above the capacity bound $1 / G = 1 / 3$, full-codeword asymptotic recovery fails at
$\delta = 7 / 20$ for every correlation parameter $q \in [0, 1]$ and permutation $\pi$. -/
theorem not_tendsto_gamma_twoDegree33_seven_twentieths (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (π : Equiv.Perm (Fin 2)) :
    ¬ Tendsto (gamma (B33 q hq0 hq1 π) (7 / 20)) atTop (𝓝 1) :=
  not_tendsto_gamma_of_threshold_lt _
    ((threshold_twoDegree33_le_one_third q hq0 hq1 π).trans_lt (by norm_num)) (by norm_num)

/-- At $q = 1$ and $\delta = 7 / 20 > 1 / 3$, degree-`6` variable nodes nonetheless achieve
complete asymptotic decoding $\lim_{i \to \infty} \gamma_6^{(i)} = 1$. -/
theorem tendsto_gammaDeg_twoDegree33_one_six :
    Tendsto (fun i ↦ gammaDeg (Bs 1 zero_le_one le_rfl) (7 / 20) i 6) atTop (𝓝 1) := by
  have hδ0 : (0 : ℝ) ≤ 7 / 20 := by norm_num
  have hδ1 : (7 / 20 : ℝ) ≤ 1 := by norm_num
  let S := step33 (q := 1) (δ := 7 / 20) zero_le_one le_rfl hδ0 hδ1
  have h0 : alpha (Bs 1 zero_le_one le_rfl) (7 / 20) 0 3 ≤ 7 / 20 ∧
      alpha (Bs 1 zero_le_one le_rfl) (7 / 20) 0 6 ≤ 7 / 20 := ⟨by simp, by simp⟩
  have h1 := S (97 / 100) 1 (7 / 20) (31 / 100) h0 (by norm_num)
  have h2 := S (19 / 20) 1 (7 / 20) (7 / 25) h1 (by norm_num)
  have h3 := S (93 / 100) 1 (7 / 20) (1 / 4) h2 (by norm_num)
  have h4 := S (9 / 10) 1 (7 / 20) (21 / 100) h3 (by norm_num)
  have h5 := S (17 / 20) 1 (7 / 20) (4 / 25) h4 (by norm_num)
  have h6 := S (19 / 25) 1 (7 / 20) (9 / 100) h5 (by norm_num)
  have h7 := S (53 / 100) 1 (7 / 20) (1 / 50) h6 (by norm_num)
  have ha_le : ∀ k : ℕ, alpha (Bs 1 zero_le_one le_rfl) (7 / 20) (7 + k) 6 ≤ 1 / 50 := fun k ↦
    (antitone_alpha _ hδ0 hδ1 6 (Nat.le_add_right 7 k)).trans h7.2
  have hstep_tail : ∀ j : ℕ, alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 ≤ 1 / 50 →
      alpha (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 6 ≤
        (1 / 2) * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 := fun j hj ↦ by
    have hz0 := alpha_nonneg (Bs 1 zero_le_one le_rfl) hδ0 hδ1 j 6
    have hb9_le : beta (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 9 ≤
        8 * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 := by
      rw [beta9_succ_33, show (1 - (1 : ℝ)) / 2 * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 3 +
          (1 + 1) / 2 * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 =
          alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 by ring]
      linarith [one_add_mul_le_pow (a := -alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6)
        (by linarith) 8]
    have hb9_nn := beta_nonneg (Bs 1 zero_le_one le_rfl) hδ0 hδ1 (j + 1) 9
    rw [alpha6_succ_33, show (1 + (1 : ℝ)) / 2 *
        beta (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 9 +
        (1 - 1) / 2 * beta (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 18 =
        beta (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 9 by ring]
    calc (7 / 20 : ℝ) * (beta (Bs 1 zero_le_one le_rfl) (7 / 20) (j + 1) 9) ^ 5
        ≤ (7 / 20) * (8 * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb9_nn hb9_le 5) hδ0
      _ = ((7 / 20) * 8 ^ 5 * (alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6) ^ 4) *
            alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 := by ring
      _ ≤ (1 / 2) * alpha (Bs 1 zero_le_one le_rfl) (7 / 20) j 6 := by
          have hp4 := pow_le_pow_left₀ hz0 hj 4
          exact mul_le_mul_of_nonneg_right (by linarith) hz0
  have hgeom : ∀ k : ℕ,
      alpha (Bs 1 zero_le_one le_rfl) (7 / 20) (7 + k) 6 ≤ (1 / 2 : ℝ) ^ k * (1 / 50) :=
    Nat.rec (by simpa using h7.2) fun k ih ↦ by
      rw [Nat.add_succ]
      exact (hstep_tail (7 + k) (ha_le k)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))
  have ha_tendsto :
      Tendsto (fun i ↦ alpha (Bs 1 zero_le_one le_rfl) (7 / 20) i 6) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 50)) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (1 / 50 : ℝ)
      rwa [zero_mul] at hp
    exact (tendsto_add_atTop_iff_nat 7).mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
        (fun k ↦ alpha_nonneg _ hδ0 hδ1 (k + 7) 6)
        (fun k ↦ by rw [Nat.add_comm]; exact hgeom k))
  have hb9_tendsto :
      Tendsto (fun i ↦ beta (Bs 1 zero_le_one le_rfl) (7 / 20) (i + 1) 9) atTop (𝓝 0) := by
    have hfn : (fun i ↦ beta (Bs 1 zero_le_one le_rfl) (7 / 20) (i + 1) 9) =
        fun i ↦ 1 - (1 - alpha (Bs 1 zero_le_one le_rfl) (7 / 20) i 6) ^ 8 := by
      ext i; rw [beta9_succ_33]; ring
    rw [hfn]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ha_tendsto).pow 8).const_sub 1
  have hg6_succ :
      Tendsto (fun i ↦ gammaDeg (Bs 1 zero_le_one le_rfl) (7 / 20) (i + 1) 6) atTop (𝓝 1) := by
    have hfn : (fun i ↦ gammaDeg (Bs 1 zero_le_one le_rfl) (7 / 20) (i + 1) 6) =
        fun i ↦ 1 - (7 / 20) * (beta (Bs 1 zero_le_one le_rfl) (7 / 20) (i + 1) 9) ^ 6 := by
      ext i; rw [gammaDeg6_33]; ring
    rw [hfn]
    simpa using ((hb9_tendsto.pow 6).const_mul (7 / 20 : ℝ)).const_sub 1
  exact (tendsto_add_atTop_iff_nat 1).mp hg6_succ

/-- At $q = 1$ and $\delta = 7 / 20 > 1 / 3$, high-degree nodes achieve $\gamma_6^{(\infty)} = 1$
while low-degree nodes satisfy $\gamma_3^{(\infty)} < 7 / 10$. -/
theorem gammaDegLimit_twoDegree33_one_bounds :
    gammaDegLimit (Bs 1 zero_le_one le_rfl) (7 / 20) 6 = 1 ∧
      gammaDegLimit (Bs 1 zero_le_one le_rfl) (7 / 20) 3 < 7 / 10 := by
  have hδ0 : (0 : ℝ) ≤ 7 / 20 := by norm_num
  have hδ1 : (7 / 20 : ℝ) ≤ 1 := by norm_num
  refine ⟨tendsto_nhds_unique (tendsto_gammaDeg_gammaDegLimit _ hδ0 hδ1 6)
    tendsto_gammaDeg_twoDegree33_one_six, ?_⟩
  have hg3 := gammaDeg3_succ_le_of_invariant zero_le_one le_rfl hδ0 hδ1
    (17 / 50) 0 0 (99 / 100) (99 / 100) (by norm_num)
  exact (le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_gammaDeg_gammaDegLimit _ hδ0 hδ1 3))
    (Filter.Eventually.of_forall hg3)).trans_lt (by norm_num)

/-- At $q = 4 / 5$ and $\delta = 7 / 20 > 1 / 3$, high-degree variable nodes satisfy
$99 / 100 < \gamma_6^{(\infty)}$ while low-degree variable nodes satisfy
$\gamma_3^{(\infty)} < 37 / 50$. -/
theorem gammaDegLimit_twoDegree33_four_fifths_bounds :
    99 / 100 < gammaDegLimit (Bs (4 / 5) (by norm_num) (by norm_num)) (7 / 20) 6 ∧
      gammaDegLimit (Bs (4 / 5) (by norm_num) (by norm_num)) (7 / 20) 3 < 37 / 50 := by
  have hq0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hq1 : (4 / 5 : ℝ) ≤ 1 := by norm_num
  have hδ0 : (0 : ℝ) ≤ 7 / 20 := by norm_num
  have hδ1 : (7 / 20 : ℝ) ≤ 1 := by norm_num
  refine ⟨?_, ?_⟩
  · let S := step33 (q := 4 / 5) (δ := 7 / 20) hq0 hq1 hδ0 hδ1
    have h0 : alpha (Bs (4 / 5) hq0 hq1) (7 / 20) 0 3 ≤ 7 / 20 ∧
        alpha (Bs (4 / 5) hq0 hq1) (7 / 20) 0 6 ≤ 7 / 20 := ⟨by simp, by simp⟩
    have h1 := S (97 / 100) 1 (7 / 20) (31 / 100) h0 (by norm_num)
    have h2 := S (119 / 125) 1 (7 / 20) (29 / 100) h1 (by norm_num)
    have h3 := S (47 / 50) 1 (7 / 20) (27 / 100) h2 (by norm_num)
    have h4 := S (116 / 125) 1 (7 / 20) (13 / 50) h3 (by norm_num)
    have h5 := S (23 / 25) 1 (7 / 20) (1 / 4) h4 (by norm_num)
    have h6 := S (114 / 125) 1 (7 / 20) (6 / 25) h5 (by norm_num)
    have h7 := S (451 / 500) 1 (7 / 20) (23 / 100) h6 (by norm_num)
    have h8 := S (223 / 250) 1 (7 / 20) (21 / 100) h7 (by norm_num)
    have h9 := S (87 / 100) 1 (7 / 20) (19 / 100) h8 (by norm_num)
    have h10 := S (211 / 250) 1 (7 / 20) (17 / 100) h9 (by norm_num)
    have h11 := S (203 / 250) 1 (7 / 20) (7 / 50) h10 (by norm_num)
    have h12 := S (189 / 250) 1 (7 / 20) (11 / 100) h11 (by norm_num)
    have h13 := S (171 / 250) 1 (7 / 20) (7 / 100) h12 (by norm_num)
    have h14 := S (281 / 500) 1 (7 / 20) (3 / 100) h13 (by norm_num)
    have hb9_le : beta (Bs (4 / 5) hq0 hq1) (7 / 20) 15 9 ≤ 201 / 500 := by
      rw [beta9_succ_33]
      have hc1 := convex_le (by norm_num : (0 : ℝ) ≤ (1 - 4 / 5) / 2)
        (by norm_num : (0 : ℝ) ≤ (1 + 4 / 5) / 2) h14.1 h14.2
      exact (sub_le_sub_left (pow_le_pow_left₀ (by norm_num)
        (sub_le_sub_left hc1 1) 8) 1).trans (by norm_num)
    have hb18_le := beta_le_one (Bs (4 / 5) hq0 hq1) hδ0 hδ1 15 18
    have hg15 : (99 / 100 : ℝ) < gammaDeg (Bs (4 / 5) hq0 hq1) (7 / 20) 15 6 := by
      rw [gammaDeg6_33]
      have hv_nn := convex_nonneg (by norm_num : (0 : ℝ) ≤ (1 + 4 / 5) / 2)
        (by norm_num : (0 : ℝ) ≤ (1 - 4 / 5) / 2)
        (beta_nonneg (Bs (4 / 5) hq0 hq1) hδ0 hδ1 15 9)
        (beta_nonneg (Bs (4 / 5) hq0 hq1) hδ0 hδ1 15 18)
      have hv_le := convex_le (by norm_num : (0 : ℝ) ≤ (1 + 4 / 5) / 2)
        (by norm_num : (0 : ℝ) ≤ (1 - 4 / 5) / 2) hb9_le hb18_le
      have hp6 := pow_le_pow_left₀ hv_nn hv_le 6
      linarith [show (1 : ℝ) - (7 / 20) *
        ((1 + 4 / 5) / 2 * (201 / 500) + (1 - 4 / 5) / 2 * 1) ^ 6 > 99 / 100 by norm_num]
    exact hg15.trans_le (ge_of_tendsto ((tendsto_add_atTop_iff_nat 15).mpr
      (tendsto_gammaDeg_gammaDegLimit _ hδ0 hδ1 6))
      (Filter.Eventually.of_forall fun k ↦
        monotone_gammaDeg _ hδ0 hδ1 6 (Nat.le_add_left 15 k)))
  · have hg3 := gammaDeg3_succ_le_of_invariant hq0 hq1 hδ0 hδ1
      (7 / 25) 0 (1 / 5) (99 / 100) (911 / 1000) (by norm_num)
    exact (le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_gammaDeg_gammaDegLimit _ hδ0 hδ1 3))
      (Filter.Eventually.of_forall hg3)).trans_lt (by norm_num)

/-- Independent ($q = 0$) decoding threshold upper bound $\delta^*(0) \le 28 / 100$ for the
$d = 3, G = 3$ two-degree ensemble. -/
theorem threshold_twoDegree33_zero_le :
    threshold (Bs 0 le_rfl zero_le_one) ≤ 28 / 100 :=
  threshold_le_of_invariant le_rfl zero_le_one (by norm_num) (by norm_num)
    (219 / 1000) (19 / 125) (403 / 500) (969 / 1000) (1775 / 2000) (by norm_num) (by norm_num)

/-- Independent ($q = 0$) decoding threshold lower bound $1 / 5 \le \delta^*(0)$ for the
$d = 3, G = 3$ two-degree ensemble. -/
theorem le_threshold_twoDegree33_zero :
    1 / 5 ≤ threshold (Bs 0 le_rfl zero_le_one) := by
  have hδ0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hδ1 : (1 / 5 : ℝ) ≤ 1 := by norm_num
  let S := step33 (q := 0) (δ := 1 / 5) le_rfl zero_le_one hδ0 hδ1
  have h0 : alpha (Bs 0 le_rfl zero_le_one) (1 / 5) 0 3 ≤ 1 / 5 ∧
      alpha (Bs 0 le_rfl zero_le_one) (1 / 5) 0 6 ≤ 1 / 5 := ⟨by simp, by simp⟩
  have h1 := S (21 / 25) (49 / 50) (17 / 100) (13 / 100) h0 (by norm_num)
  have h2 := S (73 / 100) (47 / 50) (7 / 50) (9 / 100) h1 (by norm_num)
  have h3 := S (63 / 100) (22 / 25) (3 / 25) (1 / 20) h2 (by norm_num)
  have h4 := S (51 / 100) (39 / 50) (9 / 100) (3 / 100) h3 (by norm_num)
  have h5 := S (2 / 5) (33 / 50) (3 / 50) (1 / 100) h4 (by norm_num)
  have h6 := S (1 / 4) (23 / 50) (3 / 100) (1 / 100) h5 (by norm_num)
  have h7 := S (3 / 20) (3 / 10) (1 / 50) (1 / 100) h6 (by norm_num)
  have h8 := S (3 / 25) (23 / 100) (1 / 100) (1 / 100) h7 (by norm_num)
  exact le_threshold_twoDegree33_of_small le_rfl zero_le_one hδ0 (by norm_num) h8

/-- Negatively correlated ($q = 37 / 100$, `Equiv.swap 0 1`) decoding threshold lower bound
$29 / 100 \le \delta^*(37 / 100)$ for the $d = 3, G = 3$ two-degree ensemble. -/
theorem le_threshold_twoDegree33_negCorr :
    29 / 100 ≤ threshold (Bs (37 / 100) (by norm_num) (by norm_num)) := by
  have hq0 : (0 : ℝ) ≤ 37 / 100 := by norm_num
  have hq1 : (37 / 100 : ℝ) ≤ 1 := by norm_num
  have hδ0 : (0 : ℝ) ≤ 29 / 100 := by norm_num
  have hδ1 : (29 / 100 : ℝ) ≤ 1 := by norm_num
  let S := step33 (q := 37 / 100) (δ := 29 / 100) hq0 hq1 hδ0 hδ1
  have h0 : alpha (Bs (37 / 100) hq0 hq1) (29 / 100) 0 3 ≤ 29 / 100 ∧
      alpha (Bs (37 / 100) hq0 hq1) (29 / 100) 0 6 ≤ 29 / 100 := ⟨by simp, by simp⟩
  have h1 := S (1871 / 2000) (399 / 400) (111 / 400) (461 / 2000) h0 (by norm_num)
  have h2 := S (179 / 200) (1989 / 2000) (539 / 2000) (99 / 500) h1 (by norm_num)
  have h3 := S (108 / 125) (124 / 125) (263 / 1000) (351 / 2000) h2 (by norm_num)
  have h4 := S (67 / 80) (99 / 100) (103 / 400) (79 / 500) h3 (by norm_num)
  have h5 := S (1627 / 2000) (79 / 80) (101 / 400) (287 / 2000) h4 (by norm_num)
  have h6 := S (1583 / 2000) (197 / 200) (31 / 125) (131 / 1000) h5 (by norm_num)
  have h7 := S (1541 / 2000) (393 / 400) (487 / 2000) (239 / 2000) h6 (by norm_num)
  have h8 := S (749 / 1000) (49 / 50) (239 / 1000) (109 / 1000) h7 (by norm_num)
  have h9 := S (291 / 400) (977 / 1000) (469 / 2000) (99 / 1000) h8 (by norm_num)
  have h10 := S (1411 / 2000) (1947 / 2000) (459 / 2000) (179 / 2000) h9 (by norm_num)
  have h11 := S (273 / 400) (1939 / 2000) (449 / 2000) (2 / 25) h10 (by norm_num)
  have h12 := S (1317 / 2000) (1931 / 2000) (219 / 1000) (143 / 2000) h11 (by norm_num)
  have h13 := S (317 / 500) (1921 / 2000) (427 / 2000) (63 / 1000) h12 (by norm_num)
  have h14 := S (76 / 125) (1909 / 2000) (83 / 400) (111 / 2000) h13 (by norm_num)
  have h15 := S (233 / 400) (237 / 250) (403 / 2000) (6 / 125) h14 (by norm_num)
  have h16 := S (1111 / 2000) (941 / 1000) (39 / 200) (83 / 2000) h15 (by norm_num)
  have h17 := S (1059 / 2000) (933 / 1000) (377 / 2000) (71 / 2000) h16 (by norm_num)
  have h18 := S (1007 / 2000) (1847 / 2000) (91 / 500) (61 / 2000) h17 (by norm_num)
  have h19 := S (479 / 1000) (457 / 500) (351 / 2000) (13 / 500) h18 (by norm_num)
  have h20 := S (911 / 2000) (1807 / 2000) (169 / 1000) (11 / 500) h19 (by norm_num)
  have h21 := S (173 / 400) (223 / 250) (81 / 500) (19 / 1000) h20 (by norm_num)
  have h22 := S (823 / 2000) (1759 / 2000) (311 / 2000) (2 / 125) h21 (by norm_num)
  have h23 := S (781 / 2000) (1733 / 2000) (149 / 1000) (27 / 2000) h22 (by norm_num)
  have h24 := S (741 / 2000) (341 / 400) (57 / 400) (23 / 2000) h23 (by norm_num)
  have h25 := S (44 / 125) (67 / 80) (17 / 125) (1 / 100) h24 (by norm_num)
  have h26 := S (67 / 200) (1643 / 2000) (13 / 100) (17 / 2000) h25 (by norm_num)
  have h27 := S (637 / 2000) (1611 / 2000) (247 / 2000) (7 / 1000) h26 (by norm_num)
  have h28 := S (301 / 1000) (1573 / 2000) (233 / 2000) (3 / 500) h27 (by norm_num)
  have h29 := S (567 / 2000) (1531 / 2000) (219 / 2000) (1 / 200) h28 (by norm_num)
  have h30 := S (133 / 500) (371 / 500) (51 / 500) (1 / 250) h29 (by norm_num)
  have h31 := S (99 / 400) (143 / 200) (187 / 2000) (3 / 1000) h30 (by norm_num)
  have h32 := S (113 / 500) (681 / 1000) (21 / 250) (1 / 500) h31 (by norm_num)
  have h33 := S (81 / 400) (639 / 1000) (73 / 1000) (3 / 2000) h32 (by norm_num)
  have h34 := S (177 / 1000) (1171 / 2000) (61 / 1000) (1 / 1000) h33 (by norm_num)
  have h35 := S (149 / 1000) (519 / 1000) (47 / 1000) (1 / 2000) h34 (by norm_num)
  have h36 := S (23 / 200) (857 / 2000) (4 / 125) (1 / 2000) h35 (by norm_num)
  have h37 := S (161 / 2000) (79 / 250) (17 / 1000) (1 / 2000) h36 (by norm_num)
  have h38 := S (9 / 200) (183 / 1000) (3 / 500) (1 / 2000) h37 (by norm_num)
  exact le_threshold_twoDegree33_of_small hq0 hq1 hδ0 (by norm_num)
    ⟨h38.1.trans (by norm_num), h38.2.trans (by norm_num)⟩

/-- Fully decoupled ($q = 1$, `Equiv.swap 0 1`) decoding threshold upper bound
$\delta^*(1) \le 9 / 50$, dominated by the $(3, 18)$-regular component. -/
theorem threshold_twoDegree33_one_le :
    threshold (Bs 1 zero_le_one le_rfl) ≤ 9 / 50 :=
  threshold_le_of_invariant zero_le_one le_rfl (by norm_num) (by norm_num)
    (1 / 10) 0 0 (4 / 5) (4 / 5) (by norm_num) (by norm_num)

/-- Strict decoding-threshold improvement under negative degree-degree correlation:
$\delta^*(0) < \delta^*(37 / 100)$ for the $d = 3, G = 3$ two-degree ensemble under
`Equiv.swap 0 1`. -/
theorem threshold_twoDegree33_zero_lt_negCorr :
    threshold (Bs 0 le_rfl zero_le_one) <
      threshold (Bs (37 / 100) (by norm_num) (by norm_num)) :=
  (threshold_twoDegree33_zero_le.trans_lt (by norm_num : (28 / 100 : ℝ) < 29 / 100)).trans_le
    le_threshold_twoDegree33_negCorr

/-- Decoupling threshold drop at $q = 1$: $\delta^*(1) < \delta^*(0)$ and
$\delta^*(1) < \delta^*(37 / 100)$ for the $d = 3, G = 3$ two-degree ensemble under
`Equiv.swap 0 1`. -/
theorem threshold_twoDegree33_one_lt_zero_and_negCorr :
    threshold (Bs 1 zero_le_one le_rfl) < threshold (Bs 0 le_rfl zero_le_one) ∧
      threshold (Bs 1 zero_le_one le_rfl) <
        threshold (Bs (37 / 100) (by norm_num) (by norm_num)) := by
  have h10 : threshold (Bs 1 zero_le_one le_rfl) < threshold (Bs 0 le_rfl zero_le_one) :=
    (threshold_twoDegree33_one_le.trans_lt (by norm_num : (9 / 50 : ℝ) < 1 / 5)).trans_le
      le_threshold_twoDegree33_zero
  exact ⟨h10, h10.trans threshold_twoDegree33_zero_lt_negCorr⟩

end TwoDegree33

end Papers.arxiv_2211_07085

end
