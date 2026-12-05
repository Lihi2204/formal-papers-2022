module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_10720.AuxiliaryGPPA

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Linear Convergence of Generalized Proximal Point Algorithms

This module formalizes Section 5.2 ("Linear convergence of generalized proximal point
algorithms") of Hui Ouyang, *Linear Convergence of Generalized Proximal Point Algorithms for
Monotone Inclusion Problems* (`arXiv:2203.10720v1`), under standard Lean axioms:

- **Q-linear and R-linear convergence under metric subregularity**, proving local Q-linear,
  R-linear, and geometric decay when $J_{c_k A} x_k \to \bar{x}$, the $\lambda_k \equiv 1$ rate
  simplification, and finite-dimensional convergence under summable step errors alongside
  counterexamples on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)` when $\mathrm{zer}\, A$ is not a
  singleton.
- **Q-linear and R-linear convergence under inverse Lipschitz continuity at zero**, proving local
  and global convergence under residual vanishing or summable step errors together with the
  relaxation-bound equivalence and the exact rate comparison with Tao–Yuan's factor.
- **R-linear convergence without singleton zeros via non-stationary KM theory**, establishing both
  inexact distance-squared $R$-linear convergence and exact iterate $R$-linear convergence.

## Main declarations

- Metric-subregularity Q-linear and R-linear convergence: `gppa_qLinear_of_metricSub`,
  `gppa_qLinear_of_metricSub_singleton`, `gppa_convergesQLinearlyTo_of_metricSub_singleton`,
  `gppa_convergesRLinearlyTo_of_metricSub_singleton`, `gppa_qLinear_of_metricSub_lambda_one`,
  `gppa_finiteDimensional_qLinear_of_metricSub_singleton`,
  `gppa_finiteDimensional_convergesQLinearlyTo_of_metricSub_singleton`,
  `gppa_finiteDimensional_convergesRLinearlyTo_of_metricSub_singleton`,
  `gppa_finiteDimensional_qLinear_of_metricSub_at_point`,
  `gppa_finiteDimensional_qLinear_of_forall_zeroSet_metricSub`,
  `counterexample_prop_JckAMetricSub_non_singleton`, `counterexample_prop_JckAMetricSub_euclidean`.
- Inverse-Lipschitz Q-linear and R-linear convergence: `gppa_qLinear_of_invLipschitz_of_tendsto`,
  `gppa_convergesQLinearlyTo_of_invLipschitz_of_tendsto`,
  `gppa_convergesRLinearlyTo_of_invLipschitz_of_tendsto`, `gppa_qLinear_of_invLipschitz`,
  `gppa_convergesQLinearlyTo_of_invLipschitz`, `gppa_convergesRLinearlyTo_of_invLipschitz`,
  `iInf_pos_and_iSup_lt_two_iff_mem_Ioo_and_liminf_limsup`,
  `invLipschitz_optimalRho_le_taoYuan_zeta`, `gppa_qLinear_of_invLipschitz_lambda_one`.
- Non-singleton R-linear convergence: `gppaKmBeta`, `gppaKmBeta_def`, `gppaKmRho`,
  `gppaKmRho_def`, `gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v1`,
, lines 1589–1893):
-  (`main.tex:1594–1662`): `gppa_qLinear_of_metricSub`,
  `gppa_qLinear_of_metricSub_singleton`, `gppa_convergesQLinearlyTo_of_metricSub_singleton`,
  `gppa_convergesRLinearlyTo_of_metricSub_singleton`.
-  (`1664–1670`): `gppa_qLinear_of_metricSub_lambda_one`.
-  (`main.tex:1674–1717`):
  `counterexample_prop_JckAMetricSub_non_singleton`, `counterexample_prop_JckAMetricSub_euclidean`,
  `gppa_finiteDimensional_qLinear_of_metricSub_singleton`,
  `gppa_finiteDimensional_convergesQLinearlyTo_of_metricSub_singleton`,
  `gppa_finiteDimensional_convergesRLinearlyTo_of_metricSub_singleton`,
  `gppa_finiteDimensional_qLinear_of_metricSub_at_point`,
  `gppa_finiteDimensional_qLinear_of_forall_zeroSet_metricSub`.
-  (`1723–1766`): `gppa_qLinear_of_invLipschitz_of_tendsto`,
  `gppa_convergesQLinearlyTo_of_invLipschitz_of_tendsto`,
  `gppa_convergesRLinearlyTo_of_invLipschitz_of_tendsto`.
-  (`main.tex:1770–1800`) and following remark (`1802–1824`):
  `gppa_qLinear_of_invLipschitz`, `gppa_convergesQLinearlyTo_of_invLipschitz`,
  `gppa_convergesRLinearlyTo_of_invLipschitz`,
  `iInf_pos_and_iSup_lt_two_iff_mem_Ioo_and_liminf_limsup`,
  `invLipschitz_optimalRho_le_taoYuan_zeta`, `gppa_qLinear_of_invLipschitz_lambda_one`.
-  (`main.tex:1828–1893`): `gppaKmBeta`,
  `gppaKmRho`, `gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub`.

## Formalization Notes

One statement discrepancy in Section 5.2 of `arXiv:2203.10720v1` is documented with compiling
counterexamples and repaired forms:
- (i) (`main.tex:1674–1695`, proof lines 1711–1715): assumes
  $\mathcal{H} = \mathbb{R}^n$ and metric subregularity of $A$ at $\bar{x} \in \mathrm{zer}\, A$,
  and claims $x_k \to \bar{x}$ via . However, weak/strong
  convergence in a finite-dimensional space only produces *some* limit $\hat{x} \in
  \mathrm{zer}\, A$, which need not equal $\bar{x}$ when $\mathrm{zer}\, A$ is not a singleton.
  For instance, $A(x) = \{f(x)\}$ on $\mathbb{R}$ (and on `EuclideanSpace ℝ (Fin 1)`) with
  $f(x) = x - 1$ ($x \ge 1$), $0$ ($|x| \le 1$), $-(x + 1)^2$ ($x \le -1$) is maximally monotone
  with $\mathrm{zer}\, A = [-1, 1]$ and metrically subregular at $\bar{x} = 1$, yet the exact PPA
  ($c_k \equiv 1$, $\lambda_k \equiv 1$, $e_k \equiv 0$, $\eta_k \equiv 0$) started at $x_0 = -2$
  converges sublinearly to $-1$ with step ratios $\|x_{k+1} - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|
  / \|x_k - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\| \to 1$
  (`counterexample_prop_JckAMetricSub_non_singleton`,
  `counterexample_prop_JckAMetricSub_euclidean`). Repaired under $\mathrm{zer}\, A = \{\bar{x}\}$
  (`gppa_finiteDimensional_qLinear_of_metricSub_singleton`), when `gppaIter` converges to $\bar{x}$
  (`gppa_finiteDimensional_qLinear_of_metricSub_at_point`), and under metric subregularity across
  all of $\mathrm{zer}\, A$ (`gppa_finiteDimensional_qLinear_of_forall_zeroSet_metricSub`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_10720

/-! ### Asymptotic Contraction Factor Bounds and Geometric-Tail Transfer -/

section LinearGPPAHelpers

private lemma exists_eventually_ge_pos_of_ereal_pos_liminf {u : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (u k : EReal)) atTop) :
    ∃ c₀ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c₀ ≤ u k := by
  generalize hL : Filter.liminf (fun k : ℕ ↦ (u k : EReal)) atTop = L at hlim
  have hex : ∃ r > (0 : ℝ), (r : EReal) < L := by
    induction L using EReal.rec with
    | bot => exact absurd hlim (not_lt_of_ge bot_le)
    | coe m =>
      exact ⟨m / 2, by linarith [EReal.coe_pos.mp hlim],
        EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_pos.mp hlim])⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  obtain ⟨r, hr0, hrL⟩ := hex
  rw [← hL] at hrL
  exact ⟨r, hr0, (Filter.eventually_lt_of_lt_liminf hrL
    (isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le⟩

private lemma exists_eventually_Icc_of_ereal_liminf_limsup {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2)
    (hliminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlimsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    ∃ l₀ l₁ : ℝ, 0 < l₀ ∧ l₀ ≤ l₁ ∧ l₁ < 2 ∧ ∀ᶠ k : ℕ in atTop, lam k ∈ Set.Icc l₀ l₁ := by
  obtain ⟨hlow, hhigh⟩ := (ereal_liminf_pos_and_limsup_lt_two_iff_real
    (fun k ↦ ⟨(hlam k).1.le, (hlam k).2.le⟩)).mp ⟨hliminf, hlimsup⟩
  let l₀ : ℝ := Filter.liminf lam atTop / 2
  let l₁ : ℝ := (Filter.limsup lam atTop + 2) / 2
  have hev_lo : ∀ᶠ k : ℕ in atTop, l₀ < lam k := Filter.eventually_lt_of_lt_liminf
    (half_lt_self hlow) (isBoundedUnder_of ⟨0, fun k ↦ (hlam k).1.le⟩)
  have hev_hi : ∀ᶠ k : ℕ in atTop, lam k < l₁ := Filter.eventually_lt_of_limsup_lt
    (by dsimp [l₁]; linarith) (isBoundedUnder_of ⟨2, fun k ↦ (hlam k).2.le⟩)
  obtain ⟨_, hk₀_lo, hk₀_hi⟩ := (hev_lo.and hev_hi).exists
  refine ⟨l₀, l₁, half_pos hlow, (hk₀_lo.trans hk₀_hi).le, by dsimp [l₁]; linarith, ?_⟩
  filter_upwards [hev_lo, hev_hi] with _ hk1 hk2 using ⟨hk1.le, hk2.le⟩

private lemma exists_eventually_optimalRho_le {c lam : ℕ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    ∃ r₀ < (1 : ℝ), 0 ≤ r₀ ∧ ∀ᶠ k : ℕ in atTop, optimalRho (lam k) (t₀ / c k) ≤ r₀ := by
  obtain ⟨c₀, hc₀_pos, hev_c⟩ := exists_eventually_ge_pos_of_ereal_pos_liminf hc_liminf
  obtain ⟨l₀, l₁, hl₀_pos, hl₀₁, hl₁_lt, hev_lam⟩ :=
    exists_eventually_Icc_of_ereal_liminf_limsup hlam hlam_liminf hlam_limsup
  let M₁ : ℝ := max (|1 - l₀ / (t₀ / c₀ + 1)|) (|l₁ - 1|)
  let M₂ : ℝ := Real.sqrt (1 - l₀ * (2 - l₁) * (1 / (1 + (t₀ / c₀) ^ 2)))
  let r₀ : ℝ := max M₁ M₂
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM₁_lt : M₁ < 1 := by
    have h1 : 0 < l₀ / (t₀ / c₀ + 1) := div_pos hl₀_pos (by positivity)
    have h2 : l₀ / (t₀ / c₀ + 1) < l₀ :=
      div_lt_self hl₀_pos (lt_add_of_pos_left 1 (div_pos ht₀ hc₀_pos))
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hrad_lt : 1 - l₀ * (2 - l₁) * (1 / (1 + (t₀ / c₀) ^ 2)) < 1 := by
    have : 0 < 2 - l₁ := sub_pos.mpr hl₁_lt
    have hpos : 0 < l₀ * (2 - l₁) * (1 / (1 + (t₀ / c₀) ^ 2)) := by positivity
    linarith
  have hM₂_lt : M₂ < 1 := by
    dsimp only [M₂]
    rcases le_or_gt 0 (1 - l₀ * (2 - l₁) * (1 / (1 + (t₀ / c₀) ^ 2))) with hnn | hneg
    · exact (Real.sqrt_lt_sqrt hnn hrad_lt).trans_eq Real.sqrt_one
    · rw [Real.sqrt_eq_zero'.mpr hneg.le]; exact zero_lt_one
  have hr₀_nn : 0 ≤ r₀ := hM₁_nn.trans (le_max_left _ _)
  refine ⟨r₀, max_lt hM₁_lt hM₂_lt, hr₀_nn, ?_⟩
  filter_upwards [hev_c, hev_lam] with k hk_c hk_lam
  have htk_pos : 0 < t₀ / c k := div_pos ht₀ (hc k)
  have htk_le : t₀ / c k ≤ t₀ / c₀ := div_le_div_of_nonneg_left ht₀.le hc₀_pos hk_c
  have h1_pos : 0 < t₀ / c k + 1 := by positivity
  have hdiv_lo : l₀ / (t₀ / c₀ + 1) ≤ lam k / (t₀ / c k + 1) :=
    (div_le_div_of_nonneg_left hl₀_pos.le h1_pos (by linarith)).trans
      (div_le_div_of_nonneg_right hk_lam.1 h1_pos.le)
  have hdiv_hi : lam k / (t₀ / c k + 1) ≤ l₁ :=
    (div_le_div_of_nonneg_right hk_lam.2 h1_pos.le).trans
      (div_le_self (hl₀_pos.le.trans hl₀₁) (by linarith))
  have hterm1_abs : |1 - lam k / (t₀ / c k + 1)| ≤ M₁ := by
    have ha := abs_le.mp (le_max_left (|1 - l₀ / (t₀ / c₀ + 1)|) (|l₁ - 1|))
    have hb := abs_le.mp (le_max_right (|1 - l₀ / (t₀ / c₀ + 1)|) (|l₁ - 1|))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1_sq : (1 - lam k / (t₀ / c k + 1)) ^ 2 ≤ M₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hterm1_abs 2
  have hterm2_le : 1 - lam k * (2 - lam k) * (1 / (1 + (t₀ / c k) ^ 2)) ≤ M₂ ^ 2 := by
    have hprod_ge : l₀ * (2 - l₁) ≤ lam k * (2 - lam k) :=
      mul_le_mul hk_lam.1 (sub_le_sub_left hk_lam.2 2) (sub_pos.mpr hl₁_lt).le (hlam k).1.le
    have hinv_ge : 1 / (1 + (t₀ / c₀) ^ 2) ≤ 1 / (1 + (t₀ / c k) ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (pow_le_pow_left₀ htk_pos.le htk_le 2) 1)
    have hmul_ge := mul_le_mul hprod_ge hinv_ge (by positivity)
      (mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le))
    dsimp only [M₂]
    rcases le_or_gt 0 (1 - l₀ * (2 - l₁) * (1 / (1 + (t₀ / c₀) ^ 2))) with hnn | hneg
    · exact (by linarith : 1 - lam k * (2 - lam k) * (1 / (1 + (t₀ / c k) ^ 2)) ≤ _).trans_eq
        (Real.sq_sqrt hnn).symm
    · exact (by linarith : 1 - lam k * (2 - lam k) * (1 / (1 + (t₀ / c k) ^ 2)) ≤ _).trans
        (sq_nonneg _)
  have hsq_le : optimalRhoSq (lam k) (t₀ / c k) ≤ r₀ ^ 2 := by
    rw [optimalRhoSq_def]
    exact max_le (hterm1_sq.trans (pow_le_pow_left₀ hM₁_nn (le_max_left _ _) 2))
      (hterm2_le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2))
  rw [optimalRho_eq_sqrt]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hr₀_nn)

private lemma exists_eventually_subregUpperRho_le {c lam : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    ∃ r₀ < (1 : ℝ), 0 ≤ r₀ ∧ ∀ᶠ k : ℕ in atTop, subregUpperRho (lam k) κ (c k) ≤ r₀ := by
  obtain ⟨c₀, hc₀_pos, hev_c⟩ := exists_eventually_ge_pos_of_ereal_pos_liminf hc_liminf
  obtain ⟨l₀, l₁, hl₀_pos, _, hl₁_lt, hev_lam⟩ :=
    exists_eventually_Icc_of_ereal_liminf_limsup hlam hlam_liminf hlam_limsup
  let r₀ : ℝ := Real.sqrt (1 - l₀ * (2 - l₁) * (1 / (1 + κ / c₀) ^ 2))
  have hrad_lt : 1 - l₀ * (2 - l₁) * (1 / (1 + κ / c₀) ^ 2) < 1 := by
    have : 0 < 2 - l₁ := sub_pos.mpr hl₁_lt
    have hpos : 0 < l₀ * (2 - l₁) * (1 / (1 + κ / c₀) ^ 2) := by positivity
    linarith
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]
    rcases le_or_gt 0 (1 - l₀ * (2 - l₁) * (1 / (1 + κ / c₀) ^ 2)) with hnn | hneg
    · exact (Real.sqrt_lt_sqrt hnn hrad_lt).trans_eq Real.sqrt_one
    · rw [Real.sqrt_eq_zero'.mpr hneg.le]; exact zero_lt_one
  refine ⟨r₀, hr₀_lt, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hev_c, hev_lam] with k hk_c hk_lam
  have hprod_ge : l₀ * (2 - l₁) ≤ lam k * (2 - lam k) :=
    mul_le_mul hk_lam.1 (sub_le_sub_left hk_lam.2 2) (sub_pos.mpr hl₁_lt).le (hlam k).1.le
  have hdiv_le : κ / c k ≤ κ / c₀ := div_le_div_of_nonneg_left hκ.le hc₀_pos hk_c
  have hpos_k : 0 < 1 + κ / c k := add_pos zero_lt_one (div_pos hκ (hc k))
  have hinv_ge : 1 / (1 + κ / c₀) ^ 2 ≤ 1 / (1 + κ / c k) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hpos_k 2) (pow_le_pow_left₀ hpos_k.le (by linarith) 2)
  have hmul_ge := mul_le_mul hprod_ge hinv_ge (by positivity)
    (mul_nonneg (hlam k).1.le (sub_nonneg.mpr (hlam k).2.le))
  rw [subregUpperRho_eq_sqrt]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma eventually_ratio_le_of_tendsto_zero {η ε r : ℕ → ℝ} {r₀ : ℝ}
    (hη : ∀ k, 0 ≤ η k) (hε : ∀ k, 0 ≤ ε k) (hηε : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) (hr_le : ∀ᶠ k : ℕ in atTop, r k ≤ r₀) :
    ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ,
      ∀ k ≥ K, η k * ε k < 1 ∧ (r k + η k * ε k) / (1 - η k * ε k) ≤ μ := by
  let μ : ℝ := (r₀ + 1) / 2
  have hμ_mem : μ ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩
  let δ : ℝ := (1 - r₀) / (2 * (μ + 1))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr1) (by linarith [hμ_mem.1])
  have hev_small := (tendsto_order.mp hηε).2 (min (1 / 2) δ) (lt_min (by norm_num) hδ_pos)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hr_le.and hev_small)
  refine ⟨μ, hμ_mem, K, fun k hk ↦ ?_⟩
  obtain ⟨hrk, hlt⟩ := hK k hk
  have hhalf : η k * ε k < 1 / 2 := hlt.trans_le (min_le_left _ _)
  have hδk : η k * ε k < δ := hlt.trans_le (min_le_right _ _)
  have h1 : η k * ε k < 1 := by linarith
  refine ⟨h1, (div_le_iff₀ (sub_pos.mpr h1)).mpr ?_⟩
  have h1' : (μ + 1) * (η k * ε k) ≤ (μ + 1) * δ :=
    mul_le_mul_of_nonneg_left hδk.le (by linarith [hμ_mem.1])
  have h2' : (μ + 1) * δ = (1 - r₀) / 2 := by
    dsimp only [δ]; field_simp [show μ + 1 ≠ 0 by linarith [hμ_mem.1]]
  have hηε_nn : 0 ≤ η k * ε k := mul_nonneg (hη k) (hε k)
  dsimp only [μ] at *; linarith

private lemma tail_geom_of_step {a : ℕ → ℝ} {μ : ℝ} {K : ℕ}
    (hμ0 : 0 ≤ μ) (hstep : ∀ k ≥ K, a (k + 1) ≤ μ * a k) :
    ∀ k ≥ K, a k ≤ μ ^ (k - K) * a K := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ']
    calc a (K + d + 1) ≤ μ * a (K + d) := hstep (K + d) (Nat.le_add_right K d)
      _ ≤ μ * (μ ^ d * a K) := mul_le_mul_of_nonneg_left (ih (Nat.le_add_right K d)) hμ0
      _ = (μ * μ ^ d) * a K := by ring

private lemma norm_sub_nearestPointProj_resolvent_le_sqrt_two_mul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
        (MonotoneOperator.resolvent A γ x)‖ ≤
      Real.sqrt 2 * Metric.infDist x (MonotoneOperator.zeroSet A) := by
  set Jx := MonotoneOperator.resolvent A γ x
  set px := Metric.nearestPointProj (MonotoneOperator.zeroSet A) x
  set pk := Metric.nearestPointProj (MonotoneOperator.zeroSet A) Jx
  have hpx_mem : px ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer x
  have hpx_norm : ‖x - px‖ = Metric.infDist x (MonotoneOperator.zeroSet A) :=
    norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer x
  have hJx_pk : ‖Jx - pk‖ ≤ ‖Jx - px‖ := by
    rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer Jx]
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpx_mem
  have hfne := norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le hA hγ x hpx_mem
  have htri : ‖x - pk‖ ≤ ‖x - Jx‖ + ‖Jx - pk‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - Jx) (Jx - pk)
  have hsq : (‖x - Jx‖ + ‖Jx - px‖) ^ 2 ≤ (Real.sqrt 2 * ‖x - px‖) ^ 2 := by
    calc (‖x - Jx‖ + ‖Jx - px‖) ^ 2 ≤ 2 * (‖Jx - px‖ ^ 2 + ‖x - Jx‖ ^ 2) := by
            nlinarith [sq_nonneg (‖x - Jx‖ - ‖Jx - px‖)]
      _ ≤ 2 * ‖x - px‖ ^ 2 := mul_le_mul_of_nonneg_left hfne zero_le_two
      _ = (Real.sqrt 2 * ‖x - px‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hsum_le := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [← hpx_norm]; linarith

private lemma gppaIter_eq_const_of_mem_zeroSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    {x₀ : H} (hA : MonotoneOperator.IsMaximalMonotone A) (hc : ∀ k, 0 < c k)
    (hη : ∀ k, 0 ≤ η k) (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k -
      gppaIter A c lam η e x₀ (k + 1)‖)
    {K : ℕ} (hηε : ∀ k ≥ K, η k * ε k < 1)
    (hxK : gppaIter A c lam η e x₀ K ∈ MonotoneOperator.zeroSet A) :
    ∀ k ≥ K, gppaIter A c lam η e x₀ k = gppaIter A c lam η e x₀ K := by
  let x := gppaIter A c lam η e x₀
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hk_eq : x (K + d) = x K := ih (Nat.le_add_right K d)
    have hfix : MonotoneOperator.resolvent A (c (K + d)) (x (K + d)) = x (K + d) :=
      (hA.isFixedPt_resolvent_iff (hc (K + d))).mpr (hk_eq ▸ hxK)
    have hstep_diff : x (K + d + 1) - x (K + d) = η (K + d) • e (K + d) := by
      dsimp only [x]; rw [gppaIter_succ_eq, hfix]; module
    have hnorm_diff : ‖x (K + d) - x (K + d + 1)‖ ≤
        (η (K + d) * ε (K + d)) * ‖x (K + d) - x (K + d + 1)‖ := by
      calc ‖x (K + d) - x (K + d + 1)‖ = ‖x (K + d + 1) - x (K + d)‖ := norm_sub_rev _ _
        _ = η (K + d) * ‖e (K + d)‖ := by rw [hstep_diff, norm_smul_of_nonneg (hη (K + d))]
        _ ≤ η (K + d) * (ε (K + d) * ‖x (K + d) - x (K + d + 1)‖) :=
            mul_le_mul_of_nonneg_left (he_rel (K + d)) (hη (K + d))
        _ = (η (K + d) * ε (K + d)) * ‖x (K + d) - x (K + d + 1)‖ := by ring
    have hgap : 0 < 1 - η (K + d) * ε (K + d) := sub_pos.mpr (hηε (K + d) (Nat.le_add_right K d))
    have hzero : ‖x (K + d) - x (K + d + 1)‖ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) hgap) (norm_nonneg _)
    have hnext : x (K + d + 1) = x (K + d) := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    simpa only [x, ← Nat.add_assoc] using hnext.trans hk_eq

private lemma exists_geom_index_from_rlinear_bound {a : ℕ → ℝ} {ν : ℝ} {K₀ : ℕ}
    (ha_pos : ∀ k ≥ K₀, 0 < a k) (hν0 : 0 ≤ ν) {C : ℝ} (ha_le : ∀ k ≥ K₀, a k ≤ C * ν ^ (k - K₀))
    {μ : ℝ} (hνμ : ν < μ) :
    ∃ K ≥ K₀, ∀ k ≥ K, a k ≤ μ ^ (k - K) * a K := by
  have hμ0 : 0 < μ := hν0.trans_lt hνμ
  let w : ℕ → ℝ := fun k ↦ a k / μ ^ k
  have hlim_pow : Tendsto (fun m : ℕ ↦ (C / μ ^ K₀) * (ν / μ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hν0 hμ0.le)
      ((div_lt_one hμ0).mpr hνμ)).const_mul (C / μ ^ K₀)
  have hw_shift_lim : Tendsto (fun m : ℕ ↦ w (m + K₀)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ div_nonneg (ha_pos (m + K₀) (Nat.le_add_left K₀ m)).le
      (pow_nonneg hμ0.le _)) (fun m ↦ ?_) hlim_pow
    have hle := ha_le (m + K₀) (Nat.le_add_left K₀ m)
    rw [Nat.add_sub_cancel] at hle
    calc w (m + K₀) ≤ (C * ν ^ m) / μ ^ (m + K₀) :=
            div_le_div_of_nonneg_right hle (pow_nonneg hμ0.le _)
      _ = (C / μ ^ K₀) * (ν / μ) ^ m := by
          rw [pow_add, div_pow]; field_simp [(pow_ne_zero m hμ0.ne'), (pow_ne_zero K₀ hμ0.ne')]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp hw_shift_lim).2 (w K₀) (div_pos (ha_pos K₀ le_rfl) (pow_pos hμ0 K₀)))
  let s : Finset ℕ := Finset.Icc K₀ (M + K₀)
  obtain ⟨K, hK_mem, hK_max⟩ :=
    s.exists_max_image w ⟨K₀, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left K₀ M⟩⟩
  have hK_ge : K₀ ≤ K := (Finset.mem_Icc.mp hK_mem).1
  refine ⟨K, hK_ge, fun k hk ↦ ?_⟩
  have hw_le : w k ≤ w K := by
    rcases le_or_gt k (M + K₀) with hk_le | hk_gt
    · exact hK_max k (Finset.mem_Icc.mpr ⟨hK_ge.trans hk, hk_le⟩)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hK_ge.trans hk)
      have hw_lt : w k < w K₀ := (by omega : k = m + K₀) ▸ hM m (by omega)
      exact hw_lt.le.trans (hK_max K₀ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left K₀ M⟩))
  have hdiv_le := (div_le_div_iff₀ (pow_pos hμ0 k) (pow_pos hμ0 K)).mp hw_le
  rw [show μ ^ k = μ ^ (k - K) * μ ^ K by rw [← pow_add, Nat.sub_add_cancel hk]] at hdiv_le
  exact le_of_mul_le_mul_right (by linarith) (pow_pos hμ0 K)

private lemma convergesRLinearlyTo_of_eventually_step_le {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E}
    (h : ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, ‖y (k + 1) - yBar‖ ≤ μ * ‖y k - yBar‖) :
    Optimization.ConvergesRLinearlyTo y yBar := by
  obtain ⟨μ, ⟨hμ0, hμ1⟩, K, hstep⟩ := h
  refine convergesRLinearlyTo_of_tail_geom ⟨‖y K - yBar‖, norm_nonneg _, μ, ⟨hμ0, hμ1⟩, K, ?_⟩
  intro k hk
  simpa only [mul_comm] using tail_geom_of_step (a := fun i ↦ ‖y i - yBar‖) hμ0 hstep k hk

private lemma tendsto_resolvent_of_tendsto_mem_zeroSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} {xBar : H} {c : ℕ → ℝ} {x : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hxBar : xBar ∈ MonotoneOperator.zeroSet A)
    (hc : ∀ k, 0 < c k) (hx_lim : Tendsto x atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ MonotoneOperator.resolvent A (c k) (x k)) atTop (𝓝 xBar) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hx_lim)
  simpa [dist_eq_norm, (hA.isFixedPt_resolvent_iff (hc k)).mpr hxBar] using
    (hA.lipschitzWith_one_resolvent (hc k)).dist_le_mul (x k) xBar

end LinearGPPAHelpers

/-! ### Q-Linear Convergence of GPPA under Metric Subregularity -/

section MetricSubregularityQLinear

section HilbertMetricSub

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under metric subregularity of maximally monotone $A$ at $\bar{x} \in \mathrm{zer}\, A$ for
$0$, relative step-error control $\|e_k\| \le \varepsilon_k \|x_k - x_{k+1}\|$ with
$\eta_k \varepsilon_k \to 0$, $J_{c_k A} x_k \to \bar{x}$, $\lambda_k \in (0, 2)$,
$\liminf_{k \to \infty} c_k > 0$, and
$0 < \liminf_{k \to \infty} \lambda_k \le \limsup_{k \to \infty} \lambda_k < 2$:
1. Eventually $\rho_k = \mathrm{optimalRho}(\lambda_k, \kappa / c_k) \in (0, 1)$, $\eta_k
   \varepsilon_k < 1$, and $\|x_{k+1} - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\| \le
   \frac{\rho_k + \eta_k \varepsilon_k}{1 - \eta_k \varepsilon_k}
   \|x_k - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|$.
2. There exist $\mu \in [0, 1)$ and $K \in \mathbb{N}$ such that for all $k \ge K$,
   $\|x_{k+1} - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\| \le
   \mu \|x_k - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\| \le
   \mu^{k - K + 1} \|x_K - P_{\mathrm{zer}\, A}(J_{c_K A} x_K)\|$. -/
theorem gppa_qLinear_of_metricSub {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hJ_lim : Tendsto (fun k ↦
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)) atTop (𝓝 xBar))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      optimalRho (lam k) (κ / c k) ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
      ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
        (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K -
            Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c K) (gppaIter A c lam η e x₀ K))‖ := by
  have hκ : 0 < κ := hsub.2.1
  have hzer : (MonotoneOperator.zeroSet A).Nonempty := hsub.zeroSet_nonempty
  let x := gppaIter A c lam η e x₀
  let J := fun k ↦ MonotoneOperator.resolvent A (c k) (x k)
  let p := fun k ↦ Metric.nearestPointProj (MonotoneOperator.zeroSet A) (J k)
  let ρ := fun k ↦ optimalRho (lam k) (κ / c k)
  have hev_ball := hJ_lim.eventually (Metric.closedBall_mem_nhds xBar hsub.2.2.1)
  have hev_half : ∀ᶠ k : ℕ in atTop, η k * ε k < 1 := (tendsto_order.mp hηε_lim).2 1 zero_lt_one
  have hpart1_step : ∀ {k : ℕ}, J k ∈ Metric.closedBall xBar δ → η k * ε k < 1 →
      ρ k ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
        ‖x (k + 1) - p k‖ ≤ (ρ k + η k * ε k) / (1 - η k * ε k) * ‖x k - p k‖ := by
    intro k hk_ball hk_ηε
    refine ⟨optimalRho_mem_Ioo (hlam k) (div_pos hκ (hc k)), hk_ηε, ?_⟩
    simpa [x, J, p, ρ, gppaIter_succ] using
      norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho
        hA hsub (hc k) ⟨(hlam k).1.le, (hlam k).2.le⟩ (hη k) (hε k) hk_ηε hk_ball (he_rel k)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hev_ball.and hev_half)
  refine ⟨⟨K₁, fun k hk ↦ hpart1_step (hK₁ k hk).1 (hK₁ k hk).2⟩, ?_⟩
  obtain ⟨r₁, hr₁_lt, hr₁_nn, hev_ρ⟩ :=
    exists_eventually_optimalRho_le hκ hc hlam hc_liminf hlam_liminf hlam_limsup
  obtain ⟨μ₁, ⟨hμ₁0, hμ₁1⟩, K_opt, hK_opt⟩ :=
    eventually_ratio_le_of_tendsto_zero hη hε hηε_lim hr₁_nn hr₁_lt hev_ρ
  obtain ⟨r₂, hr₂_lt, hr₂_nn, hev_up⟩ :=
    exists_eventually_subregUpperRho_le hκ hc hlam hc_liminf hlam_liminf hlam_limsup
  obtain ⟨ν, ⟨hν0, hν1⟩, K_up, hK_up⟩ :=
    eventually_ratio_le_of_tendsto_zero hη hε hηε_lim hr₂_nn hr₂_lt hev_up
  let K₀ : ℕ := max K₁ (max K_opt K_up)
  have hK₀_ball : ∀ k ≥ K₀, J k ∈ Metric.closedBall xBar δ := fun k hk ↦
    (hK₁ k ((le_max_left _ _).trans hk)).1
  have hK₀_ηε : ∀ k ≥ K₀, η k * ε k < 1 := fun k hk ↦
    (hK_opt k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))).1
  have hstep_opt : ∀ k ≥ K₀, ‖x (k + 1) - p k‖ ≤ μ₁ * ‖x k - p k‖ := fun k hk ↦
    ((hpart1_step (hK₀_ball k hk) (hK₀_ηε k hk)).2.2).trans (mul_le_mul_of_nonneg_right
      (hK_opt k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))).2 (norm_nonneg _))
  have hdist_step : ∀ k ≥ K₀, Metric.infDist (x (k + 1)) (MonotoneOperator.zeroSet A) ≤
      ν * Metric.infDist (x k) (MonotoneOperator.zeroSet A) := fun k hk ↦ by
    have hpx_mem := hA.nearestPointProj_zeroSet_mem hzer (x k)
    have hinf_le : Metric.infDist (x (k + 1)) (MonotoneOperator.zeroSet A) ≤
        ‖x (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x k)‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpx_mem
    have hsub_up : ‖x (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x k)‖ ≤
        (subregUpperRho (lam k) κ (c k) + η k * ε k) / (1 - η k * ε k) *
          ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x k)‖ := by
      simpa [x, gppaIter_succ] using
        norm_inexactRelaxedResolvent_sub_nearestPointProj_le_subregUpperRho hA hsub (hc k)
          ⟨(hlam k).1.le, (hlam k).2.le⟩ (hη k) (hε k) (hK₀_ηε k hk) (hK₀_ball k hk) (he_rel k)
    calc Metric.infDist (x (k + 1)) (MonotoneOperator.zeroSet A)
        ≤ (subregUpperRho (lam k) κ (c k) + η k * ε k) / (1 - η k * ε k) *
            ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x k)‖ :=
          hinf_le.trans hsub_up
      _ ≤ ν * ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet A) (x k)‖ :=
          mul_le_mul_of_nonneg_right
            (hK_up k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))).2 (norm_nonneg _)
      _ = ν * Metric.infDist (x k) (MonotoneOperator.zeroSet A) := by
          rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer (x k)]
  by_cases hex_zero : ∃ K ≥ K₀, x K = p K
  · obtain ⟨K, hK_ge, hK_eq⟩ := hex_zero
    have hxK_mem : x K ∈ MonotoneOperator.zeroSet A :=
      hK_eq ▸ hA.nearestPointProj_zeroSet_mem hzer (J K)
    have hx_const : ∀ k ≥ K, x k = x K := gppaIter_eq_const_of_mem_zeroSet hA hc hη he_rel
      (fun k hk ↦ hK₀_ηε k (hK_ge.trans hk)) hxK_mem
    refine ⟨μ₁, ⟨hμ₁0, hμ₁1⟩, K, fun k hk ↦ ?_⟩
    have hxk_mem : x k ∈ MonotoneOperator.zeroSet A := (hx_const k hk).symm ▸ hxK_mem
    have hpk_eq : p k = x k := by
      dsimp only [p, J]; rw [(hA.isFixedPt_resolvent_iff (hc k)).mpr hxk_mem]
      exact Metric.nearestPointProj_of_mem hxk_mem
    have hxk1_eq : x (k + 1) = x k :=
      (hx_const (k + 1) (Nat.le_succ_of_le hk)).trans (hx_const k hk).symm
    change ‖x (k + 1) - p k‖ ≤ μ₁ * ‖x k - p k‖ ∧
      μ₁ * ‖x k - p k‖ ≤ μ₁ ^ (k - K + 1) * ‖x K - p K‖
    simp [hxk1_eq, hpk_eq, hK_eq]
  · push Not at hex_zero
    have ha_pos : ∀ k ≥ K₀, 0 < ‖x k - p k‖ := fun k hk ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hex_zero k hk))
    have hdist_geom := tail_geom_of_step
      (a := fun i ↦ Metric.infDist (x i) (MonotoneOperator.zeroSet A)) hν0 hdist_step
    have ha_bound : ∀ k ≥ K₀, ‖x k - p k‖ ≤
        (Real.sqrt 2 * Metric.infDist (x K₀) (MonotoneOperator.zeroSet A)) * ν ^ (k - K₀) :=
      fun k hk ↦ (norm_sub_nearestPointProj_resolvent_le_sqrt_two_mul hA hzer (hc k) (x k)).trans
        ((mul_le_mul_of_nonneg_left (hdist_geom k hk) (Real.sqrt_nonneg _)).trans_eq (by ring))
    let μ : ℝ := (max μ₁ ν + 1) / 2
    have hmax_lt : max μ₁ ν < 1 := max_lt hμ₁1 hν1
    have hμ₁μ : μ₁ < μ := by dsimp [μ]; linarith [le_max_left μ₁ ν]
    have hνμ : ν < μ := by dsimp [μ]; linarith [le_max_right μ₁ ν]
    have hμ0 : 0 ≤ μ := hμ₁0.trans hμ₁μ.le
    obtain ⟨K, hK_ge, hK_geom⟩ := exists_geom_index_from_rlinear_bound ha_pos hν0 ha_bound hνμ
    refine ⟨μ, ⟨hμ0, by dsimp [μ]; linarith⟩, K, fun k hk ↦ ⟨(hstep_opt k (hK_ge.trans hk)).trans
      (mul_le_mul_of_nonneg_right hμ₁μ.le (norm_nonneg _)), ?_⟩⟩
    calc μ * ‖x k - p k‖ ≤ μ * (μ ^ (k - K) * ‖x K - p K‖) :=
            mul_le_mul_of_nonneg_left (hK_geom k hk) hμ0
      _ = μ ^ (k - K + 1) * ‖x K - p K‖ := by rw [pow_succ']; ring

/-- Singleton-zero-set specialization of `gppa_qLinear_of_metricSub`: if
$\mathrm{zer}\, A = \{\bar{x}\}$, then eventually $\|x_{k+1} - \bar{x}\| \le
\frac{\rho_k + \eta_k \varepsilon_k}{1 - \eta_k \varepsilon_k} \|x_k - \bar{x}\|$, and there
exist $\mu \in [0, 1)$ and $K \in \mathbb{N}$ such that for all $k \ge K$,
$\|x_{k+1} - \bar{x}\| \le \mu \|x_k - \bar{x}\| \le \mu^{k - K + 1} \|x_K - \bar{x}\|$. -/
theorem gppa_qLinear_of_metricSub_singleton {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hsingle : MonotoneOperator.zeroSet A = {xBar})
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (hε : ∀ k, 0 ≤ ε k) (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hJ_lim : Tendsto (fun k ↦
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)) atTop (𝓝 xBar))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      optimalRho (lam k) (κ / c k) ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
      ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤
        (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - xBar‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤ μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K - xBar‖ := by
  have hproj : ∀ y : H, Metric.nearestPointProj (MonotoneOperator.zeroSet A) y = xBar := fun y ↦ by
    rw [hsingle]
    exact Set.mem_singleton_iff.mp (nearestPointProj_mem_of_isClosed_convex
      (Set.singleton_nonempty xBar) isClosed_singleton (convex_singleton xBar) y)
  simpa only [hproj] using gppa_qLinear_of_metricSub hA hsub hc hlam hη hε hηε_lim he_rel hJ_lim
    hc_liminf hlam_liminf hlam_limsup

/-- $Q$-linear convergence of `gppaIter` to the unique zero $\bar{x}$ under metric subregularity
when $J_{c_k A} x_k \to \bar{x}$ and $x_k \neq \bar{x}$ for every $k \in \mathbb{N}$. -/
theorem gppa_convergesQLinearlyTo_of_metricSub_singleton {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hsingle : MonotoneOperator.zeroSet A = {xBar})
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (hε : ∀ k, 0 ≤ ε k) (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hJ_lim : Tendsto (fun k ↦
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)) atTop (𝓝 xBar))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2)
    (hne : ∀ k, gppaIter A c lam η e x₀ k ≠ xBar) :
    ConvergesQLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_metricSub_singleton hA hsub hsingle hc hlam hη hε
    hηε_lim he_rel hJ_lim hc_liminf hlam_liminf hlam_limsup
  exact convergesQLinearlyTo_iff_exists_eventually_le.mpr ⟨hne, μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Unconditional $R$-linear convergence of `gppaIter` to the unique zero $\bar{x}$ under metric
subregularity when $J_{c_k A} x_k \to \bar{x}$. -/
theorem gppa_convergesRLinearlyTo_of_metricSub_singleton {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hsingle : MonotoneOperator.zeroSet A = {xBar})
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (hε : ∀ k, 0 ≤ ε k) (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hJ_lim : Tendsto (fun k ↦
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)) atTop (𝓝 xBar))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_metricSub_singleton hA hsub hsingle hc hlam hη hε
    hηε_lim he_rel hJ_lim hc_liminf hlam_liminf hlam_limsup
  exact convergesRLinearlyTo_of_eventually_step_le ⟨μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Repaired local Q-linear and geometric contraction under metric subregularity without singleton
zeros when `gppaIter` converges to the subregularity reference point $\bar{x}$. -/
theorem gppa_finiteDimensional_qLinear_of_metricSub_at_point
    {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (hε : ∀ k, 0 ≤ ε k) (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hx_lim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
        (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K -
            Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c K) (gppaIter A c lam η e x₀ K))‖ := by
  have hJ_lim := tendsto_resolvent_of_tendsto_mem_zeroSet hA hsub.mem_zeroSet hc hx_lim
  obtain ⟨⟨K₁, hK₁⟩, hgeom⟩ := gppa_qLinear_of_metricSub hA hsub hc hlam hη hε hηε_lim he_rel
    hJ_lim hc_liminf hlam_liminf hlam_limsup
  exact ⟨⟨K₁, fun k hk ↦ (hK₁ k hk).2.2⟩, hgeom⟩

end HilbertMetricSub

/-- When $\lambda_k \equiv 1$, the optimal contraction factor in `gppa_qLinear_of_metricSub`
simplifies to $\rho_k = (1 + c_k^2 / \kappa^2)^{-1/2}$. -/
theorem gppa_qLinear_of_metricSub_lambda_one {κ : ℝ} (hκ : 0 < κ) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (k : ℕ) :
    optimalRho 1 (κ / c k) = 1 / Real.sqrt (1 + c k ^ 2 / κ ^ 2) := by
  rw [optimalRho_eq_sqrt, optimalRhoSq_def]
  have hle : (1 - (1 : ℝ) / (κ / c k + 1)) ^ 2 ≤
      1 - 1 * (2 - 1) * (1 / (1 + (κ / c k) ^ 2)) := by
    have ht_pos : 0 < κ / c k := div_pos hκ (hc k)
    have hid := one_sub_div_add_one_sq_sub_eq (by linarith : κ / c k ≠ -1) 1
    have hfac : 0 ≤ 2 * (κ / c k) * 1 / ((1 + (κ / c k) ^ 2) * (κ / c k + 1) ^ 2) := by positivity
    nlinarith
  rw [max_eq_right hle]
  have hrad : 1 - 1 * (2 - 1) * (1 / (1 + (κ / c k) ^ 2)) = 1 / (1 + c k ^ 2 / κ ^ 2) := by
    field_simp [hκ.ne', (hc k).ne']; ring
  rw [hrad, Real.sqrt_div zero_le_one, Real.sqrt_one]

section FiniteDimensionalMetricSub

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite-dimensional Q-linear and geometric contraction under metric subregularity when
$\mathrm{zer}\, A = \{\bar{x}\}$: $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$ forces
$x_k \to \bar{x}$ and $J_{c_k A} x_k \to \bar{x}$, yielding the full local contraction bounds. -/
theorem gppa_finiteDimensional_qLinear_of_metricSub_singleton
    {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hsingle : MonotoneOperator.zeroSet A = {xBar}) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤
        (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - xBar‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤ μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K - xBar‖ := by
  have hc_inf : 0 < ⨅ k, c k := (ereal_pos_liminf_iff_pos_iInf_of_pos hc).mp hc_liminf
  obtain ⟨xStar, hxStar, hx_lim⟩ := exists_mem_zeroSet_and_tendsto_of_finiteDimensional x₀ hA
    hsub.zeroSet_nonempty hc (fun k ↦ ⟨(hlam k).1.le, (hlam k).2.le⟩) hη he_sum hc_inf
    hlam_liminf hlam_limsup
  have hxEq : xStar = xBar := Set.mem_singleton_iff.mp (hsingle ▸ hxStar)
  subst hxEq
  have hJ_lim := tendsto_resolvent_of_tendsto_mem_zeroSet hA hsub.mem_zeroSet hc hx_lim
  obtain ⟨⟨K₁, hK₁⟩, hgeom⟩ := gppa_qLinear_of_metricSub_singleton hA hsub hsingle hc hlam hη hε
    hηε_lim he_rel hJ_lim hc_liminf hlam_liminf hlam_limsup
  exact ⟨⟨K₁, fun k hk ↦ (hK₁ k hk).2.2⟩, hgeom⟩

/-- Finite-dimensional $Q$-linear convergence of `gppaIter` to the unique zero $\bar{x}$ under
metric subregularity, summable step errors, and $x_k \neq \bar{x}$ for every $k \in \mathbb{N}$. -/
theorem gppa_finiteDimensional_convergesQLinearlyTo_of_metricSub_singleton
    {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hsingle : MonotoneOperator.zeroSet A = {xBar}) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2)
    (hne : ∀ k, gppaIter A c lam η e x₀ k ≠ xBar) :
    ConvergesQLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_finiteDimensional_qLinear_of_metricSub_singleton hA hsub
    hsingle hc hlam hη he_sum hε hηε_lim he_rel hc_liminf hlam_liminf hlam_limsup
  exact convergesQLinearlyTo_iff_exists_eventually_le.mpr ⟨hne, μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Unconditional finite-dimensional $R$-linear convergence of `gppaIter` to the unique zero
$\bar{x}$ under metric subregularity and summable step errors. -/
theorem gppa_finiteDimensional_convergesRLinearlyTo_of_metricSub_singleton
    {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hsingle : MonotoneOperator.zeroSet A = {xBar}) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_finiteDimensional_qLinear_of_metricSub_singleton hA hsub
    hsingle hc hlam hη he_sum hε hηε_lim he_rel hc_liminf hlam_liminf hlam_limsup
  exact convergesRLinearlyTo_of_eventually_step_le ⟨μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Repaired finite-dimensional Q-linear and geometric contraction without singleton zeros when $A$
is metrically subregular for $0$ at every point of its nonempty zero set $\mathrm{zer}\, A$. -/
theorem gppa_finiteDimensional_qLinear_of_forall_zeroSet_metricSub
    {A : H → Set H} {x₀ : H} {c lam η ε : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hsub_all : ∀ z ∈ MonotoneOperator.zeroSet A,
      VariationalAnalysis.IsMetricallySubregularAt A z 0)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    ∃ xStar ∈ MonotoneOperator.zeroSet A,
      Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xStar) ∧
      ∃ κ > (0 : ℝ),
        (∃ K₁ : ℕ, ∀ k ≥ K₁,
          optimalRho (lam k) (κ / c k) ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
          ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
            (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
              ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
                (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) ∧
        ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
          ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
            μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ∧
          μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
            μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K -
              Metric.nearestPointProj (MonotoneOperator.zeroSet A)
                (MonotoneOperator.resolvent A (c K) (gppaIter A c lam η e x₀ K))‖ := by
  have hc_inf : 0 < ⨅ k, c k := (ereal_pos_liminf_iff_pos_iInf_of_pos hc).mp hc_liminf
  obtain ⟨xStar, hxStar, hx_lim⟩ := exists_mem_zeroSet_and_tendsto_of_finiteDimensional x₀ hA hzer
    hc (fun k ↦ ⟨(hlam k).1.le, (hlam k).2.le⟩) hη he_sum hc_inf hlam_liminf hlam_limsup
  obtain ⟨κ, δ, hsub⟩ :=
    isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall.mp (hsub_all xStar hxStar)
  have hJ_lim := tendsto_resolvent_of_tendsto_mem_zeroSet hA hxStar hc hx_lim
  exact ⟨xStar, hxStar, hx_lim, κ, hsub.2.1,
    gppa_qLinear_of_metricSub hA hsub hc hlam hη hε hηε_lim he_rel hJ_lim hc_liminf hlam_liminf
      hlam_limsup⟩

end FiniteDimensionalMetricSub

/-- Counterexample on $\mathbb{R}$ showing that finite-dimensional $Q$-linear contraction of GPPA
under metric subregularity at $\bar{x} \in \mathrm{zer}\, A$ fails without
$\mathrm{zer}\, A = \{\bar{x}\}$ or convergence to $\bar{x}$: $A(x) = \{f(x)\}$ with $f(x) = x - 1$
($x \ge 1$), $0$ ($|x| \le 1$), $-(x + 1)^2$ ($x \le -1$) is maximally monotone on $\mathbb{R}$
and metrically subregular at $\bar{x} = 1$ with $\kappa = 1$, $\delta = 1/2$, yet exact PPA
($c_k \equiv 1$, $\lambda_k \equiv 1$, $e_k \equiv 0$, $\eta_k \equiv 0$) from $x_0 = -2$ satisfies
$x_k < -1$, $x_k \to -1$, and $\frac{\|x_{k+1} - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|}
{\|x_k - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|} \to 1$, violating both linear-contraction
conclusions. -/
theorem counterexample_prop_JckAMetricSub_non_singleton :
    ∃ (A : ℝ → Set ℝ) (xBar x₀ : ℝ) (κ δ : ℝ) (c lam η ε : ℕ → ℝ) (e : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧ IsSubregularAtZeroOnBall A xBar κ δ ∧
      (∀ k, 0 < c k) ∧ (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) ∧ (∀ k, 0 ≤ η k) ∧
      Summable (fun k ↦ η k * ‖e k‖) ∧ (∀ k, 0 ≤ ε k) ∧
      Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0) ∧
      (∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop) ∧
      (Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) ∧
      ¬ (∃ K₁ : ℕ, ∀ k ≥ K₁,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
            ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) ∧
      ¬ (∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) := by
  let f : ℝ → ℝ := fun x ↦ if 1 ≤ x then x - 1 else if x ≤ -1 then -((x + 1) ^ 2) else 0
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x : ℝ ↦ if x ≤ -1 then -((x + 1) ^ 2) else 0) := by
      refine Continuous.if (fun x hx ↦ ?_)
        (continuous_neg.comp ((continuous_id.add continuous_const).pow 2)) continuous_const
      change x ∈ frontier (Set.Iic (-1 : ℝ)) at hx; rw [frontier_Iic] at hx; rw [hx]; norm_num
    refine Continuous.if (fun x hx ↦ ?_) (continuous_id.sub continuous_const) h1
    change x ∈ frontier (Set.Ici (1 : ℝ)) at hx
    rw [frontier_Ici] at hx; rw [hx]; simp [show ¬ ((1 : ℝ) ≤ -1) by norm_num]
  have hf_mono : Monotone f := by
    intro x y hxy; dsimp only [f]; split_ifs with hx1 hx2 hy1 hy2 <;> nlinarith
  have hA := isMaximalMonotone_ofFun_real hf_cont hf_mono
  have hzer : MonotoneOperator.zeroSet (MonotoneOperator.ofFun f) = Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [MonotoneOperator.zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_Icc, f]
    split_ifs with hx1 hx2
    · exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2]⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hx : x = -1 := by linarith [sq_eq_zero_iff.mp (by linarith : (x + 1) ^ 2 = 0)]
        exact ⟨hx.ge, by linarith⟩
      · rw [le_antisymm hx2 h.1]; norm_num
    · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ rfl⟩
  have hsub : IsSubregularAtZeroOnBall (MonotoneOperator.ofFun f) (1 : ℝ) 1 (1 / 2) := by
    refine ⟨by simp [f], zero_lt_one, by norm_num, fun x hx _ ↦ ?_⟩
    rw [hzer, MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left]
    rw [Real.closedBall_eq_Icc] at hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx1⟩
      rw [Metric.infDist_zero_of_mem hmem]; positivity
    · have hfx : f x = x - 1 := by dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
      have hdist_le : Metric.infDist x (Set.Icc (-1 : ℝ) 1) ≤ dist x 1 :=
        Metric.infDist_le_dist_of_mem ⟨by norm_num, le_rfl⟩
      rw [dist_eq_norm, Real.norm_of_nonneg (sub_pos.mpr hx1).le] at hdist_le
      rw [hfx, Real.norm_of_nonneg (sub_pos.mpr hx1).le]; linarith
  let c : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → ℝ := fun _ ↦ 1
  let η : ℕ → ℝ := fun _ ↦ 0
  let ε : ℕ → ℝ := fun _ ↦ 0
  let e : ℕ → ℝ := fun _ ↦ 0
  let x := gppaIter (MonotoneOperator.ofFun f) c lam η e (-2)
  have hstep_eq : ∀ k, x (k + 1) + f (x (k + 1)) = x k := fun k ↦ by
    have hsucc : x (k + 1) = MonotoneOperator.resolvent (MonotoneOperator.ofFun f) 1 (x k) := by
      simp [x, gppaIter_succ, c, lam, η, e]
    have hmem := hA.sub_resolvent_mem zero_lt_one (x k)
    rw [← hsucc, MonotoneOperator.mem_ofFun_iff, inv_one, one_smul] at hmem; linarith
  have hx_lt : ∀ k, x k < -1 := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      by_contra hge; push Not at hge
      have hf_nn : 0 ≤ f (x (k + 1)) := by
        dsimp [f]; split_ifs with h1 h2
        · linarith
        · rw [le_antisymm h2 hge]; norm_num
        · exact le_rfl
      linarith [hstep_eq k]
  let t : ℕ → ℝ := fun k ↦ -1 - x k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; linarith [hx_lt k]
  have ht_rec : ∀ k, t (k + 1) + t (k + 1) ^ 2 = t k := fun k ↦ by
    have hlt := hx_lt (k + 1)
    have hfx : f (x (k + 1)) = -((x (k + 1) + 1) ^ 2) := by
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : (1 : ℝ) ≤ x (k + 1)) (by linarith),
        ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    dsimp [t]; linarith [hstep_eq k]
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hmono : Antitone t := antitone_nat_of_succ_le fun k ↦ by
      nlinarith [ht_rec k, sq_pos_of_pos (ht_pos (k + 1))]
    have hlim := tendsto_atTop_ciInf hmono ⟨0, by rintro _ ⟨k, rfl⟩; exact (ht_pos k).le⟩
    set L := ⨅ k, t k
    have hL_nn : 0 ≤ L := le_ciInf fun k ↦ (ht_pos k).le
    have hL_succ : Tendsto (fun k ↦ t (k + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have hL_eq : L + L ^ 2 = L :=
      tendsto_nhds_unique ((hL_succ.add (hL_succ.pow 2)).congr fun k ↦ ht_rec k) hlim
    rwa [show L = 0 by nlinarith] at hlim
  have hratio_lim : Tendsto (fun k ↦ t (k + 1) / t k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ 1 / (1 + t (k + 1))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (ht_lim.comp (tendsto_add_atTop_nat 1)))
        (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr fun k ↦ ?_
    field_simp [show 1 + t (k + 1) ≠ 0 by linarith [ht_pos (k + 1)], (ht_pos k).ne']
    linarith [ht_rec k]
  have hproj_eq : ∀ k, Metric.nearestPointProj (MonotoneOperator.zeroSet (MonotoneOperator.ofFun f))
      (MonotoneOperator.resolvent (MonotoneOperator.ofFun f) (c k) (x k)) = -1 := fun k ↦ by
    have hsucc : MonotoneOperator.resolvent (MonotoneOperator.ofFun f) (c k) (x k) = x (k + 1) := by
      simp [x, gppaIter_succ, c, lam, η, e]
    rw [hsucc, hzer]
    refine (Metric.eq_nearestPointProj_of_mem_unpSet ?_ ?_).symm
    · rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, by norm_num⟩ isClosed_Icc
        (convex_Icc (-1) 1)]; trivial
    · rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_Icc (-1) 1)]
      refine ⟨⟨le_rfl, by norm_num⟩, fun q hq ↦ ?_⟩
      change ⟪x (k + 1) - -1, q - -1⟫_ℝ ≤ 0
      rw [RCLike.inner_apply, conj_trivial]; nlinarith [hq.1, hx_lt (k + 1)]
  have hnorm_eq : ∀ k, ‖x k - (-1 : ℝ)‖ = t k := fun k ↦ by
    rw [Real.norm_of_nonpos (by linarith [hx_lt k])]; dsimp [t]; ring
  have hno_mu : ∀ μ < (1 : ℝ), ¬ ∃ K₁ : ℕ, ∀ k ≥ K₁,
      ‖x (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet (MonotoneOperator.ofFun f))
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun f) (c k) (x k))‖ ≤
        μ * ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet (MonotoneOperator.ofFun f))
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun f) (c k) (x k))‖ := by
    intro μ hμ1 ⟨K₁, hK₁⟩
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_order.mp hratio_lim).1 μ hμ1)
    let k := max K₁ K₂
    have hstep := hK₁ k (le_max_left _ _)
    rw [hproj_eq k, hnorm_eq (k + 1), hnorm_eq k] at hstep
    linarith [(lt_div_iff₀ (ht_pos k)).mp (hK₂ k (le_max_right _ _))]
  refine ⟨MonotoneOperator.ofFun f, 1, -2, 1, 1 / 2, c, lam, η, ε, e,
    hA, hsub, fun _ ↦ zero_lt_one, fun _ ↦ ⟨zero_lt_one, by norm_num⟩, fun _ ↦ le_rfl,
    by simp [η], fun _ ↦ le_rfl, by simp [η], fun _ ↦ by simp [e, ε],
    by change (0 : EReal) < Filter.liminf (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop
       rw [Filter.liminf_const]; exact EReal.coe_pos.mpr zero_lt_one,
    by change (0 : EReal) < Filter.liminf (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop
       rw [Filter.liminf_const]; exact EReal.coe_pos.mpr zero_lt_one,
    by change Filter.limsup (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop < 2
       rw [Filter.limsup_const]; exact EReal.coe_lt_coe_iff.mpr (by norm_num), ?_, ?_⟩
  · rintro ⟨K₁, hK₁⟩
    have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
      (by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two)
    refine hno_mu (1 / Real.sqrt 2) hlt ⟨K₁, fun k hk ↦ ?_⟩
    have hρ := gppa_qLinear_of_metricSub_lambda_one zero_lt_one (fun _ ↦ zero_lt_one) k
    have hρ' : optimalRho (lam k) (1 / c k) = 1 / Real.sqrt 2 := by
      simpa [lam, c, show (1 : ℝ) + 1 = 2 by norm_num] using hρ
    have hstep := hK₁ k hk; rw [hρ'] at hstep
    simpa only [x, η, ε, mul_zero, add_zero, sub_zero, div_one] using hstep
  · rintro ⟨μ, ⟨_, hμ1⟩, K₁, hK₁⟩; exact hno_mu μ hμ1 ⟨K₁, hK₁⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` ($\mathbb{R}^1$) showing that finite-dimensional
$Q$-linear contraction of GPPA under metric subregularity at $\bar{x} \in \mathrm{zer}\, A$ fails
without $\mathrm{zer}\, A = \{\bar{x}\}$ or convergence to $\bar{x}$. -/
theorem counterexample_prop_JckAMetricSub_euclidean :
    ∃ (A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (xBar x₀ : EuclideanSpace ℝ (Fin 1)) (κ δ : ℝ) (c lam η ε : ℕ → ℝ)
      (e : ℕ → EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsMaximalMonotone A ∧ IsSubregularAtZeroOnBall A xBar κ δ ∧
      (∀ k, 0 < c k) ∧ (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) ∧ (∀ k, 0 ≤ η k) ∧
      Summable (fun k ↦ η k * ‖e k‖) ∧ (∀ k, 0 ≤ ε k) ∧
      Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0) ∧
      (∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop) ∧
      (Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) ∧
      ¬ (∃ K₁ : ℕ, ∀ k ≥ K₁,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          (optimalRho (lam k) (κ / c k) + η k * ε k) / (1 - η k * ε k) *
            ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
              (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) ∧
      ¬ (∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ ≤
          μ * ‖gppaIter A c lam η e x₀ k - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
            (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖) := by
  let φ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      invFun := fun x ↦ x.ofLp 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]
      norm_map' := fun r ↦ by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl }
  have hinfDist : ∀ (y : ℝ) (S : Set ℝ), Metric.infDist (φ y) (φ '' S) = Metric.infDist y S := by
    intro y S; simp only [Metric.infDist, Metric.infEDist, iInf_image, φ.isometry.edist_eq]
  obtain ⟨A, xBar, x₀, κ, δ, c, lam, η, ε, e, hA, hsub, hc, hlam, hη, he_sum, hε, hηε_lim, he_rel,
    hc_liminf, hlam_liminf, hlam_limsup, hnot1, hnot2⟩ :=
    counterexample_prop_JckAMetricSub_non_singleton
  let A' : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun x ↦ φ '' A (φ.symm x)
  have hA' : MonotoneOperator.IsMaximalMonotone A' := by
    refine MonotoneOperator.isMaximalMonotone_iff_surjective_id_add.mpr ⟨?_, fun z' ↦ ?_⟩
    · rintro x' y' u' v' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [show x' - y' = φ (φ.symm x' - φ.symm y') by simp, ← map_sub φ u v, φ.inner_map_map]
      exact hA.isSetMonotone hu hv
    · obtain ⟨x, hx⟩ :=
        (MonotoneOperator.isMaximalMonotone_iff_surjective_id_add.mp hA).2 (φ.symm z')
      refine ⟨φ x, ?_⟩
      change z' - φ x ∈ φ '' A (φ.symm (φ x))
      rw [φ.symm_apply_apply, show z' - φ x = φ (φ.symm z' - x) by simp]
      exact ⟨_, hx, rfl⟩
  have hzer' : MonotoneOperator.zeroSet A' = φ '' MonotoneOperator.zeroSet A := by
    ext x'; simp only [MonotoneOperator.mem_zeroSet_iff, A', Set.mem_image]
    refine ⟨fun ⟨u, hu, hu0⟩ ↦ ⟨φ.symm x', ?_, φ.apply_symm_apply x'⟩, ?_⟩
    · rwa [show u = 0 from φ.injective (hu0.trans (map_zero φ).symm)] at hu
    · rintro ⟨x, hx, rfl⟩; exact ⟨0, by rwa [φ.symm_apply_apply], map_zero φ⟩
  have hsub' : IsSubregularAtZeroOnBall A' (φ xBar) κ δ := by
    refine ⟨?_, hsub.2.1, hsub.2.2.1, fun x' hx' ⟨_, u, hu, rfl⟩ ↦ ?_⟩
    · change 0 ∈ φ '' A (φ.symm (φ xBar))
      rw [φ.symm_apply_apply]; exact ⟨0, hsub.1, map_zero φ⟩
    · have hx_ball : φ.symm x' ∈ Metric.closedBall xBar δ := by
        rwa [Metric.mem_closedBall, ← φ.isometry.dist_eq, φ.apply_symm_apply]
      have hle := hsub.2.2.2 (φ.symm x') hx_ball ⟨u, hu⟩
      rw [hzer', show x' = φ (φ.symm x') from (φ.apply_symm_apply x').symm,
        hinfDist (φ.symm x') (MonotoneOperator.zeroSet A)]
      change Metric.infDist (φ.symm x') (MonotoneOperator.zeroSet A) ≤
        κ * Metric.infDist (φ 0) (φ '' A (φ.symm (φ (φ.symm x'))))
      rwa [φ.symm_apply_apply, hinfDist 0 (A (φ.symm x'))]
  have hres' : ∀ {γ : ℝ}, 0 < γ → ∀ y : ℝ,
      MonotoneOperator.resolvent A' γ (φ y) = φ (MonotoneOperator.resolvent A γ y) := by
    intro γ hγ y; refine ((hA'.eq_resolvent_iff_mem hγ).mpr ?_).symm
    change γ⁻¹ • (φ y - φ (MonotoneOperator.resolvent A γ y)) ∈
      φ '' A (φ.symm (φ (MonotoneOperator.resolvent A γ y)))
    rw [φ.symm_apply_apply, ← map_sub φ, ← map_smul φ]; exact ⟨_, hA.sub_resolvent_mem hγ y, rfl⟩
  let e' : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ φ (e k)
  have hiter' : ∀ k, gppaIter A' c lam η e' (φ x₀) k = φ (gppaIter A c lam η e x₀ k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [gppaIter_succ_eq, gppaIter_succ_eq, ih, hres' (hc k)]
      simp only [e', map_add, map_smul]
  have hproj' : ∀ y : ℝ, Metric.nearestPointProj (MonotoneOperator.zeroSet A') (φ y) =
      φ (Metric.nearestPointProj (MonotoneOperator.zeroSet A) y) := fun y ↦ by
    have hconv' : Convex ℝ (MonotoneOperator.zeroSet A') := hA'.convex_zeroSet
    refine (Metric.eq_nearestPointProj_of_mem_unpSet ?_ ?_).symm
    · rw [Metric.unpSet_eq_univ_of_isClosed_convex hsub'.zeroSet_nonempty
        hA'.isClosed_zeroSet hconv']; trivial
    · rw [Metric.mem_metricProjSet_iff_inner_le_zero hconv']
      refine ⟨by rw [hzer']; exact ⟨_, hA.nearestPointProj_zeroSet_mem hsub.zeroSet_nonempty y,
        rfl⟩, fun q' hq' ↦ ?_⟩
      rw [hzer'] at hq'; obtain ⟨q, hq, rfl⟩ := hq'
      rw [← map_sub φ, ← map_sub φ, φ.inner_map_map]
      exact inner_sub_nearestPointProj_le_zero hsub.zeroSet_nonempty hA.isClosed_zeroSet
        hA.convex_zeroSet y hq
  have hnorm_step : ∀ m k,
      ‖gppaIter A' c lam η e' (φ x₀) m - Metric.nearestPointProj (MonotoneOperator.zeroSet A')
          (MonotoneOperator.resolvent A' (c k) (gppaIter A' c lam η e' (φ x₀) k))‖ =
      ‖gppaIter A c lam η e x₀ m - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))‖ := fun m k ↦ by
    rw [hiter' m, hiter' k, hres' (hc k), hproj', ← map_sub φ, φ.norm_map]
  refine ⟨A', φ xBar, φ x₀, κ, δ, c, lam, η, ε, e', hA', hsub', hc, hlam, hη,
    he_sum.congr (fun k ↦ by simp [e']), hε, hηε_lim,
    fun k ↦ by simpa only [e', hiter', ← map_sub φ, φ.norm_map] using he_rel k,
    hc_liminf, hlam_liminf, hlam_limsup, ?_, ?_⟩
  · rintro ⟨K₁, hK₁⟩
    exact hnot1 ⟨K₁, fun k hk ↦ by simpa only [hnorm_step] using hK₁ k hk⟩
  · rintro ⟨μ, hμ, K, hK⟩
    exact hnot2 ⟨μ, hμ, K, fun k hk ↦ by simpa only [hnorm_step] using hK k hk⟩

end MetricSubregularityQLinear

/-! ### Q-Linear Convergence of GPPA under Inverse Lipschitz Continuity at Zero -/

section InvLipschitzQLinear

section HilbertInvLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under Lipschitz continuity of $A^{-1}$ at $0$ with modulus $\alpha > 0$ around $\bar{x}$,
scaled residual convergence $\frac{1}{c_k}(x_k - J_{c_k A} x_k) \to 0$, relative step-error control
$\|e_k\| \le \varepsilon_k \|x_k - x_{k+1}\|$ with $\eta_k \varepsilon_k \to 0$,
$\lambda_k \in (0, 2)$, $\liminf_{k \to \infty} c_k > 0$, and
$0 < \liminf_{k \to \infty} \lambda_k \le \limsup_{k \to \infty} \lambda_k < 2$:
1. Eventually $\rho_k = \mathrm{optimalRho}(\lambda_k, \alpha / c_k) \in (0, 1)$,
   $\eta_k \varepsilon_k < 1$, and $\|x_{k+1} - \bar{x}\| \le
   \frac{\rho_k + \eta_k \varepsilon_k}{1 - \eta_k \varepsilon_k} \|x_k - \bar{x}\|$.
2. There exist $\mu \in [0, 1)$ and $K \in \mathbb{N}$ such that for all $k \ge K$,
   $\|x_{k+1} - \bar{x}\| \le \mu \|x_k - \bar{x}\| \le \mu^{k - K + 1} \|x_K - \bar{x}\|$. -/
theorem gppa_qLinear_of_invLipschitz_of_tendsto {A : H → Set H} {xBar x₀ : H} {α τ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hres_lim : Tendsto (fun k ↦ (1 / c k) • (gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))) atTop (𝓝 0))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      optimalRho (lam k) (α / c k) ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
      ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤
        (optimalRho (lam k) (α / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - xBar‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤ μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K - xBar‖ := by
  let x := gppaIter A c lam η e x₀
  let ρ := fun k ↦ optimalRho (lam k) (α / c k)
  have hev_ball : ∀ᶠ k : ℕ in atTop,
      (c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k)) ∈ Metric.closedBall (0 : H) τ :=
    (hres_lim.eventually (Metric.ball_mem_nhds (0 : H) hLip.2.2.1)).mono fun k hk ↦ by
      rw [one_div] at hk; exact Metric.ball_subset_closedBall hk
  have hev_half : ∀ᶠ k : ℕ in atTop, η k * ε k < 1 := (tendsto_order.mp hηε_lim).2 1 zero_lt_one
  have hpart1_step : ∀ {k : ℕ},
      (c k)⁻¹ • (x k - MonotoneOperator.resolvent A (c k) (x k)) ∈ Metric.closedBall (0 : H) τ →
      η k * ε k < 1 → ρ k ∈ Set.Ioo (0 : ℝ) 1 ∧ η k * ε k < 1 ∧
        ‖x (k + 1) - xBar‖ ≤ (ρ k + η k * ε k) / (1 - η k * ε k) * ‖x k - xBar‖ := by
    intro k hk_ball hk_ηε
    refine ⟨optimalRho_mem_Ioo (hlam k) (div_pos hα (hc k)), hk_ηε, ?_⟩
    simpa [x, ρ, gppaIter_succ] using
      norm_inexactRelaxedResolvent_sub_le_optimalRho_of_invLipschitz
        hA hLip hα (hc k) ⟨(hlam k).1.le, (hlam k).2.le⟩ (hη k) (hε k) hk_ηε hk_ball (he_rel k)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hev_ball.and hev_half)
  refine ⟨⟨K₁, fun k hk ↦ hpart1_step (hK₁ k hk).1 (hK₁ k hk).2⟩, ?_⟩
  obtain ⟨r₁, hr₁_lt, hr₁_nn, hev_ρ⟩ :=
    exists_eventually_optimalRho_le hα hc hlam hc_liminf hlam_liminf hlam_limsup
  obtain ⟨μ, ⟨hμ0, hμ1⟩, K_opt, hK_opt⟩ :=
    eventually_ratio_le_of_tendsto_zero hη hε hηε_lim hr₁_nn hr₁_lt hev_ρ
  let K : ℕ := max K₁ K_opt
  have hstep_all : ∀ j ≥ K, ‖x (j + 1) - xBar‖ ≤ μ * ‖x j - xBar‖ := fun j hj ↦ by
    have hj1 := hK₁ j ((le_max_left _ _).trans hj)
    exact ((hpart1_step hj1.1 hj1.2).2.2).trans
      (mul_le_mul_of_nonneg_right (hK_opt j ((le_max_right _ _).trans hj)).2 (norm_nonneg _))
  refine ⟨μ, ⟨hμ0, hμ1⟩, K, fun k hk ↦ ⟨hstep_all k hk, ?_⟩⟩
  have hgeom := tail_geom_of_step (a := fun j ↦ ‖x j - xBar‖) hμ0 hstep_all k hk
  calc μ * ‖x k - xBar‖ ≤ μ * (μ ^ (k - K) * ‖x K - xBar‖) := mul_le_mul_of_nonneg_left hgeom hμ0
    _ = μ ^ (k - K + 1) * ‖x K - xBar‖ := by rw [pow_succ']; ring

/-- $Q$-linear convergence of `gppaIter` to $\bar{x}$ under Lipschitz continuity of $A^{-1}$ at
$0$, scaled residual convergence $\frac{1}{c_k}(x_k - J_{c_k A} x_k) \to 0$, and
$x_k \neq \bar{x}$ for every $k \in \mathbb{N}$. -/
theorem gppa_convergesQLinearlyTo_of_invLipschitz_of_tendsto {A : H → Set H} {xBar x₀ : H}
    {α τ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hres_lim : Tendsto (fun k ↦ (1 / c k) • (gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))) atTop (𝓝 0))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2)
    (hne : ∀ k, gppaIter A c lam η e x₀ k ≠ xBar) :
    ConvergesQLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_invLipschitz_of_tendsto hA hLip hα hc hlam hη hε
    hηε_lim he_rel hres_lim hc_liminf hlam_liminf hlam_limsup
  exact convergesQLinearlyTo_iff_exists_eventually_le.mpr ⟨hne, μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Unconditional $R$-linear convergence of `gppaIter` to $\bar{x}$ under Lipschitz continuity of
$A^{-1}$ at $0$ and scaled residual convergence $\frac{1}{c_k}(x_k - J_{c_k A} x_k) \to 0$. -/
theorem gppa_convergesRLinearlyTo_of_invLipschitz_of_tendsto {A : H → Set H} {xBar x₀ : H}
    {α τ : ℝ} {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hres_lim : Tendsto (fun k ↦ (1 / c k) • (gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))) atTop (𝓝 0))
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_invLipschitz_of_tendsto hA hLip hα hc hlam hη hε
    hηε_lim he_rel hres_lim hc_liminf hlam_liminf hlam_limsup
  exact convergesRLinearlyTo_of_eventually_step_le ⟨μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Under Lipschitz continuity of $A^{-1}$ at $0$ with modulus $\alpha > 0$ around $\bar{x}$,
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, relative step-error control
$\|e_k\| \le \varepsilon_k \|x_k - x_{k+1}\|$ with $\eta_k \varepsilon_k \to 0$,
$\lambda_k \in (0, 2)$, $\liminf_{k \to \infty} c_k > 0$, and
$0 < \liminf_{k \to \infty} \lambda_k \le \limsup_{k \to \infty} \lambda_k < 2$:
1. Eventually $\|x_{k+1} - \bar{x}\| \le
   \frac{\rho_k + \eta_k \varepsilon_k}{1 - \eta_k \varepsilon_k} \|x_k - \bar{x}\|$ where
   $\rho_k = \mathrm{optimalRho}(\lambda_k, \alpha / c_k)$.
2. There exist $\mu \in [0, 1)$ and $K \in \mathbb{N}$ such that for all $k \ge K$,
   $\|x_{k+1} - \bar{x}\| \le \mu \|x_k - \bar{x}\| \le \mu^{k - K + 1} \|x_K - \bar{x}\|$. -/
theorem gppa_qLinear_of_invLipschitz {A : H → Set H} {xBar x₀ : H} {α τ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    (∃ K₁ : ℕ, ∀ k ≥ K₁,
      ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤
        (optimalRho (lam k) (α / c k) + η k * ε k) / (1 - η k * ε k) *
          ‖gppaIter A c lam η e x₀ k - xBar‖) ∧
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter A c lam η e x₀ (k + 1) - xBar‖ ≤ μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ∧
        μ * ‖gppaIter A c lam η e x₀ k - xBar‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter A c lam η e x₀ K - xBar‖ := by
  have hc_inf : 0 < ⨅ k, c k := (ereal_pos_liminf_iff_pos_iInf_of_pos hc).mp hc_liminf
  have hzer : (MonotoneOperator.zeroSet A).Nonempty := ⟨xBar, hLip.1.symm ▸ Set.mem_singleton xBar⟩
  have hres_lim := tendsto_inv_c_smul_sub_resolvent_of_liminf_limsup x₀ hA hzer hc
    (fun k ↦ ⟨(hlam k).1.le, (hlam k).2.le⟩) hη he_sum hlam_liminf hlam_limsup hc_inf
  obtain ⟨⟨K₁, hK₁⟩, hgeom⟩ := gppa_qLinear_of_invLipschitz_of_tendsto hA hLip hα hc hlam hη hε
    hηε_lim he_rel hres_lim hc_liminf hlam_liminf hlam_limsup
  exact ⟨⟨K₁, fun k hk ↦ (hK₁ k hk).2.2⟩, hgeom⟩

/-- $Q$-linear convergence of `gppaIter` to $\bar{x}$ under Lipschitz continuity of $A^{-1}$ at
$0$, summable step errors, and $x_k \neq \bar{x}$ for every $k \in \mathbb{N}$. -/
theorem gppa_convergesQLinearlyTo_of_invLipschitz {A : H → Set H} {xBar x₀ : H} {α τ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2)
    (hne : ∀ k, gppaIter A c lam η e x₀ k ≠ xBar) :
    ConvergesQLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_invLipschitz hA hLip hα hc hlam hη he_sum hε hηε_lim
    he_rel hc_liminf hlam_liminf hlam_limsup
  exact convergesQLinearlyTo_iff_exists_eventually_le.mpr ⟨hne, μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

/-- Unconditional $R$-linear convergence of `gppaIter` to $\bar{x}$ under Lipschitz continuity of
$A^{-1}$ at $0$ and summable step errors. -/
theorem gppa_convergesRLinearlyTo_of_invLipschitz {A : H → Set H} {xBar x₀ : H} {α τ : ℝ}
    {c lam η ε : ℕ → ℝ} {e : ℕ → H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hε : ∀ k, 0 ≤ ε k)
    (hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0))
    (he_rel : ∀ k, ‖e k‖ ≤ ε k * ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
    (hc_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨_, μ, hμ, K, hK⟩ := gppa_qLinear_of_invLipschitz hA hLip hα hc hlam hη he_sum hε hηε_lim
    he_rel hc_liminf hlam_liminf hlam_limsup
  exact convergesRLinearlyTo_of_eventually_step_le ⟨μ, hμ, K, fun k hk ↦ (hK k hk).1⟩

end HilbertInvLipschitz

/-- Equivalence between uniform strict bounds $0 < \inf_k \lambda_k \le \sup_k \lambda_k < 2$ (with
explicit boundedness guards) and pointwise membership $\lambda_k \in (0, 2)$ combined with
$0 < \liminf_{k \to \infty} \lambda_k$ and $\limsup_{k \to \infty} \lambda_k < 2$ in `EReal`. -/
theorem iInf_pos_and_iSup_lt_two_iff_mem_Ioo_and_liminf_limsup {lam : ℕ → ℝ} :
    (BddBelow (Set.range lam) ∧ BddAbove (Set.range lam) ∧
      0 < ⨅ k, lam k ∧ ⨆ k, lam k < 2) ↔
    (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) ∧
      (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop ∧
      Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2 := by
  constructor
  · rintro ⟨hbddB, hbddA, hinf, hsup⟩
    have hIoo : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2 := fun k ↦
      ⟨hinf.trans_le (ciInf_le hbddB k), (le_ciSup hbddA k).trans_lt hsup⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (lam k : EReal)) :=
      IsCoboundedUnder.of_frequently_ge
        (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
    refine ⟨hIoo, (ereal_pos_liminf_iff_pos_iInf_of_pos (fun k ↦ (hIoo k).1)).mpr hinf, ?_⟩
    exact (Filter.limsup_le_of_le hcobdd (Eventually.of_forall fun k ↦
      EReal.coe_le_coe_iff.mpr (le_ciSup hbddA k))).trans_lt (EReal.coe_lt_coe_iff.mpr hsup)
  · rintro ⟨hIoo, hliminf, hlimsup⟩
    obtain ⟨_, l₁, _, _, hl₁_lt, hev⟩ :=
      exists_eventually_Icc_of_ereal_liminf_limsup hIoo hliminf hlimsup
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    let s : Finset ℕ := Finset.range (K + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    have hM_lt : max (s.sup' hs lam) l₁ < 2 :=
      max_lt ((Finset.sup'_lt_iff hs).mpr fun i _ ↦ (hIoo i).2) hl₁_lt
    refine ⟨⟨0, by rintro _ ⟨k, rfl⟩; exact (hIoo k).1.le⟩,
      ⟨2, by rintro _ ⟨k, rfl⟩; exact (hIoo k).2.le⟩,
      (ereal_pos_liminf_iff_pos_iInf_of_pos (fun k ↦ (hIoo k).1)).mp hliminf,
      (ciSup_le fun k ↦ ?_).trans_lt hM_lt⟩
    rcases lt_or_ge k (K + 1) with hk | hk
    · exact (Finset.le_sup' lam (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
    · exact (hK k (by omega)).2.trans (le_max_right _ _)

/-- Rate comparison with Tao–Yuan's factor for $\lambda \in (0, 2)$, $\alpha > 0$, and $c_k > 0$:
`optimalRho lam (α / c_k) ≤ sqrt (max (1 - lam/(1+(α/c_k)^2)) (1 - lam(2-lam)/(1+(α/c_k)^2)))`. -/
theorem invLipschitz_optimalRho_le_taoYuan_zeta {lam α ck : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) (hα : 0 < α) (hck : 0 < ck) :
    optimalRho lam (α / ck) ≤ Real.sqrt (max (1 - lam * (1 / (1 + (α / ck) ^ 2)))
      (1 - lam * (2 - lam) * (1 / (1 + (α / ck) ^ 2)))) := by
  rw [optimalRho_eq_sqrt]
  exact Real.sqrt_le_sqrt (optimalRhoSq_le_max_linear_quad ⟨hlam.1.le, hlam.2.le⟩ (div_pos hα hck))

/-- Specialization of `optimalRho` under $\lambda_k \equiv 1$ in the inverse-Lipschitz setting:
$\rho_k = \alpha / (\alpha^2 + c_k^2)^{1/2}$. -/
theorem gppa_qLinear_of_invLipschitz_lambda_one {α : ℝ} (hα : 0 < α) {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (k : ℕ) :
    optimalRho 1 (α / c k) = α / Real.sqrt (α ^ 2 + c k ^ 2) := by
  rw [gppa_qLinear_of_metricSub_lambda_one hα hc k]
  have h1 : 1 + c k ^ 2 / α ^ 2 = (α ^ 2 + c k ^ 2) / α ^ 2 := by field_simp [pow_ne_zero 2 hα.ne']
  rw [h1, Real.sqrt_div (by positivity : 0 ≤ α ^ 2 + c k ^ 2), Real.sqrt_sq hα.le, one_div, inv_div]

end InvLipschitzQLinear

/-! ### R-Linear Convergence without Singleton Zeros via Non-Stationary KM Theory -/

section NonSingletonRLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Step-wise dissipation ratio
$\beta_k = \frac{\lambda_k (2 - \lambda_k)}{(1 + \kappa / c_k)^2}$ for GPPA viewed as an
inexact non-stationary Krasnosel'skiĭ–Mann iteration of $(1/2)$-averaged resolvents. -/
noncomputable def gppaKmBeta (κ : ℝ) (c lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  lam k * (2 - lam k) / (1 + κ / c k) ^ 2

/-- Definitional unfolding of `gppaKmBeta`. -/
theorem gppaKmBeta_def (κ : ℝ) (c lam : ℕ → ℝ) (k : ℕ) :
    gppaKmBeta κ c lam k = lam k * (2 - lam k) / (1 + κ / c k) ^ 2 := rfl

/-- Step-wise contraction factor $\rho_k = 1 - \beta_k$ for GPPA via non-stationary KM theory. -/
noncomputable def gppaKmRho (κ : ℝ) (c lam : ℕ → ℝ) (k : ℕ) : ℝ := 1 - gppaKmBeta κ c lam k

/-- Definitional unfolding of `gppaKmRho`. -/
theorem gppaKmRho_def (κ : ℝ) (c lam : ℕ → ℝ) (k : ℕ) :
    gppaKmRho κ c lam k = 1 - gppaKmBeta κ c lam k := rfl

private lemma gppaKmBeta_eq_kmBeta (κ : ℝ) (c lam : ℕ → ℝ) (k : ℕ) :
    gppaKmBeta κ c lam k = kmBeta (fun _ ↦ 1 / 2) lam (fun i ↦ 1 + κ / c i) k := by
  rw [gppaKmBeta_def, kmBeta_def, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]

private lemma gppaKmRho_eq_kmPiecewiseRho {κ : ℝ} (hκ : 0 < κ) {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (lam : ℕ → ℝ) (k : ℕ) :
    gppaKmRho κ c lam k = kmPiecewiseRho (fun _ ↦ 1 / 2) lam (fun i ↦ 1 + κ / c i) k := by
  have h1 : 1 < 1 + κ / c k := lt_add_of_pos_right 1 (div_pos hκ (hc k))
  have hβ_lt : kmBeta (fun _ ↦ 1 / 2) lam (fun i ↦ 1 + κ / c i) k < 1 := by
    rw [kmBeta_def, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    exact (div_lt_one (by nlinarith)).mpr (by nlinarith [sq_nonneg (1 - lam k)])
  rw [kmPiecewiseRho_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβ_lt.le h), gppaKmRho_def,
    gppaKmBeta_eq_kmBeta]

/-- Under metric subregularity of $A$ at $\bar{x} \in \mathrm{zer}\, A$ on $B[\bar{x}; \delta]$,
$c := \inf_{k \in \mathbb{N}} c_k > 0$, summable step errors, and $x_0 \in B[\bar{x}; \tau]$ with
$\tau \le \delta - \sum_{k=0}^\infty \eta_k \|e_k\|$:
1. For all $k \in \mathbb{N}$, $\rho_k \in [0, 1]$ and
   $\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A)^2 \le
   \rho_k\,\mathrm{infDist}(x_k, \mathrm{zer}\, A)^2 + \varepsilon_k$.
2. For all $k \in \mathbb{N}$,
   $\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A)^2 \le
   (\prod_{i=0}^k \rho_i)\mathrm{infDist}(x_0, \mathrm{zer}\, A)^2 +
   \sum_{i=0}^k (\prod_{j=i+1}^k \rho_j)\varepsilon_i$.
3. If $0 < \underline{\lambda} := \inf_k \lambda_k \le \overline{\lambda} := \sup_k \lambda_k < 2$,
   then $0 < \rho := \sup_k \rho_k \le 1 - \frac{\underline{\lambda}(2 - \overline{\lambda})}
   {(1 + \kappa / c)^2} < 1$, $\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A)^2 \le \rho^k (\rho\,
   \mathrm{infDist}(x_0, \mathrm{zer}\, A)^2 + \sum_{i=0}^k \varepsilon_i / \rho^i)$, and
   $\sum_{k=0}^\infty \varepsilon_k / \rho^k < \infty$ implies $R$-linear convergence to $0$.
4. If moreover $e_k \equiv 0$ and $\eta_k \equiv 0$, then
   $\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A) \le \rho_k^{1/2}\,\mathrm{infDist}(x_k,
   \mathrm{zer}\, A)$ and there exists $\hat{x} \in \mathrm{zer}\, A$ with
   $\|x_k - \hat{x}\| \le 2 \rho^{k/2}\,\mathrm{infDist}(x_0, \mathrm{zer}\, A)$ and
   `Optimization.ConvergesRLinearlyTo x xHat`. -/
theorem gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub
    {A : H → Set H} {xBar x₀ : H} {κ δ τ : ℝ} {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (hc_inf : 0 < ⨅ k, c k) (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hτ_le : τ ≤ δ - ∑' k, η k * ‖e k‖) (hx₀ : x₀ ∈ Metric.closedBall xBar τ) :
    let x := gppaIter A c lam η e x₀
    let C := MonotoneOperator.zeroSet A
    let ρs := gppaKmRho κ c lam
    let εs := gppaPerturbError A c lam η e x₀
    (∀ k, ρs k ∈ Set.Icc (0 : ℝ) 1 ∧
      Metric.infDist (x (k + 1)) C ^ 2 ≤ ρs k * Metric.infDist (x k) C ^ 2 + εs k) ∧
    (∀ k, Metric.infDist (x (k + 1)) C ^ 2 ≤
      prodPrefix ρs k * Metric.infDist x₀ C ^ 2 + convolvedProdSum ρs εs k) ∧
    ((0 < ⨅ k, lam k → ⨆ k, lam k < 2 →
      let ρ := ⨆ k, ρs k
      let lamInf := ⨅ k, lam k
      let lamSup := ⨆ k, lam k
      let cInf := ⨅ k, c k
      0 < ρ ∧ ρ ≤ 1 - lamInf * (2 - lamSup) / (1 + κ / cInf) ^ 2 ∧
        (1 - lamInf * (2 - lamSup) / (1 + κ / cInf) ^ 2 < 1) ∧
        (∀ k, Metric.infDist (x (k + 1)) C ^ 2 ≤
          ρ ^ k * (ρ * Metric.infDist x₀ C ^ 2 + ∑ i ∈ Finset.range (k + 1), εs i / ρ ^ i)) ∧
        (Summable (fun k ↦ εs k / ρ ^ k) →
          Optimization.ConvergesRLinearlyTo (fun k ↦ Metric.infDist (x k) C ^ 2) (0 : ℝ))) ∧
    (0 < ⨅ k, lam k → ⨆ k, lam k < 2 → (∀ k, e k = 0) → (∀ k, η k = 0) →
      (∀ k, Metric.infDist (x (k + 1)) C ≤ ρs k ^ ((1 : ℝ) / 2) * Metric.infDist (x k) C) ∧
        ∃ xHat ∈ C,
          (∀ k, ‖x k - xHat‖ ≤ 2 * (⨆ i, ρs i) ^ ((k : ℝ) / 2) * Metric.infDist x₀ C) ∧
          Optimization.ConvergesRLinearlyTo x xHat)) := by
  intro x C ρs εs
  have hκ : 0 < κ := hsub.2.1
  have hδ : 0 < δ := hsub.2.2.1
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let T : ℕ → H → H := fun k ↦ MonotoneOperator.resolvent A (c k)
  let γ : ℕ → ℝ := fun k ↦ 1 + κ / c k
  let δs : ℕ → ℝ := fun _ ↦ δ
  have hlam_Icc : ∀ k, lam k ∈ Set.Icc 0 (1 / α k) := fun k ↦ by
    simpa [α, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using hlam k
  have hT : ∀ k, Optimization.IsAveragedOn (α k) Set.univ (T k) := fun k ↦
    isAveragedOn_half_resolvent hA (hc k)
  have hC_eq : ∀ k, Function.fixedPoints (T k) = C := fun k ↦ hA.fixedPoints_resolvent (hc k)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ add_pos zero_lt_one (div_pos hκ (hc k))
  have hsub_id : ∀ k, ∀ z ∈ Metric.closedBall xBar (δs k),
      Metric.infDist z (Function.fixedPoints (T k)) ≤ γ k * ‖z - T k z‖ := fun k z hz ↦
    hsub.infDist_fixedPoints_resolvent_le hA (hc k) hz
  have hδ_inf : (⨅ i, δs i) = δ := ciInf_const
  have hτ_le' : τ ≤ (⨅ i, δs i) - ∑' k, η k * ‖e k‖ := hδ_inf.symm ▸ hτ_le
  have hρ_eq : (fun k ↦ kmPiecewiseRho α lam γ k) = ρs :=
    funext fun k ↦ (gppaKmRho_eq_kmPiecewiseRho hκ hc lam k).symm
  have hpart1 : ∀ k, ρs k ∈ Set.Icc (0 : ℝ) 1 ∧
      Metric.infDist (x (k + 1)) C ^ 2 ≤ ρs k * Metric.infDist (x k) C ^ 2 + εs k := fun k ↦ by
    simpa only [hρ_eq, x, gppaIter_def, εs, gppaPerturbError_def] using
      infDist_sq_le_kmPiecewiseRho_mul_add (α := α) (γ := γ) (δ := δs) e
        hlam_Icc hη hT hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ) hsub_id he_sum hτ_le' hx₀ k
  have hpart2 : ∀ k, Metric.infDist (x (k + 1)) C ^ 2 ≤
      prodPrefix ρs k * Metric.infDist x₀ C ^ 2 + convolvedProdSum ρs εs k := fun k ↦ by
    have hε_eq : (fun i ↦ kmPerturbError (MonotoneOperator.zeroSet A)
        (fun j ↦ MonotoneOperator.resolvent A (c j)) lam η e x₀ i) = εs :=
      funext fun i ↦ (gppaPerturbError_def A c lam η e x₀ i).symm
    simpa only [hρ_eq, x, gppaIter_def, hε_eq, T, C] using
      infDist_sq_le_prodPrefix_add_convolvedProdSum (α := α) (γ := γ) (δ := δs) e
        hlam_Icc hη hT hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ) hsub_id he_sum hτ_le' hx₀ k
  have hρ_bdd : BddAbove (Set.range ρs) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hpart1 k).1.2⟩
  have hlam_bddB : BddBelow (Set.range lam) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hlam k).1⟩
  have hlam_bddA : BddAbove (Set.range lam) := ⟨2, by rintro _ ⟨k, rfl⟩; exact (hlam k).2⟩
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hρ_bound : 0 < ⨅ k, lam k → ⨆ k, lam k < 2 → 0 < ⨆ k, ρs k ∧
      ⨆ k, ρs k ≤ 1 - (⨅ k, lam k) * (2 - ⨆ k, lam k) / (1 + κ / ⨅ k, c k) ^ 2 ∧
      1 - (⨅ k, lam k) * (2 - ⨆ k, lam k) / (1 + κ / ⨅ k, c k) ^ 2 < 1 := by
    intro hlam_inf hlam_sup
    have h1_lt : 1 < 1 + κ / c 0 := lt_add_of_pos_right 1 (div_pos hκ (hc 0))
    have hβ0_lt : gppaKmBeta κ c lam 0 < 1 := by
      rw [gppaKmBeta_def]
      exact (div_lt_one (by nlinarith)).mpr (by nlinarith [sq_nonneg (1 - lam 0)])
    have hρ_pos : 0 < ⨆ k, ρs k :=
      (by dsimp [ρs, gppaKmRho]; linarith : 0 < ρs 0).trans_le (le_ciSup hρ_bdd 0)
    have hup_le : ⨆ k, ρs k ≤ 1 - (⨅ k, lam k) * (2 - ⨆ k, lam k) / (1 + κ / ⨅ k, c k) ^ 2 := by
      refine ciSup_le fun k ↦ ?_
      have hnum_ge : (⨅ i, lam i) * (2 - ⨆ i, lam i) ≤ lam k * (2 - lam k) :=
        mul_le_mul (ciInf_le hlam_bddB k) (sub_le_sub_left (le_ciSup hlam_bddA k) 2)
          (sub_pos.mpr hlam_sup).le (hlam k).1
      have hdiv : κ / c k ≤ κ / ⨅ i, c i :=
        div_le_div_of_nonneg_left hκ.le hc_inf (ciInf_le hc_bdd k)
      have hden_le : (1 + κ / c k) ^ 2 ≤ (1 + κ / ⨅ i, c i) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hκ.le (hc k).le)) (by linarith) 2
      have hden_pos : 0 < (1 + κ / c k) ^ 2 := pow_pos (hγ_pos k) 2
      have hβ_ge : (⨅ i, lam i) * (2 - ⨆ i, lam i) / (1 + κ / ⨅ i, c i) ^ 2 ≤
          gppaKmBeta κ c lam k := by
        rw [gppaKmBeta_def]
        exact (div_le_div_of_nonneg_left (mul_nonneg hlam_inf.le (sub_pos.mpr hlam_sup).le)
          hden_pos hden_le).trans (div_le_div_of_nonneg_right hnum_ge hden_pos.le)
      dsimp only [ρs, gppaKmRho]; linarith
    have hpos : 0 < (⨅ i, lam i) * (2 - ⨆ i, lam i) / (1 + κ / ⨅ i, c i) ^ 2 :=
      div_pos (mul_pos hlam_inf (sub_pos.mpr hlam_sup))
        (pow_pos (add_pos zero_lt_one (div_pos hκ hc_inf)) 2)
    exact ⟨hρ_pos, hup_le, by linarith⟩
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · intro hlam_inf hlam_sup
    obtain ⟨hρ_pos, hup_le, hlt_one⟩ := hρ_bound hlam_inf hlam_sup
    have hρ_pos' : 0 < ⨆ k, kmPiecewiseRho α lam γ k := by rwa [hρ_eq]
    have hρ_lt' : ⨆ k, kmPiecewiseRho α lam γ k < 1 := by rw [hρ_eq]; exact hup_le.trans_lt hlt_one
    refine ⟨hρ_pos, hup_le, hlt_one, fun k ↦ ?_, fun hε_sum ↦ ?_⟩
    · simpa only [hρ_eq, x, gppaIter_def, εs, gppaPerturbError_def] using
        infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos (α := α) (γ := γ) (δ := δs) e hlam_Icc hη hT
          hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ) hsub_id he_sum hτ_le' hx₀ hρ_pos' k
    · have hε_sum' : Summable (fun k ↦ kmPerturbError C T lam η e x₀ k /
          (⨆ i, kmPiecewiseRho α lam γ i) ^ k) := by
        simpa only [hρ_eq, εs, gppaPerturbError_def] using hε_sum
      simpa only [x, gppaIter_def] using
        convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho (α := α) (γ := γ) (δ := δs) e
          hlam_Icc hη hT hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ) hsub_id he_sum hτ_le' hx₀
          hρ_pos' hρ_lt' hε_sum'
  · intro hlam_inf hlam_sup he_zero hη_zero
    have he_fun : e = 0 := funext he_zero
    have hη_fun : η = 0 := funext hη_zero
    subst he_fun hη_fun
    have hx₀_ball : x₀ ∈ Metric.closedBall xBar (⨅ i, δs i) := by
      have htsum : (∑' k : ℕ, (0 : ℕ → ℝ) k * ‖(0 : ℕ → H) k‖) = 0 := by simp
      rw [hδ_inf]; exact Metric.closedBall_subset_closedBall (by linarith) hx₀
    have hmax_eq : ∀ k, max (1 - kmBeta α lam γ k) 0 = ρs k := fun k ↦ by
      have hρ_eq_k : 1 - kmBeta α lam γ k = ρs k := by
        dsimp only [ρs]; rw [← gppaKmBeta_eq_kmBeta κ c lam k, gppaKmRho_def]
      rw [hρ_eq_k, max_eq_left (hpart1 k).1.1]
    have hx_eq : x = nonstationaryInexactKM T lam 0 0 x₀ := rfl
    have hlam_sup_lt : ⨆ k, lam k < 1 / ⨆ k, α k := by
      rw [show (⨆ k, α k) = 1 / 2 from ciSup_const, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      exact hlam_sup
    have hγ_bdd : BddAbove (Set.range γ) := ⟨1 + κ / ⨅ k, c k, by
      rintro _ ⟨k, rfl⟩
      have hdiv := div_le_div_of_nonneg_left hκ.le hc_inf (ciInf_le hc_bdd k)
      change 1 + κ / c k ≤ 1 + κ / ⨅ i, c i; linarith⟩
    have h1 := (exact_km_infDist_le_max_and_exists_tendsto (α := α) (γ := γ) (δ := δs)
      hlam_Icc hT hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ) hsub_id hx₀_ball).1
    obtain ⟨_, xHat, hxHat_mem, hbound, hrlin⟩ := exact_km_exists_convergesRLinearlyTo_max
      (α := α) (γ := γ) (δ := δs) hlam_Icc hT hsub.mem_zeroSet hC_eq hγ_pos (fun _ ↦ hδ)
      hsub_id hx₀_ball hlam_inf hlam_bddA hlam_sup_lt hγ_bdd
    exact ⟨fun k ↦ by simpa only [hmax_eq k, ← hx_eq] using (h1 k).2, xHat, hxHat_mem,
      fun k ↦ by simpa only [funext hmax_eq, ← hx_eq] using hbound k, hrlin⟩

end NonSingletonRLinear

end Papers.arxiv_2203_10720
