module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10211.FeatAlgorithm
public import Papers.arxiv_2206_10211.WaterfillingGame
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Bounds, Fairness, and Complexity of FEAT

Formalization of the worst-case approximation factor $\Omega > 1$, the $(\Omega - 1)$-Nash
equilibrium guarantee, the $\Omega$-factor social welfare and MAC sum-rate capacity approximation
bounds, the repaired worst-case user utility fairness ratio bound, and the $O(N K^2 \log(K))$
arithmetic complexity bound of `FEAT` from `arXiv:2206.10211v1`.

## Main declarations

- `Papers.«arxiv-2206.10211».thetaMax`, `Papers.«arxiv-2206.10211».thetaMin`,
  `Papers.«arxiv-2206.10211».featOmega`, `Papers.«arxiv-2206.10211».featOmega_gt_one`: worst-case
  SNR parameters $\Theta_{\max}, \Theta_{\min}$ and approximation factor $\Omega > 1$.
- `Papers.«arxiv-2206.10211».prop_algo_properties_a`,
  `Papers.«arxiv-2206.10211».prop_algo_properties_a_featAlphaLow`: $(\Omega - 1)$-Nash equilibrium
  guarantee for `FEAT` in the parallel Gaussian MAC game (`Proposition 2(a)`).
- `Papers.«arxiv-2206.10211».prop_algo_properties_b`,
  `Papers.«arxiv-2206.10211».prop_algo_properties_b_featAlphaLow`: $\Omega$-factor social welfare
  and MAC sum-rate capacity approximation guarantee (`Proposition 2(b)`).
- `Papers.«arxiv-2206.10211».prop_algo_properties_c`,
  `Papers.«arxiv-2206.10211».prop_algo_properties_c_featAlphaLow`: repaired worst-case user utility
  fairness ratio bound with the $\ln 2$ normalization factor (`Proposition 2(c)`).
- `Papers.«arxiv-2206.10211».exists_nontrivial_prop_algo_properties_witness`: non-degenerate
  $N = 2, K = 2$ joint-hypothesis witness for `Proposition 2(a)–(c)`.
- `Papers.«arxiv-2206.10211».featTotalOps`, `Papers.«arxiv-2206.10211».featTotalOps_le`,
  `Papers.«arxiv-2206.10211».prop_complexity_isBigO`: operation count and
  $O(N K^2 \log(K))$ complexity bound for `FEAT` (`Proposition 3`).

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Proposition 2 (`\label{prop:algo_properties}`): `thetaMax`, `thetaMin`, `featOmega`,
  `featOmega_gt_one`, `prop_algo_properties_a`, `prop_algo_properties_b`,
  `prop_algo_properties_c` (incorporating the $\ln 2$ base-conversion factor in part (c); see
  `README.md#formalization-notes` and `Papers/arxiv-2206.10211/Errata.lean`).
- Proposition 3 (`\label{prop:complexity}`): `featTotalOps`, `featTotalOps_le`,
  `prop_complexity_isBigO`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section WorstCaseBounds

variable {N K : ℕ}

/-- Worst-case peak user SNR $\Theta_{\max} = \max_{i} \max_{k} \overline{P}_i g_i^k$
(`Proposition 2`, `\label{prop:algo_properties}` of `arXiv:2206.10211v1`). -/
noncomputable def thetaMax [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (Pbar : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)

/-- Worst-case minimum-peak user SNR $\Theta_{\min} = \min_{i} \max_{k} \overline{P}_i g_i^k$
(`Proposition 2`, `\label{prop:algo_properties}` of `arXiv:2206.10211v1`). -/
noncomputable def thetaMin [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (Pbar : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)

/-- Worst-case approximation factor $\Omega$ of `FEAT` (`Proposition 2`,
`\label{prop:algo_properties}` of `arXiv:2206.10211v1`):
$$\Omega(\alpha) = \frac{\Theta_{\max}}{\sigma^2 \alpha \ln(1 + \Theta_{\max} / \sigma^2)} +
\frac{1 - \alpha}{\alpha^2 \ln(1 + \Theta_{\min} / \sigma^2)}.$$ -/
noncomputable def featOmega [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (Pbar : Fin N → ℝ) (sigmaSq alpha : ℝ) : ℝ :=
  thetaMax g Pbar / (sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq)) +
    (1 - alpha) / (alpha ^ 2 * Real.log (1 + thetaMin g Pbar / sigmaSq))

lemma thetaMax_def [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) :
    thetaMax g Pbar =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) := by
  unfold thetaMax; rfl

lemma thetaMin_def [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) :
    thetaMin g Pbar =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) := by
  unfold thetaMin; rfl

private lemma thetaMax_pos [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) :
    0 < thetaMax g Pbar := by
  unfold thetaMax
  have h0 : 0 < Pbar 0 * Finset.univ.sup' Finset.univ_nonempty (g 0) :=
    mul_pos (hP 0) (lt_of_lt_of_le (hg 0 0) (Finset.le_sup' (g 0) (Finset.mem_univ 0)))
  exact lt_of_lt_of_le h0
    (Finset.le_sup' (fun i ↦ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i))
      (Finset.mem_univ 0))

private lemma thetaMin_pos [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) :
    0 < thetaMin g Pbar := by
  unfold thetaMin
  rw [Finset.lt_inf'_iff]
  intro i _
  exact mul_pos (hP i) (lt_of_lt_of_le (hg i 0) (Finset.le_sup' (g i) (Finset.mem_univ 0)))

private lemma user_peak_le_thetaMax [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (Pbar : Fin N → ℝ) (i : Fin N) :
    Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) ≤ thetaMax g Pbar := by
  unfold thetaMax
  exact Finset.le_sup' (fun j ↦ Pbar j * Finset.univ.sup' Finset.univ_nonempty (g j))
    (Finset.mem_univ i)

private lemma thetaMin_le_user_peak [NeZero N] [NeZero K] (g : Fin N → Fin K → ℝ)
    (Pbar : Fin N → ℝ) (i : Fin N) :
    thetaMin g Pbar ≤ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) := by
  unfold thetaMin
  exact Finset.inf'_le (fun j ↦ Pbar j * Finset.univ.sup' Finset.univ_nonempty (g j))
    (Finset.mem_univ i)

private lemma logb_two_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.logb 2 (1 + x) ≤ x / Real.log 2 := by
  change Real.log (1 + x) / Real.log 2 ≤ x / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (1 + x) ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  exact div_le_div_of_nonneg_right hlog hlog2.le

private lemma mul_log_one_add_le_log_one_add_mul {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ht : 0 ≤ t) :
    α * Real.log (1 + t) ≤ Real.log (1 + α * t) := by
  set u : ℝ := 1 + α * t
  have hu : 0 < u := by positivity
  have h1 : Real.log (1 / u) ≤ 1 / u - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hu)
  have h2 : Real.log ((1 + t) / u) ≤ (1 + t) / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hu)
  have h1' : (1 - α) * Real.log (1 / u) ≤ (1 - α) * (1 / u - 1) :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hα1)
  have h2' : α * Real.log ((1 + t) / u) ≤ α * ((1 + t) / u - 1) :=
    mul_le_mul_of_nonneg_left h2 hα0
  have hlog1 : Real.log (1 / u) = -Real.log u := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log ((1 + t) / u) = Real.log (1 + t) - Real.log u :=
    Real.log_div (by linarith) hu.ne'
  have hrhs : (1 - α) * (1 / u - 1) + α * ((1 + t) / u - 1) = 0 := by
    have : (1 - α) * (1 / u - 1) + α * ((1 + t) / u - 1) =
        ((1 - α) * (1 - u) + α * (1 + t - u)) / u := by
      field_simp [hu.ne']
    rw [this]
    have hnum : (1 - α) * (1 - u) + α * (1 + t - u) = 0 := by
      dsimp [u]
      ring
    rw [hnum, zero_div]
  rw [hlog1] at h1'
  rw [hlog2] at h2'
  linarith

private lemma div_log_one_add_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x / Real.log (1 + x) ≤ y / Real.log (1 + y) := by
  have hy : 0 < y := hx.trans_le hxy
  set t : ℝ := x / y
  have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
  have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
  have hty : t * y = x := div_mul_cancel₀ x hy.ne'
  have hconc : t * Real.log (1 + y) ≤ Real.log (1 + x) := by
    rw [← hty]
    exact mul_log_one_add_le_log_one_add_mul ht0 ht1 hy.le
  have hmul : x * Real.log (1 + y) ≤ y * Real.log (1 + x) := by
    calc x * Real.log (1 + y) = y * (t * Real.log (1 + y)) := by rw [← mul_assoc, mul_comm y t, hty]
      _ ≤ y * Real.log (1 + x) := mul_le_mul_of_nonneg_left hconc hy.le
  have hlogx : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  rw [div_le_div_iff₀ hlogx hlogy]
  exact hmul

/-- The approximation constant $\Omega(\alpha)$ strictly exceeds $1$ for all $0 < \alpha \le 1$,
positive channel gains, positive power budgets, and positive noise variance. -/
theorem featOmega_gt_one [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq alpha : ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    1 < featOmega g Pbar sigmaSq alpha := by
  unfold featOmega
  have htmax : 0 < thetaMax g Pbar := thetaMax_pos hg hP
  have htmin : 0 < thetaMin g Pbar := thetaMin_pos hg hP
  have hz_pos : 0 < thetaMax g Pbar / sigmaSq := div_pos htmax hsigma
  have hlog_lt : Real.log (1 + thetaMax g Pbar / sigmaSq) < thetaMax g Pbar / sigmaSq := by
    have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + thetaMax g Pbar / sigmaSq)
      (by linarith : (1 + thetaMax g Pbar / sigmaSq) ≠ 1)
    linarith
  have hlog_pos : 0 < Real.log (1 + thetaMax g Pbar / sigmaSq) := Real.log_pos (by linarith)
  have hden1_pos : 0 < sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq) := by positivity
  have hden1_lt : sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq) < thetaMax g Pbar := by
    calc sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq)
        ≤ sigmaSq * 1 * Real.log (1 + thetaMax g Pbar / sigmaSq) := by
          gcongr
      _ = sigmaSq * Real.log (1 + thetaMax g Pbar / sigmaSq) := by ring
      _ < sigmaSq * (thetaMax g Pbar / sigmaSq) := mul_lt_mul_of_pos_left hlog_lt hsigma
      _ = thetaMax g Pbar := mul_div_cancel₀ _ hsigma.ne'
  have hterm1 :
      1 < thetaMax g Pbar / (sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq)) :=
    (one_lt_div hden1_pos).mpr hden1_lt
  have hlog_min_pos : 0 < Real.log (1 + thetaMin g Pbar / sigmaSq) :=
    Real.log_pos (by have := div_pos htmin hsigma; linarith)
  have hterm2 : 0 ≤ (1 - alpha) / (alpha ^ 2 * Real.log (1 + thetaMin g Pbar / sigmaSq)) :=
    div_nonneg (sub_nonneg.mpr hα1) (by positivity)
  linarith

private lemma feat_user_utility_lower_bound [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta)
    (i : Fin N) :
    ∃ kᵢ ∈ featCarriers g Pbar sigmaSq delta beta i,
      alpha * Finset.univ.sup' Finset.univ_nonempty (g i) ≤ g i kᵢ ∧
      Real.logb 2 (1 + Pbar i * g i kᵢ / sigmaSq) ≤ macUtility g sigmaSq p i ∧
      Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) ≤ macUtility g sigmaSq p i := by
  set L := featCarriers g Pbar sigmaSq delta beta
  obtain ⟨hqual, _⟩ := feat_iter1_carrier_quality (Pbar := Pbar) (sigmaSq := sigmaSq)
    (delta := delta) (beta := beta) hg hP hsigma hN hNK hdelta
  obtain ⟨kᵢ, hkᵢ, hrho⟩ := hqual i
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (g i) :=
    lt_of_lt_of_le (hg i kᵢ) (Finset.le_sup' (g i) (Finset.mem_univ kᵢ))
  have hgk_ge : alpha * Finset.univ.sup' Finset.univ_nonempty (g i) ≤ g i kᵢ := by
    have h1 := hα_le.trans hrho
    rw [normGain_def, le_div_iff₀ hsup_pos] at h1
    exact h1
  have hLi_ne : (L i).Nonempty := ⟨kᵢ, hkᵢ⟩
  obtain ⟨hp_mem, hp_max⟩ :=
    (isSubsetWaterfilling_iff_isMaxOn hLi_ne (fun k _ ↦ hg i k) (hP i) hsigma).mp (hp i)
  let qSingle : Fin K → ℝ := fun k ↦ if k = kᵢ then Pbar i else 0
  have hqSingle_mem : qSingle ∈ subsetBudgetSet (Pbar i) (L i) := by
    rw [mem_subsetBudgetSet_iff]
    refine ⟨fun k ↦ by dsimp [qSingle]; split_ifs <;> [exact (hP i).le; exact le_rfl],
      fun k hkL ↦ ?_, ?_⟩
    · dsimp [qSingle]
      split_ifs with h
      · exact absurd (h ▸ hkᵢ) hkL
      · rfl
    · dsimp [qSingle]
      rw [Finset.sum_ite_eq', ite_eq_left_iff]
      intro hnot
      exact absurd hkᵢ hnot
  have hsub_ge : Real.logb 2 (1 + Pbar i * g i kᵢ / sigmaSq) ≤
      subsetUtility (g i) sigmaSq (L i) (p i) := by
    have hle := hp_max qSingle hqSingle_mem
    have hq_util : subsetUtility (g i) sigmaSq (L i) qSingle =
        Real.logb 2 (1 + Pbar i * g i kᵢ / sigmaSq) := by
      rw [subsetUtility_def, Finset.sum_eq_single kᵢ]
      · simp [qSingle, mul_comm]
      · intro k _ hkne
        simp [qSingle, hkne]
      · intro hnot
        exact absurd hkᵢ hnot
    linarith
  have hmac_ge : subsetUtility (g i) sigmaSq (L i) (p i) ≤ macUtility g sigmaSq p i := by
    have hpw := feat_carriers_pairwiseDisjoint g Pbar sigmaSq delta beta
    have hp_nonneg : ∀ m k, 0 ≤ p m k := fun m k ↦
      (mem_subsetBudgetSet_iff.mp ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp m)).1).1 k
    have hp_zero : ∀ m k, k ∉ L m → p m k = 0 := fun m k hk ↦
      (mem_subsetBudgetSet_iff.mp ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp m)).1).2.1 k hk
    rw [subsetUtility_def, macUtility_def]
    calc ∑ k ∈ L i, Real.logb 2 (1 + g i k * p i k / sigmaSq)
        = ∑ k ∈ L i, Real.logb 2
            (1 + g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k)) := by
          refine Finset.sum_congr rfl fun k hkL ↦ ?_
          have hsum0 : ∑ m ∈ Finset.univ.erase i, g m k * p m k = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hmi : m ≠ i := Finset.ne_of_mem_erase hm
            have hk_not_m : k ∉ L m :=
              Finset.disjoint_left.mp (hpw (Set.mem_univ i) (Set.mem_univ m) hmi.symm) hkL
            rw [hp_zero m k hk_not_m, mul_zero]
          rw [hsum0, add_zero]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), Real.logb 2
            (1 + g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (L i)) fun k _ _ ↦ ?_
          refine Real.logb_nonneg one_lt_two ?_
          have hden : 0 < sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k := by
            have : 0 ≤ ∑ m ∈ Finset.univ.erase i, g m k * p m k :=
              Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k).le (hp_nonneg m k)
            linarith
          have : 0 ≤ g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) :=
            div_nonneg (mul_nonneg (hg i k).le (hp_nonneg i k)) hden.le
          linarith
  have hmin_le : Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) ≤
      Real.logb 2 (1 + Pbar i * g i kᵢ / sigmaSq) := by
    have htmin_le := thetaMin_le_user_peak g Pbar i
    have hmul_le : alpha * thetaMin g Pbar ≤ Pbar i * g i kᵢ := by
      calc alpha * thetaMin g Pbar
          ≤ alpha * (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) :=
            mul_le_mul_of_nonneg_left htmin_le hα0.le
        _ = Pbar i * (alpha * Finset.univ.sup' Finset.univ_nonempty (g i)) := by ring
        _ ≤ Pbar i * g i kᵢ := mul_le_mul_of_nonneg_left hgk_ge (hP i).le
    have hpos : 0 < 1 + alpha * thetaMin g Pbar / sigmaSq := by
      have : 0 < alpha * thetaMin g Pbar / sigmaSq :=
        div_pos (mul_pos hα0 (thetaMin_pos hg hP)) hsigma
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by gcongr)
  exact ⟨kᵢ, hkᵢ, hgk_ge, hsub_ge.trans hmac_ge, hmin_le.trans (hsub_ge.trans hmac_ge)⟩

private lemma singleUser_free_utility_le_omega_mul [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta)
    (i : Fin N) {q : Fin K → ℝ} (hq : q ∈ powerBudgetSet Pbar i) :
    ∑ k : Fin K, Real.logb 2 (1 + g i k * q k / sigmaSq) ≤
      featOmega g Pbar sigmaSq alpha * macUtility g sigmaSq p i := by
  have hα1 : alpha ≤ 1 :=
    hα_le.trans ((featAlphaLow_le_featAlphaLast g Pbar sigmaSq delta beta).trans
      (featAlphaLast_le_one g Pbar sigmaSq delta beta))
  have hq_prop := mem_powerBudgetSet_iff.mp hq
  obtain ⟨kᵢ, _, hgk_ge, hu_lb, _⟩ :=
    feat_user_utility_lower_bound hg hP hsigma hN hNK hdelta hp hα0 hα_le i
  have hfree_ub : ∑ k : Fin K, Real.logb 2 (1 + g i k * q k / sigmaSq) ≤
      (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        Real.logb 2 (1 + g i k * q k / sigmaSq) ≤
        (Finset.univ.sup' Finset.univ_nonempty (g i) * q k) / (sigmaSq * Real.log 2) := by
      intro k _
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      calc Real.logb 2 (1 + g i k * q k / sigmaSq)
          ≤ (g i k * q k / sigmaSq) / Real.log 2 :=
            logb_two_one_add_le
              (by have := div_nonneg (mul_nonneg (hg i k).le (hq_prop.1 k)) hsigma.le; linarith)
        _ = (g i k * q k) / (sigmaSq * Real.log 2) := by rw [div_div]
        _ ≤ (Finset.univ.sup' Finset.univ_nonempty (g i) * q k) / (sigmaSq * Real.log 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Finset.le_sup' (g i) (Finset.mem_univ k)) (hq_prop.1 k))
              (by positivity)
    calc ∑ k ∈ (Finset.univ : Finset (Fin K)), Real.logb 2 (1 + g i k * q k / sigmaSq)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)),
            (Finset.univ.sup' Finset.univ_nonempty (g i) * q k) / (sigmaSq * Real.log 2) :=
          Finset.sum_le_sum hterm
      _ = (Finset.univ.sup' Finset.univ_nonempty (g i) *
            ∑ k ∈ (Finset.univ : Finset (Fin K)), q k) / (sigmaSq * Real.log 2) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) := by
          rw [hq_prop.2, mul_comm]
  set zᵢ : ℝ := Pbar i * g i kᵢ / sigmaSq
  have hzᵢ_pos : 0 < zᵢ := div_pos (mul_pos (hP i) (hg i kᵢ)) hsigma
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogz_pos : 0 < Real.log (1 + zᵢ) := Real.log_pos (by linarith)
  have hzᵢ_le_max : zᵢ ≤ thetaMax g Pbar / sigmaSq := by
    have hgk_le : g i kᵢ ≤ Finset.univ.sup' Finset.univ_nonempty (g i) :=
      Finset.le_sup' (g i) (Finset.mem_univ kᵢ)
    have h1 : Pbar i * g i kᵢ ≤ thetaMax g Pbar :=
      (mul_le_mul_of_nonneg_left hgk_le (hP i).le).trans (user_peak_le_thetaMax g Pbar i)
    exact div_le_div_of_nonneg_right h1 hsigma.le
  have hzᵢ_ge_min : alpha * (thetaMin g Pbar / sigmaSq) ≤ zᵢ := by
    have h1 : alpha * thetaMin g Pbar ≤ Pbar i * g i kᵢ := by
      calc alpha * thetaMin g Pbar
          ≤ alpha * (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) :=
            mul_le_mul_of_nonneg_left (thetaMin_le_user_peak g Pbar i) hα0.le
        _ = Pbar i * (alpha * Finset.univ.sup' Finset.univ_nonempty (g i)) := by ring
        _ ≤ Pbar i * g i kᵢ := mul_le_mul_of_nonneg_left hgk_ge (hP i).le
    calc alpha * (thetaMin g Pbar / sigmaSq) = (alpha * thetaMin g Pbar) / sigmaSq := by ring
      _ ≤ (Pbar i * g i kᵢ) / sigmaSq := div_le_div_of_nonneg_right h1 hsigma.le
  have hterm1_le : zᵢ / (alpha * Real.log (1 + zᵢ)) ≤
      thetaMax g Pbar / (sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq)) := by
    have hmono := div_log_one_add_mono hzᵢ_pos hzᵢ_le_max
    have h1 : zᵢ / (alpha * Real.log (1 + zᵢ)) = (zᵢ / Real.log (1 + zᵢ)) / alpha := by ring
    have h2 : thetaMax g Pbar / (sigmaSq * alpha * Real.log (1 + thetaMax g Pbar / sigmaSq)) =
        ((thetaMax g Pbar / sigmaSq) / Real.log (1 + thetaMax g Pbar / sigmaSq)) / alpha := by
      field_simp [hsigma.ne', hα0.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hmono hα0.le
  have hterm2_le : (1 - alpha) / (alpha * Real.log (1 + zᵢ)) ≤
      (1 - alpha) / (alpha ^ 2 * Real.log (1 + thetaMin g Pbar / sigmaSq)) := by
    have htmin_div_pos : 0 < thetaMin g Pbar / sigmaSq := div_pos (thetaMin_pos hg hP) hsigma
    have hconc := mul_log_one_add_le_log_one_add_mul hα0.le hα1 htmin_div_pos.le
    have hlog_ge : alpha * Real.log (1 + thetaMin g Pbar / sigmaSq) ≤ Real.log (1 + zᵢ) :=
      hconc.trans (Real.log_le_log (by positivity) (by linarith))
    have hlog_min_pos : 0 < Real.log (1 + thetaMin g Pbar / sigmaSq) := Real.log_pos (by linarith)
    have hden_ge : alpha ^ 2 * Real.log (1 + thetaMin g Pbar / sigmaSq) ≤
        alpha * Real.log (1 + zᵢ) := by
      calc alpha ^ 2 * Real.log (1 + thetaMin g Pbar / sigmaSq)
          = alpha * (alpha * Real.log (1 + thetaMin g Pbar / sigmaSq)) := by ring
        _ ≤ alpha * Real.log (1 + zᵢ) := mul_le_mul_of_nonneg_left hlog_ge hα0.le
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hα1) (by positivity) hden_ge
  have hpeak_le_z :
      (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / sigmaSq ≤ zᵢ / alpha := by
    have h1 : Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) ≤ Pbar i * g i kᵢ / alpha := by
      rw [le_div_iff₀ hα0]
      calc Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i) * alpha
          = Pbar i * (alpha * Finset.univ.sup' Finset.univ_nonempty (g i)) := by ring
        _ ≤ Pbar i * g i kᵢ := mul_le_mul_of_nonneg_left hgk_ge (hP i).le
    calc (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / sigmaSq
        ≤ (Pbar i * g i kᵢ / alpha) / sigmaSq := div_le_div_of_nonneg_right h1 hsigma.le
      _ = zᵢ / alpha := by dsimp [zᵢ]; ring
  have hnum_le_omega :
      (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) ≤
        featOmega g Pbar sigmaSq alpha * Real.logb 2 (1 + zᵢ) := by
    change (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) ≤
      featOmega g Pbar sigmaSq alpha * (Real.log (1 + zᵢ) / Real.log 2)
    have hrew_lhs :
        (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) =
          ((Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / sigmaSq) / Real.log 2 := by
      rw [div_div]
    rw [hrew_lhs, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    rw [← div_le_iff₀ hlogz_pos]
    calc ((Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / sigmaSq) / Real.log (1 + zᵢ)
        ≤ (zᵢ / alpha) / Real.log (1 + zᵢ) := div_le_div_of_nonneg_right hpeak_le_z hlogz_pos.le
      _ = zᵢ / (alpha * Real.log (1 + zᵢ)) := by rw [div_div]
      _ ≤ zᵢ / (alpha * Real.log (1 + zᵢ)) + (1 - alpha) / (alpha * Real.log (1 + zᵢ)) :=
          le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hα1) (by positivity))
      _ ≤ featOmega g Pbar sigmaSq alpha := by
          unfold featOmega
          linarith
  have homega_pos : 0 < featOmega g Pbar sigmaSq alpha :=
    zero_lt_one.trans (featOmega_gt_one hg hP hsigma hα0 hα1)
  exact hfree_ub.trans (hnum_le_omega.trans (mul_le_mul_of_nonneg_left hu_lb homega_pos.le))

private lemma macUtility_deviation_le_omega_mul [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta)
    (i : Fin N) {q : Fin K → ℝ} (hq : q ∈ powerBudgetSet Pbar i) :
    macUtility g sigmaSq (Function.update p i q) i ≤
      featOmega g Pbar sigmaSq alpha * macUtility g sigmaSq p i := by
  have hp_nonneg : ∀ m k, 0 ≤ p m k := fun m k ↦
    (mem_subsetBudgetSet_iff.mp ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp m)).1).1 k
  have hq_nonneg : ∀ k, 0 ≤ q k := (mem_powerBudgetSet_iff.mp hq).1
  have hle_free : macUtility g sigmaSq (Function.update p i q) i ≤
      ∑ k : Fin K, Real.logb 2 (1 + g i k * q k / sigmaSq) := by
    rw [macUtility_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsum_int : ∑ m ∈ Finset.univ.erase i, g m k * Function.update p i q m k =
        ∑ m ∈ Finset.univ.erase i, g m k * p m k :=
      Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [Function.update_self, hsum_int]
    have hden_ge : sigmaSq ≤ sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k := by
      have : 0 ≤ ∑ m ∈ Finset.univ.erase i, g m k * p m k :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k).le (hp_nonneg m k)
      linarith
    have hdiv_le : g i k * q k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) ≤
        g i k * q k / sigmaSq :=
      div_le_div_of_nonneg_left (mul_nonneg (hg i k).le (hq_nonneg k)) hsigma hden_ge
    have hpos : 0 < 1 + g i k * q k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) := by
      have : 0 ≤ g i k * q k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) :=
        div_nonneg (mul_nonneg (hg i k).le (hq_nonneg k)) (hsigma.trans_le hden_ge).le
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
  exact hle_free.trans
    (singleUser_free_utility_le_omega_mul hg hP hsigma hN hNK hdelta hp hα0 hα_le i hq)

/-- $(\Omega - 1)$-Nash equilibrium guarantee for `FEAT` (`Proposition 2(a)`,
`\label{prop:algo_properties}` of `arXiv:2206.10211v1`): when $1 \le N \le K$ and
$0 < \alpha \le \underline{\alpha}_1$, the water-filling profile $\mathbf{p}$ on the carrier
subsets produced by `FEAT` is an $(\Omega(\alpha) - 1)$-Nash equilibrium of the parallel
Gaussian MAC power-control game. -/
theorem prop_algo_properties_a [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta) :
    IsMulEpsNashEquilibriumOn (powerBudgetSet Pbar) (fun n q ↦ macUtility g sigmaSq q n)
      (featOmega g Pbar sigmaSq alpha - 1) p := by
  rw [isMulEpsNashEquilibriumOn_iff]
  refine ⟨fun i ↦ subsetBudgetSet_subset_powerBudgetSet
    ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp i)).1, fun i q hq ↦ ?_⟩
  have h1 : 1 + (featOmega g Pbar sigmaSq alpha - 1) = featOmega g Pbar sigmaSq alpha := by ring
  rw [h1]
  exact macUtility_deviation_le_omega_mul hg hP hsigma hN hNK hdelta hp hα0 hα_le i hq

/-- Social welfare and MAC sum-rate capacity approximation guarantee for `FEAT`
(`Proposition 2(b)`, `\label{prop:algo_properties}` of `arXiv:2206.10211v1`): for every
feasible strategy profile $\mathbf{q} \in \prod_n \mathcal{P}_n$, both the interference-as-noise
social welfare and the MAC sum-rate capacity are at most $\Omega(\alpha)$ times the social
welfare achieved by `FEAT`. -/
theorem prop_algo_properties_b [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta)
    {q : Fin N → Fin K → ℝ} (hq : ∀ n : Fin N, q n ∈ powerBudgetSet Pbar n) :
    socialWelfare g sigmaSq q ≤ featOmega g Pbar sigmaSq alpha * socialWelfare g sigmaSq p ∧
    ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * q n k) / sigmaSq) ≤
      featOmega g Pbar sigmaSq alpha * socialWelfare g sigmaSq p := by
  have hq_nonneg : ∀ m k, 0 ≤ q m k := fun m k ↦ (mem_powerBudgetSet_iff.mp (hq m)).1 k
  have hsum_single : ∑ i : Fin N, ∑ k : Fin K, Real.logb 2 (1 + g i k * q i k / sigmaSq) ≤
      featOmega g Pbar sigmaSq alpha * socialWelfare g sigmaSq p := by
    rw [socialWelfare_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      singleUser_free_utility_le_omega_mul hg hP hsigma hN hNK hdelta hp hα0 hα_le i (hq i)
  have hsw_le : socialWelfare g sigmaSq q ≤
      ∑ i : Fin N, ∑ k : Fin K, Real.logb 2 (1 + g i k * q i k / sigmaSq) := by
    rw [socialWelfare_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [macUtility_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hden_ge : sigmaSq ≤ sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * q m k := by
      have : 0 ≤ ∑ m ∈ Finset.univ.erase i, g m k * q m k :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k).le (hq_nonneg m k)
      linarith
    have hdiv_le : g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * q m k) ≤
        g i k * q i k / sigmaSq :=
      div_le_div_of_nonneg_left (mul_nonneg (hg i k).le (hq_nonneg i k)) hsigma hden_ge
    have hpos :
        0 < 1 + g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * q m k) := by
      have : 0 ≤ g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * q m k) :=
        div_nonneg (mul_nonneg (hg i k).le (hq_nonneg i k)) (hsigma.trans_le hden_ge).le
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
  have hcap_le : ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * q n k) / sigmaSq) ≤
      ∑ i : Fin N, ∑ k : Fin K, Real.logb 2 (1 + g i k * q i k / sigmaSq) := by
    rw [sum_rate_chain_rule (fun n k ↦ (hg n k).le) hq_nonneg hsigma]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hden_ge : sigmaSq ≤ sigmaSq + ∑ m ∈ Finset.univ.filter (· < i), g m k * q m k := by
      have : 0 ≤ ∑ m ∈ Finset.univ.filter (· < i), g m k * q m k :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k).le (hq_nonneg m k)
      linarith
    have hdiv_le : g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < i), g m k * q m k) ≤
        g i k * q i k / sigmaSq :=
      div_le_div_of_nonneg_left (mul_nonneg (hg i k).le (hq_nonneg i k)) hsigma hden_ge
    have hpos :
        0 < 1 + g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < i), g m k * q m k) := by
      have : 0 ≤ g i k * q i k / (sigmaSq + ∑ m ∈ Finset.univ.filter (· < i), g m k * q m k) :=
        div_nonneg (mul_nonneg (hg i k).le (hq_nonneg i k)) (hsigma.trans_le hden_ge).le
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
  exact ⟨hsw_le.trans hsum_single, hcap_le.trans hsum_single⟩

/-- Worst-case user utility fairness ratio bound (`Proposition 2(c)`, `\label{prop:algo_properties}`
of `arXiv:2206.10211v1`, repaired with the $\ln 2$ base-conversion factor):
$$\frac{\max_{i} u_i(\mathbf{p})}{\min_{i} u_i(\mathbf{p})} \le
\frac{\Theta_{\max}}{\sigma^2 \ln 2 \cdot
  \log_2\left(1 + \frac{\alpha \Theta_{\min}}{\sigma^2}\right)}.$$ -/
theorem prop_algo_properties_c [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta alpha : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < alpha) (hα_le : alpha ≤ featAlphaLow g Pbar sigmaSq delta beta) :
    Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
      Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) ≤
      thetaMax g Pbar /
        (sigmaSq * Real.log 2 * Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq)) := by
  have hp_nonneg : ∀ m k, 0 ≤ p m k := fun m k ↦
    (mem_subsetBudgetSet_iff.mp ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp m)).1).1 k
  have hp_budget : ∀ i, p i ∈ powerBudgetSet Pbar i := fun i ↦
    subsetBudgetSet_subset_powerBudgetSet
      ((isSubsetWaterfilling_def _ _ _ _ _).mp (hp i)).1
  have hu_ub :
      ∀ i : Fin N, macUtility g sigmaSq p i ≤ thetaMax g Pbar / (sigmaSq * Real.log 2) := by
    intro i
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hp_sum : ∑ k : Fin K, p i k = Pbar i := (mem_powerBudgetSet_iff.mp (hp_budget i)).2
    rw [macUtility_def]
    calc ∑ k : Fin K, Real.logb 2
          (1 + g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k))
        ≤ ∑ k : Fin K, Real.logb 2 (1 + g i k * p i k / sigmaSq) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hden_ge : sigmaSq ≤ sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k := by
            have : 0 ≤ ∑ m ∈ Finset.univ.erase i, g m k * p m k :=
              Finset.sum_nonneg fun m _ ↦ mul_nonneg (hg m k).le (hp_nonneg m k)
            linarith
          have hdiv_le : g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) ≤
              g i k * p i k / sigmaSq :=
            div_le_div_of_nonneg_left (mul_nonneg (hg i k).le (hp_nonneg i k)) hsigma hden_ge
          have hpos :
              0 < 1 + g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) := by
            have : 0 ≤ g i k * p i k / (sigmaSq + ∑ m ∈ Finset.univ.erase i, g m k * p m k) :=
              div_nonneg (mul_nonneg (hg i k).le (hp_nonneg i k)) (hsigma.trans_le hden_ge).le
            linarith
          exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
      _ ≤ ∑ k : Fin K, (g i k * p i k / sigmaSq) / Real.log 2 := by
          refine Finset.sum_le_sum fun k _ ↦ logb_two_one_add_le ?_
          have : 0 ≤ g i k * p i k / sigmaSq :=
            div_nonneg (mul_nonneg (hg i k).le (hp_nonneg i k)) hsigma.le
          linarith
      _ ≤ ∑ k : Fin K, (Finset.univ.sup' Finset.univ_nonempty (g i) * p i k) /
            (sigmaSq * Real.log 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [div_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.le_sup' (g i) (Finset.mem_univ k)) (hp_nonneg i k))
            (by positivity)
      _ = (Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i)) / (sigmaSq * Real.log 2) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, hp_sum, mul_comm]
      _ ≤ thetaMax g Pbar / (sigmaSq * Real.log 2) :=
          div_le_div_of_nonneg_right (user_peak_le_thetaMax g Pbar i) (by positivity)
  have hu_lb : ∀ i : Fin N,
      Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) ≤ macUtility g sigmaSq p i := by
    intro i
    obtain ⟨_, _, _, _, hmin_lb⟩ :=
      feat_user_utility_lower_bound hg hP hsigma hN hNK hdelta hp hα0 hα_le i
    exact hmin_lb
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) ≤
      thetaMax g Pbar / (sigmaSq * Real.log 2) := by
    rw [Finset.sup'_le_iff]
    intro i _
    exact hu_ub i
  have hinf_ge : Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) ≤
      Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact hu_lb i
  have hden_pos : 0 < Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) := by
    apply Real.logb_pos one_lt_two
    have : 0 < alpha * thetaMin g Pbar / sigmaSq :=
      div_pos (mul_pos hα0 (thetaMin_pos hg hP)) hsigma
    linarith
  calc Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
        Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p)
      ≤ (thetaMax g Pbar / (sigmaSq * Real.log 2)) /
          Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq) :=
        div_le_div₀ (by have := thetaMax_pos hg hP; have := Real.log_pos one_lt_two; positivity)
          hsup_le hden_pos hinf_ge
    _ = thetaMax g Pbar /
          (sigmaSq * Real.log 2 * Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq)) := by
        rw [div_div]

/-- Direct `featAlphaLow`-instantiated $(\Omega - 1)$-Nash equilibrium guarantee for `FEAT`
(`Proposition 2(a)`, `\label{prop:algo_properties}` of `arXiv:2206.10211v1`). -/
theorem prop_algo_properties_a_featAlphaLow [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < featAlphaLow g Pbar sigmaSq delta beta) :
    IsMulEpsNashEquilibriumOn (powerBudgetSet Pbar) (fun n q ↦ macUtility g sigmaSq q n)
      (featOmega g Pbar sigmaSq (featAlphaLow g Pbar sigmaSq delta beta) - 1) p :=
  prop_algo_properties_a hg hP hsigma hN hNK hdelta hp hα0 le_rfl

/-- Direct `featAlphaLow`-instantiated social welfare and MAC sum-rate capacity approximation
guarantee for `FEAT` (`Proposition 2(b)`, `\label{prop:algo_properties}` of
`arXiv:2206.10211v1`). -/
theorem prop_algo_properties_b_featAlphaLow [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < featAlphaLow g Pbar sigmaSq delta beta)
    {q : Fin N → Fin K → ℝ} (hq : ∀ n : Fin N, q n ∈ powerBudgetSet Pbar n) :
    socialWelfare g sigmaSq q ≤
        featOmega g Pbar sigmaSq (featAlphaLow g Pbar sigmaSq delta beta) *
          socialWelfare g sigmaSq p ∧
      ∑ k : Fin K, Real.logb 2 (1 + (∑ n : Fin N, g n k * q n k) / sigmaSq) ≤
        featOmega g Pbar sigmaSq (featAlphaLow g Pbar sigmaSq delta beta) *
          socialWelfare g sigmaSq p :=
  prop_algo_properties_b hg hP hsigma hN hNK hdelta hp hα0 le_rfl hq

/-- Direct `featAlphaLow`-instantiated worst-case user utility fairness ratio bound
(`Proposition 2(c)`, `\label{prop:algo_properties}` of `arXiv:2206.10211v1`, repaired with the
$\ln 2$ base-conversion factor). -/
theorem prop_algo_properties_c_featAlphaLow [NeZero N] [NeZero K] {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq delta beta : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (featCarriers g Pbar sigmaSq delta beta i) (p i))
    (hα0 : 0 < featAlphaLow g Pbar sigmaSq delta beta) :
    Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
      Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) ≤
      thetaMax g Pbar /
        (sigmaSq * Real.log 2 *
          Real.logb 2
            (1 + featAlphaLow g Pbar sigmaSq delta beta * thetaMin g Pbar / sigmaSq)) :=
  prop_algo_properties_c hg hP hsigma hN hNK hdelta hp hα0 le_rfl

/-- Non-degenerate $N = 2, K = 2$ joint-hypothesis witness verifying that all hypotheses and
conclusions of `Proposition 2(a)–(c)` (`prop_algo_properties_a_featAlphaLow`,
`prop_algo_properties_b_featAlphaLow`, `prop_algo_properties_c_featAlphaLow`) are simultaneously
satisfied on a concrete multi-user instance ($g_n^k = 1$, $\overline{P}_n = 1$, $\sigma^2 = 1$,
$\delta = 1/4$, $\beta = 1/2$). -/
theorem exists_nontrivial_prop_algo_properties_witness :
    ∃ (g : Fin 2 → Fin 2 → ℝ) (Pbar : Fin 2 → ℝ) (sigmaSq delta beta : ℝ)
      (p : Fin 2 → Fin 2 → ℝ),
      Nontrivial (Fin 2) ∧
      (∀ n k, 0 < g n k) ∧
      (∀ n, 0 < Pbar n) ∧
      0 < sigmaSq ∧
      0 < delta ∧
      0 < beta ∧ beta < 1 ∧
      0 < featAlphaLow g Pbar sigmaSq delta beta ∧
      (∀ i : Fin 2,
        IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
          (featCarriers g Pbar sigmaSq delta beta i) (p i)) ∧
      IsMulEpsNashEquilibriumOn (powerBudgetSet Pbar) (fun n q ↦ macUtility g sigmaSq q n)
        (featOmega g Pbar sigmaSq (featAlphaLow g Pbar sigmaSq delta beta) - 1) p ∧
      Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
        Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) ≤
        thetaMax g Pbar /
          (sigmaSq * Real.log 2 *
            Real.logb 2
              (1 + featAlphaLow g Pbar sigmaSq delta beta * thetaMin g Pbar / sigmaSq)) := by
  let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Pbar : Fin 2 → ℝ := fun _ ↦ 1
  let sigmaSq : ℝ := 1
  let delta : ℝ := 1 / 4
  let beta : ℝ := 1 / 2
  let L : Fin 2 → Finset (Fin 2) := featCarriers g Pbar sigmaSq delta beta
  let p : Fin 2 → Fin 2 → ℝ := fun i k ↦ if k ∈ L i then 1 else 0
  have hg : ∀ n k, 0 < g n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < Pbar n := fun _ ↦ zero_lt_one
  have hsigma : 0 < sigmaSq := zero_lt_one
  have hdelta : 0 < delta := by norm_num [delta]
  have hbeta0 : 0 < beta := by norm_num [beta]
  have hbeta1 : beta < 1 := by norm_num [beta]
  have hnorm : ∀ n k, delta < normGain g n k := by
    intro n k
    have hsup : Finset.univ.sup' Finset.univ_nonempty (g n) = 1 :=
      le_antisymm (by rw [Finset.sup'_le_iff]; intro _ _; exact le_rfl)
        (Finset.le_sup' (g n) (Finset.mem_univ 0))
    rw [normGain_def, hsup]
    norm_num [g, delta]
  obtain ⟨hqual, hα_pos_imp⟩ :=
    feat_iter1_carrier_quality hg hP hsigma (by decide : 1 ≤ 2) le_rfl hdelta
  have hα0 : 0 < featAlphaLow g Pbar sigmaSq delta beta := hα_pos_imp hnorm
  have hp : ∀ i : Fin 2, IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (L i) (p i) := by
    intro i
    obtain ⟨kᵢ, hkᵢ, _⟩ := hqual i
    change kᵢ ∈ L i at hkᵢ
    let j : Fin 2 := ⟨1 - i.1, by omega⟩
    have hji : j ≠ i := by fin_cases i <;> decide
    obtain ⟨kⱼ, hkⱼ, _⟩ := hqual j
    change kⱼ ∈ L j at hkⱼ
    have hdisj : Disjoint (L i) (L j) :=
      feat_carriers_pairwiseDisjoint g Pbar sigmaSq delta beta
        (Set.mem_univ i) (Set.mem_univ j) hji.symm
    have hkⱼ_not_i : kⱼ ∉ L i := Finset.disjoint_right.mp hdisj hkⱼ
    have hLi : L i = {kᵢ} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hkᵢ, fun k hk ↦ ?_⟩
      have hkj1 : k ≠ kⱼ := fun h ↦ hkⱼ_not_i (h ▸ hk)
      have hkj2 : kᵢ ≠ kⱼ := fun h ↦ hkⱼ_not_i (h ▸ hkᵢ)
      fin_cases k <;> fin_cases kᵢ <;> fin_cases kⱼ <;> simp_all
    rw [isSubsetWaterfilling_def]
    refine ⟨mem_subsetBudgetSet_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩,
      1 / 2, by norm_num, fun k hk ↦ ?_⟩
    · dsimp [p]
      split_ifs <;> norm_num
    · simp [p, hk]
    · rw [hLi, Finset.sum_singleton]
      simp [p, hkᵢ, Pbar]
    · rw [hLi, Finset.mem_singleton] at hk
      subst hk
      simp only [p, hkᵢ, ↓reduceIte, Optimization.waterfillingAlloc_apply, g, sigmaSq]
      norm_num
  refine ⟨g, Pbar, sigmaSq, delta, beta, p, inferInstance, hg, hP, hsigma, hdelta, hbeta0, hbeta1,
    hα0, hp, ?_, ?_⟩
  · exact prop_algo_properties_a_featAlphaLow hg hP hsigma (by decide : 1 ≤ 2) le_rfl hdelta hp hα0
  · exact prop_algo_properties_c_featAlphaLow hg hP hsigma (by decide : 1 ≤ 2) le_rfl hdelta hp hα0

end WorstCaseBounds

section Complexity

/-- Arithmetic operation count for a single Phase A invocation of `FEAT` (sorting $K$ gains
for each of $N$ users plus `featBisectionSteps delta` bisection checks of cost $N K$). -/
noncomputable def featPhaseAOps (delta : ℝ) (N K : ℕ) : ℕ :=
  N * (K * Nat.clog 2 (K + 2)) + featBisectionSteps delta * (N * K)

/-- Arithmetic operation count for a single Phase B invocation of `FEAT`. -/
def featPhaseBOps (N K : ℕ) : ℕ :=
  N * K

/-- Arithmetic operation count for a single Phase C invocation of `FEAT`. -/
def featPhaseCOps (N K : ℕ) : ℕ :=
  N * K + N * Nat.clog 2 (N + 2)

/-- Total arithmetic operation count of `FEAT` across all executed outer iterations. -/
noncomputable def featTotalOps {N K : ℕ} (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : ℕ :=
  featOuterSteps g Pbar sigmaSq delta beta *
    (featPhaseAOps delta N K + featPhaseBOps N K + featPhaseCOps N K)

/-- Explicit non-asymptotic $O(N K^2 \log K)$ upper bound on the total operation count of `FEAT`
when $1 \le N \le K$. -/
theorem featTotalOps_le {N K : ℕ} (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (hN : 1 ≤ N) (hNK : N ≤ K) :
    featTotalOps g Pbar sigmaSq delta beta ≤
      2 * (featBisectionSteps delta + 4) * N * K ^ 2 * (Nat.clog 2 (K + 2) + 1) := by
  unfold featTotalOps featPhaseAOps featPhaseBOps featPhaseCOps
  have houter : featOuterSteps g Pbar sigmaSq delta beta ≤ 2 * K := by
    have h := feat_outerSteps_le g Pbar sigmaSq delta beta
    omega
  have hclog_le : Nat.clog 2 (N + 2) ≤ Nat.clog 2 (K + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hterm1 : N * (K * Nat.clog 2 (K + 2)) ≤ N * K * (Nat.clog 2 (K + 2) + 1) := by
    calc N * (K * Nat.clog 2 (K + 2)) = N * K * Nat.clog 2 (K + 2) := by ring
      _ ≤ N * K * (Nat.clog 2 (K + 2) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hterm2 : featBisectionSteps delta * (N * K) ≤
      featBisectionSteps delta * (N * K * (Nat.clog 2 (K + 2) + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hterm3 : N * K ≤ N * K * (Nat.clog 2 (K + 2) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hterm4 : N * Nat.clog 2 (N + 2) ≤ N * K * (Nat.clog 2 (K + 2) + 1) := by
    have hmul4 : Nat.clog 2 (N + 2) ≤ K * (Nat.clog 2 (K + 2) + 1) := by
      have h := Nat.mul_le_mul (by omega : 1 ≤ K) (hclog_le.trans (Nat.le_succ _))
      simpa using h
    calc N * Nat.clog 2 (N + 2) ≤ N * (K * (Nat.clog 2 (K + 2) + 1)) :=
          Nat.mul_le_mul_left _ hmul4
      _ = N * K * (Nat.clog 2 (K + 2) + 1) := by ring
  have hround : N * (K * Nat.clog 2 (K + 2)) + featBisectionSteps delta * (N * K) +
      N * K + (N * K + N * Nat.clog 2 (N + 2)) ≤
      (featBisectionSteps delta + 4) * (N * K * (Nat.clog 2 (K + 2) + 1)) := by
    have h1234 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3)
      (Nat.add_le_add hterm3 hterm4)
    calc N * (K * Nat.clog 2 (K + 2)) + featBisectionSteps delta * (N * K) +
          N * K + (N * K + N * Nat.clog 2 (N + 2))
        ≤ N * K * (Nat.clog 2 (K + 2) + 1) +
            featBisectionSteps delta * (N * K * (Nat.clog 2 (K + 2) + 1)) +
            N * K * (Nat.clog 2 (K + 2) + 1) +
            (N * K * (Nat.clog 2 (K + 2) + 1) + N * K * (Nat.clog 2 (K + 2) + 1)) := h1234
      _ = (featBisectionSteps delta + 4) * (N * K * (Nat.clog 2 (K + 2) + 1)) := by ring
  calc featOuterSteps g Pbar sigmaSq delta beta *
        (N * (K * Nat.clog 2 (K + 2)) + featBisectionSteps delta * (N * K) +
          N * K + (N * K + N * Nat.clog 2 (N + 2)))
      ≤ (2 * K) * ((featBisectionSteps delta + 4) * (N * K * (Nat.clog 2 (K + 2) + 1))) :=
        Nat.mul_le_mul houter hround
    _ = 2 * (featBisectionSteps delta + 4) * N * K ^ 2 * (Nat.clog 2 (K + 2) + 1) := by ring

private lemma two_pow_clog_sub_one_lt (n : ℕ) (hn : 1 < n) : 2 ^ (Nat.clog 2 n - 1) < n := by
  by_cases hc : Nat.clog 2 n = 0
  · simp [hc, hn]
  · exact lt_of_not_ge fun hle ↦ by
      have hclog := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega

private lemma clog_two_add_two_le_log {K : ℕ} (hK : 4 ≤ K) :
    (Nat.clog 2 (K + 2) + 1 : ℝ) ≤ 6 * Real.log (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by norm_num at hexp ⊢; linarith)
    rw [Real.log_pow] at hlog4
    push_cast at hlog4
    linarith
  have hlogK_ge_one : (1 : ℝ) ≤ Real.log (K : ℝ) := by
    have h4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hlog4 : Real.log 4 ≤ Real.log (K : ℝ) := Real.log_le_log (by norm_num) h4
    have h4_eq : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      push_cast
      ring
    linarith
  have hclog_bound : (Nat.clog 2 (K + 2) : ℝ) ≤ 4 * Real.log (K : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (K + 2)) with hc0 | hc_pos
    · rw [hc0, Nat.cast_zero]
      linarith
    · have hlt_pow : 2 ^ (Nat.clog 2 (K + 2) - 1) < K + 2 :=
        two_pow_clog_sub_one_lt (K + 2) (by omega)
      have hle_K2 : K + 2 ≤ K ^ 2 := by nlinarith
      have hpow_le : ((2 : ℝ) ^ (Nat.clog 2 (K + 2) - 1)) ≤ (K : ℝ) ^ 2 := by
        exact_mod_cast hlt_pow.le.trans hle_K2
      have hlog_pow := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      push_cast at hlog_pow
      have hcast : ((Nat.clog 2 (K + 2) - 1 : ℕ) : ℝ) = (Nat.clog 2 (K + 2) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 (K + 2)), Nat.cast_one]
      rw [hcast] at hlog_pow
      have hmul_half : ((Nat.clog 2 (K + 2) : ℝ) - 1) * (1 / 2) ≤
          ((Nat.clog 2 (K + 2) : ℝ) - 1) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_left hlog2_ge
        have : (1 : ℝ) ≤ Nat.clog 2 (K + 2) := by exact_mod_cast hc_pos
        linarith
      linarith
  linarith

/-- Asymptotic complexity of `FEAT` (`Proposition 3`, `\label{prop:complexity}` of
`arXiv:2206.10211v1`): for fixed tolerance $\delta > 0$ and any family of instances with
$1 \le N(K) \le K$, the total operation count of `FEAT` is $O(N K^2 \log(K))$. -/
theorem prop_complexity_isBigO {delta : ℝ} (N : ℕ → ℕ)
    (g : ∀ K : ℕ, Fin (N K) → Fin K → ℝ)
    (Pbar : ∀ K : ℕ, Fin (N K) → ℝ)
    (sigmaSq beta : ℕ → ℝ)
    (hNK : ∀ᶠ K in Filter.atTop, 1 ≤ N K ∧ N K ≤ K) :
    (fun K ↦ (featTotalOps (g K) (Pbar K) (sigmaSq K) delta (beta K) : ℝ))
      =O[Filter.atTop]
    (fun K ↦ (N K : ℝ) * (K : ℝ) ^ 2 * Real.log (K : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨12 * (featBisectionSteps delta + 4 : ℝ), ?_⟩
  filter_upwards [hNK, Filter.eventually_ge_atTop 4] with K ⟨hN1, hNK_K⟩ hK4
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hN_nonneg : (0 : ℝ) ≤ N K := Nat.cast_nonneg _
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hrhs_nonneg : 0 ≤ (N K : ℝ) * (K : ℝ) ^ 2 * Real.log (K : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  have hops_le : (featTotalOps (g K) (Pbar K) (sigmaSq K) delta (beta K) : ℝ) ≤
      2 * (featBisectionSteps delta + 4 : ℝ) * (N K : ℝ) * (K : ℝ) ^ 2 *
        (Nat.clog 2 (K + 2) + 1 : ℝ) := by
    exact_mod_cast featTotalOps_le (g K) (Pbar K) (sigmaSq K) delta (beta K) hN1 hNK_K
  have hclog := clog_two_add_two_le_log hK4
  have hfac_nonneg : 0 ≤ 2 * (featBisectionSteps delta + 4 : ℝ) * (N K : ℝ) * (K : ℝ) ^ 2 := by
    positivity
  calc (featTotalOps (g K) (Pbar K) (sigmaSq K) delta (beta K) : ℝ)
      ≤ 2 * (featBisectionSteps delta + 4 : ℝ) * (N K : ℝ) * (K : ℝ) ^ 2 *
          (Nat.clog 2 (K + 2) + 1 : ℝ) := hops_le
    _ ≤ 2 * (featBisectionSteps delta + 4 : ℝ) * (N K : ℝ) * (K : ℝ) ^ 2 *
          (6 * Real.log (K : ℝ)) := mul_le_mul_of_nonneg_left hclog hfac_nonneg
    _ = 12 * (featBisectionSteps delta + 4 : ℝ) *
          ((N K : ℝ) * (K : ℝ) ^ 2 * Real.log (K : ℝ)) := by ring

end Complexity

end Papers.arxiv_2206_10211
