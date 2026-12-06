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

public import Papers.arxiv_2206_10211.Properties

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Proposition 2(c) (Unscaled) and Proposition 2(a),(c) at `featAlphaLast`

Formal counterexamples demonstrating:
1. The unscaled upper bound
   $$\frac{\max_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}{\min_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}
     \le \frac{\Theta_{\max}}
       {\sigma^2 \log_2\left(1 + \frac{\alpha^*_1 \Theta_{\min}}{\sigma^2}\right)}$$
   stated in `Proposition 2(c)` (`arxiv.tex:396` of `arXiv:2206.10211v1`) is false without
   the $\ln 2$ normalization factor in the denominator.
2. When $\alpha^*_1$ is taken literally as the final bisection midpoint `featAlphaLast` (which may
   be rejected in Step A.2 of Algorithm 1) rather than the guaranteed feasible lower threshold
   `featAlphaLow`, both `Proposition 2(a)` and `Proposition 2(c)` (even with the $\ln 2$ repair)
   fail on concrete $N = 2, K = 2$ instances.

## Main declarations

- `Papers.«arxiv-2206.10211».errataCounterexampleG`,
  `Papers.«arxiv-2206.10211».errataCounterexamplePbar`,
  `Papers.«arxiv-2206.10211».errataCounterexampleP`: symmetric two-user, two-carrier instance
  with $g_i^k = 1$, $\overline{P}_i = 1/5$, $\sigma^2 = 1$, $\delta = 1/4$, $\beta = 1/2$, and its
  `FEAT` water-filling power allocation.
- `Papers.«arxiv-2206.10211».prop_algo_properties_c_unscaled_counterexample`: proof that all
  standing and local hypotheses of `Proposition 2(c)` hold while the unscaled upper bound fails
  ($1 > \Theta_{\max} / (\sigma^2 \log_2(1 + \underline{\alpha}_1 \Theta_{\min} / \sigma^2))$).
- `Papers.«arxiv-2206.10211».prop_algo_properties_a_featAlphaLast_counterexample`,
  `Papers.«arxiv-2206.10211».prop_algo_properties_c_featAlphaLast_counterexample`: concrete
  $N = 2, K = 2$ counterexamples refuting `Proposition 2(a)` and `Proposition 2(c)` (with $\ln 2$)
  at `featAlphaLast`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Proposition 2 (`arxiv.tex:386–399, 456–461`):
  `prop_algo_properties_c_unscaled_counterexample`,
  `prop_algo_properties_a_featAlphaLast_counterexample`,
  `prop_algo_properties_c_featAlphaLast_counterexample`. See `README.md#formalization-notes` and
  `Papers.«arxiv-2206.10211».prop_algo_properties_a`–`c` for the sharp repaired bounds.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section Counterexample

/-- Channel gains $g_i^k = 1$ for the $N = 2, K = 2$ counterexample instance. -/
def errataCounterexampleG : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Power budgets $\overline{P}_i = 1/5$ for the $N = 2, K = 2$ counterexample instance. -/
noncomputable def errataCounterexamplePbar : Fin 2 → ℝ := fun _ ↦ 1 / 5

/-- Water-filling power profile on the `FEAT` carrier subsets for the counterexample instance. -/
noncomputable def errataCounterexampleP : Fin 2 → Fin 2 → ℝ := fun i k ↦
  if k ∈ featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i then
    1 / 5
  else
    0

private lemma normGain_errataCounterexampleG (n k : Fin 2) :
    normGain errataCounterexampleG n k = 1 := by
  rw [normGain_def]
  unfold errataCounterexampleG
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro _ _
      exact le_rfl
    · exact Finset.le_sup' (fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ 0)
  rw [hsup, div_one]

private lemma three_fourths_le_errata_alphaLow :
    3 / 4 ≤ featAlphaLow errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) := by
  have hg : ∀ n k, 0 < errataCounterexampleG n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < errataCounterexamplePbar n := fun _ ↦ by
    unfold errataCounterexamplePbar; norm_num
  rw [feat_alphaLow_eq_bisection hg hP zero_lt_one (by decide) le_rfl]
  have hsteps_ge : 3 ≤ Nat.clog 2 (Nat.ceil (1 / (1 / 4 : ℝ))) + 1 := by
    have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [hceil]
    have hclog : 2 ≤ Nat.clog 2 4 := by decide
    omega
  rcases featBisection_lo_ge_of_all_one 2 (normGain errataCounterexampleG)
      Finset.univ (List.finRange 2) (by norm_num : (0 : ℝ) < 1 / 4)
      (by simp) normGain_errataCounterexampleG with h1 | h2
  · linarith
  · have hpow_le :
        (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / (1 / 4 : ℝ))) + 1) :=
      pow_le_pow_right₀ one_le_two hsteps_ge
    have hdiv_le :
        (1 : ℝ) / (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / (1 / 4 : ℝ))) + 1) ≤ 1 / 8 := by
      have hpos8 : (0 : ℝ) < 8 := by norm_num
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / (1 / 4 : ℝ))) + 1) := by linarith
      exact one_div_le_one_div_of_le hpos8 h8
    linarith

private lemma errata_carrier_card_eq_one (i : Fin 2) :
    (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i).card = 1 := by
  have hg : ∀ n k, 0 < errataCounterexampleG n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < errataCounterexamplePbar n := fun _ ↦ by
    unfold errataCounterexamplePbar; norm_num
  obtain ⟨hqual, _⟩ := feat_iter1_carrier_quality
    (Pbar := errataCounterexamplePbar) (sigmaSq := 1) (delta := 1 / 4) (beta := 1 / 2)
    hg hP zero_lt_one (by decide) le_rfl (by norm_num)
  have hpos0 :
      1 ≤
        (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 0).card := by
    obtain ⟨k, hk, _⟩ := hqual 0
    exact Finset.card_pos.mpr ⟨k, hk⟩
  have hpos1 :
      1 ≤
        (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 1).card := by
    obtain ⟨k, hk, _⟩ := hqual 1
    exact Finset.card_pos.mpr ⟨k, hk⟩
  have hdisj : Disjoint
      (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 0)
      (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 1) :=
    feat_carriers_pairwiseDisjoint errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2)
      (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2)) (by decide)
  have hunion_le :
      (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 0 ∪
        featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 1).card ≤
        2 := by
    calc (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 0 ∪
          featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) 1).card
        ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
      _ = 2 := Fintype.card_fin 2
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> omega

/-- Explicit counterexample refuting the unscaled upper bound in `Proposition 2(c)`
(`arxiv.tex:396` of `arXiv:2206.10211v1`): on the symmetric
two-user, two-carrier instance with $g_i^k = 1$, $\overline{P}_i = 1/5$, $\sigma^2 = 1$,
$\delta = 1/4$, and $\beta = 1/2$, all standing and local hypotheses of `Proposition 2(c)` hold
(including `IsSubsetWaterfilling` on the `FEAT` carrier sets and
$0 < \underline{\alpha}_1 \le 1$), yet
$$\frac{\max_i u_i(\mathbf{p})}{\min_i u_i(\mathbf{p})} = 1 >
  \frac{\Theta_{\max}}
    {\sigma^2 \log_2\left(1 + \frac{\underline{\alpha}_1 \Theta_{\min}}{\sigma^2}\right)}.$$ -/
theorem prop_algo_properties_c_unscaled_counterexample :
    let g := errataCounterexampleG
    let Pbar := errataCounterexamplePbar
    let sigmaSq : ℝ := 1
    let delta : ℝ := 1 / 4
    let beta : ℝ := 1 / 2
    let p := errataCounterexampleP
    let alpha := featAlphaLow g Pbar sigmaSq delta beta
    (∀ n k, 0 < g n k) ∧
    (∀ n, 0 < Pbar n) ∧
    0 < sigmaSq ∧
    0 < delta ∧
    0 < alpha ∧
    alpha ≤ featAlphaLow g Pbar sigmaSq delta beta ∧
    (∀ i : Fin 2,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (featCarriers g Pbar sigmaSq delta beta i) (p i)) ∧
    thetaMax g Pbar /
        (sigmaSq * Real.logb 2 (1 + alpha * thetaMin g Pbar / sigmaSq)) <
      Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
        Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) := by
  dsimp only
  have hg : ∀ n k, 0 < errataCounterexampleG n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < errataCounterexamplePbar n := fun _ ↦ by
    unfold errataCounterexamplePbar; norm_num
  have halpha_lo : 3 / 4 ≤
      featAlphaLow errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) :=
    three_fourths_le_errata_alphaLow
  have halpha_pos : 0 <
      featAlphaLow errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) := by
    linarith
  have hwf : ∀ i : Fin 2,
      IsSubsetWaterfilling (errataCounterexampleG i) (errataCounterexamplePbar i) 1
        (featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i)
        (errataCounterexampleP i) := by
    intro i
    obtain ⟨kᵢ, hkᵢ⟩ := Finset.card_eq_one.mp (errata_carrier_card_eq_one i)
    rw [isSubsetWaterfilling_def]
    refine ⟨?_, 5 / 6, by norm_num, fun k hkL ↦ ?_⟩
    · rw [mem_subsetBudgetSet_iff]
      refine ⟨fun k ↦ by dsimp [errataCounterexampleP]; split_ifs <;> norm_num,
        fun k hk_not ↦ by
          dsimp [errataCounterexampleP]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_not, ?_⟩
      dsimp [errataCounterexampleP, errataCounterexamplePbar]
      rw [hkᵢ, Finset.sum_singleton]
      simp
    · rw [hkᵢ, Finset.mem_singleton] at hkL
      subst hkL
      have hmem :
          k ∈ featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i := by
        rw [hkᵢ]; exact Finset.mem_singleton_self k
      dsimp [errataCounterexampleP, errataCounterexampleG]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
      norm_num
  have hutil_eq : ∀ i : Fin 2,
      macUtility errataCounterexampleG 1 errataCounterexampleP i = Real.logb 2 (6 / 5) := by
    intro i
    obtain ⟨kᵢ, hkᵢ⟩ := Finset.card_eq_one.mp (errata_carrier_card_eq_one i)
    have hpw := feat_carriers_pairwiseDisjoint errataCounterexampleG errataCounterexamplePbar
      1 (1 / 4) (1 / 2)
    rw [macUtility_def, Finset.sum_eq_single kᵢ]
    · have hkᵢ_mem :
          kᵢ ∈
            featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i := by
        rw [hkᵢ]; exact Finset.mem_singleton_self kᵢ
      have hsum0 :
          ∑ m ∈ Finset.univ.erase i,
            errataCounterexampleG m kᵢ * errataCounterexampleP m kᵢ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmi : m ≠ i := Finset.ne_of_mem_erase hm
        have hnot_m :
            kᵢ ∉
              featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) m :=
          Finset.disjoint_left.mp (hpw (Set.mem_univ i) (Set.mem_univ m) hmi.symm) hkᵢ_mem
        dsimp [errataCounterexampleP]
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot_m, mul_zero]
      rw [hsum0, add_zero]
      dsimp [errataCounterexampleP, errataCounterexampleG]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hkᵢ_mem hnot]
      norm_num
    · intro k _ hkne
      have hnot_i :
          k ∉
            featCarriers errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) i := by
        rw [hkᵢ, Finset.mem_singleton]; exact hkne
      dsimp [errataCounterexampleP, errataCounterexampleG]
      rw [ite_eq_right_iff.mpr fun hk ↦ absurd hk hnot_i]
      norm_num
    · intro hnot
      exact absurd (Finset.mem_univ kᵢ) hnot
  have hlog_pos : 0 < Real.logb 2 (6 / 5) := Real.logb_pos one_lt_two (by norm_num)
  have hsup_eq :
      Finset.univ.sup' Finset.univ_nonempty
        (macUtility errataCounterexampleG 1 errataCounterexampleP) = Real.logb 2 (6 / 5) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact (hutil_eq i).le
    · rw [← hutil_eq 0]
      exact Finset.le_sup'
        (macUtility errataCounterexampleG 1 errataCounterexampleP) (Finset.mem_univ 0)
  have hinf_eq :
      Finset.univ.inf' Finset.univ_nonempty
        (macUtility errataCounterexampleG 1 errataCounterexampleP) = Real.logb 2 (6 / 5) := by
    apply le_antisymm
    · rw [← hutil_eq 0]
      exact Finset.inf'_le
        (macUtility errataCounterexampleG 1 errataCounterexampleP) (Finset.mem_univ 0)
    · rw [Finset.le_inf'_iff]
      intro i _
      exact (hutil_eq i).ge
  have hratio_eq :
      Finset.univ.sup' Finset.univ_nonempty
          (macUtility errataCounterexampleG 1 errataCounterexampleP) /
        Finset.univ.inf' Finset.univ_nonempty
          (macUtility errataCounterexampleG 1 errataCounterexampleP) = 1 := by
    rw [hsup_eq, hinf_eq, div_self hlog_pos.ne']
  have htmax_eq : thetaMax errataCounterexampleG errataCounterexamplePbar = 1 / 5 := by
    rw [thetaMax_def]
    unfold errataCounterexampleG errataCounterexamplePbar
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) ≤ 1 := by
        rw [Finset.sup'_le_iff]
        intro _ _
        exact le_rfl
      linarith
    · have h0 : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) :=
        Finset.le_sup' (fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ 0)
      have h1 : (1 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 2 ↦ (1 / 5 : ℝ) *
              Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ))) :=
        Finset.le_sup'
          (fun i : Fin 2 ↦ (1 / 5 : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)))
          (Finset.mem_univ 0)
      linarith
  have htmin_eq : thetaMin errataCounterexampleG errataCounterexamplePbar = 1 / 5 := by
    rw [thetaMin_def]
    unfold errataCounterexampleG errataCounterexamplePbar
    apply le_antisymm
    · have h0 : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) ≤ 1 := by
        rw [Finset.sup'_le_iff]
        intro _ _
        exact le_rfl
      have h1 : Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin 2 ↦ (1 / 5 : ℝ) *
              Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ))) ≤
          (1 / 5 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) :=
        Finset.inf'_le
          (fun i : Fin 2 ↦ (1 / 5 : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)))
          (Finset.mem_univ 0)
      linarith
    · rw [Finset.le_inf'_iff]
      intro i _
      have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) :=
        Finset.le_sup' (fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ 0)
      linarith
  have hlog_den_gt :
      1 / 5 <
        Real.logb 2
          (1 + featAlphaLow errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) *
            thetaMin errataCounterexampleG errataCounterexamplePbar / 1) := by
    rw [htmin_eq, div_one]
    have harg_ge :
        (23 / 20 : ℝ) ≤
          1 + featAlphaLow errataCounterexampleG errataCounterexamplePbar 1 (1 / 4) (1 / 2) *
            (1 / 5) := by
      linarith
    have hpow_gt : (1 : ℝ) < Real.logb 2 ((23 / 20 : ℝ) ^ 5) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num)
    rw [Real.logb_pow] at hpow_gt
    push_cast at hpow_gt
    have h1 : (1 / 5 : ℝ) < Real.logb 2 (23 / 20) := by linarith
    exact h1.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) harg_ge)
  refine ⟨hg, hP, zero_lt_one, by norm_num, halpha_pos, le_rfl, hwf, ?_⟩
  rw [hratio_eq, htmax_eq, one_mul, div_lt_one (by linarith)]
  exact hlog_den_gt

private lemma singleton_partition_of_two_carriers {g : Fin 2 → Fin 2 → ℝ} {Pbar : Fin 2 → ℝ}
    {sigmaSq delta beta : ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq) (hdelta : 0 < delta) :
    ∃ k₀ k₁ : Fin 2, k₀ ≠ k₁ ∧
      featCarriers g Pbar sigmaSq delta beta 0 = {k₀} ∧
      featCarriers g Pbar sigmaSq delta beta 1 = {k₁} := by
  obtain ⟨hqual, _⟩ := feat_iter1_carrier_quality
    (Pbar := Pbar) (sigmaSq := sigmaSq) (delta := delta) (beta := beta)
    hg hP hsigma (by decide) le_rfl hdelta
  obtain ⟨k₀, hk₀, _⟩ := hqual 0
  obtain ⟨k₁, hk₁, _⟩ := hqual 1
  have hdisj := feat_carriers_pairwiseDisjoint g Pbar sigmaSq delta beta
    (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2)) (by decide)
  have hne : k₀ ≠ k₁ := fun h ↦ Finset.disjoint_left.mp hdisj hk₀ (h ▸ hk₁)
  have h0_eq : featCarriers g Pbar sigmaSq delta beta 0 = {k₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hk₀, fun k hk ↦ ?_⟩
    have hnk1 : k ≠ k₁ := fun h ↦ Finset.disjoint_left.mp hdisj hk (h ▸ hk₁)
    fin_cases k <;> fin_cases k₀ <;> fin_cases k₁ <;> simp_all
  have h1_eq : featCarriers g Pbar sigmaSq delta beta 1 = {k₁} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hk₁, fun k hk ↦ ?_⟩
    have hnk0 : k ≠ k₀ := fun h ↦ Finset.disjoint_left.mp hdisj hk₀ (h ▸ hk)
    fin_cases k <;> fin_cases k₀ <;> fin_cases k₁ <;> simp_all
  exact ⟨k₀, k₁, hne, h0_eq, h1_eq⟩

/-- Explicit counterexample showing `Proposition 2(a)` fails when evaluated at the final bisection
midpoint `featAlphaLast` ($\alpha^*_1$) rather than the guaranteed feasible lower bound
`featAlphaLow` ($\underline{\alpha}_1$): on $N = 2, K = 2$ with $g_i = (1, 1/1000)$,
$\overline{P}_i = 1$, $\sigma^2 = 1$, $\delta = 1/4$, $\beta = 1/2$, we have
$\alpha^*_1 = 1/8 > 0$, yet the `FEAT` profile is not an $(\Omega(\alpha^*_1) - 1)$-Nash
equilibrium. -/
theorem prop_algo_properties_a_featAlphaLast_counterexample :
    let g : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 1 / 1000
    let Pbar : Fin 2 → ℝ := fun _ ↦ 1
    let sigmaSq : ℝ := 1
    let delta : ℝ := 1 / 4
    let beta : ℝ := 1 / 2
    let p : Fin 2 → Fin 2 → ℝ := fun i k ↦
      if k ∈ featCarriers g Pbar sigmaSq delta beta i then Pbar i else 0
    let alphaLast := featAlphaLast g Pbar sigmaSq delta beta
    (∀ n k, 0 < g n k) ∧
    (∀ n, 0 < Pbar n) ∧
    0 < sigmaSq ∧
    0 < delta ∧
    0 < beta ∧ beta < 1 ∧
    0 < alphaLast ∧ alphaLast ≤ 1 ∧
    (∀ i : Fin 2,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (featCarriers g Pbar sigmaSq delta beta i) (p i)) ∧
    ¬ IsMulEpsNashEquilibriumOn (powerBudgetSet Pbar) (fun n q ↦ macUtility g sigmaSq q n)
        (featOmega g Pbar sigmaSq alphaLast - 1) p := by
  intro g Pbar sigmaSq delta beta p alphaLast
  have hg : ∀ n k, 0 < g n k := fun _ k ↦ by fin_cases k <;> norm_num [g]
  have hP : ∀ n, 0 < Pbar n := fun _ ↦ zero_lt_one
  have hsigma : 0 < sigmaSq := zero_lt_one
  have hdelta : 0 < delta := by norm_num [delta]
  have hnorm : ∀ n : Fin 2, normGain g n 0 = 1 ∧ normGain g n 1 = 1 / 1000 := by
    intro n
    have hsup : Finset.univ.sup' Finset.univ_nonempty (g n) = 1 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro k _
        fin_cases k <;> norm_num [g]
      · exact Finset.le_sup' (g n) (Finset.mem_univ 0)
    constructor
    · rw [normGain_def, hsup]; norm_num [g]
    · rw [normGain_def, hsup]; norm_num [g]
  have hgc_lt : ∀ (alpha : ℝ), 1 / 1000 < alpha →
      ∀ u ∈ List.finRange 2, goodCarrierCount (normGain g) Finset.univ alpha u < 2 := by
    intro alpha hα u _
    have hle := goodCarrierCount_le_card_of_subset (normGain g)
      (avail₀ := Finset.univ) (avail := {1}) (alpha := alpha) (u := u) fun k _ hk ↦ by
        fin_cases k
        · decide
        · have h1 := (hnorm u).2
          change alpha ≤ normGain g u 1 at hk
          linarith
    have hcard : (Finset.univ \ ({1} : Finset (Fin 2))).card = 1 := by decide
    omega
  have h12 : featTryThreshold 2 (normGain g) Finset.univ (List.finRange 2) (1 / 2) = none :=
    featTryThreshold_eq_none_of_forall_lt (by decide) (hgc_lt (1 / 2) (by norm_num))
  have h14 : featTryThreshold 2 (normGain g) Finset.univ (List.finRange 2) (1 / 4) = none :=
    featTryThreshold_eq_none_of_forall_lt (by decide) (hgc_lt (1 / 4) (by norm_num))
  have h18 : featTryThreshold 2 (normGain g) Finset.univ (List.finRange 2) (1 / 8) = none :=
    featTryThreshold_eq_none_of_forall_lt (by decide) (hgc_lt (1 / 8) (by norm_num))
  have hbis :=
    featBisection_eq_of_none_three 2 (normGain g) Finset.univ (List.finRange 2) h12 h14 h18
  have hlast_eq : alphaLast = 1 / 8 := by
    dsimp only [alphaLast]
    rw [feat_alphaLast_eq_bisection hg hP hsigma (by decide) le_rfl]
    change (featBisection 2 (normGain g) Finset.univ (List.finRange 2) (1 / 4)).2.1 = 1 / 8
    rw [hbis]
  obtain ⟨k₀, k₁, hne_k, hL0, hL1⟩ :=
    singleton_partition_of_two_carriers (Pbar := Pbar) (sigmaSq := sigmaSq) (delta := delta)
      (beta := beta) hg hP hsigma hdelta
  have hwf : ∀ i : Fin 2, IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
      (featCarriers g Pbar sigmaSq delta beta i) (p i) := by
    intro i
    have hmem_k : ∃ kᵢ : Fin 2, featCarriers g Pbar sigmaSq delta beta i = {kᵢ} := by
      fin_cases i
      · exact ⟨k₀, hL0⟩
      · exact ⟨k₁, hL1⟩
    obtain ⟨kᵢ, hkᵢ⟩ := hmem_k
    rw [isSubsetWaterfilling_def]
    refine ⟨mem_subsetBudgetSet_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩,
      1 / (1 + 1 / g i kᵢ), by positivity, fun k hk ↦ ?_⟩
    · dsimp [p]; split_ifs <;> norm_num
    · dsimp [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    · dsimp [p, Pbar]
      rw [hkᵢ, Finset.sum_singleton, ite_eq_left_iff.mpr
        (fun h ↦ absurd (hkᵢ ▸ Finset.mem_singleton_self kᵢ) h)]
    · rw [hkᵢ, Finset.mem_singleton] at hk
      subst hk
      have hmem : k ∈ featCarriers g Pbar sigmaSq delta beta i := by
        rw [hkᵢ]; exact Finset.mem_singleton_self k
      dsimp [p, Pbar]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, one_div_div]
      have hsimp : (1 + 1 / g i k) / 1 - 1 / (g i k / sigmaSq) = 1 := by
        simp only [sigmaSq, div_one]; ring
      rw [hsimp, max_eq_right zero_le_one]
  refine ⟨hg, hP, hsigma, hdelta, by norm_num, by norm_num, by rw [hlast_eq]; norm_num,
    by rw [hlast_eq]; norm_num, hwf, ?_⟩
  intro hne
  rw [isMulEpsNashEquilibriumOn_iff] at hne
  have h1 : 1 + (featOmega g Pbar sigmaSq alphaLast - 1) = featOmega g Pbar sigmaSq alphaLast := by
    ring
  have htmax : thetaMax g Pbar = 1 := by
    rw [thetaMax_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      dsimp only [Pbar]; rw [one_mul, Finset.sup'_le_iff]; intro k _
      fin_cases k <;> norm_num [g]
    · have h0 : (1 : ℝ) ≤ Pbar 0 * Finset.univ.sup' Finset.univ_nonempty (g 0) := by
        have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (g 0) := by
          simp [g]
        dsimp only [Pbar]; linarith
      exact h0.trans (Finset.le_sup' (fun i ↦ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i))
        (Finset.mem_univ 0))
  have htmin : thetaMin g Pbar = 1 := by
    rw [thetaMin_def]
    apply le_antisymm
    · have h0 : Pbar 0 * Finset.univ.sup' Finset.univ_nonempty (g 0) ≤ 1 := by
        have : Finset.univ.sup' Finset.univ_nonempty (g 0) ≤ 1 := by
          rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> norm_num [g]
        dsimp only [Pbar]; linarith
      exact (Finset.inf'_le (fun i ↦ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i))
        (Finset.mem_univ 0)).trans h0
    · rw [Finset.le_inf'_iff]; intro i _
      have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (g i) := by
        simp [g]
      dsimp only [Pbar]; linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by norm_num at hexp ⊢; linarith)
    rw [Real.log_pow] at hlog4
    push_cast at hlog4
    linarith
  have homega_eq : featOmega g Pbar sigmaSq alphaLast = 64 / Real.log 2 := by
    rw [featOmega_def, htmax, htmin, hlast_eq]
    dsimp only [sigmaSq]
    have : (1 : ℝ) + 1 / 1 = 2 := by norm_num
    rw [this]
    ring
  have hi_one : ∃ i₁ i₀ : Fin 2, i₁ ≠ i₀ ∧
      featCarriers g Pbar sigmaSq delta beta i₁ = {1} ∧
      featCarriers g Pbar sigmaSq delta beta i₀ = {0} := by
    fin_cases k₀ <;> fin_cases k₁
    · exact absurd rfl hne_k
    · exact ⟨1, 0, by decide, hL1, hL0⟩
    · exact ⟨0, 1, by decide, hL0, hL1⟩
    · exact absurd rfl hne_k
  obtain ⟨i₁, i₀, hi_ne, hLi1, hLi0⟩ := hi_one
  let q : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hq_mem : q ∈ powerBudgetSet Pbar i₁ := by
    rw [mem_powerBudgetSet_iff]
    refine ⟨fun k ↦ by dsimp [q]; split_ifs <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    simp [q, Pbar]
  have hdev := hne.2 i₁ q hq_mem
  rw [h1, homega_eq] at hdev
  have hu_eq : macUtility g sigmaSq p i₁ = Real.logb 2 (1001 / 1000) := by
    rw [macUtility_def, Fin.sum_univ_two]
    have h0_not : (0 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₁ := by
      rw [hLi1]; decide
    have h1_mem : (1 : Fin 2) ∈ featCarriers g Pbar sigmaSq delta beta i₁ := by
      rw [hLi1]; exact Finset.mem_singleton_self 1
    have h0_mem_other : (0 : Fin 2) ∈ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; exact Finset.mem_singleton_self 0
    have h1_not_other : (1 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; decide
    have herase : Finset.univ.erase i₁ = {i₀} := by
      fin_cases i₁ <;> fin_cases i₀ <;> first | exact absurd rfl hi_ne | decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton]
    dsimp [p]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_not,
      ite_eq_left_iff.mpr fun h ↦ absurd h1_mem h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1_not_other]
    norm_num [g, Pbar, sigmaSq]
  have hdev_eq : macUtility g sigmaSq (Function.update p i₁ q) i₁ = Real.logb 2 (3 / 2) := by
    rw [macUtility_def, Fin.sum_univ_two]
    have herase : Finset.univ.erase i₁ = {i₀} := by
      fin_cases i₁ <;> fin_cases i₀ <;> first | exact absurd rfl hi_ne | decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton, Function.update_of_ne hi_ne.symm]
    have h0_mem_other : (0 : Fin 2) ∈ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; exact Finset.mem_singleton_self 0
    have h1_not_other : (1 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; decide
    dsimp [p, q]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_mem_other h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1_not_other]
    norm_num [g, Pbar, sigmaSq]
  rw [hu_eq, hdev_eq] at hdev
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ub : Real.logb 2 (1001 / 1000) ≤ (1 / 1000) / Real.log 2 := by
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000)
    linarith
  have hdev_lb : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
    have hpow : (1 : ℝ) < Real.logb 2 ((3 / 2 : ℝ) ^ 2) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num)
    rw [Real.logb_pow] at hpow
    push_cast at hpow
    linarith
  have hmul_ub : (64 / Real.log 2) * Real.logb 2 (1001 / 1000) ≤ 256 / 1000 := by
    have h1 : (64 / Real.log 2) * Real.logb 2 (1001 / 1000) ≤
        (64 / Real.log 2) * ((1 / 1000) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have h2 : (64 / Real.log 2) * ((1 / 1000) / Real.log 2) =
        (64 / 1000) / (Real.log 2) ^ 2 := by ring
    have hsq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
    have h3 : (64 / 1000 : ℝ) / (Real.log 2) ^ 2 ≤ (64 / 1000) / (1 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    linarith
  linarith

/-- Explicit counterexample showing `Proposition 2(c)` (even with the $\ln 2$ denominator factor)
fails when evaluated at the final bisection midpoint `featAlphaLast` ($\alpha^*_1$) rather than
`featAlphaLow` ($\underline{\alpha}_1$), even when `0 < featAlphaLow`: on $N = 2, K = 2$ with
$g_i = (1, 1/4)$, $\overline{P}_i = 1/100$, $\sigma^2 = 1$, $\delta = 1/4$, $\beta = 1/2$, we have
$\underline{\alpha}_1 = 1/4 > 0$ and $\alpha^*_1 = 3/8$, yet the repaired Proposition 2(c) bound
fails at $\alpha^*_1$. -/
theorem prop_algo_properties_c_featAlphaLast_counterexample :
    let g : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 1 / 4
    let Pbar : Fin 2 → ℝ := fun _ ↦ 1 / 100
    let sigmaSq : ℝ := 1
    let delta : ℝ := 1 / 4
    let beta : ℝ := 1 / 2
    let p : Fin 2 → Fin 2 → ℝ := fun i k ↦
      if k ∈ featCarriers g Pbar sigmaSq delta beta i then Pbar i else 0
    let alphaLast := featAlphaLast g Pbar sigmaSq delta beta
    (∀ n k, 0 < g n k) ∧
    (∀ n, 0 < Pbar n) ∧
    0 < sigmaSq ∧
    0 < delta ∧
    0 < beta ∧ beta < 1 ∧
    0 < featAlphaLow g Pbar sigmaSq delta beta ∧
    0 < alphaLast ∧ alphaLast ≤ 1 ∧
    (∀ i : Fin 2,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (featCarriers g Pbar sigmaSq delta beta i) (p i)) ∧
    thetaMax g Pbar /
        (sigmaSq * Real.log 2 * Real.logb 2 (1 + alphaLast * thetaMin g Pbar / sigmaSq)) <
      Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
        Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) := by
  intro g Pbar sigmaSq delta beta p alphaLast
  have hg : ∀ n k, 0 < g n k := fun _ k ↦ by fin_cases k <;> norm_num [g]
  have hP : ∀ n, 0 < Pbar n := fun _ ↦ by norm_num [Pbar]
  have hsigma : 0 < sigmaSq := zero_lt_one
  have hdelta : 0 < delta := by norm_num [delta]
  have hnorm : ∀ n : Fin 2, normGain g n 0 = 1 ∧ normGain g n 1 = 1 / 4 := by
    intro n
    have hsup : Finset.univ.sup' Finset.univ_nonempty (g n) = 1 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> norm_num [g]
      · exact Finset.le_sup' (g n) (Finset.mem_univ 0)
    constructor
    · rw [normGain_def, hsup]; norm_num [g]
    · rw [normGain_def, hsup]; norm_num [g]
  have hgc_lt : ∀ (piCur : List (Fin 2)) (alpha : ℝ), 1 / 4 < alpha →
      ∀ u ∈ piCur, goodCarrierCount (normGain g) Finset.univ alpha u < 2 := by
    intro piCur alpha hα u _
    have hle := goodCarrierCount_le_card_of_subset (normGain g)
      (avail₀ := Finset.univ) (avail := {1}) (alpha := alpha) (u := u) fun k _ hk ↦ by
        fin_cases k
        · decide
        · have h1 := (hnorm u).2
          change alpha ≤ normGain g u 1 at hk
          linarith
    have hcard : (Finset.univ \ ({1} : Finset (Fin 2))).card = 1 := by decide
    omega
  have h12 : featTryThreshold 2 (normGain g) Finset.univ (List.finRange 2) (1 / 2) = none :=
    featTryThreshold_eq_none_of_forall_lt (by decide)
      (by simpa using hgc_lt (List.finRange 2) (1 / 2) (by norm_num))
  have h14_some :
      (featTryThreshold 2 (normGain g) Finset.univ (List.finRange 2) (1 / 4)).isSome := by
    refine featTryThreshold_isSome (by simp) fun u _ k _ ↦ ?_
    fin_cases k
    · have h0 := (hnorm u).1
      change (1 / 4 : ℝ) ≤ normGain g u 0
      linarith
    · have h1 := (hnorm u).2
      change (1 / 4 : ℝ) ≤ normGain g u 1
      linarith
  obtain ⟨pi', h14⟩ := Option.isSome_iff_exists.mp h14_some
  have hpi'_len : pi'.length = 2 := by
    have hperm := featTryThreshold_perm h14
    simpa using hperm.length_eq
  have hpi'_ne : pi' ≠ [] := by intro h; rw [h, List.length_nil] at hpi'_len; omega
  have h38 : featTryThreshold 2 (normGain g) Finset.univ pi' (3 / 8) = none :=
    featTryThreshold_eq_none_of_forall_lt hpi'_ne fun u hu ↦ by
      rw [hpi'_len]
      exact hgc_lt pi' (3 / 8) (by norm_num) u hu
  have hbis := featBisection_eq_of_none_some_none 2 (normGain g) Finset.univ (List.finRange 2) pi'
    h12 h14 h38
  have hlow_eq : featAlphaLow g Pbar sigmaSq delta beta = 1 / 4 := by
    rw [feat_alphaLow_eq_bisection hg hP hsigma (by decide) le_rfl]
    change (featBisection 2 (normGain g) Finset.univ (List.finRange 2) (1 / 4)).1 = 1 / 4
    rw [hbis]
  have hlast_eq : alphaLast = 3 / 8 := by
    dsimp only [alphaLast]
    rw [feat_alphaLast_eq_bisection hg hP hsigma (by decide) le_rfl]
    change (featBisection 2 (normGain g) Finset.univ (List.finRange 2) (1 / 4)).2.1 = 3 / 8
    rw [hbis]
  obtain ⟨k₀, k₁, hne_k, hL0, hL1⟩ :=
    singleton_partition_of_two_carriers (Pbar := Pbar) (sigmaSq := sigmaSq) (delta := delta)
      (beta := beta) hg hP hsigma hdelta
  have hwf : ∀ i : Fin 2, IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
      (featCarriers g Pbar sigmaSq delta beta i) (p i) := by
    intro i
    have hmem_k : ∃ kᵢ : Fin 2, featCarriers g Pbar sigmaSq delta beta i = {kᵢ} := by
      fin_cases i
      · exact ⟨k₀, hL0⟩
      · exact ⟨k₁, hL1⟩
    obtain ⟨kᵢ, hkᵢ⟩ := hmem_k
    rw [isSubsetWaterfilling_def]
    refine ⟨mem_subsetBudgetSet_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩,
      1 / (1 / 100 + 1 / g i kᵢ), by positivity, fun k hk ↦ ?_⟩
    · dsimp [p]; split_ifs <;> norm_num [Pbar]
    · dsimp [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    · dsimp [p, Pbar]
      rw [hkᵢ, Finset.sum_singleton, ite_eq_left_iff.mpr
        (fun h ↦ absurd (hkᵢ ▸ Finset.mem_singleton_self kᵢ) h)]
    · rw [hkᵢ, Finset.mem_singleton] at hk
      subst hk
      have hmem : k ∈ featCarriers g Pbar sigmaSq delta beta i := by
        rw [hkᵢ]; exact Finset.mem_singleton_self k
      dsimp [p, Pbar]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, one_div_div]
      have hsimp : (1 / 100 + 1 / g i k) / 1 - 1 / (g i k / sigmaSq) = 1 / 100 := by
        simp only [sigmaSq, div_one]; ring
      rw [hsimp, max_eq_right (by norm_num)]
  refine ⟨hg, hP, hsigma, hdelta, by norm_num, by norm_num, by rw [hlow_eq]; norm_num,
    by rw [hlast_eq]; norm_num, by rw [hlast_eq]; norm_num, hwf, ?_⟩
  have htmax : thetaMax g Pbar = 1 / 100 := by
    rw [thetaMax_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      dsimp only [Pbar]
      have hsub : Finset.univ.sup' Finset.univ_nonempty (g i) ≤ 1 := by
        rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> norm_num [g]
      linarith
    · have h0 : (1 / 100 : ℝ) ≤ Pbar 0 * Finset.univ.sup' Finset.univ_nonempty (g 0) := by
        have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (g 0) := by simp [g]
        dsimp [Pbar]
        linarith
      exact h0.trans (Finset.le_sup' (fun i ↦ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i))
        (Finset.mem_univ 0))
  have htmin : thetaMin g Pbar = 1 / 100 := by
    rw [thetaMin_def]
    apply le_antisymm
    · have h0 : Pbar 0 * Finset.univ.sup' Finset.univ_nonempty (g 0) ≤ 1 / 100 := by
        have : Finset.univ.sup' Finset.univ_nonempty (g 0) ≤ 1 := by
          rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> norm_num [g]
        dsimp [Pbar]
        linarith
      exact (Finset.inf'_le (fun i ↦ Pbar i * Finset.univ.sup' Finset.univ_nonempty (g i))
        (Finset.mem_univ 0)).trans h0
    · rw [Finset.le_inf'_iff]; intro i _
      have : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (g i) := by simp [g]
      dsimp [Pbar]
      linarith
  have hi_one : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧
      featCarriers g Pbar sigmaSq delta beta i₀ = {0} ∧
      featCarriers g Pbar sigmaSq delta beta i₁ = {1} := by
    fin_cases k₀ <;> fin_cases k₁
    · exact absurd rfl hne_k
    · exact ⟨0, 1, by decide, hL0, hL1⟩
    · exact ⟨1, 0, by decide, hL1, hL0⟩
    · exact absurd rfl hne_k
  obtain ⟨i₀, i₁, hi_ne, hLi0, hLi1⟩ := hi_one
  have hu0 : macUtility g sigmaSq p i₀ = Real.logb 2 (101 / 100) := by
    rw [macUtility_def, Fin.sum_univ_two]
    have h0_mem : (0 : Fin 2) ∈ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; exact Finset.mem_singleton_self 0
    have h1_not : (1 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; decide
    have h0_not_other : (0 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₁ := by
      rw [hLi1]; decide
    have herase : Finset.univ.erase i₀ = {i₁} := by
      fin_cases i₀ <;> fin_cases i₁ <;> first | exact absurd rfl hi_ne | decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton]
    dsimp [p]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1_not,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0_not_other]
    norm_num [g, Pbar, sigmaSq]
  have hu1 : macUtility g sigmaSq p i₁ = Real.logb 2 (401 / 400) := by
    rw [macUtility_def, Fin.sum_univ_two]
    have h0_not : (0 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₁ := by
      rw [hLi1]; decide
    have h1_mem : (1 : Fin 2) ∈ featCarriers g Pbar sigmaSq delta beta i₁ := by
      rw [hLi1]; exact Finset.mem_singleton_self 1
    have h1_not_other : (1 : Fin 2) ∉ featCarriers g Pbar sigmaSq delta beta i₀ := by
      rw [hLi0]; decide
    have herase : Finset.univ.erase i₁ = {i₀} := by
      fin_cases i₁ <;> fin_cases i₀ <;> first | exact absurd rfl hi_ne.symm | decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton]
    dsimp [p]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0_not,
      ite_eq_left_iff.mpr fun h ↦ absurd h1_mem h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1_not_other]
    norm_num [g, Pbar, sigmaSq]
  have hsup_ge : Real.logb 2 (101 / 100) ≤
      Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) := by
    rw [← hu0]
    exact Finset.le_sup' (macUtility g sigmaSq p) (Finset.mem_univ i₀)
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) ≤
      Real.logb 2 (401 / 400) := by
    rw [← hu1]
    exact Finset.inf'_le (macUtility g sigmaSq p) (Finset.mem_univ i₁)
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hi_cases : i = i₀ ∨ i = i₁ := by fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
    rcases hi_cases with rfl | rfl
    · rw [hu0]; exact Real.logb_pos one_lt_two (by norm_num)
    · rw [hu1]; exact Real.logb_pos one_lt_two (by norm_num)
  have hlog_den_pos : 0 < Real.log (803 / 800) := Real.log_pos (by norm_num)
  have hlog_401_pos : 0 < Real.log (401 / 400) := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlhs_eq : thetaMax g Pbar /
      (sigmaSq * Real.log 2 * Real.logb 2 (1 + alphaLast * thetaMin g Pbar / sigmaSq)) =
      (1 / 100) / Real.log (803 / 800) := by
    rw [htmax, htmin, hlast_eq]
    have harg : 1 + (3 / 8 : ℝ) * (1 / 100) / sigmaSq = 803 / 800 := by
      dsimp only [sigmaSq]; norm_num
    rw [harg]
    dsimp only [sigmaSq]
    rw [one_mul, Real.logb, mul_div_cancel₀ _ hlog2_ne]
  have hratio_eq : Real.logb 2 (101 / 100) / Real.logb 2 (401 / 400) =
      Real.log (101 / 100) / Real.log (401 / 400) := by
    rw [Real.logb, Real.logb, div_div_div_cancel_right₀ hlog2_ne]
  have hratio_le : Real.log (101 / 100) / Real.log (401 / 400) ≤
      Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) /
        Finset.univ.inf' Finset.univ_nonempty (macUtility g sigmaSq p) := by
    rw [← hratio_eq]
    have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (macUtility g sigmaSq p) :=
      (Real.logb_nonneg one_lt_two (by norm_num)).trans hsup_ge
    exact div_le_div₀ hsup_nonneg hsup_ge hinf_pos hinf_le
  have hstrict : (1 / 100 : ℝ) / Real.log (803 / 800) <
      Real.log (101 / 100) / Real.log (401 / 400) := by
    rw [div_lt_div_iff₀ hlog_den_pos hlog_401_pos]
    have h1 : (1 / 101 : ℝ) ≤ Real.log (101 / 100) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
      linarith
    have h2 : (3 / 803 : ℝ) ≤ Real.log (803 / 800) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 803 / 800)
      linarith
    have h3 : Real.log (401 / 400) ≤ 1 / 400 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 401 / 400)
      linarith
    have hprod_lhs : (1 / 100 : ℝ) * Real.log (401 / 400) ≤ 1 / 40000 := by linarith
    have hprod_rhs : (1 / 101 : ℝ) * (3 / 803) ≤ Real.log (101 / 100) * Real.log (803 / 800) :=
      mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith
  rw [hlhs_eq]
  exact hstrict.trans_le hratio_le

end Counterexample

end Papers.arxiv_2206_10211
