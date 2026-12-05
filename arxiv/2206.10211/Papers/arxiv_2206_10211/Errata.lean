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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Unscaled Fairness Bound in Proposition 2(c)

Formal counterexample demonstrating that the unscaled upper bound
$$\frac{\max_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}{\min_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}
  \le \frac{\Theta_{\max}}
    {\sigma^2 \log_2\left(1 + \frac{\alpha^*_1 \Theta_{\min}}{\sigma^2}\right)}$$
stated in `Proposition 2(c)` (`\label{prop:algo_properties}`, `arxiv.tex:396` of
`arXiv:2206.10211v1`) is false without the $\ln 2$ normalization factor in the denominator.

## Main declarations

- `Papers.«arxiv-2206.10211».errataCounterexampleG`,
  `Papers.«arxiv-2206.10211».errataCounterexamplePbar`,
  `Papers.«arxiv-2206.10211».errataCounterexampleP`: symmetric two-user, two-carrier instance
  with $g_i^k = 1$, $\overline{P}_i = 1/5$, $\sigma^2 = 1$, $\delta = 1/4$, $\beta = 1/2$, and its
  `FEAT` water-filling power allocation.
- `Papers.«arxiv-2206.10211».prop_algo_properties_c_unscaled_counterexample`: proof that all
  standing and local hypotheses of `Proposition 2(c)` hold while the unscaled upper bound fails
  ($1 > \Theta_{\max} / (\sigma^2 \log_2(1 + \underline{\alpha}_1 \Theta_{\min} / \sigma^2))$).

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Proposition 2(c) (`\label{prop:algo_properties}`, `arxiv.tex:396`) and proof step `arxiv.tex:458`:
  `prop_algo_properties_c_unscaled_counterexample`. See `README.md#formalization-notes` and
  `Papers.«arxiv-2206.10211».prop_algo_properties_c` for the repaired bound with $\ln 2$.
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
(`\label{prop:algo_properties}`, `arxiv.tex:396` of `arXiv:2206.10211v1`): on the symmetric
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

end Counterexample

end Papers.arxiv_2206_10211
