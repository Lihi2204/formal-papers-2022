module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.InteractionMatrices
public import Papers.arxiv_2211_17116.Bellman

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# From Policy Decay to Q-Function Decay

This module establishes the policy-to-$Q$ spatial decay lemma (`lem:policy-q`), bounding the value
and $Q$-function interaction matrices induced by a $(\nu, \mu)$-decay, $\sigma$-regular policy and
deriving the repaired fixed-point decay constant
$\nu'_{\mathrm{rep}} = \bar{r} \frac{4 - \gamma}{4 - 5\gamma}$.

## Main declarations

* `Papers.arxiv_2211_17116.NetworkMDP.valueInterMat_localValueFn_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.qInterMat_localQFn_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.qInterMat_localQFn_le_tsum`,
  `Papers.arxiv_2211_17116.NetworkMDP.isQDecay_localQFn`,
  `Papers.arxiv_2211_17116.nuPrimeRep`,
  `Papers.arxiv_2211_17116.NetworkMDP.isQDecay_localQFn_nuPrimeRep`,
  `Papers.arxiv_2211_17116.NetworkMDP.isQDecay_localQFn_nuPrimeRep_of_quarter`: series and
  $(\nu', \mu)$-decay bounds for local value and $Q$-functions induced by $(\nu, \mu)$-decay
  $\sigma$-regular policies (`lem:policy-q`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Appendix B / C.1 (, `\eqref{eq:bound_ZV}`, `\eqref{eq:bound_ZQ}`,
  `\eqref{eq:proof_policy_q_nuprime}`): `NetworkMDP.valueInterMat_localValueFn_le`,
  `NetworkMDP.qInterMat_localQFn_le`, `NetworkMDP.qInterMat_localQFn_le_tsum`,
  `NetworkMDP.isQDecay_localQFn`, `nuPrimeRep`.

## Formalization Notes

*  omits the column-sum bound on $C$ needed for $C$ to be $(1/2, \mu)$-decay
  and omits $\bar{r} I$ in $Z^{\mathbf{V}^\zeta}$, yielding $\frac{4 - \gamma}{4 - 5\gamma}$
  rather than $\frac{4 - 3\gamma}{4 - 5\gamma}$ (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

section MatrixOrderHelpers

private lemma matrix_mul_le_mul {V : Type*} [Fintype V] {A₁ A₂ B₁ B₂ : Matrix V V ℝ}
    (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hB₂ : ∀ i j, 0 ≤ B₂ i j)
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) (i j : V) :
    (A₁ * B₁) i j ≤ (A₂ * B₂) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hB₂_pos : 0 ≤ B₂ k j := hB₂ k j
  have hA₁_pos : 0 ≤ A₁ i k := hA₁ i k
  calc A₁ i k * B₁ k j ≤ A₁ i k * B₂ k j := mul_le_mul_of_nonneg_left (hB k j) hA₁_pos
    _ ≤ A₂ i k * B₂ k j := mul_le_mul_of_nonneg_right (hA i k) hB₂_pos

private lemma matrix_pow_le_pow {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hBnn : ∀ i j, 0 ≤ B i j) (hAB : ∀ i j, A i j ≤ B i j)
    (t : ℕ) (i j : V) : (A ^ t) i j ≤ (B ^ t) i j := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact matrix_mul_le_mul (Matrix.pow_apply_nonneg hAnn t) hBnn (fun r s ↦ ih r s) hAB i j

/-- Sum of `M.transTVMat i j` over `closedNhd G i` equals the full row sum. -/
lemma sum_closedNhd_transTVMat {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i : V)
    [DecidablePred (fun j : V ↦ j ∈ closedNhd G i)] :
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∈ closedNhd G i), M.transTVMat i j =
      ∑ j : V, M.transTVMat i j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∈ closedNhd G i)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬j ∈ closedNhd G i),
      M.transTVMat i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ M.transTVMat_eq_zero_of_notMem (Finset.mem_filter.mp hj).2
  rw [hzero, add_zero]

/-- Sufficient row-and-column weighted neighborhood bound ensuring `M.transTVMat` is
`(1 / 2, μ)`-decay. -/
lemma isDecayMatrix_transTVMat_of_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) {μ : ℝ} (hμ : 0 < μ)
    (hrow : ∀ i : V, ∑ j : V, (2 : ℝ) ^ μ * M.transTVMat i j ≤ 1 / 2)
    (hcol : ∀ j : V, ∑ i : V, (2 : ℝ) ^ μ * M.transTVMat i j ≤ 1 / 2) :
    IsDecayMatrix G (1 / 2) μ M.transTVMat := by
  classical
  refine ⟨by norm_num, hμ, M.transTVMat_nonneg, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine M.transTVMat_eq_zero_of_notMem fun hmem ↦ hnr ?_
    rw [← hopNhd_one_eq_closedNhd] at hmem
    exact reachable_of_mem_hopNhd hmem
  · calc ∑ j : V, M.transTVMat i j * ((G.dist i j : ℝ) + 1) ^ μ
        ≤ ∑ j : V, (2 : ℝ) ^ μ * M.transTVMat i j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hmem : j ∈ closedNhd G i
          · have hmem1 : j ∈ hopNhd G 1 i := by rwa [hopNhd_one_eq_closedNhd]
            have hd : (G.dist i j : ℝ) + 1 ≤ 2 := by
              exact_mod_cast Nat.succ_le_succ (dist_le_of_mem_hopNhd hmem1)
            rw [mul_comm ((2 : ℝ) ^ μ)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hd hμ.le) (M.transTVMat_nonneg i j)
          · rw [M.transTVMat_eq_zero_of_notMem hmem, zero_mul, mul_zero]
      _ ≤ 1 / 2 := hrow i
  · calc ∑ i : V, M.transTVMat i j * ((G.dist i j : ℝ) + 1) ^ μ
        ≤ ∑ i : V, (2 : ℝ) ^ μ * M.transTVMat i j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hmem : j ∈ closedNhd G i
          · have hmem1 : j ∈ hopNhd G 1 i := by rwa [hopNhd_one_eq_closedNhd]
            have hd : (G.dist i j : ℝ) + 1 ≤ 2 := by
              exact_mod_cast Nat.succ_le_succ (dist_le_of_mem_hopNhd hmem1)
            rw [mul_comm ((2 : ℝ) ^ μ)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hd hμ.le) (M.transTVMat_nonneg i j)
          · rw [M.transTVMat_eq_zero_of_notMem hmem, zero_mul, mul_zero]
      _ ≤ 1 / 2 := hcol j

end MatrixOrderHelpers

section PolicyToQDecay

/-- Repaired fixed-point Q-decay constant
$\nu'_{\mathrm{rep}} = \bar{r} \frac{4 - \gamma}{4 - 5\gamma}$. -/
noncomputable def nuPrimeRep (rBar γ : ℝ) : ℝ :=
  rBar * (4 - γ) / (4 - 5 * γ)

lemma nuPrimeRep_def (rBar γ : ℝ) :
    nuPrimeRep rBar γ = rBar * (4 - γ) / (4 - 5 * γ) :=
  rfl

lemma nuPrimeRep_nonneg {rBar γ : ℝ} (hr : 0 ≤ rBar) (hγ : γ < 4 / 5) :
    0 ≤ nuPrimeRep rBar γ := by
  rw [nuPrimeRep_def]
  have h1 : 0 ≤ 4 - γ := by linarith
  have h2 : 0 < 4 - 5 * γ := by linarith
  positivity

lemma nuPrimeRep_fixed_eq {rBar γ : ℝ} (hγ1 : γ ≠ 1) (hγ5 : γ < 4 / 5) :
    rBar + γ * (1 / 2) * (rBar + nuPrimeRep rBar γ) / (2 * (1 - γ)) +
        γ * rBar / (2 * (1 - γ)) =
      nuPrimeRep rBar γ := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.symm
  have h2γ : 2 * (1 - γ) ≠ 0 := mul_ne_zero two_ne_zero h1γ
  have h45 : 4 - 5 * γ ≠ 0 := by linarith
  rw [nuPrimeRep_def, add_assoc]
  have hcomb : γ * (1 / 2) * (rBar + rBar * (4 - γ) / (4 - 5 * γ)) / (2 * (1 - γ)) +
      γ * rBar / (2 * (1 - γ)) = 4 * γ * rBar / (4 - 5 * γ) := by
    have hnum : γ * (1 / 2) * (rBar + rBar * (4 - γ) / (4 - 5 * γ)) + γ * rBar =
        8 * γ * (1 - γ) * rBar / (4 - 5 * γ) := by
      rw [eq_div_iff h45]
      calc (γ * (1 / 2) * (rBar + rBar * (4 - γ) / (4 - 5 * γ)) + γ * rBar) * (4 - 5 * γ)
          = γ * (1 / 2) * (rBar * (4 - 5 * γ) + rBar * (4 - γ) / (4 - 5 * γ) * (4 - 5 * γ)) +
              γ * rBar * (4 - 5 * γ) := by ring
        _ = γ * (1 / 2) * (rBar * (4 - 5 * γ) + rBar * (4 - γ)) + γ * rBar * (4 - 5 * γ) := by
            rw [div_mul_cancel₀ _ h45]
        _ = 8 * γ * (1 - γ) * rBar := by ring
    rw [← add_div, hnum, div_div, eq_div_iff h45]
    have hden : (4 - 5 * γ) * (2 * (1 - γ)) ≠ 0 := mul_ne_zero h45 h2γ
    calc (8 * γ * (1 - γ) * rBar / ((4 - 5 * γ) * (2 * (1 - γ)))) * (4 - 5 * γ)
        = (4 * γ * rBar) * ((4 - 5 * γ) * (2 * (1 - γ))) /
            ((4 - 5 * γ) * (2 * (1 - γ))) := by ring
      _ = 4 * γ * rBar := mul_div_cancel_right₀ _ hden
  rw [hcomb, eq_div_iff h45]
  calc (rBar + 4 * γ * rBar / (4 - 5 * γ)) * (4 - 5 * γ)
      = rBar * (4 - 5 * γ) + (4 * γ * rBar / (4 - 5 * γ)) * (4 - 5 * γ) := by ring
    _ = rBar * (4 - 5 * γ) + 4 * γ * rBar := by rw [div_mul_cancel₀ _ h45]
    _ = rBar * (4 - γ) := by ring

lemma nuPrimeRep_fixed_le {rBar γ ν σntau : ℝ} (hr : 0 ≤ rBar) (hγ : γ < 4 / 5)
    (hγ0 : 0 ≤ γ) (hν : ν ≤ 1 / 4) (hσ0 : 0 ≤ σntau)
    (hσ : σntau ≤ 2 * nuPrimeRep rBar γ) :
    rBar + γ * ν * (rBar + σntau) / (2 * (1 - γ)) + γ * rBar / (2 * (1 - γ)) ≤
      nuPrimeRep rBar γ := by
  have hγ1 : 0 < 1 - γ := by linarith
  have hν' : 0 ≤ nuPrimeRep rBar γ := nuPrimeRep_nonneg hr hγ
  have hle : ν * (rBar + σntau) ≤ (1 / 2) * (rBar + nuPrimeRep rBar γ) := by
    calc ν * (rBar + σntau) ≤ (1 / 4) * (rBar + 2 * nuPrimeRep rBar γ) := by
          gcongr
      _ = (1 / 4) * rBar + (1 / 2) * nuPrimeRep rBar γ := by ring
      _ ≤ (1 / 2) * rBar + (1 / 2) * nuPrimeRep rBar γ := by linarith
      _ = (1 / 2) * (rBar + nuPrimeRep rBar γ) := by ring
  calc rBar + γ * ν * (rBar + σntau) / (2 * (1 - γ)) + γ * rBar / (2 * (1 - γ))
      = rBar + γ * (ν * (rBar + σntau)) / (2 * (1 - γ)) + γ * rBar / (2 * (1 - γ)) := by ring
    _ ≤ rBar + γ * ((1 / 2) * (rBar + nuPrimeRep rBar γ)) / (2 * (1 - γ)) +
          γ * rBar / (2 * (1 - γ)) := by
        gcongr
    _ = nuPrimeRep rBar γ := by
        simpa only [mul_assoc] using nuPrimeRep_fixed_eq (by linarith) hγ

lemma NetworkMDP.abs_localRegReward_sub_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (A i)] [DecidableEq V]
    (M : NetworkMDP V G S A) (i ℓ : V) {τ σ : ℝ} (hτ : 0 ≤ τ) {ζ : Policy V S A}
    (hσ : IsPolicySigmaRegular σ ζ) {s s' : JointState S} (heq : ∀ k, k ≠ ℓ → s k = s' k) :
    |M.localRegReward i τ ζ s - M.localRegReward i τ ζ s'| ≤
      (M.rBar + (Fintype.card V : ℝ) * τ * σ) * policyInterMat ζ i ℓ +
        (if ℓ = i then M.rBar else 0) := by
  obtain ⟨a₀, _⟩ := (ζ i s).support_nonempty
  have hr_nonneg : 0 ≤ M.rBar := (M.reward_nonneg i (s i) a₀).trans (M.reward_le i _ _)
  have htv : pmfTvDist (ζ i s) (ζ i s') ≤ policyInterMat ζ i ℓ :=
    pmfTvDist_le_policyInterMat ζ i ℓ heq
  have hr_diff : |∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
        ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i| ≤
      M.rBar * policyInterMat ζ i ℓ + (if ℓ = i then M.rBar else 0) := by
    by_cases hℓi : ℓ = i
    · have h1 : |∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
          ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s i) a_i| ≤
          M.rBar * policyInterMat ζ i ℓ :=
        (abs_expect_sub_le_pmfTvDist_of_nonneg_le (ζ i s) (ζ i s') hr_nonneg
          (fun a_i ↦ M.reward_nonneg i (s i) a_i)
          (fun a_i ↦ M.reward_le i (s i) a_i)).trans
          (mul_le_mul_of_nonneg_left htv hr_nonneg)
      have h2 : |∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s i) a_i -
          ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i| ≤ M.rBar := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ a_i : A i, ((ζ i s' a_i).toReal * M.reward i (s i) a_i -
                (ζ i s' a_i).toReal * M.reward i (s' i) a_i)|
            ≤ ∑ a_i : A i, |(ζ i s' a_i).toReal * (M.reward i (s i) a_i -
                M.reward i (s' i) a_i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun a_i _ ↦ ?_
              rw [mul_sub]
          _ = ∑ a_i : A i, (ζ i s' a_i).toReal *
                |M.reward i (s i) a_i - M.reward i (s' i) a_i| :=
              Finset.sum_congr rfl fun a_i _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ a_i : A i, (ζ i s' a_i).toReal * M.rBar := by
              refine Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left ?_
                ENNReal.toReal_nonneg
              exact abs_le.mpr ⟨by linarith [M.reward_nonneg i (s i) a_i, M.reward_le i (s' i) a_i],
                by linarith [M.reward_nonneg i (s' i) a_i, M.reward_le i (s i) a_i]⟩
          _ = M.rBar := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      simp only [hℓi, ↓reduceIte]
      have h1' : |∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
          ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s i) a_i| ≤
          M.rBar * policyInterMat ζ i i := by
        simpa only [hℓi] using h1
      exact (abs_sub_le _ _ _).trans (add_le_add h1' h2)
    · have hsi : s i = s' i := heq i (Ne.symm hℓi)
      simp only [hℓi, ↓reduceIte, add_zero, ← hsi]
      exact (abs_expect_sub_le_pmfTvDist_of_nonneg_le (ζ i s) (ζ i s') hr_nonneg
        (fun a_i ↦ M.reward_nonneg i (s i) a_i)
        (fun a_i ↦ M.reward_le i (s i) a_i)).trans
        (mul_le_mul_of_nonneg_left htv hr_nonneg)
  have hent_diff : |((Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s)) -
        ((Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s'))| ≤
      (Fintype.card V : ℝ) * τ * σ * policyInterMat ζ i ℓ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ)]
    have hlip := entropy_lipschitz (hσ i s) (hσ i s')
    calc (Fintype.card V : ℝ) * τ *
            |pmfShannonEntropyReal (ζ i s) - pmfShannonEntropyReal (ζ i s')|
        ≤ (Fintype.card V : ℝ) * τ * (σ * pmfTvDist (ζ i s) (ζ i s')) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg (Nat.cast_nonneg _) hτ)
      _ ≤ (Fintype.card V : ℝ) * τ * (σ * policyInterMat ζ i ℓ) := by
          gcongr
          exact (hσ i s).sigma_nonneg
      _ = (Fintype.card V : ℝ) * τ * σ * policyInterMat ζ i ℓ := by ring
  rw [M.localRegReward_def, M.localRegReward_def]
  have hsplit : (∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i +
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s)) -
      (∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i +
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s')) =
      (∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
        ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i) +
      ((Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) -
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s')) := by ring
  rw [hsplit]
  calc |(∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
          ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i) +
        ((Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) -
          (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s'))|
      ≤ |∑ a_i : A i, (ζ i s a_i).toReal * M.reward i (s i) a_i -
          ∑ a_i : A i, (ζ i s' a_i).toReal * M.reward i (s' i) a_i| +
        |(Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s) -
          (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i s')| := abs_add_le _ _
    _ ≤ (M.rBar * policyInterMat ζ i ℓ + if ℓ = i then M.rBar else 0) +
          (Fintype.card V : ℝ) * τ * σ * policyInterMat ζ i ℓ := add_le_add hr_diff hent_diff
    _ = (M.rBar + (Fintype.card V : ℝ) * τ * σ) * policyInterMat ζ i ℓ +
          if ℓ = i then M.rBar else 0 := by ring

lemma NetworkMDP.abs_localValueFn_sub_le_tsum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (i j : V) {τ σ νZ νC μ : ℝ} (hτ : 0 ≤ τ) (ζ : Policy V S A)
    (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hC : IsDecayMatrix G νC μ M.transTVMat) (hcontr : M.γ * (νZ + νC) < 1)
    {s s' : JointState S} (heq : ∀ k, k ≠ j → s k = s' k) :
    |M.localValueFn i τ ζ s - M.localValueFn i τ ζ s'| ≤
      ∑' t : ℕ, M.γ ^ t *
        ((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
          M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j) := by
  let Ploc := fun r u ↦ M.inducedLocalTrans ζ r u
  let Cz := chainInterMat Ploc
  let K := fun u ↦ M.inducedTrans ζ u
  have hKeq : ∀ u : JointState S, K u = prodPMF (fun r ↦ Ploc r u) := fun u ↦ by
    simpa [K, Ploc] using M.inducedTrans_eq_prodPMF ζ u
  obtain ⟨a₀, _⟩ := (ζ i s).support_nonempty
  have hrBar : 0 ≤ M.rBar := (M.reward_nonneg i (s i) a₀).trans (M.reward_le i _ _)
  have hσ_nn : 0 ≤ σ := (hσ i s).sigma_nonneg
  let δ : V → ℝ := fun ℓ ↦
    (M.rBar + (Fintype.card V : ℝ) * τ * σ) * policyInterMat ζ i ℓ +
      (if ℓ = i then M.rBar else 0)
  have hδ0 : ∀ ℓ, 0 ≤ δ ℓ := fun ℓ ↦ by
    dsimp only [δ]
    have h1 : 0 ≤ M.rBar + (Fintype.card V : ℝ) * τ * σ := by positivity
    have h2 : 0 ≤ policyInterMat ζ i ℓ := policyInterMat_nonneg ζ i ℓ
    split_ifs <;> positivity
  have hStep : ∀ t : ℕ,
      |∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
        ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u| ≤
      (M.rBar + (Fintype.card V : ℝ) * τ * σ) *
          (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
        M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j := fun t ↦ by
    have hmc := abs_expect_markovChain_sub_le Ploc t j heq (M.localRegReward i τ ζ) hδ0
      (fun ℓ w w' hww' ↦ M.abs_localRegReward_sub_le i ℓ hτ hσ hww')
    have hpow_eq : pmfStepPow K t = pmfStepPow (fun u ↦ prodPMF (fun r ↦ Ploc r u)) t := by
      congr 1; exact funext hKeq
    rw [← hpow_eq] at hmc
    have hCz_le : ∀ a b, Cz a b ≤ (M.transTVMat + policyInterMat ζ) a b := fun a b ↦ by
      rw [Matrix.add_apply, add_comm]
      exact M.inducedTransInterMat_le ζ a b
    have hsum_nn : ∀ a b, 0 ≤ (M.transTVMat + policyInterMat ζ) a b := fun a b ↦
      add_nonneg (M.transTVMat_nonneg a b) (policyInterMat_nonneg ζ a b)
    have hpow_le : ∀ a b, (Cz ^ t) a b ≤ ((M.transTVMat + policyInterMat ζ) ^ t) a b := fun a b ↦
      matrix_pow_le_pow (chainInterMat_nonneg Ploc) hsum_nn hCz_le t a b
    calc |∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
            ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u|
        ≤ ∑ ℓ : V, (Cz ^ t) ℓ j * δ ℓ := hmc
      _ ≤ ∑ ℓ : V, ((M.transTVMat + policyInterMat ζ) ^ t) ℓ j * δ ℓ :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hpow_le ℓ j) (hδ0 ℓ)
      _ = (M.rBar + (Fintype.card V : ℝ) * τ * σ) *
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
          M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j := by
          simp only [δ, mul_add, Finset.sum_add_distrib, Matrix.mul_apply]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
          · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
  have hdecSum : IsDecayMatrix G (νZ + νC) μ (M.transTVMat + policyInterMat ζ) := by
    have h1 := hC.add_smul zero_le_one zero_le_one hζ
    simpa only [one_smul, one_mul, add_comm νC νZ] using h1
  have hdecTerm : ∀ t : ℕ,
      (M.rBar + (Fintype.card V : ℝ) * τ * σ) *
          (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
        M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j ≤
      ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (νZ + νC) ^ t := fun t ↦ by
    have hp := hdecSum.pow t
    have hmul := hζ.mul hp
    have hpow_ge : 1 ≤ ((G.dist i j : ℝ) + 1) ^ μ :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist i j from Nat.cast_nonneg _]) hζ.2.1.le
    have he1 : (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j ≤
        νZ * (νZ + νC) ^ t :=
      (hmul.entry_le_div i j).trans (div_le_self (mul_nonneg hζ.1 (pow_nonneg hdecSum.1 t)) hpow_ge)
    have he2 : ((M.transTVMat + policyInterMat ζ) ^ t) i j ≤ (νZ + νC) ^ t :=
      (hp.entry_le_div i j).trans (div_le_self (pow_nonneg hdecSum.1 t) hpow_ge)
    have hnn1 : 0 ≤ M.rBar + (Fintype.card V : ℝ) * τ * σ := by positivity
    calc (M.rBar + (Fintype.card V : ℝ) * τ * σ) *
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
          M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j
        ≤ (M.rBar + (Fintype.card V : ℝ) * τ * σ) * (νZ * (νZ + νC) ^ t) +
            M.rBar * (νZ + νC) ^ t :=
          add_le_add (mul_le_mul_of_nonneg_left he1 hnn1) (mul_le_mul_of_nonneg_left he2 hrBar)
      _ = ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (νZ + νC) ^ t := by ring
  let a : ℕ → ℝ := fun t ↦
    (M.rBar + (Fintype.card V : ℝ) * τ * σ) *
        (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
      M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by
    have h1 : 0 ≤ (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j :=
      (hζ.mul (hdecSum.pow t)).2.2.1 i j
    have h2 : 0 ≤ ((M.transTVMat + policyInterMat ζ) ^ t) i j := (hdecSum.pow t).2.2.1 i j
    have h3 : 0 ≤ M.rBar + (Fintype.card V : ℝ) * τ * σ := by positivity
    exact add_nonneg (mul_nonneg h3 h1) (mul_nonneg hrBar h2)
  have hgeom_summ : Summable (fun t : ℕ ↦ M.γ ^ t *
      (((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (νZ + νC) ^ t)) := by
    have hmul_lt : M.γ * (νZ + νC) < 1 := hcontr
    have hmul_nn : 0 ≤ M.γ * (νZ + νC) := mul_nonneg M.γ_nonneg hdecSum.1
    refine ((summable_geometric_of_lt_one hmul_nn hmul_lt).mul_left
      ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar)).congr fun t ↦ ?_
    rw [mul_pow]
    ring
  have ha_summ : Summable (fun t : ℕ ↦ M.γ ^ t * a t) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) (ha_nn t))
      (fun t ↦ mul_le_mul_of_nonneg_left (hdecTerm t) (pow_nonneg M.γ_nonneg t)) hgeom_summ
  have : Nonempty (JointState S) := ⟨s⟩
  let B : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun u : JointState S ↦ |M.localRegReward i τ ζ u|)
  have hs_summ : ∀ x₀ : JointState S, Summable (fun t : ℕ ↦
      M.γ ^ t * ∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * M.localRegReward i τ ζ u) := by
    intro x₀
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_left B) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
    have hsum_le : |∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * M.localRegReward i τ ζ u| ≤
        B := by
      calc |∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * M.localRegReward i τ ζ u|
          ≤ ∑ u : JointState S, |(pmfStepPow K t x₀ u).toReal * M.localRegReward i τ ζ u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * |M.localRegReward i τ ζ u| :=
            Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * B :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun w : JointState S ↦ |M.localRegReward i τ ζ w|)
                (Finset.mem_univ u))
              ENNReal.toReal_nonneg
        _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc M.γ ^ t * |∑ u : JointState S, (pmfStepPow K t x₀ u).toReal * M.localRegReward i τ ζ u|
        ≤ M.γ ^ t * B := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg M.γ_nonneg t)
      _ = B * M.γ ^ t := mul_comm _ _
  have hpart : ∀ N : ℕ,
      |∑ t ∈ Finset.range N, M.γ ^ t *
            ∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
          ∑ t ∈ Finset.range N, M.γ ^ t *
            ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u| ≤
        ∑ t ∈ Finset.range N, M.γ ^ t * a t := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    calc |∑ t ∈ Finset.range N, (M.γ ^ t *
              ∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
            M.γ ^ t *
              ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u)|
        ≤ ∑ t ∈ Finset.range N, |M.γ ^ t *
              ∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
            M.γ ^ t *
              ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.range N, M.γ ^ t *
            |∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
              ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
      _ ≤ ∑ t ∈ Finset.range N, M.γ ^ t * a t :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hStep t) (pow_nonneg M.γ_nonneg t)
  have htend_lhs : Filter.Tendsto (fun N : ℕ ↦
      |∑ t ∈ Finset.range N, M.γ ^ t *
            ∑ u : JointState S, (pmfStepPow K t s u).toReal * M.localRegReward i τ ζ u -
          ∑ t ∈ Finset.range N, M.γ ^ t *
            ∑ u : JointState S, (pmfStepPow K t s' u).toReal * M.localRegReward i τ ζ u|)
      Filter.atTop (nhds |M.localValueFn i τ ζ s - M.localValueFn i τ ζ s'|) := by
    rw [M.localValueFn_eq_tsum i τ ζ s, M.localValueFn_eq_tsum i τ ζ s']
    exact ((hs_summ s).hasSum.tendsto_sum_nat.sub (hs_summ s').hasSum.tendsto_sum_nat).abs
  exact le_of_tendsto_of_tendsto' htend_lhs ha_summ.hasSum.tendsto_sum_nat hpart

/-- Elementwise series bound on the local value-function interaction matrix `Z^{V^ζ}`
(`eq:bound_ZV`, repaired with the `rBar` term from `r_i^ζ`). -/
lemma NetworkMDP.valueInterMat_localValueFn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] (M : NetworkMDP V G S A) (i j : V) {τ σ νZ νC μ : ℝ} (hτ : 0 ≤ τ)
    (ζ : Policy V S A) (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hC : IsDecayMatrix G νC μ M.transTVMat) (hcontr : M.γ * (νZ + νC) < 1) :
    valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i j ≤
      ∑' t : ℕ, M.γ ^ t *
        ((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j +
          M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i j) := by
  let s₀ : JointState S := fun k ↦ Classical.arbitrary (S k)
  obtain ⟨a₀, _⟩ := (ζ i s₀).support_nonempty
  have hrBar : 0 ≤ M.rBar := (M.reward_nonneg i (s₀ i) a₀).trans (M.reward_le i _ _)
  have hσ_nn : 0 ≤ σ := (hσ i s₀).sigma_nonneg
  have hdecSum : IsDecayMatrix G (νZ + νC) μ (M.transTVMat + policyInterMat ζ) := by
    have h1 := hC.add_smul zero_le_one zero_le_one hζ
    simpa only [one_smul, one_mul, add_comm νC νZ] using h1
  refine valueInterMat_le_of_forall _ i j ?_ fun s s' heq ↦
    M.abs_localValueFn_sub_le_tsum i j hτ ζ hσ hζ hC hcontr heq
  refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) ?_
  have h1 : 0 ≤ (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i j :=
    (hζ.mul (hdecSum.pow t)).2.2.1 i j
  have h2 : 0 ≤ ((M.transTVMat + policyInterMat ζ) ^ t) i j := (hdecSum.pow t).2.2.1 i j
  have h3 : 0 ≤ M.rBar + (Fintype.card V : ℝ) * τ * σ := by positivity
  exact add_nonneg (mul_nonneg h3 h1) (mul_nonneg hrBar h2)

lemma NetworkMDP.abs_localQFn_sub_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (i j : V) (τ : ℝ) (ζ : Policy V S A)
    {s s' : JointState S} {a a' : JointAction A}
    (heq : ∀ k, k ≠ j → s k = s' k ∧ a k = a' k) :
    |M.localQFn i τ ζ s a - M.localQFn i τ ζ s' a'| ≤
      (if j = i then M.rBar else 0) +
        M.γ * ∑ ℓ : V, M.transTVMat ℓ j *
          valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ := by
  have hr_diff : |M.reward i (s i) (a i) - M.reward i (s' i) (a' i)| ≤
      if j = i then M.rBar else 0 := by
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [M.reward_nonneg i (s i) (a i), M.reward_le i (s' i) (a' i)],
        by linarith [M.reward_nonneg i (s' i) (a' i), M.reward_le i (s i) (a i)]⟩
    · have hsi : s i = s' i := (heq i (Ne.symm hji)).1
      have hai : a i = a' i := (heq i (Ne.symm hji)).2
      simp only [hji, ↓reduceIte, hsi, hai, sub_self, abs_zero, le_rfl]
  have hv_diff : |∑ u : JointState S, (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u -
        ∑ u : JointState S, (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u| ≤
      ∑ ℓ : V, M.transTVMat ℓ j *
        valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ := by
    simp only [M.globalTrans_def]
    have hprod := pmfTvDist_prodPMF_expect_le (fun ℓ ↦ M.trans ℓ s (a ℓ))
      (fun ℓ ↦ M.trans ℓ s' (a' ℓ)) (M.localValueFn i τ ζ)
      (δ := fun ℓ ↦ valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ)
      (fun ℓ ↦ valueInterMat_nonneg _ i ℓ)
      fun ℓ w w' hww' ↦ abs_sub_le_valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ hww'
    refine hprod.trans (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_
      (valueInterMat_nonneg _ i ℓ))
    exact M.pmfTvDist_trans_le_transTVMat ℓ j heq
  rw [M.localQFn_def, M.localQFn_def]
  have hsplit : (M.reward i (s i) (a i) + M.γ * ∑ u : JointState S,
        (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u) -
      (M.reward i (s' i) (a' i) + M.γ * ∑ u : JointState S,
        (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u) =
      (M.reward i (s i) (a i) - M.reward i (s' i) (a' i)) +
      M.γ * (∑ u : JointState S, (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u -
        ∑ u : JointState S, (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u) := by ring
  rw [hsplit]
  calc |(M.reward i (s i) (a i) - M.reward i (s' i) (a' i)) +
          M.γ * (∑ u : JointState S, (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u -
            ∑ u : JointState S, (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u)|
      ≤ |M.reward i (s i) (a i) - M.reward i (s' i) (a' i)| +
          |M.γ * (∑ u : JointState S, (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u -
            ∑ u : JointState S, (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u)| :=
        abs_add_le _ _
    _ = |M.reward i (s i) (a i) - M.reward i (s' i) (a' i)| +
          M.γ * |∑ u : JointState S, (M.globalTrans s a u).toReal * M.localValueFn i τ ζ u -
            ∑ u : JointState S, (M.globalTrans s' a' u).toReal * M.localValueFn i τ ζ u| := by
        rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    _ ≤ (if j = i then M.rBar else 0) + M.γ * ∑ ℓ : V, M.transTVMat ℓ j *
          valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ :=
        add_le_add hr_diff (mul_le_mul_of_nonneg_left hv_diff M.γ_nonneg)

lemma NetworkMDP.qInterMat_localQFn_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (i j : V) (τ : ℝ) (ζ : Policy V S A) :
    qInterMat (fun r u b ↦ M.localQFn r τ ζ u b) i j ≤
      (if j = i then M.rBar else 0) +
        M.γ * (valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) * M.transTVMat) i j := by
  have hnonneg : 0 ≤ (if j = i then M.rBar else 0) +
      M.γ * (valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) * M.transTVMat) i j := by
    have hr : 0 ≤ M.rBar :=
      (M.reward_nonneg i (Classical.arbitrary (S i)) (Classical.arbitrary (A i))).trans
        (M.reward_le i _ _)
    have h1 : 0 ≤ if j = i then M.rBar else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ (valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) * M.transTVMat) i j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun ℓ _ ↦
        mul_nonneg (valueInterMat_nonneg _ i ℓ) (M.transTVMat_nonneg ℓ j)
    exact add_nonneg h1 (mul_nonneg M.γ_nonneg h2)
  refine qInterMat_le_of_forall _ i j hnonneg fun s s' a a' heq ↦ ?_
  refine (M.abs_localQFn_sub_le i j τ ζ heq).trans_eq ?_
  congr 2
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _

/-- Elementwise series bound on the local $Q$-function interaction matrix `Z^{Q^\zeta}`
(`lem:policy-q`, `eq:bound_ZQ`, repaired with the $\bar{r} I$ term in $Z^{V^\zeta}$). -/
theorem NetworkMDP.qInterMat_localQFn_le_tsum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (i j : V) {τ σ νZ νC μ : ℝ} (hτ : 0 ≤ τ)
    (ζ : Policy V S A) (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hC : IsDecayMatrix G νC μ M.transTVMat) (hcontr : M.γ * (νZ + νC) < 1) :
    qInterMat (fun r u b ↦ M.localQFn r τ ζ u b) i j ≤
      (if j = i then M.rBar else 0) +
        M.γ * ∑' t : ℕ, M.γ ^ t *
          ((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
              (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) i j +
            M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) i j) := by
  let s₀ : JointState S := fun k ↦ Classical.arbitrary (S k)
  obtain ⟨a₀, _⟩ := (ζ i s₀).support_nonempty
  have hrBar : 0 ≤ M.rBar := (M.reward_nonneg i (s₀ i) a₀).trans (M.reward_le i _ _)
  have hσ_nn : 0 ≤ σ := (hσ i s₀).sigma_nonneg
  have hdecSum : IsDecayMatrix G (νZ + νC) μ (M.transTVMat + policyInterMat ζ) := by
    have h1 := hC.add_smul zero_le_one zero_le_one hζ
    simpa only [one_smul, one_mul, add_comm νC νZ] using h1
  let c : ℝ := (M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar
  have hc_nn : 0 ≤ c := add_nonneg (mul_nonneg (by positivity) hζ.1) hrBar
  let Bt : ℕ → Matrix V V ℝ := fun t ↦
    (M.rBar + (Fintype.card V : ℝ) * τ * σ) •
        (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) +
      M.rBar • ((M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat)
  have hDt_summ : ∀ r s : V, Summable (fun t : ℕ ↦ M.γ ^ t *
      ((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
          (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) r s +
        M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) r s)) := by
    intro r s
    have hDt : ∀ t : ℕ, IsDecayMatrix G (c * (νZ + νC) ^ t) μ
        ((M.rBar + (Fintype.card V : ℝ) * τ * σ) •
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) +
          M.rBar • ((M.transTVMat + policyInterMat ζ) ^ t)) := fun t ↦ by
      have hcomb := (hζ.mul (hdecSum.pow t)).add_smul
        (c₁ := M.rBar + (Fintype.card V : ℝ) * τ * σ) (by positivity) hrBar (hdecSum.pow t)
      refine hcomb.mono_nu (le_of_eq ?_)
      dsimp only [c]
      ring
    have hpow_ge : 1 ≤ ((G.dist r s : ℝ) + 1) ^ μ :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist r s from Nat.cast_nonneg _])
        hζ.2.1.le
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t)
        ((hDt t).2.2.1 r s)) (fun t ↦ mul_le_mul_of_nonneg_left
          (((hDt t).entry_le_div r s).trans (div_le_self (mul_nonneg hc_nn
            (pow_nonneg hdecSum.1 t)) hpow_ge)) (pow_nonneg M.γ_nonneg t)) ?_
    refine ((summable_geometric_of_lt_one (mul_nonneg M.γ_nonneg hdecSum.1) hcontr).mul_left
      c).congr fun t ↦ ?_
    rw [mul_pow]; ring
  have h1 := M.qInterMat_localQFn_le i j τ ζ
  have h2 : (valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) * M.transTVMat) i j ≤
      ∑' t : ℕ, M.γ ^ t * Bt t i j := by
    rw [Matrix.mul_apply]
    calc ∑ ℓ : V, valueInterMat (fun r u ↦ M.localValueFn r τ ζ u) i ℓ * M.transTVMat ℓ j
        ≤ ∑ ℓ : V, (∑' t : ℕ, M.γ ^ t *
              ((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
                  (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i ℓ +
                M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i ℓ)) *
            M.transTVMat ℓ j := by
          refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
            (M.valueInterMat_localValueFn_le i ℓ hτ ζ hσ hζ hC hcontr)
            (M.transTVMat_nonneg ℓ j)
      _ = ∑ ℓ : V, ∑' t : ℕ, M.γ ^ t *
              (((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
                  (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i ℓ +
                M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i ℓ) *
              M.transTVMat ℓ j) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← (hDt_summ i ℓ).tsum_mul_right]
          refine tsum_congr fun t ↦ by ring
      _ = ∑' t : ℕ, ∑ ℓ : V, M.γ ^ t *
              (((M.rBar + (Fintype.card V : ℝ) * τ * σ) *
                  (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t) i ℓ +
                M.rBar * ((M.transTVMat + policyInterMat ζ) ^ t) i ℓ) *
              M.transTVMat ℓ j) := by
          symm
          refine Summable.tsum_finsetSum fun ℓ _ ↦ ?_
          exact (hDt_summ i ℓ).mul_right (M.transTVMat ℓ j) |>.congr fun t ↦ by ring
      _ = ∑' t : ℕ, M.γ ^ t * Bt t i j := by
          refine tsum_congr fun t ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Bt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 M.γ_nonneg))

/-- Decay property of the local $Q$-functions $\mathbf{Q}^\zeta$ induced by a $(\nu_Z, \mu)$-decay
and $\sigma$-regular policy $\zeta$ (`lem:policy-q`, repaired with the $\bar{r} I$ term in
$Z^{\mathbf{V}^\zeta}$ and explicit column-sum assumption on $C$). -/
theorem NetworkMDP.isQDecay_localQFn {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) {τ σ νZ μ : ℝ} (hτ : 0 ≤ τ) {ζ : Policy V S A}
    (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat) (hcontr : M.γ * (νZ + 1 / 2) < 1) :
    IsQDecay G
      (M.rBar + M.γ * ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) /
        (1 - M.γ * (νZ + 1 / 2)))
      μ (fun r u b ↦ M.localQFn r τ ζ u b) := by
  have hrBar : 0 ≤ M.rBar := M.rBar_nonneg
  have hσ_nn : 0 ≤ σ :=
    (hσ (Classical.arbitrary V) (fun k ↦ Classical.arbitrary (S k))).sigma_nonneg
  have hdecSum : IsDecayMatrix G (νZ + 1 / 2) μ (M.transTVMat + policyInterMat ζ) := by
    have h1 := hC.add_smul zero_le_one zero_le_one hζ
    simpa only [one_smul, one_mul, add_comm (1 / 2 : ℝ) νZ] using h1
  let c : ℝ := (M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar
  have hc_nn : 0 ≤ c := add_nonneg (mul_nonneg (by positivity) hζ.1) hrBar
  let Bt : ℕ → Matrix V V ℝ := fun t ↦
    (M.rBar + (Fintype.card V : ℝ) * τ * σ) •
        (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) +
      M.rBar • ((M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat)
  have hBt_dec : ∀ t : ℕ, IsDecayMatrix G (c * (νZ + 1 / 2) ^ t * (1 / 2)) μ (Bt t) := fun t ↦ by
    have hD1 : IsDecayMatrix G (νZ * (νZ + 1 / 2) ^ t * (1 / 2)) μ
        (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) :=
      ((hζ.mul (hdecSum.pow t)).mul hC)
    have hD2 : IsDecayMatrix G ((νZ + 1 / 2) ^ t * (1 / 2)) μ
        ((M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) :=
      ((hdecSum.pow t).mul hC)
    have hcomb := hD1.add_smul (c₁ := M.rBar + (Fintype.card V : ℝ) * τ * σ)
      (by positivity) hrBar hD2
    refine hcomb.mono_nu (le_of_eq ?_)
    dsimp only [c]
    ring
  have hBt_summ : ∀ r s : V, Summable (fun t : ℕ ↦ M.γ ^ t * Bt t r s) := by
    intro r s
    have hpow_ge : 1 ≤ ((G.dist r s : ℝ) + 1) ^ μ :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist r s from Nat.cast_nonneg _])
        hζ.2.1.le
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t)
        ((hBt_dec t).2.2.1 r s)) (fun t ↦ mul_le_mul_of_nonneg_left
          (((hBt_dec t).entry_le_div r s).trans (div_le_self (mul_nonneg (mul_nonneg hc_nn
            (pow_nonneg hdecSum.1 t)) (by norm_num)) hpow_ge)) (pow_nonneg M.γ_nonneg t)) ?_
    refine ((summable_geometric_of_lt_one (mul_nonneg M.γ_nonneg hdecSum.1) hcontr).mul_left
      (c * (1 / 2))).congr fun t ↦ ?_
    rw [mul_pow]; ring
  have hq_entry : ∀ i j : V,
      qInterMat (fun r u b ↦ M.localQFn r τ ζ u b) i j ≤
        (if j = i then M.rBar else 0) + M.γ * ∑' t : ℕ, M.γ ^ t * Bt t i j :=
    fun i j ↦ M.qInterMat_localQFn_le_tsum i j hτ ζ hσ hζ hC hcontr
  have h1c : 0 < 1 - M.γ * (νZ + 1 / 2) := sub_pos.mpr hcontr
  have hnuQ_nn : 0 ≤ M.rBar + M.γ * c * (1 / 2) / (1 - M.γ * (νZ + 1 / 2)) :=
    add_nonneg hrBar (div_nonneg (mul_nonneg (mul_nonneg M.γ_nonneg hc_nn) (by norm_num)) h1c.le)
  have hgeom : (∑' t : ℕ, M.γ ^ t * (c * (νZ + 1 / 2) ^ t * (1 / 2))) =
      c * (1 / 2) / (1 - M.γ * (νZ + 1 / 2)) := by
    calc (∑' t : ℕ, M.γ ^ t * (c * (νZ + 1 / 2) ^ t * (1 / 2)))
        = ∑' t : ℕ, (c * (1 / 2)) * (M.γ * (νZ + 1 / 2)) ^ t :=
          tsum_congr fun t ↦ by rw [mul_pow]; ring
      _ = (c * (1 / 2)) * ∑' t : ℕ, (M.γ * (νZ + 1 / 2)) ^ t := tsum_mul_left
      _ = (c * (1 / 2)) * (1 - M.γ * (νZ + 1 / 2))⁻¹ := by
          rw [tsum_geometric_of_lt_one (mul_nonneg M.γ_nonneg hdecSum.1) hcontr]
      _ = c * (1 / 2) / (1 - M.γ * (νZ + 1 / 2)) := by ring
  have hgeom_summ : Summable (fun t : ℕ ↦ M.γ ^ t * (c * (νZ + 1 / 2) ^ t * (1 / 2))) :=
    ((summable_geometric_of_lt_one (mul_nonneg M.γ_nonneg hdecSum.1)
      hcontr).mul_left (c * (1 / 2))).congr fun t ↦ by rw [mul_pow]; ring
  have hweighted : ∀ (a : V) (w : V → ℝ) (B : ℕ → V → ℝ),
      w a = 1 → (∀ k, 0 ≤ w k) → (∀ t k, 0 ≤ B t k) →
      (∀ k, Summable (fun t : ℕ ↦ M.γ ^ t * B t k)) →
      (∀ t, ∑ k : V, B t k * w k ≤ c * (νZ + 1 / 2) ^ t * (1 / 2)) →
      ∑ k : V, ((if k = a then M.rBar else 0) + M.γ * ∑' t : ℕ, M.γ ^ t * B t k) * w k ≤
        M.rBar + M.γ * c * (1 / 2) / (1 - M.γ * (νZ + 1 / 2)) := by
    intro a w B hwa hw_nn hB_nn hB_summ hB_row
    have hsum_tsum : ∑ k : V, (∑' t : ℕ, M.γ ^ t * B t k) * w k =
        ∑' t : ℕ, M.γ ^ t * ∑ k : V, B t k * w k := by
      have hterm : ∀ k : V, (∑' t : ℕ, M.γ ^ t * B t k) * w k =
          ∑' t : ℕ, M.γ ^ t * (B t k * w k) := fun k ↦ by
        rw [← (hB_summ k).tsum_mul_right]
        exact tsum_congr fun t ↦ mul_assoc _ _ _
      simp_rw [hterm]
      have hsummk : ∀ k ∈ Finset.univ, Summable (fun t : ℕ ↦ M.γ ^ t * (B t k * w k)) :=
        fun k _ ↦ ((hB_summ k).mul_right (w k)).congr fun t ↦ mul_assoc _ _ _
      rw [← Summable.tsum_finsetSum hsummk]
      exact tsum_congr fun t ↦ by rw [Finset.mul_sum]
    have hsumm_lhs : Summable (fun t : ℕ ↦ M.γ ^ t * ∑ k : V, B t k * w k) :=
      Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB_nn t k) (hw_nn k)))
        (fun t ↦ mul_le_mul_of_nonneg_left (hB_row t) (pow_nonneg M.γ_nonneg t)) hgeom_summ
    calc ∑ k : V, ((if k = a then M.rBar else 0) + M.γ * ∑' t : ℕ, M.γ ^ t * B t k) * w k
        = M.rBar + M.γ * ∑ k : V, (∑' t : ℕ, M.γ ^ t * B t k) * w k := by
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            hwa, mul_one, mul_assoc, ← Finset.mul_sum]
      _ = M.rBar + M.γ * ∑' t : ℕ, M.γ ^ t * ∑ k : V, B t k * w k := by rw [hsum_tsum]
      _ ≤ M.rBar + M.γ * ∑' t : ℕ, M.γ ^ t * (c * (νZ + 1 / 2) ^ t * (1 / 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
            (fun t ↦ mul_le_mul_of_nonneg_left (hB_row t) (pow_nonneg M.γ_nonneg t))
            hsumm_lhs hgeom_summ) M.γ_nonneg)
      _ = M.rBar + M.γ * c * (1 / 2) / (1 - M.γ * (νZ + 1 / 2)) := by rw [hgeom]; ring
  refine ⟨hnuQ_nn, hζ.2.1, qInterMat_nonneg _, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hji : j ≠ i := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.refl j)
    have hzero : ∑' t : ℕ, M.γ ^ t * Bt t i j = 0 := by
      simp_rw [fun t ↦ (hBt_dec t).2.2.2.1 i j hnr, mul_zero, tsum_zero]
    have hle := hq_entry i j
    simp only [hji, ↓reduceIte, hzero, mul_zero, add_zero] at hle
    exact le_antisymm hle (qInterMat_nonneg _ i j)
  · refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hq_entry i j)
        (Real.rpow_nonneg (by positivity) _)).trans ?_
    exact hweighted i (fun j ↦ ((G.dist i j : ℝ) + 1) ^ μ) (fun t j ↦ Bt t i j)
      (by simp) (fun j ↦ Real.rpow_nonneg (by positivity) _)
      (fun t j ↦ (hBt_dec t).2.2.1 i j) (fun j ↦ hBt_summ i j)
      (fun t ↦ (hBt_dec t).2.2.2.2.1 i)
  · refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq_entry i j)
        (Real.rpow_nonneg (by positivity) _)).trans ?_
    have hrew : ∀ i : V, (if j = i then M.rBar else 0) = (if i = j then M.rBar else 0) :=
      fun i ↦ by simp_rw [eq_comm]
    simp_rw [hrew]
    exact hweighted j (fun i ↦ ((G.dist i j : ℝ) + 1) ^ μ) (fun t i ↦ Bt t i j)
      (by simp) (fun i ↦ Real.rpow_nonneg (by positivity) _)
      (fun t i ↦ (hBt_dec t).2.2.1 i j) (fun i ↦ hBt_summ i j)
      (fun t ↦ (hBt_dec t).2.2.2.2.2 j)

/-- Specialization of `NetworkMDP.isQDecay_localQFn` to `nuPrimeRep M.rBar M.γ` when
`M.γ < 4 / 5`, `νZ ≤ 1 / 2`, and `(Fintype.card V : ℝ) * τ * σ ≤ nuPrimeRep M.rBar M.γ`. -/
lemma NetworkMDP.isQDecay_localQFn_nuPrimeRep {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {τ σ νZ μ : ℝ} (hτ : 0 ≤ τ)
    {ζ : Policy V S A} (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hνZ : νZ ≤ 1 / 2) (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hnt : (Fintype.card V : ℝ) * τ * σ ≤ nuPrimeRep M.rBar M.γ) :
    IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ u b) := by
  have hcontr : M.γ * (νZ + 1 / 2) < 1 := by
    have h1 : νZ + 1 / 2 ≤ 1 := by linarith
    nlinarith [M.γ_nonneg, M.γ_lt_one]
  refine (M.isQDecay_localQFn hτ hσ hζ hC hcontr).mono_nu ?_
  have hrBar : 0 ≤ M.rBar := M.rBar_nonneg
  have hσ_nn : 0 ≤ σ :=
    (hσ (Classical.arbitrary V) (fun k ↦ Classical.arbitrary (S k))).sigma_nonneg
  have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hden : 1 - M.γ ≤ 1 - M.γ * (νZ + 1 / 2) := by
    have : M.γ * (νZ + 1 / 2) ≤ M.γ * 1 := mul_le_mul_of_nonneg_left (by linarith) M.γ_nonneg
    linarith
  have hnum : ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) ≤
      ((1 / 2) * (M.rBar + nuPrimeRep M.rBar M.γ) + M.rBar) * (1 / 2) := by
    have hnn1 : 0 ≤ M.rBar + (Fintype.card V : ℝ) * τ * σ := by positivity
    have hmul : (M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ ≤
        (M.rBar + nuPrimeRep M.rBar M.γ) * (1 / 2) :=
      mul_le_mul (add_le_add le_rfl hnt) hνZ hζ.1 (by linarith [nuPrimeRep_nonneg hrBar hγ])
    linarith
  have hrhs_nn : 0 ≤ M.γ * (((1 / 2 : ℝ) * (M.rBar + nuPrimeRep M.rBar M.γ) + M.rBar) * (1 / 2)) :=
    mul_nonneg M.γ_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg hrBar (nuPrimeRep_nonneg hrBar hγ))) hrBar) (by norm_num))
  calc M.rBar + M.γ * ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) /
          (1 - M.γ * (νZ + 1 / 2))
      ≤ M.rBar + M.γ * (((1 / 2) * (M.rBar + nuPrimeRep M.rBar M.γ) + M.rBar) * (1 / 2)) /
          (1 - M.γ) := by
        refine add_le_add le_rfl ?_
        rw [mul_assoc M.γ _ (1 / 2)]
        exact div_le_div₀ hrhs_nn (mul_le_mul_of_nonneg_left hnum M.γ_nonneg) h1g hden
    _ = M.rBar + M.γ * (1 / 2) * (M.rBar + nuPrimeRep M.rBar M.γ) / (2 * (1 - M.γ)) +
          M.γ * M.rBar / (2 * (1 - M.γ)) := by
        field_simp [h1g.ne']
        ring
    _ = nuPrimeRep M.rBar M.γ := nuPrimeRep_fixed_eq (by linarith [M.γ_lt_one]) hγ

/-- Specialization of `NetworkMDP.isQDecay_localQFn` to `nuPrimeRep M.rBar M.γ` when
`M.γ < 4 / 5`, `νZ ≤ 1 / 4`, and `(Fintype.card V : ℝ) * τ * σ ≤ 2 * nuPrimeRep M.rBar M.γ`. -/
lemma NetworkMDP.isQDecay_localQFn_nuPrimeRep_of_quarter {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {τ σ νZ μ : ℝ} (hτ : 0 ≤ τ)
    {ζ : Policy V S A} (hσ : IsPolicySigmaRegular σ ζ) (hζ : IsPolicyDecay G νZ μ ζ)
    (hνZ : νZ ≤ 1 / 4) (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hnt : (Fintype.card V : ℝ) * τ * σ ≤ 2 * nuPrimeRep M.rBar M.γ) :
    IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ u b) := by
  have hcontr : M.γ * (νZ + 1 / 2) < 1 := by
    have h1 : νZ + 1 / 2 ≤ 1 := by linarith
    nlinarith [M.γ_nonneg, M.γ_lt_one]
  refine (M.isQDecay_localQFn hτ hσ hζ hC hcontr).mono_nu ?_
  have hrBar : 0 ≤ M.rBar := M.rBar_nonneg
  have hσ_nn : 0 ≤ σ :=
    (hσ (Classical.arbitrary V) (fun k ↦ Classical.arbitrary (S k))).sigma_nonneg
  have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hden : 1 - M.γ ≤ 1 - M.γ * (νZ + 1 / 2) := by
    have : M.γ * (νZ + 1 / 2) ≤ M.γ * 1 := mul_le_mul_of_nonneg_left (by linarith) M.γ_nonneg
    linarith
  have hle1 : M.rBar + M.γ * ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) /
      (1 - M.γ * (νZ + 1 / 2)) ≤
      M.rBar + M.γ * νZ * (M.rBar + (Fintype.card V : ℝ) * τ * σ) / (2 * (1 - M.γ)) +
        M.γ * M.rBar / (2 * (1 - M.γ)) := by
    have hnn1 : 0 ≤ ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) := by
      have := hζ.1; positivity
    calc M.rBar + M.γ * ((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2) /
            (1 - M.γ * (νZ + 1 / 2))
        ≤ M.rBar + M.γ * (((M.rBar + (Fintype.card V : ℝ) * τ * σ) * νZ + M.rBar) * (1 / 2)) /
            (1 - M.γ) := by
          refine add_le_add le_rfl ?_
          rw [mul_assoc M.γ _ (1 / 2)]
          exact div_le_div_of_nonneg_left (mul_nonneg M.γ_nonneg hnn1) h1g hden
      _ = M.rBar + M.γ * νZ * (M.rBar + (Fintype.card V : ℝ) * τ * σ) / (2 * (1 - M.γ)) +
            M.γ * M.rBar / (2 * (1 - M.γ)) := by
          field_simp [h1g.ne']
          ring
  exact hle1.trans (nuPrimeRep_fixed_le hrBar hγ M.γ_nonneg hνZ (by positivity) hnt)

end PolicyToQDecay

end Papers.arxiv_2211_17116
