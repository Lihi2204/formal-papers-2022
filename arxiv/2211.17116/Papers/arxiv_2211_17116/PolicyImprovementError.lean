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

public import Papers.arxiv_2211_17116.PrototypeOptimality
public import Papers.arxiv_2211_17116.LocalizedTDSetup

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Localized Policy Improvement Error Analysis

Formalizes $\tilde{Q}^i$ (`locAggQ`), localized multiplicative weights (`locMWStep`, `locMWIter`),
spatial decay of $\tilde{H}$ (`isDecayMatrix_locAggQ_rowMatrix`, `lem:H_tilde_q_i`), regularity and
decay of `locMWIter` (`locMWIter_isPolicySigmaRegular`, `locMWIter_isPolicyDecay`), and the
one-step localized policy improvement bounds (`lem_E2_bound`,
`lem_policy_improvement_error_restated`, `NetworkMDP.lem_policy_improvement_error`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`arXiv:2211.17116v1`)
* Section 3.2 (`eq:algo_local_aggregate_q`, `eq:algo_policyimprovement`): `locAggQ`, `locMWStep`,
  `locMWIter`.
* Section 6.3 (`lem:policy_improvement_error`): `NetworkMDP.lem_policy_improvement_error`.
* Appendix E (`lem:policy_improvement_error_restated`, `lem:H_tilde_q_i`, `lem:E_2_bound`).

## Formalization Notes
*  claims $H^{\tilde{Q}^i}_{jk} \le H^Q_{jk} +
  4 \frac{|\mathcal{N}_i^\kappa|}{n} \varepsilon$, which can fail when summands outside
  $\mathcal{N}_i^\kappa$ cancel, and omits the $4 |\mathcal{N}_i^\kappa| / n$ factor in the sum
  bound; bounding via $\min(Z^Q_{\ell i}, Z^Q_{\ell j})$ yields decay constant
  $\max(4, 2^{\mu+1})\nu' + 4 f(\kappa)(\kappa + 1)^\mu \varepsilon$.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

variable {V : Type*} {G : SimpleGraph V} {S A : V → Type*}

section LocalizedAggregateQAndMW

/-- Locally aggregated $Q$-function $\tilde{Q}^i$ (`eq:algo_local_aggregate_q`). -/
noncomputable def locAggQ [Fintype V] (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S)
    (a₀ : JointAction A) (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (i : V) (s : JointState S) (a : JointAction A) : ℝ :=
  (∑ j ∈ @Finset.filter V (fun j ↦ j ∈ hopNhd G κ i) (Classical.decPred _) Finset.univ,
    Qhat j (betaHopProj G S A β j
      (extendSub (hopNhd G κ i) s₀ s, extendSub (hopNhd G κ i) a₀ a))) / (Fintype.card V : ℝ)

lemma locAggQ_def [Fintype V] (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ) (i : V)
    (s : JointState S) (a : JointAction A) [DecidablePred (· ∈ hopNhd G κ i)] :
    locAggQ G β κ s₀ a₀ Qhat i s a =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ hopNhd G κ i), Qhat j (betaHopProj G S A β j
        (extendSub (hopNhd G κ i) s₀ s, extendSub (hopNhd G κ i) a₀ a))) /
      (Fintype.card V : ℝ) := by rw [locAggQ]; congr 2; ext j; simp

/-- Single localized multiplicative-weights update step (`eq:algo_policyimprovement`). -/
noncomputable def locMWStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π : Policy V S A) : Policy V S A :=
  fun i s ↦ mwStep τ η (locAggQ G β κ s₀ a₀ Qhat i)
    (extendSub (hopNhd G κ i) s₀ s) (fun k ↦ π k (extendSub (hopNhd G κ i) s₀ s)) i

lemma locMWStep_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π : Policy V S A) (i : V) (s : JointState S) :
    locMWStep G β κ s₀ a₀ τ η Qhat π i s = mwStep τ η (locAggQ G β κ s₀ a₀ Qhat i)
      (extendSub (hopNhd G κ i) s₀ s) (fun k ↦ π k (extendSub (hopNhd G κ i) s₀ s)) i := rfl

lemma locMWStep_one_div [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) {τ : ℝ} (hτ : τ ≠ 0)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π : Policy V S A) (i : V) (s : JointState S) :
    locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat π i s =
      gibbsPMF τ (mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i)
        (extendSub (hopNhd G κ i) s₀ s) (fun k ↦ π k (extendSub (hopNhd G κ i) s₀ s)) i) := by
  rw [locMWStep_def, mwStep_one_div hτ]

/-- Iterative localized multiplicative-weights policy trajectory
(`eq:one_step_analysis:policy_improvement_err`). -/
noncomputable def locMWIter [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π₀ : Policy V S A) : ℕ → Policy V S A
  | 0 => π₀
  | p + 1 => locMWStep G β κ s₀ a₀ τ η Qhat (locMWIter G β κ s₀ a₀ τ η Qhat π₀ p)

@[simp] lemma locMWIter_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π₀ : Policy V S A) : locMWIter G β κ s₀ a₀ τ η Qhat π₀ 0 = π₀ := rfl

@[simp] lemma locMWIter_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [∀ k, Fintype (A k)]
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π₀ : Policy V S A) (p : ℕ) : locMWIter G β κ s₀ a₀ τ η Qhat π₀ (p + 1) =
      locMWStep G β κ s₀ a₀ τ η Qhat (locMWIter G β κ s₀ a₀ τ η Qhat π₀ p) := rfl

lemma isKappaHopPolicy_uniformPolicy (G : SimpleGraph V) [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (κ : ℕ) : IsKappaHopPolicy G κ (uniformPolicy V S A) :=
  fun _ _ _ _ ↦ rfl

lemma isKappaHopPolicy_locMWStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ k, Fintype (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    (π : Policy V S A) : IsKappaHopPolicy G κ (locMWStep G β κ s₀ a₀ τ η Qhat π) :=
  fun _ _ _ hagree ↦ by simp only [locMWStep_def, extendSub_congr s₀ hagree]

lemma isKappaHopPolicy_locMWIter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ k, Fintype (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    {π₀ : Policy V S A} (hπ₀ : IsKappaHopPolicy G κ π₀) (p : ℕ) :
    IsKappaHopPolicy G κ (locMWIter G β κ s₀ a₀ τ η Qhat π₀ p) := by
  cases p with
  | zero => exact hπ₀
  | succ _ => exact isKappaHopPolicy_locMWStep G β κ s₀ a₀ τ η Qhat _

/-- Effective regularity parameter $\tilde{\sigma} = (2 f(\kappa)\varepsilon + \nu')/(n\tau)$. -/
noncomputable abbrev locAggSigma [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    (ν' ε τ : ℝ) : ℝ :=
  (2 * (maxNhdSize G κ : ℝ) * ε + ν') / ((Fintype.card V : ℝ) * τ)

/-- Effective second-order decay constant
$\tilde{\nu}_H = \max(4, 2^{\mu+1})\nu' + 4 f(\kappa)(\kappa + 1)^\mu \varepsilon$. -/
noncomputable abbrev locAggNuH [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    (ν' μ ε : ℝ) : ℝ :=
  max 4 ((2 : ℝ) ^ (μ + 1)) * ν' + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε

end LocalizedAggregateQAndMW

section SecondOrderLocAggQ

private lemma extendSub_ne {X : V → Type*} {J : Set V} (x₀ : ∀ k, X k) {x y : ∀ k, X k} {m : V}
    (h : ∀ k, k ≠ m → x k = y k) : ∀ k, k ≠ m → extendSub J x₀ x k = extendSub J x₀ y k :=
  fun k hk ↦ by by_cases hm : k ∈ J <;> simp [hm, extendSub_of_mem, extendSub_of_notMem, h k hk]

section Basic
variable [Fintype V]

/-- Second-order interaction matrix $\tilde{H}$ whose $i$-th row is $H^{\tilde{Q}^i}_{i,:}$. -/
noncomputable def locAggSecondMat (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S)
    (a₀ : JointAction A) (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ) :
    Matrix V V ℝ := fun i j ↦ qSecondInterMat (locAggQ G β κ s₀ a₀ Qhat i) i j

lemma locAggSecondMat_def (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ) (i j : V) :
    locAggSecondMat G β κ s₀ a₀ Qhat i j = qSecondInterMat (locAggQ G β κ s₀ a₀ Qhat i) i j := rfl

lemma locAggSecondMat_nonneg (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ) (i j : V) :
    0 ≤ locAggSecondMat G β κ s₀ a₀ Qhat i j := qSecondInterMat_nonneg _ i j

lemma locAggSecondMat_eq_zero_of_notMem (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S)
    (a₀ : JointAction A) (Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ)
    {i j : V} (hj : j ∉ hopNhd G κ i) : locAggSecondMat G β κ s₀ a₀ Qhat i j = 0 := by
  classical
  refine le_antisymm ?_ (locAggSecondMat_nonneg G β κ s₀ a₀ Qhat i j)
  rw [locAggSecondMat_def, qSecondInterMat_def]; refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨s₁, s₂, s₃, s₄, a₁, a₂, a₃, a₄, _, hjk, rfl⟩
  have ha : ∀ k ∈ hopNhd G κ i, s₁ k = s₃ k ∧ a₁ k = a₃ k ∧ s₂ k = s₄ k ∧ a₂ k = a₄ k :=
    fun k hk ↦ hjk k fun hkj ↦ hj (hkj ▸ hk)
  simp only [locAggQ_def, extendSub_congr s₀ fun k hk ↦ (ha k hk).1,
    extendSub_congr s₀ fun k hk ↦ (ha k hk).2.2.1, extendSub_congr a₀ fun k hk ↦ (ha k hk).2.1,
    extendSub_congr a₀ fun k hk ↦ (ha k hk).2.2.2, sub_self, abs_zero, le_rfl]

end Basic

private lemma min_qInterMat_mul_rpow_le [Fintype V] {ν' μ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (i ℓ j : V) :
    min (qInterMat Q ℓ i) (qInterMat Q ℓ j) * ((G.dist i j : ℝ) + 1) ^ μ ≤
      (max 2 ((2 : ℝ) ^ μ) / 2) * (qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ +
        qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
  have hμ := hQ.2.1; by_cases hril : G.Reachable i ℓ
  · by_cases hrlj : G.Reachable ℓ j
    · have hd : (G.dist i j : ℝ) + 1 ≤ ((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1) := by
        have : (G.dist i j : ℝ) ≤ (G.dist i ℓ : ℝ) + (G.dist ℓ j : ℝ) := by
          exact_mod_cast hril.dist_triangle_left j
        linarith
      have h1 := Real.rpow_le_rpow (by positivity) hd hμ.le
      have hnn : 0 ≤ ((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ := by positivity
      have hp : ((G.dist i j : ℝ) + 1) ^ μ ≤
          max 2 ((2 : ℝ) ^ μ) * (((G.dist i ℓ : ℝ) + 1) ^ μ + ((G.dist ℓ j : ℝ) + 1) ^ μ) / 2 := by
        rcases le_or_gt μ 1 with hμ1 | hμ1
        · have hsub := Real.rpow_add_le_add_rpow (by positivity : (0 : ℝ) ≤ (G.dist i ℓ : ℝ) + 1)
            (by positivity : (0 : ℝ) ≤ (G.dist ℓ j : ℝ) + 1) hμ.le hμ1
          have := mul_le_mul_of_nonneg_right (le_max_left 2 ((2 : ℝ) ^ μ)) hnn; linarith
        · have hconv := (convexOn_rpow hμ1.le).2 (by positivity : (0 : ℝ) ≤ (G.dist i ℓ : ℝ) + 1)
            (by positivity : (0 : ℝ) ≤ (G.dist ℓ j : ℝ) + 1)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simp only [smul_eq_mul] at hconv
          rw [show (1 / 2 : ℝ) * ((G.dist i ℓ : ℝ) + 1) + (1 / 2 : ℝ) * ((G.dist ℓ j : ℝ) + 1) =
            2⁻¹ * (((G.dist i ℓ : ℝ) + 1) + ((G.dist ℓ j : ℝ) + 1)) by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ μ)] at hconv
          have := mul_le_mul_of_nonneg_right (le_max_right 2 ((2 : ℝ) ^ μ)) hnn; linarith
      rw [G.dist_comm (u := i) (v := ℓ)] at hp
      exact (mul_le_mul_of_nonneg_left hp (le_min (qInterMat_nonneg Q ℓ i)
        (qInterMat_nonneg Q ℓ j))).trans ((mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
          (by positivity)).trans_eq' (by ring))
    · rw [hQ.2.2.2.1 ℓ j hrlj, min_eq_right (qInterMat_nonneg Q ℓ i), zero_mul]
      positivity [qInterMat_nonneg Q ℓ i]
  · rw [hQ.2.2.2.1 ℓ i (fun h ↦ hril h.symm), min_eq_left (qInterMat_nonneg Q ℓ j), zero_mul]
    positivity [qInterMat_nonneg Q ℓ j]

private lemma four_le_two_rpow_add_one {μ : ℝ} (hμ : 1 ≤ μ) : (4 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) := by
  have : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  norm_num at this; exact this

section Decay
variable [Fintype V] [Nonempty V] [∀ k, Finite (S k)] [∀ k, Finite (A k)]

lemma locAggSecondMat_le (G : SimpleGraph V) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {Q : V → JointState S → JointAction A → ℝ}
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε)
    (i j : V) [DecidablePred (· ∈ hopNhd G κ i)] :
    locAggSecondMat G β κ s₀ a₀ Qhat i j ≤
      (2 / (Fintype.card V : ℝ)) * ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) +
        4 * ((Finset.univ.filter (· ∈ hopNhd G κ i)).card / (Fintype.card V : ℝ)) * ε := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [locAggSecondMat_def, qSecondInterMat_def]
  refine Real.sSup_le ?_ (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦
    le_min (qInterMat_nonneg Q ℓ i) (qInterMat_nonneg Q ℓ j))) (by positivity))
  rintro _ ⟨s₁, s₂, s₃, s₄, a₁, a₂, a₃, a₄, hi, hj, rfl⟩
  let u := extendSub (hopNhd G κ i) s₀; let b := extendSub (hopNhd G κ i) a₀
  have hterm : ∀ ℓ : V, |(Qhat ℓ (betaHopProj G S A β ℓ (u s₁, b a₁)) -
      Qhat ℓ (betaHopProj G S A β ℓ (u s₂, b a₂))) - (Qhat ℓ (betaHopProj G S A β ℓ (u s₃, b a₃))
      - Qhat ℓ (betaHopProj G S A β ℓ (u s₄, b a₄)))| ≤
      2 * min (qInterMat Q ℓ i) (qInterMat Q ℓ j) + 4 * ε := fun ℓ ↦ by
    have hq_min : |(Q ℓ (u s₁) (b a₁) - Q ℓ (u s₂) (b a₂)) -
        (Q ℓ (u s₃) (b a₃) - Q ℓ (u s₄) (b a₄))| ≤
        2 * min (qInterMat Q ℓ i) (qInterMat Q ℓ j) := by
      rw [mul_min_of_nonneg _ _ zero_le_two]; refine le_min ((abs_sub _ _).trans ((add_le_add
        (abs_sub_le_qInterMat Q ℓ i (fun k hk ↦ ⟨extendSub_ne s₀ (fun m hm ↦ (hi m hm).1) k hk,
          extendSub_ne a₀ (fun m hm ↦ (hi m hm).2.1) k hk⟩))
        (abs_sub_le_qInterMat Q ℓ i (fun k hk ↦ ⟨extendSub_ne s₀ (fun m hm ↦ (hi m hm).2.2.1) k hk,
          extendSub_ne a₀ (fun m hm ↦ (hi m hm).2.2.2) k hk⟩))).trans_eq (two_mul _).symm)) ?_
      rw [show (Q ℓ (u s₁) (b a₁) - Q ℓ (u s₂) (b a₂)) - (Q ℓ (u s₃) (b a₃) - Q ℓ (u s₄) (b a₄)) =
        (Q ℓ (u s₁) (b a₁) - Q ℓ (u s₃) (b a₃)) - (Q ℓ (u s₂) (b a₂) - Q ℓ (u s₄) (b a₄)) by ring]
      exact (abs_sub _ _).trans ((add_le_add
        (abs_sub_le_qInterMat Q ℓ j (fun k hk ↦ ⟨extendSub_ne s₀ (fun m hm ↦ (hj m hm).1) k hk,
          extendSub_ne a₀ (fun m hm ↦ (hj m hm).2.1) k hk⟩))
        (abs_sub_le_qInterMat Q ℓ j (fun k hk ↦ ⟨extendSub_ne s₀ (fun m hm ↦ (hj m hm).2.2.1) k hk,
          extendSub_ne a₀ (fun m hm ↦ (hj m hm).2.2.2) k hk⟩))).trans_eq (two_mul _).symm)
    have ha := fun s' a' ↦ (abs_sub_comm _ _).trans_le (hQhat ℓ s' a')
    have ⟨_, _⟩ := abs_le.mp (ha (u s₁) (b a₁)); have ⟨_, _⟩ := abs_le.mp (ha (u s₂) (b a₂))
    have ⟨_, _⟩ := abs_le.mp (ha (u s₃) (b a₃)); have ⟨_, _⟩ := abs_le.mp (ha (u s₄) (b a₄))
    have ⟨_, _⟩ := abs_le.mp hq_min; exact abs_le.mpr ⟨by linarith, by linarith⟩
  let F := Finset.univ.filter (fun x : V ↦ x ∈ hopNhd G κ i)
  rw [show (locAggQ G β κ s₀ a₀ Qhat i s₁ a₁ - locAggQ G β κ s₀ a₀ Qhat i s₂ a₂) -
        (locAggQ G β κ s₀ a₀ Qhat i s₃ a₃ - locAggQ G β κ s₀ a₀ Qhat i s₄ a₄) =
      (∑ ℓ ∈ F, ((Qhat ℓ (betaHopProj G S A β ℓ (u s₁, b a₁)) -
          Qhat ℓ (betaHopProj G S A β ℓ (u s₂, b a₂))) -
          (Qhat ℓ (betaHopProj G S A β ℓ (u s₃, b a₃)) -
          Qhat ℓ (betaHopProj G S A β ℓ (u s₄, b a₄))))) / (Fintype.card V : ℝ) by
    simp only [locAggQ_def, ← sub_div, ← Finset.sum_sub_distrib]; rfl, abs_div, abs_of_pos hnpos]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun ℓ _ _ ↦
    le_min (qInterMat_nonneg Q ℓ i) (qInterMat_nonneg Q ℓ j)
  have hsum_le : |∑ ℓ ∈ F, ((Qhat ℓ (betaHopProj G S A β ℓ (u s₁, b a₁)) -
      Qhat ℓ (betaHopProj G S A β ℓ (u s₂, b a₂))) - (Qhat ℓ (betaHopProj G S A β ℓ (u s₃, b a₃))
      - Qhat ℓ (betaHopProj G S A β ℓ (u s₄, b a₄))))| ≤
      2 * ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j) + 4 * (F.card : ℝ) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; linarith
  exact (div_le_div_of_nonneg_right hsum_le hnpos.le).trans_eq (by dsimp only [F]; ring)

/-- Spatial decay of $\tilde{H}$ (`lem:H_tilde_q_i`, repaired for all $\mu > 0$). -/
theorem isDecayMatrix_locAggQ_rowMatrix (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε : ℝ} {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε) :
    IsDecayMatrix G (locAggNuH G κ ν' μ ε) μ (locAggSecondMat G β κ s₀ a₀ Qhat) := by
  classical
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos; have hμ := hQ.2.1
  let F : V → Finset V := fun c ↦ Finset.univ.filter (fun x : V ↦ x ∈ hopNhd G κ c)
  let W : V → V → ℝ := fun i j ↦
    (2 / (Fintype.card V : ℝ)) * ∑ ℓ : V, min (qInterMat Q ℓ i) (qInterMat Q ℓ j)
  have hW_nn : ∀ i j : V, 0 ≤ W i j * ((G.dist i j : ℝ) + 1) ^ μ := fun i j ↦
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦
      le_min (qInterMat_nonneg Q ℓ i) (qInterMat_nonneg Q ℓ j))) (by positivity)
  have hmax_eq : 2 * (max 2 ((2 : ℝ) ^ μ) / 2) = max 4 ((2 : ℝ) ^ (μ + 1)) / 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; rcases le_or_gt 2 ((2 : ℝ) ^ μ) with h2 | h2
    · rw [max_eq_right h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h2.le, max_eq_left (by linarith)]; ring
  have hW_row : ∀ i : V, ∑ j : V, W i j * ((G.dist i j : ℝ) + 1) ^ μ ≤
      max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := fun i ↦ by
    have hsum1 : ∑ j : V, W i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ (2 * (max 2 ((2 : ℝ) ^ μ) / 2)) /
        (Fintype.card V : ℝ) * ((∑ _j : V, ∑ ℓ : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ)
          + ∑ ℓ : V, ∑ j : V, qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ) := by
      simp only [W, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum
        fun ℓ _ ↦ min_qInterMat_mul_rpow_le hQ i ℓ j) (by positivity)).trans_eq ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j ℓ ↦ qInterMat Q ℓ j * ((G.dist ℓ j : ℝ) + 1) ^ μ)]; ring
    exact hsum1.trans ((mul_le_mul_of_nonneg_left (add_le_add
      ((Finset.sum_le_sum fun _ _ ↦ hQ.2.2.2.2.2 i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
      ((Finset.sum_le_sum fun ℓ _ ↦ hQ.2.2.2.2.1 ℓ).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))) (by positivity)).trans_eq
      (by rw [hmax_eq]; field_simp [hnpos.ne']; ring))
  have hW_col : ∀ j : V, ∑ i : V, W i j * ((G.dist i j : ℝ) + 1) ^ μ ≤
      max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := fun j ↦ (Finset.sum_congr rfl fun i _ ↦ by
    simp only [W, G.dist_comm (u := i) (v := j),
      min_comm (qInterMat Q _ i) (qInterMat Q _ j)]).trans_le (hW_row j)
  have hterm_in : ∀ i j : V, j ∈ hopNhd G κ i →
      locAggSecondMat G β κ s₀ a₀ Qhat i j * ((G.dist i j : ℝ) + 1) ^ μ ≤
        W i j * ((G.dist i j : ℝ) + 1) ^ μ +
          4 * ((maxNhdSize G κ : ℝ) / (Fintype.card V : ℝ)) * ((κ : ℝ) + 1) ^ μ * ε :=
    fun i j hj ↦ by
    have hd : (G.dist i j : ℝ) + 1 ≤ (κ : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (dist_le_of_mem_hopNhd hj)
    have hpow := Real.rpow_le_rpow (by positivity) hd hμ.le
    have hcard : ((F i).card : ℝ) ≤ maxNhdSize G κ := by
      exact_mod_cast card_hopNhd_le_maxNhdSize G κ i
    have hle := mul_le_mul_of_nonneg_right (locAggSecondMat_le G β κ s₀ a₀ hε hQhat i j)
      (by positivity : (0 : ℝ) ≤ ((G.dist i j : ℝ) + 1) ^ μ)
    have h2 : 4 * (((F i).card : ℝ) / (Fintype.card V : ℝ)) * ε * ((G.dist i j : ℝ) + 1) ^ μ ≤
        4 * ((maxNhdSize G κ : ℝ) / (Fintype.card V : ℝ)) * ((κ : ℝ) + 1) ^ μ * ε :=
      (by gcongr : 4 * (((F i).card : ℝ) / (Fintype.card V : ℝ)) * ε *
          ((G.dist i j : ℝ) + 1) ^ μ ≤
        4 * ((maxNhdSize G κ : ℝ) / (Fintype.card V : ℝ)) * ε * ((κ : ℝ) + 1) ^ μ).trans_eq
        (by ring)
    rw [add_mul] at hle; linarith [hle, h2]
  have hcard_sum : ∀ c : V, ((F c).card : ℝ) *
      (4 * ((maxNhdSize G κ : ℝ) / (Fintype.card V : ℝ)) * ((κ : ℝ) + 1) ^ μ * ε) ≤
      4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε := fun c ↦ by
    have hdiv : ((F c).card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by
      exact_mod_cast (Finset.card_filter_le Finset.univ (· ∈ hopNhd G κ c)).trans_eq
        Finset.card_univ)
    exact ((mul_le_mul_of_nonneg_right hdiv (by positivity :
      0 ≤ 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε)).trans_eq (one_mul _)).trans_eq'
      (by ring)
  refine ⟨by have := hQ.1; positivity, hμ, locAggSecondMat_nonneg G β κ s₀ a₀ Qhat,
    fun i j hnr ↦ locAggSecondMat_eq_zero_of_notMem G β κ s₀ a₀ Qhat fun hj ↦
      hnr (reachable_of_mem_hopNhd hj), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hcomp : ∑ j ∈ (F i)ᶜ, locAggSecondMat G β κ s₀ a₀ Qhat i j *
        ((G.dist i j : ℝ) + 1) ^ μ = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [locAggSecondMat_eq_zero_of_notMem G β κ s₀ a₀ Qhat (by simpa [F] using hj), zero_mul]
    rw [← Finset.sum_add_sum_compl (F i), hcomp, add_zero]
    refine (Finset.sum_le_sum fun j hj ↦ hterm_in i j (Finset.mem_filter.mp hj).2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ hW_nn i j).trans (hW_row i)) (hcard_sum i)
  · have hcomp : ∑ i ∈ (F j)ᶜ, locAggSecondMat G β κ s₀ a₀ Qhat i j *
        ((G.dist i j : ℝ) + 1) ^ μ = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi' : i ∉ hopNhd G κ j := by simpa [F] using hi
      rw [locAggSecondMat_eq_zero_of_notMem G β κ s₀ a₀ Qhat
        (fun h ↦ hi' ((mem_hopNhd_comm G).mp h)), zero_mul]
    rw [← Finset.sum_add_sum_compl (F j), hcomp, add_zero]
    refine (Finset.sum_le_sum fun i hi ↦
      hterm_in i j ((mem_hopNhd_comm G).mpr (Finset.mem_filter.mp hi).2)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ hW_nn i j).trans (hW_col j)) (hcard_sum j)

lemma isDecayMatrix_locAggQ_rowMatrix_of_one_le (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε : ℝ} (hμ : 1 ≤ μ) {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε) :
    IsDecayMatrix G
      ((2 : ℝ) ^ (μ + 1) * ν' + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε)
      μ (locAggSecondMat G β κ s₀ a₀ Qhat) := by
  simpa only [locAggNuH, max_eq_right (four_le_two_rpow_add_one hμ)] using
    isDecayMatrix_locAggQ_rowMatrix β κ s₀ a₀ hQ hε hQhat

end Decay
end SecondOrderLocAggQ

section LocMWRegularityAndDecay

private lemma row_sum_le_nu [Fintype V] {ν μ : ℝ} {M : Matrix V V ℝ} (hM : IsDecayMatrix G ν μ M)
    (i : V) : ∑ j : V, M i j ≤ ν :=
  (Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_right (hM.2.2.1 i j)
    (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hM.2.1.le)).trans
    (hM.2.2.2.2.1 i)

private lemma col_sum_le_nu [Fintype V] {ν μ : ℝ} {M : Matrix V V ℝ} (hM : IsDecayMatrix G ν μ M)
    (j : V) : ∑ i : V, M i j ≤ ν :=
  (Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hM.2.2.1 i j)
    (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hM.2.1.le)).trans
    (hM.2.2.2.2.2 j)

private lemma abs_sum_otherTypeDist_mul_le [Fintype V] [DecidableEq V] [∀ k, Fintype (A k)]
    (π : ∀ k : V, PMF (A k)) (i : V) (f : OtherTypes A i → ℝ) {M : ℝ} (hf : ∀ ao, |f ao| ≤ M) :
    |∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao * f ao| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ao : OtherTypes A i, |otherTypeDist (fun k ↦ (π k).toProbDist) i ao * f ao|
      = ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao * |f ao| :=
        Finset.sum_congr rfl fun ao _ ↦ by
          rw [abs_mul, abs_of_nonneg (otherTypeDist_nonneg (fun k ↦ (π k).toProbDist_nonneg) i ao)]
    _ ≤ ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao * M :=
        Finset.sum_le_sum fun ao _ ↦ mul_le_mul_of_nonneg_left (hf ao)
          (otherTypeDist_nonneg (fun k ↦ (π k).toProbDist_nonneg) i ao)
    _ = M := by
        rw [← Finset.sum_mul, sum_otherTypeDist (fun k ↦ (π k).isProbDist_toProbDist) i, one_mul]

private lemma pmfTvDist_le_of_log_diff_div [Fintype V] [Nonempty V] [∀ k, Fintype (A k)] {i : V}
    {d₁ d₂ : PMF (A i)} {σ Δ τ : ℝ} (hτ : 0 < τ) (hΔ0 : 0 ≤ Δ) (hΔ2 : Δ ≤ τ / 2)
    (h1 : IsSigmaRegular σ d₁) (h2 : IsSigmaRegular σ d₂)
    (hdiff : ∀ a b : A i, |(Real.log (d₁ a).toReal - Real.log (d₁ b).toReal) -
      (Real.log (d₂ a).toReal - Real.log (d₂ b).toReal)| ≤ Δ / τ) :
    pmfTvDist d₁ d₂ ≤ ((actionMax A : ℝ) ^ 2 * Real.exp σ / τ) * Δ := by
  have hε0 : 0 ≤ Δ / τ := div_nonneg hΔ0 hτ.le
  have hε2 : Δ / τ ≤ 1 / 2 := (div_le_iff₀ hτ).mpr (by linarith)
  have hcard : (Fintype.card (A i) : ℝ) ^ 2 ≤ (actionMax A : ℝ) ^ 2 := by
    gcongr; exact Nat.cast_le.mpr (card_le_actionMax A i)
  refine (pmfTvDist_le_of_isSigmaRegular_log_diff hε0 h1 h2 hdiff).trans ?_
  have h1 : (1 / 2 : ℝ) * (Fintype.card (A i) : ℝ) ^ 2 * Real.exp σ * (Real.exp (Δ / τ) - 1) ≤
      (1 / 2 : ℝ) * (actionMax A : ℝ) ^ 2 * Real.exp σ * (Real.exp (Δ / τ) - 1) := by
    gcongr; exact sub_nonneg.mpr (Real.one_le_exp hε0)
  exact h1.trans ((mul_le_mul_of_nonneg_left (exp_sub_one_le_two_mul hε0 hε2)
    (by positivity)).trans_eq (by ring))

private lemma log_gibbsPMF_sub' {α : Type*} [Fintype α] [Nonempty α] (τ : ℝ) (q : α → ℝ)
    (a b : α) :
    Real.log (gibbsPMF τ q a).toReal - Real.log (gibbsPMF τ q b).toReal = (q a - q b) / τ := by
  rw [toReal_gibbsPMF_apply, toReal_gibbsPMF_apply,
    ← Real.log_div (gibbsWeight_pos τ q a).ne' (gibbsWeight_pos τ q b).ne',
    gibbsWeight_def, gibbsWeight_def, div_div_div_cancel_right₀ (Finset.sum_pos
      (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne', ← Real.exp_sub, sub_div, Real.log_exp]

private lemma abs_locAggQ_sub_le [Fintype V] [DecidableEq V] [Nonempty V] [∀ k, Finite (S k)]
    [∀ k, Finite (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) {ν' μ ε : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε) (i : V)
    (s : JointState S) (ao : OtherTypes A i) (a_i a_i' : A i) :
    |locAggQ G β κ s₀ a₀ Qhat i s (extendProfile i a_i ao) -
        locAggQ G β κ s₀ a₀ Qhat i s (extendProfile i a_i' ao)| ≤
      (2 * (maxNhdSize G κ : ℝ) * ε + ν') / (Fintype.card V : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let F := Finset.univ.filter (fun j : V ↦ j ∈ hopNhd G κ i)
  let sbar := extendSub (hopNhd G κ i) s₀ s
  let a1 := extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)
  let a2 := extendSub (hopNhd G κ i) a₀ (extendProfile i a_i' ao)
  have hpt : ∀ j ∈ F, |Qhat j (betaHopProj G S A β j (sbar, a1)) -
      Qhat j (betaHopProj G S A β j (sbar, a2))| ≤ 2 * ε + qInterMat Q j i := fun j _ ↦ by
    have ⟨_, _⟩ := abs_le.mp ((abs_sub_comm _ _).trans_le (hQhat j sbar a1))
    have ⟨_, _⟩ := abs_le.mp ((abs_sub_comm _ _).trans_le (hQhat j sbar a2))
    have ⟨_, _⟩ := abs_le.mp (abs_sub_le_qInterMat Q j i (s := sbar) (s' := sbar)
      (a := a1) (a' := a2) fun k hk ↦ ⟨rfl, extendSub_ne a₀ (fun m hm ↦ by simp [hm]) k hk⟩)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard : (F.card : ℝ) ≤ maxNhdSize G κ := by exact_mod_cast card_hopNhd_le_maxNhdSize G κ i
  rw [show locAggQ G β κ s₀ a₀ Qhat i s (extendProfile i a_i ao) -
        locAggQ G β κ s₀ a₀ Qhat i s (extendProfile i a_i' ao) =
      (∑ j ∈ F, (Qhat j (betaHopProj G S A β j (sbar, a1)) -
        Qhat j (betaHopProj G S A β j (sbar, a2)))) / (Fintype.card V : ℝ) by
    simp only [locAggQ_def, ← sub_div, ← Finset.sum_sub_distrib]; rfl, abs_div, abs_of_pos hnpos]
  refine div_le_div_of_nonneg_right (((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hpt)).trans ?_) hnpos.le
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact (add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard zero_le_two)
    hε).trans_eq' (by ring)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
    fun j _ _ ↦ qInterMat_nonneg Q j i)).trans (add_le_add le_rfl (col_sum_le_nu hQ i))

private lemma abs_mwExpectedQ_diff_policy_le' [Fintype V] [DecidableEq V] [∀ i, Finite (S i)]
    [∀ i, Fintype (A i)] (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π π' : ∀ i : V, PMF (A i)) (i : V) (a_i a_i' : A i) :
    |(mwExpectedQ Q s π i a_i - mwExpectedQ Q s π i a_i') -
        (mwExpectedQ Q s π' i a_i - mwExpectedQ Q s π' i a_i')| ≤
      ∑ ℓ : V, pmfTvDist (π ℓ) (π' ℓ) * qSecondInterMat Q i ℓ := by
  let f : JointAction A → ℝ :=
    fun a ↦ Q s (Function.update a i a_i) - Q s (Function.update a i a_i')
  have hexpect : ∀ p : ∀ k : V, PMF (A k), ∑ a : JointAction A, (prodPMF p a).toReal * f a =
      mwExpectedQ Q s p i a_i - mwExpectedQ Q s p i a_i' := fun p ↦ by
    rw [sum_typeProfile_eq_sum_otherTypes i]
    have hpt : ∀ b_i : A i, ∀ ao : OtherTypes A i,
        (prodPMF p (extendProfile i b_i ao)).toReal * f (extendProfile i b_i ao) =
          (p i b_i).toReal * (otherTypeDist (fun j ↦ (p j).toProbDist) i ao *
            (Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao))) := fun b_i ao ↦ by
      rw [toReal_prodPMF_apply]
      change (∏ j : V, (p j (extendProfile i b_i ao j)).toReal) * _ = _
      rw [show ∏ j : V, (p j (extendProfile i b_i ao j)).toReal =
        prodTypeDist (fun j ↦ (p j).toProbDist) (extendProfile i b_i ao) from rfl,
        prodTypeDist_extendProfile, PMF.toProbDist_apply]
      dsimp only [f]
      rw [show Function.update (extendProfile i b_i ao) i a_i = extendProfile i a_i ao from
          funext fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*],
        show Function.update (extendProfile i b_i ao) i a_i' = extendProfile i a_i' ao from
          funext fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*]]; ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      mwExpectedQ_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hexpect π, ← hexpect π']
  let δ : V → ℝ := fun ℓ ↦ if ℓ = i then 0 else qSecondInterMat Q i ℓ
  have hf : ∀ ℓ : V, ∀ a a' : JointAction A, (∀ k, k ≠ ℓ → a k = a' k) → |f a - f a'| ≤ δ ℓ :=
    fun ℓ a a' haa' ↦ by
    by_cases hℓi : ℓ = i
    · subst hℓi; simp only [δ, ↓reduceIte, f]
      rw [show Function.update a ℓ a_i = Function.update a' ℓ a_i from funext fun k ↦ by
          rcases eq_or_ne k ℓ with rfl | hk <;> simp [*, haa' k],
        show Function.update a ℓ a_i' = Function.update a' ℓ a_i' from funext fun k ↦ by
          rcases eq_or_ne k ℓ with rfl | hk <;> simp [*, haa' k], sub_self, abs_zero]
    · simp only [δ, hℓi, ↓reduceIte, f]
      refine abs_secondDiff_le_qSecondInterMat Q i ℓ (s₁ := s) (s₂ := s) (s₃ := s) (s₄ := s)
        (a₁ := Function.update a i a_i) (a₂ := Function.update a i a_i')
        (a₃ := Function.update a' i a_i) (a₄ := Function.update a' i a_i')
        (fun k hk ↦ by simp [hk]) (fun k hk ↦ ⟨rfl, ?_, rfl, ?_⟩) <;>
        · rcases eq_or_ne k i with rfl | hki <;> simp [*, haa' k hk]
  refine (pmfTvDist_prodPMF_expect_le π π' f (fun ℓ ↦ by
    by_cases h : ℓ = i <;> simp [δ, h, qSecondInterMat_nonneg]) hf).trans
    (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (by
      by_cases h : ℓ = i <;> simp [δ, h, qSecondInterMat_nonneg]) (pmfTvDist_nonneg (π ℓ) (π' ℓ)))

private lemma abs_mwExpectedQ_diff_state_le' [Fintype V] [DecidableEq V] [∀ i, Finite (S i)]
    [∀ i, Fintype (A i)] (Q : JointState S → JointAction A → ℝ) {s s' : JointState S} {j : V}
    (hs : ∀ k, k ≠ j → s k = s' k) (π : ∀ i : V, PMF (A i)) (i : V) (a_i a_i' : A i) :
    |(mwExpectedQ Q s π i a_i - mwExpectedQ Q s π i a_i') -
        (mwExpectedQ Q s' π i a_i - mwExpectedQ Q s' π i a_i')| ≤ qSecondInterMat Q i j := by
  simp only [mwExpectedQ_def, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ ao : OtherTypes A i,
      (otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s (extendProfile i a_i ao) -
        otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s (extendProfile i a_i' ao)) -
       (otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s' (extendProfile i a_i ao) -
        otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s' (extendProfile i a_i' ao)) =
      otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
        ((Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao)) -
         (Q s' (extendProfile i a_i ao) - Q s' (extendProfile i a_i' ao))) from fun _ ↦ by ring]
  exact abs_sum_otherTypeDist_mul_le π i _ fun ao ↦ abs_secondDiff_le_qSecondInterMat Q i j
    (fun k hk ↦ ⟨rfl, by simp [hk], rfl, by simp [hk]⟩) fun k hk ↦ ⟨hs k hk, rfl, hs k hk, rfl⟩

section RegDecay
variable [Fintype V] [DecidableEq V] [Nonempty V] [∀ k, Finite (S k)] [∀ k, Fintype (A k)]
  [∀ k, Nonempty (A k)]

/-- Regularity of `locMWStep τ (1 / τ)` (`lem:policy_improvement_error_restated` part (a) step). -/
lemma isSigmaRegular_locMWStep_one_div (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε τ : ℝ} (hτ : 0 < τ) {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε)
    (π : Policy V S A) :
    IsPolicySigmaRegular (locAggSigma G κ ν' ε τ)
      (locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat π) := by
  intro i s; rw [locMWStep_one_div G β κ s₀ a₀ hτ.ne']
  let sbar := extendSub (hopNhd G κ i) s₀ s; let πbar : ∀ k : V, PMF (A k) := fun k ↦ π k sbar
  have hq_diff : ∀ a_i a_i' : A i, mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i a_i -
        mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i a_i' ≤
      (2 * (maxNhdSize G κ : ℝ) * ε + ν') / (Fintype.card V : ℝ) := fun a_i a_i' ↦ by
    rw [mwExpectedQ_def, mwExpectedQ_def, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    exact (le_abs_self _).trans (abs_sum_otherTypeDist_mul_le πbar i _ fun ao ↦
      abs_locAggQ_sub_le β κ s₀ a₀ hQ hε hQhat i sbar ao a_i a_i')
  intro a_i a_i'; rw [toReal_gibbsPMF_apply, toReal_gibbsPMF_apply]
  have hexp_le := Real.exp_le_exp.mpr
    ((div_le_div_of_nonneg_right (hq_diff a_i a_i') hτ.le).trans_eq (div_div _ _ _))
  rw [show gibbsWeight τ (mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i) a_i =
      Real.exp ((mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i a_i -
          mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i a_i') / τ) *
        gibbsWeight τ (mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) sbar πbar i) a_i' by
    simp only [gibbsWeight_def, sub_div, Real.exp_sub, div_mul_div_cancel₀ (Real.exp_pos _).ne']]
  exact mul_le_mul_of_nonneg_right hexp_le (gibbsWeight_nonneg _ _ _)

/-- Part (a) of `lem:policy_improvement_error_restated`. -/
theorem locMWIter_isPolicySigmaRegular (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε τ : ℝ} (hτ : 0 < τ) {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε) (p : ℕ) :
    IsPolicySigmaRegular (locAggSigma G κ ν' ε τ)
      (locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) p) := by
  cases p with
  | zero => exact fun _ _ ↦ isSigmaRegular_uniformFintype (by have := hQ.1; positivity)
  | succ _ => exact isSigmaRegular_locMWStep_one_div β κ s₀ a₀ hτ hQ hε hQhat _

/-- Part (b) of `lem:policy_improvement_error_restated`: every iterate of `locMWIter` from
`uniformPolicy` satisfies $(\tilde{\nu}, \mu)$-spatial decay. -/
theorem locMWIter_isPolicyDecay (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) {ν' μ ε τ : ℝ}
    (hτ : 0 < τ) {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ} (hε : 0 ≤ ε)
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε)
    (h4 : 4 * locAggNuH G κ ν' μ ε ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) * locAggNuH G κ ν' μ ε < τ)
    (p : ℕ) :
    IsPolicyDecay G
      (((actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) * locAggNuH G κ ν' μ ε) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) * locAggNuH G κ ν' μ ε))
      μ (locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) p) := by
  let σ_tilde := locAggSigma G κ ν' ε τ; let nuH_tilde := locAggNuH G κ ν' μ ε
  let α_tilde := (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH_tilde
  let ν_tilde := α_tilde / (τ - α_tilde); let c := (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ
  let H := locAggSecondMat G β κ s₀ a₀ Qhat
  have hH := isDecayMatrix_locAggQ_rowMatrix β κ s₀ a₀ hQ hε hQhat
  have hden_pos : 0 < τ - α_tilde := sub_pos.mpr hr
  have hν_nn : 0 ≤ ν_tilde :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hH.1) hden_pos.le
  have hc_nn : 0 ≤ c := by positivity
  have hreg := locMWIter_isPolicySigmaRegular β κ s₀ a₀ hτ hQ hε hQhat
  let πseq : ℕ → Policy V S A := locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A)
  induction p with
  | zero =>
    exact IsDecayMatrix.le_of_entrywise (IsDecayMatrix.zero G hν_nn hQ.2.1)
      (policyInterMat_nonneg _) fun i j ↦ policyInterMat_le_of_forall _ i j (by simp)
        fun _ _ _ ↦ by simp [locMWIter_zero, uniformPolicy_apply]
  | succ p ih =>
    have hZ_step : ∀ i j : V,
        policyInterMat (πseq (p + 1)) i j ≤ (c • (H * policyInterMat (πseq p) + H)) i j := by
      intro i j
      refine policyInterMat_le_of_forall _ i j (by
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
        exact mul_nonneg hc_nn (add_nonneg (Finset.sum_nonneg fun ℓ _ ↦
          mul_nonneg (hH.2.2.1 i ℓ) (policyInterMat_nonneg _ ℓ j)) (hH.2.2.1 i j)))
        fun s s' heq ↦ ?_
      let sbar := extendSub (hopNhd G κ i) s₀ s; let sbar' := extendSub (hopNhd G κ i) s₀ s'
      have hsbar : ∀ k, k ≠ j → sbar k = sbar' k := extendSub_ne s₀ heq
      let Δ := ∑ ℓ : V, H i ℓ * pmfTvDist (πseq p ℓ sbar) (πseq p ℓ sbar') + H i j
      have hΔ2 : Δ ≤ τ / 2 := by
        have hsum_le : ∑ ℓ : V, H i ℓ * pmfTvDist (πseq p ℓ sbar) (πseq p ℓ sbar') ≤ nuH_tilde :=
          (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (pmfTvDist_le_one _ _)
            (hH.2.2.1 i ℓ)).trans (by simpa only [mul_one] using row_sum_le_nu hH i)
        have hij_le := (Finset.single_le_sum (fun ℓ _ ↦ hH.2.2.1 i ℓ)
          (Finset.mem_univ j)).trans (row_sum_le_nu hH i)
        linarith [h4]
      have hdiff : ∀ a b : A i, |(Real.log (πseq (p + 1) i s a).toReal -
            Real.log (πseq (p + 1) i s b).toReal) - (Real.log (πseq (p + 1) i s' a).toReal -
            Real.log (πseq (p + 1) i s' b).toReal)| ≤ Δ / τ := fun a b ↦ by
        dsimp only [πseq]
        rw [locMWIter_succ, locMWStep_one_div G β κ s₀ a₀ hτ.ne' Qhat _ i s,
          locMWStep_one_div G β κ s₀ a₀ hτ.ne' Qhat _ i s',
          log_gibbsPMF_sub', log_gibbsPMF_sub', ← sub_div, abs_div, abs_of_pos hτ]
        refine div_le_div_of_nonneg_right ?_ hτ.le
        have hI1 := abs_mwExpectedQ_diff_policy_le' (locAggQ G β κ s₀ a₀ Qhat i) sbar
          (fun k ↦ πseq p k sbar) (fun k ↦ πseq p k sbar') i a b
        have hI2 : _ ≤ H i j := abs_mwExpectedQ_diff_state_le' (locAggQ G β κ s₀ a₀ Qhat i) hsbar
          (fun k ↦ πseq p k sbar') i a b
        simp_rw [mul_comm (pmfTvDist _ _)] at hI1
        exact (abs_sub_le _ _ _).trans (add_le_add hI1 hI2)
      refine (pmfTvDist_le_of_log_diff_div hτ (add_nonneg (Finset.sum_nonneg fun ℓ _ ↦
        mul_nonneg (hH.2.2.1 i ℓ) (pmfTvDist_nonneg _ _)) (hH.2.2.1 i j)) hΔ2
        (hreg (p + 1) i s) (hreg (p + 1) i s') hdiff).trans ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun ℓ _ ↦
        mul_le_mul_of_nonneg_left (pmfTvDist_le_policyInterMat (πseq p) ℓ j hsbar)
          (hH.2.2.1 i ℓ)) le_rfl) hc_nn
    have hmat_dec : IsDecayMatrix G ν_tilde μ (c • (H * policyInterMat (πseq p) + H)) := by
      have hadd := (hH.mul ih).add_smul hc_nn hc_nn hH
      have hnu_eq : c * (nuH_tilde * ν_tilde) + c * nuH_tilde = ν_tilde := by
        have hcα : c * nuH_tilde = α_tilde / τ := by dsimp only [c, α_tilde]; ring
        rw [← mul_assoc, hcα]; dsimp only [ν_tilde]; field_simp [hτ.ne', hden_pos.ne']; ring
      rwa [← smul_add, hnu_eq] at hadd
    exact hmat_dec.le_of_entrywise (policyInterMat_nonneg _) hZ_step

lemma locMWIter_isPolicyDecay_of_one_le (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε τ : ℝ} (hμ : 1 ≤ μ) (hτ : 0 < τ) {Q : V → JointState S → JointAction A → ℝ}
    (hQ : IsQDecay G ν' μ Q) {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ}
    (hε : 0 ≤ ε) (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε)
    (h4 : 4 * ((2 : ℝ) ^ (μ + 1) * ν' +
        4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε) ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) *
        ((2 : ℝ) ^ (μ + 1) * ν' + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε) < τ)
    (p : ℕ) :
    IsPolicyDecay G
      (((actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) *
          ((2 : ℝ) ^ (μ + 1) * ν' + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε)) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (locAggSigma G κ ν' ε τ) *
          ((2 : ℝ) ^ (μ + 1) * ν' + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε)))
      μ (locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) p) := by
  have h2 := four_le_two_rpow_add_one hμ
  simpa only [locAggNuH, max_eq_right h2] using locMWIter_isPolicyDecay β κ s₀ a₀ hτ hQ hε hQhat
    (by simpa only [locAggNuH, max_eq_right h2] using h4)
    (by simpa only [locAggNuH, max_eq_right h2] using hr) p

end RegDecay
end LocMWRegularityAndDecay

section RestatedPolicyImprovementError

private lemma extendSub_extendSub {J : Set V} {X : V → Type*} (x₀ x : ∀ i : V, X i) :
    extendSub J x₀ (extendSub J x₀ x) = extendSub J x₀ x := by
  ext k; by_cases hk : k ∈ J <;> simp [hk]

private lemma half_le_dist_of_notMem_half_hopNhd {κ : ℕ} {i j : V} (hr : G.Reachable i j)
    (hj : j ∉ hopNhd G (κ / 2) i) : (κ : ℝ) / 2 + 1 ≤ (G.dist i j : ℝ) + 1 := by
  have hlt := lt_dist_of_notMem_hopNhd hr hj
  have hle : (κ : ℝ) ≤ 2 * (G.dist i j : ℝ) := by exact_mod_cast (by omega : κ ≤ 2 * G.dist i j)
  linarith

private lemma sum_notMem_half_hopNhd_le [Fintype V] {ν μ : ℝ} {A : Matrix V V ℝ}
    (hA : IsDecayMatrix G ν μ A) (i : V) (κ : ℕ)
    [DecidablePred (fun j : V ↦ j ∉ hopNhd G (κ / 2) i)] :
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G (κ / 2) i), A i j ≤
      ν / ((κ : ℝ) / 2 + 1) ^ μ := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _), Finset.sum_mul]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun j _ _ ↦ mul_nonneg (hA.2.2.1 i j) (by positivity)).trans
    (hA.2.2.2.2.1 i))
  by_cases hrij : G.Reachable i j
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (half_le_dist_of_notMem_half_hopNhd hrij (Finset.mem_filter.mp hj).2) hA.2.1.le)
      (hA.2.2.1 i j)
  · rw [hA.2.2.2.1 i j hrij, zero_mul, zero_mul]

private lemma sum_notMem_hopNhd_col_le [Fintype V] {ν μ : ℝ} {A : Matrix V V ℝ}
    (hA : IsDecayMatrix G ν μ A) (i : V) (κ : ℕ)
    [DecidablePred (fun j : V ↦ j ∉ hopNhd G κ i)] :
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i), A j i ≤ ν / ((κ : ℝ) + 1) ^ μ := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _), Finset.sum_mul]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun j _ _ ↦ mul_nonneg (hA.2.2.1 j i) (by positivity)).trans
    (hA.2.2.2.2.2 i))
  by_cases hrji : G.Reachable j i
  · have hlt : (κ : ℝ) < G.dist j i := by
      exact_mod_cast lt_dist_of_notMem_hopNhd hrji
        (fun h ↦ (Finset.mem_filter.mp hj).2 ((mem_hopNhd_comm G).mpr h))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hA.2.1.le) (hA.2.2.1 j i)
  · rw [hA.2.2.2.1 j i hrji, zero_mul, zero_mul]

private lemma pmfTvDist_extendSub_le_sum [Fintype V] [∀ k, Fintype (A k)] (ζ : Policy V S A)
    (κ : ℕ) (i j : V) (s₀ s : JointState S)
    [DecidablePred (fun ℓ : V ↦ ℓ ∉ hopNhd G κ i)] :
    pmfTvDist (ζ j (extendSub (hopNhd G κ i) s₀ s)) (ζ j s) ≤
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : V ↦ ℓ ∉ hopNhd G κ i), policyInterMat ζ j ℓ := by
  set Γ : Finset V := Finset.univ.filter (fun ℓ : V ↦ ℓ ∉ hopNhd G κ i)
  have hsp : spliceConfig Γ s₀ s = extendSub (hopNhd G κ i) s₀ s := by
    ext k; by_cases hk : k ∈ hopNhd G κ i
    · have hnotin : k ∉ Γ := fun h ↦ (Finset.mem_filter.mp h).2 hk
      rw [spliceConfig_of_notMem hnotin, extendSub_of_mem s₀ s hk]
    · have hin : k ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [spliceConfig_of_mem hin, extendSub_of_notMem s₀ s hk]
  rw [← hsp]
  induction Γ using Finset.cons_induction with
  | empty => simp
  | cons ℓ Γ' hℓ ih =>
    rw [spliceConfig_cons hℓ, Finset.sum_cons]
    exact (pmfTvDist_triangle _ (ζ j (spliceConfig Γ' s₀ s)) _).trans
      (add_le_add (pmfTvDist_le_policyInterMat ζ j ℓ fun k hk ↦ updateCoord_of_ne hk) ih)

/-- Error bound on `E_2` (`lem:E_2_bound`). -/
theorem lem_E2_bound [Fintype V] [DecidableEq V] [∀ k, Finite (S k)] [∀ k, Finite (A k)] (κ : ℕ)
    (s₀ s : JointState S) (a₀ : JointAction A) {ν' μ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (i j : V)
    (ao : OtherTypes A i) (a_i a'_i : A i) :
    |(Q j s (extendProfile i a_i ao) - Q j s (extendProfile i a'_i ao)) -
        (Q j (extendSub (hopNhd G κ i) s₀ s)
            (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
          Q j (extendSub (hopNhd G κ i) s₀ s)
            (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao)))| ≤
      2 * ν' / ((κ : ℝ) / 2 + 1) ^ μ := by
  let s_ext := extendSub (hopNhd G κ i) s₀ s
  have h2split : 2 * ν' / ((κ : ℝ) / 2 + 1) ^ μ =
      ν' / ((κ : ℝ) / 2 + 1) ^ μ + ν' / ((κ : ℝ) / 2 + 1) ^ μ := by ring
  by_cases hj : j ∈ hopNhd G (κ / 2) i
  · let r : ℕ := κ - κ / 2; have hrκ : κ / 2 + r = κ := by omega
    have hκ_le : (κ : ℝ) / 2 ≤ (r : ℝ) := by
      have : (κ : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : κ ≤ 2 * r)
      linarith
    have hsub : ∀ b_i : A i, |Q j s (extendProfile i b_i ao) -
          Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i b_i ao))| ≤
        ν' / ((κ : ℝ) / 2 + 1) ^ μ := fun b_i ↦ by
      refine (hQ.abs_sub_le_of_eqOn_hopNhd j r fun k hk ↦ ?_).trans
        (div_le_div_of_nonneg_left hQ.1 (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by linarith) hQ.2.1.le))
      have hkκ : k ∈ hopNhd G κ i := hrκ ▸ mem_hopNhd_add hj hk
      exact ⟨(extendSub_of_mem s₀ s hkκ).symm, (extendSub_of_mem a₀ _ hkκ).symm⟩
    rw [show (Q j s (extendProfile i a_i ao) - Q j s (extendProfile i a'_i ao)) -
          (Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
           Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao))) =
        (Q j s (extendProfile i a_i ao) -
            Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao))) -
          (Q j s (extendProfile i a'_i ao) -
            Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao))) by ring, h2split]
    exact (abs_sub _ _).trans (add_le_add (hsub a_i) (hsub a'_i))
  · let a_ext := extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)
    let a'_ext := extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao)
    have hq_le : qInterMat Q j i ≤ ν' / ((κ : ℝ) / 2 + 1) ^ μ := by
      by_cases hrji : G.Reachable j i
      · exact (hQ.entry_le_div j i).trans (div_le_div_of_nonneg_left hQ.1
          (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity)
            (half_le_dist_of_notMem_half_hopNhd hrji (fun h ↦ hj ((mem_hopNhd_comm G).mpr h)))
            hQ.2.1.le))
      · rw [hQ.2.2.2.1 j i hrji]; exact div_nonneg hQ.1 (by positivity)
    have h1 := abs_sub_le_qInterMat Q j i (s := s) (s' := s)
      (a := extendProfile i a_i ao) (a' := extendProfile i a'_i ao) fun k hk ↦ ⟨rfl, by simp [hk]⟩
    have h2 := abs_sub_le_qInterMat Q j i (s := s_ext) (s' := s_ext) (a := a_ext) (a' := a'_ext)
      fun k hk ↦ ⟨rfl, extendSub_ne a₀ (fun m hm ↦ by simp [hm]) k hk⟩
    dsimp only [s_ext, a_ext, a'_ext] at h2; rw [h2split]
    exact (abs_sub _ _).trans (add_le_add (h1.trans hq_le) (h2.trans hq_le))

private lemma mwExpectedQ_locAggQ_diff_le [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ k, Finite (S k)] [∀ k, Fintype (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ ε nuH ν_pi Vmax : ℝ} (hν' : 0 ≤ ν') (hε : 0 ≤ ε) (hVmax : 0 ≤ Vmax)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ))))
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ}
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ ε)
    {π₁ π₂ : Policy V S A} (hdec : IsPolicyDecay G ν_pi μ π₁) (hnu_pi : ν_pi ≤ 1)
    (hv_le : ∀ k u, pmfTvDist (π₁ k u) (π₂ k u) ≤ Vmax) (i : V) (s : JointState S)
    (a_i a'_i : A i) :
    |(mwExpectedQ (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)) s (fun k ↦ π₁ k s) i a_i -
        mwExpectedQ (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)) s
          (fun k ↦ π₁ k s) i a'_i) -
      (mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) (extendSub (hopNhd G κ i) s₀ s)
          (fun k ↦ π₂ k (extendSub (hopNhd G κ i) s₀ s)) i a_i -
        mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) (extendSub (hopNhd G κ i) s₀ s)
          (fun k ↦ π₂ k (extendSub (hopNhd G κ i) s₀ s)) i a'_i)| ≤
      3 * nuH * Vmax + (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε := by
  classical
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)
  let s_ext := extendSub (hopNhd G κ i) s₀ s; have hμ := hQ.2.1
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hκ_pos : 0 < ((κ : ℝ) / 2 + 1) ^ μ := Real.rpow_pos_of_pos (by positivity) _
  have hH_row : ∑ ℓ : V, qSecondInterMat Qglob i ℓ ≤ nuH := row_sum_le_nu hH i
  let P0 := mwExpectedQ Qglob s (fun k ↦ π₁ k s) i a_i - mwExpectedQ Qglob s (fun k ↦ π₁ k s) i a'_i
  let P1 := mwExpectedQ Qglob s (fun k ↦ π₂ k s) i a_i - mwExpectedQ Qglob s (fun k ↦ π₂ k s) i a'_i
  let P2 := mwExpectedQ Qglob s (fun k ↦ π₂ k s_ext) i a_i -
    mwExpectedQ Qglob s (fun k ↦ π₂ k s_ext) i a'_i
  let P3 := ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π₂ k s_ext).toProbDist) i ao *
    (Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
     Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao)))
  let P4 := mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) s_ext (fun k ↦ π₂ k s_ext) i a_i -
    mwExpectedQ (locAggQ G β κ s₀ a₀ Qhat i) s_ext (fun k ↦ π₂ k s_ext) i a'_i
  have hE0 : |P0 - P1| ≤ nuH * Vmax :=
    (abs_mwExpectedQ_diff_policy_le' Qglob s _ _ i a_i a'_i).trans ((Finset.sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_right (hv_le ℓ s) (hH.2.2.1 i ℓ)).trans
        (by rw [← Finset.mul_sum, mul_comm nuH]; exact mul_le_mul_of_nonneg_left hH_row hVmax))
  have hE1 : |P1 - P2| ≤ 2 * nuH * Vmax + 2 * nuH / ((κ : ℝ) / 2 + 1) ^ μ := by
    let Hhalf := Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G (κ / 2) i)
    have htv_2 : ∀ j : V, pmfTvDist (π₂ j s) (π₂ j s_ext) ≤
        2 * Vmax + pmfTvDist (π₁ j s) (π₁ j s_ext) := fun j ↦
      ((pmfTvDist_triangle (π₂ j s) (π₁ j s) (π₂ j s_ext)).trans (add_le_add
        ((pmfTvDist_comm (π₂ j s) (π₁ j s)).trans_le (hv_le j s))
        ((pmfTvDist_triangle (π₁ j s) (π₁ j s_ext) (π₂ j s_ext)).trans
          (add_le_add le_rfl (hv_le j s_ext))))).trans_eq (by ring)
    have htv_1_in : ∀ j ∈ hopNhd G (κ / 2) i,
        pmfTvDist (π₁ j s_ext) (π₁ j s) ≤ 1 / ((κ : ℝ) / 2 + 1) ^ μ := fun j hj ↦ by
      let r : ℕ := κ - κ / 2; have hrκ : κ / 2 + r = κ := by omega
      have hκ_le : (κ : ℝ) / 2 ≤ (r : ℝ) := by
        have : (κ : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : κ ≤ 2 * r)
        linarith
      refine (pmfTvDist_extendSub_le_sum (G := G) π₁ κ i j s₀ s).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_)
        fun ℓ _ _ ↦ policyInterMat_nonneg _ j ℓ).trans ((hdec.sum_notMem_hopNhd_le j r).trans
        ((div_le_div_of_nonneg_right hnu_pi (by positivity)).trans (div_le_div_of_nonneg_left
          zero_le_one hκ_pos (Real.rpow_le_rpow (by positivity) (by linarith) hμ.le))))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hℓr ↦ (Finset.mem_filter.mp hℓ).2 (hrκ ▸ mem_hopNhd_add hj hℓr)⟩
    have hsum_out : ∑ j ∈ Hhalf, pmfTvDist (π₁ j s) (π₁ j s_ext) * qSecondInterMat Qglob i j ≤
        nuH / ((κ : ℝ) / 2 + 1) ^ μ := (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left
      (hH.2.2.1 i j) (pmfTvDist_le_one _ _)).trans (sum_notMem_half_hopNhd_le hH i κ)
    have hsum_in : ∑ j ∈ Hhalfᶜ, pmfTvDist (π₁ j s) (π₁ j s_ext) * qSecondInterMat Qglob i j ≤
        nuH / ((κ : ℝ) / 2 + 1) ^ μ :=
      ((Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (by
        rw [pmfTvDist_comm]; exact htv_1_in j (by simpa [Hhalf] using hj)) (hH.2.2.1 i j)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            hH.2.2.1 i j).trans hH_row) (by positivity)).trans_eq (by ring))
    have h1 : ∑ j : V, (2 * Vmax) * qSecondInterMat Qglob i j ≤ 2 * nuH * Vmax := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hH_row (mul_nonneg zero_le_two hVmax)).trans_eq (by ring)
    refine (abs_mwExpectedQ_diff_policy_le' Qglob s _ _ i a_i a'_i).trans
      ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (htv_2 j) (hH.2.2.1 i j)).trans ?_)
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.sum_add_sum_compl Hhalf
      (fun j ↦ pmfTvDist (π₁ j s) (π₁ j s_ext) * qSecondInterMat Qglob i j)]
    exact (add_le_add h1 (add_le_add hsum_out hsum_in)).trans_eq (by ring)
  have hE2 : |P2 - P3| ≤ 2 * ν' / ((κ : ℝ) / 2 + 1) ^ μ := by
    rw [show P2 - P3 = ∑ ao : OtherTypes A i,
        otherTypeDist (fun k ↦ (π₂ k s_ext).toProbDist) i ao *
          ((Qglob s (extendProfile i a_i ao) - Qglob s (extendProfile i a'_i ao)) -
            (Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
             Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao)))) from by
      dsimp only [P2, P3, mwExpectedQ_def]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine abs_sum_otherTypeDist_mul_le (fun k ↦ π₂ k s_ext) i _ fun ao ↦ ?_
    rw [show (Qglob s (extendProfile i a_i ao) - Qglob s (extendProfile i a'_i ao)) -
          (Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
           Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao))) =
        (∑ j : V, ((Q j s (extendProfile i a_i ao) - Q j s (extendProfile i a'_i ao)) -
          (Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
           Q j s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao))))) /
          (Fintype.card V : ℝ) by simp only [Qglob, ← sub_div, ← Finset.sum_sub_distrib],
      abs_div, abs_of_pos hnpos]
    exact (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ lem_E2_bound κ s₀ s a₀ hQ i j ao a_i a'_i)) hnpos.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hnpos.ne'])
  have hE3 : |P3 - P4| ≤ 2 * ε + ν' / ((κ : ℝ) / 2 + 1) ^ μ := by
    let F := Finset.univ.filter (fun j : V ↦ j ∈ hopNhd G κ i)
    rw [show P3 - P4 = ∑ ao : OtherTypes A i,
        otherTypeDist (fun k ↦ (π₂ k s_ext).toProbDist) i ao *
          ((Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)) -
            Qglob s_ext (extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao))) -
           (locAggQ G β κ s₀ a₀ Qhat i s_ext (extendProfile i a_i ao) -
            locAggQ G β κ s₀ a₀ Qhat i s_ext (extendProfile i a'_i ao))) from by
      dsimp only [P3, P4, mwExpectedQ_def]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine abs_sum_otherTypeDist_mul_le (fun k ↦ π₂ k s_ext) i _ fun ao ↦ ?_
    let a1 := extendSub (hopNhd G κ i) a₀ (extendProfile i a_i ao)
    let a2 := extendSub (hopNhd G κ i) a₀ (extendProfile i a'_i ao)
    have hloc : ∀ b_i : A i, locAggQ G β κ s₀ a₀ Qhat i s_ext (extendProfile i b_i ao) =
        (∑ j ∈ F, Qhat j (betaHopProj G S A β j
          (s_ext, extendSub (hopNhd G κ i) a₀ (extendProfile i b_i ao)))) /
          (Fintype.card V : ℝ) := fun b_i ↦ by
      dsimp only [s_ext]; rw [locAggQ_def, extendSub_extendSub]
    have hrew : (Qglob s_ext a1 - Qglob s_ext a2) -
          (locAggQ G β κ s₀ a₀ Qhat i s_ext (extendProfile i a_i ao) -
           locAggQ G β κ s₀ a₀ Qhat i s_ext (extendProfile i a'_i ao)) =
        ((∑ j ∈ F, ((Q j s_ext a1 - Qhat j (betaHopProj G S A β j (s_ext, a1))) -
            (Q j s_ext a2 - Qhat j (betaHopProj G S A β j (s_ext, a2))))) +
          ∑ j ∈ Fᶜ, (Q j s_ext a1 - Q j s_ext a2)) / (Fintype.card V : ℝ) := by
      rw [hloc a_i, hloc a'_i]
      have hs1 := (Finset.sum_add_sum_compl F (fun j ↦ Q j s_ext a1)).symm
      have hs2 := (Finset.sum_add_sum_compl F (fun j ↦ Q j s_ext a2)).symm
      simp only [Qglob, hs1, hs2, ← sub_div, Finset.sum_sub_distrib]; congr 1; ring
    have hFc_card : (F.card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
    have hF_le : |∑ j ∈ F, ((Q j s_ext a1 - Qhat j (betaHopProj G S A β j (s_ext, a1))) -
          (Q j s_ext a2 - Qhat j (betaHopProj G S A β j (s_ext, a2))))| ≤
        2 * (Fintype.card V : ℝ) * ε := by
      have hpt : ∀ j ∈ F, |(Q j s_ext a1 - Qhat j (betaHopProj G S A β j (s_ext, a1))) -
          (Q j s_ext a2 - Qhat j (betaHopProj G S A β j (s_ext, a2)))| ≤ 2 * ε := fun j _ ↦
        (abs_sub _ _).trans (by linarith [hQhat j s_ext a1, hQhat j s_ext a2])
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hFc_card (by positivity)).trans_eq (by ring)))
    have hFc_eq : Fᶜ = Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i) := by ext j; simp [F]
    have hFc_le : |∑ j ∈ Fᶜ, (Q j s_ext a1 - Q j s_ext a2)| ≤
        (Fintype.card V : ℝ) * (ν' / ((κ : ℝ) / 2 + 1) ^ μ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        abs_sub_le_qInterMat Q j i (s := s_ext) (s' := s_ext) (a := a1) (a' := a2)
          fun k hk ↦ ⟨rfl, extendSub_ne a₀ (fun m hm ↦ by simp [hm]) k hk⟩).trans
        (((hFc_eq ▸ sum_notMem_hopNhd_col_le hQ i κ).trans (div_le_div_of_nonneg_left hν' hκ_pos
          (Real.rpow_le_rpow (by positivity) (by linarith) hμ.le))).trans
          (le_mul_of_one_le_left (by positivity) hV1)))
    rw [hrew, abs_div, abs_of_pos hnpos]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hF_le hFc_le))
      hnpos.le).trans_eq (by field_simp [hnpos.ne'])
  have hP04 := abs_sub_le P0 P1 P4; have hP14 := abs_sub_le P1 P2 P4
  have hP24 := abs_sub_le P2 P3 P4
  have hrw : (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ = 2 * nuH / ((κ : ℝ) / 2 + 1) ^ μ +
      2 * ν' / ((κ : ℝ) / 2 + 1) ^ μ + ν' / ((κ : ℝ) / 2 + 1) ^ μ := by ring
  change |P0 - P4| ≤ _; linarith [hrw]

private lemma locMW_mwIter_step_dist [Fintype V] [DecidableEq V] [Nonempty V] [∀ k, Finite (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    {ν' μ c_pe τ Vmax : ℝ} (hν' : 0 < ν') (hτ : 0 < τ) (hc_pe : 0 ≤ c_pe) (hκβ : κ ≤ 2 * β)
    (hVmax0 : 0 ≤ Vmax) (hVmax1 : Vmax ≤ 1) {Q : V → JointState S → JointAction A → ℝ}
    (hQ : IsQDecay G ν' μ Q) (hH : IsDecayMatrix G (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') μ
      (qSecondInterMat (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ))))
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ}
    (hQhat : ∀ j s a, |Q j s a - Qhat j (betaHopProj G S A β j (s, a))| ≤ c_pe / ((β : ℝ) + 1) ^ μ)
    (h6 : 6 * (actionMax A : ℝ) ^ 2 *
      Real.exp (locAggSigma G κ ν' (c_pe / ((β : ℝ) + 1) ^ μ) τ) *
      (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') ≤ τ)
    (h4 : 4 * locAggNuH G κ ν' μ (c_pe / ((β : ℝ) + 1) ^ μ) ≤ τ)
    (hA : (4 : ℝ) ≤ (actionMax A : ℝ) ^ 2) {π₁ π₂ : Policy V S A} {ν_pi : ℝ}
    (hdec : IsPolicyDecay G ν_pi μ π₁) (hnu_pi : ν_pi ≤ 1)
    (hv_le : ∀ k u, pmfTvDist (π₁ k u) (π₂ k u) ≤ Vmax) (i : V) (s : JointState S) :
    pmfTvDist (mwStep τ (1 / τ) (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)) s
        (fun k ↦ π₁ k s) i) (locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat π₂ i s) ≤
      (1 / 2) * Vmax + ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)) / 2 := by
  let ε := c_pe / ((β : ℝ) + 1) ^ μ; let σ_tilde := locAggSigma G κ ν' ε τ
  let nuH := max 4 ((2 : ℝ) ^ (μ + 1)) * ν'
  let Δ := 3 * nuH * Vmax + (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε
  have h6' : 6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH ≤ τ := h6
  have h4' : 4 * (nuH + 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε) ≤ τ := h4
  have hε : 0 ≤ ε := div_nonneg hc_pe (by positivity); have hμ := hQ.2.1
  have hκ_pos : 0 < ((κ : ℝ) / 2 + 1) ^ μ := Real.rpow_pos_of_pos (by positivity) _
  have hnuH_pos : 0 < nuH := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hν'
  have hσ_le : ν' / ((Fintype.card V : ℝ) * τ) ≤ σ_tilde :=
    div_le_div_of_nonneg_right (by linarith [show 0 ≤ 2 * (maxNhdSize G κ : ℝ) * ε by positivity])
      (by positivity)
  have hexp1 : (1 : ℝ) ≤ Real.exp σ_tilde := Real.one_le_exp (by positivity)
  have h4ν' : 4 * ν' ≤ nuH := mul_le_mul_of_nonneg_right (le_max_left _ _) hν'.le
  have h24ν : 24 * nuH ≤ τ := by
    have : 24 * nuH ≤ 6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH :=
      mul_le_mul_of_nonneg_right (by nlinarith [hA, hexp1]) hnuH_pos.le
    linarith [h6']
  have h1mk : (1 : ℝ) ≤ (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast maxNhdSize_pos G κ)
      (Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ κ from Nat.cast_nonneg _]) hμ.le)
  have h4ε : 4 * nuH + 16 * ε ≤ τ := by
    have : 16 * ε ≤ 16 * ((maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ) * ε := by nlinarith [h1mk, hε]
    linarith [h4']
  have hdivk : (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ ≤ 2 * nuH + 3 * ν' :=
    div_le_self (by positivity) (Real.one_le_rpow
      (by linarith [show (0 : ℝ) ≤ (κ : ℝ) / 2 by positivity]) hμ.le)
  have h3ν : 3 * nuH * Vmax ≤ 3 * nuH := mul_le_of_le_one_right (by positivity) hVmax1
  have hΔ2 : Δ ≤ τ / 2 := by dsimp only [Δ]; linarith [h3ν, hdivk, h4ν', h24ν, h4ε, hτ, hnuH_pos]
  have hreg1 : IsSigmaRegular σ_tilde (mwStep τ (1 / τ) (fun u b ↦ (∑ ℓ : V, Q ℓ u b) /
      (Fintype.card V : ℝ)) s (fun k ↦ π₁ k s) i) := by
    rw [mwStep_one_div hτ.ne']
    exact (isSigmaRegular_gibbs_mwExpectedQ hτ hQ s (fun k ↦ π₁ k s) i).mono hσ_le
  have hdiff : ∀ a_i a'_i : A i,
      |(Real.log (mwStep τ (1 / τ) (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)) s
            (fun k ↦ π₁ k s) i a_i).toReal -
          Real.log (mwStep τ (1 / τ) (fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)) s
            (fun k ↦ π₁ k s) i a'_i).toReal) -
        (Real.log (locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat π₂ i s a_i).toReal -
          Real.log (locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat π₂ i s a'_i).toReal)| ≤
        Δ / τ := fun a_i a'_i ↦ by
    rw [mwStep_one_div hτ.ne', locMWStep_one_div G β κ s₀ a₀ hτ.ne', log_gibbsPMF_sub',
      log_gibbsPMF_sub', ← sub_div, abs_div, abs_of_pos hτ]
    exact div_le_div_of_nonneg_right (mwExpectedQ_locAggQ_diff_le β κ s₀ a₀ hν'.le hε hVmax0 hQ
      hH hQhat hdec hnu_pi hv_le i s a_i a'_i) hτ.le
  have htv := pmfTvDist_le_of_log_diff_div hτ (by positivity) hΔ2 hreg1
    (isSigmaRegular_locMWStep_one_div β κ s₀ a₀ hτ hQ hε hQhat π₂ i s) hdiff
  have hc_le : (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ ≤ 1 / (6 * nuH) :=
    (div_le_div_iff₀ hτ (by positivity)).mpr (by linarith [h6'])
  have hterm1 : ((actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ) * (3 * nuH * Vmax) ≤
      (1 / 2) * Vmax :=
    (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq (by field_simp [hnuH_pos.ne']; ring)
  have hterm2 : ((actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ) *
      ((2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε) ≤
      ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)) / 2 := by
    have h2pow : (2 : ℝ) ^ (μ + 1) = 2 * (2 : ℝ) ^ μ := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hε_bd : ε ≤ c_pe / ((κ : ℝ) / 2 + 1) ^ μ := by
      have : (κ : ℝ) ≤ 2 * (β : ℝ) := by exact_mod_cast hκβ
      exact div_le_div_of_nonneg_left hc_pe hκ_pos
        (Real.rpow_le_rpow (by positivity) (by linarith) hμ.le)
    have h23 : 2 * nuH + 3 * ν' ≤ 4 * nuH := by linarith [h4ν', hnuH_pos]
    have hsum_bd : (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε ≤
        (4 * nuH + 2 * c_pe) / ((κ : ℝ) / 2 + 1) ^ μ :=
      calc (2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε
          ≤ 4 * nuH / ((κ : ℝ) / 2 + 1) ^ μ + 2 * (c_pe / ((κ : ℝ) / 2 + 1) ^ μ) :=
            add_le_add (div_le_div_of_nonneg_right h23 hκ_pos.le)
              (mul_le_mul_of_nonneg_left hε_bd zero_le_two)
        _ = (4 * nuH + 2 * c_pe) / ((κ : ℝ) / 2 + 1) ^ μ := by ring
    have hden_le : 3 * (2 * ((2 : ℝ) ^ μ * ν')) ≤ 3 * nuH := mul_le_mul_of_nonneg_left
      (by rw [← mul_assoc, ← h2pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hν'.le)
      (by norm_num)
    calc _ ≤ (1 / (6 * nuH)) * ((4 * nuH + 2 * c_pe) / ((κ : ℝ) / 2 + 1) ^ μ) :=
          mul_le_mul hc_le hsum_bd (by positivity) (by positivity)
      _ = (2 / 3 + c_pe / (3 * nuH)) / ((κ : ℝ) / 2 + 1) ^ μ := by field_simp [hnuH_pos.ne']; ring
      _ ≤ (2 / 3 + c_pe / (3 * (2 * ((2 : ℝ) ^ μ * ν')))) / ((κ : ℝ) / 2 + 1) ^ μ :=
          div_le_div_of_nonneg_right (add_le_add le_rfl
            (div_le_div_of_nonneg_left hc_pe (by positivity) hden_le)) hκ_pos.le
      _ = _ := by ring
  exact htv.trans ((by dsimp only [Δ]; ring : ((actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ) * Δ =
    ((actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ) * (3 * nuH * Vmax) +
    ((actionMax A : ℝ) ^ 2 * Real.exp σ_tilde / τ) *
      ((2 * nuH + 3 * ν') / ((κ : ℝ) / 2 + 1) ^ μ + 2 * ε)).trans_le (add_le_add hterm1 hterm2))

section MainRestated
variable [Fintype V] [DecidableEq V] [Nonempty V] [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
  [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

private lemma softBellman_valueFn_sub_le (M : NetworkMDP V G S A) (κ : ℕ) {ν' μ ε τ R σ_tilde : ℝ}
    (hν' : 0 < ν') (hτ : 0 < τ) (hσ_nn : 0 ≤ σ_tilde)
    (hσ_le : ν' / ((Fintype.card V : ℝ) * τ) ≤ σ_tilde)
    (hε_eq : σ_tilde = locAggSigma G κ ν' ε τ)
    (ζ_m ζ_next : Policy V S A) (hQ : IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_m u b))
    (hreg_next : IsPolicySigmaRegular σ_tilde ζ_next)
    (htv_p : ∀ i s, pmfTvDist (ζ_next i s) (M.prototypeStep τ ζ_m i s) ≤ R) (s : JointState S) :
    M.softBellman τ (M.valueFn τ ζ_m) s - M.valueFn τ ζ_next s ≤
      (1 / (1 - M.γ)) * (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') * R := by
  let Q : V → JointState S → JointAction A → ℝ := fun j u b ↦ M.localQFn j τ ζ_m u b
  let ζ_proto := M.prototypeStep τ ζ_m
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun u : JointState S ↦ M.softBellman τ (M.valueFn τ ζ_m) u - M.valueFn τ ζ_next u)
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hreg_proto : IsPolicySigmaRegular σ_tilde ζ_proto := fun i u ↦ by
    have hqavg : (fun x a ↦ (∑ ℓ : V, Q ℓ x a) / (Fintype.card V : ℝ)) = M.qFn τ ζ_m :=
      funext fun x ↦ funext fun a ↦ (M.qFn_eq_avg_localQFn τ ζ_m x a).symm
    change IsSigmaRegular σ_tilde ((fun k ↦ M.prototypeStep τ ζ_m k u) i)
    rw [isImproveStationary_of_isMax_policyImproveObj hτ (M.qFn τ ζ_m) u
      (M.prototypeStep_isMax τ ζ_m u) i, ← hqavg]
    exact (isSigmaRegular_gibbs_mwExpectedQ hτ hQ u (fun k ↦ ζ_proto k u) i).mono hσ_le
  have hstep_bd : ∀ u : JointState S, M.softBellman τ (M.valueFn τ ζ_m) u - M.valueFn τ ζ_next u ≤
      (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') * R + M.γ * D := fun u ↦ by
    have hsb := (M.policyStepEval_prototypeStep τ ζ_m u).symm
    have hvn : M.valueFn τ ζ_next u =
        M.policyStepEval τ (M.valueFn τ ζ_next) u (fun i ↦ ζ_next i u) := by
      rw [M.valueFn_bellman τ ζ_next u, M.policyStepEval_policy]
    have hsplit : M.softBellman τ (M.valueFn τ ζ_m) u - M.valueFn τ ζ_next u =
        (M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_proto i u) -
          M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_next i u)) +
        (M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_next i u) -
          M.policyStepEval τ (M.valueFn τ ζ_next) u (fun i ↦ ζ_next i u)) := by rw [hsb, hvn]; ring
    have hq_osc : ∀ j : V, ∀ a a' : JointAction A, (∀ k, k ≠ j → a k = a' k) →
        |M.qFn τ ζ_m u a - M.qFn τ ζ_m u a'| ≤ ν' / (Fintype.card V : ℝ) := fun j a a' haa' ↦ by
      rw [M.qFn_eq_avg_localQFn, M.qFn_eq_avg_localQFn, ← sub_div, abs_div, abs_of_pos hnpos,
        ← Finset.sum_sub_distrib]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun ℓ _ ↦ (abs_sub_le_qInterMat Q ℓ j fun k hk ↦
          ⟨rfl, haa' k hk⟩).trans (le_mul_of_one_le_right (hQ.2.2.1 ℓ j)
            (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) hQ.2.1.le))).trans
          (hQ.2.2.2.2.2 j))) hnpos.le
    have h1 : M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_proto i u) -
          M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_next i u) ≤
        (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') * R := by
      rw [← policyImproveObj_qFn_eq_policyStepEval, ← policyImproveObj_qFn_eq_policyStepEval,
        policyImproveObj_def, policyImproveObj_def]
      have hterm1 : (∑ a : JointAction A, (prodPMF (fun i ↦ ζ_proto i u) a).toReal *
            M.qFn τ ζ_m u a -
          ∑ a : JointAction A, (prodPMF (fun i ↦ ζ_next i u) a).toReal *
            M.qFn τ ζ_m u a) ≤ ν' * R := by
        refine (le_abs_self _).trans ((pmfTvDist_prodPMF_expect_le _ _ (M.qFn τ ζ_m u)
          (δ := fun _ ↦ ν' / (Fintype.card V : ℝ)) (fun _ ↦ by positivity) hq_osc).trans ?_)
        calc ∑ i : V, pmfTvDist (ζ_proto i u) (ζ_next i u) * (ν' / (Fintype.card V : ℝ))
            ≤ ∑ _i : V, R * (ν' / (Fintype.card V : ℝ)) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (by rw [pmfTvDist_comm]; exact htv_p i u) (by positivity)
          _ = ν' * R := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hnpos.ne']
      have hterm2 : τ * ∑ i : V, pmfShannonEntropyReal (ζ_proto i u) -
          τ * ∑ i : V, pmfShannonEntropyReal (ζ_next i u) ≤
          (2 * (maxNhdSize G κ : ℝ) * ε + ν') * R := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        calc τ * ∑ i : V, (pmfShannonEntropyReal (ζ_proto i u) - pmfShannonEntropyReal (ζ_next i u))
            ≤ τ * ∑ i : V, σ_tilde * pmfTvDist (ζ_proto i u) (ζ_next i u) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                (le_abs_self _).trans (entropy_lipschitz (hreg_proto i u) (hreg_next i u))) hτ.le
          _ ≤ τ * ∑ _i : V, σ_tilde * R :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (by rw [pmfTvDist_comm]; exact htv_p i u) hσ_nn) hτ.le
          _ = (2 * (maxNhdSize G κ : ℝ) * ε + ν') * R := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hε_eq]
              field_simp [hnpos.ne', hτ.ne']
      linarith [hν']
    have h2 : M.policyStepEval τ (M.valueFn τ ζ_m) u (fun i ↦ ζ_next i u) -
          M.policyStepEval τ (M.valueFn τ ζ_next) u (fun i ↦ ζ_next i u) ≤ M.γ * D := by
      rw [M.policyStepEval_policy, M.policyStepEval_policy,
        show (M.globalRegReward τ ζ_next u +
            M.γ * ∑ s' : JointState S, (M.inducedTrans ζ_next u s').toReal * M.valueFn τ ζ_m s') -
          (M.globalRegReward τ ζ_next u + M.γ * ∑ s' : JointState S,
            (M.inducedTrans ζ_next u s').toReal * M.valueFn τ ζ_next s') =
          M.γ * ∑ s' : JointState S, (M.inducedTrans ζ_next u s').toReal *
            (M.valueFn τ ζ_m s' - M.valueFn τ ζ_next s') by
          simp only [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (by
          have hvb : M.valueFn τ ζ_m s' ≤ M.softBellman τ (M.valueFn τ ζ_m) s' := by
            rw [M.valueFn_bellman τ ζ_m s']
            exact M.policy_bellman_le_softBellman τ (M.valueFn τ ζ_m) ζ_m s'
          have hs' : M.softBellman τ (M.valueFn τ ζ_m) s' - M.valueFn τ ζ_next s' ≤ D :=
            Finset.le_sup' (f := fun w ↦ M.softBellman τ (M.valueFn τ ζ_m) w -
              M.valueFn τ ζ_next w) (Finset.mem_univ s')
          linarith [hvb, hs']) ENNReal.toReal_nonneg).trans_eq (by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])) M.γ_nonneg
    linarith [hsplit, h1, h2]
  have hD_le : D ≤ (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') * R + M.γ * D :=
    Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ hstep_bd u
  have h1m : (1 - M.γ) * D ≤ (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') * R := by linarith
  exact (Finset.le_sup' (fun w ↦ M.softBellman τ (M.valueFn τ ζ_m) w - M.valueFn τ ζ_next w)
    (Finset.mem_univ s)).trans (((le_div_iff₀' h1g).mpr h1m).trans_eq (by ring))

/-- Part (c) of `lem:policy_improvement_error_restated`: after $p$ localized multiplicative-weight
steps, $\tilde{\pi}^p$ approximates `M.prototypeStep τ ζ_m` in TV and soft Bellman value up to
$O((\kappa / 2 + 1)^{-\mu})$. -/
theorem lem_policy_improvement_error_restated (M : NetworkMDP V G S A) (β κ : ℕ)
    (s₀ : JointState S) (a₀ : JointAction A) {ν' μ c_pe τ : ℝ} (hν' : 0 < ν') (hτ : 0 < τ)
    (hc_pe : 0 ≤ c_pe) (hκβ : κ ≤ 2 * β) (ζ_m : Policy V S A)
    (hQ : IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_m u b))
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ}
    (hQhat : ∀ j s a, |M.localQFn j τ ζ_m s a - Qhat j (betaHopProj G S A β j (s, a))| ≤
      c_pe / ((β : ℝ) + 1) ^ μ)
    (hτ_ge : max (6 * (actionMax A : ℝ) ^ 2 *
        Real.exp (locAggSigma G κ ν' (c_pe / ((β : ℝ) + 1) ^ μ) τ) *
        (max 4 ((2 : ℝ) ^ (μ + 1)) * ν'))
      (max (2 * (3 * (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') + 3 * ν' +
          2 * (c_pe / ((β : ℝ) + 1) ^ μ)))
        (4 * locAggNuH G κ ν' μ (c_pe / ((β : ℝ) + 1) ^ μ))) ≤ τ)
    {p : ℕ} (hp : -Real.logb 2
      ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)) ≤ (p : ℝ)) :
    (∀ i s, pmfTvDist (locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) p i s)
        (M.prototypeStep τ ζ_m i s) ≤
      (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ) ∧
    (∀ s, M.softBellman τ (M.valueFn τ ζ_m) s -
        M.valueFn τ (locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) p) s ≤
      (1 / (1 - M.γ)) * (2 * (maxNhdSize G κ : ℝ) * (c_pe / ((β : ℝ) + 1) ^ μ) + 2 * ν') *
        (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ) := by
  classical
  let Q : V → JointState S → JointAction A → ℝ := fun j u b ↦ M.localQFn j τ ζ_m u b
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u b ↦ (∑ ℓ : V, Q ℓ u b) / (Fintype.card V : ℝ)
  let ε : ℝ := c_pe / ((β : ℝ) + 1) ^ μ; let σ_tilde : ℝ := locAggSigma G κ ν' ε τ
  let nuH : ℝ := max 4 ((2 : ℝ) ^ (μ + 1)) * ν'
  let πhat : ℕ → Policy V S A := locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A)
  let πseq : ℕ → Policy V S A :=
    fun q i s ↦ mwIter τ (1 / τ) Qglob s (fun k ↦ PMF.uniformFintype (A k)) q i
  have hε : 0 ≤ ε := div_nonneg hc_pe (by positivity)
  have hσ_le : ν' / ((Fintype.card V : ℝ) * τ) ≤ σ_tilde :=
    div_le_div_of_nonneg_right (by linarith [show 0 ≤ 2 * (maxNhdSize G κ : ℝ) * ε by positivity])
      (by positivity)
  have hσ_nn : 0 ≤ σ_tilde := by positivity
  have hR_nn : 0 ≤ (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := by positivity
  have htv_p : ∀ i s, pmfTvDist (πhat p i s) (M.prototypeStep τ ζ_m i s) ≤
      (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := by
    rcases Nat.lt_or_ge (actionMax A) 2 with hA1 | hA2
    · intro i s
      have hcard1 : Fintype.card (A i) = 1 := le_antisymm ((card_le_actionMax A i).trans_eq
        (le_antisymm (Nat.lt_succ_iff.mp hA1) (actionMax_pos A))) Fintype.card_pos
      have _ : Subsingleton (A i) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have heq : πhat p i s = M.prototypeStep τ ζ_m i s := PMF.ext fun a ↦ by
        have h1 : ∀ d : PMF (A i), (d a).toReal = 1 := fun d ↦ by
          simpa [Fintype.sum_subsingleton _ a] using d.sum_toReal_eq_one
        exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)).mp ((h1 _).trans (h1 _).symm)
      rw [heq, pmfTvDist_self]; exact hR_nn
    · have hA_ge4 : (4 : ℝ) ≤ (actionMax A : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ actionMax A := by exact_mod_cast hA2
        nlinarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp σ_tilde := Real.one_le_exp hσ_nn
      have h6_le : 6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH ≤ τ :=
        (le_max_left _ _).trans hτ_ge
      have h4_le : 4 * locAggNuH G κ ν' μ ε ≤ τ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hτ_ge)
      have hH : IsDecayMatrix G nuH μ (qSecondInterMat Qglob) := isDecayMatrix_qSecondInterMat hQ
      have hnuH_pos : 0 < nuH := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hν'
      have h4_mw : 4 * nuH ≤ τ := by
        have : 4 * nuH ≤ 6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH :=
          mul_le_mul_of_nonneg_right (by nlinarith [hA_ge4, hexp_ge1]) hnuH_pos.le
        linarith [h6_le]
      have hprod_le : (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH ≤
          (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH := by gcongr
      have hr_mw : (actionMax A : ℝ) ^ 2 *
          Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ := by
        have : 0 < (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH := by positivity
        linarith [h6_le, hprod_le]
      let r_mw : ℝ :=
        (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ
      have hr_mw_half : r_mw ≤ 1 / 2 := (div_le_iff₀ hτ).mpr (by linarith [h6_le, hprod_le])
      have hproto_max : ∀ s π', policyImproveObj τ Qglob s π' ≤
          policyImproveObj τ Qglob s (fun i ↦ M.prototypeStep τ ζ_m i s) := fun s π' ↦ by
        rw [show Qglob = M.qFn τ ζ_m from funext fun u ↦ funext fun a ↦
          (M.qFn_eq_avg_localQFn τ ζ_m u a).symm]
        exact M.prototypeStep_isMax τ ζ_m s π'
      let v : ℕ → V → ℝ := fun q i ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun s : JointState S ↦ pmfTvDist (πseq q i s) (πhat q i s))
      let Vmax : ℕ → ℝ := fun q ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ v q i)
      let B : ℝ := (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)
      have hB_pos : 0 < B := by positivity
      have hVmax_bd : ∀ q : ℕ, Vmax q ≤ B := fun q ↦ by
        induction q with
        | zero =>
          refine (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
            Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_).trans hB_pos.le
          simp only [πseq, πhat, mwIter_zero, locMWIter_zero, uniformPolicy_apply, pmfTvDist_self,
            le_rfl]
        | succ q ih =>
          have hVmax_nn : 0 ≤ Vmax q := (pmfTvDist_nonneg (πseq q (Classical.arbitrary V)
            (Classical.arbitrary (JointState S))) _).trans
            ((Finset.le_sup' (fun u ↦ pmfTvDist (πseq q (Classical.arbitrary V) u)
              (πhat q (Classical.arbitrary V) u)) (Finset.mem_univ _)).trans
              (Finset.le_sup' (fun k ↦ v q k) (Finset.mem_univ _)))
          have hVmax_le1 : Vmax q ≤ 1 := Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
            Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ pmfTvDist_le_one _ _
          have hv_le : ∀ k u, pmfTvDist (πseq q k u) (πhat q k u) ≤ Vmax q := fun k u ↦
            (Finset.le_sup' (fun w ↦ pmfTvDist (πseq q k w) (πhat q k w))
              (Finset.mem_univ u)).trans (Finset.le_sup' (fun j ↦ v q j) (Finset.mem_univ k))
          have hdec_q := (cor_q_policy_pi_p_decay hQ hH hτ h4_mw hr_mw q).1
          have hnu_pi_le1 :
              ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) /
                (τ - (actionMax A : ℝ) ^ 2 *
                  Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) ≤ 1 :=
            (div_le_one (sub_pos.mpr hr_mw)).mpr (by linarith)
          refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
            Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
          have hstep := locMW_mwIter_step_dist β κ s₀ a₀ hν' hτ hc_pe hκβ hVmax_nn hVmax_le1
            hQ hH hQhat h6_le h4_le hA_ge4 hdec_q hnu_pi_le1 hv_le i s
          dsimp only [πseq, πhat]; rw [mwIter_succ, locMWIter_succ]
          exact hstep.trans (by dsimp only [B] at ih ⊢; linarith [ih])
      have hpow_half : r_mw ^ p ≤ (1 / 2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hr_mw_half p
      have h2p : (1 / 2 : ℝ) ^ p ≤ B := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hp])).trans_eq
          (Real.rpow_logb two_pos (by norm_num) hB_pos)
      intro i s
      have hconv := (tendsto_mwIter_one_div hQ hH hτ (by linarith [h4_mw, hnuH_pos]) hr_mw s
        (fun k ↦ PMF.uniformFintype (A k)) (hproto_max s)).1 p i
      have h1 : pmfTvDist (πhat p i s) (πseq p i s) ≤ Vmax p := by
        rw [pmfTvDist_comm]
        exact (Finset.le_sup' (fun u ↦ pmfTvDist (πseq p i u) (πhat p i u))
          (Finset.mem_univ s)).trans (Finset.le_sup' (fun k ↦ v p k) (Finset.mem_univ i))
      exact ((pmfTvDist_triangle _ (πseq p i s) _).trans
        ((add_le_add (h1.trans (hVmax_bd p)) (hconv.trans (hpow_half.trans h2p))).trans_eq
          (by dsimp only [B]; ring))).trans
        ((mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℝ) ≤ 1) hR_nn).trans_eq (one_mul _))
  exact ⟨htv_p, fun s ↦ (softBellman_valueFn_sub_le M κ hν' hτ hσ_nn hσ_le rfl ζ_m (πhat p) hQ
    (locMWIter_isPolicySigmaRegular β κ s₀ a₀ hτ hQ hε hQhat p) htv_p s).trans_eq (by ring)⟩

end MainRestated
end RestatedPolicyImprovementError

section MainPolicyImprovementError

variable [Fintype V] [DecidableEq V] [Nonempty V] [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
  [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Main localized policy improvement lemma (`lem:policy_improvement_error`, Section 6.3). -/
theorem NetworkMDP.lem_policy_improvement_error (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar)
    (hγ : M.γ < 4 / 5) (β κ : ℕ) (hκ : 1 ≤ κ) (hκβ : κ ≤ 2 * β) (s₀ : JointState S)
    (a₀ : JointAction A) {μ c_pe τ : ℝ} (hc_pe : 0 ≤ c_pe)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 40 * (2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hβ_pow : (((κ : ℝ) + 1) / 2) ^ μ *
      (2 * (maxNhdSize G κ : ℝ) * c_pe / nuPrimeRep M.rBar M.γ) ≤ ((β : ℝ) + 1) ^ μ)
    (ζ_m : Policy V S A)
    (hQ : IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun j u b ↦ M.localQFn j τ ζ_m u b))
    {Qhat : ∀ j : V, (BetaHopState G S β j × BetaHopAction G A β j) → ℝ}
    (hQhat : ∀ j s a, |M.localQFn j τ ζ_m s a - Qhat j (betaHopProj G S A β j (s, a))| ≤
      c_pe / ((β : ℝ) + 1) ^ μ) {p_max : ℕ}
    (hp_max : -Real.logb 2 ((4 + c_pe / ((2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ)) /
      (3 * ((κ : ℝ) / 2 + 1) ^ μ)) ≤ (p_max : ℝ) + 1) :
    let ζ_next := locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) (p_max + 1)
    IsKappaHopPolicy G κ ζ_next ∧
    IsPolicySigmaRegular (2 * nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ_next ∧
    IsPolicyDecay G (1 / 4) μ ζ_next ∧
    IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun j u b ↦ M.localQFn j τ ζ_next u b) ∧
    ∀ s, M.softBellman τ (M.valueFn τ ζ_m) s - M.valueFn τ ζ_next s ≤
      (3 * nuPrimeRep M.rBar M.γ / (1 - M.γ)) *
        (4 + c_pe / ((2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ)) / ((κ : ℝ) / 2 + 1) ^ μ := by
  let ν' := nuPrimeRep M.rBar M.γ; let ε := c_pe / ((β : ℝ) + 1) ^ μ
  let σ_tilde := locAggSigma G κ ν' ε τ
  let nuH := max 4 ((2 : ℝ) ^ (μ + 1)) * ν'; let nuH_tilde := locAggNuH G κ ν' μ ε
  have hμ : 0 < μ := hC.2.1
  have hν' : 0 < ν' := by
    rw [show ν' = M.rBar * (4 - M.γ) / (4 - 5 * M.γ) from nuPrimeRep_def M.rBar M.γ]
    have h4g : 0 < 4 - M.γ := by linarith
    have h5g : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hε : 0 ≤ ε := div_nonneg hc_pe (by positivity)
  have hA_ge : (1 : ℝ) ≤ (actionMax A : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ actionMax A := by exact_mod_cast actionMax_pos A
    nlinarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2μ_ge : (1 : ℝ) ≤ (2 : ℝ) ^ μ := Real.one_le_rpow one_le_two hμ.le
  have hτ_ge' : 40 * (2 : ℝ) ^ μ * ν' * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := hτ_ge
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge'
  have h2f_ε_mul : 2 * (maxNhdSize G κ : ℝ) * ε ≤ (2 : ℝ) ^ μ * ν' / ((κ : ℝ) + 1) ^ μ := by
    have h1 : (2 * (maxNhdSize G κ : ℝ) * c_pe) / ((β : ℝ) + 1) ^ μ ≤
        ν' / (((κ : ℝ) + 1) / 2) ^ μ := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by positivity) _)]
      have hmul := mul_le_mul_of_nonneg_left hβ_pow hν'.le
      have heq : ν' * ((((κ : ℝ) + 1) / 2) ^ μ * (2 * (maxNhdSize G κ : ℝ) * c_pe / ν')) =
          2 * (maxNhdSize G κ : ℝ) * c_pe * (((κ : ℝ) + 1) / 2) ^ μ := by field_simp [hν'.ne']
      linarith
    have hdiv : ν' / (((κ : ℝ) + 1) / 2) ^ μ = (2 : ℝ) ^ μ * ν' / ((κ : ℝ) + 1) ^ μ := by
      rw [Real.div_rpow (by positivity) zero_le_two, div_div_eq_mul_div, mul_comm ν']
    exact (show 2 * (maxNhdSize G κ : ℝ) * ε = (2 * (maxNhdSize G κ : ℝ) * c_pe) /
      ((β : ℝ) + 1) ^ μ by dsimp only [ε]; ring).trans_le (h1.trans_eq hdiv)
  have h2f_ε : 2 * (maxNhdSize G κ : ℝ) * ε ≤ ν' := by
    have h2pow : (2 : ℝ) ^ μ ≤ ((κ : ℝ) + 1) ^ μ :=
      Real.rpow_le_rpow zero_le_two (by exact_mod_cast (by omega : 2 ≤ κ + 1)) hμ.le
    have hκ_pos : 0 < ((κ : ℝ) + 1) ^ μ := by positivity
    exact h2f_ε_mul.trans ((by gcongr : (2 : ℝ) ^ μ * ν' / ((κ : ℝ) + 1) ^ μ ≤
      ((κ : ℝ) + 1) ^ μ * ν' / ((κ : ℝ) + 1) ^ μ).trans_eq (mul_div_cancel_left₀ ν' hκ_pos.ne'))
  have h4f_ε : 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε ≤ (2 : ℝ) ^ (μ + 1) * ν' := by
    have hκ_pos : 0 < ((κ : ℝ) + 1) ^ μ := by positivity
    rw [Real.rpow_add two_pos, Real.rpow_one]
    exact (by ring : 4 * (maxNhdSize G κ : ℝ) * ((κ : ℝ) + 1) ^ μ * ε =
      2 * (maxNhdSize G κ : ℝ) * ε * (2 * ((κ : ℝ) + 1) ^ μ)).trans_le
        ((mul_le_mul_of_nonneg_right h2f_ε_mul (mul_nonneg zero_le_two hκ_pos.le)).trans_eq
          (by field_simp [hκ_pos.ne']))
  have hσ_le : σ_tilde ≤ 2 * ν' / ((Fintype.card V : ℝ) * τ) :=
    div_le_div_of_nonneg_right (by dsimp only [ε]; linarith [h2f_ε]) (by positivity)
  have hexp_σ : Real.exp σ_tilde ≤ Real.exp 1 := by
    have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have h80 : 80 * ν' ≤ τ := by
      have : 40 * 1 * ν' * 1 * 2 ≤
          40 * (2 : ℝ) ^ μ * ν' * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by gcongr
      linarith [hτ_ge']
    have hden : 80 * ν' ≤ (Fintype.card V : ℝ) * τ :=
      h80.trans ((one_mul τ).symm.trans_le (mul_le_mul_of_nonneg_right hV hτ.le))
    exact Real.exp_le_exp.mpr (hσ_le.trans ((div_le_one (by positivity)).mpr (by linarith)))
  have h2pow : (2 : ℝ) ^ (μ + 1) = 2 * (2 : ℝ) ^ μ := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hnuH_le : nuH ≤ 4 * (2 : ℝ) ^ μ * ν' := by
    have hmax : max 4 ((2 : ℝ) ^ (μ + 1)) ≤ 4 * (2 : ℝ) ^ μ :=
      max_le (by linarith : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ μ) (by rw [h2pow]; linarith)
    exact (mul_le_mul_of_nonneg_right hmax hν'.le).trans_eq (by ring)
  have hnuH_tilde_le : nuH_tilde ≤ 6 * (2 : ℝ) ^ μ * ν' := by
    rw [h2pow] at h4f_ε; dsimp only [nuH_tilde, locAggNuH]; linarith
  have hτ_restated : max (6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH)
      (max (2 * (3 * nuH + 3 * ν' + 2 * ε)) (4 * nuH_tilde)) ≤ τ := by
    have h1 : 6 * (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH ≤ τ := by
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hexp_σ
        (by positivity : 0 ≤ 6 * (actionMax A : ℝ) ^ 2)) hnuH_le
        (by dsimp only [nuH]; positivity) (by positivity)
      linarith [hτ_ge']
    have h80_base : 80 * (2 : ℝ) ^ μ * ν' ≤ τ := by
      have : 40 * (2 : ℝ) ^ μ * ν' * 1 * 2 ≤
          40 * (2 : ℝ) ^ μ * ν' * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by gcongr
      linarith [hτ_ge']
    have h1f : (1 : ℝ) ≤ maxNhdSize G κ := by exact_mod_cast maxNhdSize_pos G κ
    have h2ε : 2 * ε ≤ ν' := by nlinarith [h2f_ε, h1f, hε]
    have hν'_2μ : ν' ≤ (2 : ℝ) ^ μ * ν' := le_mul_of_one_le_left hν'.le h2μ_ge
    exact max_le h1 (max_le (by linarith) (by linarith))
  have hα_bd : (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH_tilde ≤ (3 / 20 : ℝ) * τ := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hexp_σ (sq_nonneg (actionMax A : ℝ)))
      hnuH_tilde_le (by dsimp only [nuH_tilde, locAggNuH, nuH]; positivity) (by positivity)
    linarith [hτ_ge']
  have hhr_tilde : (actionMax A : ℝ) ^ 2 * Real.exp σ_tilde * nuH_tilde < τ := by linarith
  have h4_tilde : 4 * nuH_tilde ≤ τ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hτ_restated)
  let ζ_next := locMWIter G β κ s₀ a₀ τ (1 / τ) Qhat (uniformPolicy V S A) (p_max + 1)
  have hkap : IsKappaHopPolicy G κ ζ_next := isKappaHopPolicy_locMWStep G β κ s₀ a₀ τ (1 / τ) Qhat _
  have hreg : IsPolicySigmaRegular (2 * ν' / ((Fintype.card V : ℝ) * τ)) ζ_next :=
    (locMWIter_isPolicySigmaRegular β κ s₀ a₀ hτ hQ hε hQhat (p_max + 1)).mono hσ_le
  have hdec : IsPolicyDecay G (1 / 4) μ ζ_next := by
    refine (locMWIter_isPolicyDecay β κ s₀ a₀ hτ hQ hε hQhat h4_tilde hhr_tilde
      (p_max + 1)).mono_nu ?_
    rw [div_le_iff₀ (sub_pos.mpr hhr_tilde)]; linarith
  have hQ_next : IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_next u b) := by
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnt : (Fintype.card V : ℝ) * τ * (2 * ν' / ((Fintype.card V : ℝ) * τ)) ≤ 2 * ν' :=
      (show (Fintype.card V : ℝ) * τ * (2 * ν' / ((Fintype.card V : ℝ) * τ)) = 2 * ν' by
        field_simp [hV_ne, hτ.ne']).le
    exact M.isQDecay_localQFn_nuPrimeRep_of_quarter hγ hτ.le hreg hdec le_rfl hC hnt
  have hp_cast : -Real.logb 2 ((4 + c_pe / ((2 : ℝ) ^ μ * ν')) / (3 * ((κ : ℝ) / 2 + 1) ^ μ)) ≤
      ((p_max + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hp_max
  have hval := (lem_policy_improvement_error_restated M β κ s₀ a₀ hν' hτ hc_pe hκβ ζ_m hQ hQhat
    hτ_restated hp_cast).2
  have hval' : ∀ s, M.softBellman τ (M.valueFn τ ζ_m) s - M.valueFn τ ζ_next s ≤
      (3 * ν' / (1 - M.γ)) * (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := fun s ↦ by
    have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
    have hR_nn : 0 ≤ (4 + c_pe / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := by positivity
    have hfac : (1 / (1 - M.γ)) * (2 * (maxNhdSize G κ : ℝ) * ε + 2 * ν') ≤
        (1 / (1 - M.γ)) * (3 * ν') :=
      mul_le_mul_of_nonneg_left (by dsimp only [ε]; linarith [h2f_ε]) (by positivity)
    exact (((hval s).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hfac hR_nn)).trans_eq
      (by ring)
  exact ⟨hkap, hreg, hdec, hQ_next, hval'⟩

end MainPolicyImprovementError

end Papers.arxiv_2211_17116
