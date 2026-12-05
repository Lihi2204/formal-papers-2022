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

public import Papers.arxiv_2211_17116.LocalizedTDSetup

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Beta-Hop Localized TD(0) Step-Size Weights, Epoch Unrolling, and Delayed Azuma Helpers

Establishes polynomial step-size sequences (`tdStepSize`, `betaHopTDThreshold`,
`betaHopTDStepSizeSeq`), telescoping product decay and step weights (`tdProdDecay`, `tdStepWeight`),
exact asynchronous TD epoch unrolling (`tdNoiseAcc`, `tdError_epoch_unroll`), deterministic weight
and drift envelopes, and delayed-martingale concentration helpers for `alg:beta-hop-TD-0` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.tdStepSize`, `Papers.arxiv_2211_17116.tdProdDecay`,
  `Papers.arxiv_2211_17116.tdStepWeight`, `Papers.arxiv_2211_17116.NetworkMDP.tdNoiseAcc`,
  `Papers.arxiv_2211_17116.NetworkMDP.tdError_epoch_unroll`.
* `Papers.arxiv_2211_17116.betaHopTDThreshold`,
  `Papers.arxiv_2211_17116.betaHopTDStepSizeSeq`,
  `Papers.arxiv_2211_17116.NetworkMDP.betaHopTDEvalBound`.
* `Papers.arxiv_2211_17116.NetworkMDP.abs_betaHopTDValueIter_sub_lag_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.abs_occDiffFn_le_one`,
  `Papers.arxiv_2211_17116.NetworkMDP.abs_tdNoiseFn_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.stateAction_azuma_Icc_ge_le_of_bound`.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`), Section 4.2
(, , `\eqref{eq:T_eval}`) and the
step-size / martingale-concentration lemmas in Appendix C.
-/

@[expose] public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

private abbrev BHLoc {V : Type*} (G : SimpleGraph V) (S A : V → Type*) (β : ℕ) (i : V) :=
  BetaHopState G S β i × BetaHopAction G A β i

section StepSizeWeightsAndUnroll

/-- Polynomial step-size sequence $\alpha_t = H / (t + t_0)$. -/
noncomputable def tdStepSize (H t₀ : ℝ) (t : ℕ) : ℝ := H / ((t : ℝ) + t₀)

lemma tdStepSize_def (H t₀ : ℝ) (t : ℕ) : tdStepSize H t₀ t = H / ((t : ℝ) + t₀) := rfl

lemma tdStepSize_nonneg {H t₀ : ℝ} (hH : 0 ≤ H) (ht₀ : 0 ≤ t₀) (t : ℕ) :
    0 ≤ tdStepSize H t₀ t := div_nonneg hH (by positivity)

lemma tdStepSize_antitone {H t₀ : ℝ} (hH : 0 ≤ H) (ht₀ : 0 < t₀) :
    Antitone (tdStepSize H t₀) :=
  fun _ _ _ ↦ div_le_div_of_nonneg_left hH (by positivity) (by gcongr)

/-- Product decay factor $\prod_{j = a}^{t - 1} (1 - \alpha_j d)$. -/
noncomputable def tdProdDecay (α : ℕ → ℝ) (d : ℝ) (a t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico a t, (1 - α j * d)

lemma tdProdDecay_def (α : ℕ → ℝ) (d : ℝ) (a t : ℕ) :
    tdProdDecay α d a t = ∏ j ∈ Finset.Ico a t, (1 - α j * d) := rfl

@[simp, grind =]
lemma tdProdDecay_self (α : ℕ → ℝ) (d : ℝ) (a : ℕ) : tdProdDecay α d a a = 1 := by
  simp [tdProdDecay_def]

lemma tdProdDecay_eq_one_of_le (α : ℕ → ℝ) (d : ℝ) {a t : ℕ} (hta : t ≤ a) :
    tdProdDecay α d a t = 1 := by
  rw [tdProdDecay_def, Finset.Ico_eq_empty_of_le hta, Finset.prod_empty]

lemma tdProdDecay_succ_right (α : ℕ → ℝ) (d : ℝ) {a t : ℕ} (hat : a ≤ t) :
    tdProdDecay α d a (t + 1) = (1 - α t * d) * tdProdDecay α d a t := by
  rw [tdProdDecay_def, tdProdDecay_def, Finset.prod_Ico_succ_top hat, mul_comm]

lemma tdProdDecay_nonneg (α : ℕ → ℝ) (d : ℝ) (a t : ℕ)
    (h : ∀ j ∈ Finset.Ico a t, α j * d ≤ 1) : 0 ≤ tdProdDecay α d a t :=
  Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (h j hj)

lemma tdProdDecay_le_one (α : ℕ → ℝ) (d : ℝ) (a t : ℕ)
    (h : ∀ j ∈ Finset.Ico a t, 0 ≤ α j * d ∧ α j * d ≤ 1) : tdProdDecay α d a t ≤ 1 :=
  Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (h j hj).2) fun j hj ↦ sub_le_self 1 (h j hj).1

/-- Asynchronous TD step weight $w_{k, t}(d) = \alpha_{k - 1} \prod_{j = k}^{t - 1}
(1 - \alpha_j d)$. -/
noncomputable def tdStepWeight (α : ℕ → ℝ) (d : ℝ) (k t : ℕ) : ℝ :=
  α (k - 1) * tdProdDecay α d k t

lemma tdStepWeight_def (α : ℕ → ℝ) (d : ℝ) (k t : ℕ) :
    tdStepWeight α d k t = α (k - 1) * tdProdDecay α d k t := rfl

lemma tdStepWeight_self (α : ℕ → ℝ) (d : ℝ) (t : ℕ) :
    tdStepWeight α d (t + 1) (t + 1) = α t := by simp [tdStepWeight_def]

lemma tdStepWeight_succ_right (α : ℕ → ℝ) (d : ℝ) {k t : ℕ} (hkt : k ≤ t) :
    tdStepWeight α d k (t + 1) = (1 - α t * d) * tdStepWeight α d k t := by
  rw [tdStepWeight_def, tdStepWeight_def, tdProdDecay_succ_right α d hkt]; ring

lemma tdStepWeight_nonneg {α : ℕ → ℝ} {d : ℝ} {k t : ℕ} (hα : 0 ≤ α (k - 1))
    (h : ∀ j ∈ Finset.Ico k t, α j * d ≤ 1) : 0 ≤ tdStepWeight α d k t :=
  mul_nonneg hα (tdProdDecay_nonneg α d k t h)

private lemma linear_recurrence_Icc (α : ℕ → ℝ) (d : ℝ) (u e : ℕ → ℝ)
    (hrec : ∀ t : ℕ, u (t + 1) = (1 - α t * d) * u t + α t * e t) {a t : ℕ} (hat : a ≤ t) :
    u t = tdProdDecay α d a t * u a +
      ∑ k ∈ Finset.Icc (a + 1) t, tdStepWeight α d k t * e (k - 1) := by
  induction t, hat using Nat.le_induction with
  | base => simp
  | succ t hat ih =>
    rw [hrec t, ih, mul_add, ← mul_assoc, ← tdProdDecay_succ_right α d hat, Finset.mul_sum,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [← mul_assoc, ← tdStepWeight_succ_right α d (Finset.mem_Icc.mp hk).2],
      add_assoc, Finset.sum_Icc_succ_top (by omega : a + 1 ≤ t + 1), tdStepWeight_self]
    simp

/-- Weight conservation identity: $\prod_{j = a}^{t - 1} (1 - \alpha_j d) +
d \sum_{k = a + 1}^t w_{k, t}(d) = 1$ for $a \le t$. -/
theorem tdProdDecay_add_sum_stepWeight_mul (α : ℕ → ℝ) (d : ℝ) {a t : ℕ} (hat : a ≤ t) :
    tdProdDecay α d a t + d * ∑ k ∈ Finset.Icc (a + 1) t, tdStepWeight α d k t = 1 := by
  have h := linear_recurrence_Icc α d (fun _ ↦ (1 : ℝ)) (fun _ ↦ d) (fun _ ↦ by ring) hat
  simp only [mul_one] at h
  rw [Finset.mul_sum, ← h.trans (congrArg (tdProdDecay α d a t + ·)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))]

lemma sum_tdStepWeight_le_inv {α : ℕ → ℝ} {d : ℝ} (hd : 0 < d) {a t : ℕ} (hat : a ≤ t)
    (h : ∀ j ∈ Finset.Ico a t, α j * d ≤ 1) :
    ∑ k ∈ Finset.Icc (a + 1) t, tdStepWeight α d k t ≤ 1 / d :=
  (le_div_iff₀ hd).mpr (by
    linarith [tdProdDecay_add_sum_stepWeight_mul α d hat, tdProdDecay_nonneg α d a t h])

namespace NetworkMDP

section EpochUnrolling

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
  [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] (M : NetworkMDP V G S A)

/-- Accumulated martingale-noise sequence $W^t(z_{\mathrm{loc}})$ driven by `M.tdNoiseFn`. -/
noncomputable def tdNoiseAcc (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) :
    ℕ → (BetaHopState G S β i × BetaHopAction G A β i) → ℝ
  | 0, _ => 0
  | t + 1, z_loc =>
      (1 - α t * M.betaHopMarginalDist ζ β i z_loc) *
          tdNoiseAcc hMC hσ β i τ hζ α x t z_loc +
        α t * M.tdNoiseFn hMC hσ β i τ hζ z_loc (x t, x (t + 1))

@[simp, grind =]
lemma tdNoiseAcc_zero (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.tdNoiseAcc hMC hσ β i τ hζ α x 0 z_loc = 0 := rfl

lemma tdNoiseAcc_succ (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) (t : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.tdNoiseAcc hMC hσ β i τ hζ α x (t + 1) z_loc =
      (1 - α t * M.betaHopMarginalDist ζ β i z_loc) *
          M.tdNoiseAcc hMC hσ β i τ hζ α x t z_loc +
        α t * M.tdNoiseFn hMC hσ β i τ hζ z_loc (x t, x (t + 1)) := rfl

/-- Explicit weighted-sum representation of `tdNoiseAcc`. -/
theorem tdNoiseAcc_eq_sum (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) (t : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.tdNoiseAcc hMC hσ β i τ hζ α x t z_loc =
      ∑ k ∈ Finset.Icc 1 t, tdStepWeight α (M.betaHopMarginalDist ζ β i z_loc) k t *
        M.tdNoiseFn hMC hσ β i τ hζ z_loc (x (k - 1), x k) := by
  have h := linear_recurrence_Icc α (M.betaHopMarginalDist ζ β i z_loc)
    (fun s ↦ M.tdNoiseAcc hMC hσ β i τ hζ α x s z_loc)
    (fun s ↦ M.tdNoiseFn hMC hσ β i τ hζ z_loc (x s, x (s + 1)))
    (fun s ↦ M.tdNoiseAcc_succ hMC hσ β i τ hζ α x s z_loc) (Nat.zero_le t)
  rw [h, M.tdNoiseAcc_zero, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]

private lemma tdError_succ_decomp (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) (t : ℕ) (y : BHLoc G S A β i) :
    let Δ := fun s z ↦ M.betaHopTDValueIter β i τ ζ α x s z - M.projFixedU hMC hσ β i τ hζ z
    Δ (t + 1) y - M.tdNoiseAcc hMC hσ β i τ hζ α x (t + 1) y =
      (1 - α t * M.betaHopMarginalDist ζ β i y) *
          (Δ t y - M.tdNoiseAcc hMC hσ β i τ hζ α x t y) +
        α t * (M.occDiffFn β i ζ y (x t, x (t + 1)) * Δ t y +
          @ite _ (betaHopProj G S A β i (x t) = y) (Classical.propDecidable _)
            (M.γ * Δ t (betaHopProj G S A β i (x (t + 1)))) 0) := by
  classical
  dsimp only
  rw [M.betaHopTDValueIter_succ, M.betaHopTDStep_def, M.tdNoiseAcc_succ, M.tdNoiseFn_def,
    M.occDiffFn_def]
  split_ifs with h1 h2 h2
  · rw [← h1]; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- Exact epoch unrolling identity for $\Delta_t(y) = U^t(y) - \bar{U}(y)$ for $a \le t$. -/
theorem tdError_epoch_unroll (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) {a t : ℕ} (hat : a ≤ t)
    (y : BetaHopState G S β i × BetaHopAction G A β i) :
    (M.betaHopTDValueIter β i τ ζ α x t y - M.projFixedU hMC hσ β i τ hζ y) =
      tdProdDecay α (M.betaHopMarginalDist ζ β i y) a t *
          (M.betaHopTDValueIter β i τ ζ α x a y - M.projFixedU hMC hσ β i τ hζ y) +
        (M.tdNoiseAcc hMC hσ β i τ hζ α x t y -
          tdProdDecay α (M.betaHopMarginalDist ζ β i y) a t *
            M.tdNoiseAcc hMC hσ β i τ hζ α x a y) +
        ∑ k ∈ Finset.Icc (a + 1) t,
          tdStepWeight α (M.betaHopMarginalDist ζ β i y) k t *
            (M.occDiffFn β i ζ y (x (k - 1), x k) *
                (M.betaHopTDValueIter β i τ ζ α x (k - 1) y - M.projFixedU hMC hσ β i τ hζ y) +
              @ite _ (betaHopProj G S A β i (x (k - 1)) = y) (Classical.propDecidable _)
                (M.γ * (M.betaHopTDValueIter β i τ ζ α x (k - 1) (betaHopProj G S A β i (x k)) -
                  M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i (x k)))) 0) := by
  let Δ := fun s z ↦ M.betaHopTDValueIter β i τ ζ α x s z - M.projFixedU hMC hσ β i τ hζ z
  let e : ℕ → ℝ := fun s ↦ M.occDiffFn β i ζ y (x s, x (s + 1)) * Δ s y +
    @ite _ (betaHopProj G S A β i (x s) = y) (Classical.propDecidable _)
      (M.γ * Δ s (betaHopProj G S A β i (x (s + 1)))) 0
  have h := linear_recurrence_Icc α (M.betaHopMarginalDist ζ β i y)
    (fun s ↦ Δ s y - M.tdNoiseAcc hMC hσ β i τ hζ α x s y) e
    (fun s ↦ M.tdError_succ_decomp hMC hσ β i τ hζ α x s y) hat
  have hsum : ∑ k ∈ Finset.Icc (a + 1) t,
      tdStepWeight α (M.betaHopMarginalDist ζ β i y) k t * e (k - 1) =
      ∑ k ∈ Finset.Icc (a + 1) t, tdStepWeight α (M.betaHopMarginalDist ζ β i y) k t *
        (M.occDiffFn β i ζ y (x (k - 1), x k) * Δ (k - 1) y +
          @ite _ (betaHopProj G S A β i (x (k - 1)) = y) (Classical.propDecidable _)
            (M.γ * Δ (k - 1) (betaHopProj G S A β i (x k))) 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [e]; rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)]
  dsimp only [Δ] at h hsum; linarith only [h, hsum]

end EpochUnrolling

end NetworkMDP

end StepSizeWeightsAndUnroll

section WeightAndDecayBounds

private lemma one_sub_div_le_sq_div {a m : ℝ} (ha : 2 ≤ a) (hm : 0 < m) :
    1 - a / m ≤ ((m - 1) / m) ^ 2 := by
  rw [← sub_nonneg, show ((m - 1) / m) ^ 2 - (1 - a / m) = ((a - 2) * m + 1) / m ^ 2 by
    field_simp [hm.ne']; ring]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) hm.le) zero_le_one) (sq_nonneg m)

private lemma prod_Ico_sub_one_div_sq {t₀ : ℝ} (ht₀ : 1 < t₀) {k t : ℕ} (hkt : k ≤ t) :
    (∏ j ∈ Finset.Ico k t, (((j : ℝ) + t₀ - 1) / ((j : ℝ) + t₀)) ^ 2) =
      (((k : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1)) ^ 2 := by
  induction t, hkt using Nat.le_induction with
  | base => simp [div_self (by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + t₀ - 1 ≠ 0)]
  | succ t _ ih =>
    rw [Finset.prod_Ico_succ_top ‹_›, ih, ← mul_pow,
      div_mul_div_cancel₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])]
    push_cast; congr 2; ring

lemma tdProdDecay_stepSize_nonneg {H t₀ d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht₀ : 4 * H ≤ t₀) (ht₀_pos : 0 < t₀) (j : ℕ) : 0 ≤ 1 - tdStepSize H t₀ j * d := by
  rw [sub_nonneg, tdStepSize_def]
  have h1 : H / ((j : ℝ) + t₀) ≤ 1 :=
    (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j, ht₀_pos])
  exact (mul_le_of_le_one_left hd h1).trans hd1

lemma tdProdDecay_stepSize_le_sq_ratio {H t₀ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hHd : 2 ≤ H * d) (ht₀ : 4 * H ≤ t₀) {k t : ℕ} (hkt : k ≤ t) :
    tdProdDecay (tdStepSize H t₀) d k t ≤ (((k : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1)) ^ 2 := by
  have hH : 2 ≤ H := by nlinarith
  rw [tdProdDecay_def, ← prod_Ico_sub_one_div_sq (by linarith : 1 < t₀) hkt]
  refine Finset.prod_le_prod₀ (fun j _ ↦ tdProdDecay_stepSize_nonneg hd.le hd1 ht₀
    (by linarith) j) fun j _ ↦ ?_
  rw [tdStepSize_def, show H / ((j : ℝ) + t₀) * d = (H * d) / ((j : ℝ) + t₀) by ring,
    show ((j : ℝ) + t₀ - 1) / ((j : ℝ) + t₀) = (((j : ℝ) + t₀) - 1) / ((j : ℝ) + t₀) by ring]
  exact one_sub_div_le_sq_div hHd (by linarith [Nat.cast_nonneg (α := ℝ) j])

lemma tdStepWeight_stepSize_le {H t₀ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hHd : 2 ≤ H * d) (ht₀ : 4 * H ≤ t₀) {k t : ℕ} (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    tdStepWeight (tdStepSize H t₀) d k t ≤ H / ((t : ℝ) + t₀ - 1) ∧
      tdStepWeight (tdStepSize H t₀) d k t ≤ H / (t : ℝ) := by
  have hH : 2 ≤ H := by nlinarith
  have hk_pos : 0 < (k : ℝ) + t₀ - 1 := by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]
  have ht_pos : 0 < (t : ℝ) + t₀ - 1 := by
    linarith [show (1 : ℝ) ≤ t from by exact_mod_cast hk1.trans hkt]
  have hw : tdStepWeight (tdStepSize H t₀) d k t ≤ H / ((t : ℝ) + t₀ - 1) := by
    rw [tdStepWeight_def, tdStepSize_def, Nat.cast_sub hk1, Nat.cast_one]
    calc _ ≤ (H / ((k : ℝ) + t₀ - 1)) * (((k : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1)) ^ 2 := by
          simpa only [show (k : ℝ) - 1 + t₀ = (k : ℝ) + t₀ - 1 by ring] using
            mul_le_mul_of_nonneg_left (tdProdDecay_stepSize_le_sq_ratio hd hd1 hHd ht₀ hkt)
              (by positivity)
      _ = H * ((k : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1) ^ 2 := by field_simp [hk_pos.ne', ht_pos.ne']
      _ ≤ H * ((t : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1) ^ 2 := by gcongr
      _ = H / ((t : ℝ) + t₀ - 1) := by field_simp [ht_pos.ne']
  exact ⟨hw, hw.trans (div_le_div_of_nonneg_left (by linarith)
    (Nat.cast_pos.mpr (hk1.trans hkt)) (by linarith))⟩

lemma sum_tdStepWeight_stepSize_sq_le {H t₀ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hHd : 2 ≤ H * d) (ht₀ : 4 * H ≤ t₀) {a t : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a t, (tdStepWeight (tdStepSize H t₀) d k t) ^ 2 ≤ H ^ 2 / (t : ℝ) := by
  have hH : 2 ≤ H := by nlinarith
  have ht₀_pos : 0 < t₀ := by linarith
  by_cases hat : a ≤ t
  · have hstep : ∀ j, tdStepSize H t₀ j * d ≤ 1 := fun j ↦
      by linarith [tdProdDecay_stepSize_nonneg hd.le hd1 ht₀ ht₀_pos j]
    have hsum_w : ∑ k ∈ Finset.Icc a t, tdStepWeight (tdStepSize H t₀) d k t ≤ H := by
      have h1 := sum_tdStepWeight_le_inv (α := tdStepSize H t₀) hd (by omega : a - 1 ≤ t)
        fun j _ ↦ hstep j
      rw [Nat.sub_add_cancel ha] at h1; exact h1.trans ((div_le_iff₀ hd).mpr (by linarith))
    have hterm : ∑ k ∈ Finset.Icc a t, (tdStepWeight (tdStepSize H t₀) d k t) ^ 2 ≤
        ∑ k ∈ Finset.Icc a t, (H / (t : ℝ)) * tdStepWeight (tdStepSize H t₀) d k t :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (tdStepWeight_stepSize_le hd hd1 hHd ht₀
          (ha.trans (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2).2
          (tdStepWeight_nonneg (tdStepSize_nonneg (by linarith) ht₀_pos.le _) fun j _ ↦ hstep j)
    exact hterm.trans ((Finset.mul_sum ..).symm.trans_le
      ((mul_le_mul_of_nonneg_left hsum_w (by positivity)).trans_eq (by ring)))
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

lemma sum_tdStepWeight_stepSize_mul_lag_le {H t₀ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hHd : 2 ≤ H * d) (ht₀ : 4 * H ≤ t₀) {m : ℕ} (hm : 2 * (m : ℝ) ≤ t₀) (a t : ℕ) :
    ∑ k ∈ Finset.Icc (a + 1) t,
        tdStepWeight (tdStepSize H t₀) d k t * tdStepSize H t₀ (k - 1 - m) ≤
      2 * H ^ 2 / (t : ℝ) := by
  have hH : 2 ≤ H := by nlinarith
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    have ht_t0_pos : 0 < (t : ℝ) + t₀ - 1 := by linarith
    have hterm : ∀ k ∈ Finset.Icc (a + 1) t,
        tdStepWeight (tdStepSize H t₀) d k t * tdStepSize H t₀ (k - 1 - m) ≤
          2 * H ^ 2 / ((t : ℝ) + t₀ - 1) ^ 2 := fun k hk ↦ by
      obtain ⟨hak, hkt⟩ := Finset.mem_Icc.mp hk; have hk1 : 1 ≤ k := by omega
      have hk_pos : 0 < (k : ℝ) + t₀ - 1 :=
        by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]
      have hden : ((k : ℝ) + t₀ - 1) / 2 ≤ ((k - 1 - m : ℕ) : ℝ) + t₀ := by
        by_cases hmk : m ≤ k - 1
        · rw [Nat.cast_sub hmk, Nat.cast_sub hk1, Nat.cast_one]
          have hge : (m : ℝ) + 1 ≤ (k : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ k)
          exact (div_le_iff₀ two_pos).mpr (by linarith only [hm, hge])
        · have hlt : ((k - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k - 1 < m)
          rw [Nat.cast_sub hk1, Nat.cast_one] at hlt
          linarith only [hm, hlt, Nat.cast_nonneg (α := ℝ) (k - 1 - m)]
      have hlag : tdStepSize H t₀ (k - 1 - m) ≤ 2 * (H / ((k : ℝ) + t₀ - 1)) :=
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hden).trans_eq
          (by rw [div_div_eq_mul_div, mul_comm H 2, mul_div_assoc])
      have hw : tdStepWeight (tdStepSize H t₀) d k t ≤
          (H / ((k : ℝ) + t₀ - 1)) * (((k : ℝ) + t₀ - 1) / ((t : ℝ) + t₀ - 1)) ^ 2 := by
        rw [tdStepWeight_def, tdStepSize_def, Nat.cast_sub hk1, Nat.cast_one]
        simpa only [show (k : ℝ) - 1 + t₀ = (k : ℝ) + t₀ - 1 by ring] using
          mul_le_mul_of_nonneg_left (tdProdDecay_stepSize_le_sq_ratio hd hd1 hHd ht₀ hkt)
            (div_nonneg (by linarith) hk_pos.le)
      exact (mul_le_mul hw hlag (tdStepSize_nonneg (by linarith) (by linarith) _)
        (by positivity)).trans_eq (by field_simp [hk_pos.ne', ht_t0_pos.ne'])
    have hcard : ((Finset.Icc (a + 1) t).card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast
        (Finset.card_le_card (Finset.Icc_subset_Icc (Nat.le_add_left 1 a) le_rfl)).trans_eq
          (by simp)
    calc _ ≤ ∑ _k ∈ Finset.Icc (a + 1) t, 2 * H ^ 2 / ((t : ℝ) + t₀ - 1) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ (t : ℝ) * (2 * H ^ 2 / ((t : ℝ) + t₀ - 1) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (t : ℝ) * (2 * H ^ 2 / (t : ℝ) ^ 2) := by gcongr; linarith
      _ = 2 * H ^ 2 / (t : ℝ) := by field_simp [ht_pos.ne']

lemma tdProdDecay_stepSize_le_rpow {H t₀ d : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (ht₀ : 0 < t₀)
    {a t : ℕ} (hat : a ≤ t) (h : ∀ j ∈ Finset.Ico a t, tdStepSize H t₀ j * d ≤ 1) :
    tdProdDecay (tdStepSize H t₀) d a t ≤ (((a : ℝ) + t₀) / ((t : ℝ) + t₀)) ^ (H * d) := by
  induction t, hat using Nat.le_induction with
  | base => simp [div_self (by positivity : (a : ℝ) + t₀ ≠ 0)]
  | succ t hat ih =>
    rw [tdProdDecay_succ_right (tdStepSize H t₀) d hat]
    have hprev := fun j hj ↦ h j (Finset.Ico_subset_Ico_right (Nat.le_succ t) hj)
    have ht_pos : 0 < (t : ℝ) + t₀ := by positivity
    have ht1_pos : 0 < (t : ℝ) + 1 + t₀ := by positivity
    have h_step : 1 - tdStepSize H t₀ t * d ≤
        (((t : ℝ) + t₀) / ((t : ℝ) + 1 + t₀)) ^ (H * d) := by
      have h1 : 1 - H / ((t : ℝ) + t₀) * d ≤ Real.exp (-(H * d) / ((t : ℝ) + t₀)) := by
        rw [neg_div, div_mul_eq_mul_div]; linarith [Real.add_one_le_exp (-(H * d / ((t : ℝ) + t₀)))]
      have hlog : Real.log (((t : ℝ) + 1 + t₀) / ((t : ℝ) + t₀)) ≤ 1 / ((t : ℝ) + t₀) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp [ht_pos.ne']; ring)
      rw [Real.log_div ht1_pos.ne' ht_pos.ne'] at hlog
      have hmul : -(H * d) / ((t : ℝ) + t₀) ≤
          (H * d) * Real.log (((t : ℝ) + t₀) / ((t : ℝ) + 1 + t₀)) := by
        rw [Real.log_div ht_pos.ne' ht1_pos.ne']
        linarith [mul_le_mul_of_nonneg_left (by linarith : -(1 / ((t : ℝ) + t₀)) ≤
            Real.log ((t : ℝ) + t₀) - Real.log ((t : ℝ) + 1 + t₀)) (mul_nonneg hH hd),
          show -(H * d) / ((t : ℝ) + t₀) = H * d * -(1 / ((t : ℝ) + t₀)) by ring]
      exact h1.trans ((Real.exp_le_exp.mpr hmul).trans_eq
        (by rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log _)]))
    calc _ ≤ (((t : ℝ) + t₀) / ((t : ℝ) + 1 + t₀)) ^ (H * d) *
            (((a : ℝ) + t₀) / ((t : ℝ) + t₀)) ^ (H * d) :=
          mul_le_mul h_step (ih hprev) (tdProdDecay_nonneg _ _ _ _ hprev) (by positivity)
      _ = (((a : ℝ) + t₀) / (((t + 1 : ℕ) : ℝ) + t₀)) ^ (H * d) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; push_cast; field_simp [ht_pos.ne', ht1_pos.ne']

lemma tdProdDecay_stepSize_le_nine_div_seventeen {H t₀ d γ : ℝ} (hH : 0 ≤ H) (hd : 0 < d)
    (ht₀ : 0 < t₀) (hγ1 : γ < 1) (hHd : 2 / (1 - γ) ≤ H * d)
    {a t : ℕ} (hat : a ≤ t) (h : ∀ j ∈ Finset.Ico a t, tdStepSize H t₀ j * d ≤ 1)
    (hexp : Real.exp ((1 - γ) / 3) * ((a : ℝ) + t₀) ≤ (t : ℝ) + t₀) :
    tdProdDecay (tdStepSize H t₀) d a t ≤ 9 / 17 := by
  have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
  have hratio : ((a : ℝ) + t₀) / ((t : ℝ) + t₀) ≤ Real.exp (-((1 - γ) / 3)) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith [mul_comm (Real.exp ((1 - γ) / 3)) ((a : ℝ) + t₀)]
  have hrpow := Real.rpow_le_rpow (by positivity) hratio (mul_nonneg hH hd.le)
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm _ (H * d)] at hrpow
  have h23 : (2 / 3 : ℝ) ≤ ((1 - γ) / 3) * (H * d) :=
    (show (2 / 3 : ℝ) = ((1 - γ) / 3) * (2 / (1 - γ)) by field_simp [h1mg.ne']).trans_le
      (mul_le_mul_of_nonneg_left hHd (by positivity))
  have hexp_23 : Real.exp (-(2 / 3 : ℝ)) ≤ 9 / 17 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 17 / 9) (by norm_num at hsum; exact hsum)).trans_eq
      (by norm_num)
  exact (tdProdDecay_stepSize_le_rpow hH hd.le ht₀ hat h).trans
    (hrpow.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp_23))

lemma NetworkMDP.abs_betaHopTDValueIter_sub_lag_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (M : NetworkMDP V G S A) (β : ℕ) (i : V) {τ : ℝ} (hτ : 0 ≤ τ)
    (ζ : Policy V S A) {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) (hα_anti : Antitone α)
    (x : ℕ → JointState S × JointAction A) {m k : ℕ} (hmk : m + 1 ≤ k)
    (y : BetaHopState G S β i × BetaHopAction G A β i) :
    |M.betaHopTDValueIter β i τ ζ α x (k - 1) y -
        M.betaHopTDValueIter β i τ ζ α x (k - 1 - m) y| ≤
      (m : ℝ) * α (k - 1 - m) * (M.tdEffRewardBound τ / (1 - M.γ)) := by
  classical
  set B : ℝ := M.tdEffRewardBound τ / (1 - M.γ); let f := M.betaHopTDValueIter β i τ ζ α x
  have h1mg : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hB_nn : 0 ≤ B := div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg.le
  have hstep : ∀ t : ℕ, |f (t + 1) y - f t y| ≤ α t * B := fun t ↦ by
    dsimp only [f]; rw [M.betaHopTDValueIter_succ, M.betaHopTDStep_def]; split_ifs with hy
    · set z' := betaHopProj G S A β i (x (t + 1))
      rw [← hy, show (1 - α t) * f t y + α t * (M.tdEffReward β i τ ζ y + M.γ * f t z') - f t y =
          α t * ((M.tdEffReward β i τ ζ y + M.γ * f t z') - f t y) by ring,
        abs_mul, abs_of_nonneg (hα t).1]
      have hsum_nn : 0 ≤ M.tdEffReward β i τ ζ y + M.γ * f t z' :=
        add_nonneg (M.tdEffReward_nonneg hτ ζ y)
          (mul_nonneg M.γ_nonneg (M.betaHopTDValueIter_nonneg hτ ζ hα x t z'))
      have hsum_le : M.tdEffReward β i τ ζ y + M.γ * f t z' ≤ B :=
        (add_le_add (M.tdEffReward_le hτ ζ y) (mul_le_mul_of_nonneg_left
          (M.betaHopTDValueIter_le hτ ζ hα x t z') M.γ_nonneg)).trans_eq
          (by dsimp only [B]; field_simp [h1mg.ne']; ring)
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
        ⟨by linarith only [hsum_le, M.betaHopTDValueIter_nonneg hτ ζ hα x t y],
         by linarith only [hsum_nn, M.betaHopTDValueIter_le hτ ζ hα x t y]⟩) (hα t).1
    · rw [sub_self, abs_zero]; exact mul_nonneg (hα t).1 hB_nn
  set t₀ : ℕ := k - 1 - m; rw [show k - 1 = t₀ + m by omega]
  have htele : ∀ n : ℕ, |f (t₀ + n) y - f t₀ y| ≤ (n : ℝ) * α t₀ * B := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc |f (t₀ + (n + 1)) y - f t₀ y|
          ≤ |f (t₀ + n + 1) y - f (t₀ + n) y| + |f (t₀ + n) y - f t₀ y| := by
            simpa only [add_assoc] using abs_sub_le (f (t₀ + (n + 1)) y) (f (t₀ + n) y) (f t₀ y)
        _ ≤ α (t₀ + n) * B + (n : ℝ) * α t₀ * B := add_le_add (hstep _) ih
        _ ≤ α t₀ * B + (n : ℝ) * α t₀ * B :=
            add_le_add (mul_le_mul_of_nonneg_right (hα_anti (Nat.le_add_right t₀ n)) hB_nn) le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * α t₀ * B := by push_cast; ring
  exact htele m

end WeightAndDecayBounds

section ParametersAndBounds

/-- Threshold $t_0 = \max(4H, 2 K_2 \log T)$ for the $\beta$-hop Localized TD(0) step size. -/
noncomputable def betaHopTDThreshold (T K₂ H : ℝ) : ℝ := max (4 * H) (2 * K₂ * Real.log T)

lemma betaHopTDThreshold_def (T K₂ H : ℝ) :
    betaHopTDThreshold T K₂ H = max (4 * H) (2 * K₂ * Real.log T) := rfl

lemma four_mul_le_betaHopTDThreshold (T K₂ H : ℝ) :
    4 * H ≤ betaHopTDThreshold T K₂ H := le_max_left _ _

lemma two_mul_log_le_betaHopTDThreshold (T K₂ H : ℝ) :
    2 * K₂ * Real.log T ≤ betaHopTDThreshold T K₂ H := le_max_right _ _

/-- Polynomial step-size sequence $\alpha_t = H / (t + t_0)$ with
$t_0 = \max(4H, 2 K_2 \log T)$. -/
noncomputable def betaHopTDStepSizeSeq (K₂ H : ℝ) (T t : ℕ) : ℝ :=
  H / ((t : ℝ) + betaHopTDThreshold (T : ℝ) K₂ H)

lemma betaHopTDStepSizeSeq_def (K₂ H : ℝ) (T t : ℕ) :
    betaHopTDStepSizeSeq K₂ H T t = H / ((t : ℝ) + betaHopTDThreshold (T : ℝ) K₂ H) := rfl

lemma betaHopTDStepSizeSeq_eq_tdStepSize (K₂ H : ℝ) (T : ℕ) :
    betaHopTDStepSizeSeq K₂ H T = tdStepSize H (betaHopTDThreshold (T : ℝ) K₂ H) := rfl

lemma betaHopTDStepSizeSeq_bounds {K₂ H : ℝ} (hH : 0 < H) (T t : ℕ) :
    0 ≤ betaHopTDStepSizeSeq K₂ H T t ∧ betaHopTDStepSizeSeq K₂ H T t ≤ 1 := by
  have ht₀ := four_mul_le_betaHopTDThreshold (T : ℝ) K₂ H
  have ht₀_pos : 0 < betaHopTDThreshold (T : ℝ) K₂ H := by linarith
  rw [betaHopTDStepSizeSeq_def]
  exact ⟨div_nonneg hH.le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])⟩

/-- Explicit sample complexity bound $T_{\mathrm{eval}}$ matching `eq:T_eval`. -/
noncomputable def NetworkMDP.betaHopTDEvalBound {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (K₁ K₂ ξ : ℝ) (β : ℕ) (τ ν' μ δ : ℝ) : ℕ :=
  let R_eff := M.tdEffRewardBound τ; let Φ := ((β : ℝ) + 1) ^ μ
  let C₀ := 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ / (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
  let A₀ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * δ)
  Nat.ceil (4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 +
    2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2))

lemma NetworkMDP.betaHopTDEvalBound_def {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (K₁ K₂ ξ : ℝ) (β : ℕ) (τ ν' μ δ : ℝ) :
    M.betaHopTDEvalBound K₁ K₂ ξ β τ ν' μ δ =
      let R_eff := M.tdEffRewardBound τ; let Φ := ((β : ℝ) + 1) ^ μ
      let C₀ := 20000000 * Φ ^ 2 * R_eff ^ 2 * K₂ / (ν' ^ 2 * (1 - M.γ) ^ 4 * ξ ^ 2)
      let A₀ := 12 * K₂ * (Fintype.card V : ℝ) / (ξ * δ)
      Nat.ceil (4 * C₀ * (Real.log (16 * A₀ * C₀)) ^ 2 +
        2000 * Φ * R_eff * (K₁ + 1) * (K₂ + 1) / (ν' * (1 - M.γ) ^ 2 * ξ ^ 2)) := rfl

lemma mul_log_mul_le_of_ge {C A T : ℝ} (hC : 0 < C) (hA : 0 < A) (hT : 0 < T)
    (hge : 2 * C * Real.log (2 * A * C) ≤ T) : C * Real.log (A * T) ≤ T := by
  have h1 : Real.log (A * T) = Real.log (2 * A * C) + Real.log (T / (2 * C)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hlog := (Real.log_le_sub_one_of_pos (by positivity : 0 < T / (2 * C))).trans
    (sub_le_self _ zero_le_one)
  have h2 := (mul_le_mul_of_nonneg_left hlog hC.le).trans_eq
    (by field_simp [hC.ne'] : C * (T / (2 * C)) = T / 2)
  rw [h1, mul_add]; linarith

lemma mul_log_mul_sq_le_of_ge {C A T : ℝ} (hC : 0 < C) (hA : 0 < A) (hAT : 1 ≤ A * T)
    (hAC : 1 ≤ 16 * A * C) (hge : 4 * C * (Real.log (16 * A * C)) ^ 2 ≤ T) :
    C * (Real.log (A * T)) ^ 2 ≤ T := by
  have hT : 0 < T := by
    by_contra hT0; push Not at hT0; linarith [mul_nonpos_of_nonneg_of_nonpos hA.le hT0]
  have hlogAC := Real.log_nonneg hAC; have hlogAT := Real.log_nonneg hAT
  have hsqrt_le : 2 * Real.sqrt C * Real.log (16 * A * C) ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt C * Real.log (16 * A * C)),
      mul_pow, mul_pow, Real.sq_sqrt hC.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_le_sqrt hge
  have harg : 2 * Real.sqrt A * (2 * Real.sqrt C) = Real.sqrt (16 * A * C) := by
    rw [show 2 * Real.sqrt A * (2 * Real.sqrt C) = Real.sqrt 16 * (Real.sqrt A * Real.sqrt C) by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring,
      ← Real.sqrt_mul hA.le, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    congr 1; ring
  have hlin := mul_log_mul_le_of_ge (by positivity : 0 < 2 * Real.sqrt C) (Real.sqrt_pos.mpr hA)
    (Real.sqrt_pos.mpr hT) (by rw [harg, Real.log_sqrt (by positivity)]; linarith)
  rw [show 2 * Real.sqrt C * Real.log (Real.sqrt A * Real.sqrt T) = Real.sqrt C * Real.log (A * T)
    by rw [← Real.sqrt_mul hA.le, Real.log_sqrt (by positivity)]; ring] at hlin
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  rwa [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hT.le] at hsq

/-- Symmetric truncation operator $\mathrm{clip}_B(z) = \max(-B, \min(B, z))$. -/
def tdTrunc (B z : ℝ) : ℝ := max (-B) (min B z)

lemma tdTrunc_def (B z : ℝ) : tdTrunc B z = max (-B) (min B z) := rfl

lemma abs_tdTrunc_le {B : ℝ} (hB : 0 ≤ B) (z : ℝ) : |tdTrunc B z| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma tdTrunc_eq_self {B z : ℝ} (hz : |z| ≤ B) : tdTrunc B z = z := by
  obtain ⟨h1, h2⟩ := abs_le.mp hz; simp [tdTrunc, min_eq_right h2, max_eq_right h1]

lemma abs_tdTrunc_sub_le (B u v : ℝ) : |tdTrunc B u - tdTrunc B v| ≤ |u - v| := by
  have hmin : |min B u - min B v| ≤ |u - v| := by
    rcases le_total B u with hBu | huB <;> rcases le_total B v with hBv | hvB <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      exact abs_sub_le_iff.mpr ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
        by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  set x := min B u; set y := min B v
  refine (?_ : |max (-B) x - max (-B) y| ≤ |x - y|).trans hmin
  rcases le_total (-B) x with h1 | h1 <;> rcases le_total (-B) y with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, *] <;>
    exact abs_sub_le_iff.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩

lemma continuous_tdTrunc (B : ℝ) : Continuous (tdTrunc B) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma NetworkMDP.abs_occDiffFn_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (β : ℕ) (i : V)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (y : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) :
    |M.occDiffFn β i ζ y p| ≤ 1 := by
  classical
  have hprob := M.betaHopMarginalDist_isProbDist hMC (inv_exp_card_mul_prod_card_pos A σ)
    (mem_piDelta_of_isPolicySigmaRegular hζ) β i
  have h0 := hprob.nonneg y; have h1 := hprob.le_one y
  rw [M.occDiffFn_def]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma NetworkMDP.abs_tdNoiseFn_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ)
    (β : ℕ) (i : V) {τ : ℝ} (hτ : 0 ≤ τ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (y : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) :
    |M.tdNoiseFn hMC hσ β i τ hζ y p| ≤ M.tdEffRewardBound τ / (1 - M.γ) := by
  have h1mg : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  set B : ℝ := M.tdEffRewardBound τ / (1 - M.γ); set z2 := betaHopProj G S A β i p.2
  rw [M.tdNoiseFn_def]; split_ifs
  · have hsum_le : M.tdEffReward β i τ ζ y + M.γ * M.projFixedU hMC hσ β i τ hζ z2 ≤ B :=
      (add_le_add (M.tdEffReward_le hτ ζ y) (mul_le_mul_of_nonneg_left
        (M.projFixedU_le hMC hσ β i hτ hζ z2) M.γ_nonneg)).trans_eq
        (by dsimp only [B]; field_simp [h1mg.ne']; ring)
    have hsum_nn : 0 ≤ M.tdEffReward β i τ ζ y + M.γ * M.projFixedU hMC hσ β i τ hζ z2 :=
      add_nonneg (M.tdEffReward_nonneg hτ ζ y)
        (mul_nonneg M.γ_nonneg (M.projFixedU_nonneg hMC hσ β i hτ hζ z2))
    exact abs_sub_le_iff.mpr ⟨by linarith only [hsum_le, M.projFixedU_nonneg hMC hσ β i hτ hζ y],
      by linarith only [hsum_nn, M.projFixedU_le hMC hσ β i hτ hζ y]⟩
  · simpa [abs_zero] using div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg.le

lemma NetworkMDP.stateAction_azuma_Icc_ge_le_of_bound
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) {K₁ K₂ : ℝ}
    (hmix : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂))
    (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν] (m a b : ℕ)
    (hma : m + 1 ≤ a) (G_fn : ℕ → (ℕ → JointState S × JointAction A) →
      (JointState S × JointAction A) × (JointState S × JointAction A) → ℝ)
    (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t) (hG_meas : ∀ t ∈ Finset.Icc a b, ∀ p,
      StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G_fn t x p))
    (hG_bdd : ∀ t ∈ Finset.Icc a b, ∀ x p, |G_fn t x p| ≤ B t)
    (hG_stat : ∀ t ∈ Finset.Icc a b, ∀ x,
      stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ) (G_fn t x) = 0)
    {V_hi η : ℝ} (hV_le : ∑ t ∈ Finset.Icc a b, (B t) ^ 2 ≤ V_hi) (hη : 0 < η) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
        {x | η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G_fn t x (x (t - 1), x t)|} ≤
      2 * ((m : ℝ) + 1) * Real.exp (-(η ^ 2 / (8 * ((m : ℝ) + 1) * V_hi))) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (B _)) with hV0 | hV_pos
  · have hBt0 : ∀ t ∈ Finset.Icc a b, B t = 0 := fun t ht ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hV0.symm t ht)
    have hempty : {x : ℕ → JointState S × JointAction A |
        η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G_fn t x (x (t - 1), x t)|} = ∅ := by
      ext x
      have hG0 := Finset.sum_eq_zero fun t ht ↦
        abs_nonpos_iff.mp ((hG_bdd t ht x (x (t - 1), x t)).trans_eq (hBt0 t ht))
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Finset.sum_eq_zero hBt0, mul_zero, add_zero, hG0, abs_zero]
      exact hη
    rw [hempty, measureReal_empty]; positivity
  · refine (M.stateAction_azuma_Icc_ge_le hMC hζ hmix ν m a b hma G_fn B hB
      hG_meas hG_bdd hG_stat hη).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity))
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
      (mul_le_mul_of_nonneg_left hV_le (by positivity))

lemma sum_Icc_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) {m u : ℕ} (hmu : m ≤ u) :
    ∑ k ∈ Finset.Icc 1 u, f k = ∑ k ∈ Finset.Icc 1 m, f k + ∑ k ∈ Finset.Icc (m + 1) u, f k := by
  induction u, hmu using Nat.le_induction with
  | base => simp
  | succ u _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ u + 1), ih,
      Finset.sum_Icc_succ_top (by omega : m + 1 ≤ u + 1), add_assoc]

lemma exp1_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by
    linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 6)).le,
      mul_inv_cancel₀ (Real.exp_pos (1 / 6)).ne']
  rw [show Real.exp 1 = (Real.exp (1 / 6)) ^ (6 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 6).trans_lt (by norm_num)

lemma exp_neg_le_inv_cube_of_log_le {x E : ℝ} (hx : 0 < x) (h : 3 * Real.log x ≤ E) :
    Real.exp (-E) ≤ (x ^ 3)⁻¹ := by
  calc Real.exp (-E) ≤ Real.exp (-(3 * Real.log x)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp ((3 : ℕ) * Real.log x))⁻¹ := by rw [Real.exp_neg]; norm_num
    _ = (x ^ 3)⁻¹ := by rw [Real.exp_nat_mul, Real.exp_log hx]

lemma measureReal_biUnion_V_Zloc_Icc_le {V : Type*} [Fintype V] (Zloc : V → Type*)
    [∀ i, Fintype (Zloc i)] {T lo : ℕ} {ξ P : ℝ} (hlo : 1 ≤ lo) (hP : 0 ≤ P)
    (hZcard_le : ∀ i : V, (Fintype.card (Zloc i) : ℝ) ≤ 1 / ξ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ∀ i : V, Zloc i → ℕ → Set Ω)
    (hpt : ∀ (i : V) (y : Zloc i), ∀ u ∈ Finset.Icc lo T, μ.real (E i y u) ≤ P) :
    μ.real (⋃ i : V, ⋃ y : Zloc i, ⋃ u ∈ Finset.Icc lo T, E i y u) ≤
      (Fintype.card V : ℝ) * ((1 / ξ) * (T : ℝ) * P) := by
  have hcard_Icc : ((Finset.Icc lo T).card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc hlo le_rfl)).trans_eq (by simp)
  rw [show (⋃ i : V, ⋃ y : Zloc i, ⋃ u ∈ Finset.Icc lo T, E i y u) =
    ⋃ i ∈ (Finset.univ : Finset V), ⋃ y ∈ (Finset.univ : Finset (Zloc i)),
      ⋃ u ∈ Finset.Icc lo T, E i y u by simp only [Finset.mem_univ, Set.iUnion_true]]
  calc μ.real (⋃ i ∈ (Finset.univ : Finset V), ⋃ y ∈ (Finset.univ : Finset (Zloc i)),
        ⋃ u ∈ Finset.Icc lo T, E i y u)
      ≤ ∑ i : V, μ.real (⋃ y ∈ (Finset.univ : Finset (Zloc i)),
          ⋃ u ∈ Finset.Icc lo T, E i y u) := measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ i : V, ∑ y : Zloc i, μ.real (⋃ u ∈ Finset.Icc lo T, E i y u) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ i : V, ∑ y : Zloc i, ∑ u ∈ Finset.Icc lo T, μ.real (E i y u) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun y _ ↦
          measureReal_biUnion_finset_le (Finset.Icc lo T) _
    _ ≤ ∑ i : V, ∑ _y : Zloc i, ∑ _u ∈ Finset.Icc lo T, P :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun u hu ↦
          hpt i y u hu
    _ ≤ ∑ _i : V, (1 / ξ) * ((T : ℝ) * P) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul (hZcard_le i) (mul_le_mul_of_nonneg_right hcard_Icc hP)
          (by positivity) ((Nat.cast_nonneg _).trans (hZcard_le i))
    _ = (Fintype.card V : ℝ) * ((1 / ξ) * (T : ℝ) * P) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

lemma NetworkMDP.betaHop_azuma_stepWeight_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M) {σ K₁ K₂ ξ : ℝ}
    (hξ : 0 < ξ) (β : ℕ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (hmix : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂))
    (hξ_le : ∀ (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i),
      ξ ≤ M.betaHopMarginalDist ζ β i z_loc)
    (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν]
    {H A₀ P C_bd η : ℝ} {T m a_lo u : ℕ} (hK₁ : 0 < K₁) (hAT_pos : 0 < A₀ * (T : ℝ))
    (hP_eq : P = 2 * ((m : ℝ) + 1) * ((A₀ * (T : ℝ)) ^ 3)⁻¹)
    (ht₀_ge : 4 * H ≤ betaHopTDThreshold (T : ℝ) K₂ H) (hma : m + 1 ≤ a_lo) (hau : a_lo ≤ u)
    (hC_nn : 0 ≤ C_bd) (hη : 0 < η) (i : V) (y : BetaHopState G S β i × BetaHopAction G A β i)
    (hd_pos : 0 < M.betaHopMarginalDist ζ β i y) (hd_le1 : M.betaHopMarginalDist ζ β i y ≤ 1)
    (hHd : 2 ≤ H * M.betaHopMarginalDist ζ β i y)
    (hα_bds : ∀ j, 0 ≤ betaHopTDStepSizeSeq K₂ H T j ∧ betaHopTDStepSizeSeq K₂ H T j ≤ 1)
    (G_fn : ℕ → (ℕ → JointState S × JointAction A) →
      (JointState S × JointAction A) × (JointState S × JointAction A) → ℝ)
    (hG_meas : ∀ k ∈ Finset.Icc a_lo u, ∀ p,
      StronglyMeasurable[Filtration.piLE (k - 1 - m)] (fun x ↦ G_fn k x p))
    (hG_bdd : ∀ k ∈ Finset.Icc a_lo u, ∀ x p,
      |G_fn k x p| ≤ tdStepWeight (betaHopTDStepSizeSeq K₂ H T)
        (M.betaHopMarginalDist ζ β i y) k u * C_bd)
    (hG_stat : ∀ k ∈ Finset.Icc a_lo u, ∀ x,
      stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ) (G_fn k x) = 0)
    (hE_bd : 3 * Real.log (A₀ * (T : ℝ)) ≤
      η ^ 2 / (8 * ((m : ℝ) + 1) * ((H ^ 2 / (u : ℝ)) * C_bd ^ 2))) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
      {x | η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * C_bd) ≤
        |∑ k ∈ Finset.Icc a_lo u, G_fn k x (x (k - 1), x k)|} ≤ P := by
  set α := betaHopTDStepSizeSeq K₂ H T; set d := M.betaHopMarginalDist ζ β i y
  have hw_nn : ∀ k, 0 ≤ tdStepWeight α d k u := fun k ↦ tdStepWeight_nonneg
    (hα_bds (k - 1)).1 fun j _ ↦ (mul_le_of_le_one_left hd_pos.le (hα_bds j).2).trans hd_le1
  have hV_le : ∑ k ∈ Finset.Icc a_lo u, (tdStepWeight α d k u * C_bd) ^ 2 ≤
      (H ^ 2 / (u : ℝ)) * C_bd ^ 2 := by
    simp_rw [mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ ↦ sq_nonneg _).trans
      (sum_tdStepWeight_stepSize_sq_le hd_pos hd_le1 hHd ht₀_ge le_rfl)) (sq_nonneg _)
  have hB_sum : ∑ k ∈ Finset.Icc a_lo u, tdStepWeight α d k u * C_bd ≤ (1 / ξ) * C_bd := by
    rw [← Finset.sum_mul]
    have hsum_inv : ∑ k ∈ Finset.Icc a_lo u, tdStepWeight α d k u ≤ 1 / d := by
      have h1 := sum_tdStepWeight_le_inv (α := α) hd_pos (by omega : a_lo - 1 ≤ u)
        fun j _ ↦ (mul_le_of_le_one_left hd_pos.le (hα_bds j).2).trans hd_le1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ a_lo)] at h1
    exact mul_le_mul_of_nonneg_right
      (hsum_inv.trans (one_div_le_one_div_of_le hξ (hξ_le i y))) hC_nn
  have hsub : {x | η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ((1 / ξ) * C_bd) ≤
      |∑ k ∈ Finset.Icc a_lo u, G_fn k x (x (k - 1), x k)|} ⊆
    {x | η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) *
      ∑ k ∈ Finset.Icc a_lo u, tdStepWeight α d k u * C_bd ≤
    |∑ k ∈ Finset.Icc a_lo u, G_fn k x (x (k - 1), x k)|} := fun x hx ↦
    (add_le_add_right (mul_le_mul_of_nonneg_left hB_sum
      (by positivity : 0 ≤ 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)))) _).trans hx
  have haz := M.stateAction_azuma_Icc_ge_le_of_bound hMC hζ hmix ν m a_lo u hma G_fn
    (fun k ↦ tdStepWeight α d k u * C_bd) (fun k ↦ mul_nonneg (hw_nn k) hC_nn)
    hG_meas hG_bdd hG_stat hV_le hη
  exact (measureReal_mono hsub).trans (haz.trans ((mul_le_mul_of_nonneg_left
    (exp_neg_le_inv_cube_of_log_le hAT_pos hE_bd)
    (by positivity : 0 ≤ 2 * ((m : ℝ) + 1))).trans_eq hP_eq.symm))

end ParametersAndBounds

end Papers.arxiv_2211_17116
