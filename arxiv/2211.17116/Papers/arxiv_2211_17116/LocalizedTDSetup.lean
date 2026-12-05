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

public import Papers.arxiv_2211_17116.MarkovChainAzuma
public import Papers.arxiv_2211_17116.PerformanceDiff

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Beta-Hop Localized TD(0) Setup, Projected Bellman Fixed Point, and Truncation Bias

Formalizes $\beta$-hop projections and liftings, effective rewards and the shifted $Q$-function
Bellman equation, the repaired $\beta$-hop Localized TD(0) iteration (`alg:beta-hop-TD-0`) with
deterministic bounds and path-filtration measurability, the projected Markov kernel and fixed
point `projFixedU`/`projFixedQ`, zero stationary pair expectations for `tdNoiseFn` and
`occDiffFn`, and the $\nu' / ((1 - \gamma)(\beta + 1)^\mu)$ truncation bias bound supporting
`thm:beta-hop-policy-evaluation`, under standard Lean axioms.

## Source correspondence & errata

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`), Section 4.2:
*  writes $\hat{r}_i(t)$ in the update for
  $z_{\mathcal{N}_i^\beta}(t-1)$; Bellman alignment uses $\hat{r}_i(t - 1)$
  (`betaHopTDValueIter`).
*  omits $n$ in the entropy bound and leaves
  $\kappa \le \beta$ implicit; `tdEffRewardBound` includes `(Fintype.card V : ℝ)` and
  `localQShifted_bellman` / `abs_localQFn_sub_projFixedQ_le` explicitly assume
  `IsKappaHopPolicy G β ζ`.
-/

@[expose] public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory

section LocalProjectionAndReward

/-- Projection of a global state-action pair `(s, a)` onto $\mathcal{N}_i^\beta$. -/
def betaHopProj {V : Type*} (G : SimpleGraph V) (S A : V → Type*) (β : ℕ) (i : V)
    (z : JointState S × JointAction A) : BetaHopState G S β i × BetaHopAction G A β i :=
  (fun j ↦ z.1 j.1, fun j ↦ z.2 j.1)

lemma betaHopProj_def {V : Type*} (G : SimpleGraph V) (S A : V → Type*) (β : ℕ) (i : V)
    (z : JointState S × JointAction A) : betaHopProj G S A β i z =
      (fun j : {j : V // j ∈ hopNhd G β i} ↦ z.1 j.1,
        fun j : {j : V // j ∈ hopNhd G β i} ↦ z.2 j.1) := rfl

@[simp, grind =]
lemma betaHopProj_apply {V : Type*} (G : SimpleGraph V) (S A : V → Type*) (β : ℕ) (i : V)
    (s : JointState S) (a : JointAction A) : betaHopProj G S A β i (s, a) =
      (fun j : {j : V // j ∈ hopNhd G β i} ↦ s j.1,
        fun j : {j : V // j ∈ hopNhd G β i} ↦ a j.1) := rfl

/-- Any $\kappa$-hop localized policy is $\beta$-hop localized for $\kappa \le \beta$. -/
lemma IsKappaHopPolicy.mono {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    {κ β : ℕ} {ζ : Policy V S A} (hκβ : κ ≤ β) (hζ : IsKappaHopPolicy G κ ζ) :
    IsKappaHopPolicy G β ζ :=
  fun i s s' h ↦ hζ i s s' fun j hj ↦ h j (hopNhd_mono G hκβ i hj)

/-- Canonical lifting of a local state via `Classical.arbitrary` outside $\mathcal{N}_i^\beta$. -/
noncomputable def betaHopLiftState {V : Type*} (G : SimpleGraph V) (S : V → Type*)
    [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (s_loc : BetaHopState G S β i) : JointState S :=
  fun j ↦ @dite _ (j ∈ hopNhd G β i) (Classical.propDecidable _)
    (fun hj ↦ s_loc ⟨j, hj⟩) (fun _ ↦ Classical.arbitrary (S j))

lemma betaHopLiftState_def {V : Type*} (G : SimpleGraph V) (S : V → Type*)
    [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (s_loc : BetaHopState G S β i) :
    betaHopLiftState G S β i s_loc = fun j ↦ @dite _ (j ∈ hopNhd G β i)
      (Classical.propDecidable _) (fun hj ↦ s_loc ⟨j, hj⟩) (fun _ ↦ Classical.arbitrary (S j)) :=
  rfl

@[simp, grind =]
lemma betaHopLiftState_of_mem {V : Type*} (G : SimpleGraph V) (S : V → Type*)
    [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (s_loc : BetaHopState G S β i) {j : V}
    (hj : j ∈ hopNhd G β i) : betaHopLiftState G S β i s_loc j = s_loc ⟨j, hj⟩ := by
  rw [betaHopLiftState_def]; exact dite_eq_left hj

/-- $\beta$-hop localized agent policy evaluated via canonical state lifting. -/
noncomputable def betaHopLocPolicy {V : Type*} (G : SimpleGraph V) {S A : V → Type*}
    [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (ζ : Policy V S A)
    (s_loc : BetaHopState G S β i) : PMF (A i) :=
  ζ i (betaHopLiftState G S β i s_loc)

lemma betaHopLocPolicy_def {V : Type*} (G : SimpleGraph V) {S A : V → Type*}
    [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (ζ : Policy V S A) (s_loc : BetaHopState G S β i) :
    betaHopLocPolicy G β i ζ s_loc = ζ i (betaHopLiftState G S β i s_loc) := rfl

lemma betaHopLocPolicy_eq_of_isKappaHopPolicy {V : Type*} {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] {β : ℕ} (i : V) {ζ : Policy V S A}
    (hζ : IsKappaHopPolicy G β ζ) (s : JointState S) :
    betaHopLocPolicy G β i ζ (fun j ↦ s j.1) = ζ i s :=
  hζ i _ s fun _ hj ↦ betaHopLiftState_of_mem G S β i (fun j ↦ s j.1) hj

end LocalProjectionAndReward

namespace NetworkMDP

section EffectiveRewardAndShiftedQ
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)

/-- Effective stage reward $\hat{r}_i(z_{\mathcal{N}_i^\beta}) = r_i(s_i, a_i) +
n \tau \mathcal{H}(\zeta_i(\cdot \mid s_{\mathcal{N}_i^\beta}))$. -/
noncomputable def tdEffReward [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (τ : ℝ)
    (ζ : Policy V S A) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  M.reward i (z_loc.1 ⟨i, self_mem_hopNhd G β i⟩) (z_loc.2 ⟨i, self_mem_hopNhd G β i⟩) +
    (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1)

lemma tdEffReward_def [∀ k, Nonempty (S k)] (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : M.tdEffReward β i τ ζ z_loc =
      M.reward i (z_loc.1 ⟨i, self_mem_hopNhd G β i⟩) (z_loc.2 ⟨i, self_mem_hopNhd G β i⟩) +
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1) := rfl

/-- Uniform upper bound $\bar{r} + n \tau \log \mathcal{A}_{\max}$ on `tdEffReward`. -/
noncomputable def tdEffRewardBound [Nonempty V] (τ : ℝ) : ℝ :=
  M.rBar + (Fintype.card V : ℝ) * τ * Real.log (actionMax A)

lemma tdEffRewardBound_def [Nonempty V] (τ : ℝ) :
    M.tdEffRewardBound τ = M.rBar + (Fintype.card V : ℝ) * τ * Real.log (actionMax A) := rfl

lemma tdEffReward_nonneg [∀ k, Nonempty (S k)] {β : ℕ} {i : V} {τ : ℝ} (hτ : 0 ≤ τ)
    (ζ : Policy V S A) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    0 ≤ M.tdEffReward β i τ ζ z_loc :=
  add_nonneg (M.reward_nonneg _ _ _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ) (pmfShannonEntropyReal_nonneg _))

lemma tdEffReward_le [Nonempty V] [∀ k, Nonempty (S k)] {β : ℕ} {i : V} {τ : ℝ}
    (hτ : 0 ≤ τ) (ζ : Policy V S A) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.tdEffReward β i τ ζ z_loc ≤ M.tdEffRewardBound τ := by
  rw [M.tdEffReward_def, M.tdEffRewardBound_def]
  have hcard : (0 : ℝ) < Fintype.card (A i) := by
    have _ : Nonempty (A i) := (betaHopLocPolicy G β i ζ z_loc.1).support_nonempty.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact add_le_add (M.reward_le _ _ _) (mul_le_mul_of_nonneg_left
    ((pmfShannonEntropyReal_le_log_card _).trans
      (Real.log_le_log hcard (by exact_mod_cast card_le_actionMax A i)))
    (mul_nonneg (Nat.cast_nonneg _) hτ))

lemma tdEffRewardBound_nonneg [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ M.tdEffRewardBound τ :=
  add_nonneg M.rBar_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hτ)
    (Real.log_nonneg (Nat.one_le_cast.mpr (actionMax_pos A))))

/-- Entropy-shifted local $Q$-function $U_i^\zeta(s, a) = Q_i^\zeta(s, a) +
n \tau \mathcal{H}(\zeta_i(\cdot \mid s))$. -/
noncomputable def localQShifted [DecidableEq V] [∀ k, Fintype (S k)] (i : V) (τ : ℝ)
    (ζ : Policy V S A) (z : JointState S × JointAction A) : ℝ :=
  M.localQFn i τ ζ z.1 z.2 + (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i z.1)

lemma localQShifted_def [DecidableEq V] [∀ k, Fintype (S k)] (i : V) (τ : ℝ) (ζ : Policy V S A)
    (z : JointState S × JointAction A) : M.localQShifted i τ ζ z =
      M.localQFn i τ ζ z.1 z.2 + (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (ζ i z.1) := rfl

/-- State-action Bellman equation for `localQShifted` under any $\beta$-hop localized policy. -/
theorem localQShifted_bellman [DecidableEq V] [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    (β : ℕ) (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsKappaHopPolicy G β ζ)
    (z : JointState S × JointAction A) : M.localQShifted i τ ζ z =
      M.tdEffReward β i τ ζ (betaHopProj G S A β i z) +
        M.γ * ∑ z' : JointState S × JointAction A,
          M.stateActionTransMat ζ z z' * M.localQShifted i τ ζ z' := by
  have hsum : ∑ z' : JointState S × JointAction A,
        M.stateActionTransMat ζ z z' * M.localQShifted i τ ζ z' =
      ∑ s' : JointState S, (M.globalTrans z.1 z.2 s').toReal * M.localValueFn i τ ζ s' := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp_rw [M.stateActionTransMat_apply, M.localQShifted_def, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      ← mul_assoc]
    exact (M.localValueFn_eq_expect_localQFn i τ ζ s').symm
  rw [hsum, M.tdEffReward_def, M.localQShifted_def, M.localQFn_def, betaHopProj_def,
    betaHopLocPolicy_eq_of_isKappaHopPolicy i hζ z.1]
  dsimp only; ring

end EffectiveRewardAndShiftedQ

section RepairedBetaHopTD
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)

/-- Single asynchronous TD(0) update step for `U` along `(z0, z1)` with step size `α`. -/
noncomputable def betaHopTDStep (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℝ)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i)
    (U : (BetaHopState G S β i × BetaHopAction G A β i) → ℝ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  @ite _ (z_loc = z0) (Classical.propDecidable _)
    ((1 - α) * U z0 + α * (M.tdEffReward β i τ ζ z0 + M.γ * U z1)) (U z_loc)

lemma betaHopTDStep_def (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℝ)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i)
    (U : (BetaHopState G S β i × BetaHopAction G A β i) → ℝ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.betaHopTDStep β i τ ζ α z0 z1 U z_loc = @ite _ (z_loc = z0) (Classical.propDecidable _)
      ((1 - α) * U z0 + α * (M.tdEffReward β i τ ζ z0 + M.γ * U z1)) (U z_loc) := rfl

/-- Sequence of entropy-shifted TD(0) iterates `U^t` along global trajectory `x`
(repaired to evaluate `tdEffReward` at `x t` alongside `U^t` at `(x t, x (t + 1))`). -/
noncomputable def betaHopTDValueIter (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) :
    ℕ → (BetaHopState G S β i × BetaHopAction G A β i) → ℝ
  | 0 => 0
  | t + 1 => M.betaHopTDStep β i τ ζ (α t) (betaHopProj G S A β i (x t))
      (betaHopProj G S A β i (x (t + 1))) (betaHopTDValueIter β i τ ζ α x t)

@[simp, grind =]
lemma betaHopTDValueIter_zero (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) : M.betaHopTDValueIter β i τ ζ α x 0 = 0 := rfl

lemma betaHopTDValueIter_succ (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) (t : ℕ) :
    M.betaHopTDValueIter β i τ ζ α x (t + 1) = M.betaHopTDStep β i τ ζ (α t)
      (betaHopProj G S A β i (x t)) (betaHopProj G S A β i (x (t + 1)))
      (M.betaHopTDValueIter β i τ ζ α x t) := rfl

/-- Repaired $\beta$-hop Localized TD(0) output after `T` steps, subtracting the entropy shift. -/
noncomputable def betaHopTD (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) (T : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  M.betaHopTDValueIter β i τ ζ α x T z_loc -
    (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1)

lemma betaHopTD_def (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) (T : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : M.betaHopTD β i τ ζ α x T z_loc =
      M.betaHopTDValueIter β i τ ζ α x T z_loc - (Fintype.card V : ℝ) * τ *
        pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1) := rfl

lemma betaHopTDValueIter_nonneg {β : ℕ} {i : V} {τ : ℝ} (hτ : 0 ≤ τ) (ζ : Policy V S A)
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (x : ℕ → JointState S × JointAction A)
    (t : ℕ) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    0 ≤ M.betaHopTDValueIter β i τ ζ α x t z_loc := by
  classical
  induction t generalizing z_loc with
  | zero => simp
  | succ t ih =>
    rw [M.betaHopTDValueIter_succ, M.betaHopTDStep_def]; split_ifs
    · obtain ⟨hα0, hα1⟩ := hα t
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (ih _))
        (mul_nonneg hα0 (add_nonneg (M.tdEffReward_nonneg hτ ζ _) (mul_nonneg M.γ_nonneg (ih _))))
    · exact ih z_loc

lemma betaHopTDValueIter_le [Nonempty V] [∀ k, Nonempty (A k)] {β : ℕ} {i : V} {τ : ℝ}
    (hτ : 0 ≤ τ) (ζ : Policy V S A) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (x : ℕ → JointState S × JointAction A) (t : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.betaHopTDValueIter β i τ ζ α x t z_loc ≤ M.tdEffRewardBound τ / (1 - M.γ) := by
  classical
  set B : ℝ := M.tdEffRewardBound τ / (1 - M.γ)
  have h1mg : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hB_nn : 0 ≤ B := div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg.le
  induction t generalizing z_loc with
  | zero => simp [hB_nn]
  | succ t ih =>
    rw [M.betaHopTDValueIter_succ, M.betaHopTDStep_def]; split_ifs
    · have hbell : M.tdEffReward β i τ ζ (betaHopProj G S A β i (x t)) + M.γ *
          M.betaHopTDValueIter β i τ ζ α x t (betaHopProj G S A β i (x (t + 1))) ≤ B :=
        (add_le_add (M.tdEffReward_le hτ ζ _)
          (mul_le_mul_of_nonneg_left (ih _) M.γ_nonneg)).trans_eq
          (by dsimp only [B]; field_simp [h1mg.ne']; ring)
      obtain ⟨hα0, hα1⟩ := hα t
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left hbell hα0)).trans_eq (by ring)
    · exact ih z_loc

/-- Strong measurability of `x ↦ M.betaHopTDValueIter β i τ ζ α x t z_loc` w.r.t.
`Filtration.piLE t`. -/
theorem stronglyMeasurable_piLE_betaHopTDValueIter [∀ k, Finite (S k)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ) (t : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ JointState S × JointAction A) t]
      (fun x ↦ M.betaHopTDValueIter β i τ ζ α x t z_loc) := by
  classical
  let _ := Fintype.ofFinite (JointState S); let _ := Fintype.ofFinite (JointAction A)
  let Z := JointState S × JointAction A; let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Z)
  induction t generalizing z_loc with
  | zero => simp_rw [M.betaHopTDValueIter_zero]; exact stronglyMeasurable_const
  | succ t ih =>
    have hstep : (fun x : ℕ → Z ↦ M.betaHopTDValueIter β i τ ζ α x (t + 1) z_loc) =
        ∑ p : Z × Z, fun x : ℕ → Z ↦ ({x : ℕ → Z | x t = p.1 ∧ x (t + 1) = p.2}).indicator
          (fun x ↦ M.betaHopTDStep β i τ ζ (α t) (betaHopProj G S A β i p.1)
            (betaHopProj G S A β i p.2) (M.betaHopTDValueIter β i τ ζ α x t) z_loc) x := by
      ext x; rw [Finset.sum_apply, Finset.sum_eq_single (x t, x (t + 1))]
      · simp [M.betaHopTDValueIter_succ]
      · intro p _ hp
        have hnot : x ∉ {y : ℕ → Z | y t = p.1 ∧ y (t + 1) = p.2} :=
          fun h ↦ hp (Prod.ext h.1.symm h.2.symm)
        rw [Set.indicator_of_notMem hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hstep]
    refine Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦ StronglyMeasurable.indicator ?_ ?_
    · simp only [M.betaHopTDStep_def]
      by_cases hz : z_loc = betaHopProj G S A β i p.1 <;> simp only [hz, ↓reduceIte]
      · exact (stronglyMeasurable_const.mul ((ih _).mono (ℱ.mono (Nat.le_succ t)))).add
          (stronglyMeasurable_const.mul (stronglyMeasurable_const.add
            (stronglyMeasurable_const.mul ((ih _).mono (ℱ.mono (Nat.le_succ t))))))
      · exact (ih z_loc).mono (ℱ.mono (Nat.le_succ t))
    · have hm_t : Measurable[ℱ (t + 1)] (fun x : ℕ → Z ↦ x t) :=
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Z) t).mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hm_s : Measurable[ℱ (t + 1)] (fun x : ℕ → Z ↦ x (t + 1)) :=
        Filtration.adapted_piLE (X := fun _ : ℕ ↦ Z) (t + 1)
      rw [show {x : ℕ → Z | x t = p.1 ∧ x (t + 1) = p.2} =
          (fun x : ℕ → Z ↦ x t) ⁻¹' {p.1} ∩ (fun x : ℕ → Z ↦ x (t + 1)) ⁻¹' {p.2} by
        ext x; simp]
      exact (hm_t (measurableSet_singleton p.1)).inter (hm_s (measurableSet_singleton p.2))

end RepairedBetaHopTD

section ProjectedBellmanAndTruncationBias
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [DecidableEq (JointState S)]
  (M : NetworkMDP V G S A)

private lemma abs_sum_mul_le {ι : Type*} (s : Finset ι) {W f : ι → ℝ} {B : ℝ}
    (hW : ∀ x ∈ s, 0 ≤ W x) (hf : ∀ x ∈ s, |f x| ≤ B) :
    |∑ x ∈ s, W x * f x| ≤ (∑ x ∈ s, W x) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg (hW x hx)]
    exact mul_le_mul_of_nonneg_left (hf x hx) (hW x hx)).trans_eq (Finset.sum_mul ..).symm

private lemma betaHopMarginalDist_eq_sum_filter (ζ : Policy V S A) (β : ℕ) (i : V)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.betaHopMarginalDist ζ β i z_loc = by
      classical
      exact ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z_loc),
        M.stateActionStationary ζ z := by
  classical
  rw [M.betaHopMarginalDist_def]
  exact Finset.sum_congr (by ext z; simp [betaHopProj_def, Prod.ext_iff]) fun _ _ ↦ rfl

private lemma betaHopMarginalDist_eq_sum_ite (ζ : Policy V S A) (β : ℕ) (i : V)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i)
    [DecidablePred (fun z : JointState S × JointAction A ↦ betaHopProj G S A β i z = z_loc)] :
    M.betaHopMarginalDist ζ β i z_loc = ∑ z : JointState S × JointAction A,
      if betaHopProj G S A β i z = z_loc then M.stateActionStationary ζ z else 0 := by
  classical
  rw [M.betaHopMarginalDist_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : betaHopProj G S A β i z = z_loc <;> simp [hz]

lemma betaHopMarginalDist_pos [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    0 < M.betaHopMarginalDist ζ β i z_loc :=
  (M.xiMix_pos hMC hσ β).trans_le (M.xiMix_le_betaHopMarginalDist hζ β i z_loc)

/-- Projected Markov transition matrix on $\beta$-hop local state-action pairs. -/
noncomputable def projTransMat (β : ℕ) (i : V) (ζ : Policy V S A) :
    Matrix (BetaHopState G S β i × BetaHopAction G A β i)
      (BetaHopState G S β i × BetaHopAction G A β i) ℝ := by
  classical
  exact Matrix.of fun z0 z1 ↦
    ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z0),
      (M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0) *
        ∑ z' ∈ Finset.univ.filter (fun z' ↦ betaHopProj G S A β i z' = z1),
          M.stateActionTransMat ζ z z'

lemma projTransMat_def (β : ℕ) (i : V) (ζ : Policy V S A) : M.projTransMat β i ζ = by
    classical
    exact Matrix.of fun z0 z1 ↦
      ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z0),
        (M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0) *
          ∑ z' ∈ Finset.univ.filter (fun z' ↦ betaHopProj G S A β i z' = z1),
            M.stateActionTransMat ζ z z' := rfl

@[simp, grind =]
lemma projTransMat_apply (β : ℕ) (i : V) (ζ : Policy V S A)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i) : M.projTransMat β i ζ z0 z1 = by
    classical
    exact ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z0),
      (M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0) *
        ∑ z' ∈ Finset.univ.filter (fun z' ↦ betaHopProj G S A β i z' = z1),
          M.stateActionTransMat ζ z z' := rfl

theorem isStochasticMatrix_projTransMat [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V)
    [DecidablePred (· ∈ hopNhd G β i)] {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) :
    IsStochasticMatrix (M.projTransMat β i ζ) := by
  classical
  have hst := M.isStochasticMatrix_stateActionTransMat ζ
  refine ⟨fun z0 z1 ↦ ?_, fun z0 ↦ ?_⟩
  · rw [M.projTransMat_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (div_nonneg (M.stateActionStationary_nonneg ζ z) (M.betaHopMarginalDist_nonneg ζ β i z0))
      (Finset.sum_nonneg fun z' _ ↦ hst.nonneg z z')
  · simp_rw [M.projTransMat_apply, Finset.sum_filter]; rw [Finset.sum_comm]
    trans ∑ z : JointState S × JointAction A,
        (if betaHopProj G S A β i z = z0 then M.stateActionStationary ζ z else 0) /
          M.betaHopMarginalDist ζ β i z0
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : betaHopProj G S A β i z = z0
      · simp only [hz, ↓reduceIte, ← Finset.mul_sum]; rw [Finset.sum_comm]
        trans M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0 * 1
        · congr 1
          refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (hst.row_sum z)
          rw [Finset.sum_eq_single (betaHopProj G S A β i y)]
          · split_ifs with h <;> first | rfl | exact absurd rfl h
          · intro b _ hb; split_ifs with h <;> first | rfl | exact absurd h hb.symm
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · exact mul_one _
      · simp [hz]
    · rw [← Finset.sum_div, ← M.betaHopMarginalDist_eq_sum_ite ζ β i z0]
      exact div_self (M.betaHopMarginalDist_pos hMC hσ β i hζ z0).ne'

/-- Row-wise `PMF` kernel corresponding to `M.projTransMat β i ζ`. -/
noncomputable def projTransRowPMF [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) :
    PMF (BetaHopState G S β i × BetaHopAction G A β i) := by
  classical
  have hst := M.isStochasticMatrix_projTransMat hMC hσ β i hζ
  exact IsProbDist.toPMF (p := fun z1 ↦ M.projTransMat β i ζ z0 z1) ⟨hst.nonneg z0, hst.row_sum z0⟩

@[simp, grind =]
lemma toReal_projTransRowPMF_apply [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i) :
    (M.projTransRowPMF hMC hσ β i hζ z0 z1).toReal = M.projTransMat β i ζ z0 z1 := by
  classical
  have hst := M.isStochasticMatrix_projTransMat hMC hσ β i hζ
  have h1 : M.projTransRowPMF hMC hσ β i hζ z0 z1 =
      ENNReal.ofReal (M.projTransMat β i ζ z0 z1) :=
    IsProbDist.toPMF_apply (p := fun z1 ↦ M.projTransMat β i ζ z0 z1)
      ⟨hst.nonneg z0, hst.row_sum z0⟩ z1
  rw [h1, ENNReal.toReal_ofReal (hst.nonneg z0 z1)]

/-- Unique Banach fixed point $\bar{U}_i^\zeta$ of the projected Bellman operator. -/
noncomputable def projFixedU [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) :
    (BetaHopState G S β i × BetaHopAction G A β i) → ℝ := by
  classical
  exact policyValue (unitStepP (M.projTransRowPMF hMC hσ β i hζ))
    (unitStepR (M.tdEffReward β i τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ())

lemma projFixedU_def [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) : M.projFixedU hMC hσ β i τ hζ = by
    classical
    exact policyValue (unitStepP (M.projTransRowPMF hMC hσ β i hζ))
      (unitStepR (M.tdEffReward β i τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) := rfl

/-- Projected local $Q$-function fixed point $\bar{Q}_i^\zeta$. -/
noncomputable def projFixedQ [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  M.projFixedU hMC hσ β i τ hζ z_loc -
    (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1)

lemma projFixedQ_def [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.projFixedQ hMC hσ β i τ hζ z_loc = M.projFixedU hMC hσ β i τ hζ z_loc -
      (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1) := rfl

private lemma projFixedU_bellman [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    [DecidablePred (· ∈ hopNhd G β i)] {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) :
    M.projFixedU hMC hσ β i τ hζ z0 = M.tdEffReward β i τ ζ z0 + M.γ *
      ∑ z1 : BetaHopState G S β i × BetaHopAction G A β i,
        M.projTransMat β i ζ z0 z1 * M.projFixedU hMC hσ β i τ hζ z1 := by
  have h := congr_fun (policyBellmanOp_policyValue (unitStepP (M.projTransRowPMF hMC hσ β i hζ))
    (unitStepR (M.tdEffReward β i τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ())) z0
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def] at h
  have hU : M.projFixedU hMC hσ β i τ hζ = policyValue
      (unitStepP (M.projTransRowPMF hMC hσ β i hζ)) (unitStepR (M.tdEffReward β i τ ζ))
      M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) := by rw [M.projFixedU_def]; convert rfl
  rw [← hU] at h; rw [← h]; congr 2
  exact Finset.sum_congr rfl fun z1 _ ↦ by rw [M.toReal_projTransRowPMF_apply]

private lemma sum_projTransMat_mul_eq (ζ : Policy V S A) (β : ℕ) (i : V)
    [DecidablePred (· ∈ hopNhd G β i)] (f : BetaHopState G S β i × BetaHopAction G A β i → ℝ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) :
    (∑ z1 : BetaHopState G S β i × BetaHopAction G A β i, M.projTransMat β i ζ z0 z1 * f z1) =
      by
        classical
        exact ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z0),
          (M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0) *
            ∑ z' : JointState S × JointAction A,
              M.stateActionTransMat ζ z z' * f (betaHopProj G S A β i z') := by
  classical
  simp_rw [M.projTransMat_apply, Finset.sum_filter, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : betaHopProj G S A β i z = z0
  · simp only [hz, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.sum_eq_single (betaHopProj G S A β i z')]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd h hb.symm
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp [hz]

/-- Expanded Bellman fixed-point equation for `projFixedU` over global state-action pairs. -/
theorem projFixedU_eq [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) : M.projFixedU hMC hσ β i τ hζ z0 = by
    classical
    exact M.tdEffReward β i τ ζ z0 + M.γ *
      ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z0),
        (M.stateActionStationary ζ z / M.betaHopMarginalDist ζ β i z0) *
          ∑ z' : JointState S × JointAction A,
            M.stateActionTransMat ζ z z' *
              M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i z') := by
  classical
  rw [M.projFixedU_bellman hMC hσ β i τ hζ z0,
    M.sum_projTransMat_mul_eq ζ β i (M.projFixedU hMC hσ β i τ hζ) z0]

lemma projFixedU_nonneg [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) {τ : ℝ}
    (hτ : 0 ≤ τ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) :
    0 ≤ M.projFixedU hMC hσ β i τ hζ z0 := by
  classical
  rw [M.projFixedU_def, policyValue_unit_eq_tsum]
  exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t) (Finset.sum_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (M.tdEffReward_nonneg hτ ζ y))

lemma projFixedU_le [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) {τ : ℝ}
    (hτ : 0 ≤ τ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z0 : BetaHopState G S β i × BetaHopAction G A β i) :
    M.projFixedU hMC hσ β i τ hζ z0 ≤ M.tdEffRewardBound τ / (1 - M.γ) := by
  classical
  rw [M.projFixedU_def, policyValue_unit_eq_tsum]
  set K := M.projTransRowPMF hMC hσ β i hζ; set B := M.tdEffRewardBound τ
  have hnn : ∀ t : ℕ, 0 ≤ M.γ ^ t * ∑ y, (pmfStepPow K t z0 y).toReal *
      M.tdEffReward β i τ ζ y := fun t ↦ mul_nonneg (pow_nonneg M.γ_nonneg t)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.tdEffReward_nonneg hτ ζ y))
  have hle : ∀ t : ℕ, M.γ ^ t * ∑ y, (pmfStepPow K t z0 y).toReal *
      M.tdEffReward β i τ ζ y ≤ M.γ ^ t * B := fun t ↦ mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (M.tdEffReward_le hτ ζ y)
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))
    (pow_nonneg M.γ_nonneg t)
  have hs : Summable (fun t : ℕ ↦ M.γ ^ t * B) :=
    (summable_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right B
  exact ((Summable.of_nonneg_of_le hnn hle hs).tsum_le_tsum hle hs).trans_eq <| by
    rw [tsum_mul_right, tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one, inv_mul_eq_div]

/-- Projected TD noise functional for `z_loc` evaluated on transition `(z, z')`. -/
noncomputable def tdNoiseFn [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) : ℝ :=
  @ite _ (betaHopProj G S A β i p.1 = z_loc) (Classical.propDecidable _)
    (M.tdEffReward β i τ ζ z_loc + M.γ * M.projFixedU hMC hσ β i τ hζ
      (betaHopProj G S A β i p.2) - M.projFixedU hMC hσ β i τ hζ z_loc) 0

lemma tdNoiseFn_def [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) :
    M.tdNoiseFn hMC hσ β i τ hζ z_loc p = @ite _ (betaHopProj G S A β i p.1 = z_loc)
      (Classical.propDecidable _) (M.tdEffReward β i τ ζ z_loc + M.γ *
        M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i p.2) -
        M.projFixedU hMC hσ β i τ hζ z_loc) 0 := rfl

/-- Zero stationary pair expectation of `tdNoiseFn`. -/
theorem stationaryPairExpect_tdNoise_eq_zero [Nonempty V] [∀ k, Nonempty (S k)]
    [∀ k, Nonempty (A k)] (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ)
    (i : V) (τ : ℝ) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ)
      (M.tdNoiseFn hMC hσ β i τ hζ z_loc) = 0 := by
  classical
  have hd_pos := M.betaHopMarginalDist_pos hMC hσ β i hζ z_loc
  have hst := M.isStochasticMatrix_stateActionTransMat ζ
  have heq := congrArg (M.betaHopMarginalDist ζ β i z_loc * ·)
    (M.projFixedU_eq hMC hσ β i τ hζ z_loc)
  have hmul_eq : M.betaHopMarginalDist ζ β i z_loc * M.projFixedU hMC hσ β i τ hζ z_loc =
      M.betaHopMarginalDist ζ β i z_loc * M.tdEffReward β i τ ζ z_loc + M.γ *
        ∑ z ∈ Finset.univ.filter (fun z ↦ betaHopProj G S A β i z = z_loc),
          M.stateActionStationary ζ z * ∑ z', M.stateActionTransMat ζ z z' *
            M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i z') := by
    rw [mul_add, mul_left_comm _ M.γ, Finset.mul_sum] at heq
    exact heq.trans (congrArg (_ + M.γ * ·) (Finset.sum_congr rfl fun z _ ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ hd_pos.ne']))
  rw [stationaryPairExpect_def]
  have hterm : ∀ z : JointState S × JointAction A, (∑ z' : JointState S × JointAction A,
        M.stateActionStationary ζ z * M.stateActionTransMat ζ z z' *
          M.tdNoiseFn hMC hσ β i τ hζ z_loc (z, z')) =
      if betaHopProj G S A β i z = z_loc then M.stateActionStationary ζ z *
          (M.tdEffReward β i τ ζ z_loc - M.projFixedU hMC hσ β i τ hζ z_loc) +
        M.γ * (M.stateActionStationary ζ z * ∑ z', M.stateActionTransMat ζ z z' *
          M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i z')) else 0 := fun z ↦ by
    simp only [M.tdNoiseFn_def]
    by_cases hz : betaHopProj G S A β i z = z_loc
    · simp only [hz, ↓reduceIte]
      have hsplit : ∀ z', M.stateActionStationary ζ z * M.stateActionTransMat ζ z z' *
          (M.tdEffReward β i τ ζ z_loc + M.γ * M.projFixedU hMC hσ β i τ hζ
            (betaHopProj G S A β i z') - M.projFixedU hMC hσ β i τ hζ z_loc) =
          M.stateActionStationary ζ z * (M.tdEffReward β i τ ζ z_loc -
            M.projFixedU hMC hσ β i τ hζ z_loc) * M.stateActionTransMat ζ z z' + M.γ *
            (M.stateActionStationary ζ z * (M.stateActionTransMat ζ z z' *
              M.projFixedU hMC hσ β i τ hζ (betaHopProj G S A β i z'))) := fun _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hst.row_sum z, mul_one]
    · simp [hz]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← M.betaHopMarginalDist_eq_sum_filter ζ β i z_loc]
  linarith

/-- Empirical-versus-stationary local occupancy difference functional for `z_loc`. -/
noncomputable def occDiffFn (β : ℕ) (i : V) (ζ : Policy V S A)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) : ℝ :=
  M.betaHopMarginalDist ζ β i z_loc -
    @ite _ (betaHopProj G S A β i p.1 = z_loc) (Classical.propDecidable _) 1 0

lemma occDiffFn_def (β : ℕ) (i : V) (ζ : Policy V S A)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i)
    (p : (JointState S × JointAction A) × (JointState S × JointAction A)) :
    M.occDiffFn β i ζ z_loc p = M.betaHopMarginalDist ζ β i z_loc -
      @ite _ (betaHopProj G S A β i p.1 = z_loc) (Classical.propDecidable _) 1 0 := rfl

/-- Zero stationary pair expectation of `occDiffFn`. -/
theorem stationaryPairExpect_occDiff_eq_zero [∀ k, Nonempty (S k)]
    [∀ k, Nonempty (A k)] (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (β : ℕ)
    (i : V) {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ)
      (M.occDiffFn β i ζ z_loc) = 0 := by
  classical
  have hprob := M.isProbDist_stateActionStationary hMC (inv_exp_card_mul_prod_card_pos A σ)
    (mem_piDelta_of_isPolicySigmaRegular hζ)
  have hst := M.isStochasticMatrix_stateActionTransMat ζ
  rw [stationaryPairExpect_def]
  have hrow : ∀ z : JointState S × JointAction A, (∑ z' : JointState S × JointAction A,
        M.stateActionStationary ζ z * M.stateActionTransMat ζ z z' *
          M.occDiffFn β i ζ z_loc (z, z')) =
      M.stateActionStationary ζ z * M.betaHopMarginalDist ζ β i z_loc -
        if betaHopProj G S A β i z = z_loc then M.stateActionStationary ζ z else 0 := fun z ↦ by
    have hrow_eq : (∑ z' : JointState S × JointAction A,
        M.stateActionStationary ζ z * M.stateActionTransMat ζ z z' *
          M.occDiffFn β i ζ z_loc (z, z')) = M.stateActionStationary ζ z *
        M.occDiffFn β i ζ z_loc (z, z) * ∑ z', M.stateActionTransMat ζ z z' := by
      symm; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z' _ ↦ by simp only [M.occDiffFn_def]; ring
    rw [hrow_eq, hst.row_sum z, mul_one, M.occDiffFn_def]
    by_cases hz : betaHopProj G S A β i z = z_loc
    · simp only [hz, ↓reduceIte, mul_sub, mul_one]
    · simp only [hz, ↓reduceIte, sub_zero]
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob.sum_eq_one, one_mul,
    ← M.betaHopMarginalDist_eq_sum_ite ζ β i z_loc, sub_self]

/-- Truncation-bias bound $|Q_i^\zeta(s, a) - \bar{Q}_i^\zeta(s_{\mathcal{N}_i^\beta},
a_{\mathcal{N}_i^\beta})| \le \frac{\nu'}{(1 - \gamma)(\beta + 1)^\mu}$. -/
theorem abs_localQFn_sub_projFixedQ_le [Nonempty V] [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)]
    (hMC : HasExplorativeBasePolicy M) {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) (i : V) (τ : ℝ)
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) (hζ_loc : IsKappaHopPolicy G β ζ)
    {ν' μ : ℝ} (hQ : IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a))
    (s : JointState S) (a : JointAction A) :
    |M.localQFn i τ ζ s a - M.projFixedQ hMC hσ β i τ hζ (betaHopProj G S A β i (s, a))| ≤
      ν' / ((1 - M.γ) * ((β : ℝ) + 1) ^ μ) := by
  classical
  let Zloc := BetaHopState G S β i × BetaHopAction G A β i
  let proj := betaHopProj G S A β i
  let fib : Zloc → Finset (JointState S × JointAction A) := fun z0 ↦
    Finset.univ.filter (fun w ↦ proj w = z0)
  let wgt : Zloc → JointState S × JointAction A → ℝ :=
    fun z0 w ↦ M.stateActionStationary ζ w / M.betaHopMarginalDist ζ β i z0
  let U_hat : Zloc → ℝ := fun z0 ↦ ∑ w ∈ fib z0, wgt z0 w * M.localQShifted i τ ζ w
  set ε : ℝ := ν' / ((β : ℝ) + 1) ^ μ
  have hw_nn : ∀ z0 w, 0 ≤ wgt z0 w := fun z0 w ↦
    div_nonneg (M.stateActionStationary_nonneg ζ w) (M.betaHopMarginalDist_nonneg ζ β i z0)
  have hw_sum : ∀ z0, ∑ w ∈ fib z0, wgt z0 w = 1 := fun z0 ↦ by
    rw [← Finset.sum_div, ← M.betaHopMarginalDist_eq_sum_filter ζ β i z0]
    exact div_self (M.betaHopMarginalDist_pos hMC hσ β i hζ z0).ne'
  have hshift_diff : ∀ z w : JointState S × JointAction A,
      proj z = proj w → |M.localQShifted i τ ζ z - M.localQShifted i τ ζ w| ≤ ε :=
    fun z w hzw ↦ by
      have hagree : ∀ k ∈ hopNhd G β i, z.1 k = w.1 k ∧ z.2 k = w.2 k := fun k hk ↦
        ⟨congr_fun (congrArg Prod.fst hzw) ⟨k, hk⟩, congr_fun (congrArg Prod.snd hzw) ⟨k, hk⟩⟩
      rw [show M.localQShifted i τ ζ z - M.localQShifted i τ ζ w =
          M.localQFn i τ ζ z.1 z.2 - M.localQFn i τ ζ w.1 w.2 by
        simp only [M.localQShifted_def, hζ_loc i z.1 w.1 fun k hk ↦ (hagree k hk).1]; ring]
      exact hQ.abs_sub_le_of_eqOn_hopNhd i β hagree
  have hstep2 : ∀ z : JointState S × JointAction A,
      |M.localQShifted i τ ζ z - U_hat (proj z)| ≤ ε := fun z ↦ by
    have hrepr : M.localQShifted i τ ζ z - U_hat (proj z) = ∑ w ∈ fib (proj z),
        wgt (proj z) w * (M.localQShifted i τ ζ z - M.localQShifted i τ ζ w) := by
      conv_lhs => rw [← one_mul (M.localQShifted i τ ζ z), ← hw_sum (proj z), Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by ring
    exact hrepr ▸ (abs_sum_mul_le (fib (proj z)) (fun w _ ↦ hw_nn _ w) fun w hw ↦
      hshift_diff z w (Finset.mem_filter.mp hw).2.symm).trans_eq (by rw [hw_sum (proj z), one_mul])
  have hstep3 : ∀ z0 : Zloc, |U_hat z0 - (M.tdEffReward β i τ ζ z0 +
        M.γ * ∑ z1 : Zloc, M.projTransMat β i ζ z0 z1 * U_hat z1)| ≤ M.γ * ε := fun z0 ↦ by
    have hU : U_hat z0 = M.tdEffReward β i τ ζ z0 + M.γ *
        ∑ w ∈ fib z0, wgt z0 w * ∑ z', M.stateActionTransMat ζ w z' * M.localQShifted i τ ζ z' := by
      have heq : U_hat z0 = ∑ w ∈ fib z0, wgt z0 w * (M.tdEffReward β i τ ζ z0 + M.γ *
          ∑ z', M.stateActionTransMat ζ w z' * M.localQShifted i τ ζ z') :=
        Finset.sum_congr rfl fun w hw ↦ by
          rw [M.localQShifted_bellman β i τ hζ_loc w,
            show betaHopProj G S A β i w = z0 from (Finset.mem_filter.mp hw).2]
      rw [heq]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ M.γ,
        ← Finset.mul_sum, hw_sum z0, one_mul]
    rw [hU, M.sum_projTransMat_mul_eq ζ β i U_hat z0]
    have hdiff : (M.tdEffReward β i τ ζ z0 + M.γ * ∑ w ∈ fib z0, wgt z0 w *
          ∑ z', M.stateActionTransMat ζ w z' * M.localQShifted i τ ζ z') -
        (M.tdEffReward β i τ ζ z0 + M.γ * ∑ w ∈ fib z0, wgt z0 w *
          ∑ z', M.stateActionTransMat ζ w z' * U_hat (proj z')) = M.γ * ∑ w ∈ fib z0, wgt z0 w *
          ∑ z', M.stateActionTransMat ζ w z' * (M.localQShifted i τ ζ z' - U_hat (proj z')) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun z' _ ↦ (mul_sub _ _ _).symm
    rw [hdiff, abs_mul, abs_of_nonneg M.γ_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
    have hst := M.isStochasticMatrix_stateActionTransMat ζ
    refine (abs_sum_mul_le (fib z0) (fun w _ ↦ hw_nn z0 w) fun w _ ↦ ?_).trans_eq
      (by rw [hw_sum z0, one_mul])
    exact (abs_sum_mul_le Finset.univ (fun z' _ ↦ hst.nonneg w z')
      (fun z' _ ↦ hstep2 z')).trans_eq (by rw [hst.row_sum w, one_mul])
  have _ : Nonempty Zloc := ⟨proj (s, a)⟩
  set M_diff : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun z0 : Zloc ↦ |U_hat z0 - M.projFixedU hMC hσ β i τ hζ z0|)
  have hst_loc := M.isStochasticMatrix_projTransMat hMC hσ β i hζ
  have h_pt : ∀ z0 : Zloc, |U_hat z0 - M.projFixedU hMC hσ β i τ hζ z0| ≤
      M.γ * ε + M.γ * M_diff := fun z0 ↦ by
    have hdecomp : U_hat z0 - M.projFixedU hMC hσ β i τ hζ z0 = (U_hat z0 -
        (M.tdEffReward β i τ ζ z0 + M.γ * ∑ z1 : Zloc, M.projTransMat β i ζ z0 z1 * U_hat z1)) +
        M.γ * ∑ z1 : Zloc, M.projTransMat β i ζ z0 z1 *
          (U_hat z1 - M.projFixedU hMC hσ β i τ hζ z1) := by
      conv_lhs => rw [M.projFixedU_bellman hMC hσ β i τ hζ z0]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdecomp]; refine (abs_add_le _ _).trans (add_le_add (hstep3 z0) ?_)
    rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    exact mul_le_mul_of_nonneg_left ((abs_sum_mul_le Finset.univ (fun z1 _ ↦ hst_loc.nonneg z0 z1)
      (fun z1 _ ↦ Finset.le_sup' (fun w : Zloc ↦ |U_hat w - M.projFixedU hMC hσ β i τ hζ w|)
        (Finset.mem_univ z1))).trans_eq (by rw [hst_loc.row_sum z0, one_mul])) M.γ_nonneg
  have hM_sup : M_diff ≤ M.γ * ε + M.γ * M_diff :=
    Finset.sup'_le Finset.univ_nonempty _ fun z0 _ ↦ h_pt z0
  have h1mg : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hM_le : M_diff ≤ (M.γ / (1 - M.γ)) * ε := by
    have hmul : (1 - M.γ) * M_diff ≤ M.γ * ε := by linarith
    exact ((div_le_div_of_nonneg_right hmul h1mg.le).trans_eq' (by field_simp [h1mg.ne'])).trans_eq
      (by ring)
  have hcancel : M.localQFn i τ ζ s a - M.projFixedQ hMC hσ β i τ hζ (proj (s, a)) =
      M.localQShifted i τ ζ (s, a) - M.projFixedU hMC hσ β i τ hζ (proj (s, a)) := by
    rw [M.projFixedQ_def, M.localQShifted_def,
      show betaHopLocPolicy G β i ζ (proj (s, a)).1 = ζ i s from
        betaHopLocPolicy_eq_of_isKappaHopPolicy i hζ_loc s]; ring
  rw [hcancel]
  calc _ ≤ |M.localQShifted i τ ζ (s, a) - U_hat (proj (s, a))| +
          |U_hat (proj (s, a)) - M.projFixedU hMC hσ β i τ hζ (proj (s, a))| := abs_sub_le _ _ _
    _ ≤ ε + M_diff := add_le_add (hstep2 (s, a)) (Finset.le_sup'
        (fun w : Zloc ↦ |U_hat w - M.projFixedU hMC hσ β i τ hζ w|) (Finset.mem_univ _))
    _ ≤ ε + (M.γ / (1 - M.γ)) * ε := add_le_add le_rfl hM_le
    _ = ν' / ((1 - M.γ) * ((β : ℝ) + 1) ^ μ) := by dsimp only [ε]; field_simp [h1mg.ne']; ring

end ProjectedBellmanAndTruncationBias

end NetworkMDP

end Papers.arxiv_2211_17116
