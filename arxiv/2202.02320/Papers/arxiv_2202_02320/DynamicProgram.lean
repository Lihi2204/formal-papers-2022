module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02320.BeliefUpdates

public section

noncomputable section

/-!
# Dynamic Program for DM-MAC-NF Capacity (Section IV & Section IV.A)

This module formalizes Section IV and Section IV.A of Deepanshu Vasal,
*"A dynamic program to achieve capacity of multiple access channel with noiseless feedback"*
(`arXiv:2202.02320v1`):

1. **Joint belief state $\tilde{\pi}_t$** (Equation (24), line 460):
   $\tilde{\pi}_t(m, \hat{\pi}_t) := \mathbb{P}^\phi(m, \hat{\pi}_t \mid y_{1:t})$, modeled as a
   discrete probability distribution
   `JointBeliefState M₁ M₂ := PMF ((M₁ × M₂) × (PMF M₁ × PMF M₂))` with message marginal
   `jointBeliefMarginal πtilde : PMF (M₁ × M₂)` and private belief marginals
   `jointBeliefPrivate1Marginal`, `jointBeliefPrivate2Marginal`.
2. **Lemma 1 (`jointBeliefUpdate`, Equation (25) & Equations (26a)–(26e), lines 466–491)**:
   policy-independent Bayes update operator
   $\tilde{\pi}_t = \tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)$,
   its explicit Bayes formula (Equation (26c)), its factored product decomposition into the common
   belief update $F(\pi_{t-1}, e_t, y_t)(m)$ and the conditional private belief transition
   (Equation (26e), ), exact marginal consistency
   `jointBeliefMarginal (jointBeliefUpdate Q πtilde e y) =
   commonBeliefUpdate Q (jointBeliefMarginal πtilde) e y`, and inductive Dirac-delta rollout
   `rolloutJointBelief_diracJointBelief_of_ne_zero`.
3. **Lemma 2 (, Equations (27a)–(30c), lines 499–556)**:
   time-invariant instantaneous mutual information functions
   $\tilde{i}_1(\tilde{\pi}_{t-1}, e_t)$, $\tilde{i}_2(\tilde{\pi}_{t-1}, e_t)$,
   $\tilde{i}_3(\tilde{\pi}_{t-1}, e_t)$, their weighted sum
   $\tilde{i}(\tilde{\pi}_{t-1}, e_t; \underline{\lambda})$, and the tower-property identities
   equating the step conditional mutual informations to expectations of
   $\tilde{i}_1, \tilde{i}_2, \tilde{i}_3, \tilde{i}$ over the rolled-out joint belief
   (`lemma2_step_condMutualInfo1_eq`, `lemma2_step_condMutualInfo2_eq`,
   `lemma2_step_condMutualInfo3_eq`, `lemma2_step_weighted_condMutualInfo_eq`).
4. **Theorem 1 (, Equations (31a)–(31b), lines 559–591)**:
   - The sound finite-horizon backward Bellman dynamic program (`jointCapacityBellmanValue`) on
     `JointBeliefState M₁ M₂`, together with finite-horizon optimality upper bound and attainment
     by the deterministic Markov policy `jointOptimalPolicy`
     (`jointPolicyTotalReward_le_jointCapacityBellmanValue`,
     `jointPolicyTotalReward_jointOptimalPolicy`; the finite-horizon feedback encoder bridge is
     formalized in `CapacityBridge.lean`),
   - `IsJointAverageRewardBellmanSolution`, the literal statement of the infinite-horizon
     average-reward Bellman equation of Theorem 1 (Eqs. (31a)–(31b)) (whose average-reward
     refutations and capacity gap are formalized in `CapacityDPAnalysis.lean`).
5. **Section IV.A Dirac-delta conditional factorization & Theorem 2 (Equations (32a)–(32c) &
   Equation (33), lines 593–618)**:
   - The Dirac-factored joint belief constructor `diracJointBelief π η` representing
     $\tilde{\pi}_t(m, \hat{\pi}_t) = \pi_t(m)\, \delta_{\eta_t(m)}(\hat{\pi}_t)$,
   - Exact equivariance under $\tilde{F}$ (`jointBeliefUpdate_diracJointBelief_of_ne_zero`) and
     inductive preservation of the Dirac-delta conditional structure
     (`rolloutJointBelief_diracJointBelief_of_ne_zero`),
   - `IsReducedAverageRewardBellmanSolution`, the literal statement of Theorem 2 (Eq. (33))
     (whose refutation is formalized in `CapacityDPAnalysis.lean`), and the sharp finite-horizon
     factored-state repair on $(\pi_t, \eta_t)$ (`factoredCapacityBellmanValue`,
     `factoredCapacityBellmanValue_eq_jointCapacityBellmanValue`),
   - The Section IV.A non-injectivity counterexample on `Fin 2`
     (`errata_sec4A_not_injective_marginal`), documented in `README.md`, demonstrating that two
     1-step encoder choices from the same uniform prior on a non-degenerate binary MAC produce the
     exact same common belief $\pi_1$ while inducing distinct joint beliefs
     $\tilde{\pi}_1^{(A)} \neq \tilde{\pi}_1^{(B)}$, together with an intended-domain non-vacuity
     witness (`nonvacuity_counterexampleMAC_bellman`).
-/

open Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_02320

/-! ### Joint belief state $\tilde{\pi}_t$ and marginals (Equation (24)) -/

section JointBeliefCarrier
variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Pair of private beliefs $\hat{\pi}_t = (\hat{\pi}^1_t, \hat{\pi}^2_t) \in
\mathcal{P}(\mathcal{M}^1) \times \mathcal{P}(\mathcal{M}^2)$ (Section III.C & Section IV). -/
abbrev PrivateBeliefPair (M₁ M₂ : Type*) : Type _ := PMF M₁ × PMF M₂

/-- **Common joint belief state $\tilde{\pi}_t \in \mathcal{P}(\mathcal{M}^1 \times \mathcal{M}^2
\times \mathcal{P}(\mathcal{M}^1) \times \mathcal{P}(\mathcal{M}^2))$** (Equation (24), line 460):
$\tilde{\pi}_t(m, \hat{\pi}_t) := \mathbb{P}^\phi(m, \hat{\pi}_t \mid y_{1:t})$. -/
abbrev JointBeliefState (M₁ M₂ : Type*) : Type _ :=
  PMF ((M₁ × M₂) × PrivateBeliefPair M₁ M₂)

/-- Message marginal $\pi_t(m) = \sum_{\hat{\pi}_t} \tilde{\pi}_t(m, \hat{\pi}_t)$ derived from the
joint belief $\tilde{\pi}_t$ (Section IV, line 462). -/
@[expose] def jointBeliefMarginal (πtilde : JointBeliefState M₁ M₂) : PMF (M₁ × M₂) :=
  πtilde.map Prod.fst

/-- Private-belief pair marginal $\tilde{\pi}_t(\hat{\pi}_t) = \sum_m \tilde{\pi}_t(m, \hat{\pi}_t)$
derived from $\tilde{\pi}_t$. -/
def jointBeliefPrivateMarginal (πtilde : JointBeliefState M₁ M₂) :
    PMF (PrivateBeliefPair M₁ M₂) := πtilde.map Prod.snd

/-- User 1 private-belief marginal $\tilde{\pi}_t(\hat{\pi}^1_t)$ appearing in Lemma 2
(line 534). -/
def jointBeliefPrivate1Marginal (πtilde : JointBeliefState M₁ M₂) : PMF (PMF M₁) :=
  πtilde.map (fun p ↦ p.2.1)

/-- User 2 private-belief marginal $\tilde{\pi}_t(\hat{\pi}^2_t)$ appearing in Lemma 2
(line 533). -/
def jointBeliefPrivate2Marginal (πtilde : JointBeliefState M₁ M₂) : PMF (PMF M₂) :=
  πtilde.map (fun p ↦ p.2.2)

private lemma pmf_map_fst_apply {α β : Type*} (p : PMF (α × β)) (a : α) :
    p.map Prod.fst a = ∑' b : β, p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod']
  have hfibre : ∀ a' : α,
      (∑' b : β, if a = (a', b).1 then p (a', b) else 0) =
        if a' = a then ∑' b : β, p (a', b) else 0 := fun a' ↦ by
    by_cases h : a' = a
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hfibre, tsum_ite_eq]

private lemma pmf_map_snd_apply {α β : Type*} (p : PMF (α × β)) (b : β) :
    p.map Prod.snd b = ∑' a : α, p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_comm]
  have hfibre : ∀ b' : β,
      (∑' a : α, if b = (a, b').2 then p (a, b') else 0) =
        if b' = b then ∑' a : α, p (a, b') else 0 := fun b' ↦ by
    by_cases h : b' = b
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hfibre, tsum_ite_eq]

/-- Evaluating `jointBeliefMarginal πtilde` at `m` sums `πtilde (m, πhat)` over all private belief
pairs `πhat` (line 462). -/
@[simp, grind =]
theorem jointBeliefMarginal_apply (πtilde : JointBeliefState M₁ M₂) (m : M₁ × M₂) :
    jointBeliefMarginal πtilde m = ∑' πhat : PrivateBeliefPair M₁ M₂, πtilde (m, πhat) :=
  pmf_map_fst_apply πtilde m

/-- Evaluating `jointBeliefPrivateMarginal πtilde` at `πhat` sums `πtilde (m, πhat)` over all
message pairs `m`. -/
@[simp, grind =]
theorem jointBeliefPrivateMarginal_apply (πtilde : JointBeliefState M₁ M₂)
    (πhat : PrivateBeliefPair M₁ M₂) :
    jointBeliefPrivateMarginal πtilde πhat = ∑' m : M₁ × M₂, πtilde (m, πhat) :=
  pmf_map_snd_apply πtilde πhat

/-- **Dirac-delta factored joint belief** $\tilde{\pi}_t(m, \hat{\pi}_t) =
\pi_t(m)\, \delta_{\eta_t(m)}(\hat{\pi}_t)$ (Section IV.A, Equations (32a)–(32c) & line 600),
where $\eta_t : M_1 \times M_2 \to \mathrm{PMF}\,M_1 \times \mathrm{PMF}\,M_2$ assigns the
message-conditioned private belief pair $\eta_t(m)$ to each message pair $m = (m^1, m^2)$. -/
@[expose] def diracJointBelief (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) :
    JointBeliefState M₁ M₂ :=
  π.map (fun m ↦ (m, η m))

/-- Evaluating `diracJointBelief π η` at `(m, πhat)` yields `π m` when `πhat = η m` and `0`
otherwise (Equation (32c) & line 600). -/
theorem diracJointBelief_apply
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (m : M₁ × M₂) (πhat : PrivateBeliefPair M₁ M₂) :
    diracJointBelief π η (m, πhat) = Set.indicator {η m} (fun _ ↦ π m) πhat := by
  classical
  rw [diracJointBelief, PMF.map_apply, tsum_eq_single m]
  · by_cases hπ : πhat = η m <;> simp [hπ]
  · intro m' hm'; exact ite_eq_right fun h ↦ hm' (Prod.ext_iff.mp h).1.symm

/-- Evaluating `diracJointBelief π η` at `(m, πhat)` gives `0` whenever `πhat ≠ η m`. -/
theorem diracJointBelief_apply_of_ne
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (m : M₁ × M₂) (πhat : PrivateBeliefPair M₁ M₂) (h : πhat ≠ η m) :
    diracJointBelief π η (m, πhat) = 0 := by
  rw [diracJointBelief_apply, Set.indicator_of_notMem h]

/-- Evaluating `diracJointBelief π η` at `(m, η m)` recovers `π m`. -/
@[simp, grind =]
theorem diracJointBelief_apply_self (π : PMF (M₁ × M₂))
    (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) (m : M₁ × M₂) :
    diracJointBelief π η (m, η m) = π m := by
  rw [diracJointBelief_apply, Set.indicator_of_mem (Set.mem_singleton _)]

/-- The message marginal of `diracJointBelief π η` is `π` (Section IV.A, line 598). -/
@[simp, grind =]
theorem jointBeliefMarginal_diracJointBelief (π : PMF (M₁ × M₂))
    (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) :
    jointBeliefMarginal (diracJointBelief π η) = π := by
  dsimp [jointBeliefMarginal, diracJointBelief]; rw [PMF.map_comp]; exact PMF.map_id π

/-- User 1 private belief marginal of `diracJointBelief π η` equals `π.map (fun m ↦ (η m).1)`. -/
@[simp, grind =]
theorem jointBeliefPrivate1Marginal_diracJointBelief (π : PMF (M₁ × M₂))
    (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) :
    jointBeliefPrivate1Marginal (diracJointBelief π η) = π.map (fun m ↦ (η m).1) := by
  dsimp [jointBeliefPrivate1Marginal, diracJointBelief]; rw [PMF.map_comp]; rfl

/-- User 2 private belief marginal of `diracJointBelief π η` equals `π.map (fun m ↦ (η m).2)`. -/
@[simp, grind =]
theorem jointBeliefPrivate2Marginal_diracJointBelief (π : PMF (M₁ × M₂))
    (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) :
    jointBeliefPrivate2Marginal (diracJointBelief π η) = π.map (fun m ↦ (η m).2) := by
  dsimp [jointBeliefPrivate2Marginal, diracJointBelief]; rw [PMF.map_comp]; rfl

end JointBeliefCarrier

/-! ### Lemma 1: Joint belief Bayes update $\tilde{F}$ (Equations (25) & (26a)–(26e)) -/

section Lemma1JointBeliefUpdate
variable {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]

private lemma commonObsProb_eq_sum (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    commonObsProb Q π e y = ∑ m' : M₁ × M₂, Q (e.1 m'.1, e.2 m'.2) y * π m' := rfl

/-- Deterministic one-step private belief pair transition
$(\hat{\pi}^1_{t-1}, \hat{\pi}^2_{t-1}) \mapsto
(\hat{F}^1(\hat{\pi}^1_{t-1}, e^1_t, e^1_t(m^1)),\,
\hat{F}^2(\hat{\pi}^2_{t-1}, e^2_t, e^2_t(m^2)))$
given message pair $m = (m^1, m^2)$ and partial encoding pair $e_t = (e^1_t, e^2_t)$
(indicators in Equations (26b)–(26e), lines 479–490). -/
@[expose] def privatePairStep (e : PartialEncoderPair M₁ M₂ X₁ X₂) (m : M₁ × M₂)
    (πhat : PrivateBeliefPair M₁ M₂) : PrivateBeliefPair M₁ M₂ :=
  (privateBeliefUpdate πhat.1 e.1 (e.1 m.1), privateBeliefUpdate πhat.2 e.2 (e.2 m.2))

/-- One-step deterministic update of a message-indexed private belief profile
$\eta_{t-1} : M_1 \times M_2 \to \mathrm{PMF}\,M_1 \times \mathrm{PMF}\,M_2$ under partial encoding
pair $e_t$. -/
@[expose] def privateProfileUpdate (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : M₁ × M₂ → PrivateBeliefPair M₁ M₂ :=
  fun m ↦ privatePairStep e m (η m)

/-- Pre-observation pushforward of $\tilde{\pi}_{t-1}$ along the private belief transition
$(m, \hat{\pi}_{t-1}) \mapsto (m, \mathrm{privatePairStep}(e_t, m, \hat{\pi}_{t-1}))$
(the sum over $\hat{\pi}_{t-1}$ in Equations (26c)–(26e), lines 481–490). -/
def jointBeliefPrivatePush (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : JointBeliefState M₁ M₂ :=
  πtilde.map (fun p ↦ (p.1, privatePairStep e p.1 p.2))

/-- Pushing forward a `JointBeliefState` along `privatePairStep` preserves its message marginal
$\pi_{t-1}$ (denominator of the second factor in Equation (26e), line 489). -/
@[simp, grind =]
theorem jointBeliefMarginal_jointBeliefPrivatePush (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointBeliefMarginal (jointBeliefPrivatePush πtilde e) = jointBeliefMarginal πtilde := by
  dsimp [jointBeliefMarginal, jointBeliefPrivatePush]; rw [PMF.map_comp]; rfl

/-- Pushing forward `diracJointBelief π η` along `privatePairStep` gives
`diracJointBelief π (privateProfileUpdate η e)`. -/
@[simp, grind =]
theorem jointBeliefPrivatePush_diracJointBelief (π : PMF (M₁ × M₂))
    (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointBeliefPrivatePush (diracJointBelief π η) e =
      diracJointBelief π (privateProfileUpdate η e) := by
  dsimp [jointBeliefPrivatePush, diracJointBelief, privateProfileUpdate]; rw [PMF.map_comp]; rfl

/-- Fiber sum of `jointBeliefPrivatePush πtilde e (m, πhat)` over all `πhat` equals
`jointBeliefMarginal πtilde m` (denominator identity in Equation (26e), line 489). -/
@[simp]
theorem tsum_jointBeliefPrivatePush_eq_marginal (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (m : M₁ × M₂) :
    (∑' πhat : PrivateBeliefPair M₁ M₂, jointBeliefPrivatePush πtilde e (m, πhat)) =
      jointBeliefMarginal πtilde m := by
  rw [← jointBeliefMarginal_apply, jointBeliefMarginal_jointBeliefPrivatePush]

/-- Pointwise expansion of `jointBeliefPrivatePush πtilde e (m, πhat)` as the sum over all
predecessor private beliefs $\hat{\pi}_{t-1}$ that transition to $\hat{\pi}_t$ under
$\hat{F}^1, \hat{F}^2$ (numerator of Equation (26c), line 481). -/
theorem jointBeliefPrivatePush_apply
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂)
    (m : M₁ × M₂) (πhat : PrivateBeliefPair M₁ M₂) :
    jointBeliefPrivatePush πtilde e (m, πhat) =
      ∑' πhatPrev : PrivateBeliefPair M₁ M₂,
        Set.indicator {πhat} (fun _ ↦ πtilde (m, πhatPrev)) (privatePairStep e m πhatPrev) := by
  classical
  rw [jointBeliefPrivatePush, PMF.map_apply, tsum_prod', tsum_eq_single m]
  · refine tsum_congr fun πhatPrev ↦ ?_
    by_cases hstep : privatePairStep e m πhatPrev = πhat
    · rw [ite_eq_left (by rw [hstep]), Set.indicator_of_mem hstep]
    · rw [ite_eq_right (fun h ↦ hstep (Prod.ext_iff.mp h).2.symm),
        Set.indicator_of_notMem hstep]
  · intro m' hm'
    refine (tsum_congr fun πhatPrev ↦ ?_).trans tsum_zero
    exact ite_eq_right fun h ↦ hm' (Prod.ext_iff.mp h).1.symm

/-- Unnormalized numerator of the joint belief Bayes update $\tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)$
(numerator of Equation (26c), line 481). -/
def jointBeliefNum (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y)
    (p : (M₁ × M₂) × PrivateBeliefPair M₁ M₂) : ℝ≥0∞ :=
  Q (e.1 p.1.1, e.2 p.1.2) y * jointBeliefPrivatePush πtilde e p

/-- Definitional unfolding of `jointBeliefNum`. -/
lemma jointBeliefNum_def (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y)
    (p : (M₁ × M₂) × PrivateBeliefPair M₁ M₂) :
    jointBeliefNum Q πtilde e y p =
      Q (e.1 p.1.1, e.2 p.1.2) y * jointBeliefPrivatePush πtilde e p := by rfl

/-- Total mass of `jointBeliefNum Q πtilde e y` over all `(m, πhat)` equals the observation
probability `commonObsProb Q (jointBeliefMarginal πtilde) e y` (denominator identity between
Equation (26c) and Equation (26e), lines 482–486). -/
theorem tsum_jointBeliefNum_eq_commonObsProb (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    (∑' p : (M₁ × M₂) × PrivateBeliefPair M₁ M₂, jointBeliefNum Q πtilde e y p) =
      commonObsProb Q (jointBeliefMarginal πtilde) e y := by
  rw [tsum_prod', tsum_fintype (L := SummationFilter.unconditional _), commonObsProb_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [jointBeliefNum_def, ENNReal.tsum_mul_left, tsum_jointBeliefPrivatePush_eq_marginal,
    commonBeliefNum_def]

/-- Normalized joint belief weights have sum $1$ whenever
`commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0`. -/
lemma hasSum_jointBeliefNum_div_eq_one (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y)
    (hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0) :
    HasSum
      (fun p ↦ jointBeliefNum Q πtilde e y p /
        commonObsProb Q (jointBeliefMarginal πtilde) e y)
      1 := by
  have hsum :
      (∑' p, jointBeliefNum Q πtilde e y p /
        commonObsProb Q (jointBeliefMarginal πtilde) e y) = 1 := by
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, tsum_jointBeliefNum_eq_commonObsProb]
    exact ENNReal.mul_inv_cancel hy (commonObsProb_ne_top Q (jointBeliefMarginal πtilde) e y)
  exact hsum ▸ CompleteLattice.summable.hasSum

/-- Normalized posterior `JointBeliefState` given `hy : commonObsProb Q (jointBeliefMarginal πtilde)
e y ≠ 0`. -/
def jointBeliefPosteriorOfNeZero (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y)
    (hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0) : JointBeliefState M₁ M₂ :=
  ⟨fun p ↦ jointBeliefNum Q πtilde e y p / commonObsProb Q (jointBeliefMarginal πtilde) e y,
   hasSum_jointBeliefNum_div_eq_one Q πtilde e y hy⟩

/-- **Lemma 1: Joint belief Bayes update operator $\tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)$**
(Equation (25) & Equations (26a)–(26e), , ,
lines 466–491), independent of the transmitter policy $\phi$. -/
def jointBeliefUpdate (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) : JointBeliefState M₁ M₂ :=
  if hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0 then
    jointBeliefPosteriorOfNeZero Q πtilde e y hy
  else πtilde

/-- Definitional unfolding of `jointBeliefUpdate`. -/
lemma jointBeliefUpdate_def (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    jointBeliefUpdate Q πtilde e y =
      if hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0 then
        jointBeliefPosteriorOfNeZero Q πtilde e y hy
      else πtilde := by rfl

/-- **Lemma 1 Bayes update formula (Equation (26c), lines 481–483)**: whenever the observation
probability is nonzero,
$\tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)(m, \hat{\pi}_t) =
\frac{Q(y_t \mid e^1_t(m^1), e^2_t(m^2)) \cdot
(\mathrm{jointBeliefPrivatePush}\;\tilde{\pi}_{t-1}\;e_t)(m, \hat{\pi}_t)}
{\sum_{\tilde{m}} Q(y_t \mid e^1_t(\tilde{m}^1), e^2_t(\tilde{m}^2)) \pi_{t-1}(\tilde{m})}$. -/
theorem jointBeliefUpdate_apply_of_ne_zero (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y}
    (hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0)
    (m : M₁ × M₂) (πhat : PrivateBeliefPair M₁ M₂) :
    jointBeliefUpdate Q πtilde e y (m, πhat) =
      (Q (e.1 m.1, e.2 m.2) y * jointBeliefPrivatePush πtilde e (m, πhat)) /
        commonObsProb Q (jointBeliefMarginal πtilde) e y := by
  rw [jointBeliefUpdate_def, dite_eq_left hy]; rfl

/-- **Unconditional clearing-denominator identity for `jointBeliefUpdate` (Lemma 1)**:
for every observation $y \in \mathcal{Y}$,
`commonObsProb Q (jointBeliefMarginal πtilde) e y * jointBeliefUpdate Q πtilde e y (m, πhat) =
Q (e.1 m.1, e.2 m.2) y * jointBeliefPrivatePush πtilde e (m, πhat)`. -/
@[simp, grind =]
theorem commonObsProb_mul_jointBeliefUpdate_apply (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y)
    (m : M₁ × M₂) (πhat : PrivateBeliefPair M₁ M₂) :
    commonObsProb Q (jointBeliefMarginal πtilde) e y *
        jointBeliefUpdate Q πtilde e y (m, πhat) =
      Q (e.1 m.1, e.2 m.2) y * jointBeliefPrivatePush πtilde e (m, πhat) := by
  by_cases hy : commonObsProb Q (jointBeliefMarginal πtilde) e y = 0
  · have hsum0 : (∑' p, jointBeliefNum Q πtilde e y p) = 0 := by
      rw [tsum_jointBeliefNum_eq_commonObsProb, hy]
    rw [hy, zero_mul]; exact (tsum_eq_zero_iff.mp hsum0 (m, πhat)).symm
  · rw [jointBeliefUpdate_apply_of_ne_zero Q πtilde e hy m πhat, div_eq_mul_inv,
      mul_comm (commonObsProb Q (jointBeliefMarginal πtilde) e y), mul_assoc,
      ENNReal.inv_mul_cancel hy (commonObsProb_ne_top Q (jointBeliefMarginal πtilde) e y), mul_one]

/-- **Lemma 1 Factored Product Formula (Equation (26e), , lines 485–490)**:
$\tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)(m, \hat{\pi}_t) \cdot \pi_{t-1}(m) =
F(\pi_{t-1}, e_t, y_t)(m) \cdot
(\mathrm{jointBeliefPrivatePush}\;\tilde{\pi}_{t-1}\;e_t)(m, \hat{\pi}_t)$,
and when $\pi_{t-1}(m) \neq 0$,
$\tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)(m, \hat{\pi}_t) =
F(\pi_{t-1}, e_t, y_t)(m) \cdot
\frac{(\mathrm{jointBeliefPrivatePush}\;\tilde{\pi}_{t-1}\;e_t)(m, \hat{\pi}_t)}
{\pi_{t-1}(m)}$. -/
theorem jointBeliefUpdate_apply_eq_commonBeliefUpdate_mul_cond (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y}
    (hy : commonObsProb Q (jointBeliefMarginal πtilde) e y ≠ 0)
    (m : M₁ × M₂) (hm : jointBeliefMarginal πtilde m ≠ 0)
    (πhat : PrivateBeliefPair M₁ M₂) :
    jointBeliefUpdate Q πtilde e y (m, πhat) =
      commonBeliefUpdate Q (jointBeliefMarginal πtilde) e y m *
        (jointBeliefPrivatePush πtilde e (m, πhat) / jointBeliefMarginal πtilde m) := by
  set π := jointBeliefMarginal πtilde
  rw [jointBeliefUpdate_apply_of_ne_zero Q πtilde e hy m πhat,
    commonBeliefUpdate_apply_of_ne_zero Q π e hy m, ← commonObsProb_eq_sum,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc Q (e.1 m.1, e.2 m.2) y * jointBeliefPrivatePush πtilde e (m, πhat) *
        (commonObsProb Q π e y)⁻¹
      = Q (e.1 m.1, e.2 m.2) y * (π m * (π m)⁻¹) *
        jointBeliefPrivatePush πtilde e (m, πhat) * (commonObsProb Q π e y)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hm (π.apply_ne_top m), mul_one]
    _ = Q (e.1 m.1, e.2 m.2) y * π m * (commonObsProb Q π e y)⁻¹ *
        (jointBeliefPrivatePush πtilde e (m, πhat) * (π m)⁻¹) := by ring

/-- **Marginal consistency of $\tilde{F}$ and $F$** (Section IV, lines 462 & 604):
for every joint belief $\tilde{\pi}$, partial encoder pair $e$, and observation $y$,
`jointBeliefMarginal (jointBeliefUpdate Q πtilde e y) =
commonBeliefUpdate Q (jointBeliefMarginal πtilde) e y`. -/
@[simp, grind =]
theorem jointBeliefMarginal_jointBeliefUpdate (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    jointBeliefMarginal (jointBeliefUpdate Q πtilde e y) =
      commonBeliefUpdate Q (jointBeliefMarginal πtilde) e y := by
  ext m
  by_cases hy : commonObsProb Q (jointBeliefMarginal πtilde) e y = 0
  · rw [jointBeliefUpdate_def, commonBeliefUpdate_def]; simp [hy]
  · rw [jointBeliefMarginal_apply]
    simp_rw [jointBeliefUpdate_apply_of_ne_zero Q πtilde e hy m, div_eq_mul_inv,
      ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_jointBeliefPrivatePush_eq_marginal]
    rw [← div_eq_mul_inv, commonBeliefUpdate_apply_of_ne_zero Q (jointBeliefMarginal πtilde) e hy m,
      ← commonObsProb_eq_sum]

/-- **Inductive preservation of the Dirac-delta conditional structure under $\tilde{F}$**
(Section IV.A, line 600: *"if $\tilde{\pi}_{t-1}(\hat{\pi}_{t-1} \mid m)$ is a delta function then
so is $\tilde{\pi}_t(\hat{\pi}_t \mid m)$"*):
$\tilde{F}(\mathrm{diracJointBelief}(\pi, \eta), e, y) =
\mathrm{diracJointBelief}(F(\pi, e, y), \mathrm{privateProfileUpdate}(\eta, e))$ whenever
`commonObsProb Q π e y ≠ 0`. -/
theorem jointBeliefUpdate_diracJointBelief_of_ne_zero (Q : DiscreteMAC X₁ X₂ Y)
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y} (hy : commonObsProb Q π e y ≠ 0) :
    jointBeliefUpdate Q (diracJointBelief π η) e y =
      diracJointBelief (commonBeliefUpdate Q π e y) (privateProfileUpdate η e) := by
  classical
  ext ⟨m, πhat⟩
  have hy' : commonObsProb Q (jointBeliefMarginal (diracJointBelief π η)) e y ≠ 0 := by
    rwa [jointBeliefMarginal_diracJointBelief]
  rw [jointBeliefUpdate_apply_of_ne_zero Q (diracJointBelief π η) e hy' m πhat,
    jointBeliefMarginal_diracJointBelief, jointBeliefPrivatePush_diracJointBelief,
    diracJointBelief_apply, diracJointBelief_apply, Set.indicator_apply, Set.indicator_apply]
  split_ifs with h
  · rw [commonBeliefUpdate_apply_of_ne_zero Q π e hy m, ← commonObsProb_eq_sum]
  · simp

/-- Recursive rollout of the joint belief $\tilde{\pi}_n$ along an observation trajectory
$y : \mathrm{Fin}\,n \to Y$ under feedback encoders $(f^1, f^2)$ starting from initial joint belief
$\tilde{\pi}_0$, updated at each step via $\tilde{\pi}_t = \tilde{F}(\tilde{\pi}_{t-1}, e_t, y_t)$
(Equation (25), ). -/
def rolloutJointBelief (Q : DiscreteMAC X₁ X₂ Y) (πtilde₀ : JointBeliefState M₁ M₂) :
    ∀ {n : ℕ}, FeedbackEncoder M₁ X₁ Y n → FeedbackEncoder M₂ X₂ Y n →
      (Fin n → Y) → JointBeliefState M₁ M₂
  | 0, _, _, _ => πtilde₀
  | k + 1, f₁, f₂, y =>
      let yPrev := Fin.init y
      let yLast := y (Fin.last k)
      let πtildePrev :=
        rolloutJointBelief Q πtilde₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev
      let eLast : PartialEncoderPair M₁ M₂ X₁ X₂ :=
        (fun m₁ ↦ f₁ (Fin.last k) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last k) m₂ yPrev)
      jointBeliefUpdate Q πtildePrev eLast yLast

/-- At horizon $n = 0$, `rolloutJointBelief` equals the initial belief $\tilde{\pi}_0$. -/
@[simp, grind =]
theorem rolloutJointBelief_zero (Q : DiscreteMAC X₁ X₂ Y) (πtilde₀ : JointBeliefState M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y 0) (f₂ : FeedbackEncoder M₂ X₂ Y 0)
    (y : Fin 0 → Y) :
    rolloutJointBelief Q πtilde₀ f₁ f₂ y = πtilde₀ := by rfl

/-- One-step recursion for `rolloutJointBelief` on `Fin.snoc` (Equation (25)). -/
theorem rolloutJointBelief_snoc {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde₀ : JointBeliefState M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y (n + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (n + 1))
    (yPrev : Fin n → Y) (yLast : Y) :
    rolloutJointBelief Q πtilde₀ f₁ f₂ (Fin.snoc yPrev yLast) =
      jointBeliefUpdate Q
        (rolloutJointBelief Q πtilde₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev)
        (fun m₁ ↦ f₁ (Fin.last n) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last n) m₂ yPrev)
        yLast := by
  dsimp [rolloutJointBelief]
  rw [@Fin.init_snoc n (fun _ ↦ Y) yLast yPrev, @Fin.snoc_last n (fun _ ↦ Y) yLast yPrev]

/-- **Message marginal of `rolloutJointBelief` equals `rolloutCommonBelief`** at every horizon $n$
(Section IV, line 462). -/
@[simp, grind =]
theorem jointBeliefMarginal_rolloutJointBelief {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (πtilde₀ : JointBeliefState M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (y : Fin n → Y) :
    jointBeliefMarginal (rolloutJointBelief Q πtilde₀ f₁ f₂ y) =
      rolloutCommonBelief Q (jointBeliefMarginal πtilde₀) f₁ f₂ y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← @Fin.snoc_init_self k (fun _ ↦ Y) y, rolloutJointBelief_snoc,
      rolloutCommonBelief_snoc, jointBeliefMarginal_jointBeliefUpdate, ih]

private lemma schemeOutputPMF_snoc_eq_mul_commonObsProb [Fintype Y] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1))
    (yPrev : Fin t → Y) (yLast : Y) :
    schemeOutputPMF Q π₀ f₁ f₂ (Fin.snoc yPrev yLast) =
      schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev *
        commonObsProb Q
          (rolloutCommonBelief Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev)
          (fun m₁ ↦ f₁ (Fin.last t) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last t) m₂ yPrev) yLast := by
  rw [schemeOutputPMF_apply_fintype, commonObsProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [outputLikelihood_snoc, ← mul_assoc, ← schemeJointPMF_apply,
    schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, commonBeliefNum_def, mul_assoc]
  exact congrArg (_ * ·) (mul_comm _ _)

/-- **Inductive Dirac-delta rollout of `rolloutJointBelief`** (Lemma 1 & Section IV.A,
Equations (25), (26e), and (32a)–(32c), lines 468–490 & 595–600):
along any output history $y : \mathrm{Fin}\,t \to Y$ with positive probability
`schemeOutputPMF Q π₀ f₁ f₂ y ≠ 0`, rolling out `rolloutJointBelief` from
`diracJointBelief π₀ (fun _ ↦ πhat₀)` yields the Dirac-factored joint belief with common belief
`rolloutCommonBelief Q π₀ f₁ f₂ y` and message-conditioned private belief pair
`(rolloutPrivateBelief1 πhat₀.1 f₁ m.1 y, rolloutPrivateBelief2 πhat₀.2 f₂ m.2 y)`. -/
theorem rolloutJointBelief_diracJointBelief_of_ne_zero [Fintype Y] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PrivateBeliefPair M₁ M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    {y : Fin t → Y} (hy : schemeOutputPMF Q π₀ f₁ f₂ y ≠ 0) :
    rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁ f₂ y =
      diracJointBelief (rolloutCommonBelief Q π₀ f₁ f₂ y)
        (fun m ↦ (rolloutPrivateBelief1 πhat₀.1 f₁ m.1 y,
          rolloutPrivateBelief2 πhat₀.2 f₂ m.2 y)) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [← @Fin.snoc_init_self k (fun _ ↦ Y) y] at hy ⊢
    set yPrev := Fin.init y; set yLast := y (Fin.last k)
    rw [schemeOutputPMF_snoc_eq_mul_commonObsProb] at hy
    have hyPrev := left_ne_zero_of_mul hy
    have hyLast := right_ne_zero_of_mul hy
    rw [rolloutJointBelief_snoc, ih (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) hyPrev,
      jointBeliefUpdate_diracJointBelief_of_ne_zero _ _ _ _ hyLast, rolloutCommonBelief_snoc]
    congr 1; ext m : 1
    exact Prod.ext (rolloutPrivateBelief1_snoc πhat₀.1 f₁ m.1 yPrev yLast).symm
      (rolloutPrivateBelief2_snoc πhat₀.2 f₂ m.2 yPrev yLast).symm

end Lemma1JointBeliefUpdate

/-! ### Lemma 2: Instantaneous mutual information functions $\tilde{i}_1, \tilde{i}_2, \tilde{i}_3,
\tilde{i}$ (Equations (27a)–(30c)) -/

section Lemma2InstantaneousMutualInfo

variable {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- **Instantaneous mutual information function $\tilde{i}_1(\tilde{\pi}_{t-1}, e_t)$**
(Lemma 2, Equation (29a), line 533):
$\tilde{i}_1(\tilde{\pi}_{t-1}, e) = \sum_{\hat{\pi}^2_{t-1}}
i_1(\hat{\pi}^2_{t-1}, \pi_{t-1}, e)\, \tilde{\pi}_{t-1}(\hat{\pi}^2_{t-1})$. -/
def jointInstMutualInfo1 (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  ∑' πhat₂ : PMF M₂,
    (jointBeliefPrivate2Marginal πtilde πhat₂).toReal *
      instMutualInfo1 Q πhat₂ (jointBeliefMarginal πtilde) e

/-- **Instantaneous mutual information function $\tilde{i}_2(\tilde{\pi}_{t-1}, e_t)$**
(Lemma 2, Equation (29b), line 534):
$\tilde{i}_2(\tilde{\pi}_{t-1}, e) = \sum_{\hat{\pi}^1_{t-1}}
i_2(\hat{\pi}^1_{t-1}, \pi_{t-1}, e)\, \tilde{\pi}_{t-1}(\hat{\pi}^1_{t-1})$. -/
def jointInstMutualInfo2 (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  ∑' πhat₁ : PMF M₁,
    (jointBeliefPrivate1Marginal πtilde πhat₁).toReal *
      instMutualInfo2 Q πhat₁ (jointBeliefMarginal πtilde) e

/-- **Instantaneous mutual information function $\tilde{i}_3(\tilde{\pi}_{t-1}, e_t)$**
(Lemma 2, Equation (29c), line 535):
$\tilde{i}_3(\tilde{\pi}_{t-1}, e) = i_3(\pi_{t-1}, e)$. -/
def jointInstMutualInfo3 (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  instMutualInfo3 Q (jointBeliefMarginal πtilde) e

/-- **Weighted instantaneous reward $\tilde{i}(\tilde{\pi}_{t-1}, e_t; \underline{\lambda})$**
(Lemma 2, line 538 & Theorem 1, Equation (31a)):
$\lambda_1 \tilde{i}_1(\tilde{\pi}_{t-1}, e_t) + \lambda_2 \tilde{i}_2(\tilde{\pi}_{t-1}, e_t) +
\lambda_3 \tilde{i}_3(\tilde{\pi}_{t-1}, e_t)$. -/
def jointInstWeightedMutualInfo (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  lam.lam₁ * jointInstMutualInfo1 Q πtilde e +
    lam.lam₂ * jointInstMutualInfo2 Q πtilde e +
    lam.lam₃ * jointInstMutualInfo3 Q πtilde e

/-- Definitional unfolding of `jointInstWeightedMutualInfo`. -/
lemma jointInstWeightedMutualInfo_def (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstWeightedMutualInfo Q lam πtilde e =
      lam.lam₁ * jointInstMutualInfo1 Q πtilde e +
        lam.lam₂ * jointInstMutualInfo2 Q πtilde e +
        lam.lam₃ * jointInstMutualInfo3 Q πtilde e := by rfl

omit [Fintype M₂] in
/-- Definitional unfolding of `jointInstMutualInfo1`. -/
lemma jointInstMutualInfo1_def (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo1 Q πtilde e =
      ∑' πhat₂ : PMF M₂, (jointBeliefPrivate2Marginal πtilde πhat₂).toReal *
        instMutualInfo1 Q πhat₂ (jointBeliefMarginal πtilde) e := by rfl

omit [Fintype M₁] in
/-- Definitional unfolding of `jointInstMutualInfo2`. -/
lemma jointInstMutualInfo2_def (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo2 Q πtilde e =
      ∑' πhat₁ : PMF M₁, (jointBeliefPrivate1Marginal πtilde πhat₁).toReal *
        instMutualInfo2 Q πhat₁ (jointBeliefMarginal πtilde) e := by rfl

omit [Fintype M₁] [Fintype M₂] in
/-- Definitional unfolding of `jointInstMutualInfo3`. -/
lemma jointInstMutualInfo3_def (Q : DiscreteMAC X₁ X₂ Y) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo3 Q πtilde e = instMutualInfo3 Q (jointBeliefMarginal πtilde) e := by rfl

private lemma tsum_pmf_map_toReal_mul {α β : Type*} [Fintype α] (p : PMF α) (f : α → β)
    (g : β → ℝ) :
    (∑' b : β, ((p.map f) b).toReal * g b) = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hfibre : ∀ b : β,
      ((p.map f) b).toReal * g b =
        ∑ a : α, if b = f a then (p a).toReal * g (f a) else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum fun a _ ↦ by
        split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top],
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h : b = f a <;> simp [h]
  simp_rw [hfibre]
  exact (hasSum_sum fun a (_ : a ∈ Finset.univ) ↦
    hasSum_ite_eq (f a) ((p a).toReal * g (f a))).tsum_eq

/-- Evaluation of $\tilde{i}_1$ on a Dirac-factored joint belief `diracJointBelief π η`:
$\tilde{i}_1(\mathrm{diracJointBelief}(\pi, \eta), e) =
\sum_m \pi(m)\, i_1(\eta(m)^2, \pi, e)$. -/
theorem jointInstMutualInfo1_diracJointBelief (Q : DiscreteMAC X₁ X₂ Y)
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo1 Q (diracJointBelief π η) e =
      ∑ m : M₁ × M₂, (π m).toReal * instMutualInfo1 Q (η m).2 π e := by
  rw [jointInstMutualInfo1, jointBeliefPrivate2Marginal_diracJointBelief,
    jointBeliefMarginal_diracJointBelief]
  exact tsum_pmf_map_toReal_mul π (fun m ↦ (η m).2) (fun πhat₂ ↦ instMutualInfo1 Q πhat₂ π e)

/-- Evaluation of $\tilde{i}_2$ on a Dirac-factored joint belief `diracJointBelief π η`:
$\tilde{i}_2(\mathrm{diracJointBelief}(\pi, \eta), e) =
\sum_m \pi(m)\, i_2(\eta(m)^1, \pi, e)$. -/
theorem jointInstMutualInfo2_diracJointBelief (Q : DiscreteMAC X₁ X₂ Y)
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo2 Q (diracJointBelief π η) e =
      ∑ m : M₁ × M₂, (π m).toReal * instMutualInfo2 Q (η m).1 π e := by
  rw [jointInstMutualInfo2, jointBeliefPrivate1Marginal_diracJointBelief,
    jointBeliefMarginal_diracJointBelief]
  exact tsum_pmf_map_toReal_mul π (fun m ↦ (η m).1) (fun πhat₁ ↦ instMutualInfo2 Q πhat₁ π e)

omit [Fintype M₁] [Fintype M₂] in
/-- Evaluation of $\tilde{i}_3$ on a Dirac-factored joint belief `diracJointBelief π η`:
$\tilde{i}_3(\mathrm{diracJointBelief}(\pi, \eta), e) = i_3(\pi, e)$. -/
@[simp, grind =]
theorem jointInstMutualInfo3_diracJointBelief (Q : DiscreteMAC X₁ X₂ Y)
    (π : PMF (M₁ × M₂)) (η : M₁ × M₂ → PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInstMutualInfo3 Q (diracJointBelief π η) e = instMutualInfo3 Q π e := by
  rw [jointInstMutualInfo3, jointBeliefMarginal_diracJointBelief]

/-- On a realization with constant private belief pair $\hat{\pi} = (\hat{\pi}^1, \hat{\pi}^2)$,
$\tilde{i}_1, \tilde{i}_2, \tilde{i}_3, \tilde{i}$ coincide with $i_1, i_2, i_3, i$ of Fact 2
(Lemma 2 proof, lines 530–553). -/
theorem jointInstMutualInfo_dirac_const (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π : PMF (M₁ × M₂)) (πhat : PrivateBeliefPair M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    let πtilde := diracJointBelief π (fun _ ↦ πhat)
    jointInstMutualInfo1 Q πtilde e = instMutualInfo1 Q πhat.2 π e ∧
      jointInstMutualInfo2 Q πtilde e = instMutualInfo2 Q πhat.1 π e ∧
      jointInstMutualInfo3 Q πtilde e = instMutualInfo3 Q π e ∧
      jointInstWeightedMutualInfo Q lam πtilde e =
        instWeightedMutualInfo Q lam π πhat e := by
  have hsum1 : (∑ m : M₁ × M₂, (π m).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun m _ ↦ π.apply_ne_top m,
      ← tsum_fintype (L := SummationFilter.unconditional _), π.tsum_coe, ENNReal.toReal_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jointInstMutualInfo1_diracJointBelief, ← Finset.sum_mul, hsum1, one_mul]
  · rw [jointInstMutualInfo2_diracJointBelief, ← Finset.sum_mul, hsum1, one_mul]
  · exact jointInstMutualInfo3_diracJointBelief Q π (fun _ ↦ πhat) e
  · rw [jointInstWeightedMutualInfo_def, instWeightedMutualInfo_def,
      jointInstMutualInfo1_diracJointBelief, jointInstMutualInfo2_diracJointBelief,
      jointInstMutualInfo3_diracJointBelief, ← Finset.sum_mul, ← Finset.sum_mul, hsum1, one_mul,
      one_mul]

/-- **Lemma 2 Policy Expectation Identity (, Equations (27a)–(30c),
lines 499–556)**:
for any distribution $P \in \mathrm{PMF}\,\Omega$ over joint belief realizations
$\tilde{\Pi}_{t-1} = \pi\mathrm{tildeRV}(\omega)$ and any Markovian common-agent policy
$\theta_t : \mathrm{JointBeliefState}\;M_1\;M_2 \to
\mathrm{PartialEncoderPair}\;M_1\;M_2\;X_1\;X_2$,
the expectation of $\tilde{i}(\tilde{\Pi}_{t-1}, E_t; \underline{\lambda})$ under the induced joint
distribution of $(\tilde{\Pi}_{t-1}, E_t)$ (Equations (28a)–(28b), lines 514–520, where
$\mathbb{P}^\theta(e_t \mid \tilde{\pi}_{t-1}) = \mathbf{1}_{\theta_t[\tilde{\pi}_{t-1}]}(e_t)$)
equals the $\underline{\lambda}$-weighted combination of the expectations of
$\tilde{i}_1(\tilde{\Pi}_{t-1}, \theta_t[\tilde{\Pi}_{t-1}])$,
$\tilde{i}_2(\tilde{\Pi}_{t-1}, \theta_t[\tilde{\Pi}_{t-1}])$, and
$\tilde{i}_3(\tilde{\Pi}_{t-1}, \theta_t[\tilde{\Pi}_{t-1}])$. -/
theorem lemma2_expected_jointInstMutualInfo {Ω : Type*} [Fintype Ω]
    [DecidableEq M₁] [DecidableEq M₂] [DecidableEq X₁] [DecidableEq X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (P : PMF Ω) (πtildeRV : Ω → JointBeliefState M₁ M₂)
    (θ : JointBeliefState M₁ M₂ → PartialEncoderPair M₁ M₂ X₁ X₂) :
    (∑ ω : Ω, (P ω).toReal *
      ∑ e : PartialEncoderPair M₁ M₂ X₁ X₂,
        (if e = θ (πtildeRV ω) then (1 : ℝ) else 0) *
          jointInstWeightedMutualInfo Q lam (πtildeRV ω) e) =
      lam.lam₁ *
          (∑ ω : Ω, (P ω).toReal * jointInstMutualInfo1 Q (πtildeRV ω) (θ (πtildeRV ω))) +
        lam.lam₂ *
          (∑ ω : Ω, (P ω).toReal * jointInstMutualInfo2 Q (πtildeRV ω) (θ (πtildeRV ω))) +
        lam.lam₃ *
          (∑ ω : Ω, (P ω).toReal * jointInstMutualInfo3 Q (πtildeRV ω) (θ (πtildeRV ω))) := by
  classical
  have hinner : ∀ ω : Ω,
      (∑ e : PartialEncoderPair M₁ M₂ X₁ X₂,
        (if e = θ (πtildeRV ω) then (1 : ℝ) else 0) *
          jointInstWeightedMutualInfo Q lam (πtildeRV ω) e) =
      jointInstWeightedMutualInfo Q lam (πtildeRV ω) (θ (πtildeRV ω)) := fun ω ↦ by
    rw [Finset.sum_eq_single (θ (πtildeRV ω))]
    · rw [ite_eq_left rfl, one_mul]
    · intro e _ he; rw [ite_eq_right he, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hinner, jointInstWeightedMutualInfo_def, mul_add, Finset.sum_add_distrib,
    mul_left_comm ((P _).toReal), ← Finset.mul_sum]

/-- **Lemma 2 Equations (27a) & (30a) (, `main.tex:505, 545`)**:
under a product prior $\pi_0(m^1, m^2) = \hat{\pi}^1_0(m^1)\, \hat{\pi}^2_0(m^2)$, the step
conditional mutual information $I(X^1_t; Y_t \mid X^2_{1:t}, Y_{1:t-1})$ equals the expectation of
$\tilde{i}_1(\tilde{\Pi}_{t-1}, E_t)$ over the rolled-out joint belief
$\tilde{\Pi}_{t-1} = \mathrm{rolloutJointBelief}\;Q\;\tilde{\pi}_0\;f_1'\;f_2'\;y_{1:t-1}$. -/
theorem lemma2_step_condMutualInfo1_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      X₁ Y (X₂ × ((Fin t → X₂) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
      (fun ω ↦ (f₂ (Fin.last t) ω.1.2 (Fin.init ω.2),
        (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2))) P =
    ∑ y : Fin t → Y,
      (schemeOutputPMF Q π₀ f₁' f₂' y).toReal *
        jointInstMutualInfo1 Q
          (rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁' f₂' y)
          (stepEncoderPair f₁ f₂ y) := by
  intro f₁' f₂' P
  rw [fact2_step_condMutualInfo1_eq Q π₀ πhat₀ hπ₀ f₁ f₂, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [f₁', f₂']
  by_cases hy : schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) y = 0
  · simp_rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, hy, zero_mul,
      ENNReal.toReal_zero, zero_mul]
    exact Finset.sum_const_zero
  · rw [rolloutJointBelief_diracJointBelief_of_ne_zero Q π₀ πhat₀ _ _ hy,
      jointInstMutualInfo1_diracJointBelief, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, ENNReal.toReal_mul, mul_assoc]

/-- **Lemma 2 Equations (27b) & (30b) (, `main.tex:506, 547`)**:
under a product prior $\pi_0(m^1, m^2) = \hat{\pi}^1_0(m^1)\, \hat{\pi}^2_0(m^2)$, the step
conditional mutual information $I(X^2_t; Y_t \mid X^1_{1:t}, Y_{1:t-1})$ equals the expectation of
$\tilde{i}_2(\tilde{\Pi}_{t-1}, E_t)$ over the rolled-out joint belief
$\tilde{\Pi}_{t-1} = \mathrm{rolloutJointBelief}\;Q\;\tilde{\pi}_0\;f_1'\;f_2'\;y_{1:t-1}$. -/
theorem lemma2_step_condMutualInfo2_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      X₂ Y (X₁ × ((Fin t → X₁) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
      (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2),
        (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2))) P =
    ∑ y : Fin t → Y,
      (schemeOutputPMF Q π₀ f₁' f₂' y).toReal *
        jointInstMutualInfo2 Q
          (rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁' f₂' y)
          (stepEncoderPair f₁ f₂ y) := by
  intro f₁' f₂' P
  rw [fact2_step_condMutualInfo2_eq Q π₀ πhat₀ hπ₀ f₁ f₂, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [f₁', f₂']
  by_cases hy : schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) y = 0
  · simp_rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, hy, zero_mul,
      ENNReal.toReal_zero, zero_mul]
    exact Finset.sum_const_zero
  · rw [rolloutJointBelief_diracJointBelief_of_ne_zero Q π₀ πhat₀ _ _ hy,
      jointInstMutualInfo2_diracJointBelief, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, ENNReal.toReal_mul, mul_assoc]

/-- **Lemma 2 Equations (27c) & (30c) (, `main.tex:507, 549`)**:
the step conditional mutual information $I(X^1_t, X^2_t; Y_t \mid Y_{1:t-1})$ equals the
expectation of $\tilde{i}_3(\tilde{\Pi}_{t-1}, E_t)$ over the rolled-out joint belief
$\tilde{\Pi}_{t-1} = \mathrm{rolloutJointBelief}\;Q\;\tilde{\pi}_0\;f_1'\;f_2'\;y_{1:t-1}$. -/
theorem lemma2_step_condMutualInfo3_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      (X₁ × X₂) Y (Fin t → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)))
      (fun ω ↦ ω.2 (Fin.last t)) (fun ω ↦ Fin.init ω.2) P =
    ∑ y : Fin t → Y,
      (schemeOutputPMF Q π₀ f₁' f₂' y).toReal *
        jointInstMutualInfo3 Q
          (rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁' f₂' y)
          (stepEncoderPair f₁ f₂ y) := by
  intro f₁' f₂' P
  rw [fact2_step_condMutualInfo3_eq Q π₀ f₁ f₂, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only
  rw [jointInstMutualInfo3, jointBeliefMarginal_rolloutJointBelief,
    jointBeliefMarginal_diracJointBelief, ← Finset.sum_mul]; congr 1
  have hsum1 : (∑ m : M₁ × M₂, (rolloutCommonBelief Q π₀ f₁' f₂' y m).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun m _ ↦ (rolloutCommonBelief Q π₀ f₁' f₂' y).apply_ne_top m,
      ← tsum_fintype (L := SummationFilter.unconditional _),
      (rolloutCommonBelief Q π₀ f₁' f₂' y).tsum_coe, ENNReal.toReal_one]
  simp_rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, ENNReal.toReal_mul]
  rw [← Finset.mul_sum, hsum1, mul_one]

/-- **Lemma 2 Weighted Step Conditional Mutual Information Identity (,
`main.tex:499-556`)**:
under a product prior $\pi_0(m^1, m^2) = \hat{\pi}^1_0(m^1)\, \hat{\pi}^2_0(m^2)$, the
$\underline{\lambda}$-weighted step conditional mutual information equals the expectation of
$\tilde{i}(\tilde{\Pi}_{t-1}, E_t; \underline{\lambda})$ over the rolled-out joint belief
$\tilde{\Pi}_{t-1} = \mathrm{rolloutJointBelief}\;Q\;\tilde{\pi}_0\;f_1'\;f_2'\;y_{1:t-1}$. -/
theorem lemma2_step_weighted_condMutualInfo_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    lam.lam₁ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          X₁ Y (X₂ × ((Fin t → X₂) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
          (fun ω ↦ (f₂ (Fin.last t) ω.1.2 (Fin.init ω.2),
            (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2))) P +
      lam.lam₂ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          X₂ Y (X₁ × ((Fin t → X₁) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
          (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2),
            (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2))) P +
      lam.lam₃ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          (X₁ × X₂) Y (Fin t → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)))
          (fun ω ↦ ω.2 (Fin.last t)) (fun ω ↦ Fin.init ω.2) P =
    ∑ y : Fin t → Y,
      (schemeOutputPMF Q π₀ f₁' f₂' y).toReal *
        jointInstWeightedMutualInfo Q lam
          (rolloutJointBelief Q (diracJointBelief π₀ (fun _ ↦ πhat₀)) f₁' f₂' y)
          (stepEncoderPair f₁ f₂ y) := by
  intro f₁' f₂' P
  rw [lemma2_step_condMutualInfo1_eq Q π₀ πhat₀ hπ₀ f₁ f₂,
    lemma2_step_condMutualInfo2_eq Q π₀ πhat₀ hπ₀ f₁ f₂,
    lemma2_step_condMutualInfo3_eq Q π₀ πhat₀ f₁ f₂,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [jointInstWeightedMutualInfo_def]; ring

end Lemma2InstantaneousMutualInfo

/-! ### Theorem 1: Dynamic program on $\tilde{\pi}$ for DM-MAC-NF capacity (Eqs. (31a)–(31b)) -/

section Theorem1DynamicProgram
variable {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]
  [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- One-step Bellman action-value operator on the joint belief state $\tilde{\pi}$ (right-hand side
of Equation (31b), lines 582–583):
$\tilde{i}(\tilde{\pi}, e; \underline{\lambda}) +
\sum_{y, m^1, m^2} \pi(m^1, m^2)\, Q(y \mid e^1(m^1), e^2(m^2))\,
V(\tilde{F}(\tilde{\pi}, e, y))$. -/
def jointCapacityQValue (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (Vnext : JointBeliefState M₁ M₂ → ℝ) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  jointInstWeightedMutualInfo Q lam πtilde e +
    ∑ y : Y, ∑ m : M₁ × M₂,
      (jointBeliefMarginal πtilde m).toReal * (Q (e.1 m.1, e.2 m.2) y).toReal *
        Vnext (jointBeliefUpdate Q πtilde e y)

/-- Definitional unfolding of `jointCapacityQValue`. -/
lemma jointCapacityQValue_def (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (Vnext : JointBeliefState M₁ M₂ → ℝ) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointCapacityQValue Q lam Vnext πtilde e =
      jointInstWeightedMutualInfo Q lam πtilde e +
        ∑ y : Y, ∑ m : M₁ × M₂,
          (jointBeliefMarginal πtilde m).toReal * (Q (e.1 m.1, e.2 m.2) y).toReal *
            Vnext (jointBeliefUpdate Q πtilde e y) := by rfl

/-- **Equivalence of Equations (31a) and (31b) in Theorem 1** (lines 581–583):
$\tilde{i}(\tilde{\pi}, e; \underline{\lambda}) +
\sum_{y, m^1, m^2} \pi(m^1, m^2)\, Q(y \mid e^1(m^1), e^2(m^2))\,
V(\tilde{F}(\tilde{\pi}, e, y)) =
\tilde{i}(\tilde{\pi}, e; \underline{\lambda}) +
\sum_y \mathbb{P}(Y = y \mid \pi, e)\, V(\tilde{F}(\tilde{\pi}, e, y))$. -/
theorem jointCapacityQValue_eq_expectation (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (Vnext : JointBeliefState M₁ M₂ → ℝ) (πtilde : JointBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointCapacityQValue Q lam Vnext πtilde e =
      jointInstWeightedMutualInfo Q lam πtilde e +
        ∑ y : Y, (commonObsPMF Q (jointBeliefMarginal πtilde) e y).toReal *
          Vnext (jointBeliefUpdate Q πtilde e y) := by
  rw [jointCapacityQValue_def]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, commonObsPMF_apply, commonObsProb_def,
    ENNReal.toReal_sum fun m _ ↦ commonBeliefNum_ne_top Q (jointBeliefMarginal πtilde) e y m]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [commonBeliefNum_def, ENNReal.toReal_mul, mul_comm]

/-- Horizon-$n$ sequence of Markov policies on the joint belief state $\tilde{\pi}_t$: at each step
with $k$ steps remaining, selects a partial encoding pair $e = \theta_k[\tilde{\pi}]$. -/
abbrev JointMarkovPolicy (M₁ M₂ X₁ X₂ : Type*) (n : ℕ) : Type _ :=
  Fin n → JointBeliefState M₁ M₂ → PartialEncoderPair M₁ M₂ X₁ X₂

/-- Cumulative $n$-step expected directed-information reward
$\sum_{t=1}^n \mathbb{E}^\theta[\tilde{i}(\tilde{\Pi}_{t-1}, E_t; \underline{\lambda})]$
plus expected terminal value $\mathbb{E}^\theta[V_{\mathrm{term}}(\tilde{\Pi}_n)]$ under a
horizon-$n$ Markov policy $\theta$ starting from $\tilde{\pi}_0$ (Equation (22),
, line 441). -/
def jointPolicyTotalReward (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (Vterm : JointBeliefState M₁ M₂ → ℝ) :
    ∀ {n : ℕ}, JointMarkovPolicy M₁ M₂ X₁ X₂ n → JointBeliefState M₁ M₂ → ℝ
  | 0, _, πtilde₀ => Vterm πtilde₀
  | k + 1, θ, πtilde₀ =>
      let e₀ := θ 0 πtilde₀
      let θTail : JointMarkovPolicy M₁ M₂ X₁ X₂ k := fun t ↦ θ t.succ
      jointCapacityQValue Q lam (jointPolicyTotalReward Q lam Vterm θTail) πtilde₀ e₀

/-- Average $n$-step expected directed-information reward
$I_n(\underline{\lambda}; \theta) = \frac{1}{n} \sum_{t=1}^n
\mathbb{E}^\theta[\tilde{i}(\tilde{\Pi}_{t-1}, E_t; \underline{\lambda})]$ (Equations (22)–(23),
lines 441–447). -/
def jointPolicyAverageReward (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) {n : ℕ}
    (θ : JointMarkovPolicy M₁ M₂ X₁ X₂ n) (πtilde₀ : JointBeliefState M₁ M₂) : ℝ :=
  (jointPolicyTotalReward Q lam (fun _ ↦ 0) θ πtilde₀) / (n : ℝ)

variable [DecidableEq M₁] [DecidableEq M₂]

/-- **Theorem 1 Finite-Horizon Backward Bellman Dynamic Program** on $\tilde{\pi}$ (lines 559–586):
value function $V_k(\tilde{\pi})$ with $k$ steps remaining. -/
def jointCapacityBellmanValue [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ℕ → JointBeliefState M₁ M₂ → ℝ
  | 0, _ => 0
  | k + 1, πtilde =>
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
          jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e)

/-- Base case $k = 0$ of `jointCapacityBellmanValue`. -/
@[simp, grind =]
theorem jointCapacityBellmanValue_zero [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (πtilde : JointBeliefState M₁ M₂) :
    jointCapacityBellmanValue Q lam 0 πtilde = 0 := by rfl

/-- Backward Bellman step of `jointCapacityBellmanValue` ($k + 1$ steps remaining). -/
@[simp, grind =]
theorem jointCapacityBellmanValue_succ [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (k : ℕ)
    (πtilde : JointBeliefState M₁ M₂) :
    jointCapacityBellmanValue Q lam (k + 1) πtilde =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
          jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e) := by rfl

/-- Pointwise Bellman upper bound for `jointCapacityBellmanValue`. -/
theorem le_jointCapacityBellmanValue_succ [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (k : ℕ)
    (πtilde : JointBeliefState M₁ M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e ≤
      jointCapacityBellmanValue Q lam (k + 1) πtilde :=
  Finset.le_sup'
    (fun e' : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
      jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e')
    (Finset.mem_univ e)

/-- Optimal Markovian action selector $\theta^*_{k+1}[\tilde{\pi}] \in
\arg\max_e \mathrm{jointCapacityQValue}(Q, \underline{\lambda}, V_k, \tilde{\pi}, e)$
for Theorem 1 (line 591). -/
def jointOptimalAction [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (k : ℕ)
    (πtilde : JointBeliefState M₁ M₂) : PartialEncoderPair M₁ M₂ X₁ X₂ :=
  (Finset.univ.exists_max_image
    (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
      jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e)
    Finset.univ_nonempty).choose

/-- `jointOptimalAction Q lam k πtilde` attains `jointCapacityBellmanValue Q lam (k + 1) πtilde`. -/
@[simp]
theorem jointCapacityQValue_jointOptimalAction [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) (k : ℕ)
    (πtilde : JointBeliefState M₁ M₂) :
    jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde
        (jointOptimalAction Q lam k πtilde) =
      jointCapacityBellmanValue Q lam (k + 1) πtilde := by
  have hspec := (Finset.univ.exists_max_image
    (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
      jointCapacityQValue Q lam (jointCapacityBellmanValue Q lam k) πtilde e)
    Finset.univ_nonempty).choose_spec
  exact le_antisymm
    (le_jointCapacityBellmanValue_succ Q lam k πtilde (jointOptimalAction Q lam k πtilde))
    (Finset.sup'_le Finset.univ_nonempty _ fun e he ↦ hspec.2 e he)

/-- Horizon-$n$ optimal Markov policy $\theta^* : \mathrm{JointMarkovPolicy}\;M_1\;M_2\;X_1\;X_2\;n$
constructed from `jointOptimalAction`. -/
def jointOptimalPolicy [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ), JointMarkovPolicy M₁ M₂ X₁ X₂ n
  | 0 => fun t ↦ Fin.elim0 t
  | k + 1 => Fin.cases (jointOptimalAction Q lam k) (jointOptimalPolicy Q lam k)

/-- **Theorem 1 Finite-Horizon Optimality Upper Bound**: for every horizon-$n$ Markov policy
$\theta$ and initial joint belief $\tilde{\pi}_0$,
`jointPolicyTotalReward Q lam (fun _ ↦ 0) θ πtilde₀ ≤
jointCapacityBellmanValue Q lam n πtilde₀`. -/
theorem jointPolicyTotalReward_le_jointCapacityBellmanValue [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ) (θ : JointMarkovPolicy M₁ M₂ X₁ X₂ n) (πtilde₀ : JointBeliefState M₁ M₂),
      jointPolicyTotalReward Q lam (fun _ ↦ 0) θ πtilde₀ ≤
        jointCapacityBellmanValue Q lam n πtilde₀
  | 0, _, _ => le_rfl
  | k + 1, θ, πtilde₀ => by
      dsimp [jointPolicyTotalReward]
      refine (le_trans ?_ (le_jointCapacityBellmanValue_succ Q lam k πtilde₀ (θ 0 πtilde₀)))
      rw [jointCapacityQValue_eq_expectation, jointCapacityQValue_eq_expectation]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact jointPolicyTotalReward_le_jointCapacityBellmanValue Q lam k (fun t ↦ θ t.succ)
        (jointBeliefUpdate Q πtilde₀ (θ 0 πtilde₀) y)

/-- **Theorem 1 Finite-Horizon Optimality Attainment**: the deterministic Markov policy
`jointOptimalPolicy Q lam n` achieves `jointCapacityBellmanValue Q lam n πtilde₀`. -/
theorem jointPolicyTotalReward_jointOptimalPolicy [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ) (πtilde₀ : JointBeliefState M₁ M₂),
      jointPolicyTotalReward Q lam (fun _ ↦ 0) (jointOptimalPolicy Q lam n) πtilde₀ =
        jointCapacityBellmanValue Q lam n πtilde₀
  | 0, _ => rfl
  | k + 1, πtilde₀ => by
      unfold jointPolicyTotalReward; dsimp only
      have h0 : jointOptimalPolicy Q lam (k + 1) 0 πtilde₀ =
          jointOptimalAction Q lam k πtilde₀ := rfl
      have htail : (fun t : Fin k ↦ jointOptimalPolicy Q lam (k + 1) t.succ) =
          (jointOptimalPolicy Q lam k : JointMarkovPolicy M₁ M₂ X₁ X₂ k) := rfl
      have ih : jointPolicyTotalReward Q lam (fun _ ↦ 0) (jointOptimalPolicy Q lam k) =
          jointCapacityBellmanValue Q lam k :=
        funext (jointPolicyTotalReward_jointOptimalPolicy Q lam k)
      rw [h0, htail, ih, jointCapacityQValue_jointOptimalAction]

/-- **Theorem 1 Infinite-Horizon Average-Reward Bellman Optimality Equation**
(Equations (31a)–(31b), , lines 579–586):
a pair $(J, V)$ consisting of an average capacity gain $J \in \mathbb{R}$ and a differential value
function $V : \mathrm{JointBeliefState}\;M_1\;M_2 \to \mathbb{R}$ satisfies the dynamic program of
Theorem 1 if for every $\tilde{\pi}$,
$$J + V(\tilde{\pi}) = \max_e \left\{\tilde{i}(\tilde{\pi}, e; \underline{\lambda}) +
\sum_{y, m^1, m^2} \pi(m^1, m^2)\, Q(y \mid e^1(m^1), e^2(m^2))\,
V(\tilde{F}(\tilde{\pi}, e, y))\right\}.$$ -/
@[expose] def IsJointAverageRewardBellmanSolution [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (J : ℝ) (V : JointBeliefState M₁ M₂ → ℝ) : Prop :=
  ∀ πtilde : JointBeliefState M₁ M₂,
    J + V πtilde =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦ jointCapacityQValue Q lam V πtilde e)

end Theorem1DynamicProgram

/-! ### Section IV.A & Theorem 2: Simplification, Factored DP, and Counterexample on `Fin 2` -/

section Section4ASimplificationAndTheorem2
variable {M₁ M₂ X₁ X₂ Y : Type*} [Fintype M₁] [Fintype M₂]
  [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- **Theorem 2 as stated in Equation (33) (lines 606–618)**, parameterized by a belief
reconstruction map $\sigma : \mathrm{PMF}(M_1 \times M_2) \to \mathrm{JointBeliefState}\;M_1\;M_2$:
$$J + V(\pi) = \max_e \mathbb{E}[\tilde{i}(\sigma(\pi), e; \underline{\lambda}) +
V(F(\pi, e, Y)) \mid \pi, e].$$ -/
@[expose] def IsReducedAverageRewardBellmanSolution [DecidableEq M₁] [DecidableEq M₂]
    [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (σ : PMF (M₁ × M₂) → JointBeliefState M₁ M₂)
    (J : ℝ) (V : PMF (M₁ × M₂) → ℝ) : Prop :=
  ∀ π : PMF (M₁ × M₂),
    J + V π =
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
          jointInstWeightedMutualInfo Q lam (σ π) e +
            ∑ y : Y, (commonObsPMF Q π e y).toReal * V (commonBeliefUpdate Q π e y))

/-- **Sharp Repaired Factored Belief State $(\pi_t, \eta_t)$ for Section IV.A**:
pairs the common belief $\pi_t \in \mathrm{PMF}(M_1 \times M_2)$ with the deterministic
message-conditioned private belief profile
$\eta_t : M_1 \times M_2 \to \mathrm{PMF}\,M_1 \times \mathrm{PMF}\,M_2$ from Equation (32c) &
line 600, avoiding the infinite-dimensional distribution space
$\mathcal{P}(\mathcal{M} \times \mathcal{P}(\mathcal{M}^1) \times \mathcal{P}(\mathcal{M}^2))$
without losing history dependence of $\hat{\pi}_t$. -/
abbrev FactoredBeliefState (M₁ M₂ : Type*) : Type _ :=
  PMF (M₁ × M₂) × (M₁ × M₂ → PrivateBeliefPair M₁ M₂)

/-- Embedding a `FactoredBeliefState` $(\pi, \eta)$ into `JointBeliefState M₁ M₂` via
$\tilde{\pi}(m, \hat{\pi}) = \pi(m)\, \delta_{\eta(m)}(\hat{\pi})$. -/
@[expose] def factoredToJointBelief (s : FactoredBeliefState M₁ M₂) : JointBeliefState M₁ M₂ :=
  diracJointBelief s.1 s.2

/-- One-step Bayes update of a `FactoredBeliefState` $(\pi, \eta)$ under partial encoder pair $e$
and observation $y$: updates $\pi$ via $F(\pi, e, y)$ and $\eta$ via
$\mathrm{privateProfileUpdate}(\eta, e)$. -/
def factoredBeliefUpdate (Q : DiscreteMAC X₁ X₂ Y) (s : FactoredBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) : FactoredBeliefState M₁ M₂ :=
  (commonBeliefUpdate Q s.1 e y, privateProfileUpdate s.2 e)

/-- One-step Bellman action-value function on `FactoredBeliefState M₁ M₂` (the sharp repaired form
of Equation (33), Section IV.A). -/
def factoredCapacityQValue (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (Vnext : FactoredBeliefState M₁ M₂ → ℝ) (s : FactoredBeliefState M₁ M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  jointInstWeightedMutualInfo Q lam (factoredToJointBelief s) e +
    ∑ y : Y, (commonObsPMF Q s.1 e y).toReal * Vnext (factoredBeliefUpdate Q s e y)

/-- Finite-horizon backward Bellman value function on `FactoredBeliefState M₁ M₂`. -/
def factoredCapacityBellmanValue [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ℕ → FactoredBeliefState M₁ M₂ → ℝ
  | 0, _ => 0
  | k + 1, s =>
      Finset.univ.sup' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
          factoredCapacityQValue Q lam (factoredCapacityBellmanValue Q lam k) s e)

/-- **Exact Equivariance of the Factored State Reduction (Section IV.A Sharp Repair)**:
for every factored state $s = (\pi, \eta)$ and horizon $n$,
`factoredCapacityBellmanValue Q lam n s =
jointCapacityBellmanValue Q lam n (factoredToJointBelief s)`. -/
theorem factoredCapacityBellmanValue_eq_jointCapacityBellmanValue
    [DecidableEq M₁] [DecidableEq M₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights) :
    ∀ (n : ℕ) (s : FactoredBeliefState M₁ M₂),
      factoredCapacityBellmanValue Q lam n s =
        jointCapacityBellmanValue Q lam n (factoredToJointBelief s)
  | 0, _ => rfl
  | k + 1, s => by
      dsimp [factoredCapacityBellmanValue, jointCapacityBellmanValue]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun e _ ↦ ?_
      rw [factoredCapacityQValue, jointCapacityQValue_eq_expectation]
      unfold factoredToJointBelief; rw [jointBeliefMarginal_diracJointBelief]; congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : commonObsProb Q s.1 e y = 0
      · rw [commonObsPMF_apply, hy, ENNReal.toReal_zero, zero_mul, zero_mul]
      · rw [factoredCapacityBellmanValue_eq_jointCapacityBellmanValue Q lam k,
          factoredBeliefUpdate, factoredToJointBelief,
          jointBeliefUpdate_diracJointBelief_of_ne_zero Q s.1 s.2 e hy]

end Section4ASimplificationAndTheorem2

/-! ### Section IV.A Counterexample on `Fin 2` and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndNonVacuity

/-- Uniform `PMF` on `Fin 2`: assigns probability $1/2$ to `0` and $1/2$ to `1`. -/
def uniformFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- Evaluating `uniformFin2PMF` at any `b : Fin 2` gives `2⁻¹`. -/
@[simp, grind =]
theorem uniformFin2PMF_apply (b : Fin 2) : uniformFin2PMF b = 2⁻¹ := by rfl

/-- Uniform prior `PMF` on `Fin 2 × Fin 2`: assigns probability $1/4$ to each of the $4$ message
pairs $(m^1, m^2) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def uniformPairFin2PMF : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 × Fin 2 ↦ (4⁻¹ : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one, ENNReal.inv_two_add_inv_two])

/-- Evaluating `uniformPairFin2PMF` at any `m : Fin 2 × Fin 2` gives `4⁻¹`. -/
@[simp, grind =]
theorem uniformPairFin2PMF_apply (m : Fin 2 × Fin 2) : uniformPairFin2PMF m = 4⁻¹ := by rfl

/-- Canonical initial joint belief $\tilde{\pi}_0$ on `Fin 2 × Fin 2` with independent uniform
message priors $\pi_0 = \mathrm{Unif}(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)$ and
$\hat{\pi}^1_0 = \hat{\pi}^2_0 = \mathrm{Unif}(\mathrm{Fin}\,2)$. -/
@[expose] def initialJointBeliefFin2 : JointBeliefState (Fin 2) (Fin 2) :=
  diracJointBelief uniformPairFin2PMF (fun _ ↦ (uniformFin2PMF, uniformFin2PMF))

/-- Definitional unfolding of `initialJointBeliefFin2`. -/
lemma initialJointBeliefFin2_eq :
    initialJointBeliefFin2 =
      diracJointBelief uniformPairFin2PMF (fun _ ↦ (uniformFin2PMF, uniformFin2PMF)) := by rfl

/-- Concrete non-degenerate binary multiple-access channel
`counterexampleMAC : DiscreteMAC (Fin 2) (Fin 2) (Fin 2)`:
- When $x_2 = 0$, the output is uniform on `Fin 2` (`uniformFin2PMF`).
- When $x_2 = 1$, the output noiselessly transmits $x_1$ (`PMF.pure x₁`, achieving $1$ bit per
  channel use). -/
def counterexampleMAC : DiscreteMAC (Fin 2) (Fin 2) (Fin 2) :=
  fun x ↦ if x.2 = 0 then uniformFin2PMF else PMF.pure x.1

/-- Evaluating `counterexampleMAC` at `x : Fin 2 × Fin 2`. -/
@[grind =]
theorem counterexampleMAC_apply (x : Fin 2 × Fin 2) :
    counterexampleMAC x = if x.2 = 0 then uniformFin2PMF else PMF.pure x.1 := by rfl

/-- Evaluating `counterexampleMAC` when user 2 transmits `0` gives `uniformFin2PMF`. -/
@[simp, grind =]
theorem counterexampleMAC_zero (x₁ : Fin 2) :
    counterexampleMAC (x₁, 0) = uniformFin2PMF := by rfl

/-- Evaluating `counterexampleMAC` when user 2 transmits `1` gives `PMF.pure x₁`. -/
@[simp, grind =]
theorem counterexampleMAC_one (x₁ : Fin 2) :
    counterexampleMAC (x₁, 1) = PMF.pure x₁ := by rfl

/-- Partial encoder pair $e^{(A)} = (\mathrm{const}_0, \mathrm{const}_0)$ on `Fin 2`. -/
def encoderPairConst0 : PartialEncoderPair (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  (fun _ ↦ 0, fun _ ↦ 0)

/-- Partial encoder pair $e^{(B)} = (\mathrm{id}, \mathrm{const}_0)$ on `Fin 2`. -/
def encoderPairId1Const0 : PartialEncoderPair (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  (id, fun _ ↦ 0)

/-- Under both $e^{(A)}$ and $e^{(B)}$, observation $y = 0$ has positive probability $1/2$. -/
theorem commonObsProb_counterexampleMAC_eq_half :
    commonObsProb counterexampleMAC uniformPairFin2PMF encoderPairConst0 0 = 2⁻¹ ∧
      commonObsProb counterexampleMAC uniformPairFin2PMF encoderPairId1Const0 0 = 2⁻¹ := by
  have hsum4 : ∑ _m : Fin 2 × Fin 2, (2⁻¹ : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [← Finset.mul_sum]
    have h1 : ∑ _m : Fin 2 × Fin 2, (4⁻¹ : ℝ≥0∞) = 1 := by
      simpa [tsum_fintype (L := SummationFilter.unconditional _)] using uniformPairFin2PMF.tsum_coe
    rw [h1, mul_one]
  refine ⟨?_, ?_⟩ <;> {
    rw [commonObsProb_def]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans hsum4
  }

/-- **Section IV.A Erratum Counterexample (`errata_sec4A_not_injective_marginal`)**:
On the non-degenerate binary MAC `counterexampleMAC` starting from the canonical uniform prior
`initialJointBeliefFin2`, the two valid partial encoder pairs `encoderPairConst0` and
`encoderPairId1Const0` upon observing $y_1 = 0$ (which occurs with probability $1/2 > 0$ under
both) produce:
1. The **exact same** updated common belief
   $\pi_1^{(A)} = F(\pi_0, e^{(A)}, 0) = F(\pi_0, e^{(B)}, 0) = \pi_1^{(B)} = \pi_0$,
2. Yet **distinct** updated joint beliefs
   $\tilde{\pi}_1^{(A)} = \tilde{F}(\tilde{\pi}_0, e^{(A)}, 0) \neq
   \tilde{F}(\tilde{\pi}_0, e^{(B)}, 0) = \tilde{\pi}_1^{(B)}$.

Consequently, there does not exist a policy- or history-independent bijection (or function)
$\sigma : \pi_t \mapsto \tilde{\pi}_t$ recovering $\tilde{\pi}_t$ from $\pi_t$ alone as claimed in
Section IV.A (lines 594, 600, 604, 613). -/
theorem errata_sec4A_not_injective_marginal :
    let πtilde₁A := jointBeliefUpdate counterexampleMAC initialJointBeliefFin2 encoderPairConst0 0
    let πtilde₁B :=
      jointBeliefUpdate counterexampleMAC initialJointBeliefFin2 encoderPairId1Const0 0
    commonObsProb counterexampleMAC (jointBeliefMarginal initialJointBeliefFin2)
        encoderPairConst0 0 ≠ 0 ∧
      commonObsProb counterexampleMAC (jointBeliefMarginal initialJointBeliefFin2)
        encoderPairId1Const0 0 ≠ 0 ∧
      jointBeliefMarginal πtilde₁A = jointBeliefMarginal πtilde₁B ∧
      πtilde₁A ≠ πtilde₁B := by
  intro πtilde₁A πtilde₁B
  have hmarg0 : jointBeliefMarginal initialJointBeliefFin2 = uniformPairFin2PMF :=
    jointBeliefMarginal_diracJointBelief _ _
  have hobsA : commonObsProb counterexampleMAC uniformPairFin2PMF encoderPairConst0 0 = 2⁻¹ :=
    commonObsProb_counterexampleMAC_eq_half.1
  have hobsB : commonObsProb counterexampleMAC uniformPairFin2PMF encoderPairId1Const0 0 = 2⁻¹ :=
    commonObsProb_counterexampleMAC_eq_half.2
  have hne2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have hyA : commonObsProb counterexampleMAC (jointBeliefMarginal initialJointBeliefFin2)
      encoderPairConst0 0 ≠ 0 := by rw [hmarg0, hobsA]; exact hne2
  have hyB : commonObsProb counterexampleMAC (jointBeliefMarginal initialJointBeliefFin2)
      encoderPairId1Const0 0 ≠ 0 := by rw [hmarg0, hobsB]; exact hne2
  refine ⟨hyA, hyB, ?_, ?_⟩
  · rw [jointBeliefMarginal_jointBeliefUpdate, jointBeliefMarginal_jointBeliefUpdate, hmarg0]
    ext m
    rw [commonBeliefUpdate_apply_of_ne_zero _ _ _ (hobsA ▸ hne2) m,
      commonBeliefUpdate_apply_of_ne_zero _ _ _ (hobsB ▸ hne2) m]
    simp [counterexampleMAC, encoderPairConst0, encoderPairId1Const0]
  · intro hEq
    have hval := congrArg (fun p : JointBeliefState (Fin 2) (Fin 2) ↦
      p ((0, 0), (uniformFin2PMF, uniformFin2PMF))) hEq
    dsimp [πtilde₁A, πtilde₁B, initialJointBeliefFin2] at hval
    rw [jointBeliefUpdate_diracJointBelief_of_ne_zero _ _ _ _ (hobsA ▸ hne2),
      jointBeliefUpdate_diracJointBelief_of_ne_zero _ _ _ _ (hobsB ▸ hne2)] at hval
    have hprofA : privateProfileUpdate (fun _ : Fin 2 × Fin 2 ↦ (uniformFin2PMF, uniformFin2PMF))
        encoderPairConst0 (0, 0) = (uniformFin2PMF, uniformFin2PMF) := by
      dsimp [privateProfileUpdate, privatePairStep, encoderPairConst0]
      ext b <;> {
        have hfib : privateFiberProb uniformFin2PMF (fun _ : Fin 2 ↦ (0 : Fin 2)) 0 = 1 := by
          rw [privateFiberProb_def, Fin.sum_univ_two, privateBeliefNum_def, privateBeliefNum_def]
          simp [uniformFin2PMF_apply, ENNReal.inv_two_add_inv_two]
        have hfib_ne : privateFiberProb uniformFin2PMF (fun _ : Fin 2 ↦ (0 : Fin 2)) 0 ≠ 0 := by
          rw [hfib]; exact one_ne_zero
        rw [privateBeliefUpdate_def, dite_eq_left hfib_ne, PMF.ofFintype_apply, hfib, div_one,
          privateBeliefNum_def, ite_eq_left rfl]
      }
    have hprofB : (privateProfileUpdate (fun _ : Fin 2 × Fin 2 ↦ (uniformFin2PMF, uniformFin2PMF))
        encoderPairId1Const0 (0, 0)).1 ≠ uniformFin2PMF := by
      intro h1
      have h1_at_1 := congrArg (fun p : PMF (Fin 2) ↦ p 1) h1
      dsimp [privateProfileUpdate, privatePairStep, encoderPairId1Const0] at h1_at_1
      have hfib : privateFiberProb uniformFin2PMF id (0 : Fin 2) = 2⁻¹ := by
        rw [privateFiberProb_def, Fin.sum_univ_two, privateBeliefNum_def, privateBeliefNum_def]
        simp [uniformFin2PMF_apply]
      have hfib_ne : privateFiberProb uniformFin2PMF id (0 : Fin 2) ≠ 0 := by
        rw [hfib]; exact hne2
      rw [privateBeliefUpdate_def, dite_eq_left hfib_ne, PMF.ofFintype_apply,
        privateBeliefNum_def] at h1_at_1
      have h10 : id (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h10, ENNReal.zero_div] at h1_at_1
      exact hne2 h1_at_1.symm
    have hneB : (uniformFin2PMF, uniformFin2PMF) ≠
        privateProfileUpdate (fun _ : Fin 2 × Fin 2 ↦ (uniformFin2PMF, uniformFin2PMF))
          encoderPairId1Const0 (0, 0) :=
      fun h ↦ hprofB (Prod.ext_iff.mp h).1.symm
    rw [diracJointBelief_apply, Set.indicator_of_mem hprofA.symm,
      diracJointBelief_apply_of_ne _ _ _ _ hneB] at hval
    have hposA : commonBeliefUpdate counterexampleMAC uniformPairFin2PMF
        encoderPairConst0 0 (0, 0) ≠ 0 := by
      rw [commonBeliefUpdate_apply_of_ne_zero _ _ _ (hobsA ▸ hne2) (0, 0),
        ← commonObsProb_eq_sum, hobsA]
      simp [counterexampleMAC, encoderPairConst0, uniformFin2PMF_apply, uniformPairFin2PMF_apply]
    exact hposA hval

/-- **Intended-Domain Non-Vacuity Witness for the DM-MAC-NF Dynamic Program**:
on the concrete non-degenerate binary MAC `counterexampleMAC` with sum-rate weights
$\underline{\lambda} = (0, 0, 1)$ (`lam₁ = 0, lam₂ = 0, lam₃ = 1`) and initial belief
`initialJointBeliefFin2`, the 1-step Bellman value
`jointCapacityBellmanValue counterexampleMAC ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩ 1
initialJointBeliefFin2` is strictly positive ($> 0$), and the DSAHT Bellman optimal error
probability `dsahtBellmanValue counterexampleMAC 1 uniformPairFin2PMF` equals the minimum error
probability `dsahtMinErrorProb counterexampleMAC uniformPairFin2PMF 1`. -/
theorem nonvacuity_counterexampleMAC_bellman :
    let lam : RateWeights := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
    0 < jointCapacityBellmanValue counterexampleMAC lam 1 initialJointBeliefFin2 ∧
      dsahtBellmanValue counterexampleMAC 1 uniformPairFin2PMF =
        dsahtMinErrorProb counterexampleMAC uniformPairFin2PMF 1 := by
  intro lam
  refine ⟨?_, dsahtBellmanValue_eq_dsahtMinErrorProb counterexampleMAC 1 uniformPairFin2PMF⟩
  let ePure : PartialEncoderPair (Fin 2) (Fin 2) (Fin 2) (Fin 2) := (id, fun _ ↦ 1)
  refine lt_of_lt_of_le ?_
    (le_jointCapacityBellmanValue_succ counterexampleMAC lam 0 initialJointBeliefFin2 ePure)
  rw [jointCapacityQValue_def]
  simp only [jointCapacityBellmanValue_zero, mul_zero, Finset.sum_const_zero, add_zero]
  dsimp [jointInstWeightedMutualInfo, lam]
  rw [zero_mul, zero_mul, one_mul, zero_add, zero_add,
    jointInstMutualInfo3, initialJointBeliefFin2, jointBeliefMarginal_diracJointBelief,
    instMutualInfo3_def, channelMutualInfo_def]
  set pIn := jointInputPMF uniformPairFin2PMF ePure
  have h44 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hpIn : ∀ x : Fin 2 × Fin 2, pIn x = if x.2 = 1 then 2⁻¹ else 0 := fun x ↦ by
    dsimp [pIn]
    rw [jointInputPMF_def, PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases x with ⟨x₁, x₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> simp [ePure, uniformPairFin2PMF, h44]
  have hout : channelOutputPMF pIn counterexampleMAC = uniformFin2PMF := by
    ext y
    rw [channelOutputPMF_apply_fintype, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [hpIn]; fin_cases y <;> simp [counterexampleMAC, uniformFin2PMF]
  have hH1 : pmfShannonEntropyReal (channelOutputPMF pIn counterexampleMAC) = Real.log 2 := by
    rw [hout, pmfShannonEntropyReal_def, Fin.sum_univ_two]
    simp [uniformFin2PMF_apply, Real.negMulLog, Real.log_inv]; ring
  have hH2 : (∑ x : Fin 2 × Fin 2,
      (pIn x).toReal * pmfShannonEntropyReal (counterexampleMAC x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases x with ⟨x₁, x₂⟩
    by_cases hx₂ : x₂ = 0
    · subst hx₂
      have h0 : pIn (x₁, 0) = 0 := by rw [hpIn]; rfl
      rw [h0, ENNReal.toReal_zero, zero_mul]
    · have hpure : counterexampleMAC (x₁, x₂) = PMF.pure x₁ := by
        dsimp [counterexampleMAC]; exact ite_eq_right hx₂
      rw [hpure, pmfShannonEntropyReal_pure, mul_zero]
  rw [hH1, hH2, sub_zero, div_self (Real.log_pos one_lt_two).ne']; exact zero_lt_one

end CounterexampleAndNonVacuity

end Papers.arxiv_2202_02320
