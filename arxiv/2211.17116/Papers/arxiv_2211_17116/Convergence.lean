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

public import Papers.arxiv_2211_17116.PolicyImprovementError
public import Papers.arxiv_2211_17116.LocalizedTD

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Localized Policy Iteration and High-Probability Global Convergence

This module formalizes the multi-epoch Localized Policy Iteration (LPI) algorithm (`alg:SVI`),
finite trajectory prefixes and single-epoch Markov path pushforwards, parameterized
$(\sigma, \nu', \mu)$-exact policy evaluation (`def:beta-hop-state-aggregation-policy-eva`)
together with its realization by $\beta$-hop Localized TD(0), and the main high-probability
geometric convergence theorem (`thm:convergence_svi`) in both general-$\mu$ and explicit
`Real.logb 2` (`muLPI`) forms under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.PrefixTraj`, `Papers.arxiv_2211_17116.prefixTraj`,
  `Papers.arxiv_2211_17116.extendPrefixTraj`,
  `Papers.arxiv_2211_17116.NetworkMDP.betaHopTD_congr_local`,
  `Papers.arxiv_2211_17116.NetworkMDP.epochTrajLaw`,
  `Papers.arxiv_2211_17116.NetworkMDP.epochPrefixPMF`: finite $(T + 1)$-step state-action
  trajectory prefixes, locality congruence of `betaHopTD`, and single-epoch trajectory laws.
* `Papers.arxiv_2211_17116.PolicyEvalSubroutine`,
  `Papers.arxiv_2211_17116.NetworkMDP.IsExactPolicyEval`,
  `Papers.arxiv_2211_17116.NetworkMDP.IsSigmaNuMuExactPolicyEval`,
  `Papers.arxiv_2211_17116.NetworkMDP.betaHopTDSubroutine`,
  `Papers.arxiv_2211_17116.NetworkMDP.exists_isExactPolicyEval_betaHopTD`:
  $(\sigma, \nu', \mu)$-exact policy evaluation interface and its $\beta$-hop Localized TD(0)
  instantiation.
* `Papers.arxiv_2211_17116.EpochTraces`, `Papers.arxiv_2211_17116.lpiPolicy`,
  `Papers.arxiv_2211_17116.NetworkMDP.lpiTracePMF`: adaptive multi-epoch LPI policy updates and
  joint multi-epoch trajectory distribution (`alg:SVI`).
* `Papers.arxiv_2211_17116.lpiBeta`, `Papers.arxiv_2211_17116.muLPI`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_svi`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_svi_logb`: high-probability global
  convergence of Localized Policy Iteration (`thm:convergence_svi`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 3.2: `PrefixTraj`, `EpochTraces`,
  `lpiPolicy`, `NetworkMDP.lpiTracePMF`.
* Section 4.1,
  proved in Section 6.3: `NetworkMDP.IsExactPolicyEval`,
  `NetworkMDP.exists_isExactPolicyEval_betaHopTD`, `NetworkMDP.thm_convergence_svi`,
  `NetworkMDP.thm_convergence_svi_logb`.

## Formalization Notes

*  and  omit the
  localization condition $\kappa \le \beta$ (`IsKappaHopPolicy G β ζ`) needed by $\beta$-hop
  localized policy evaluation (`thm_beta_hop_policy_evaluation`) and when $c_{\mathrm{pe}}$ is
  small; `IsExactPolicyEval` assumes `IsKappaHopPolicy G β ζ`, `thm_convergence_svi` assumes
  `κ ≤ β`, and `lpiBeta` takes `max κ ⌈...⌉₊`.
*  inherits the repaired decay constant
  $\nu'_{\mathrm{rep}} = \bar{r}\frac{4 - \gamma}{4 - 5\gamma}$ (`nuPrimeRep`), both row-sum and
  column-sum bounds on $M.\mathrm{transTVMat}$, and strict inequality
  $40 \nu'_{\mathrm{rep}} \mathcal{A}_{\max}^2 e < \tau$ in `thm_convergence_svi_logb` so
  $\mu > 0$.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2211_17116

section TrajectoryPrefixAndEpochLaw

/-- Finite $(T + 1)$-step global state-action trajectory prefix
$(s(0), a(0)), \dots, (s(T), a(T))$. -/
abbrev PrefixTraj {V : Type*} (S A : V → Type*) (T : ℕ) : Type _ :=
  Fin (T + 1) → JointState S × JointAction A

/-- Restriction of an infinite state-action path `x` to its first `T + 1` steps. -/
def prefixTraj {V : Type*} {S A : V → Type*} (T : ℕ)
    (x : ℕ → JointState S × JointAction A) : PrefixTraj S A T :=
  fun t ↦ x t.1

lemma prefixTraj_def {V : Type*} {S A : V → Type*} (T : ℕ)
    (x : ℕ → JointState S × JointAction A) :
    prefixTraj T x = fun t ↦ x t.1 := by
  rfl

@[simp, grind =]
lemma prefixTraj_apply {V : Type*} {S A : V → Type*} (T : ℕ)
    (x : ℕ → JointState S × JointAction A) (t : Fin (T + 1)) :
    prefixTraj T x t = x t.1 := by
  rfl

/-- Canonical infinite extension of a finite prefix `w : PrefixTraj S A T` by repeating `w T`
for steps `t > T`. -/
def extendPrefixTraj {V : Type*} {S A : V → Type*} (T : ℕ)
    (w : PrefixTraj S A T) : ℕ → JointState S × JointAction A :=
  fun t ↦ if ht : t < T + 1 then w ⟨t, ht⟩ else w ⟨T, Nat.lt_succ_self T⟩

lemma extendPrefixTraj_def {V : Type*} {S A : V → Type*} (T : ℕ)
    (w : PrefixTraj S A T) :
    extendPrefixTraj T w =
      fun t ↦ if ht : t < T + 1 then w ⟨t, ht⟩ else w ⟨T, Nat.lt_succ_self T⟩ := by
  rfl

@[simp, grind =]
lemma prefixTraj_extendPrefixTraj {V : Type*} {S A : V → Type*} (T : ℕ)
    (w : PrefixTraj S A T) :
    prefixTraj T (extendPrefixTraj T w) = w := by
  funext ⟨t, ht⟩
  rw [prefixTraj_apply, extendPrefixTraj_def]
  dsimp only
  split_ifs
  rfl

lemma extendPrefixTraj_apply_of_le {V : Type*} {S A : V → Type*} (T : ℕ)
    (x : ℕ → JointState S × JointAction A) {t : ℕ} (ht : t ≤ T) :
    extendPrefixTraj T (prefixTraj T x) t = x t := by
  rw [extendPrefixTraj_def]
  dsimp only
  split_ifs with ht'
  · rfl
  · omega

/-- Locality congruence for `betaHopTDValueIter`: agent $i$'s $\beta$-hop TD iterate at step $t$
depends only on the $\beta$-hop local trajectory observations up to step $t$ and agent $i$'s
$\beta$-hop lifted policy. -/
lemma NetworkMDP.betaHopTDValueIter_congr_local {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (β : ℕ) (i : V) (τ : ℝ) {ζ₁ ζ₂ : Policy V S A} (α : ℕ → ℝ)
    {x y : ℕ → JointState S × JointAction A} {t : ℕ}
    (hxy : ∀ k ≤ t, betaHopProj G S A β i (x k) = betaHopProj G S A β i (y k))
    (hζ : betaHopLocPolicy G β i ζ₁ = betaHopLocPolicy G β i ζ₂) :
    M.betaHopTDValueIter β i τ ζ₁ α x t = M.betaHopTDValueIter β i τ ζ₂ α y t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun k hk ↦ hxy k (Nat.le_succ_of_le hk)
    have h0 := hxy t (Nat.le_succ t)
    have h1 := hxy (t + 1) le_rfl
    ext z_loc
    rw [M.betaHopTDValueIter_succ, M.betaHopTDValueIter_succ, h0, h1, ih',
      M.betaHopTDStep_def, M.betaHopTDStep_def, M.tdEffReward_def, M.tdEffReward_def, hζ]

/-- Locality congruence for `betaHopTD` (`alg:beta-hop-TD-0`). -/
theorem NetworkMDP.betaHopTD_congr_local {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (β : ℕ) (i : V) (τ : ℝ) {ζ₁ ζ₂ : Policy V S A} (α : ℕ → ℝ)
    {x y : ℕ → JointState S × JointAction A} {T : ℕ}
    (hxy : ∀ k ≤ T, betaHopProj G S A β i (x k) = betaHopProj G S A β i (y k))
    (hζ : betaHopLocPolicy G β i ζ₁ = betaHopLocPolicy G β i ζ₂) :
    M.betaHopTD β i τ ζ₁ α x T = M.betaHopTD β i τ ζ₂ α y T := by
  ext z_loc
  rw [M.betaHopTD_def, M.betaHopTD_def, M.betaHopTDValueIter_congr_local β i τ α hxy hζ, hζ]

/-- Prefix congruence for `betaHopTDValueIter` along trajectories agreeing on `{0, ..., t}`. -/
lemma NetworkMDP.betaHopTDValueIter_congr_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    {x y : ℕ → JointState S × JointAction A} {t : ℕ} (hxy : ∀ k ≤ t, x k = y k) :
    M.betaHopTDValueIter β i τ ζ α x t = M.betaHopTDValueIter β i τ ζ α y t :=
  M.betaHopTDValueIter_congr_local β i τ α (fun k hk ↦ congrArg (betaHopProj G S A β i) (hxy k hk))
    rfl

/-- Prefix congruence for `betaHopTD` along trajectories agreeing on `{0, ..., T}`. -/
lemma NetworkMDP.betaHopTD_congr_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)
    (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    {x y : ℕ → JointState S × JointAction A} {T : ℕ} (hxy : ∀ k ≤ T, x k = y k) :
    M.betaHopTD β i τ ζ α x T = M.betaHopTD β i τ ζ α y T :=
  M.betaHopTD_congr_local β i τ α (fun k hk ↦ congrArg (betaHopProj G S A β i) (hxy k hk)) rfl

/-- Initial joint state-action distribution $s(0) \sim \rho$, $a(0) \sim \zeta(\cdot \mid s(0))$
at the start of an LPI epoch (`alg:SVI`, Lines 2 and 4). -/
noncomputable def initStateActionPMF {V : Type*} [Fintype V] {S A : V → Type*}
    [∀ k, Fintype (A k)] (ρ : PMF (JointState S)) (ζ : Policy V S A) :
    PMF (JointState S × JointAction A) :=
  ρ.bind fun s ↦ (jointPolicyDist ζ s).map fun a ↦ (s, a)

lemma initStateActionPMF_def {V : Type*} [Fintype V] {S A : V → Type*}
    [∀ k, Fintype (A k)] (ρ : PMF (JointState S)) (ζ : Policy V S A) :
    initStateActionPMF ρ ζ = ρ.bind fun s ↦ (jointPolicyDist ζ s).map fun a ↦ (s, a) := by
  rfl

/-- Infinite-horizon Markov trajectory law of a single LPI epoch starting from
`initStateActionPMF ρ ζ` under policy `ζ`. -/
noncomputable def NetworkMDP.epochTrajLaw {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) :
    Measure (ℕ → JointState S × JointAction A) :=
  markovChainLaw (initStateActionPMF ρ ζ).toMeasure
    (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))

lemma NetworkMDP.epochTrajLaw_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) :
    M.epochTrajLaw ρ ζ = markovChainLaw (initStateActionPMF ρ ζ).toMeasure
      (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ)) := by
  rfl

private lemma measurableSet_prefixTraj_eq {V : Type*} {S A : V → Type*}
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (T : ℕ) (w : PrefixTraj S A T) :
    MeasurableSet {x : ℕ → JointState S × JointAction A | prefixTraj T x = w} := by
  have heq : {x : ℕ → JointState S × JointAction A | prefixTraj T x = w} =
      ⋂ t : Fin (T + 1), (fun x : ℕ → JointState S × JointAction A ↦ x t.1) ⁻¹' {w t} := by
    ext x
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun t ↦ (measurable_pi_apply t.1) (measurableSet_singleton (w t))

private lemma sum_measureReal_prefixTraj_filter {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (μlaw : Measure (ℕ → JointState S × JointAction A)) [IsFiniteMeasure μlaw]
    (T : ℕ) (P : PrefixTraj S A T → Prop) [DecidablePred P] :
    (∑ w ∈ Finset.univ.filter P, μlaw.real {x | prefixTraj T x = w}) =
      μlaw.real {x | P (prefixTraj T x)} := by
  have hbiU : (⋃ w ∈ Finset.univ.filter P, {x : ℕ → JointState S × JointAction A |
        prefixTraj T x = w}) = {x | P (prefixTraj T x)} := by
    ext x
    simp
  rw [← hbiU, ← measureReal_biUnion_finset]
  · intro w₁ _ w₂ _ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  · intro w _
    exact measurableSet_prefixTraj_eq T w

private lemma isProbDist_epochPrefixProb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) (T : ℕ) :
    IsProbDist (fun w : PrefixTraj S A T ↦
      (M.epochTrajLaw ρ ζ).real {x | prefixTraj T x = w}) := by
  have : IsProbabilityMeasure (M.epochTrajLaw ρ ζ) := by
    rw [M.epochTrajLaw_def]
    infer_instance
  refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have h := sum_measureReal_prefixTraj_filter (M.epochTrajLaw ρ ζ) T (fun _ ↦ True)
  simpa [measureReal_def] using h

/-- Probability mass function of the $(T + 1)$-step trajectory prefix observed during a single
epoch of `alg:SVI` under initial state distribution `ρ` and policy `ζ`. -/
noncomputable def NetworkMDP.epochPrefixPMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) (T : ℕ) :
    PMF (PrefixTraj S A T) :=
  (isProbDist_epochPrefixProb M ρ ζ T).toPMF

@[simp, grind =]
lemma NetworkMDP.toReal_epochPrefixPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) (T : ℕ)
    (w : PrefixTraj S A T) :
    (M.epochPrefixPMF ρ ζ T w).toReal =
      (M.epochTrajLaw ρ ζ).real {x | prefixTraj T x = w} := by
  change ((isProbDist_epochPrefixProb M ρ ζ T).toPMF w).toReal = _
  exact IsProbDist.toReal_toPMF_apply _ w

lemma NetworkMDP.sum_epochPrefixPMF_filter_eq_measureReal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (ζ : Policy V S A) (T : ℕ)
    (P : PrefixTraj S A T → Prop) [DecidablePred P] :
    (∑ w ∈ Finset.univ.filter P, (M.epochPrefixPMF ρ ζ T w).toReal) =
      (M.epochTrajLaw ρ ζ).real {x | P (prefixTraj T x)} := by
  have : IsProbabilityMeasure (M.epochTrajLaw ρ ζ) := by
    rw [M.epochTrajLaw_def]
    infer_instance
  simp_rw [M.toReal_epochPrefixPMF_apply]
  exact sum_measureReal_prefixTraj_filter (M.epochTrajLaw ρ ζ) T P

end TrajectoryPrefixAndEpochLaw

section PolicyEvalSubroutineExactness

/-- Signature of a policy-evaluation subroutine (`\policyevaluation` in `alg:SVI`, Line 6) mapping
a truncation radius $\beta$, trajectory horizon $T$, current policy $\zeta$, and observed
$(T + 1)$-step trajectory prefix to each agent's $\beta$-hop local $Q$-estimate. -/
abbrev PolicyEvalSubroutine {V : Type*} (G : SimpleGraph V) (S A : V → Type*) : Type _ :=
  ∀ (β T : ℕ), Policy V S A → PrefixTraj S A T →
    ∀ i : V, (BetaHopState G S β i × BetaHopAction G A β i) → ℝ

/-- Parameterized $(\sigma, \nu', \mu)$-exactness of a policy-evaluation subroutine `pe` with
explicit error constant `c_pe` and sample horizon `T_eval`
(`def:beta-hop-state-aggregation-policy-eva`, including $\beta$-hop policy localization
`IsKappaHopPolicy G β ζ`). -/
def NetworkMDP.IsExactPolicyEval {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (τ σ ν' μ : ℝ) (pe : PolicyEvalSubroutine G S A)
    (c_pe : ℝ → ℝ) (T_eval : ℝ → ℕ → ℕ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 1 → 0 ≤ c_pe δ ∧
    ∀ (β : ℕ) {ζ : Policy V S A},
      IsPolicySigmaRegular σ ζ → IsKappaHopPolicy G β ζ →
      IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) →
      ∀ (T : ℕ), T_eval δ β ≤ T →
      ∀ (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν],
        1 - δ ≤ (markovChainLaw ν
          (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
          {x : ℕ → JointState S × JointAction A |
            ∀ (i : V) (s : JointState S) (a : JointAction A),
              |M.localQFn i τ ζ s a -
                pe β T ζ (prefixTraj T x) i (betaHopProj G S A β i (s, a))| ≤
                c_pe δ / ((β : ℝ) + 1) ^ μ}

@[simp, grind =]
lemma NetworkMDP.isExactPolicyEval_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (τ σ ν' μ : ℝ) (pe : PolicyEvalSubroutine G S A)
    (c_pe : ℝ → ℝ) (T_eval : ℝ → ℕ → ℕ) :
    M.IsExactPolicyEval τ σ ν' μ pe c_pe T_eval ↔
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → 0 ≤ c_pe δ ∧
        ∀ (β : ℕ) {ζ : Policy V S A},
          IsPolicySigmaRegular σ ζ → IsKappaHopPolicy G β ζ →
          IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) →
          ∀ (T : ℕ), T_eval δ β ≤ T →
          ∀ (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν],
            1 - δ ≤ (markovChainLaw ν
              (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
              {x : ℕ → JointState S × JointAction A |
                ∀ (i : V) (s : JointState S) (a : JointAction A),
                  |M.localQFn i τ ζ s a -
                    pe β T ζ (prefixTraj T x) i (betaHopProj G S A β i (s, a))| ≤
                    c_pe δ / ((β : ℝ) + 1) ^ μ} := by
  rfl

/-- Existential $(\sigma, \nu', \mu)$-exactness predicate for a policy-evaluation subroutine
(`def:beta-hop-state-aggregation-policy-eva`). -/
def NetworkMDP.IsSigmaNuMuExactPolicyEval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (τ σ ν' μ : ℝ) (pe : PolicyEvalSubroutine G S A) : Prop :=
  ∃ c_pe T_eval, M.IsExactPolicyEval τ σ ν' μ pe c_pe T_eval

@[simp, grind =]
lemma NetworkMDP.isSigmaNuMuExactPolicyEval_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (τ σ ν' μ : ℝ) (pe : PolicyEvalSubroutine G S A) :
    M.IsSigmaNuMuExactPolicyEval τ σ ν' μ pe ↔
      ∃ c_pe T_eval, M.IsExactPolicyEval τ σ ν' μ pe c_pe T_eval := by
  rfl

/-- $\beta$-hop Localized TD(0) packaged as a `PolicyEvalSubroutine` over $(T + 1)$-step trajectory
prefixes using polynomial step size `betaHopTDStepSizeSeq`. -/
noncomputable def NetworkMDP.betaHopTDSubroutine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (K₂ σ τ : ℝ) : PolicyEvalSubroutine G S A :=
  fun β T ζ w i z_loc ↦
    M.betaHopTD β i τ ζ (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
      (extendPrefixTraj T w) T z_loc

lemma NetworkMDP.betaHopTDSubroutine_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (K₂ σ τ : ℝ) :
    M.betaHopTDSubroutine K₂ σ τ =
      fun β T ζ w i z_loc ↦
        M.betaHopTD β i τ ζ (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
          (extendPrefixTraj T w) T z_loc := by
  rfl

@[simp, grind =]
lemma NetworkMDP.betaHopTDSubroutine_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [DecidableEq (JointState S)]
    (M : NetworkMDP V G S A) (K₂ σ τ : ℝ) (β T : ℕ) (ζ : Policy V S A) (w : PrefixTraj S A T)
    (i : V) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.betaHopTDSubroutine K₂ σ τ β T ζ w i z_loc =
      M.betaHopTD β i τ ζ (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
        (extendPrefixTraj T w) T z_loc := by
  rfl

/-- Realization of `IsExactPolicyEval` by `M.betaHopTDSubroutine`
(`thm:beta-hop-policy-evaluation`): under `HasExplorativeBasePolicy M`, there exist mixing
parameters $K_1 > 0$ and $K_2 \ge 1$ depending only on $(M, \sigma)$ such that
`M.betaHopTDSubroutine K₂ σ τ` is $(\sigma, \nu', \mu)$-exact with constant
$c_{\mathrm{pe}} = \frac{2\nu'}{1 - \gamma}$ and explicit horizon
`M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ β) β τ ν' μ δ`. -/
theorem NetworkMDP.exists_isExactPolicyEval_betaHopTD {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} (hσ : 0 ≤ σ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ {ν' : ℝ}, 0 < ν' → ∀ (μ : ℝ),
        M.IsExactPolicyEval τ σ ν' μ (M.betaHopTDSubroutine K₂ σ τ)
          (fun _ ↦ 2 * ν' / (1 - M.γ))
          (fun δ β ↦ M.betaHopTDEvalBound K₁ K₂ (M.xiMix σ β) β τ ν' μ δ) := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hmix_all, hξ_all⟩ := M.stateAction_geometric_mixing hMC hσ
  refine ⟨K₁, hK₁, K₂, hK₂, fun {ν'} hν' μ ↦ ?_⟩
  rw [M.isExactPolicyEval_iff]
  intro δ hδ0 hδ1
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  refine ⟨div_nonneg (by positivity) h1g.le, fun β {ζ} hζ hζ_loc hQ T hT ν _ ↦ ?_⟩
  obtain ⟨hξ_pos, hξ_le⟩ := hξ_all β
  have htd := M.thm_beta_hop_policy_evaluation_of_mixing hMC hσ hτ hK₁ hK₂ hξ_pos β hζ hζ_loc
    (hmix_all ζ hζ).2.2.2.2.2.2.1 (hξ_le ζ hζ) hν' hQ hδ0 hδ1 hT ν
  have heq : {x : ℕ → JointState S × JointAction A |
        ∀ (i : V) (s : JointState S) (a : JointAction A),
          |M.localQFn i τ ζ s a -
            M.betaHopTDSubroutine K₂ σ τ β T ζ (prefixTraj T x) i
              (betaHopProj G S A β i (s, a))| ≤
            (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} =
      {x : ℕ → JointState S × JointAction A |
        ∀ (i : V) (s : JointState S) (a : JointAction A),
          |M.localQFn i τ ζ s a -
            M.betaHopTD β i τ ζ
              (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
              x T (betaHopProj G S A β i (s, a))| ≤
            (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} := by
    ext x
    refine forall_congr' fun i ↦ forall_congr' fun s ↦ forall_congr' fun a ↦ ?_
    rw [M.betaHopTDSubroutine_apply, M.betaHopTD_congr_le β i τ ζ _
      (fun k hk ↦ extendPrefixTraj_apply_of_le T x hk)]
  rwa [heq]

/-- Existential wrapper showing `M.betaHopTDSubroutine K₂ σ τ` satisfies
`IsSigmaNuMuExactPolicyEval`. -/
theorem NetworkMDP.exists_isSigmaNuMuExactPolicyEval_betaHopTD {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)]
    [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} (hσ : 0 ≤ σ) {τ : ℝ} (hτ : 0 ≤ τ) {ν' : ℝ} (hν' : 0 < ν') (μ : ℝ) :
    ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      M.IsSigmaNuMuExactPolicyEval τ σ ν' μ (M.betaHopTDSubroutine K₂ σ τ) := by
  obtain ⟨_, -, K₂, hK₂, hexact⟩ := M.exists_isExactPolicyEval_betaHopTD hMC hσ hτ
  exact ⟨K₂, hK₂, _, _, hexact hν' μ⟩

end PolicyEvalSubroutineExactness

section AdaptiveMultiEpochLPI

/-- Finite multi-epoch trace carrier recording the observed $(T + 1)$-step trajectory prefixes
across epochs $0, \dots, m - 1$ of `alg:SVI`. -/
@[expose] def EpochTraces {V : Type*} (S A : V → Type*) (T : ℕ) : ℕ → Type _
  | 0 => PUnit
  | m + 1 => EpochTraces S A T m × PrefixTraj S A T

instance instFintypeEpochTraces {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] (T : ℕ) :
    ∀ m : ℕ, Fintype (EpochTraces S A T m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m + 1 => @instFintypeProd _ _ (instFintypeEpochTraces T m) inferInstance

instance instDecidableEqEpochTraces {V : Type*} {S A : V → Type*}
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)] (T : ℕ) :
    ∀ m : ℕ, DecidableEq (EpochTraces S A T m)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | m + 1 => @instDecidableEqProd _ _ (instDecidableEqEpochTraces T m) inferInstance

instance instNonemptyEpochTraces {V : Type*} {S A : V → Type*}
    [∀ k, Nonempty (S k)] [∀ k, Nonempty (A k)] (T : ℕ) :
    ∀ m : ℕ, Nonempty (EpochTraces S A T m)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | m + 1 => @instNonemptyProd _ _ (instNonemptyEpochTraces T m) inferInstance

instance instMeasurableSpaceEpochTraces {V : Type*} {S A : V → Type*}
    [MeasurableSpace (JointState S × JointAction A)] (T : ℕ) :
    ∀ m : ℕ, MeasurableSpace (EpochTraces S A T m)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | m + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceEpochTraces T m) inferInstance

instance instMeasurableSingletonClassEpochTraces {V : Type*} {S A : V → Type*}
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)] (T : ℕ) :
    ∀ m : ℕ, MeasurableSingletonClass (EpochTraces S A T m)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit)
  | m + 1 => @Prod.instMeasurableSingletonClass _ _
      (instMeasurableSpaceEpochTraces T m) inferInstance
      (instMeasurableSingletonClassEpochTraces T m) inferInstance

/-- Policy iterate $\hat{\zeta}^m$ produced by `alg:SVI` after $m$ epochs along trace `tr`,
starting from `uniformPolicy V S A` and applying `p_max + 1` steps of localized multiplicative
weights (`locMWIter`) at each epoch. -/
noncomputable def lpiPolicy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (pe : PolicyEvalSubroutine G S A) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (τ η : ℝ) (p_max T : ℕ) : ∀ m : ℕ, EpochTraces S A T m → Policy V S A
  | 0, _ => uniformPolicy V S A
  | m + 1, (tr, w) =>
      let ζ_m := lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr
      locMWIter G β κ s₀ a₀ τ η (pe β T ζ_m w) (uniformPolicy V S A) (p_max + 1)

@[simp, grind =]
lemma lpiPolicy_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (pe : PolicyEvalSubroutine G S A) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (τ η : ℝ) (p_max T : ℕ) (u : EpochTraces S A T 0) :
    lpiPolicy G pe β κ s₀ a₀ τ η p_max T 0 u = uniformPolicy V S A := by
  rfl

@[simp, grind =]
lemma lpiPolicy_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (pe : PolicyEvalSubroutine G S A) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (τ η : ℝ) (p_max T m : ℕ) (tr : EpochTraces S A T m) (w : PrefixTraj S A T) :
    lpiPolicy G pe β κ s₀ a₀ τ η p_max T (m + 1) (tr, w) =
      locMWIter G β κ s₀ a₀ τ η
        (pe β T (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr) w)
        (uniformPolicy V S A) (p_max + 1) := by
  rfl

/-- Every `lpiPolicy` iterate is a $\kappa$-hop localized policy. -/
lemma isKappaHopPolicy_lpiPolicy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (pe : PolicyEvalSubroutine G S A) (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A)
    (τ η : ℝ) (p_max T : ℕ) :
    ∀ (m : ℕ) (tr : EpochTraces S A T m),
      IsKappaHopPolicy G κ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr)
  | 0, _ => isKappaHopPolicy_uniformPolicy G κ
  | m + 1, (tr, w) => by
      rw [lpiPolicy_succ]
      exact isKappaHopPolicy_locMWIter G β κ s₀ a₀ τ η _
        (isKappaHopPolicy_uniformPolicy G κ) (p_max + 1)

/-- Adaptive joint probability mass function of the $m$-epoch trajectory trace generated by
`alg:SVI`, where epoch $m$ rolls out `lpiPolicy ... m tr` from initial state law `ρ`. -/
noncomputable def NetworkMDP.lpiTracePMF {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ) (p_max T : ℕ) :
    ∀ m : ℕ, PMF (EpochTraces S A T m)
  | 0 => PMF.pure PUnit.unit
  | m + 1 =>
      (M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T m).bind fun tr ↦
        (M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr) T).map fun w ↦ (tr, w)

@[simp, grind =]
lemma NetworkMDP.lpiTracePMF_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ) (p_max T : ℕ) :
    M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T 0 = PMF.pure PUnit.unit := by
  rfl

lemma NetworkMDP.lpiTracePMF_succ_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ) (p_max T m : ℕ)
    (tr : EpochTraces S A T m) (w : PrefixTraj S A T) :
    M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T (m + 1) (tr, w) =
      ((M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T m).bind fun tr' ↦
        (M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr') T).map
          fun w' ↦ (tr', w')) (tr, w) := by
  rfl

@[simp, grind =]
lemma NetworkMDP.toReal_lpiTracePMF_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    (β κ : ℕ) (s₀ : JointState S) (a₀ : JointAction A) (τ η : ℝ) (p_max T m : ℕ)
    (tr : EpochTraces S A T m) (w : PrefixTraj S A T) :
    (M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T (m + 1) (tr, w)).toReal =
      (M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T m tr).toReal *
        (M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr) T w).toReal := by
  rw [M.lpiTracePMF_succ_apply, PMF.bind_apply, tsum_fintype]
  have hsum : (∑ tr' : EpochTraces S A T m,
        M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T m tr' *
          ((M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr') T).map
            (fun w' ↦ (tr', w')) (tr, w))) =
      M.lpiTracePMF ρ pe β κ s₀ a₀ τ η p_max T m tr *
        M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr) T w := by
    rw [Finset.sum_eq_single tr]
    · congr 1
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'
        split_ifs with h
        · exact absurd (Prod.mk.inj h).2.symm hw'
        · rfl
      · intro hw
        exact absurd (Finset.mem_univ w) hw
    · intro tr' _ htr'
      have h0 : ((M.epochPrefixPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ η p_max T m tr') T).map
          (fun w' ↦ (tr', w')) (tr, w)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun w' _ ↦ ?_
        split_ifs with h
        · exact absurd (Prod.mk.inj h).1.symm htr'
        · rfl
      rw [h0, mul_zero]
    · intro htr
      exact absurd (Finset.mem_univ tr) htr
  rw [hsum, ENNReal.toReal_mul]

end AdaptiveMultiEpochLPI

section ConvergenceAnalysis

/-- Explicit truncation radius constructor
$\beta = \max\bigl(\kappa, \bigl\lceil \frac{\kappa + 1}{2}
(\frac{2 f(\kappa) c_{\mathrm{pe}}}{\nu'})^{1/\mu}\bigr\rceil\bigr)$ ensuring both
$\kappa \le \beta$ and the $(\beta + 1)^\mu$ hypothesis of `thm_convergence_svi`. -/
noncomputable def lpiBeta {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    (μ c_pe ν' : ℝ) : ℕ :=
  max κ (Nat.ceil ((((κ : ℝ) + 1) / 2) *
    (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') ^ (1 / μ)))

lemma lpiBeta_def {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    (μ c_pe ν' : ℝ) :
    lpiBeta G κ μ c_pe ν' =
      max κ (Nat.ceil ((((κ : ℝ) + 1) / 2) *
        (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') ^ (1 / μ))) := by
  rfl

lemma le_lpiBeta {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    (μ c_pe ν' : ℝ) :
    κ ≤ lpiBeta G κ μ c_pe ν' :=
  le_max_left _ _

lemma lpiBeta_rpow_ge {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ)
    {μ c_pe ν' : ℝ} (hμ : 0 < μ) (hc_pe : 0 ≤ c_pe) (hν' : 0 < ν') :
    (((κ : ℝ) + 1) / 2) ^ μ * (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') ≤
      ((lpiBeta G κ μ c_pe ν' : ℝ) + 1) ^ μ := by
  set Y : ℝ := 2 * (maxNhdSize G κ : ℝ) * c_pe / ν'
  have hY_nn : 0 ≤ Y := div_nonneg (by positivity) hν'.le
  set X : ℝ := (((κ : ℝ) + 1) / 2) * Y ^ (1 / μ)
  have hX_nn : 0 ≤ X := mul_nonneg (by positivity) (Real.rpow_nonneg hY_nn _)
  have hX_le : X ≤ (lpiBeta G κ μ c_pe ν' : ℝ) + 1 := by
    have hceil : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    have hmax : (Nat.ceil X : ℝ) ≤ (lpiBeta G κ μ c_pe ν' : ℝ) := by
      exact_mod_cast le_max_right κ (Nat.ceil X)
    linarith
  have hpow : X ^ μ = (((κ : ℝ) + 1) / 2) ^ μ * Y := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_nn _), ← Real.rpow_mul hY_nn,
      one_div_mul_cancel hμ.ne', Real.rpow_one]
  rw [← hpow]
  exact Real.rpow_le_rpow hX_nn hX_le hμ.le

lemma lpiBeta_add_one_rpow_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {κ : ℕ} (hκ : 1 ≤ κ) {μ c_pe ν' : ℝ} (hμ : 0 < μ)
    (hY_ge : 1 ≤ 2 * (maxNhdSize G κ : ℝ) * c_pe / ν') :
    ((lpiBeta G κ μ c_pe ν' : ℝ) + 1) ^ μ ≤
      (3 / 2 : ℝ) ^ μ * ((κ : ℝ) + 1) ^ μ * (2 * (maxNhdSize G κ : ℝ) * c_pe / ν') := by
  set Y : ℝ := 2 * (maxNhdSize G κ : ℝ) * c_pe / ν'
  have hY_nn : 0 ≤ Y := zero_le_one.trans hY_ge
  set X : ℝ := (((κ : ℝ) + 1) / 2) * Y ^ (1 / μ)
  have hκ1 : (1 : ℝ) ≤ ((κ : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hY_pow : (1 : ℝ) ≤ Y ^ (1 / μ) := Real.one_le_rpow hY_ge (by positivity)
  have hX_ge1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hκ1 hY_pow
  have hhalf_le : ((κ : ℝ) + 1) / 2 ≤ X := le_mul_of_one_le_right (by positivity) hY_pow
  have hκ_le : (κ : ℝ) + 1 ≤ 3 * X := by linarith
  have hceil_le : (Nat.ceil X : ℝ) + 1 ≤ 3 * X := by
    have hlt : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hX_ge1)
    linarith
  have hβ_le : (lpiBeta G κ μ c_pe ν' : ℝ) + 1 ≤ 3 * X := by
    rw [lpiBeta_def, Nat.cast_max]
    have hmax_le : max (κ : ℝ) (Nat.ceil X : ℝ) ≤ 3 * X - 1 :=
      max_le (by linarith) (by linarith)
    linarith
  calc ((lpiBeta G κ μ c_pe ν' : ℝ) + 1) ^ μ
      ≤ (3 * X) ^ μ := Real.rpow_le_rpow (by positivity) hβ_le hμ.le
    _ = (3 : ℝ) ^ μ * ((((κ : ℝ) + 1) / 2) ^ μ * (Y ^ (1 / μ)) ^ μ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_nn _)]
    _ = (3 / 2 : ℝ) ^ μ * ((κ : ℝ) + 1) ^ μ * Y := by
        rw [← Real.rpow_mul hY_nn, one_div_mul_cancel hμ.ne', Real.rpow_one,
          Real.div_rpow (by positivity) zero_le_two, Real.div_rpow (by positivity) zero_le_two]
        ring

/-- Spatial decay exponent $\mu$ for Localized Policy Iteration (`thm:convergence_svi`, with
repaired $\nu'_{\mathrm{rep}}$):
$\mu = \min\bigl(\log_2 \frac{\tau}{40 \nu'_{\mathrm{rep}} \mathcal{A}_{\max}^2 e},
\log_2 \frac{1}{2 c_{\mathrm{bound}}}\bigr)$. -/
noncomputable def muLPI (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) : ℝ :=
  min (Real.logb 2 (τ / (40 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
    (Real.logb 2 (1 / (2 * cBound)))

lemma muLPI_def (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) :
    muLPI rBar γ aMax τ cBound =
      min (Real.logb 2 (τ / (40 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
        (Real.logb 2 (1 / (2 * cBound))) := by
  rfl

private lemma pmf_toMeasure_real_eq_sum_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    p.toMeasure.real E = ∑ x ∈ Finset.univ.filter (· ∈ E), (p x).toReal := by
  have hE : MeasurableSet E := E.toFinite.measurableSet
  rw [measureReal_def, p.toMeasure_apply hE, tsum_fintype]
  have hsum : (∑ a : α, E.indicator p a) = ∑ a ∈ Finset.univ.filter (· ∈ E), p a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ E <;> simp [ha]
  rw [hsum, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]

private def GoodLPITrace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (M : NetworkMDP V G S A) (pe : PolicyEvalSubroutine G S A) (β κ : ℕ)
    (s₀ : JointState S) (a₀ : JointAction A) (τ : ℝ) (p_max T : ℕ) (ε_pe : ℝ) :
    ∀ m : ℕ, EpochTraces S A T m → Prop
  | 0, _ => True
  | m + 1, (tr, w) =>
      GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe m tr ∧
        ∀ (j : V) (s : JointState S) (a : JointAction A),
          |M.localQFn j τ (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) s a -
            pe β T (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) w j
              (betaHopProj G S A β j (s, a))| ≤ ε_pe

private lemma norm_valueFn_sub_optValue_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (M : NetworkMDP V G S A) (τ : ℝ) (ζ_m ζ_next : Policy V S A)
    {E : ℝ} (hE_nn : 0 ≤ E) (hstep : ∀ s, M.softBellman τ (M.valueFn τ ζ_m) s -
      M.valueFn τ ζ_next s ≤ E) :
    ‖M.valueFn τ ζ_next - M.optValue τ‖ ≤
      M.γ * ‖M.valueFn τ ζ_m - M.optValue τ‖ + E := by
  refine (pi_norm_le_iff_of_nonneg
    (add_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _)) hE_nn)).mpr fun s ↦ ?_
  have hle : M.valueFn τ ζ_next s ≤ M.optValue τ s := M.valueFn_le_optValue τ ζ_next s
  have hsb : M.optValue τ s - M.softBellman τ (M.valueFn τ ζ_m) s ≤
      M.γ * ‖M.valueFn τ ζ_m - M.optValue τ‖ := by
    have heq : M.optValue τ s - M.softBellman τ (M.valueFn τ ζ_m) s =
        (M.softBellman τ (M.optValue τ) - M.softBellman τ (M.valueFn τ ζ_m)) s := by
      simp [M.softBellman_optValue]
    rw [heq]
    calc (M.softBellman τ (M.optValue τ) - M.softBellman τ (M.valueFn τ ζ_m)) s
        ≤ ‖M.softBellman τ (M.optValue τ) - M.softBellman τ (M.valueFn τ ζ_m)‖ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ s))
      _ ≤ M.γ * ‖M.optValue τ - M.valueFn τ ζ_m‖ :=
          M.norm_softBellman_sub_le τ (M.optValue τ) (M.valueFn τ ζ_m)
      _ = M.γ * ‖M.valueFn τ ζ_m - M.optValue τ‖ := by rw [norm_sub_rev]
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith [hstep s]

private lemma objective_sub_le_norm_valueFn_sub_optValue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
    [∀ k, Nonempty (A k)] (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (τ : ℝ)
    (ζ ζ' : Policy V S A) :
    M.objective ρ τ ζ - M.objective ρ τ ζ' ≤ ‖M.valueFn τ ζ' - M.optValue τ‖ := by
  obtain ⟨ζstar, hval, _, hopt⟩ := M.exists_optPolicy τ
  calc M.objective ρ τ ζ - M.objective ρ τ ζ'
      ≤ M.objective ρ τ ζstar - M.objective ρ τ ζ' := sub_le_sub_right (hopt ρ ζ) _
    _ ≤ |M.objective ρ τ ζstar - M.objective ρ τ ζ'| := le_abs_self _
    _ ≤ ‖M.valueFn τ ζstar - M.valueFn τ ζ'‖ := M.abs_objective_sub_le_norm_valueFn_sub ρ τ _ _
    _ = ‖M.valueFn τ ζ' - M.optValue τ‖ := by rw [hval, norm_sub_rev]

private lemma sum_range_pow_le_inv_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, γ ^ k) ≤ 1 / (1 - γ) := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [le_div_iff₀ h1g]
  have hgeom : (∑ k ∈ Finset.range m, γ ^ k) * (1 - γ) = 1 - γ ^ m := by
    have h := geom_sum_mul_neg γ m
    linarith
  linarith [pow_nonneg hγ0 m]

/-- **Theorem `thm:convergence_svi`** (general $\mu > 0$): under `0 < M.rBar`, `M.γ < 4 / 5`,
`(1/2, μ)`-decay of `M.transTVMat`, `40 * 2 ^ μ * nuPrimeRep M.rBar M.γ * (actionMax A) ^ 2 *
Real.exp 1 ≤ τ`, and $(\tilde{\sigma}, \nu'_{\mathrm{rep}}, \mu)$-exact policy evaluation `pe`,
running `alg:SVI` for `M_epochs ≥ 1` epochs with $\eta = 1 / \tau$ produces a $\kappa$-hop,
$\tilde{\sigma}$-regular policy $\hat{\zeta}^M$ with $(\nu'_{\mathrm{rep}}, \mu)$-decay local
$Q$-functions satisfying both the $\ell_\infty$ value error bound and the global objective
suboptimality bound with probability at least $1 - \delta$. -/
theorem NetworkMDP.thm_convergence_svi {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5)
    (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    {c_pe : ℝ → ℝ} {T_eval : ℝ → ℕ → ℕ}
    (β κ : ℕ) (hκ : 1 ≤ κ) (hκβ : κ ≤ β)
    (s₀ : JointState S) (a₀ : JointAction A) {μ τ δ : ℝ} {p_max M_epochs T : ℕ}
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 40 * (2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hM : 1 ≤ M_epochs) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpe : M.IsExactPolicyEval τ
      (2 * nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
      (nuPrimeRep M.rBar M.γ) μ pe c_pe T_eval)
    (hβ_pow : (((κ : ℝ) + 1) / 2) ^ μ *
      (2 * (maxNhdSize G κ : ℝ) * c_pe (δ / (M_epochs : ℝ)) / nuPrimeRep M.rBar M.γ) ≤
        ((β : ℝ) + 1) ^ μ)
    (hp_max : -Real.logb 2
      ((4 + c_pe (δ / (M_epochs : ℝ)) / ((2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ)) /
        (3 * ((κ : ℝ) / 2 + 1) ^ μ)) ≤ (p_max : ℝ) + 1)
    (hT : T_eval (δ / (M_epochs : ℝ)) β ≤ T) :
    let ν' := nuPrimeRep M.rBar M.γ
    let σ_tilde := 2 * ν' / ((Fintype.card V : ℝ) * τ)
    let err := M.γ ^ M_epochs * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
      (3 * ν' / (1 - M.γ) ^ 2) *
        (4 + c_pe (δ / (M_epochs : ℝ)) / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ
    1 - δ ≤ (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
      {tr : EpochTraces S A T M_epochs |
        let ζ_M := lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
        IsKappaHopPolicy G κ ζ_M ∧
          IsPolicySigmaRegular σ_tilde ζ_M ∧
          IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
          ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ err ∧
          ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ err} := by
  classical
  set ν' : ℝ := nuPrimeRep M.rBar M.γ
  set σ_tilde : ℝ := 2 * ν' / ((Fintype.card V : ℝ) * τ)
  set δ_m : ℝ := δ / (M_epochs : ℝ)
  have hμ : 0 < μ := hC.2.1
  have hν' : 0 < ν' := by
    rw [show ν' = M.rBar * (4 - M.γ) / (4 - 5 * M.γ) from nuPrimeRep_def M.rBar M.γ]
    have h4g : 0 < 4 - M.γ := by linarith
    have h5g : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  have hM_pos : 0 < (M_epochs : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_one : (1 : ℝ) ≤ (M_epochs : ℝ) := Nat.one_le_cast.mpr hM
  have hδm0 : 0 < δ_m := div_pos hδ0 hM_pos
  have hδm1 : δ_m < 1 := (div_le_self hδ0.le hM_one).trans_lt hδ1
  obtain ⟨hc_pe, hpe_step⟩ := (M.isExactPolicyEval_iff _ _ _ _ _ _ _).mp hpe hδm0 hδm1
  set ε_pe : ℝ := c_pe δ_m / ((β : ℝ) + 1) ^ μ
  set E_step : ℝ := (3 * ν' / (1 - M.γ)) *
    (4 + c_pe δ_m / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hE_nn : 0 ≤ E_step := by positivity
  have hκ2β : κ ≤ 2 * β := by omega
  have hdet : ∀ (m : ℕ) (tr : EpochTraces S A T m),
      GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe m tr →
      let ζ_m := lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr
      IsKappaHopPolicy G κ ζ_m ∧
        IsPolicySigmaRegular σ_tilde ζ_m ∧
        IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_m u b) ∧
        ‖M.valueFn τ ζ_m - M.optValue τ‖ ≤
          M.γ ^ m * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
            (∑ k ∈ Finset.range m, M.γ ^ k) * E_step := by
    intro m
    induction m with
    | zero =>
      intro tr _
      have hσ0_nn : 0 ≤ ν' / ((Fintype.card V : ℝ) * τ) := by positivity
      have hσ_nn : 0 ≤ σ_tilde := by positivity
      have hmem0 := uniformPolicy_mem_deltaDecayPolicy (V := V) (G := G) (S := S) (A := A)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) hμ hσ0_nn
      have hmem_tilde := uniformPolicy_mem_deltaDecayPolicy (V := V) (G := G) (S := S) (A := A)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) hμ hσ_nn
      refine ⟨isKappaHopPolicy_uniformPolicy G κ, hmem_tilde.2,
        M.isQDecay_localQFn_of_mem_deltaDecayPolicy hγ hτ hC hmem0, ?_⟩
      simp
    | succ m ih =>
      rintro ⟨tr, w⟩ ⟨hgood, hQhat⟩
      obtain ⟨_, _, hQ_m, hnorm_m⟩ := ih tr hgood
      obtain ⟨hκ_next, hσ_next, -, hQ_next, hbell⟩ :=
        M.lem_policy_improvement_error hrBar hγ β κ hκ hκ2β s₀ a₀ hc_pe hC hτ_ge hβ_pow
          (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) hQ_m hQhat hp_max
      refine ⟨hκ_next, hσ_next, hQ_next, ?_⟩
      rw [lpiPolicy_succ]
      have hstep := norm_valueFn_sub_optValue_step M τ _ _ hE_nn hbell
      have hmul := mul_le_mul_of_nonneg_left hnorm_m M.γ_nonneg
      calc ‖M.valueFn τ
              (locMWIter G β κ s₀ a₀ τ (1 / τ)
                (pe β T (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) w)
                (uniformPolicy V S A) (p_max + 1)) - M.optValue τ‖
          ≤ M.γ * (M.γ ^ m * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
              (∑ k ∈ Finset.range m, M.γ ^ k) * E_step) + E_step := by linarith
        _ = M.γ ^ (m + 1) * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
              (∑ k ∈ Finset.range (m + 1), M.γ ^ k) * E_step := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, pow_succ', ← Finset.mul_sum]
            ring
  have hprob : ∀ m : ℕ,
      1 - (m : ℝ) * δ_m ≤
        ∑ tr ∈ Finset.univ.filter (GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe m),
          (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T m tr).toReal := by
    intro m
    induction m with
    | zero =>
      have h1 : (Finset.univ : Finset (EpochTraces S A T 0)).filter
          (GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe 0) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        trivial
      rw [h1, PMF.sum_toReal_eq_one]
      simp
    | succ m ih =>
      let Gm := GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe m
      let EvalGood : EpochTraces S A T m → PrefixTraj S A T → Prop := fun tr w ↦
        ∀ (j : V) (s : JointState S) (a : JointAction A),
          |M.localQFn j τ (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) s a -
            pe β T (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) w j
              (betaHopProj G S A β j (s, a))| ≤ ε_pe
      have hsplit : (∑ p ∈ (Finset.univ : Finset (EpochTraces S A T (m + 1))).filter
            (GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe (m + 1)),
            (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T (m + 1) p).toReal) =
          ∑ tr ∈ Finset.univ.filter Gm,
            (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T m tr).toReal *
              ∑ w ∈ Finset.univ.filter (EvalGood tr),
                (M.epochPrefixPMF ρ
                  (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) T w).toReal := by
        rw [Finset.sum_filter]
        change (∑ a : EpochTraces S A T m × PrefixTraj S A T,
            if GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe (m + 1) a then
              (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T (m + 1) a).toReal
            else 0) = _
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun tr _ ↦ ?_
        by_cases htr : GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe m tr
        · simp only [htr, ite_true, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [M.toReal_lpiTracePMF_succ]
          by_cases hw : EvalGood tr w
          · have hboth : GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe (m + 1) (tr, w) := ⟨htr, hw⟩
            simp [hw, hboth]
          · have hnot : ¬ GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe (m + 1) (tr, w) :=
              fun h ↦ hw h.2
            simp [hw, hnot]
        · simp only [htr, ite_false]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          have hnot : ¬ GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe (m + 1) (tr, w) :=
            fun h ↦ htr h.1
          simp [hnot]
      rw [hsplit]
      have hinner : ∀ tr ∈ Finset.univ.filter Gm,
          (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T m tr).toReal * (1 - δ_m) ≤
            (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T m tr).toReal *
              ∑ w ∈ Finset.univ.filter (EvalGood tr),
                (M.epochPrefixPMF ρ
                  (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr) T w).toReal := by
        intro tr htr
        obtain ⟨hκ_m, hσ_m, hQ_m, _⟩ := hdet m tr (Finset.mem_filter.mp htr).2
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [M.sum_epochPrefixPMF_filter_eq_measureReal, M.epochTrajLaw_def]
        exact hpe_step β hσ_m (hκ_m.mono hκβ) hQ_m T hT
          (initStateActionPMF ρ (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T m tr)).toMeasure
      have hstep_sum := Finset.sum_le_sum hinner
      rw [← Finset.sum_mul] at hstep_sum
      have hbern : 1 - ((m + 1 : ℕ) : ℝ) * δ_m ≤ (1 - (m : ℝ) * δ_m) * (1 - δ_m) := by
        push_cast
        nlinarith [sq_nonneg δ_m]
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - δ_m)
      exact hbern.trans (hmul.trans hstep_sum)
  set err : ℝ := M.γ ^ M_epochs * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
    (3 * ν' / (1 - M.γ) ^ 2) *
      (4 + c_pe δ_m / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ
  let Target : Set (EpochTraces S A T M_epochs) :=
    {tr | let ζ_M := lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
      IsKappaHopPolicy G κ ζ_M ∧
        IsPolicySigmaRegular σ_tilde ζ_M ∧
        IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
        ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ err ∧
        ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ err}
  have hsub : Finset.univ.filter
        (GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe M_epochs) ⊆
      Finset.univ.filter (· ∈ Target) := by
    intro tr htr
    obtain ⟨hκ_M, hσ_M, hQ_M, hnorm_M⟩ := hdet M_epochs tr (Finset.mem_filter.mp htr).2
    have herr_term : (∑ k ∈ Finset.range M_epochs, M.γ ^ k) * E_step ≤
        (3 * ν' / (1 - M.γ) ^ 2) *
          (4 + c_pe δ_m / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := by
      calc (∑ k ∈ Finset.range M_epochs, M.γ ^ k) * E_step
          ≤ (1 / (1 - M.γ)) * E_step :=
            mul_le_mul_of_nonneg_right
              (sum_range_pow_le_inv_one_sub M.γ_nonneg M.γ_lt_one M_epochs) hE_nn
        _ = (3 * ν' / (1 - M.γ) ^ 2) *
              (4 + c_pe δ_m / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ := by
            dsimp only [E_step]
            field_simp [h1g.ne']
    have herr : M.γ ^ M_epochs * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
        (∑ k ∈ Finset.range M_epochs, M.γ ^ k) * E_step ≤ err := by
      dsimp only [err]
      linarith
    have hnorm_err : ‖M.valueFn τ
        (lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr) - M.optValue τ‖ ≤ err :=
      hnorm_M.trans herr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ tr, hκ_M, hσ_M, hQ_M, hnorm_err, fun ζ ↦
      (objective_sub_le_norm_valueFn_sub_optValue M ρ τ ζ _).trans hnorm_err⟩
  have hM_cancel : (M_epochs : ℝ) * δ_m = δ := mul_div_cancel₀ δ hM_pos.ne'
  change 1 - δ ≤ (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real Target
  rw [pmf_toMeasure_real_eq_sum_filter]
  calc 1 - δ = 1 - (M_epochs : ℝ) * δ_m := by rw [hM_cancel]
    _ ≤ ∑ tr ∈ Finset.univ.filter
          (GoodLPITrace G M pe β κ s₀ a₀ τ p_max T ε_pe M_epochs),
          (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr).toReal := hprob M_epochs
    _ ≤ ∑ tr ∈ Finset.univ.filter (· ∈ Target),
          (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg

private lemma logb_bounds_muLPI {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ) :
    0 < muLPI M.rBar M.γ (actionMax A) τ cBound ∧
      IsDecayMatrix G (1 / 2) (muLPI M.rBar M.γ (actionMax A) τ cBound) M.transTVMat ∧
      40 * (2 : ℝ) ^ muLPI M.rBar M.γ (actionMax A) τ cBound *
        nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
  have hnu' : 0 < nuPrimeRep M.rBar M.γ := by
    rw [nuPrimeRep_def]
    have h4g : 0 < 4 - M.γ := by linarith
    have h5g : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  set den : ℝ := 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1
  have hden_pos : 0 < den := by positivity
  have hτ_pos : 0 < τ := hden_pos.trans hτ_lt
  have hlog1 : 0 < Real.logb 2 (τ / den) :=
    Real.logb_pos one_lt_two ((one_lt_div hden_pos).mpr hτ_lt)
  have hlog2 : 0 < Real.logb 2 (1 / (2 * cBound)) :=
    Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr (by linarith))
  set μ : ℝ := muLPI M.rBar M.γ (actionMax A) τ cBound
  have hμ_pos : 0 < μ := lt_min hlog1 hlog2
  have hpow_c : (2 : ℝ) ^ μ ≤ 1 / (2 * cBound) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_right _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (by positivity))
  have h2c : (2 : ℝ) ^ μ * cBound ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hpow_c hc0.le
    have heq : 1 / (2 * cBound) * cBound = 1 / 2 := by field_simp [hc0.ne']
    linarith
  have hC : IsDecayMatrix G (1 / 2) μ M.transTVMat := by
    refine isDecayMatrix_transTVMat_of_sum_le M hμ_pos (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hCrow i) (Real.rpow_nonneg zero_le_two _)).trans h2c
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hCcol j) (Real.rpow_nonneg zero_le_two _)).trans h2c
  have hpow_t : (2 : ℝ) ^ μ ≤ τ / den :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_left _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (div_pos hτ_pos hden_pos))
  have h40 : den * (2 : ℝ) ^ μ ≤ τ :=
    (mul_le_mul_of_nonneg_left hpow_t hden_pos.le).trans_eq (mul_div_cancel₀ τ hden_pos.ne')
  exact ⟨hμ_pos, hC, (by dsimp only [den]; ring : 40 * (2 : ℝ) ^ μ * nuPrimeRep M.rBar M.γ *
    (actionMax A : ℝ) ^ 2 * Real.exp 1 = den * (2 : ℝ) ^ μ).trans_le h40⟩

/-- Positivity of `muLPI` under the standing `thm:convergence_svi` parameter bounds. -/
lemma muLPI_pos {rBar γ : ℝ} (hrBar : 0 < rBar) (hγ : γ < 4 / 5) {aMax : ℕ} (haMax : 1 ≤ aMax)
    {τ cBound : ℝ} (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hτ_lt : 40 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1 < τ) :
    0 < muLPI rBar γ aMax τ cBound := by
  have hnu' : 0 < nuPrimeRep rBar γ := by
    rw [nuPrimeRep_def]
    have h4g : 0 < 4 - γ := by linarith
    have h5g : 0 < 4 - 5 * γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (aMax : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ aMax := by exact_mod_cast haMax
    positivity
  have hden_pos : 0 < 40 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1 := by positivity
  exact lt_min
    (Real.logb_pos one_lt_two ((one_lt_div hden_pos).mpr hτ_lt))
    (Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr (by linarith)))

/-- Explicit `Real.logb 2` formulation of **Theorem `thm:convergence_svi`** with
$\mu = \mathrm{muLPI}$ under row-sum and column-sum interaction bounds `< 1 / 2` and
$40 \nu'_{\mathrm{rep}} \mathcal{A}_{\max}^2 e < \tau$. -/
theorem NetworkMDP.thm_convergence_svi_logb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [DecidableEq (JointState S)]
    [DecidableEq (JointAction A)] [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5)
    {cBound τ : ℝ} (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 40 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ)
    (ρ : PMF (JointState S)) (pe : PolicyEvalSubroutine G S A)
    {c_pe : ℝ → ℝ} {T_eval : ℝ → ℕ → ℕ}
    (β κ : ℕ) (hκ : 1 ≤ κ) (hκβ : κ ≤ β)
    (s₀ : JointState S) (a₀ : JointAction A) {δ : ℝ} {p_max M_epochs T : ℕ}
    (hM : 1 ≤ M_epochs) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpe : M.IsExactPolicyEval τ
      (2 * nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
      (nuPrimeRep M.rBar M.γ) (muLPI M.rBar M.γ (actionMax A) τ cBound) pe c_pe T_eval)
    (hβ_pow : (((κ : ℝ) + 1) / 2) ^ muLPI M.rBar M.γ (actionMax A) τ cBound *
      (2 * (maxNhdSize G κ : ℝ) * c_pe (δ / (M_epochs : ℝ)) / nuPrimeRep M.rBar M.γ) ≤
        ((β : ℝ) + 1) ^ muLPI M.rBar M.γ (actionMax A) τ cBound)
    (hp_max : -Real.logb 2
      ((4 + c_pe (δ / (M_epochs : ℝ)) /
        ((2 : ℝ) ^ muLPI M.rBar M.γ (actionMax A) τ cBound * nuPrimeRep M.rBar M.γ)) /
        (3 * ((κ : ℝ) / 2 + 1) ^ muLPI M.rBar M.γ (actionMax A) τ cBound)) ≤ (p_max : ℝ) + 1)
    (hT : T_eval (δ / (M_epochs : ℝ)) β ≤ T) :
    let ν' := nuPrimeRep M.rBar M.γ
    let μ := muLPI M.rBar M.γ (actionMax A) τ cBound
    let σ_tilde := 2 * ν' / ((Fintype.card V : ℝ) * τ)
    let err := M.γ ^ M_epochs * ‖M.valueFn τ (uniformPolicy V S A) - M.optValue τ‖ +
      (3 * ν' / (1 - M.γ) ^ 2) *
        (4 + c_pe (δ / (M_epochs : ℝ)) / ((2 : ℝ) ^ μ * ν')) / ((κ : ℝ) / 2 + 1) ^ μ
    1 - δ ≤ (M.lpiTracePMF ρ pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
      {tr : EpochTraces S A T M_epochs |
        let ζ_M := lpiPolicy G pe β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
        IsKappaHopPolicy G κ ζ_M ∧
          IsPolicySigmaRegular σ_tilde ζ_M ∧
          IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
          ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ err ∧
          ∀ ζ : Policy V S A, M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ err} := by
  obtain ⟨_, hC, hτ_ge⟩ := logb_bounds_muLPI M hrBar hγ hc0 hc1 hCrow hCcol hτ_lt
  exact M.thm_convergence_svi hrBar hγ ρ pe β κ hκ hκβ s₀ a₀ hC hτ_ge hM hδ0 hδ1 hpe hβ_pow
    hp_max hT

end ConvergenceAnalysis

end Papers.arxiv_2211_17116
