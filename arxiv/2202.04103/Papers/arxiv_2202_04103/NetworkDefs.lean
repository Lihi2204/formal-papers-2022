module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Classical Multi-Network Scenarios and Causal Compatibility

Formalizes single-network and multi-network classical causal scenarios, continuous uniform
`[0, 1]` source spaces via `Measure.pi`, deterministic measurable agent strategies, the induced
joint outcome `PMF`s, causal compatibility sets $\mathcal{L}(\mathcal{N})$ and
$\mathcal{L}((\mathcal{N}_c)_{c=1}^C)$, and the bilocal network $\mathcal{N}_{\mathrm{biloc}}$.

## Main declarations

- `Papers.arxiv_2202_04103.SingleNetwork`: bilayer single-network causal structure.
- `Papers.arxiv_2202_04103.MultiNetworkScenario`: multi-network scenario sharing strategies.
- `Papers.arxiv_2202_04103.SourceSpace`, `Papers.arxiv_2202_04103.sourceMeasure`: $S$
  independent continuous uniform `[0, 1]` latent sources.
- `Papers.arxiv_2202_04103.IsMeasurableFiber`: Borel-measurability for deterministic strategies.
- `Papers.arxiv_2202_04103.singleNetworkPMF`, `Papers.arxiv_2202_04103.multiNetworkPMF`:
  joint outcome distributions induced by deterministic strategies.
- `Papers.arxiv_2202_04103.singleCausalCompatibleSet`,
  `Papers.arxiv_2202_04103.causalCompatibleSet`: causally compatible correlation sets.
- `Papers.arxiv_2202_04103.bilocalNetwork`: the bilocal (three-on-a-line) network.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 4.1: `SingleNetwork`, `MultiNetworkScenario`.
- : `bilocalNetwork`.
- : `singleCausalCompatibleSet`.
- :
  `causalCompatibleSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

section Scenarios

/-- A bilayer classical network scenario with `numStrategies` ($K$) shared deterministic
strategies, `numAgents` ($P$) agents, and `numSources` ($S$) independent latent sources. -/
structure SingleNetwork where
  /-- Number $K$ of distinct agent strategies. -/
  numStrategies : ℕ
  /-- Number $P$ of agents in the network. -/
  numAgents : ℕ
  /-- Number $S$ of independent latent sources in the network. -/
  numSources : ℕ
  /-- Number $\mathrm{in}_k$ of source inputs received by strategy `k`. -/
  inputArity : Fin numStrategies → ℕ
  /-- Strategy assignment map $\nu : \{0,\dots,P-1\} \to \{0,\dots,K-1\}$. -/
  strategyMap : Fin numAgents → Fin numStrategies
  /-- Source connectivity map $\mu_p$ specifying which sources feed into agent `p`. -/
  connMap : (p : Fin numAgents) → Fin (inputArity (strategyMap p)) → Fin numSources

/-- A multi-network scenario $(\mathcal{N}_c)_{c=1}^C$ with $K$ globally shared strategies and
consistent per-strategy input arities across all configurations. -/
structure MultiNetworkScenario where
  /-- Number $C$ of network configurations in the scenario. -/
  numConfigs : ℕ
  /-- Common number $K$ of agent strategies shared across all configurations. -/
  numStrategies : ℕ
  /-- Well-defined input arity $\mathrm{in}_k$ of each shared strategy `k`. -/
  inputArity : Fin numStrategies → ℕ
  /-- Number $P_c$ of agents in network configuration `c`. -/
  numAgents : Fin numConfigs → ℕ
  /-- Number $S_c$ of independent sources in network configuration `c`. -/
  numSources : Fin numConfigs → ℕ
  /-- Strategy assignment map $\nu_c$ of network configuration `c`. -/
  strategyMap : (c : Fin numConfigs) → Fin (numAgents c) → Fin numStrategies
  /-- Source connectivity map $\mu_c$ of network configuration `c`. -/
  connMap : (c : Fin numConfigs) → (p : Fin (numAgents c)) →
    Fin (inputArity (strategyMap c p)) → Fin (numSources c)

/-- Embeds a `SingleNetwork` as a single-configuration `MultiNetworkScenario`. -/
abbrev SingleNetwork.toMultiNetwork (N : SingleNetwork) : MultiNetworkScenario where
  numConfigs := 1
  numStrategies := N.numStrategies
  inputArity := N.inputArity
  numAgents := fun _ ↦ N.numAgents
  numSources := fun _ ↦ N.numSources
  strategyMap := fun _ ↦ N.strategyMap
  connMap := fun _ ↦ N.connMap

/-- Extracts the `c`-th configuration of a `MultiNetworkScenario` as a `SingleNetwork`. -/
abbrev MultiNetworkScenario.config (M : MultiNetworkScenario) (c : Fin M.numConfigs) :
    SingleNetwork where
  numStrategies := M.numStrategies
  numAgents := M.numAgents c
  numSources := M.numSources c
  inputArity := M.inputArity
  strategyMap := M.strategyMap c
  connMap := M.connMap c

@[simp] theorem toMultiNetwork_numConfigs (N : SingleNetwork) :
    N.toMultiNetwork.numConfigs = 1 := by rfl

@[simp] theorem toMultiNetwork_numStrategies (N : SingleNetwork) :
    N.toMultiNetwork.numStrategies = N.numStrategies := by rfl

@[simp] theorem toMultiNetwork_inputArity (N : SingleNetwork) :
    N.toMultiNetwork.inputArity = N.inputArity := by rfl

@[simp] theorem toMultiNetwork_numAgents (N : SingleNetwork) (c : Fin N.toMultiNetwork.numConfigs) :
    N.toMultiNetwork.numAgents c = N.numAgents := by rfl

@[simp] theorem toMultiNetwork_numSources (N : SingleNetwork)
    (c : Fin N.toMultiNetwork.numConfigs) :
    N.toMultiNetwork.numSources c = N.numSources := by rfl

@[simp] theorem config_numStrategies (M : MultiNetworkScenario) (c : Fin M.numConfigs) :
    (M.config c).numStrategies = M.numStrategies := by rfl

@[simp] theorem config_numAgents (M : MultiNetworkScenario) (c : Fin M.numConfigs) :
    (M.config c).numAgents = M.numAgents c := by rfl

@[simp] theorem config_numSources (M : MultiNetworkScenario) (c : Fin M.numConfigs) :
    (M.config c).numSources = M.numSources c := by rfl

@[simp] theorem config_inputArity (M : MultiNetworkScenario) (c : Fin M.numConfigs) :
    (M.config c).inputArity = M.inputArity := by rfl

/-- Joint outcome tuple type for a single-network scenario `N` with per-strategy outcome alphabets
`Out`. -/
abbrev SingleOutcome (N : SingleNetwork) (Out : Fin N.numStrategies → Type*) : Type _ :=
  ∀ p : Fin N.numAgents, Out (N.strategyMap p)

/-- Joint outcome tuple type for configuration `c` of a multi-network scenario `M` with
per-strategy outcome alphabets `Out`. -/
abbrev ConfigOutcome (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type*)
    (c : Fin M.numConfigs) : Type _ :=
  ∀ p : Fin (M.numAgents c), Out (M.strategyMap c p)

end Scenarios

section SourceSpaces

/-- Continuous source sample space $[0, 1]^S$ carrying $S$ independent `U_∞` sources. -/
abbrev SourceSpace (S : ℕ) : Type := Fin S → unitInterval

/-- The product Lebesgue probability measure on $[0, 1]^S$. -/
def sourceMeasure (S : ℕ) : Measure (SourceSpace S) :=
  Measure.pi (fun _ : Fin S ↦ (volume : Measure unitInterval))

/-- Definitional unfolding of `sourceMeasure`. -/
theorem sourceMeasure_def (S : ℕ) :
    sourceMeasure S = Measure.pi (fun _ : Fin S ↦ (volume : Measure unitInterval)) := by rfl

instance instIsProbabilityMeasureSourceMeasure (S : ℕ) :
    IsProbabilityMeasure (sourceMeasure S) := by
  rw [sourceMeasure_def]
  infer_instance

/-- Fiber-measurability condition for a deterministic strategy `(Fin d → [0, 1]) → α` into a
discrete outcome alphabet `α`. -/
def IsMeasurableFiber {d : ℕ} {α : Type*} (f : (Fin d → unitInterval) → α) : Prop :=
  ∀ a : α, MeasurableSet {x : Fin d → unitInterval | f x = a}

/-- Definitional unfolding of `IsMeasurableFiber`. -/
theorem isMeasurableFiber_def {d : ℕ} {α : Type*} (f : (Fin d → unitInterval) → α) :
    IsMeasurableFiber f = ∀ a : α, MeasurableSet {x : Fin d → unitInterval | f x = a} := by
  rfl

/-- Characterization of `IsMeasurableFiber`. -/
@[simp, grind =] theorem isMeasurableFiber_iff {d : ℕ} {α : Type*}
    (f : (Fin d → unitInterval) → α) :
    IsMeasurableFiber f ↔ ∀ a : α, MeasurableSet {x : Fin d → unitInterval | f x = a} :=
  Iff.rfl

/-- Constant functions are trivially fiber-measurable. -/
theorem isMeasurableFiber_const {d : ℕ} {α : Type*} (a₀ : α) :
    IsMeasurableFiber (fun _ : Fin d → unitInterval ↦ a₀) := by
  intro a
  by_cases ha : a₀ = a
  · simp [ha]
  · simp [ha]

end SourceSpaces

section CausalCompatibility

/-- Deterministic evaluation map sending source realizations `x ∈ [0, 1]^S` to agent outcomes in
`SingleOutcome N Out`. -/
def singleNetworkEval (N : SingleNetwork) {Out : Fin N.numStrategies → Type*}
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (x : SourceSpace N.numSources) : SingleOutcome N Out :=
  fun p ↦ f (N.strategyMap p) (fun i ↦ x (N.connMap p i))

/-- Definitional unfolding of `singleNetworkEval`. -/
theorem singleNetworkEval_def (N : SingleNetwork) {Out : Fin N.numStrategies → Type*}
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k) :
    singleNetworkEval N f = fun x p ↦ f (N.strategyMap p) (fun i ↦ x (N.connMap p i)) := by rfl

/-- Pointwise evaluation of `singleNetworkEval`. -/
@[simp, grind =] theorem singleNetworkEval_apply (N : SingleNetwork)
    {Out : Fin N.numStrategies → Type*}
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (x : SourceSpace N.numSources) (p : Fin N.numAgents) :
    singleNetworkEval N f x p = f (N.strategyMap p) (fun i ↦ x (N.connMap p i)) := by rfl

/-- Fiber `{x | singleNetworkEval N f x = a}` is Borel-measurable when every strategy `f k` is
fiber-measurable. -/
theorem measurableSet_singleNetworkEval_eq (N : SingleNetwork)
    {Out : Fin N.numStrategies → Type*}
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : SingleOutcome N Out) :
    MeasurableSet {x : SourceSpace N.numSources | singleNetworkEval N f x = a} := by
  have heq : {x : SourceSpace N.numSources | singleNetworkEval N f x = a} =
      ⋂ p : Fin N.numAgents,
        (fun x : SourceSpace N.numSources ↦ fun i ↦ x (N.connMap p i)) ⁻¹'
          {u | f (N.strategyMap p) u = a p} := by
    ext x
    simp [singleNetworkEval_apply, funext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hproj : Measurable (fun (x : SourceSpace N.numSources) i ↦ x (N.connMap p i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (N.connMap p i)
  exact hproj (hf (N.strategyMap p) (a p))

private lemma singleNetworkPMF_sum_eq_one (N : SingleNetwork) {Out : Fin N.numStrategies → Type*}
    [∀ k, Fintype (Out k)]
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) :
    ∑ a : SingleOutcome N Out,
      sourceMeasure N.numSources {x | singleNetworkEval N f x = a} = 1 := by
  let S : SingleOutcome N Out → Set (SourceSpace N.numSources) :=
    fun a ↦ {x | singleNetworkEval N f x = a}
  have hmeas : ∀ a ∈ Finset.univ, MeasurableSet (S a) :=
    fun a _ ↦ measurableSet_singleNetworkEval_eq N f hf a
  have hdisj :
      (↑(Finset.univ : Finset (SingleOutcome N Out)) :
        Set (SingleOutcome N Out)).PairwiseDisjoint S := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    exact hab (hxa.symm.trans hxb)
  have hunion : (⋃ a ∈ (Finset.univ : Finset (SingleOutcome N Out)), S a) = Set.univ := by
    ext x
    simp [S]
  rw [← measure_biUnion_finset hdisj hmeas, hunion, measure_univ]

/-- Joint outcome `PMF` on `SingleOutcome N Out` induced by fiber-measurable deterministic
strategies `f`. -/
def singleNetworkPMF (N : SingleNetwork) {Out : Fin N.numStrategies → Type*}
    [∀ k, Fintype (Out k)]
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) : PMF (SingleOutcome N Out) :=
  PMF.ofFintype
    (fun a ↦ sourceMeasure N.numSources {x | singleNetworkEval N f x = a})
    (singleNetworkPMF_sum_eq_one N f hf)

/-- Pointwise `ENNReal` probability evaluation of `singleNetworkPMF`. -/
@[simp, grind =] theorem singleNetworkPMF_apply (N : SingleNetwork)
    {Out : Fin N.numStrategies → Type*} [∀ k, Fintype (Out k)]
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : SingleOutcome N Out) :
    singleNetworkPMF N f hf a =
      sourceMeasure N.numSources {x | singleNetworkEval N f x = a} := by rfl

/-- Definitional unfolding of `singleNetworkPMF`. -/
theorem singleNetworkPMF_def (N : SingleNetwork) {Out : Fin N.numStrategies → Type*}
    [∀ k, Fintype (Out k)]
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) :
    singleNetworkPMF N f hf = PMF.ofFintype
      (fun a ↦ sourceMeasure N.numSources {x | singleNetworkEval N f x = a})
      (by
        simpa [singleNetworkPMF_apply, tsum_fintype] using
          (singleNetworkPMF N f hf).tsum_coe) := by
  ext a; rfl

/-- Real-valued pointwise evaluation of `singleNetworkPMF`. -/
theorem toReal_singleNetworkPMF_apply (N : SingleNetwork)
    {Out : Fin N.numStrategies → Type*} [∀ k, Fintype (Out k)]
    (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : SingleOutcome N Out) :
    (singleNetworkPMF N f hf a).toReal =
      (sourceMeasure N.numSources).real {x | singleNetworkEval N f x = a} := by
  rw [singleNetworkPMF_apply, Measure.real_def]

/-- Deterministic evaluation map for configuration `c` of a `MultiNetworkScenario`. -/
def multiNetworkEval (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (x : SourceSpace (M.numSources c)) : ConfigOutcome M Out c :=
  fun p ↦ f (M.strategyMap c p) (fun i ↦ x (M.connMap c p i))

/-- Definitional unfolding of `multiNetworkEval`. -/
theorem multiNetworkEval_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k) :
    multiNetworkEval M c f =
      fun x p ↦ f (M.strategyMap c p) (fun i ↦ x (M.connMap c p i)) := by rfl

/-- Pointwise evaluation of `multiNetworkEval`. -/
@[simp, grind =] theorem multiNetworkEval_apply (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (x : SourceSpace (M.numSources c)) (p : Fin (M.numAgents c)) :
    multiNetworkEval M c f x p = f (M.strategyMap c p) (fun i ↦ x (M.connMap c p i)) := by rfl

/-- Fiber `{x | multiNetworkEval M c f x = a}` is Borel-measurable. -/
theorem measurableSet_multiNetworkEval_eq (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : ConfigOutcome M Out c) :
    MeasurableSet {x : SourceSpace (M.numSources c) | multiNetworkEval M c f x = a} := by
  have heq : {x : SourceSpace (M.numSources c) | multiNetworkEval M c f x = a} =
      ⋂ p : Fin (M.numAgents c),
        (fun x : SourceSpace (M.numSources c) ↦ fun i ↦ x (M.connMap c p i)) ⁻¹'
          {u | f (M.strategyMap c p) u = a p} := by
    ext x
    simp [multiNetworkEval_apply, funext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  have hproj : Measurable (fun (x : SourceSpace (M.numSources c)) i ↦ x (M.connMap c p i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (M.connMap c p i)
  exact hproj (hf (M.strategyMap c p) (a p))

private lemma multiNetworkPMF_sum_eq_one (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) :
    ∑ a : ConfigOutcome M Out c,
      sourceMeasure (M.numSources c) {x | multiNetworkEval M c f x = a} = 1 := by
  let S : ConfigOutcome M Out c → Set (SourceSpace (M.numSources c)) :=
    fun a ↦ {x | multiNetworkEval M c f x = a}
  have hmeas : ∀ a ∈ Finset.univ, MeasurableSet (S a) :=
    fun a _ ↦ measurableSet_multiNetworkEval_eq M c f hf a
  have hdisj :
      (↑(Finset.univ : Finset (ConfigOutcome M Out c)) :
        Set (ConfigOutcome M Out c)).PairwiseDisjoint S := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    exact hab (hxa.symm.trans hxb)
  have hunion :
      (⋃ a ∈ (Finset.univ : Finset (ConfigOutcome M Out c)), S a) = Set.univ := by
    ext x; simp [S]
  rw [← measure_biUnion_finset hdisj hmeas, hunion, measure_univ]

/-- Joint outcome `PMF` on configuration `c` of `M` induced by shared deterministic strategies
`f`. -/
def multiNetworkPMF (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) : PMF (ConfigOutcome M Out c) :=
  PMF.ofFintype
    (fun a ↦ sourceMeasure (M.numSources c) {x | multiNetworkEval M c f x = a})
    (multiNetworkPMF_sum_eq_one M c f hf)

/-- Pointwise `ENNReal` probability evaluation of `multiNetworkPMF`. -/
@[simp, grind =] theorem multiNetworkPMF_apply (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : ConfigOutcome M Out c) :
    multiNetworkPMF M c f hf a =
      sourceMeasure (M.numSources c) {x | multiNetworkEval M c f x = a} := by rfl

/-- Definitional unfolding of `multiNetworkPMF`. -/
theorem multiNetworkPMF_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) :
    multiNetworkPMF M c f hf = PMF.ofFintype
      (fun a ↦ sourceMeasure (M.numSources c) {x | multiNetworkEval M c f x = a})
      (by
        simpa [multiNetworkPMF_apply, tsum_fintype] using
          (multiNetworkPMF M c f hf).tsum_coe) := by
  ext a; rfl

/-- Real-valued pointwise evaluation of `multiNetworkPMF`. -/
theorem toReal_multiNetworkPMF_apply (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) (a : ConfigOutcome M Out c) :
    (multiNetworkPMF M c f hf a).toReal =
      (sourceMeasure (M.numSources c)).real {x | multiNetworkEval M c f x = a} := by
  rw [multiNetworkPMF_apply, Measure.real_def]

/-- The set $\mathcal{L}(N)$ of outcome distributions causally compatible with a single network
`N`. -/
def singleCausalCompatibleSet (N : SingleNetwork) (Out : Fin N.numStrategies → Type*)
    [∀ k, Fintype (Out k)] : Set (PMF (SingleOutcome N Out)) :=
  {p | ∃ (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)), singleNetworkPMF N f hf = p}

/-- Definitional unfolding of `singleCausalCompatibleSet`. -/
theorem singleCausalCompatibleSet_def (N : SingleNetwork) (Out : Fin N.numStrategies → Type*)
    [∀ k, Fintype (Out k)] :
    singleCausalCompatibleSet N Out =
      {p | ∃ (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
        (hf : ∀ k, IsMeasurableFiber (f k)), singleNetworkPMF N f hf = p} := by rfl

/-- Membership characterization for `singleCausalCompatibleSet`. -/
@[simp, grind =] theorem mem_singleCausalCompatibleSet_iff (N : SingleNetwork)
    (Out : Fin N.numStrategies → Type*) [∀ k, Fintype (Out k)]
    (p : PMF (SingleOutcome N Out)) :
    p ∈ singleCausalCompatibleSet N Out ↔
      ∃ (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
        (hf : ∀ k, IsMeasurableFiber (f k)), singleNetworkPMF N f hf = p := Iff.rfl

/-- The set $\mathcal{L}((\mathcal{N}_c)_{c=1}^C)$ of lists of outcome distributions causally
compatible with a multi-network scenario `M`. -/
def causalCompatibleSet (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type*)
    [∀ k, Fintype (Out k)] :
    Set (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :=
  {p | ∃ (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)), ∀ c : Fin M.numConfigs, multiNetworkPMF M c f hf = p c}

/-- Definitional unfolding of `causalCompatibleSet`. -/
theorem causalCompatibleSet_def (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type*)
    [∀ k, Fintype (Out k)] :
    causalCompatibleSet M Out =
      {p | ∃ (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
        (hf : ∀ k, IsMeasurableFiber (f k)),
        ∀ c : Fin M.numConfigs, multiNetworkPMF M c f hf = p c} := by rfl

/-- Membership characterization for `causalCompatibleSet`. -/
@[simp, grind =] theorem mem_causalCompatibleSet_iff (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type*) [∀ k, Fintype (Out k)]
    (p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    p ∈ causalCompatibleSet M Out ↔
      ∃ (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
        (hf : ∀ k, IsMeasurableFiber (f k)),
        ∀ c : Fin M.numConfigs, multiNetworkPMF M c f hf = p c := Iff.rfl

/-- A single-network distribution `p` is causally compatible with `N` iff the 1-tuple `fun _ ↦ p`
is causally compatible with `N.toMultiNetwork`. -/
theorem mem_singleCausalCompatibleSet_iff_toMultiNetwork (N : SingleNetwork)
    (Out : Fin N.numStrategies → Type*) [∀ k, Fintype (Out k)]
    (p : PMF (SingleOutcome N Out)) :
    p ∈ singleCausalCompatibleSet N Out ↔
      (fun _ : Fin N.toMultiNetwork.numConfigs ↦ p) ∈
        causalCompatibleSet N.toMultiNetwork Out := by
  have heval (f : ∀ k, (Fin (N.inputArity k) → unitInterval) → Out k)
      (c : Fin N.toMultiNetwork.numConfigs) (x : SourceSpace N.numSources) :
      multiNetworkEval N.toMultiNetwork c f x = singleNetworkEval N f x :=
    funext fun _ ↦ rfl
  refine ⟨fun ⟨f, hf, hfp⟩ ↦ ⟨f, hf, fun c ↦ ?_⟩, fun ⟨f, hf, hfp⟩ ↦ ⟨f, hf, ?_⟩⟩
  · ext a
    have h0 := congrArg (fun μ ↦ μ a) hfp
    simpa [heval f c] using h0
  · ext a
    have h0 := congrArg (fun μ ↦ μ a) (hfp 0)
    simpa [heval f 0] using h0

end CausalCompatibility

section Bilocal

/-- The bilocal (three-on-a-line) network $\mathcal{N}_{\mathrm{biloc}}$: 3 strategies, 3
agents, 2 sources, with $\mu(1) = (1)$,
$\mu(2) = (1, 2)$, $\mu(3) = (2)$. -/
@[expose] def bilocalNetwork : SingleNetwork where
  numStrategies := 3
  numAgents := 3
  numSources := 2
  inputArity := fun k ↦ match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  strategyMap := id
  connMap := fun p ↦ match p with
    | ⟨0, _⟩ => fun _ ↦ 0
    | ⟨1, _⟩ => fun i ↦ if i.1 = 0 then 0 else 1
    | ⟨2, _⟩ => fun _ ↦ 1

@[simp] theorem bilocalNetwork_numStrategies : bilocalNetwork.numStrategies = 3 := by rfl

@[simp] theorem bilocalNetwork_numAgents : bilocalNetwork.numAgents = 3 := by rfl

@[simp] theorem bilocalNetwork_numSources : bilocalNetwork.numSources = 2 := by rfl

@[simp] theorem bilocalNetwork_strategyMap :
    bilocalNetwork.strategyMap = id := by rfl

@[simp] theorem bilocalNetwork_inputArity (k : Fin bilocalNetwork.numStrategies) :
    bilocalNetwork.inputArity k = match k with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 1 := by rfl

@[simp] theorem bilocalNetwork_connMap (p : Fin bilocalNetwork.numAgents) :
    bilocalNetwork.connMap p = match p with
      | ⟨0, _⟩ => fun _ ↦ ⟨0, by decide⟩
      | ⟨1, _⟩ => fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      | ⟨2, _⟩ => fun _ ↦ ⟨1, by decide⟩ := by rfl

/-- Non-vacuity check: the bilocal causal compatibility set with binary outcomes is inhabited by
the deterministic all-zeros distribution. -/
theorem pure_zero_mem_bilocalCausalCompatibleSet :
    PMF.pure (fun _ : Fin bilocalNetwork.numAgents ↦ (0 : Fin 2)) ∈
      singleCausalCompatibleSet bilocalNetwork (fun _ ↦ Fin 2) := by
  refine ⟨fun k _ ↦ (0 : Fin 2), fun k ↦ isMeasurableFiber_const (0 : Fin 2), ?_⟩
  ext a
  rw [singleNetworkPMF_apply]
  by_cases ha : a = fun _ ↦ (0 : Fin 2)
  · subst ha
    have huniv :
        {x : SourceSpace bilocalNetwork.numSources |
          singleNetworkEval bilocalNetwork (fun _ _ ↦ (0 : Fin 2)) x = fun _ ↦ 0} =
          Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext p; rfl
    rw [huniv, measure_univ, PMF.pure_apply_self]
  · have hempty :
        {x : SourceSpace bilocalNetwork.numSources |
          singleNetworkEval bilocalNetwork (fun _ _ ↦ (0 : Fin 2)) x = a} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact ha (h.symm.trans rfl)
    rw [hempty, measure_empty, PMF.pure_apply]
    simp [ha]

end Bilocal

end Papers.arxiv_2202_04103
