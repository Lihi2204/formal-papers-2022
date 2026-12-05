module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications",
   arXiv:2210.12040 (v1), https://arxiv.org/abs/2210.12040. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Enriched.Poset.Category
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Emergent Semantic Communications (`arXiv:2210.12040v1`)

Canonical carriers and formal definitions for the emergent semantic communication (ESC) system of
Thomas and Saad (`arXiv:2210.12040v1`):
1. The `[0, 1]` symmetric monoidal closed poset `unitIntervalSMC`, syntax categories,
   representable copresheaves, semantic information `S(x | c)`, semantic similarity `Z_{xy}`, and
   semantic distance `‖z - ẑ‖_S` (Section III.B, Appendix B).
2. The two-player contextual signaling game `(C, W, U, M_s, M_l)`, speaker/listener semantic
   utilities, constrained local Nash equilibria, and separating/pooling/partial-pooling equilibria
   (Section II.B, Section III.C-E).
3. Structural causal DAGs (`CausalSCM`), interventional distributions, GFlowNet flow-matching loss,
   smooth LNN formula evaluation (`Real.sigmoid`), semantic distortion, causal influence, and
   semantic effectiveness (Section II.A, Section IV.C-E).
4. A non-degenerate finite standing-hypothesis witness `standing_hypotheses_inhabited`.

## Source correspondence

- `main.tex` (`arXiv:2210.12040v1`): Sections II, III, IV,
  and Appendix B.

## Formalization notes

See `Papers/arxiv_2210_12040/README.md` (`## Formalization Notes`) for statement discrepancies
and formal refutations.
-/

public section

open scoped BigOperators unitInterval

namespace Papers.arxiv_2210_12040

open CategoryTheory.PosetEnriched InformationTheory ProbabilityTheory

/-! ### 1. Enriched Category on `[0, 1]` and Semantic Information Measures -/

/-- Helper checking that `y / x` belongs to `unitInterval` when `x > y`. -/
private lemma unitInterval_div_mem {x y : unitInterval} (h : ¬ x ≤ y) :
    (y : ℝ) / (x : ℝ) ∈ unitInterval := by
  have hyx : (y : ℝ) < (x : ℝ) := not_le.mp h
  have hy0 : 0 ≤ (y : ℝ) := unitInterval.nonneg y
  have hx0 : 0 < (x : ℝ) := lt_of_le_of_lt hy0 hyx
  exact unitInterval.div_mem hy0 hx0.le hyx.le

/-- The symmetric monoidal closed poset `([0, 1], ≤, *, 1, ⊸)` on Mathlib's `unitInterval`. -/
noncomputable def unitIntervalSMC : SymMonClosedPoset unitInterval :=
  SymMonClosedPoset.ofAdjointRight
    { tensor := (· * ·)
      unit := 1
      tensor_mono := fun {x x' y y'} hx hy ↦ mul_le_mul' hx hy
      tensor_assoc := fun x y z ↦ (mul_assoc x y z).symm
      unit_tensor := one_mul
      tensor_unit := mul_one
      tensor_comm := mul_comm }
    (fun x y ↦ if h : x ≤ y then 1 else ⟨(y : ℝ) / (x : ℝ), unitInterval_div_mem h⟩)
    fun x y z ↦ by
      dsimp only
      split_ifs with hyz
      · refine ⟨fun _ ↦ unitInterval.le_one', fun _ ↦ ?_⟩
        exact (mul_le_of_le_one_left (unitInterval.nonneg y) (unitInterval.le_one x)).trans hyz
      · have hzy : (z : ℝ) < (y : ℝ) := not_le.mp hyz
        have hy0 : 0 < (y : ℝ) := lt_of_le_of_lt (unitInterval.nonneg z) hzy
        change (x : ℝ) * (y : ℝ) ≤ (z : ℝ) ↔ (x : ℝ) ≤ (z : ℝ) / (y : ℝ)
        exact (le_div_iff₀ hy0).symm

/-- Definitional unfolding of `unitIntervalSMC.tensor`. -/
@[simp] theorem unitIntervalSMC_tensor (x y : unitInterval) :
    unitIntervalSMC.tensor x y = x * y := by
  unfold unitIntervalSMC; rfl

/-- Definitional unfolding of `unitIntervalSMC.unit`. -/
@[simp] theorem unitIntervalSMC_unit : unitIntervalSMC.unit = 1 := by
  unfold unitIntervalSMC; rfl

/-- Evaluation of `unitIntervalSMC.ihom` when `x ≤ y`. -/
@[simp] theorem unitIntervalSMC_ihom_of_le {x y : unitInterval} (h : x ≤ y) :
    unitIntervalSMC.ihom x y = 1 := by
  simp [unitIntervalSMC, h]

/-- Real coercion of `unitIntervalSMC.ihom x y` for arbitrary `x, y : unitInterval`. -/
@[simp] theorem unitIntervalSMC_ihom_coe (x y : unitInterval) :
    ((unitIntervalSMC.ihom x y : unitInterval) : ℝ) =
      if x ≤ y then 1 else (y : ℝ) / (x : ℝ) := by
  unfold unitIntervalSMC
  rw [SymMonClosedPoset.ofAdjointRight_ihom]
  split_ifs <;> rfl

/-- Pointwise representable copresheaf `h^x(y) = π(y | x, c)` if `x ≤ y` and `0` otherwise
(Appendix B, `main.tex:1085`). -/
def representableCopresheafFun {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (x y : W) : ℝ :=
  if le x y then condProb x y else 0

/-- Definitional equality for `representableCopresheafFun`. -/
lemma representableCopresheafFun_def {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) :
    representableCopresheafFun le condProb = fun x y ↦ if le x y then condProb x y else 0 := by
  rfl

/-- Evaluation lemma for `representableCopresheafFun`. -/
@[simp] lemma representableCopresheafFun_apply {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (x y : W) :
    representableCopresheafFun le condProb x y = if le x y then condProb x y else 0 := by
  rfl

/-- Finite support `H^x = {y | x ≤ y ∧ 0 < condProb x y}` of a representable copresheaf. -/
noncomputable def copresheafSupport {W : Type*} [Fintype W] (le : W → W → Prop)
    (condProb : W → W → ℝ) (x : W) : Finset W := by
  classical
  exact Finset.univ.filter fun y ↦ le x y ∧ 0 < condProb x y

/-- Membership characterization for `copresheafSupport`. -/
@[simp] lemma mem_copresheafSupport {W : Type*} [Fintype W] (le : W → W → Prop)
    (condProb : W → W → ℝ) (x y : W) :
    y ∈ copresheafSupport le condProb x ↔ le x y ∧ 0 < condProb x y := by
  classical
  simp [copresheafSupport]

/-- Pointwise semantic information `S(y; x | c)` (`main.tex:514`). -/
noncomputable def pointwiseSemanticInfo {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (prior : W → ℝ) (y x : W) : ℝ :=
  if le x y then Real.log (condProb x y / prior y) else 0

/-- Definitional equality for `pointwiseSemanticInfo`. -/
lemma pointwiseSemanticInfo_def {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (prior : W → ℝ) (y x : W) :
    pointwiseSemanticInfo le condProb prior y x =
      if le x y then Real.log (condProb x y / prior y) else 0 := by
  rfl

/-- Semantic information `S(x | c)` conveyed by expression `x` over support `H x`
(Lemma 2, `main.tex:502`). -/
noncomputable def semanticInfo {W : Type*} (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W) : ℝ :=
  ∑ y ∈ H x, condProb x y * Real.log (condProb x y / prior y)

/-- Definitional equality for `semanticInfo`. -/
lemma semanticInfo_def {W : Type*} (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W) :
    semanticInfo H condProb prior x =
      ∑ y ∈ H x, condProb x y * Real.log (condProb x y / prior y) := by
  rfl

/-- Semantic similarity `Z_{xy}` between two objects `x` and `y`
(Corollary 1, `main.tex:549`). -/
noncomputable def semanticSimilarity {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) : ℝ :=
  Real.sqrt (((∑ z ∈ H x ∩ H y, h x z) / ∑ z ∈ H x, h x z) *
    ((∑ z ∈ H x ∩ H y, h y z) / ∑ z ∈ H y, h y z))

/-- Definitional equality for `semanticSimilarity`. -/
lemma semanticSimilarity_def {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) :
    semanticSimilarity H h x y =
      Real.sqrt (((∑ z ∈ H x ∩ H y, h x z) / ∑ z ∈ H x, h x z) *
        ((∑ z ∈ H x ∩ H y, h y z) / ∑ z ∈ H y, h y z)) := by
  rfl

/-- Weighted Hamming semantic distance `‖z - ẑ‖_S` between copresheaf supports
(Appendix D, `main.tex:1210`). -/
noncomputable def semanticDistance {W : Type*} [DecidableEq W] (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (z zHat : W) : ℝ :=
  ∑ y ∈ H z \ (H z ∩ H zHat), pointwiseSemanticInfo le condProb prior y z

/-- Definitional equality for `semanticDistance`. -/
lemma semanticDistance_def {W : Type*} [DecidableEq W] (H : W → Finset W)
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ)
    (z zHat : W) :
    semanticDistance H le condProb prior z zHat =
      ∑ y ∈ H z \ (H z ∩ H zHat), pointwiseSemanticInfo le condProb prior y z := by
  rfl

/-! ### 2. Two-Player Contextual Signaling Game -/

/-- Valid speaker transmit policies: for each state `z`, `π_s z` is a probability distribution
over the finite representation vocabulary `U`. -/
def IsValidSpeakerPolicy {W U : Type*} [Fintype U] (πs : W → U → ℝ) : Prop :=
  ∀ z : W, IsProbDist (πs z)

/-- Characterization of `IsValidSpeakerPolicy`. -/
@[simp] lemma isValidSpeakerPolicy_iff {W U : Type*} [Fintype U] {πs : W → U → ℝ} :
    IsValidSpeakerPolicy πs ↔ ∀ z : W, IsProbDist (πs z) := by
  rfl

/-- Valid listener inference policies: for each signal `u`, `π_l u` is a joint probability
distribution over reconstructed state-context pairs `W × C`. -/
def IsValidListenerPolicy {U W C : Type*} [Fintype W] [Fintype C]
    (πl : U → W × C → ℝ) : Prop :=
  ∀ u : U, IsProbDist (πl u)

/-- Characterization of `IsValidListenerPolicy`. -/
@[simp] lemma isValidListenerPolicy_iff {U W C : Type*} [Fintype W] [Fintype C]
    {πl : U → W × C → ℝ} :
    IsValidListenerPolicy πl ↔ ∀ u : U, IsProbDist (πl u) := by
  rfl

/-- A two-player contextual signaling game `(C, W, U, M_s, M_l)` with finite context set `C`,
finite syntactic space `W`, finite representation vocabulary `U`, context and state distributions,
state semantic information `S_s(z | c)`, similarity `Z`, transmission cost `c(u)`, and budget `D`
(Section II.B and Section III.C, `main.tex:411, 568`). -/
structure SignalingGame (C W U : Type*) [Fintype C] [Fintype W] [Fintype U] where
  /-- Prior distribution `π(c)` over communication contexts. -/
  ctxPrior : C → ℝ
  /-- `ctxPrior` is a valid probability distribution. -/
  hCtxPrior : IsProbDist ctxPrior
  /-- Conditional distribution `π(z | c)` of syntactic states in context `c`. -/
  stateCond : C → W → ℝ
  /-- For each context `c`, `stateCond c` is a valid probability distribution. -/
  hStateCond : ∀ c : C, IsProbDist (stateCond c)
  /-- Nonnegative semantic information `S_s(z | [z_{t-1}], c)` of state `z` in context `c`. -/
  stateSemanticInfo : C → W → ℝ
  /-- Nonnegativity of `stateSemanticInfo`. -/
  hSemInfoNonneg : ∀ c : C, ∀ z : W, 0 ≤ stateSemanticInfo c z
  /-- Semantic similarity matrix `Z_{ẑ z} ∈ [0, 1]`. -/
  similarity : W → W → ℝ
  /-- Bounds `0 ≤ Z_{ẑ z} ≤ 1`. -/
  hSimMem : ∀ z₁ z₂ : W, similarity z₁ z₂ ∈ unitInterval
  /-- Cost `c(u)` of transmitting signal `u ∈ U`. -/
  transmitCost : U → ℝ
  /-- Expected cost-plus-surprisal constraint bound `D`. -/
  costBound : ℝ

namespace SignalingGame

section Utilities
variable {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]

/-- Marginal signal probability `π(u | c) = ∑ z, π_s(u | z) * π(z | c)` (`main.tex:530`). -/
def signalMarg (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) (u : U) : ℝ :=
  ∑ z : W, πs z u * G.stateCond c z

/-- Definitional unfolding of `SignalingGame.signalMarg`. -/
lemma signalMarg_def (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) (u : U) :
    G.signalMarg πs c u = ∑ z : W, πs z u * G.stateCond c z := by
  rfl

/-- Expected semantic information conveyed by speaker under `π_s` in context `c`
(`main.tex:529`). -/
noncomputable def expectedSpeakerSemanticInfo (G : SignalingGame C W U) (πs : W → U → ℝ)
    (c : C) : ℝ :=
  ∑ z : W, G.stateCond c z *
    (∑ u : U, πs z u * Real.log (πs z u / G.signalMarg πs c u)) * G.stateSemanticInfo c z

/-- Definitional unfolding of `expectedSpeakerSemanticInfo`. -/
lemma expectedSpeakerSemanticInfo_def (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) :
    G.expectedSpeakerSemanticInfo πs c = ∑ z : W, G.stateCond c z *
      (∑ u : U, πs z u * Real.log (πs z u / G.signalMarg πs c u)) *
      G.stateSemanticInfo c z := by
  rfl

/-- Speaker objective utility `-E_{u}[S_s]` maximized in Eq. (`7a`) (`main.tex:571`). -/
noncomputable def speakerUtility (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) : ℝ :=
  -G.expectedSpeakerSemanticInfo πs c

/-- Definitional unfolding of `speakerUtility`. -/
lemma speakerUtility_def (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) :
    G.speakerUtility πs c = -G.expectedSpeakerSemanticInfo πs c := by
  rfl

/-- Expected cost-plus-surprisal constraint functional `E[V(π_s, π_l)]` in context `c`
(`main.tex:576`). -/
noncomputable def expectedCostSurprisal (G : SignalingGame C W U) (πs : W → U → ℝ)
    (πl : U → W × C → ℝ) (c : C) : ℝ :=
  ∑ z : W, G.stateCond c z * ∑ u : U, πs z u * (G.transmitCost u - Real.log (πl u (z, c)))

/-- Definitional unfolding of `expectedCostSurprisal`. -/
lemma expectedCostSurprisal_def (G : SignalingGame C W U) (πs : W → U → ℝ)
    (πl : U → W × C → ℝ) (c : C) :
    G.expectedCostSurprisal πs πl c =
      ∑ z : W, G.stateCond c z *
        ∑ u : U, πs z u * (G.transmitCost u - Real.log (πl u (z, c))) := by
  rfl

/-- Listener objective utility `E_{u}[S_l]` in context `c` (`main.tex:557, 1134`). -/
noncomputable def listenerUtility (G : SignalingGame C W U) (πs : W → U → ℝ)
    (πl : U → W × C → ℝ) (c : C) : ℝ :=
  ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
    ∑ u : U, πs z u * ∑ p : W × C,
      πl u p * Real.log (πl u p / G.stateCond p.2 p.1) * G.similarity p.1 z

/-- Definitional unfolding of `listenerUtility`. -/
lemma listenerUtility_def (G : SignalingGame C W U) (πs : W → U → ℝ)
    (πl : U → W × C → ℝ) (c : C) :
    G.listenerUtility πs πl c = ∑ z : W, G.stateCond c z * G.stateSemanticInfo c z *
      ∑ u : U, πs z u * ∑ p : W × C,
        πl u p * Real.log (πl u p / G.stateCond p.2 p.1) * G.similarity p.1 z := by
  rfl

/-- Local generalized Nash equilibrium predicate for context `c` (Definition 5, `main.tex:578`):
there exist open sets `Ms` around `πs*` and `Ml` around `πl*` (in the sup-norm product topology on
finite function spaces) such that `πs*` and `πl*` are feasible and unilaterally optimal on `Ms`
and `Ml` respectively. -/
def IsLocalSignalingNE (G : SignalingGame C W U) (c : C)
    (πsStar : W → U → ℝ) (πlStar : U → W × C → ℝ) : Prop :=
  IsValidSpeakerPolicy πsStar ∧ IsValidListenerPolicy πlStar ∧
  G.expectedCostSurprisal πsStar πlStar c ≤ G.costBound ∧
  (∃ Ms : Set (W → U → ℝ), IsOpen Ms ∧ πsStar ∈ Ms ∧
    ∀ πs ∈ Ms, IsValidSpeakerPolicy πs →
      G.expectedCostSurprisal πs πlStar c ≤ G.costBound →
      G.speakerUtility πs c ≤ G.speakerUtility πsStar c) ∧
  (∃ Ml : Set (U → W × C → ℝ), IsOpen Ml ∧ πlStar ∈ Ml ∧
    ∀ πl ∈ Ml, IsValidListenerPolicy πl →
      G.listenerUtility πsStar πl c ≤ G.listenerUtility πsStar πlStar c)

/-- Definitional unfolding of `IsLocalSignalingNE`. -/
lemma isLocalSignalingNE_def (G : SignalingGame C W U) (c : C)
    (πsStar : W → U → ℝ) (πlStar : U → W × C → ℝ) :
    G.IsLocalSignalingNE c πsStar πlStar =
      (IsValidSpeakerPolicy πsStar ∧ IsValidListenerPolicy πlStar ∧
      G.expectedCostSurprisal πsStar πlStar c ≤ G.costBound ∧
      (∃ Ms : Set (W → U → ℝ), IsOpen Ms ∧ πsStar ∈ Ms ∧
        ∀ πs ∈ Ms, IsValidSpeakerPolicy πs →
          G.expectedCostSurprisal πs πlStar c ≤ G.costBound →
          G.speakerUtility πs c ≤ G.speakerUtility πsStar c) ∧
      (∃ Ml : Set (U → W × C → ℝ), IsOpen Ml ∧ πlStar ∈ Ml ∧
        ∀ πl ∈ Ml, IsValidListenerPolicy πl →
          G.listenerUtility πsStar πl c ≤ G.listenerUtility πsStar πlStar c)) := by
  rfl

end Utilities

/-- Separating deterministic encoder policy: distinct states map injectively to signals
(Definition 6, `main.tex:678`). -/
def IsSeparatingPolicy {W U : Type*} (πs : W → U → ℝ) : Prop :=
  ∃ f : W → U, Function.Injective f ∧ ∀ z : W, πs z (f z) = 1

/-- Definitional characterization of `IsSeparatingPolicy`. -/
lemma isSeparatingPolicy_def {W U : Type*} (πs : W → U → ℝ) :
    IsSeparatingPolicy πs =
      (∃ f : W → U, Function.Injective f ∧ ∀ z : W, πs z (f z) = 1) := by
  rfl

/-- Pooling encoder policy: every state sends the same signal `u₀`
(Definition 6, `main.tex:679`). -/
def IsPoolingPolicy {W U : Type*} (πs : W → U → ℝ) : Prop :=
  ∃ u₀ : U, ∀ z : W, πs z u₀ = 1

/-- Definitional characterization of `IsPoolingPolicy`. -/
lemma isPoolingPolicy_def {W U : Type*} (πs : W → U → ℝ) :
    IsPoolingPolicy πs = (∃ u₀ : U, ∀ z : W, πs z u₀ = 1) := by
  rfl

/-- Partial pooling deterministic encoder policy: `|U| < |W|` and states partition into cells
mapped to signals, without pooling all states onto a single signal
(Definition 6, `main.tex:679`). -/
def IsPartialPoolingPolicy {W U : Type*} [Fintype W] [Fintype U] (πs : W → U → ℝ) : Prop :=
  Fintype.card U < Fintype.card W ∧ ¬ IsPoolingPolicy πs ∧
    ∃ f : W → U, ∀ z : W, πs z (f z) = 1

/-- Definitional characterization of `IsPartialPoolingPolicy`. -/
lemma isPartialPoolingPolicy_def {W U : Type*} [Fintype W] [Fintype U] (πs : W → U → ℝ) :
    IsPartialPoolingPolicy πs =
      (Fintype.card U < Fintype.card W ∧ ¬ IsPoolingPolicy πs ∧
        ∃ f : W → U, ∀ z : W, πs z (f z) = 1) := by
  rfl

/-- Every partial pooling policy maps at least two distinct states to the same signal. -/
theorem IsPartialPoolingPolicy.exists_collision {W U : Type*} [Fintype W] [Fintype U]
    {πs : W → U → ℝ} (h : IsPartialPoolingPolicy πs) :
    ∃ z₁ z₂ : W, z₁ ≠ z₂ ∧ ∃ u : U, πs z₁ u = 1 ∧ πs z₂ u = 1 := by
  rcases h with ⟨hcard, _, f, hf⟩
  obtain ⟨z₁, z₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact ⟨z₁, z₂, hne, f z₁, hf z₁, heq ▸ hf z₂⟩

end SignalingGame

/-! ### 3. Causal SCMs, Neuro-Symbolic Formulas, GFlowNet Loss, and Distortion Metrics -/

/-- Structural causal model (SCM) over a finite acyclic directed graph `dag : Digraph V` with
conditional probability tables `cpt` (`main.tex:371`). -/
structure CausalSCM (V : Type*) [Fintype V] (α : V → Type*) [∀ v, Fintype (α v)] where
  /-- Underlying directed graph of causal parents. -/
  dag : Digraph V
  /-- Acyclicity of `dag`. -/
  acyclic : dag.IsAcyclic
  /-- Conditional probability tables `p(s_v | pa(s_v))`. -/
  cpt : ∀ v : V, (∀ w : dag.inNeighborSet v, α w.1) → α v → ℝ
  /-- Each conditional table row is a valid probability distribution. -/
  hcpt : IsCondProbTableFamily dag cpt

/-- Interventional SCM replacing the conditional tables on intervened nodes `I_G`
(`main.tex:381`). -/
@[expose] def CausalSCM.intervene {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    (M : CausalSCM V α) (I_G : Set V) [DecidablePred (· ∈ I_G)]
    (newCpt : ∀ v : V, (∀ w : M.dag.inNeighborSet v, α w.1) → α v → ℝ)
    (hNew : IsCondProbTableFamily M.dag newCpt) : CausalSCM V α where
  dag := M.dag
  acyclic := M.acyclic
  cpt v := if v ∈ I_G then newCpt v else M.cpt v
  hcpt v u := by
    by_cases hv : v ∈ I_G
    · simpa [hv] using hNew v u
    · simpa [hv] using M.hcpt v u

/-- Evaluation of the intervened SCM's `cpt` at any node `v`. -/
@[simp] lemma CausalSCM.intervene_cpt {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] (M : CausalSCM V α) (I_G : Set V) [DecidablePred (· ∈ I_G)]
    (newCpt : ∀ v : V, (∀ w : M.dag.inNeighborSet v, α w.1) → α v → ℝ)
    (hNew : IsCondProbTableFamily M.dag newCpt) (v : V) :
    (M.intervene I_G newCpt hNew).cpt v = if v ∈ I_G then newCpt v else M.cpt v := by
  rfl

/-- Functional structural causal model `s_i = f_i(pa(s_i), v_i)` driven by independent exogenous
noise variables `noise v` with distributions `noiseDist v` (`main.tex:367-368`). -/
structure FunctionalCausalSCM (V : Type*) [Fintype V] (α : V → Type*)
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] where
  /-- Underlying directed graph of causal parents. -/
  dag : Digraph V
  /-- Acyclicity of `dag`. -/
  acyclic : dag.IsAcyclic
  /-- Exogenous noise type at each node `v`. -/
  noise : V → Type*
  /-- Finiteness of each exogenous noise space. -/
  [instFintypeNoise : ∀ v, Fintype (noise v)]
  /-- Exogenous noise distribution `p(v_i)` at each node. -/
  noiseDist : ∀ v : V, PMF (noise v)
  /-- Deterministic structural assignment `s_v = mech v pa(s_v) ε_v`. -/
  mech : ∀ v : V, (∀ w : dag.inNeighborSet v, α w.1) → noise v → α v

scoped[Papers.arxiv_2210_12040] attribute [instance] FunctionalCausalSCM.instFintypeNoise

/-- Induced conditional probability table `p(s_v | pa(s_v))` obtained by pushing forward the
exogenous noise distribution `noiseDist v` through `mech v pa` (`main.tex:368`). -/
noncomputable def FunctionalCausalSCM.inducedCpt {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (M : FunctionalCausalSCM V α) (v : V)
    (pa : ∀ w : M.dag.inNeighborSet v, α w.1) (a : α v) : ℝ :=
  ((M.noiseDist v).map (M.mech v pa) a).toReal

/-- Definitional unfolding of `FunctionalCausalSCM.inducedCpt`. -/
lemma FunctionalCausalSCM.inducedCpt_def {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (M : FunctionalCausalSCM V α) (v : V)
    (pa : ∀ w : M.dag.inNeighborSet v, α w.1) (a : α v) :
    M.inducedCpt v pa a = ((M.noiseDist v).map (M.mech v pa) a).toReal := by
  rfl

/-- Every `FunctionalCausalSCM` induces a valid `CausalSCM` via noise pushforward
(`main.tex:367-371`). -/
noncomputable def FunctionalCausalSCM.toCausalSCM {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (M : FunctionalCausalSCM V α) : CausalSCM V α where
  dag := M.dag
  acyclic := M.acyclic
  cpt := M.inducedCpt
  hcpt v pa := by
    let q : PMF (α v) := (M.noiseDist v).map (M.mech v pa)
    exact isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩

/-- `[0, 1]`-enriched Horn formula `(l_0 ⊗ ... ⊗ l_{K-1}) ⊸ concl` evaluating
`l_1 ∧ ... ∧ l_{D-1} ⇒ l_D` in `unitIntervalSMC` (Eq. (4), `main.tex:397`). -/
noncomputable def enrichedHornFormula {K : ℕ} (antecedents : Fin K → unitInterval)
    (consequent : unitInterval) : unitInterval :=
  unitIntervalSMC.ihom (Finset.univ.prod antecedents) consequent

/-- Definitional unfolding of `enrichedHornFormula`. -/
lemma enrichedHornFormula_def {K : ℕ} (antecedents : Fin K → unitInterval)
    (consequent : unitInterval) :
    enrichedHornFormula antecedents consequent =
      unitIntervalSMC.ihom (Finset.univ.prod antecedents) consequent := by
  rfl

/-- Smooth LNN Horn implication `σ(β - ∑ k, wAnt k * antecedents k - wConcl * (1 - consequent))`
evaluating `l_1 ∧ ... ∧ l_{D-1} ⇒ l_D` (Eq. (4), `main.tex:397`). -/
noncomputable def lnnHornFormula {K : ℕ} (β : ℝ) (wAnt : Fin K → ℝ) (wConcl : ℝ)
    (antecedents : Fin K → ℝ) (consequent : ℝ) : ℝ :=
  Real.sigmoid (β - (∑ k : Fin K, wAnt k * antecedents k) - wConcl * (1 - consequent))

/-- Definitional unfolding of `lnnHornFormula`. -/
lemma lnnHornFormula_def {K : ℕ} (β : ℝ) (wAnt : Fin K → ℝ) (wConcl : ℝ)
    (antecedents : Fin K → ℝ) (consequent : ℝ) :
    lnnHornFormula β wAnt wConcl antecedents consequent =
      Real.sigmoid (β - (∑ k : Fin K, wAnt k * antecedents k) - wConcl * (1 - consequent)) := by
  rfl

/-- Pairwise LNN conjunction activation `Real.sigmoid (β - ⟨w₁, 1 - z₁⟩ - ⟨w₂, 1 - z₂⟩)`
(`main.tex:781`). -/
noncomputable def lnnPairCombine {d : Type*} [Fintype d] (β : ℝ) (w₁ w₂ z₁ z₂ : d → ℝ) : ℝ :=
  Real.sigmoid (β - (∑ i, w₁ i * (1 - z₁ i)) - ∑ i, w₂ i * (1 - z₂ i))

/-- Definitional unfolding of `lnnPairCombine`. -/
lemma lnnPairCombine_def {d : Type*} [Fintype d] (β : ℝ) (w₁ w₂ z₁ z₂ : d → ℝ) :
    lnnPairCombine β w₁ w₂ z₁ z₂ =
      Real.sigmoid (β - (∑ i, w₁ i * (1 - z₁ i)) - ∑ i, w₂ i * (1 - z₂ i)) := by
  rfl

/-- Semantic distortion `E_t(z, ẑ) = ∑ i, (φ_i(z) - φ_i(ẑ))^2` (`main.tex:807`). -/
def semanticDistortion {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z zHat : W) : ℝ :=
  ∑ i : Fin L, (Φ z i - Φ zHat i) ^ 2

/-- Definitional unfolding of `semanticDistortion`. -/
lemma semanticDistortion_def {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (z zHat : W) :
    semanticDistortion L Φ z zHat = ∑ i : Fin L, (Φ z i - Φ zHat i) ^ 2 := by
  rfl

/-- Semantic message space `{ẑ | H ẑ = H z}` around state `z` (`main.tex:817`). -/
def semanticMessageSpace {W : Type*} (H : W → Finset W) (z : W) : Set W :=
  {zHat : W | H zHat = H z}

/-- Membership characterization for `semanticMessageSpace`. -/
@[simp] lemma mem_semanticMessageSpace_iff {W : Type*} (H : W → Finset W) (z zHat : W) :
    zHat ∈ semanticMessageSpace H z ↔ H zHat = H z := by
  rfl

/-- Thresholded semantic message space `{ẑ | E_t(z, ẑ) ≤ δ ∧ (S z - S ẑ)^2 = 0}`
(`main.tex:815`). -/
def deltaSemanticMessageSpace {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ) (S : W → ℝ)
    (δ : ℝ) (z : W) : Set W :=
  {zHat : W | semanticDistortion L Φ z zHat ≤ δ ∧ (S z - S zHat) ^ 2 = 0}

/-- Membership characterization for `deltaSemanticMessageSpace`. -/
@[simp] lemma mem_deltaSemanticMessageSpace_iff {W : Type*} (L : ℕ) (Φ : W → Fin L → ℝ)
    (S : W → ℝ) (δ : ℝ) (z zHat : W) :
    zHat ∈ deltaSemanticMessageSpace L Φ S δ z ↔
      semanticDistortion L Φ z zHat ≤ δ ∧ (S z - S zHat) ^ 2 = 0 := by
  rfl

/-- Causal influence `C_t` measured via discrete KL divergence between ideal action policy and
channel-mediated reconstructed action distribution (`main.tex:830`). -/
noncomputable def causalInfluence {A : Type*} [Fintype A]
    (pIdeal pReconstructed : A → ℝ) : ℝ :=
  discreteKLDiv pIdeal pReconstructed

/-- Definitional unfolding of `causalInfluence`. -/
lemma causalInfluence_def {A : Type*} [Fintype A] (pIdeal pReconstructed : A → ℝ) :
    causalInfluence pIdeal pReconstructed = discreteKLDiv pIdeal pReconstructed := by
  rfl

/-- Semantic effectiveness `C'_t = 1 / (1 + C_t)` (`main.tex:834`). -/
noncomputable def semanticEffectiveness (c_t : ℝ) : ℝ :=
  1 / (1 + c_t)

/-- Definitional unfolding of `semanticEffectiveness`. -/
lemma semanticEffectiveness_def (c_t : ℝ) :
    semanticEffectiveness c_t = 1 / (1 + c_t) := by
  rfl

/-- GFlowNet flow-matching loss `L_θ(τ)` over trajectory states `τ` (`main.tex:863`). -/
def gflowNetLoss {S A : Type*} [DecidableEq S]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (F : S → A → ℝ) (R : S → ℝ) : ℝ :=
  ∑ s' ∈ τ, ((∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'), F p.1 p.2) -
    R s' - ∑ a' ∈ availAct s', F s' a') ^ 2

/-- Definitional unfolding of `gflowNetLoss`. -/
lemma gflowNetLoss_def {S A : Type*} [DecidableEq S]
    (τ : Finset S) (trans : S → A → S) (incomingAct : Finset (S × A)) (availAct : S → Finset A)
    (F : S → A → ℝ) (R : S → ℝ) :
    gflowNetLoss τ trans incomingAct availAct F R =
      ∑ s' ∈ τ, ((∑ p ∈ incomingAct.filter (fun p ↦ trans p.1 p.2 = s'), F p.1 p.2) -
        R s' - ∑ a' ∈ availAct s', F s' a') ^ 2 := by
  rfl

/-! ### 4. Joint Non-Vacuity Witness for Standing Hypotheses -/

/-- Joint non-vacuity witness on nontrivial finite alphabets (`Fin 2`, `Fin 3`): a valid
signaling game with non-uniform prior, non-zero semantic information, non-constant similarity,
strictly Slater-feasible policies, and a valid causal DAG on `Fin 3` with nontrivial
parent-dependent Bayesian network CPTs. -/
theorem standing_hypotheses_inhabited :
    ∃ (G : SignalingGame (Fin 2) (Fin 3) (Fin 2))
      (M : CausalSCM (Fin 3) (fun _ ↦ Bool))
      (πs : Fin 3 → Fin 2 → ℝ) (πl : Fin 2 → Fin 3 × Fin 2 → ℝ),
      IsValidSpeakerPolicy πs ∧ IsValidListenerPolicy πl ∧
      G.expectedCostSurprisal πs πl 0 < G.costBound ∧
      M.dag ≠ ⊥ ∧ 0 < G.stateSemanticInfo 0 0 ∧
      (∃ z₁ z₂ : Fin 3, G.similarity z₁ z₂ < 1) ∧
      Nonempty (M.dag.inNeighborSet 1) ∧
      M.cpt 1 (fun _ ↦ true) true ≠ M.cpt 1 (fun _ ↦ false) true := by
  let G : SignalingGame (Fin 2) (Fin 3) (Fin 2) :=
    { ctxPrior := binaryPrior (1 / 2)
      hCtxPrior := isProbDist_binaryPrior (by norm_num) (by norm_num)
      stateCond := fun _ z ↦ if z = 0 then 1 / 2 else 1 / 4
      hStateCond := fun _ ↦ ⟨fun z ↦ by fin_cases z <;> norm_num,
        by simp [Fin.sum_univ_three]; norm_num⟩
      stateSemanticInfo := fun _ _ ↦ 1
      hSemInfoNonneg := fun _ _ ↦ by norm_num
      similarity := fun z₁ z₂ ↦ if z₁ = z₂ then 1 else 0
      hSimMem := fun z₁ z₂ ↦ by
        split_ifs <;> [exact unitInterval.one_mem; exact unitInterval.zero_mem]
      transmitCost := fun _ ↦ 0
      costBound := 10 }
  let D : Digraph (Fin 3) := { Adj := fun u v ↦ u < v }
  have hAcyc : D.IsAcyclic := by
    intro v hv
    have hlt : ∀ ⦃a b : Fin 3⦄, Relation.TransGen D.Adj a b → a < b := by
      intro a b hab
      induction hab with
      | single h => exact h
      | tail _ h ih => exact ih.trans h
    exact lt_irrefl v (hlt hv)
  have h01 : (0 : Fin 3) ∈ D.inNeighborSet 1 := by
    change (0 : Fin 3) < 1
    decide
  let M : CausalSCM (Fin 3) (fun _ ↦ Bool) :=
    { dag := D
      acyclic := hAcyc
      cpt := fun v pa b ↦
        if hv : v = 1 then
          if pa ⟨0, hv ▸ h01⟩ then (if b then 3 / 4 else 1 / 4)
          else (if b then 1 / 4 else 3 / 4)
        else if b then 1 / 2 else 1 / 2
      hcpt := fun v pa ↦ by
        by_cases hv : v = 1
        · subst hv
          by_cases hpa : pa ⟨0, h01⟩ = true
          · refine isProbDist_iff.mpr ⟨fun b ↦ by
              cases b <;> simp only [hpa, ↓reduceIte, Bool.false_eq_true] <;> norm_num, ?_⟩
            simp only [Fintype.sum_bool, ↓reduceDIte, hpa, ↓reduceIte, Bool.false_eq_true]
            norm_num
          · refine isProbDist_iff.mpr ⟨fun b ↦ by
              cases b <;> simp only [hpa, ↓reduceIte, Bool.false_eq_true] <;> norm_num, ?_⟩
            simp only [Fintype.sum_bool, ↓reduceDIte, hpa, Bool.false_eq_true, ↓reduceIte]
            norm_num
        · refine isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> simp [hv], ?_⟩
          simp only [Fintype.sum_bool, hv, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          norm_num }
  let πs : Fin 3 → Fin 2 → ℝ := fun _ u ↦ if u = 0 then 1 / 2 else 1 / 2
  let πl : Fin 2 → Fin 3 × Fin 2 → ℝ := fun _ _ ↦ (6 : ℝ)⁻¹
  refine ⟨G, M, πs, πl, ?_, ?_, ?_, ?_, by norm_num, ⟨0, 1, by simp [G]⟩, ⟨⟨0, h01⟩⟩, ?_⟩
  · intro _
    dsimp only [πs]
    exact isProbDist_iff.mpr
      ⟨fun u ↦ by fin_cases u <;> norm_num, by simp⟩
  · intro _
    dsimp only [πl]
    exact isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp⟩
  · simp only [SignalingGame.expectedCostSurprisal_def, G, πs, πl]
    have hlt : -Real.log ((6 : ℝ)⁻¹) < 10 := by
      rw [Real.log_inv, neg_neg]
      have h6 : (6 : ℝ) < Real.exp 10 := by
        have := Real.add_one_lt_exp (show (10 : ℝ) ≠ 0 by norm_num)
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h6
    calc
      ∑ z : Fin 3, (if z = 0 then (1 : ℝ) / 2 else 1 / 4) *
          ∑ u : Fin 2, (1 / 2 : ℝ) * (0 - Real.log (6 : ℝ)⁻¹)
        = -Real.log ((6 : ℝ)⁻¹) := by
          simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq,
            Fin.sum_univ_two]
          ring
      _ < 10 := hlt
  · intro hbot
    have hadj : M.dag.Adj 0 1 := by change (0 : Fin 3) < 1; decide
    rw [hbot] at hadj
    exact hadj
  · simp only [M, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    norm_num

end Papers.arxiv_2210_12040
