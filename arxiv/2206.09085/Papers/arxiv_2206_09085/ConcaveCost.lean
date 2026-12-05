module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.MPCFeedback

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Auxiliary Cost Functional, Cost-to-Go Concavity, and Jensen Inequality

This module formalizes Section 3.2 (`\label{sec::concave}`) of Wu–Villanueva–Houska
(`arXiv:2206.09085`) under standard Lean axioms:

1. **Auxiliary cost functional $\mathcal{J}_\mu(Q)$**:
   `auxCostFeasibleSet`, `auxCost`, open-loop reduction
   `auxCost_eq_mpcObjective_forwardAmbiguityTube`, joint continuity `continuous_auxCost`, and
   enclosure monotonicity `auxCost_mono`.
2. **Optimal cost-to-go $J(Q) = \min_{\mu \in \mathcal{U}^N} \mathcal{J}_\mu(Q)$**:
   `costToGo`, attainment `exists_minimizer_auxCost`, Berge continuity `continuous_costToGo`,
   monotonicity `costToGo_mono`, and the Dirac value bridge `mpcValue_eq_costToGo_diracAmbiguity`.
3. **General $\Omega \in \mathcal{K}(W)$ sublinearity vs. non-singleton counterexample**:
   `ambiguityTransition_weightedMinkowski_subset`, `auxCost_weightedMinkowski_le`, and the
   explicit 1D counterexample `counterexample_non_singleton_concaveCost` showing strict concavity
   failure $J(\tfrac{1}{2}Q \oplus \tfrac{1}{2}Q') = \tfrac{1}{2} < 1 = \tfrac{1}{2}J(Q) +
   \tfrac{1}{2}J(Q')$ when $\Omega = \{\delta_{-1/2}, \delta_{1/2}\}$ is non-singleton.
4. **Singleton disturbance $\Omega = \{\omega\}$ linearity, concavity, and Jensen inequality**:
   `forwardAmbiguityTube_weightedMinkowski_singleton`, Lemma 2
   (`isProperAmbiguityMeasure_auxCost_singleton`), Corollary 2
   (`costToGo_weightedMinkowski_ge_singleton`), Example 5 (`example_dirac_pair_costToGo_concave`),
   and the continuous Jensen inequality `integral_mpcValue_le_costToGo_singleton`.

## Main declarations

- `Papers.«arxiv-2206.09085».auxCostFeasibleSet`, `Papers.«arxiv-2206.09085».auxCost`,
  `Papers.«arxiv-2206.09085».auxCost_eq_mpcObjective_forwardAmbiguityTube`,
  `Papers.«arxiv-2206.09085».continuous_auxCost`, `Papers.«arxiv-2206.09085».auxCost_mono`.
- `Papers.«arxiv-2206.09085».costToGo`, `Papers.«arxiv-2206.09085».exists_minimizer_auxCost`,
  `Papers.«arxiv-2206.09085».continuous_costToGo`, `Papers.«arxiv-2206.09085».costToGo_mono`,
  `Papers.«arxiv-2206.09085».mpcValue_eq_costToGo_diracAmbiguity`.
- `Papers.«arxiv-2206.09085».ambiguityTransition_weightedMinkowski_subset`,
  `Papers.«arxiv-2206.09085».auxCost_weightedMinkowski_le`,
  `Papers.«arxiv-2206.09085».counterexample_non_singleton_concaveCost`.
- `Papers.«arxiv-2206.09085».forwardAmbiguityTube_weightedMinkowski_singleton`,
  `Papers.«arxiv-2206.09085».isProperAmbiguityMeasure_auxCost_singleton`,
  `Papers.«arxiv-2206.09085».costToGo_weightedMinkowski_ge_singleton`,
  `Papers.«arxiv-2206.09085».example_dirac_pair_costToGo_concave`,
  `Papers.«arxiv-2206.09085».integral_mpcValue_le_costToGo_singleton`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 3.2:
  - Auxiliary cost `\eqref{eq::AuxCost}`–`\eqref{eq::JJ1}` and Lemma 2 (`\label{lem::linJaux}`).
  - Cost-to-go `\eqref{eq::CostToGo}`–`\eqref{eq::VJ}`, Corollary 2 (`\label{cor::concave}`),
    and the two-point mixture example (`Example 5`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Auxiliary cost functional $\mathcal{J}_\mu(Q)$ -/

section AuxiliaryCost

/-- Feasible ambiguity-tube sequences `(P₀, …, P_N)` starting from `Q ⪯ P₀` under fixed
ancillary policies `μ : Fin N → ↥ℱ.carrier`. -/
def auxCostFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) : Set (Fin (N + 1) → AmbiguitySet ↥X) :=
  {P | AmbiguityEnclosed Q (P 0) ∧ IsAmbiguityTube f hf Ω P (fun k ↦ (μ k).1)}

/-- Definitional formula for `auxCostFeasibleSet`. -/
theorem auxCostFeasibleSet_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) :
    auxCostFeasibleSet f hf ℱ Ω N Q μ =
      {P | AmbiguityEnclosed Q (P 0) ∧ IsAmbiguityTube f hf Ω P (fun k ↦ (μ k).1)} := by
  unfold auxCostFeasibleSet; rfl

@[simp]
theorem mem_auxCostFeasibleSet_iff {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) (P : Fin (N + 1) → AmbiguitySet ↥X) :
    P ∈ auxCostFeasibleSet f hf ℱ Ω N Q μ ↔
      AmbiguityEnclosed Q (P 0) ∧ IsAmbiguityTube f hf Ω P (fun k ↦ (μ k).1) := by
  unfold auxCostFeasibleSet; rfl

/-- The open-loop forward ambiguity tube from `Q` under `μ` lies in `auxCostFeasibleSet`. -/
theorem forwardAmbiguityTube_mem_auxCostFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) :
    forwardAmbiguityTube f hf Ω Q (fun k ↦ (μ k).1) ∈ auxCostFeasibleSet f hf ℱ Ω N Q μ := by
  rw [mem_auxCostFeasibleSet_iff, forwardAmbiguityTube_zero]
  exact ⟨ambiguityEnclosed_refl Q,
    isAmbiguityTube_forwardAmbiguityTube f hf Ω Q (fun k ↦ (μ k).1)⟩

/-- Nonemptiness of `auxCostFeasibleSet`. -/
theorem auxCostFeasibleSet_nonempty {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) :
    (auxCostFeasibleSet f hf ℱ Ω N Q μ).Nonempty :=
  ⟨_, forwardAmbiguityTube_mem_auxCostFeasibleSet f hf ℱ Ω N Q μ⟩

/-- Compactness of `auxCostFeasibleSet` in `Fin (N + 1) → AmbiguitySet ↥X`. -/
theorem isCompact_auxCostFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (Q : AmbiguitySet ↥X)
    (μ : Fin N → ↥ℱ.carrier) :
    IsCompact (auxCostFeasibleSet f hf ℱ Ω N Q μ) := by
  have : CompactSpace (AmbiguitySet ↥X) := compactSpace_ambiguitySet X
  have heq : auxCostFeasibleSet f hf ℱ Ω N Q μ =
      {P : Fin (N + 1) → AmbiguitySet ↥X | AmbiguityEnclosed Q (P 0)} ∩
        ⋂ k : Fin N, {P : Fin (N + 1) → AmbiguitySet ↥X |
          AmbiguityEnclosed (ambiguityTransition f hf Ω (P k.castSucc) (μ k).1) (P k.succ)} := by
    ext P
    simp only [mem_auxCostFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hclosed : IsClosed (auxCostFeasibleSet f hf ℱ Ω N Q μ) := by
    rw [heq]
    refine IsClosed.inter
      (isClosed_enclosureSet.preimage
        (Continuous.prodMk (f := fun _ : Fin (N + 1) → AmbiguitySet ↥X ↦ Q)
          (g := fun P : Fin (N + 1) → AmbiguitySet ↥X ↦ P 0)
          continuous_const (continuous_apply 0)))
      (isClosed_iInter fun k ↦ isClosed_enclosureSet.preimage (Continuous.prodMk (f := fun
        P : Fin (N + 1) → AmbiguitySet ↥X ↦ ambiguityTransition f hf Ω (P k.castSucc) (μ k).1)
        (g := fun P : Fin (N + 1) → AmbiguitySet ↥X ↦ P k.succ) ?_
        (continuous_apply k.succ)))
    exact (continuous_ambiguityTransition hf ℱ Ω).comp
      (Continuous.prodMk (f := fun P : Fin (N + 1) → AmbiguitySet ↥X ↦ P k.castSucc)
        (g := fun _ : Fin (N + 1) → AmbiguitySet ↥X ↦ μ k)
        (continuous_apply k.castSucc) continuous_const)
  exact hclosed.isCompact

/-- Auxiliary cost functional $\mathcal{J}_\mu(Q) = \min_{P} \sum_{k=0}^{N-1} L(P_k, \mu_k) +
M(P_N)$ subject to $Q \preceq P_0$ and $F(P_k, \mu_k) \preceq P_{k+1}$. -/
def auxCost {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
    (μ : Fin N → ↥ℱ.carrier) (Q : AmbiguitySet ↥X) : ℝ :=
  sInf ((fun P ↦ mpcObjective L M (P, μ)) '' auxCostFeasibleSet f hf ℱ Ω N Q μ)

/-- Definitional formula for `auxCost`. -/
theorem auxCost_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
    (μ : Fin N → ↥ℱ.carrier) (Q : AmbiguitySet ↥X) :
    auxCost f hf ℱ Ω N L M μ Q =
      sInf ((fun P ↦ mpcObjective L M (P, μ)) '' auxCostFeasibleSet f hf ℱ Ω N Q μ) := by
  unfold auxCost; rfl

/-- Any feasible tube sequence upper-bounds `auxCost` when `L` and `M` are continuous. -/
theorem auxCost_le_of_mem {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    {hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)}
    {ℱ : AncillaryFamily X U} {Ω : AmbiguitySet ↥W} {N : ℕ}
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) {Q : AmbiguitySet ↥X} {μ : Fin N → ↥ℱ.carrier}
    {P : Fin (N + 1) → AmbiguitySet ↥X} (hP : P ∈ auxCostFeasibleSet f hf ℱ Ω N Q μ) :
    auxCost f hf ℱ Ω N L M μ Q ≤ mpcObjective L M (P, μ) := by
  rw [auxCost_def]
  have hobj_cont : Continuous (fun R : Fin (N + 1) → AmbiguitySet ↥X ↦ mpcObjective L M (R, μ)) :=
    (continuous_mpcObjective hL hM).comp (continuous_id.prodMk continuous_const)
  exact csInf_le ((isCompact_auxCostFeasibleSet hf ℱ Ω N Q μ).bddBelow_image
    hobj_cont.continuousOn) (Set.mem_image_of_mem _ hP)

/-- Open-loop tube evaluation identity $\mathcal{J}_\mu(Q) = \sum_{k=0}^{N-1}
L(\mathfrak{P}_k[Q], \mu_k) + M(\mathfrak{P}_N[Q])$ under `IsProperStageTerminalCost`. -/
theorem auxCost_eq_mpcObjective_forwardAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (μ : Fin N → ↥ℱ.carrier) (Q : AmbiguitySet ↥X) :
    auxCost f hf ℱ Ω N L M μ Q =
      mpcObjective L M (forwardAmbiguityTube f hf Ω Q (fun k ↦ (μ k).1), μ) := by
  refine le_antisymm
    (auxCost_le_of_mem hLM.continuous_stage hLM.continuous_terminal
      (forwardAmbiguityTube_mem_auxCostFeasibleSet f hf ℱ Ω N Q μ)) ?_
  rw [auxCost_def]
  refine le_csInf ((auxCostFeasibleSet_nonempty f hf ℱ Ω N Q μ).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [mem_auxCostFeasibleSet_iff] at hP
  have henc := forwardAmbiguityTube_enclosed_of_tube f hf Ω hP.1 hP.2
  simp only [mpcObjective_apply]
  exact add_le_add
    (Finset.sum_le_sum fun k _ ↦ (hLM.proper_stage (μ k).1 (μ k).2).mono (henc k.castSucc))
    (hLM.proper_terminal.mono (henc (Fin.last N)))

/-- Joint continuity of `(Q, μ) ↦ auxCost ... μ Q` on `AmbiguitySet ↥X × (Fin N → ↥ℱ.carrier)`
under `IsProperStageTerminalCost`. -/
theorem continuous_auxCost {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) :
    Continuous (fun qμ : AmbiguitySet ↥X × (Fin N → ↥ℱ.carrier) ↦
      auxCost f hf ℱ Ω N L M qμ.2 qμ.1) := by
  have heq : (fun qμ : AmbiguitySet ↥X × (Fin N → ↥ℱ.carrier) ↦
      auxCost f hf ℱ Ω N L M qμ.2 qμ.1) =
      fun qμ ↦ mpcObjective L M (forwardAmbiguityTube f hf Ω qμ.1 (fun k ↦ (qμ.2 k).1), qμ.2) :=
    funext fun qμ ↦ auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ Ω N hLM qμ.2 qμ.1
  rw [heq]
  exact (continuous_mpcObjective hLM.continuous_stage hLM.continuous_terminal).comp
    ((continuous_pi fun k ↦ continuous_forwardAmbiguityTube hf ℱ Ω N k).prodMk continuous_snd)

/-- Monotonicity of `auxCost` with respect to enclosure: $Q \preceq Q' \implies
\mathcal{J}_\mu(Q) \le \mathcal{J}_\mu(Q')$. -/
theorem auxCost_mono {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (μ : Fin N → ↥ℱ.carrier)
    {Q Q' : AmbiguitySet ↥X} (hQQ' : AmbiguityEnclosed Q Q') :
    auxCost f hf ℱ Ω N L M μ Q ≤ auxCost f hf ℱ Ω N L M μ Q' := by
  rw [auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ Ω N hLM μ Q']
  refine auxCost_le_of_mem hLM.continuous_stage hLM.continuous_terminal ?_
  rw [mem_auxCostFeasibleSet_iff, forwardAmbiguityTube_zero]
  exact ⟨hQQ', isAmbiguityTube_forwardAmbiguityTube f hf Ω Q' (fun k ↦ (μ k).1)⟩

end AuxiliaryCost

/-! ### 2. Optimal cost-to-go $J(Q) = \min_{\mu \in \mathcal{U}^N} \mathcal{J}_\mu(Q)$ -/

section CostToGo

/-- Optimal cost-to-go $J(Q) = \inf_{\mu \in \mathcal{U}^N} \mathcal{J}_\mu(Q)$. -/
def costToGo {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
    (Q : AmbiguitySet ↥X) : ℝ :=
  ⨅ μ : Fin N → ↥ℱ.carrier, auxCost f hf ℱ Ω N L M μ Q

/-- Definitional formula for `costToGo`. -/
theorem costToGo_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
    (Q : AmbiguitySet ↥X) :
    costToGo f hf ℱ Ω N L M Q = ⨅ μ : Fin N → ↥ℱ.carrier, auxCost f hf ℱ Ω N L M μ Q := by
  unfold costToGo; rfl

private theorem continuous_auxCost_apply {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (Q : AmbiguitySet ↥X) :
    Continuous (fun ν : Fin N → ↥ℱ.carrier ↦ auxCost f hf ℱ Ω N L M ν Q) := by
  have heq : (fun ν : Fin N → ↥ℱ.carrier ↦ auxCost f hf ℱ Ω N L M ν Q) =
      fun ν ↦ mpcObjective L M (forwardAmbiguityTube f hf Ω Q (fun k ↦ (ν k).1), ν) :=
    funext fun ν ↦ auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ Ω N hLM ν Q
  rw [heq]
  refine (continuous_mpcObjective hLM.continuous_stage hLM.continuous_terminal).comp
    ((continuous_pi fun k ↦ ?_).prodMk continuous_id)
  exact (continuous_forwardAmbiguityTube hf ℱ Ω N k).comp
    ((continuous_const (y := Q)).prodMk continuous_id)

/-- `costToGo` is bounded above by `auxCost` at every ancillary policy sequence `μ`. -/
theorem costToGo_le_auxCost {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (μ : Fin N → ↥ℱ.carrier) (Q : AmbiguitySet ↥X) :
    costToGo f hf ℱ Ω N L M Q ≤ auxCost f hf ℱ Ω N L M μ Q := by
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  have hcont := continuous_auxCost_apply hf ℱ Ω N hLM Q
  have hbdd : BddBelow (Set.range fun ν : Fin N → ↥ℱ.carrier ↦ auxCost f hf ℱ Ω N L M ν Q) :=
    (isCompact_univ.bddBelow_image hcont.continuousOn).mono (by simp)
  rw [costToGo_def]
  exact ciInf_le hbdd μ

/-- Attainment of the infimum in `costToGo` by a compact-domain ancillary sequence `μ`. -/
theorem exists_minimizer_auxCost {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (Q : AmbiguitySet ↥X) :
    ∃ μ : Fin N → ↥ℱ.carrier, auxCost f hf ℱ Ω N L M μ Q = costToGo f hf ℱ Ω N L M Q := by
  have : Nonempty ↥ℱ.carrier := ℱ.nonempty.to_subtype
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  have hcont := continuous_auxCost_apply hf ℱ Ω N hLM Q
  obtain ⟨μ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨μ₀, le_antisymm ?_ (costToGo_le_auxCost hf ℱ Ω N hLM μ₀ Q)⟩
  rw [costToGo_def]
  exact le_ciInf fun ν ↦ hmin (Set.mem_univ ν)

/-- Continuity of `costToGo` on `AmbiguitySet ↥X` via Berge's Maximum Theorem. -/
theorem continuous_costToGo {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) :
    Continuous (costToGo f hf ℱ Ω N L M) := by
  have : Nonempty ↥ℱ.carrier := ℱ.nonempty.to_subtype
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  let Γ : AmbiguitySet ↥X → Set (Fin N → ↥ℱ.carrier) := fun _ ↦ Set.univ
  have hΓ : MeasureTheory.IsContinuousCorrespondence Γ :=
    ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
      UpperHemicontinuous.of_forall_isOpen (fun _ _ _ hsub ↦ Eventually.of_forall fun _ ↦ hsub),
      lowerHemicontinuous_iff.mpr fun _ ↦
        lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦ Eventually.of_forall fun _ ↦ hne⟩
  let Φobj : AmbiguitySet ↥X → (Fin N → ↥ℱ.carrier) → ℝ := fun Q μ ↦
    -auxCost f hf ℱ Ω N L M μ Q
  have hΦ_cont : Continuous (Function.uncurry Φobj) :=
    (continuous_auxCost hf ℱ Ω N hLM).neg
  have heq : costToGo f hf ℱ Ω N L M = fun Q ↦ -MeasureTheory.correspondenceSup Γ Φobj Q := by
    ext Q
    rw [MeasureTheory.correspondenceSup_apply]
    simp only [Γ, Set.image_univ]
    obtain ⟨μ₀, hμ₀⟩ := exists_minimizer_auxCost hf ℱ Ω N hLM Q
    have hmax_all : ∀ μ : Fin N → ↥ℱ.carrier, Φobj Q μ ≤ Φobj Q μ₀ := fun μ ↦ by
      dsimp [Φobj]
      linarith [hμ₀ ▸ costToGo_le_auxCost hf ℱ Ω N hLM μ Q]
    have hsup_eq : sSup (Set.range (Φobj Q)) = Φobj Q μ₀ :=
      le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨μ, rfl⟩; exact hmax_all μ))
        (le_csSup ⟨Φobj Q μ₀, by rintro _ ⟨μ, rfl⟩; exact hmax_all μ⟩ (Set.mem_range_self μ₀))
    rw [hsup_eq]
    dsimp [Φobj]
    linarith
  rw [heq]
  exact (MeasureTheory.continuous_correspondenceSup hΓ hΦ_cont).neg

/-- Monotonicity of `costToGo` with respect to enclosure: $Q \preceq Q' \implies J(Q) \le J(Q')$. -/
theorem costToGo_mono {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) {Q Q' : AmbiguitySet ↥X}
    (hQQ' : AmbiguityEnclosed Q Q') :
    costToGo f hf ℱ Ω N L M Q ≤ costToGo f hf ℱ Ω N L M Q' := by
  obtain ⟨μ', hμ'⟩ := exists_minimizer_auxCost hf ℱ Ω N hLM Q'
  exact (costToGo_le_auxCost hf ℱ Ω N hLM μ' Q).trans
    ((auxCost_mono f hf ℱ Ω N hLM μ' hQQ').trans_eq hμ')

/-- Value-function identity $\mathcal{V}(y) = J(\{\delta_y\})$ (eq. `(18)`). -/
theorem mpcValue_eq_costToGo_diracAmbiguity {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (y : ↥X) :
    mpcValue f hf ℱ Ω N L M y = costToGo f hf ℱ Ω N L M (diracAmbiguity y) := by
  rw [mpcValue_eq_iInf_forwardAmbiguityTube hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal
    (fun μ hμ {_ _} hPQ ↦ (hLM.proper_stage μ hμ).mono hPQ)
    (fun {_ _} hPQ ↦ hLM.proper_terminal.mono hPQ) y, costToGo_def]
  exact iInf_congr fun μ ↦
    (auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ Ω N hLM μ (diracAmbiguity y)).symm

end CostToGo

/-! ### 3. General $\Omega \in \mathcal{K}(W)$ sublinearity vs. non-singleton counterexample -/

section GeneralOmegaSublinearity

/-- For any $\Omega \in \mathcal{K}(W)$, $F(\theta P \oplus (1 - \theta) Q, \mu) \subseteq
\theta F(P, \mu) \oplus (1 - \theta) F(Q, \mu)$. -/
theorem ambiguityTransition_weightedMinkowski_subset {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet ↥X) (μ : LipPolicy X U) :
    (ambiguityTransition f hf Ω (weightedMinkowski θ hθ0 hθ1 P Q) μ : Set (ProbSpace ↥X)) ⊆
      (weightedMinkowski θ hθ0 hθ1 (ambiguityTransition f hf Ω P μ)
        (ambiguityTransition f hf Ω Q μ) : Set (ProbSpace ↥X)) := by
  intro r hr
  rw [SetLike.mem_coe, mem_ambiguityTransition_iff] at hr
  obtain ⟨s, hs, ω, hω, rfl⟩ := hr
  rw [SetLike.mem_coe, mem_weightedMinkowski_iff] at hs
  obtain ⟨p, hp, q, hq, rfl⟩ := hs
  rw [SetLike.mem_coe, mem_weightedMinkowski_iff, transitionPhi_convexCombProb]
  exact ⟨transitionPhi f hf p μ ω,
    SetLike.mem_coe.2 ((mem_ambiguityTransition_iff f hf Ω P μ _).2 ⟨p, hp, ω, hω, rfl⟩),
    transitionPhi f hf q μ ω,
    SetLike.mem_coe.2 ((mem_ambiguityTransition_iff f hf Ω Q μ _).2 ⟨q, hq, ω, hω, rfl⟩), rfl⟩

/-- Enclosure sublinearity $F(\theta P \oplus (1 - \theta) Q, \mu) \preceq
\theta F(P, \mu) \oplus (1 - \theta) F(Q, \mu)$ for general $\Omega \in \mathcal{K}(W)$. -/
theorem ambiguityTransition_weightedMinkowski_enclosed {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet ↥X) (μ : LipPolicy X U) :
    AmbiguityEnclosed (ambiguityTransition f hf Ω (weightedMinkowski θ hθ0 hθ1 P Q) μ)
      (weightedMinkowski θ hθ0 hθ1 (ambiguityTransition f hf Ω P μ)
        (ambiguityTransition f hf Ω Q μ)) :=
  ambiguityEnclosed_of_subset
    (ambiguityTransition_weightedMinkowski_subset f hf Ω θ hθ0 hθ1 P Q μ)

/-- Tube enclosure sublinearity $\mathfrak{P}_k[\theta Q \oplus (1 - \theta) Q'] \preceq
\theta \mathfrak{P}_k[Q] \oplus (1 - \theta) \mathfrak{P}_k[Q']$ for general $\Omega$. -/
theorem forwardAmbiguityTube_weightedMinkowski_enclosed {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (Q Q' : AmbiguitySet ↥X) {N : ℕ} (μ : Fin N → LipPolicy X U) (k : Fin (N + 1)) :
    AmbiguityEnclosed
      (forwardAmbiguityTube f hf Ω (weightedMinkowski θ hθ0 hθ1 Q Q') μ k)
      (weightedMinkowski θ hθ0 hθ1
        (forwardAmbiguityTube f hf Ω Q μ k) (forwardAmbiguityTube f hf Ω Q' μ k)) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simp only [forwardAmbiguityTube_zero]
    exact ambiguityEnclosed_refl _
  · simp only [forwardAmbiguityTube_succ]
    exact (ambiguityTransition_mono hf Ω ih (μ j)).trans
      (ambiguityTransition_weightedMinkowski_enclosed f hf Ω θ hθ0 hθ1 _ _ (μ j))

/-- Convexity (sublinearity) of $\mathcal{J}_\mu$ for general $\Omega \in \mathcal{K}(W)$:
$\mathcal{J}_\mu(\theta Q \oplus (1 - \theta) Q') \le \theta \mathcal{J}_\mu(Q) +
(1 - \theta) \mathcal{J}_\mu(Q')$. -/
theorem auxCost_weightedMinkowski_le {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (μ : Fin N → ↥ℱ.carrier)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (Q Q' : AmbiguitySet ↥X) :
    auxCost f hf ℱ Ω N L M μ (weightedMinkowski θ hθ0 hθ1 Q Q') ≤
      θ * auxCost f hf ℱ Ω N L M μ Q + (1 - θ) * auxCost f hf ℱ Ω N L M μ Q' := by
  simp only [auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ Ω N hLM μ, mpcObjective_apply]
  have hstage : ∀ k : Fin N,
      L (forwardAmbiguityTube f hf Ω (weightedMinkowski θ hθ0 hθ1 Q Q')
          (fun i ↦ (μ i).1) k.castSucc) (μ k).1 ≤
        θ * L (forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) k.castSucc) (μ k).1 +
          (1 - θ) * L (forwardAmbiguityTube f hf Ω Q' (fun i ↦ (μ i).1) k.castSucc) (μ k).1 :=
    fun k ↦
      ((hLM.proper_stage (μ k).1 (μ k).2).mono
        (forwardAmbiguityTube_weightedMinkowski_enclosed f hf Ω θ hθ0 hθ1 Q Q'
          (fun i ↦ (μ i).1) k.castSucc)).trans_eq
        ((hLM.proper_stage (μ k).1 (μ k).2).map_weightedMinkowski θ hθ0 hθ1 _ _)
  have hterm :
      M (forwardAmbiguityTube f hf Ω (weightedMinkowski θ hθ0 hθ1 Q Q')
          (fun i ↦ (μ i).1) (Fin.last N)) ≤
        θ * M (forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) (Fin.last N)) +
          (1 - θ) * M (forwardAmbiguityTube f hf Ω Q' (fun i ↦ (μ i).1) (Fin.last N)) :=
    (hLM.proper_terminal.mono
      (forwardAmbiguityTube_weightedMinkowski_enclosed f hf Ω θ hθ0 hθ1 Q Q'
        (fun i ↦ (μ i).1) (Fin.last N))).trans_eq
      (hLM.proper_terminal.map_weightedMinkowski θ hθ0 hθ1 _ _)
  have hsum : ∑ k : Fin N,
      L (forwardAmbiguityTube f hf Ω (weightedMinkowski θ hθ0 hθ1 Q Q')
          (fun i ↦ (μ i).1) k.castSucc) (μ k).1 ≤
      θ * ∑ k : Fin N, L (forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) k.castSucc) (μ k).1 +
        (1 - θ) * ∑ k : Fin N,
          L (forwardAmbiguityTube f hf Ω Q' (fun i ↦ (μ i).1) k.castSucc) (μ k).1 := by
    calc ∑ k : Fin N,
          L (forwardAmbiguityTube f hf Ω (weightedMinkowski θ hθ0 hθ1 Q Q')
              (fun i ↦ (μ i).1) k.castSucc) (μ k).1
        ≤ ∑ k : Fin N,
            (θ * L (forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) k.castSucc) (μ k).1 +
              (1 - θ) * L (forwardAmbiguityTube f hf Ω Q' (fun i ↦ (μ i).1) k.castSucc) (μ k).1) :=
          Finset.sum_le_sum fun k _ ↦ hstage k
      _ = θ * ∑ k : Fin N, L (forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) k.castSucc) (μ k).1 +
            (1 - θ) * ∑ k : Fin N,
              L (forwardAmbiguityTube f hf Ω Q' (fun i ↦ (μ i).1) k.castSucc) (μ k).1 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  linarith

section NonSingletonCounterexample

private abbrev ceDom : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)

private def cePt (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : ↥ceDom :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), (mem_intervalDomain _).2 ⟨ht0, ht1⟩⟩

@[simp]
private theorem cePt_coord (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    (cePt t ht0 ht1).1 0 = t := rfl

private def ceDynamics (x : ↥ceDom) (_ : ↥ceDom) (w : ↥ceDom) : ↥ceDom :=
  cePt (max (-1) (min 1 (x.1 0 + w.1 0))) (le_max_left _ _)
    (max_le (by norm_num) (min_le_left _ _))

private theorem ceDom_dist_eq (a b : ↥ceDom) : dist a b = |a.1 0 - b.1 0| := by
  change dist a.1 b.1 = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]

private theorem abs_clamp_sub_clamp_le (s s' : ℝ) :
    |max (-1 : ℝ) (min 1 s) - max (-1 : ℝ) (min 1 s')| ≤ |s - s'| := by
  rw [abs_le]
  constructor <;> cases le_total 1 s <;> cases le_total 1 s' <;>
    cases le_total (-1) s <;> cases le_total (-1) s' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;>
    norm_num at * <;> cases abs_cases (s - s') <;> linarith

private theorem ceDynamics_lipschitz :
    LipschitzWith 1 (fun z : WithLp 1 (↥ceDom × WithLp 1 (↥ceDom × ↥ceDom)) ↦
      ceDynamics z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
  rw [lipschitzWith_triple_iff]
  intro x x' u u' w w'
  rw [NNReal.coe_one, one_mul, ceDom_dist_eq, ceDom_dist_eq x x', ceDom_dist_eq u u',
    ceDom_dist_eq w w']
  simp only [ceDynamics, cePt_coord]
  set s := x.1 0 + w.1 0
  set s' := x'.1 0 + w'.1 0
  have htri : |s - s'| ≤ |x.1 0 - x'.1 0| + |w.1 0 - w'.1 0| := by
    have : s - s' = (x.1 0 - x'.1 0) + (w.1 0 - w'.1 0) := by dsimp [s, s']; ring
    rw [this]; exact abs_add_le _ _
  have hu0 : 0 ≤ |u.1 0 - u'.1 0| := abs_nonneg _
  linarith [abs_clamp_sub_clamp_le s s']

private theorem ceTransitionPhi_dirac_dirac (x w : ↥ceDom) (μ : LipPolicy ceDom ceDom) :
    transitionPhi ceDynamics ceDynamics_lipschitz (diracProb x) μ (diracProb w) =
      diracProb (ceDynamics x (μ x) w) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_transitionPhi, toMeasure_diracProb, toMeasure_diracProb, toMeasure_diracProb]
  have hm : Measurable (fun xw : ↥ceDom × ↥ceDom ↦ ceDynamics xw.1 (μ xw.1) xw.2) :=
    (measurable_uncurry_f_prod (continuous_of_lipschitzWith_triple ceDynamics_lipschitz)
      μ.continuous.measurable)
  ext s hs
  rw [Measure.dirac_prod_dirac, Measure.map_apply hm hs, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.preimage hm)]
  rfl

private theorem ceWorstCase_pair (a b : ↥ceDom) :
    worstCasePerformance (fun x : ↥ceDom ↦ (x.1 0) ^ 2)
      (({diracProb a} : AmbiguitySet ↥ceDom) ⊔ {diracProb b}) =
      max ((a.1 0) ^ 2) ((b.1 0) ^ 2) := by
  have hcont : Continuous (fun x : ↥ceDom ↦ (x.1 0) ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).pow 2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [worstCasePerformance_def]
    refine csSup_le ((({diracProb a} : AmbiguitySet ↥ceDom) ⊔ {diracProb b}).nonempty.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    change p ∈ (({diracProb a} : AmbiguitySet ↥ceDom) ⊔ {diracProb b} : Set _) at hp
    simp only [NonemptyCompacts.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · dsimp only; rw [integral_diracProb]; exact le_max_left _ _
    · dsimp only; rw [integral_diracProb]; exact le_max_right _ _
  · have h := integral_le_worstCasePerformance hcont (p := diracProb a)
      (P := ({diracProb a} : AmbiguitySet ↥ceDom) ⊔ {diracProb b}) (by simp)
    simpa [integral_diracProb] using h
  · have h := integral_le_worstCasePerformance hcont (p := diracProb b)
      (P := ({diracProb a} : AmbiguitySet ↥ceDom) ⊔ {diracProb b}) (by simp)
    simpa [integral_diracProb] using h

private theorem ceWorstCase_pair_comb (p₁ p₂ : ProbSpace ↥ceDom)
    (v₁ v₂ : ℝ)
    (hv₁ : ∫ x, (x.1 0) ^ 2 ∂((p₁ : ProbabilityMeasure ↥ceDom) : Measure ↥ceDom) = v₁)
    (hv₂ : ∫ x, (x.1 0) ^ 2 ∂((p₂ : ProbabilityMeasure ↥ceDom) : Measure ↥ceDom) = v₂) :
    worstCasePerformance (fun x : ↥ceDom ↦ (x.1 0) ^ 2)
      (({p₁} : AmbiguitySet ↥ceDom) ⊔ {p₂}) = max v₁ v₂ := by
  have hcont : Continuous (fun x : ↥ceDom ↦ (x.1 0) ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).pow 2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [worstCasePerformance_def]
    refine csSup_le ((({p₁} : AmbiguitySet ↥ceDom) ⊔ {p₂}).nonempty.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    change p ∈ (({p₁} : AmbiguitySet ↥ceDom) ⊔ {p₂} : Set _) at hp
    simp only [NonemptyCompacts.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · dsimp only; rw [hv₁]; exact le_max_left _ _
    · dsimp only; rw [hv₂]; exact le_max_right _ _
  · have h := integral_le_worstCasePerformance hcont (p := p₁)
      (P := ({p₁} : AmbiguitySet ↥ceDom) ⊔ {p₂}) (by simp)
    linarith
  · have h := integral_le_worstCasePerformance hcont (p := p₂)
      (P := ({p₁} : AmbiguitySet ↥ceDom) ⊔ {p₂}) (by simp)
    linarith

/-- Explicit 1D counterexample showing that for a non-singleton disturbance set
$\Omega = \{\delta_{-1/2}, \delta_{1/2}\}$ on $X = U = W = [-1, 1]$, both the transition
affinity $F(\theta Q \oplus (1 - \theta) Q', \mu) = \theta F(Q, \mu) \oplus (1 - \theta) F(Q', \mu)$
and cost-to-go concavity $J(\theta Q \oplus (1 - \theta) Q') \ge \theta J(Q) + (1 - \theta) J(Q')$
fail strictly: $J(\tfrac{1}{2}Q \oplus \tfrac{1}{2}Q') = \tfrac{1}{2} < 1 =
\tfrac{1}{2}J(Q) + \tfrac{1}{2}J(Q')$. -/
theorem counterexample_non_singleton_concaveCost :
    let X : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
    let U : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
    let W : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
    ∃ (f : ↥X → ↥U → ↥W → ↥X) (hf : LipschitzWith 1
        (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
          f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W)
      (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
      (Q Q' : AmbiguitySet ↥X) (μ : LipPolicy X U),
      IsProperStageTerminalCost ℱ L M ∧
      costToGo f hf ℱ Ω 1 L M
        (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') = 1 / 2 ∧
      (1 / 2 : ℝ) * costToGo f hf ℱ Ω 1 L M Q +
        (1 - 1 / 2 : ℝ) * costToGo f hf ℱ Ω 1 L M Q' = 1 ∧
      costToGo f hf ℱ Ω 1 L M
        (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') <
        (1 / 2 : ℝ) * costToGo f hf ℱ Ω 1 L M Q +
          (1 - 1 / 2 : ℝ) * costToGo f hf ℱ Ω 1 L M Q' ∧
      ambiguityTransition f hf Ω
        (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') μ ≠
        weightedMinkowski (1 / 2) (by norm_num) (by norm_num)
          (ambiguityTransition f hf Ω Q μ) (ambiguityTransition f hf Ω Q' μ) := by
  dsimp only
  let xNeg : ↥ceDom := cePt (-1 / 2) (by norm_num) (by norm_num)
  let xPos : ↥ceDom := cePt (1 / 2) (by norm_num) (by norm_num)
  let xZero : ↥ceDom := cePt 0 (by norm_num) (by norm_num)
  let xOne : ↥ceDom := cePt 1 (by norm_num) (by norm_num)
  let xNegOne : ↥ceDom := cePt (-1) (by norm_num) (by norm_num)
  let μ₀ : LipPolicy ceDom ceDom := ⟨fun _ ↦ xZero, ⟨0, LipschitzWith.const _⟩⟩
  let ℱ : AncillaryFamily ceDom ceDom := uniformLipFamily {μ₀} ⟨μ₀, rfl⟩ isCompact_singleton 0
    (fun ν hν ↦ by rw [Set.mem_singleton_iff.1 hν]; exact LipschitzWith.const _) 1 zero_lt_one
    (fun ν₁ hν₁ ν₂ hν₂ _ ↦ by
      rw [Set.mem_singleton_iff.1 hν₁, Set.mem_singleton_iff.1 hν₂, dist_self]
      exact mul_nonneg zero_le_one (hilbertSobolevDist_nonneg _ _))
  let Ω : AmbiguitySet ↥ceDom :=
    ({diracProb xNeg} : AmbiguitySet ↥ceDom) ⊔ {diracProb xPos}
  let L : AmbiguitySet ↥ceDom → LipPolicy ceDom ceDom → ℝ := fun _ _ ↦ 0
  let M : AmbiguitySet ↥ceDom → ℝ := worstCasePerformance (fun x : ↥ceDom ↦ (x.1 0) ^ 2)
  let Q : AmbiguitySet ↥ceDom := diracAmbiguity xNeg
  let Q' : AmbiguitySet ↥ceDom := diracAmbiguity xPos
  have hM_lip : LipschitzWith 2 (fun x : ↥ceDom ↦ (x.1 0) ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, ceDom_dist_eq]
    have ha : -1 ≤ a.1 0 ∧ a.1 0 ≤ 1 := (mem_intervalDomain _).1 a.2
    have hb : -1 ≤ b.1 0 ∧ b.1 0 ≤ 1 := (mem_intervalDomain _).1 b.2
    have hsq : (a.1 0) ^ 2 - (b.1 0) ^ 2 = (a.1 0 + b.1 0) * (a.1 0 - b.1 0) := by ring
    have hab : |a.1 0 + b.1 0| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hsq, abs_mul]
    exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  have hLM : IsProperStageTerminalCost ℱ L M :=
    ⟨fun _ _ ↦ isProperAmbiguityMeasure_zero ceDom,
      isProperAmbiguityMeasure_worstCasePerformance hM_lip, continuous_const⟩
  have hcost_eq : ∀ R : AmbiguitySet ↥ceDom,
      costToGo ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M R =
        M (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω R μ₀) := fun R ↦ by
    let μSeq : Fin 1 → ↥ℱ.carrier := fun _ ↦ ⟨μ₀, rfl⟩
    have : Nonempty (Fin 1 → ↥ℱ.carrier) := ⟨μSeq⟩
    have huniq : ∀ ν : Fin 1 → ↥ℱ.carrier, ν = μSeq := fun ν ↦ by
      ext i : 1
      exact Subtype.ext (Set.mem_singleton_iff.1 (ν i).2)
    rw [costToGo_def]
    have hinf : (⨅ ν : Fin 1 → ↥ℱ.carrier,
        auxCost ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M ν R) =
        auxCost ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M μSeq R := by
      refine le_antisymm (ciInf_le ⟨auxCost ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M μSeq R, ?_⟩
        μSeq) (le_ciInf fun ν ↦ by rw [huniq ν])
      rintro _ ⟨ν, rfl⟩; rw [huniq ν]
    rw [hinf, auxCost_eq_mpcObjective_forwardAmbiguityTube ceDynamics ceDynamics_lipschitz ℱ Ω 1
      hLM μSeq R, mpcObjective_apply]
    have hlast : forwardAmbiguityTube ceDynamics ceDynamics_lipschitz Ω R
        (fun k ↦ (μSeq k).1) (Fin.last 1) =
        ambiguityTransition ceDynamics ceDynamics_lipschitz Ω R μ₀ := by
      rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, forwardAmbiguityTube_succ]
      simp [μSeq, forwardAmbiguityTube_zero]
    rw [hlast]
    simp [L]
  have hf_nn : ceDynamics xNeg (μ₀ xNeg) xNeg = xNegOne := by
    ext i; rw [Fin.eq_zero i]; simp [ceDynamics, xNeg, xNegOne]
  have hf_np : ceDynamics xNeg (μ₀ xNeg) xPos = xZero := by
    ext i; rw [Fin.eq_zero i]; simp [ceDynamics, xNeg, xPos, xZero]; norm_num
  have hf_pn : ceDynamics xPos (μ₀ xPos) xNeg = xZero := by
    ext i; rw [Fin.eq_zero i]; simp [ceDynamics, xPos, xNeg, xZero]; norm_num
  have hf_pp : ceDynamics xPos (μ₀ xPos) xPos = xOne := by
    ext i; rw [Fin.eq_zero i]; simp [ceDynamics, xPos, xOne]; norm_num
  have hFQ : ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q μ₀ =
      ({diracProb xNegOne} : AmbiguitySet ↥ceDom) ⊔ {diracProb xZero} := by
    ext r
    simp only [SetLike.mem_coe, mem_ambiguityTransition_iff, Q, mem_diracAmbiguity, Ω,
      NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl, w, rfl | rfl, rfl⟩
      · left; rw [ceTransitionPhi_dirac_dirac, hf_nn]
      · right; rw [ceTransitionPhi_dirac_dirac, hf_np]
    · rintro (rfl | rfl)
      · exact ⟨diracProb xNeg, rfl, diracProb xNeg, Or.inl rfl,
          by rw [ceTransitionPhi_dirac_dirac, hf_nn]⟩
      · exact ⟨diracProb xNeg, rfl, diracProb xPos, Or.inr rfl,
          by rw [ceTransitionPhi_dirac_dirac, hf_np]⟩
  have hFQ' : ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q' μ₀ =
      ({diracProb xZero} : AmbiguitySet ↥ceDom) ⊔ {diracProb xOne} := by
    ext r
    simp only [SetLike.mem_coe, mem_ambiguityTransition_iff, Q', mem_diracAmbiguity, Ω,
      NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl, w, rfl | rfl, rfl⟩
      · left; rw [ceTransitionPhi_dirac_dirac, hf_pn]
      · right; rw [ceTransitionPhi_dirac_dirac, hf_pp]
    · rintro (rfl | rfl)
      · exact ⟨diracProb xPos, rfl, diracProb xNeg, Or.inl rfl,
          by rw [ceTransitionPhi_dirac_dirac, hf_pn]⟩
      · exact ⟨diracProb xPos, rfl, diracProb xPos, Or.inr rfl,
          by rw [ceTransitionPhi_dirac_dirac, hf_pp]⟩
  have hJQ : costToGo ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M Q = 1 := by
    rw [hcost_eq, hFQ]; dsimp [M]; rw [ceWorstCase_pair]; simp [xNegOne, xZero]
  have hJQ' : costToGo ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M Q' = 1 := by
    rw [hcost_eq, hFQ']; dsimp [M]; rw [ceWorstCase_pair]; simp [xZero, xOne]
  let rMix : ProbSpace ↥ceDom :=
    convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb xNeg) (diracProb xPos)
  have hQmix : weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q' =
      singletonAmbiguity rMix :=
    weightedMinkowski_singleton (1 / 2) (by norm_num) (by norm_num)
      (diracProb xNeg) (diracProb xPos)
  let pLeft : ProbSpace ↥ceDom :=
    convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb xNegOne) (diracProb xZero)
  let pRight : ProbSpace ↥ceDom :=
    convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb xZero) (diracProb xOne)
  have hFQmix : ambiguityTransition ceDynamics ceDynamics_lipschitz Ω
      (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') μ₀ =
      ({pLeft} : AmbiguitySet ↥ceDom) ⊔ {pRight} := by
    rw [hQmix]
    ext r
    simp only [SetLike.mem_coe, mem_ambiguityTransition_iff, mem_singletonAmbiguity, Ω,
      NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl, w, rfl | rfl, rfl⟩
      · left
        dsimp [rMix, pLeft]
        rw [transitionPhi_convexCombProb, ceTransitionPhi_dirac_dirac,
          ceTransitionPhi_dirac_dirac, hf_nn, hf_pn]
      · right
        dsimp [rMix, pRight]
        rw [transitionPhi_convexCombProb, ceTransitionPhi_dirac_dirac,
          ceTransitionPhi_dirac_dirac, hf_np, hf_pp]
    · rintro (rfl | rfl)
      · refine ⟨rMix, rfl, diracProb xNeg, Or.inl rfl, ?_⟩
        dsimp [rMix, pLeft]
        rw [transitionPhi_convexCombProb, ceTransitionPhi_dirac_dirac,
          ceTransitionPhi_dirac_dirac, hf_nn, hf_pn]
      · refine ⟨rMix, rfl, diracProb xPos, Or.inr rfl, ?_⟩
        dsimp [rMix, pRight]
        rw [transitionPhi_convexCombProb, ceTransitionPhi_dirac_dirac,
          ceTransitionPhi_dirac_dirac, hf_np, hf_pp]
  have hint_sq : ∀ a b : ↥ceDom,
      ∫ x, (x.1 0) ^ 2 ∂((convexCombProb (1 / 2) (by norm_num) (by norm_num)
        (diracProb a) (diracProb b) : ProbabilityMeasure ↥ceDom) : Measure ↥ceDom) =
        (1 / 2 : ℝ) * (a.1 0) ^ 2 + (1 / 2 : ℝ) * (b.1 0) ^ 2 := fun a b ↦ by
    have hcont : Continuous (fun x : ↥ceDom ↦ (x.1 0) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).pow 2
    have h := integral_convexCombProb (1 / 2) (by norm_num) (by norm_num)
      (diracProb a) (diracProb b)
      (integrable_of_continuous_probSpace hcont _) (integrable_of_continuous_probSpace hcont _)
    rw [integral_diracProb, integral_diracProb] at h
    linarith
  have hJQmix : costToGo ceDynamics ceDynamics_lipschitz ℱ Ω 1 L M
      (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') = 1 / 2 := by
    rw [hcost_eq, hFQmix]
    dsimp [M]
    rw [ceWorstCase_pair_comb pLeft pRight (1 / 2) (1 / 2)
      (by dsimp [pLeft]; rw [hint_sq]; simp [xNegOne, xZero])
      (by dsimp [pRight]; rw [hint_sq]; simp [xZero, xOne])]
    norm_num
  have hF_ne : ambiguityTransition ceDynamics ceDynamics_lipschitz Ω
      (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') μ₀ ≠
      weightedMinkowski (1 / 2) (by norm_num) (by norm_num)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q μ₀)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q' μ₀) := by
    intro heq
    have hM_eq := congrArg M heq
    have hM_lhs : M (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω
        (weightedMinkowski (1 / 2) (by norm_num) (by norm_num) Q Q') μ₀) = 1 / 2 := by
      rw [← hcost_eq, hJQmix]
    let pBad : ProbSpace ↥ceDom :=
      convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb xNegOne) (diracProb xOne)
    have hpBad_mem : pBad ∈ (weightedMinkowski (1 / 2) (by norm_num) (by norm_num)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q μ₀)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q' μ₀) : Set _) := by
      rw [SetLike.mem_coe, mem_weightedMinkowski_iff, hFQ, hFQ']
      refine ⟨diracProb xNegOne, by simp, diracProb xOne, by simp, rfl⟩
    have hcont : Continuous (fun x : ↥ceDom ↦ (x.1 0) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).pow 2
    have hM_rhs : 1 ≤ M (weightedMinkowski (1 / 2) (by norm_num) (by norm_num)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q μ₀)
        (ambiguityTransition ceDynamics ceDynamics_lipschitz Ω Q' μ₀)) := by
      have h := integral_le_worstCasePerformance hcont hpBad_mem
      dsimp [pBad] at h
      rw [hint_sq] at h
      simp [xNegOne, xOne] at h
      linarith
    linarith
  refine ⟨ceDynamics, ceDynamics_lipschitz, ℱ, Ω, L, M, Q, Q', μ₀, hLM, hJQmix, ?_, ?_, hF_ne⟩
  · rw [hJQ, hJQ']; norm_num
  · rw [hJQmix, hJQ, hJQ']; norm_num

end NonSingletonCounterexample

end GeneralOmegaSublinearity

/-! ### 4. Singleton $\Omega = \{\omega\}$ linearity, concavity, and Jensen inequality -/

section SingletonConcavity

/-- For singleton disturbance $\Omega = \{\omega\}$, the open-loop forward ambiguity tube
$\mathfrak{P}_k[Q]$ is affine linear with respect to `weightedMinkowski`. -/
theorem forwardAmbiguityTube_weightedMinkowski_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ω : ProbSpace ↥W) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (Q Q' : AmbiguitySet ↥X) {N : ℕ} (μ : Fin N → LipPolicy X U)
    (k : Fin (N + 1)) :
    forwardAmbiguityTube f hf (singletonAmbiguity ω)
        (weightedMinkowski θ hθ0 hθ1 Q Q') μ k =
      weightedMinkowski θ hθ0 hθ1
        (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q μ k)
        (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q' μ k) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simp [forwardAmbiguityTube_zero]
  · simp only [forwardAmbiguityTube_succ, ih, ambiguityTransition_weightedMinkowski_singleton]

private theorem lipschitzWith_forwardAmbiguityTube_init {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) {N : ℕ}
    (μ : Fin N → ↥ℱ.carrier) (k : Fin (N + 1)) :
    LipschitzWith ((transitionPhiLipConst K_f ℱ) ^ (k : ℕ))
      (fun Q : AmbiguitySet ↥X ↦ forwardAmbiguityTube f hf Ω Q (fun i ↦ (μ i).1) k) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simp only [Fin.val_zero, pow_zero, forwardAmbiguityTube_zero]
    exact LipschitzWith.id
  · simp only [Fin.val_succ, pow_succ', forwardAmbiguityTube_succ]
    have hstep : LipschitzWith (transitionPhiLipConst K_f ℱ)
        (fun P : AmbiguitySet ↥X ↦ ambiguityTransition f hf Ω P (μ j).1) := by
      refine LipschitzWith.of_dist_le_mul fun P Q ↦ ?_
      have h := (lipschitzWith_ambiguityTransition hf ℱ Ω).dist_le_mul
        (WithLp.toLp 1 (P, μ j)) (WithLp.toLp 1 (Q, μ j))
      simpa [dist_toLp_one_prod] using h
    exact hstep.comp ih

private theorem exists_lipschitzWith_finset_sum {α ι : Type*} [PseudoMetricSpace α]
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, ∃ K : ℝ≥0, LipschitzWith K (g i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨Ki, hKi⟩ := hg i (Finset.mem_insert_self i s)
    obtain ⟨Ks, hKs⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    refine ⟨Ki + Ks, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp_rw [Finset.sum_insert hi]
    rw [Real.dist_eq, NNReal.coe_add, add_mul]
    have h1 := hKi.dist_le_mul x y
    have h2 := hKs.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2
    calc |g i x + ∑ j ∈ s, g j x - (g i y + ∑ j ∈ s, g j y)|
        = |(g i x - g i y) + (∑ j ∈ s, g j x - ∑ j ∈ s, g j y)| := by ring_nf
      _ ≤ |g i x - g i y| + |∑ j ∈ s, g j x - ∑ j ∈ s, g j y| := abs_add_le _ _
      _ ≤ (Ki : ℝ) * dist x y + (Ks : ℝ) * dist x y := add_le_add h1 h2

/-- Under Lipschitz dynamics, `IsProperStageTerminalCost`, and a singleton disturbance set
$\Omega = \{\omega\}$, $\mathcal{J}_\mu$ is a proper ambiguity measure for every
$\mu \in \mathcal{U}^N$. -/
theorem isProperAmbiguityMeasure_auxCost_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (μ : Fin N → ↥ℱ.carrier) :
    IsProperAmbiguityMeasure (auxCost f hf ℱ (singletonAmbiguity ω) N L M μ) where
  exists_lipschitzWith := by
    have heq : auxCost f hf ℱ (singletonAmbiguity ω) N L M μ = fun Q ↦
        (∑ k : Fin N,
          L (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q (fun i ↦ (μ i).1) k.castSucc)
            (μ k).1) +
        M (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q (fun i ↦ (μ i).1) (Fin.last N)) :=
      funext fun Q ↦ by
        rw [auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ (singletonAmbiguity ω) N hLM μ Q,
          mpcObjective_apply]
    rw [heq]
    obtain ⟨Ksum, hKsum⟩ := exists_lipschitzWith_finset_sum Finset.univ fun k _ ↦ by
      obtain ⟨KL, hKL⟩ := (hLM.proper_stage (μ k).1 (μ k).2).exists_lipschitzWith
      exact ⟨KL * (transitionPhiLipConst K_f ℱ) ^ (k.castSucc : ℕ),
        hKL.comp (lipschitzWith_forwardAmbiguityTube_init hf ℱ (singletonAmbiguity ω) μ k.castSucc)⟩
    obtain ⟨KM, hKM⟩ := hLM.proper_terminal.exists_lipschitzWith
    have hMcomp := hKM.comp
      (lipschitzWith_forwardAmbiguityTube_init hf ℱ (singletonAmbiguity ω) μ (Fin.last N))
    refine ⟨Ksum + KM * (transitionPhiLipConst K_f ℱ) ^ (Fin.last N : ℕ),
      LipschitzWith.of_dist_le_mul fun P Q ↦ ?_⟩
    rw [Real.dist_eq, NNReal.coe_add, add_mul]
    have h1 := hKsum.dist_le_mul P Q
    have h2 := hMcomp.dist_le_mul P Q
    rw [Real.dist_eq] at h1 h2
    calc |(∑ k : Fin N, L (forwardAmbiguityTube f hf (singletonAmbiguity ω) P
            (fun i ↦ (μ i).1) k.castSucc) (μ k).1) +
          M (forwardAmbiguityTube f hf (singletonAmbiguity ω) P
            (fun i ↦ (μ i).1) (Fin.last N)) -
          ((∑ k : Fin N, L (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q
            (fun i ↦ (μ i).1) k.castSucc) (μ k).1) +
          M (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q
            (fun i ↦ (μ i).1) (Fin.last N)))|
        ≤ |(∑ k : Fin N, L (forwardAmbiguityTube f hf (singletonAmbiguity ω) P
            (fun i ↦ (μ i).1) k.castSucc) (μ k).1) -
          (∑ k : Fin N, L (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q
            (fun i ↦ (μ i).1) k.castSucc) (μ k).1)| +
          |M (forwardAmbiguityTube f hf (singletonAmbiguity ω) P
            (fun i ↦ (μ i).1) (Fin.last N)) -
          M (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q
            (fun i ↦ (μ i).1) (Fin.last N))| := by
          rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intro _ _ _ _; ring]
          exact abs_add_le _ _
      _ ≤ (Ksum : ℝ) * dist P Q +
            ((KM * (transitionPhiLipConst K_f ℱ) ^ (Fin.last N : ℕ) : ℝ≥0) : ℝ) * dist P Q :=
          add_le_add h1 h2
  map_weightedMinkowski θ hθ0 hθ1 P Q := by
    have hstage : ∀ k : Fin N,
        L (weightedMinkowski θ hθ0 hθ1
            (forwardAmbiguityTube f hf (singletonAmbiguity ω) P (fun i ↦ (μ i).1) k.castSucc)
            (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q (fun i ↦ (μ i).1) k.castSucc))
          (μ k).1 =
        θ * L (forwardAmbiguityTube f hf (singletonAmbiguity ω) P (fun i ↦ (μ i).1) k.castSucc)
              (μ k).1 +
          (1 - θ) * L (forwardAmbiguityTube f hf (singletonAmbiguity ω) Q
              (fun i ↦ (μ i).1) k.castSucc) (μ k).1 :=
      fun k ↦ (hLM.proper_stage (μ k).1 (μ k).2).map_weightedMinkowski θ hθ0 hθ1 _ _
    simp only [auxCost_eq_mpcObjective_forwardAmbiguityTube f hf ℱ (singletonAmbiguity ω) N hLM μ,
      mpcObjective_apply, forwardAmbiguityTube_weightedMinkowski_singleton]
    simp_rw [hstage, hLM.proper_terminal.map_weightedMinkowski θ hθ0 hθ1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  mono := auxCost_mono f hf ℱ (singletonAmbiguity ω) N hLM μ

/-- Under Lipschitz dynamics, `IsProperStageTerminalCost`, and a singleton disturbance set
$\Omega = \{\omega\}$, the cost-to-go $J$ is concave with respect to weighted Minkowski addition:
$\theta J(Q) + (1 - \theta) J(Q') \le J(\theta Q \oplus (1 - \theta) Q')$. -/
theorem costToGo_weightedMinkowski_ge_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (Q Q' : AmbiguitySet ↥X) :
    θ * costToGo f hf ℱ (singletonAmbiguity ω) N L M Q +
      (1 - θ) * costToGo f hf ℱ (singletonAmbiguity ω) N L M Q' ≤
      costToGo f hf ℱ (singletonAmbiguity ω) N L M (weightedMinkowski θ hθ0 hθ1 Q Q') := by
  obtain ⟨μ, hμ⟩ := exists_minimizer_auxCost hf ℱ (singletonAmbiguity ω) N hLM
    (weightedMinkowski θ hθ0 hθ1 Q Q')
  rw [← hμ, (isProperAmbiguityMeasure_auxCost_singleton f hf ℱ ω N hLM μ).map_weightedMinkowski
    θ hθ0 hθ1 Q Q']
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  exact add_le_add
    (mul_le_mul_of_nonneg_left (costToGo_le_auxCost hf ℱ (singletonAmbiguity ω) N hLM μ Q) hθ0)
    (mul_le_mul_of_nonneg_left (costToGo_le_auxCost hf ℱ (singletonAmbiguity ω) N hLM μ Q') h1θ)

/-- Weighted Minkowski sum of two Dirac singleton ambiguity sets reduces to the singleton
ambiguity set of their convex combination. -/
@[simp]
theorem weightedMinkowski_diracAmbiguity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : X) :
    weightedMinkowski θ hθ0 hθ1 (diracAmbiguity a) (diracAmbiguity b) =
      singletonAmbiguity (convexCombProb θ hθ0 hθ1 (diracProb a) (diracProb b)) :=
  weightedMinkowski_singleton θ hθ0 hθ1 (diracProb a) (diracProb b)

/-- Two-Dirac midpoint concavity identity and inequality: for $Q = \{\delta_a\}$,
$Q' = \{\delta_b\}$, and $\theta = \tfrac{1}{2}$, we have $\tfrac{1}{2}Q \oplus \tfrac{1}{2}Q' =
\{\tfrac{1}{2}\delta_a + \tfrac{1}{2}\delta_b\}$ and
$\tfrac{1}{2}\mathcal{V}(a) + \tfrac{1}{2}\mathcal{V}(b) \le
J(\{\tfrac{1}{2}\delta_a + \tfrac{1}{2}\delta_b\})$. -/
theorem example_dirac_pair_costToGo_concave {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (a b : ↥X) :
    weightedMinkowski (1 / 2) (by norm_num) (by norm_num)
        (diracAmbiguity a) (diracAmbiguity b) =
      singletonAmbiguity
        (convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb a) (diracProb b)) ∧
    (1 / 2 : ℝ) * mpcValue f hf ℱ (singletonAmbiguity ω) N L M a +
      (1 / 2 : ℝ) * mpcValue f hf ℱ (singletonAmbiguity ω) N L M b ≤
      costToGo f hf ℱ (singletonAmbiguity ω) N L M
        (singletonAmbiguity
          (convexCombProb (1 / 2) (by norm_num) (by norm_num) (diracProb a) (diracProb b))) := by
  refine ⟨weightedMinkowski_diracAmbiguity (1 / 2) (by norm_num) (by norm_num) a b, ?_⟩
  rw [mpcValue_eq_costToGo_diracAmbiguity f hf ℱ (singletonAmbiguity ω) N hLM a,
    mpcValue_eq_costToGo_diracAmbiguity f hf ℱ (singletonAmbiguity ω) N hLM b,
    ← weightedMinkowski_diracAmbiguity (1 / 2) (by norm_num) (by norm_num) a b]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hconc := costToGo_weightedMinkowski_ge_singleton f hf ℱ ω N hLM (1 / 2) (by norm_num)
    (by norm_num) (diracAmbiguity a) (diracAmbiguity b)
  rwa [h12] at hconc

private theorem integral_mpcValue_le_costToGo_singleton_of_finset {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (s : Finset ↥X) :
    ∀ p : ProbSpace ↥X, ((p : ProbabilityMeasure ↥X) : Measure ↥X) ((s : Set ↥X)ᶜ) = 0 →
      ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
          ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) ≤
        costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity p) := by
  classical
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hV_cont : Continuous (mpcValue f hf ℱ (singletonAmbiguity ω) N L M) :=
    hLM.continuous_mpcValue hf (singletonAmbiguity ω) N
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    have h1 : ((p : ProbabilityMeasure ↥X) : Measure ↥X) Set.univ = 1 := measure_univ
    rw [Finset.coe_empty, Set.compl_empty] at hp
    rw [hp] at h1
    exact absurd h1 zero_ne_one
  | @insert x₀ s hx₀ ih =>
    intro p hp
    let μp : Measure ↥X := ((p : ProbabilityMeasure ↥X) : Measure ↥X)
    let θ : ℝ := μp.real {x₀}
    have hθ0 : 0 ≤ θ := measureReal_nonneg
    have hθ1 : θ ≤ 1 := by
      simpa [θ, measureReal_def] using
        (measureReal_mono (μ := μp) (Set.subset_univ ({x₀} : Set ↥X)))
    have hcompl_real : μp.real ({x₀}ᶜ) = 1 - θ := by
      have hsum : μp {x₀} + μp ({x₀}ᶜ) = 1 := by
        simpa using measure_add_measure_compl (μ := μp) (measurableSet_singleton x₀)
      have hr : μp.real {x₀} + μp.real ({x₀}ᶜ) = 1 := by
        rw [measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top μp _) (measure_ne_top μp _), hsum,
          ENNReal.toReal_one]
      dsimp [θ]; linarith
    have hcompl_meas : μp ({x₀}ᶜ) = ENNReal.ofReal (1 - θ) := by
      rw [← hcompl_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μp _)]
    have hsing_meas : μp {x₀} = ENNReal.ofReal θ := by
      dsimp [θ]; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μp _)]
    rcases eq_or_lt_of_le hθ1 with hθ_one | hθ_lt_one
    · have hp_dirac : p = diracProb x₀ := by
        apply TauCeti.WassersteinSpace.ext
        apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_diracProb]
        ext A hA
        have hdecomp : μp (A ∩ {x₀}) + μp (A ∩ {x₀}ᶜ) = μp A := by
          rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff A (measurableSet_singleton x₀)
        have h1 : μp (A ∩ {x₀}) = ENNReal.ofReal θ * Measure.dirac x₀ A := by
          by_cases hxA : x₀ ∈ A
          · have hinter : A ∩ {x₀} = {x₀} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hxA)
            rw [hinter, hsing_meas, Measure.dirac_apply' _ hA]; simp [hxA]
          · have hinter : A ∩ {x₀} = ∅ := Set.inter_singleton_eq_empty.2 hxA
            rw [hinter, measure_empty, Measure.dirac_apply' _ hA]; simp [hxA]
        have h2 : μp (A ∩ {x₀}ᶜ) = 0 := by
          refine measure_mono_null Set.inter_subset_right ?_
          rw [hcompl_meas, hθ_one, sub_self, ENNReal.ofReal_zero]
        change μp A = Measure.dirac x₀ A
        rw [← hdecomp, h1, h2, add_zero, hθ_one, ENNReal.ofReal_one, one_mul]
      rw [hp_dirac, integral_diracProb, mpcValue_eq_costToGo_diracAmbiguity f hf ℱ
        (singletonAmbiguity ω) N hLM x₀, diracAmbiguity_def]
    · rcases eq_or_lt_of_le hθ0 with hθ_zero | hθ_pos
      · refine ih p ?_
        have hsub : ((s : Set ↥X)ᶜ) ⊆
            ({x₀} : Set ↥X) ∪ (((insert x₀ s : Finset ↥X) : Set ↥X)ᶜ) := by
          intro x hx
          by_cases hxx₀ : x = x₀
          · exact Or.inl hxx₀
          · refine Or.inr fun hmem ↦ ?_
            rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
            rcases hmem with rfl | hxs
            · exact hxx₀ rfl
            · exact hx hxs
        have hnull0 : μp {x₀} = 0 := by rw [hsing_meas, ← hθ_zero, ENNReal.ofReal_zero]
        exact measure_mono_null hsub (measure_union_null hnull0 hp)
      · have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt_one
        let ν : Measure ↥X := (ENNReal.ofReal (1 - θ))⁻¹ • μp.restrict ({x₀}ᶜ)
        have hν_prob : IsProbabilityMeasure ν := by
          refine ⟨?_⟩
          dsimp [ν]
          rw [smul_apply, Measure.restrict_apply_univ, hcompl_meas, smul_eq_mul,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h1θ_pos).ne' ENNReal.ofReal_ne_top]
        let q : ProbSpace ↥X :=
          TauCeti.WassersteinSpace.mk ⟨ν, hν_prob⟩ (TauCeti.hasFiniteMoment_of_boundedSpace ν)
        have hq_meas : ((q : ProbabilityMeasure ↥X) : Measure ↥X) = ν :=
          (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
            (ProbabilityMeasure.coe_mk _ _)
        have hp_comb : p = convexCombProb θ hθ0 hθ1 (diracProb x₀) q := by
          apply TauCeti.WassersteinSpace.ext
          apply ProbabilityMeasure.toMeasure_injective
          rw [toMeasure_convexCombProb, toMeasure_diracProb, hq_meas]
          ext A hA
          have hdecomp : μp (A ∩ {x₀}) + μp (A ∩ {x₀}ᶜ) = μp A := by
            rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff A (measurableSet_singleton x₀)
          have h1 : μp (A ∩ {x₀}) = ENNReal.ofReal θ * Measure.dirac x₀ A := by
            by_cases hxA : x₀ ∈ A
            · have hinter : A ∩ {x₀} = {x₀} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hxA)
              rw [hinter, hsing_meas, Measure.dirac_apply' _ hA]; simp [hxA]
            · have hinter : A ∩ {x₀} = ∅ := Set.inter_singleton_eq_empty.2 hxA
              rw [hinter, measure_empty, Measure.dirac_apply' _ hA]; simp [hxA]
          have h2 : μp (A ∩ {x₀}ᶜ) = ENNReal.ofReal (1 - θ) * ν A := by
            dsimp [ν]
            rw [smul_apply, Measure.restrict_apply hA, smul_eq_mul, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h1θ_pos).ne' ENNReal.ofReal_ne_top,
              one_mul]
          change μp A = (ENNReal.ofReal θ • Measure.dirac x₀ + ENNReal.ofReal (1 - θ) • ν) A
          rw [← hdecomp, h1, h2]
          simp [smul_eq_mul]
        have hq_supp : ((q : ProbabilityMeasure ↥X) : Measure ↥X) ((s : Set ↥X)ᶜ) = 0 := by
          rw [hq_meas]
          dsimp [ν]
          rw [smul_apply, Measure.restrict_apply (s.measurableSet.compl), smul_eq_mul]
          have hsub : ((s : Set ↥X)ᶜ) ∩ ({x₀}ᶜ) ⊆
              (((insert x₀ s : Finset ↥X) : Set ↥X)ᶜ) := by
            rintro x ⟨hxs, hxx₀⟩ hmem
            rw [Finset.coe_insert, Set.mem_insert_iff] at hmem
            rcases hmem with rfl | hxs'
            · exact hxx₀ rfl
            · exact hxs hxs'
          rw [measure_mono_null hsub hp, mul_zero]
        have hint_comb := integral_convexCombProb θ hθ0 hθ1 (diracProb x₀) q
          (integrable_of_continuous_probSpace hV_cont _)
          (integrable_of_continuous_probSpace hV_cont _)
        rw [← hp_comb, integral_diracProb] at hint_comb
        calc ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y ∂μp
            = θ * mpcValue f hf ℱ (singletonAmbiguity ω) N L M x₀ +
                (1 - θ) * ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
                  ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) := hint_comb
          _ ≤ θ * costToGo f hf ℱ (singletonAmbiguity ω) N L M (diracAmbiguity x₀) +
                (1 - θ) * costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity q) := by
              rw [mpcValue_eq_costToGo_diracAmbiguity f hf ℱ (singletonAmbiguity ω) N hLM x₀]
              gcongr
              exact ih q hq_supp
          _ ≤ costToGo f hf ℱ (singletonAmbiguity ω) N L M
                (weightedMinkowski θ hθ0 hθ1 (diracAmbiguity x₀) (singletonAmbiguity q)) :=
              costToGo_weightedMinkowski_ge_singleton f hf ℱ ω N hLM θ hθ0 hθ1
                (diracAmbiguity x₀) (singletonAmbiguity q)
          _ = costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity p) := by
              rw [diracAmbiguity_def, weightedMinkowski_singleton, ← hp_comb]

/-- Continuous Jensen inequality for the MPC value function: under Lipschitz dynamics,
`IsProperStageTerminalCost`, and a singleton disturbance set $\Omega = \{\omega\}$, for every
probability distribution $p \in \mathcal{P}(X)$, $\int_X \mathcal{V}(y)\, p(\mathrm{d}y) \le
J(\{p\})$. -/
theorem integral_mpcValue_le_costToGo_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (p : ProbSpace ↥X) :
    ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
        ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) ≤
      costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity p) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hLHS : Continuous (fun q : ProbSpace ↥X ↦
      ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)) :=
    continuous_integral_probSpace (hLM.continuous_mpcValue hf (singletonAmbiguity ω) N)
  have hRHS : Continuous (fun q : ProbSpace ↥X ↦
      costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity q)) :=
    (continuous_costToGo hf ℱ (singletonAmbiguity ω) N hLM).comp
      isometry_singletonAmbiguity.continuous
  let S : Set (ProbSpace ↥X) :=
    {q | ∃ s : Finset ↥X, ((q : ProbabilityMeasure ↥X) : Measure ↥X) ((s : Set ↥X)ᶜ) = 0}
  have hdense : Dense S :=
    TauCeti.WassersteinSpace.dense_setOfPred_ae_mem_finset (p := 1) ENNReal.one_ne_top
  have hsub : S ⊆ {q : ProbSpace ↥X |
      ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
          ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) ≤
        costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity q)} := by
    rintro q ⟨s, hs⟩
    exact integral_mpcValue_le_costToGo_singleton_of_finset f hf ℱ ω N hLM s q hs
  have hclosed : IsClosed {q : ProbSpace ↥X |
      ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
          ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) ≤
        costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity q)} :=
    isClosed_le hLHS hRHS
  have huniv : Set.univ ⊆ {q : ProbSpace ↥X |
      ∫ y, mpcValue f hf ℱ (singletonAmbiguity ω) N L M y
          ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) ≤
        costToGo f hf ℱ (singletonAmbiguity ω) N L M (singletonAmbiguity q)} := by
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.2 hsub
  exact huniv (Set.mem_univ p)

end SingletonConcavity

end Papers.arxiv_2206_09085

end
