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

public import Papers.arxiv_2206_09085.MPCDefs

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Topology.MetricSpace.Polish

/-!
# MPC Value Continuity, Measurable Selection, and Standing Cost Assumptions

This module completes Section 2.5 and Section 3.1 of Wu–Villanueva–Houska (`arXiv:2206.09085`):

1. **Value-function continuity via Berge's Maximum Theorem**:
   `mpcValue_eq_iInf_forwardAmbiguityTube` and `continuous_mpcValue_of_monotone` prove continuity
   of `mpcValue` via Berge's Maximum Theorem (`continuous_correspondenceSup`) whenever $L$ and $M$
   are continuous and monotone under `AmbiguityEnclosed`.
2. **Borel-measurable optimal selector and receding-horizon MPC feedback law**:
   `mpcArgminSet`, `mpcOptimalSelector`, `mpcFirstPolicy`, `mpcFeedbackLaw`, and
   `measurable_mpcFeedbackLaw` via Kuratowski–Ryll-Nardzewski measurable selection.
3. **Disturbance ambiguity specializations and standing cost assumptions**:
   `fullAmbiguitySet` (worst-case tube MPC), `IsProperStageTerminalCost` (Assumption 2),
   `IsAdmissibleTerminalCost` (Assumption 3), Lipschitz control Lyapunov descent of $M$, and
   `IsProperStageTerminalCost.continuous_mpcValue`.

## Main declarations

- `Papers.«arxiv-2206.09085».mpcValue_eq_iInf_forwardAmbiguityTube`,
  `Papers.«arxiv-2206.09085».continuous_mpcValue_of_monotone`.
- `Papers.«arxiv-2206.09085».mpcArgminSet`, `Papers.«arxiv-2206.09085».mpcOptimalSelector`,
  `Papers.«arxiv-2206.09085».mpcFirstPolicy`, `Papers.«arxiv-2206.09085».mpcFeedbackLaw`,
  `Papers.«arxiv-2206.09085».measurable_mpcFeedbackLaw`.
- `Papers.«arxiv-2206.09085».fullAmbiguitySet`,
  `Papers.«arxiv-2206.09085».IsProperStageTerminalCost`,
  `Papers.«arxiv-2206.09085».IsAdmissibleTerminalCost`,
  `Papers.«arxiv-2206.09085».IsProperStageTerminalCost.continuous_mpcValue`,
  `Papers.«arxiv-2206.09085».IsAdmissibleTerminalCost.exists_lipschitz_clf`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`):
  - Section 2.5 (`\label{sec::ambiguityMPC}`): `\eqref{eq::MPCfeedbackLaw}`, Theorem 1
    (`\label{thm::existence}`), and Remark 4 (`\label{rem::constraints}`).
  - Section 3.1 (`\label{sec::assumptions}`): Assumption 2 (`\label{ass::proper}`), Assumption 3
    (`\label{ass::terminal}`), and Remark 5 (Control Lyapunov Function).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Berge continuity of `mpcValue` -/

section ValueContinuity
/-- When $L(\cdot, \mu)$ and $M$ are continuous and monotone with respect to `AmbiguityEnclosed`,
the MPC value function reduces to minimizing the open-loop forward tube objective over
$\mu \in \mathcal{U}^N$. -/
theorem mpcValue_eq_iInf_forwardAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M)
    (hL_mono : ∀ μ ∈ ℱ.carrier, ∀ {P Q}, AmbiguityEnclosed P Q → L P μ ≤ L Q μ)
    (hM_mono : ∀ {P Q}, AmbiguityEnclosed P Q → M P ≤ M Q) (y : ↥X) :
    mpcValue f hf ℱ Ω N L M y =
      ⨅ μ : Fin N → ↥ℱ.carrier,
        mpcObjective L M (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun i ↦ (μ i).1), μ) := by
  have : Nonempty ↥ℱ.carrier := ℱ.nonempty.to_subtype
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  let g : (Fin N → ↥ℱ.carrier) → ℝ := fun μ ↦
    mpcObjective L M (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun i ↦ (μ i).1), μ)
  have hg_cont : Continuous g := by
    refine (continuous_mpcObjective hL hM).comp (Continuous.prodMk (continuous_pi fun k ↦ ?_)
      continuous_id)
    exact (continuous_forwardAmbiguityTube hf ℱ Ω N k).comp
      (continuous_const.prodMk continuous_id)
  have hbdd : BddBelow (Set.range g) := isCompact_univ.bddBelow_image hg_cont.continuousOn
    |>.mono (by simp)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun μ ↦ mpcValue_le_of_mem hL hM ?_
    rw [mem_mpcFeasibleSet_iff]
    dsimp only
    rw [forwardAmbiguityTube_zero]
    exact ⟨Set.mem_singleton _,
      isAmbiguityTube_forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun i ↦ (μ i).1)⟩
  · rw [mpcValue_def]
    refine le_csInf ((mpcFeasibleSet_nonempty f hf ℱ Ω N y).image _) ?_
    rintro _ ⟨⟨P, μ⟩, hfeas, rfl⟩
    rw [mem_mpcFeasibleSet_iff] at hfeas
    rcases hfeas with ⟨hyP0, htube⟩
    have henc := forwardAmbiguityTube_enclosed_of_tube f hf Ω
      (ambiguityEnclosed_singleton_of_mem hyP0) htube
    have hobj : g μ ≤ mpcObjective L M (P, μ) := by
      simp only [g, mpcObjective_apply]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ hL_mono (μ k).1 (μ k).2 (henc k.castSucc))
        (hM_mono (henc (Fin.last N)))
    exact (ciInf_le hbdd μ).trans hobj

/-- Continuity of `mpcValue` on `↥X` via Berge's Maximum Theorem
(`MeasureTheory.continuous_correspondenceSup`) whenever $L$ and $M$ are continuous and monotone
with respect to `AmbiguityEnclosed`. -/
theorem continuous_mpcValue_of_monotone {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M)
    (hL_mono : ∀ μ ∈ ℱ.carrier, ∀ {P Q}, AmbiguityEnclosed P Q → L P μ ≤ L Q μ)
    (hM_mono : ∀ {P Q}, AmbiguityEnclosed P Q → M P ≤ M Q) :
    Continuous (mpcValue f hf ℱ Ω N L M) := by
  have : Nonempty ↥ℱ.carrier := ℱ.nonempty.to_subtype
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  let Γ : ↥X → Set (Fin N → ↥ℱ.carrier) := fun _ ↦ Set.univ
  have hΓ : MeasureTheory.IsContinuousCorrespondence Γ :=
    ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
      UpperHemicontinuous.of_forall_isOpen (fun _ _ _ hsub ↦ Eventually.of_forall fun _ ↦ hsub),
      lowerHemicontinuous_iff.mpr fun _ ↦
        lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦ Eventually.of_forall fun _ ↦ hne⟩
  let Φobj : ↥X → (Fin N → ↥ℱ.carrier) → ℝ := fun y μ ↦
    -mpcObjective L M (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun i ↦ (μ i).1), μ)
  have hΦ_cont : Continuous (Function.uncurry Φobj) := by
    refine Continuous.neg
      ((continuous_mpcObjective hL hM).comp (Continuous.prodMk ?_ continuous_snd))
    refine continuous_pi fun k ↦ ?_
    exact (continuous_forwardAmbiguityTube hf ℱ Ω N k).comp
      ((continuous_diracAmbiguity.comp continuous_fst).prodMk continuous_snd)
  have heq : mpcValue f hf ℱ Ω N L M = fun y ↦ -MeasureTheory.correspondenceSup Γ Φobj y := by
    ext y
    rw [mpcValue_eq_iInf_forwardAmbiguityTube hf ℱ Ω N hL hM hL_mono hM_mono y,
      MeasureTheory.correspondenceSup_apply]
    simp only [Γ, Set.image_univ]
    have hΦy_cont : Continuous (Φobj y) :=
      hΦ_cont.comp ((continuous_const (y := y)).prodMk continuous_id)
    obtain ⟨μ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΦy_cont.continuousOn
    have hmax_all : ∀ μ : Fin N → ↥ℱ.carrier, Φobj y μ ≤ Φobj y μ₀ :=
      fun μ ↦ hmax (Set.mem_univ μ)
    have hsup_eq : sSup (Set.range (Φobj y)) = Φobj y μ₀ := by
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
        (le_csSup ⟨Φobj y μ₀, by rintro _ ⟨μ, rfl⟩; exact hmax_all μ⟩ (Set.mem_range_self μ₀))
      rintro _ ⟨μ, rfl⟩
      exact hmax_all μ
    rw [hsup_eq]
    let g : (Fin N → ↥ℱ.carrier) → ℝ := fun μ ↦
      mpcObjective L M (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun i ↦ (μ i).1), μ)
    have hg_eq : ∀ μ, -Φobj y μ = g μ := fun μ ↦ neg_neg _
    rw [hg_eq μ₀]
    change ⨅ μ, g μ = g μ₀
    have hg_min : ∀ μ, g μ₀ ≤ g μ := fun μ ↦ by
      have h := hmax_all μ
      dsimp [Φobj, g] at h ⊢
      linarith
    refine le_antisymm ?_ (le_ciInf hg_min)
    exact ciInf_le ⟨g μ₀, by rintro _ ⟨μ, rfl⟩; exact hg_min μ⟩ μ₀
  rw [heq]
  exact (MeasureTheory.continuous_correspondenceSup hΓ hΦ_cont).neg

end ValueContinuity

/-! ### 2. Borel-measurable optimal selector and receding-horizon MPC feedback law -/

section MeasurableMPCFeedback

/-- Argmin correspondence of optimal tube-policy pairs for the MPC problem at state `y : ↥X`. -/
def mpcArgminSet {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) (y : ↥X) :
    Set (MPCDecision X U ℱ N) :=
  {z ∈ mpcFeasibleSet f hf ℱ Ω N y | mpcObjective L M z = mpcValue f hf ℱ Ω N L M y}

@[simp]
theorem mem_mpcArgminSet_iff {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) (y : ↥X)
    (z : MPCDecision X U ℱ N) :
    z ∈ mpcArgminSet f hf ℱ Ω N L M y ↔
      z ∈ mpcFeasibleSet f hf ℱ Ω N y ∧ mpcObjective L M z = mpcValue f hf ℱ Ω N L M y := by
  unfold mpcArgminSet; rfl

/-- Nonemptiness of `mpcArgminSet` when `L` and `M` are continuous. -/
theorem mpcArgminSet_nonempty {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (y : ↥X) :
    (mpcArgminSet f hf ℱ Ω N L M y).Nonempty := by
  obtain ⟨z, hz_mem, _, hz_eq⟩ := exists_mpcMinimizer hf ℱ Ω N hL hM y
  exact ⟨z, (mem_mpcArgminSet_iff f hf ℱ Ω N L M y z).2 ⟨hz_mem, hz_eq⟩⟩

/-- Compactness of `mpcArgminSet` when `L` and `M` are continuous. -/
theorem isCompact_mpcArgminSet {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (y : ↥X) :
    IsCompact (mpcArgminSet f hf ℱ Ω N L M y) := by
  unfold mpcArgminSet
  exact (isCompact_mpcFeasibleSet hf ℱ Ω N y).inter_right
    (isClosed_singleton.preimage (continuous_mpcObjective hL hM))

/-- Upper hemicontinuity of `mpcArgminSet` whenever `mpcValue` is continuous. -/
theorem upperHemicontinuous_mpcArgminSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    UpperHemicontinuous (mpcArgminSet f hf ℱ Ω N L M) := by
  have : CompactSpace (MPCDecision X U ℱ N) := compactSpace_mpcDecision X U ℱ N
  have hclosed_graph : IsClosed {yz : ↥X × MPCDecision X U ℱ N |
      yz.2 ∈ mpcArgminSet f hf ℱ Ω N L M yz.1} := by
    have heq : {yz : ↥X × MPCDecision X U ℱ N | yz.2 ∈ mpcArgminSet f hf ℱ Ω N L M yz.1} =
        {yz | yz.2 ∈ mpcFeasibleSet f hf ℱ Ω N yz.1} ∩
          {yz | mpcObjective L M yz.2 = mpcValue f hf ℱ Ω N L M yz.1} := by
      ext yz; simp [mem_mpcArgminSet_iff]
    rw [heq]
    exact (isClosed_graph_mpcFeasibleSet hf ℱ Ω N).inter
      (isClosed_eq ((continuous_mpcObjective hL hM).comp continuous_snd)
        (hV.comp continuous_fst))
  refine UpperHemicontinuous.of_forall_isOpen fun y O hO hsub ↦ ?_
  let K : Set (↥X × MPCDecision X U ℱ N) :=
    {yz | yz.2 ∈ mpcArgminSet f hf ℱ Ω N L M yz.1} ∩ (Set.univ ×ˢ Oᶜ)
  have hK : IsCompact K := (hclosed_graph.inter (isClosed_univ.prod hO.isClosed_compl)).isCompact
  have hproj_closed : IsClosed (Prod.fst '' K) :=
    (hK.image continuous_fst).isClosed
  have hy_not_mem : y ∉ Prod.fst '' K := by
    rintro ⟨⟨y', z⟩, ⟨hz_min, _, hzO⟩, rfl⟩
    exact hzO (hsub hz_min)
  filter_upwards [hproj_closed.isOpen_compl.mem_nhds hy_not_mem] with y' hy' z hz
  by_contra hzO
  exact hy' ⟨⟨y', z⟩, ⟨hz, Set.mem_univ _, hzO⟩, rfl⟩

/-- Existence of a Borel-measurable optimal selector `σ : ↥X → MPCDecision X U ℱ N` via
Kuratowski–Ryll-Nardzewski (`exists_everywhereMeasurableSelection_of_isEffrosMeasurable`) whenever
`mpcValue` is continuous. -/
theorem exists_measurable_mpcOptimalSelector {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    ∃ σ : ↥X → MPCDecision X U ℱ N,
      Measurable σ ∧ ∀ y : ↥X, σ y ∈ mpcArgminSet f hf ℱ Ω N L M y := by
  have : PolishSpace ↥ℱ.carrier := ℱ.polishSpaceCarrier
  have : PolishSpace (AmbiguitySet ↥X) := polishSpace_ambiguitySet X
  have : PolishSpace (MPCDecision X U ℱ N) := polishSpace_mpcDecision X U ℱ N
  obtain ⟨σ, hσ⟩ := MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (mpcArgminSet_nonempty hf ℱ Ω N hL hM)
    (fun y ↦ (isCompact_mpcArgminSet hf ℱ Ω N hL hM y).isClosed)
    (upperHemicontinuous_mpcArgminSet hf ℱ Ω N hL hM hV).isEffrosMeasurable
  rw [MeasureTheory.isEverywhereMeasurableSelection_iff] at hσ
  exact ⟨σ, hσ.1, hσ.2⟩

/-- Borel-measurable optimal tube-policy selector `(P^\star[y], \mu^\star[y])` for the MPC problem.
-/
def mpcOptimalSelector {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    ↥X → MPCDecision X U ℱ N :=
  (exists_measurable_mpcOptimalSelector hf ℱ Ω N hL hM hV).choose

/-- `mpcOptimalSelector` is Borel measurable. -/
theorem measurable_mpcOptimalSelector {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) :
    Measurable (mpcOptimalSelector hf ℱ Ω N hL hM hV) :=
  (exists_measurable_mpcOptimalSelector hf ℱ Ω N hL hM hV).choose_spec.1

/-- `mpcOptimalSelector` belongs to `mpcArgminSet` at every state `y : ↥X`. -/
theorem mpcOptimalSelector_mem_argmin {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) (y : ↥X) :
    mpcOptimalSelector hf ℱ Ω N hL hM hV y ∈ mpcArgminSet f hf ℱ Ω N L M y :=
  (exists_measurable_mpcOptimalSelector hf ℱ Ω N hL hM hV).choose_spec.2 y

/-- `mpcOptimalSelector` is feasible for every `y : ↥X`. -/
theorem mpcOptimalSelector_mem_feasible {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) (y : ↥X) :
    mpcOptimalSelector hf ℱ Ω N hL hM hV y ∈ mpcFeasibleSet f hf ℱ Ω N y :=
  ((mem_mpcArgminSet_iff f hf ℱ Ω N L M y _).1
    (mpcOptimalSelector_mem_argmin hf ℱ Ω N hL hM hV y)).1

/-- `mpcOptimalSelector` attains `mpcValue` at every `y : ↥X`. -/
theorem mpcObjective_mpcOptimalSelector {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω N L M)) (y : ↥X) :
    mpcObjective L M (mpcOptimalSelector hf ℱ Ω N hL hM hV y) = mpcValue f hf ℱ Ω N L M y :=
  ((mem_mpcArgminSet_iff f hf ℱ Ω N L M y _).1
    (mpcOptimalSelector_mem_argmin hf ℱ Ω N hL hM hV y)).2

/-- First-stage optimal ancillary policy $\mu_0^\star[y] \in \mathcal{U}$ for positive horizon
`N + 1`. -/
def mpcFirstPolicy {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω (N + 1) L M)) (y : ↥X) :
    ↥ℱ.carrier :=
  (mpcOptimalSelector hf ℱ Ω (N + 1) hL hM hV y).2 0

@[simp]
theorem mpcFirstPolicy_apply {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω (N + 1) L M)) (y : ↥X) :
    mpcFirstPolicy hf ℱ Ω N hL hM hV y = (mpcOptimalSelector hf ℱ Ω (N + 1) hL hM hV y).2 0 := by
  unfold mpcFirstPolicy; rfl

/-- Receding-horizon MPC feedback law $\mu_{\mathrm{MPC}}(y) = \mu_0^\star[y](y)$ for positive
horizon `N + 1`. -/
def mpcFeedbackLaw {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω (N + 1) L M)) (y : ↥X) : ↥U :=
  (mpcFirstPolicy hf ℱ Ω N hL hM hV y).1 y

@[simp]
theorem mpcFeedbackLaw_apply {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω (N + 1) L M)) (y : ↥X) :
    mpcFeedbackLaw hf ℱ Ω N hL hM hV y = (mpcFirstPolicy hf ℱ Ω N hL hM hV y).1 y := by
  unfold mpcFeedbackLaw; rfl

/-- Borel measurability of the receding-horizon MPC feedback law $\mu_{\mathrm{MPC}} : X \to U$. -/
theorem measurable_mpcFeedbackLaw {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (hV : Continuous (mpcValue f hf ℱ Ω (N + 1) L M)) :
    Measurable (mpcFeedbackLaw hf ℱ Ω N hL hM hV) := by
  have : PolishSpace ↥ℱ.carrier := ℱ.polishSpaceCarrier
  have : PolishSpace (AmbiguitySet ↥X) := polishSpace_ambiguitySet X
  have : PolishSpace (MPCDecision X U ℱ (N + 1)) := polishSpace_mpcDecision X U ℱ (N + 1)
  have hfirst : Measurable (mpcFirstPolicy hf ℱ Ω N hL hM hV) := by
    have hproj : Continuous (fun z : MPCDecision X U ℱ (N + 1) ↦ z.2 (0 : Fin (N + 1))) :=
      (continuous_apply (0 : Fin (N + 1))).comp continuous_snd
    have heq : mpcFirstPolicy hf ℱ Ω N hL hM hV =
        (fun z : MPCDecision X U ℱ (N + 1) ↦ z.2 (0 : Fin (N + 1))) ∘
          mpcOptimalSelector hf ℱ Ω (N + 1) hL hM hV := by
      ext y; simp
    rw [heq]
    exact hproj.measurable.comp
      ((exists_measurable_mpcOptimalSelector hf ℱ Ω (N + 1) hL hM hV).choose_spec.1)
  have heval : mpcFeedbackLaw hf ℱ Ω N hL hM hV =
      (fun μy : ↥ℱ.carrier × ↥X ↦ μy.1.1 μy.2) ∘
        fun y : ↥X ↦ (mpcFirstPolicy hf ℱ Ω N hL hM hV y, y) := by
    ext y; simp
  rw [heval]
  exact ℱ.continuous_eval.measurable.comp (hfirst.prodMk measurable_id)

end MeasurableMPCFeedback

/-! ### 3. Disturbance ambiguity specializations and standing cost assumptions -/

section CostAssumptions

/-- Full disturbance ambiguity set $\Omega = \mathcal{P}(W)$ representing the min-max worst-case
tube MPC specialization. -/
def fullAmbiguitySet {nw : ℕ} (W : EuclideanDomain nw) : AmbiguitySet ↥W :=
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have : CompactSpace (ProbSpace ↥W) := compactSpace_probSpace
  let w₀ : ↥W := ⟨W.nonempty.choose, W.nonempty.choose_spec⟩
  ⟨⟨Set.univ, isCompact_univ⟩, ⟨diracProb w₀, Set.mem_univ _⟩⟩

@[simp]
theorem mem_fullAmbiguitySet {nw : ℕ} (W : EuclideanDomain nw) (ω : ProbSpace ↥W) :
    ω ∈ fullAmbiguitySet W := by
  unfold fullAmbiguitySet; trivial

/-- Standing stage and terminal cost regularity conditions: `L(·, μ)` for each `μ ∈ ℱ.carrier`
and `M` are proper ambiguity measures, and `L` is jointly continuous on
`AmbiguitySet ↥X × ↥ℱ.carrier`. -/
structure IsProperStageTerminalCost {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (ℱ : AncillaryFamily X U) (L : AmbiguitySet ↥X → LipPolicy X U → ℝ)
    (M : AmbiguitySet ↥X → ℝ) : Prop where
  /-- `L(·, μ)` is a proper ambiguity measure for each `μ ∈ ℱ.carrier`. -/
  proper_stage : ∀ μ ∈ ℱ.carrier, IsProperAmbiguityMeasure (fun P ↦ L P μ)
  /-- `M` is a proper ambiguity measure. -/
  proper_terminal : IsProperAmbiguityMeasure M
  /-- `L` is jointly continuous on `AmbiguitySet ↥X × ↥ℱ.carrier`. -/
  continuous_stage : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1)

/-- `M` is continuous under `IsProperStageTerminalCost`. -/
theorem IsProperStageTerminalCost.continuous_terminal {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {ℱ : AncillaryFamily X U}
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) : Continuous M :=
  hLM.proper_terminal.continuous

/-- Continuity of `mpcValue` on `↥X` under Lipschitz dynamics and `IsProperStageTerminalCost`. -/
theorem IsProperStageTerminalCost.continuous_mpcValue {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    {ℱ : AncillaryFamily X U} (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) :
    Continuous (mpcValue f hf ℱ Ω N L M) :=
  continuous_mpcValue_of_monotone hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal
    (fun μ hμ {_ _} hPQ ↦ (hLM.proper_stage μ hμ).mono hPQ)
    (fun {_ _} hPQ ↦ hLM.proper_terminal.mono hPQ)

/-- Admissible terminal cost conditions: nonnegativity of `L` and `M` together with the terminal
Lyapunov descent inequality
$\forall P \in \mathcal{K}(X),\ \exists \mu \in \mathcal{U}:\ L(P, \mu) + M(F(P, \mu)) \le M(P)$. -/
structure IsAdmissibleTerminalCost {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) : Prop where
  /-- Nonnegativity of the stage cost on `AmbiguitySet ↥X × ℱ.carrier`. -/
  stage_nonneg : ∀ P : AmbiguitySet ↥X, ∀ μ ∈ ℱ.carrier, 0 ≤ L P μ
  /-- Nonnegativity of the terminal cost on `AmbiguitySet ↥X`. -/
  terminal_nonneg : ∀ P : AmbiguitySet ↥X, 0 ≤ M P
  /-- Control Lyapunov terminal descent condition. -/
  terminal_descent : ∀ P : AmbiguitySet ↥X, ∃ μ ∈ ℱ.carrier,
    L P μ + M (ambiguityTransition f hf Ω P μ) ≤ M P

/-- Control Lyapunov consequence: under `IsProperStageTerminalCost` and
`IsAdmissibleTerminalCost`, `M` is globally Lipschitz, nonnegative, and admits at every `P` an
ancillary control `μ ∈ ℱ.carrier` with `M (F(P, μ)) ≤ M P`. -/
theorem IsAdmissibleTerminalCost.exists_lipschitz_clf {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    {hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)}
    {ℱ : AncillaryFamily X U} {Ω : AmbiguitySet ↥W}
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hprop : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ Ω L M) :
    (∃ K_M : ℝ≥0, LipschitzWith K_M M) ∧
      (∀ P, 0 ≤ M P) ∧
      ∀ P : AmbiguitySet ↥X, ∃ μ ∈ ℱ.carrier, M (ambiguityTransition f hf Ω P μ) ≤ M P := by
  refine ⟨hprop.proper_terminal.exists_lipschitzWith, hterm.terminal_nonneg, fun P ↦ ?_⟩
  obtain ⟨μ, hμ, hdesc⟩ := hterm.terminal_descent P
  exact ⟨μ, hμ, by linarith [hterm.stage_nonneg P μ hμ]⟩

end CostAssumptions

end Papers.arxiv_2206_09085

end
