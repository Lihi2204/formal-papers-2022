module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Ahmad,
   "Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators",
   arXiv:2210.04043 (v1), https://arxiv.org/abs/2210.04043. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04043.BasicResults

/-!
# Compactification of Perception Pairs

This module formalizes the Section 4 introduction (, `lines 358–379`), Subsection 4.1
(, `lines 385–459`), and Subsection 4.2 (, ,
, `lines 465–816`; Remark 4  is formalized in
`CircleExample.lean`) of Faraz Ahmad, *Compactification of Perception Pairs and Spaces of Group
Equivariant non-Expansive Operators*, `arXiv:2210.04043v1`.

All intermediate and final carriers (`CompletionDomain`, `extendedSignals`, `extendedGroup`,
`extendedPair`, `closedExtendedSignals`, `semiCompactPair`, `closedExtendedGroup`, and
`compactification`) are defined assuming `[IsSignalMetric P.signals]` alone, with
`(hΦ : TotallyBounded P.signals)` entered only in total-boundedness and compactness theorems.

## Main declarations

- **Metric completion domain (, `lines 378–379`)**:
  `PerceptionPair.CompletionDomain`, `PerceptionPair.domainToCompletion`,
  `PerceptionPair.toCompletionDomain`, `PerceptionPair.totallyBounded_completionDomain`,
  `PerceptionPair.compactSpace_completionDomain`.
- **Subsection 4.1 ( — Extension of Signals)**:
  `PerceptionPair.existsUnique_nonexpansive_extension_closure`, `PerceptionPair.extendSignal`,
  `PerceptionPair.lipschitzWith_one_extendSignal`, `PerceptionPair.extendSignal_toCompletionDomain`,
  `PerceptionPair.tendsto_extendSignal`,
  `PerceptionPair.existsUnique_nonexpansive_extension_completion`, `PerceptionPair.extendedSignals`,
  `PerceptionPair.ExtendedSignals`, `PerceptionPair.sup_image_eq_of_compact_of_dense`,
  `PerceptionPair.isometry_extendSignal`, `PerceptionPair.toExtendedSignals`,
  `PerceptionPair.totallyBounded_extendedSignals`,
  `PerceptionPair.toExtendedSignals_comp_toCompletionDomain`,
  `PerceptionPair.signalEDist_extendedSignals_eq_edist`,
  `PerceptionPair.signalDist_extendedSignals_eq_dist`,
  `PerceptionPair.instIsSignalMetricExtendedSignals`,
  `PerceptionPair.completionDomainIsoExtendedDomain`.
- **Subsubsection 4.2.1 ( — Induced Bijections and $(\hat{\Phi}, \hat{G})$)**:
  `PerceptionPair.extendGroupUniformIsoHom`, `PerceptionPair.extendGroupPerm`,
  `PerceptionPair.extendGroupPermHom`, `PerceptionPair.bijective_extendGroupPerm`,
  `PerceptionPair.extendGroupPerm_inv`, `PerceptionPair.compRight_extendSignal_extendGroupPerm`,
  `PerceptionPair.extendGroupPerm_mem_signalAut`, `PerceptionPair.extendGroupPerm_mul`,
  `PerceptionPair.extendGroupPerm_one`, `PerceptionPair.extendedGroup`,
  `PerceptionPair.extendedGroup_le_signalAut`, `PerceptionPair.extendedPair`,
  `PerceptionPair.toExtendedGroup`, `PerceptionPair.extendedGroupMulEquiv`,
  `PerceptionPair.isometry_toExtendedGroup`, `PerceptionPair.extendedGroupIso`,
  `PerceptionPair.compactSpace_extendedGroup_of_completeSpace`,
  `PerceptionPair.toExtendedGroup_comm_toCompletionDomain`,
  `PerceptionPair.eq_extendGroupPerm_of_mem_signalAut`.
- **Subsubsection 4.2.2 ( — Closures and Compactification)**:
  `PerceptionPair.closedExtendedSignals`,
  `PerceptionPair.lipschitzWith_one_of_mem_closedExtendedSignals`,
  `PerceptionPair.isCompact_closedExtendedSignals`,
  `PerceptionPair.compactSpace_closedExtendedSignals`,
  `PerceptionPair.signalEDist_closedExtendedSignals_eq_extendedSignals`,
  `PerceptionPair.signalDist_closedExtendedSignals_eq_extendedSignals`,
  `PerceptionPair.instIsSignalMetricClosedExtendedSignals`,
  `PerceptionPair.completionDomainIsoClosedExtendedDomain`,
  `PerceptionPair.isSignalOperation_closedExtendedSignals_of_mem_signalAut`,
  `PerceptionPair.signalAut_extendedSignals_le_closedExtendedSignals`,
  `PerceptionPair.extendedGroup_le_signalAut_closedExtendedSignals`,
  `PerceptionPair.semiCompactPair`, `PerceptionPair.extendedToSemiCompactGroup`,
  `PerceptionPair.isometry_extendedToSemiCompactGroup`,
  `PerceptionPair.extendedGroupInUniformIso`, `PerceptionPair.extendedAutInUniformIso`,
  `PerceptionPair.topologicalClosure_extendedGroup_le_extendedAut`,
  `PerceptionPair.topologicalClosure_extendedAut_le_range_closedExtendedSignals`,
  `PerceptionPair.closedExtendedGroup`, `PerceptionPair.closedExtendedGroup_le_signalAut`,
  `PerceptionPair.extendedGroup_le_closedExtendedGroup`,
  `PerceptionPair.autSubgroup_closedExtendedGroup_eq_topologicalClosure`,
  `PerceptionPair.compactification`, `PerceptionPair.compactSpace_compactification_autGroup`,
  `PerceptionPair.compactSpace_compactification_groupSpace`,
  `PerceptionPair.isTopologicalGroup_semiCompact_and_compactification`,
  `PerceptionPair.isCompact_compactification`, `PerceptionPair.DenseIsometricEmbedding`,
  `PerceptionPair.IsDenseIsometricEmbeddingMaps`, `PerceptionPair.IsIsometricallyEmbedded`,
  `PerceptionPair.IsCompactification`, `PerceptionPair.CompactificationEmbedding`,
  `PerceptionPair.toCompactificationDomain`, `PerceptionPair.toCompactificationSignals`,
  `PerceptionPair.toCompactificationGroup`,
  `PerceptionPair.denseIsometricEmbeddingCompactification`,
  `PerceptionPair.compactificationEmbedding`,
  `PerceptionPair.isCompactification_compactification`, `PerceptionPair.exists_compactification`.

## Source correspondence

Corresponds to Section 4 (, `lines 358–816`) of `arXiv:2210.04043v1`:
- Subsection 4.1: , , ,
  , , .
- Subsubsection 4.2.1: , ,
  , , , ,
  .
- Subsubsection 4.2.2: , ,
  , , , ,
  , , Definition 5 (`lines 803–806`), .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Function Set UniformSpace
open Metric (UniformIsometryEquiv)
open scoped ENNReal NNReal Topology UniformConvergence lp

universe u v

namespace PerceptionPair

/-! ### 1. General Propositions Recorded in Subsection 4.1 -/

section GeneralPreliminaries

/-- Every non-expansive (`1`-Lipschitz)
real-valued map $f : S \to \mathbb{R}$ on a subset $S$ of a metric space $M$ admits a unique
non-expansive extension $\bar{f} : \overline{S} \to \mathbb{R}$. -/
theorem existsUnique_nonexpansive_extension_closure {M : Type*} [MetricSpace M] {S : Set M}
    {f : S → ℝ} (hf : LipschitzWith 1 f) :
    ∃! g : closure S → ℝ,
      LipschitzWith 1 g ∧ ∀ x (hx : x ∈ S), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ :=
  Metric.existsUnique_nonexpansive_extension_closure_real hf

/-- If $K$ is a compact topological space,
$A \subseteq K$ is dense in $K$, and $f : K \to \mathbb{R}$ is continuous, then
$\sup f(K) = \sup f(A)$. -/
theorem sup_image_eq_of_compact_of_dense {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Set K} (hA : Dense A) {f : K → ℝ} (hf : Continuous f) :
    sSup (f '' Set.univ) = sSup (f '' A) :=
  hA.csSup_univ_eq_csSup_image_of_compactSpace hf

end GeneralPreliminaries

/-! ### 2. Metric Completion Domain and Subsection 4.1 ( — Extension of Signals) -/

section SignalExtension

variable {X : Type u} [Nonempty X] (P : PerceptionPair X) [IsSignalMetric P.signals]

/-- The metric completion $\hat{X}$ of $(X, D_X)$ (`P.Domain`). -/
abbrev CompletionDomain : Type u := UniformSpace.Completion P.Domain

/-- Nonemptiness of the metric completion $\hat{X}$. -/
instance instNonemptyCompletionDomain : Nonempty P.CompletionDomain :=
  (UniformSpace.Completion.nonempty_completion_iff P.Domain).mpr inferInstance

/-- Canonical isometric dense embedding $P.\mathrm{Domain} \hookrightarrow \hat{X}$. -/
def domainToCompletion : P.Domain → P.CompletionDomain :=
  UniformSpace.Completion.coe'

/-- Explicit definition of `PerceptionPair.domainToCompletion`. -/
theorem domainToCompletion_def (x : P.Domain) : P.domainToCompletion x = (x : P.CompletionDomain) :=
  rfl

/-- Canonical inclusion $j : X \to \hat{X}$ factoring through `toSignalDomain P.signals`. -/
def toCompletionDomain (x : X) : P.CompletionDomain :=
  P.domainToCompletion (toSignalDomain P.signals x)

/-- Explicit definition of `PerceptionPair.toCompletionDomain`. -/
theorem toCompletionDomain_def (x : X) :
    P.toCompletionDomain x = (toSignalDomain P.signals x : P.CompletionDomain) := rfl

/-- `P.domainToCompletion` is an isometry. -/
theorem isometry_domainToCompletion : Isometry P.domainToCompletion :=
  UniformSpace.Completion.coe_isometry

/-- `P.domainToCompletion` has dense range in $\hat{X}$. -/
theorem denseRange_domainToCompletion : DenseRange P.domainToCompletion :=
  UniformSpace.Completion.denseRange_coe

/-- `P.toCompletionDomain : X → P.CompletionDomain` has dense range in $\hat{X}$. -/
theorem denseRange_toCompletionDomain : DenseRange P.toCompletionDomain :=
  P.denseRange_domainToCompletion.comp (toSignalDomain P.signals).surjective.denseRange
    P.isometry_domainToCompletion.continuous

/-- Distance preservation `dist (P.toCompletionDomain x₁) (P.toCompletionDomain x₂) =
signalDist P.signals x₁ x₂`. -/
@[simp, grind =]
theorem dist_toCompletionDomain (x₁ x₂ : X) :
    dist (P.toCompletionDomain x₁) (P.toCompletionDomain x₂) = signalDist P.signals x₁ x₂ :=
  UniformSpace.Completion.dist_eq (toSignalDomain P.signals x₁) (toSignalDomain P.signals x₂)

/-- Extended distance preservation `edist (P.toCompletionDomain x₁) (P.toCompletionDomain x₂) =
signalEDist P.signals x₁ x₂`. -/
@[simp, grind =]
theorem edist_toCompletionDomain (x₁ x₂ : X) :
    edist (P.toCompletionDomain x₁) (P.toCompletionDomain x₂) = signalEDist P.signals x₁ x₂ :=
  UniformSpace.Completion.edist_eq (toSignalDomain P.signals x₁) (toSignalDomain P.signals x₂)

/-- When `P.signals` is totally bounded, $\hat{X}$ is totally
bounded. -/
theorem totallyBounded_completionDomain (hΦ : TotallyBounded P.signals) :
    TotallyBounded (Set.univ : Set P.CompletionDomain) := by
  rw [← P.denseRange_domainToCompletion.closure_range, totallyBounded_closure, ← image_univ,
    totallyBounded_image_iff P.isometry_domainToCompletion.isUniformInducing]
  exact P.totallyBounded_domain hΦ

/-- When `P.signals` is totally bounded, the metric completion
$\hat{X}$ is a compact metric space. -/
theorem compactSpace_completionDomain (hΦ : TotallyBounded P.signals) :
    CompactSpace P.CompletionDomain :=
  ⟨(P.totallyBounded_completionDomain hΦ).isCompact_of_isClosed isClosed_univ⟩

/-- Underlying real-valued extension $\hat{\varphi} : \hat{X} \to \mathbb{R}$ of a signal
$\varphi \in \Phi$ to `P.CompletionDomain`. -/
def extendSignalFun (φ : P.Signals) : P.CompletionDomain → ℝ :=
  UniformSpace.Completion.extension (fun x : P.Domain ↦ φ.1 ((toSignalDomain P.signals).symm x))

/-- Explicit definition of `PerceptionPair.extendSignalFun`. -/
theorem extendSignalFun_def (φ : P.Signals) :
    P.extendSignalFun φ =
      UniformSpace.Completion.extension
        (fun x : P.Domain ↦ φ.1 ((toSignalDomain P.signals).symm x)) := rfl

/-- `P.extendSignalFun φ` is `1`-Lipschitz on $\hat{X}$. -/
theorem lipschitzWith_one_extendSignalFun (φ : P.Signals) :
    LipschitzWith 1 (P.extendSignalFun φ) :=
  (P.lipschitzWith_one_signal φ).completion_extension

@[simp, grind =]
theorem extendSignalFun_domainToCompletion (φ : P.Signals) (x : P.Domain) :
    P.extendSignalFun φ (P.domainToCompletion x) = φ.1 ((toSignalDomain P.signals).symm x) :=
  UniformSpace.Completion.extension_coe (P.uniformContinuous_signal φ) x

@[simp, grind =]
theorem extendSignalFun_toCompletionDomain (φ : P.Signals) (x : X) :
    P.extendSignalFun φ (P.toCompletionDomain x) = φ.1 x :=
  P.extendSignalFun_domainToCompletion φ (toSignalDomain P.signals x)

private lemma abs_extendSignalFun_le_norm (φ : P.Signals) (xh : P.CompletionDomain) :
    |P.extendSignalFun φ xh| ≤ ‖φ.1‖ := by
  have hclosed : IsClosed {z : P.CompletionDomain | |P.extendSignalFun φ z| ≤ ‖φ.1‖} :=
    isClosed_le (continuous_abs.comp (P.lipschitzWith_one_extendSignalFun φ).continuous)
      continuous_const
  have hsub : Set.range P.toCompletionDomain ⊆
      {z : P.CompletionDomain | |P.extendSignalFun φ z| ≤ ‖φ.1‖} := by
    rintro _ ⟨x, rfl⟩
    change |P.extendSignalFun φ (P.toCompletionDomain x)| ≤ ‖φ.1‖
    rw [extendSignalFun_toCompletionDomain, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero φ.1 x
  exact hclosed.closure_subset_iff.mpr hsub (P.denseRange_toCompletionDomain xh)

/-- Canonical bounded extended signal
$\hat{\varphi} \in \ell^\infty(\hat{X}, \mathbb{R})$ associated with $\varphi \in \Phi$. -/
def extendSignal (φ : P.Signals) : ℓ^∞(P.CompletionDomain, ℝ) :=
  ⟨P.extendSignalFun φ, memℓp_infty ⟨‖φ.1‖, by
    rintro _ ⟨xh, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    exact P.abs_extendSignalFun_le_norm φ xh⟩⟩

/-- Explicit underlying function of `PerceptionPair.extendSignal`. -/
theorem extendSignal_def (φ : P.Signals) (xh : P.CompletionDomain) :
    P.extendSignal φ xh = P.extendSignalFun φ xh := rfl

/-- Each extended signal $\hat{\varphi}$ is `1`-Lipschitz
(non-expansive) on $\hat{X}$. -/
theorem lipschitzWith_one_extendSignal (φ : P.Signals) :
    LipschitzWith 1 (fun xh : P.CompletionDomain ↦ P.extendSignal φ xh) :=
  P.lipschitzWith_one_extendSignalFun φ

/-- Pointwise real-distance non-expansiveness of `P.extendSignal φ`. -/
theorem abs_extendSignal_sub_le (φ : P.Signals) (xh yh : P.CompletionDomain) :
    |P.extendSignal φ xh - P.extendSignal φ yh| ≤ dist xh yh := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (P.lipschitzWith_one_extendSignal φ).dist_le_mul xh yh

@[simp, grind =]
theorem extendSignal_domainToCompletion (φ : P.Signals) (x : P.Domain) :
    P.extendSignal φ (P.domainToCompletion x) = φ.1 ((toSignalDomain P.signals).symm x) :=
  P.extendSignalFun_domainToCompletion φ x

/-- `P.extendSignal φ` extends `φ` along `P.toCompletionDomain : X → P.CompletionDomain`. -/
@[simp, grind =]
theorem extendSignal_toCompletionDomain (φ : P.Signals) (x : X) :
    P.extendSignal φ (P.toCompletionDomain x) = φ.1 x :=
  P.extendSignalFun_toCompletionDomain φ x

/-- For any sequence
$(x_n)_{n \in \mathbb{N}}$ in $X$ whose images in $\hat{X}$ converge to $\hat{x}$,
$\hat{\varphi}(\hat{x}) = \lim_{n \to \infty} \varphi(x_n)$. -/
theorem tendsto_extendSignal (φ : P.Signals) {xSeq : ℕ → X} {xh : P.CompletionDomain}
    (hx : Tendsto (fun n ↦ P.toCompletionDomain (xSeq n)) atTop (𝓝 xh)) :
    Tendsto (fun n ↦ φ.1 (xSeq n)) atTop (𝓝 (P.extendSignal φ xh)) :=
  (((P.lipschitzWith_one_extendSignal φ).continuous.tendsto xh).comp hx).congr fun n ↦
    P.extendSignal_toCompletionDomain φ (xSeq n)

/-- Uniqueness of continuous extensions to $\hat{X}$: any continuous $g : \hat{X} \to \mathbb{R}$
agreeing with $\varphi$ on $X$ equals `P.extendSignal φ`. -/
theorem eq_extendSignal_of_continuous (φ : P.Signals) {g : P.CompletionDomain → ℝ}
    (hg : Continuous g) (heq : ∀ x : X, g (P.toCompletionDomain x) = φ.1 x) :
    g = ⇑(P.extendSignal φ) := by
  funext xh
  have hclosed : IsClosed {z : P.CompletionDomain | g z = P.extendSignal φ z} :=
    isClosed_eq hg (P.lipschitzWith_one_extendSignal φ).continuous
  have hsub : Set.range P.toCompletionDomain ⊆
      {z : P.CompletionDomain | g z = P.extendSignal φ z} := by
    rintro _ ⟨x, rfl⟩
    change g (P.toCompletionDomain x) = P.extendSignal φ (P.toCompletionDomain x)
    rw [heq x, extendSignal_toCompletionDomain]
  exact hclosed.closure_subset_iff.mpr hsub (P.denseRange_toCompletionDomain xh)

/-- Each $\varphi \in \Phi$ admits
a unique non-expansive extension $\hat{X} \to \mathbb{R}$ agreeing with $\varphi$ on $X$. -/
theorem existsUnique_nonexpansive_extension_completion (φ : P.Signals) :
    ∃! g : P.CompletionDomain → ℝ,
      LipschitzWith 1 g ∧ ∀ x : X, g (P.toCompletionDomain x) = φ.1 x :=
  ⟨⇑(P.extendSignal φ), ⟨P.lipschitzWith_one_extendSignal φ, P.extendSignal_toCompletionDomain φ⟩,
    fun _ ⟨hg_lip, hg_eq⟩ ↦ P.eq_extendSignal_of_continuous φ hg_lip.continuous hg_eq⟩

/-- The set $\hat{\Phi} := \{\hat{\varphi} : \hat{X} \to \mathbb{R} \mid \varphi \in \Phi\}
\subseteq \ell^\infty(\hat{X}, \mathbb{R})$ of extended signals on $\hat{X}$. -/
def extendedSignals : Set ℓ^∞(P.CompletionDomain, ℝ) :=
  Set.range P.extendSignal

/-- Explicit definition of `PerceptionPair.extendedSignals`. -/
theorem extendedSignals_def : P.extendedSignals = Set.range P.extendSignal := rfl

/-- Type of extended signals $\hat{\Phi}$ as a metric subtype of
$\ell^\infty(\hat{X}, \mathbb{R})$. -/
abbrev ExtendedSignals : Type u := ↥P.extendedSignals

/-- Extending signals $\varphi \mapsto \hat{\varphi}$ preserves
uniform distances identically (`Isometry P.extendSignal`), proved via dense-subset invariance of
continuous suprema (`Dense.csSup_range_eq_csSup_image`). -/
theorem isometry_extendSignal : Isometry P.extendSignal := by
  refine Isometry.of_dist_eq fun φ₁ φ₂ ↦ ?_
  rw [dist_signal_eq_ciSup, Subtype.dist_eq, dist_signal_eq_ciSup]
  let f : P.CompletionDomain → ℝ := fun z ↦ |P.extendSignal φ₁ z - P.extendSignal φ₂ z|
  have hf_cont : Continuous f :=
    continuous_abs.comp ((P.lipschitzWith_one_extendSignal φ₁).continuous.sub
      (P.lipschitzWith_one_extendSignal φ₂).continuous)
  have hf_bdd : BddAbove (Set.range f) := by
    simpa only [f, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
      (lp.memℓp (P.extendSignal φ₁ - P.extendSignal φ₂)).bddAbove
  rw [iSup, iSup, P.denseRange_toCompletionDomain.csSup_range_eq_csSup_image hf_cont hf_bdd]
  have himg : f '' Set.range P.toCompletionDomain = Set.range (fun x : X ↦ |φ₁.1 x - φ₂.1 x|) := by
    ext r
    simp [f]
  rw [himg]

/-- Canonical isometric bijection
$i : \Phi \simeq_{\mathrm{iso}} \hat{\Phi}$ sending $\varphi \in \Phi$ to $\hat{\varphi} \in
\hat{\Phi}$. -/
def toExtendedSignals : P.Signals ≃ᵢ P.ExtendedSignals :=
  let f : P.Signals → P.ExtendedSignals := fun φ ↦ ⟨P.extendSignal φ, ⟨φ, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ P.isometry_extendSignal.injective (congrArg Subtype.val h),
      by rintro ⟨_, φ, rfl⟩; exact ⟨φ, rfl⟩⟩
  { toEquiv := Equiv.ofBijective f hbij
    isometry_toFun := P.isometry_extendSignal }

@[simp, grind =]
theorem coe_toExtendedSignals (φ : P.Signals) :
    (P.toExtendedSignals φ : ℓ^∞(P.CompletionDomain, ℝ)) = P.extendSignal φ := rfl

@[simp, grind =]
theorem toExtendedSignals_symm_extendSignal (φ : P.Signals) :
    P.toExtendedSignals.symm ⟨P.extendSignal φ, ⟨φ, rfl⟩⟩ = φ :=
  P.toExtendedSignals.symm_apply_apply φ

/-- When $\Phi$ is totally bounded, the space $\hat{\Phi}$
of extended signals is totally bounded. -/
theorem totallyBounded_extendedSignals (hΦ : TotallyBounded P.signals) :
    TotallyBounded P.extendedSignals := by
  rw [extendedSignals_def, ← image_univ]
  have hiso : Isometry (Subtype.val : P.Signals → ℓ^∞(X, ℝ)) := fun _ _ ↦ rfl
  have htb_sub : TotallyBounded (Set.univ : Set P.Signals) := by
    rw [← totallyBounded_image_iff hiso.isUniformInducing]
    simpa [image_univ] using hΦ
  exact htb_sub.image P.isometry_extendSignal.uniformContinuous

/-- Commutativity $i(\varphi) \circ j = \varphi$ for every
$\varphi \in \Phi$. -/
theorem toExtendedSignals_comp_toCompletionDomain (φ : P.Signals) :
    ⇑(P.toExtendedSignals φ).1 ∘ P.toCompletionDomain = ⇑φ.1 := by
  ext x; exact P.extendSignal_toCompletionDomain φ x

/-- On $\hat{X}$, the extended
pseudometric $D_{\hat{X}}$ induced by $\hat{\Phi}$ coincides identically with the completion
extended metric $\hat{D}_{\hat{X}}$. -/
theorem signalEDist_extendedSignals_eq_edist (xh yh : P.CompletionDomain) :
    signalEDist P.extendedSignals xh yh = edist xh yh := by
  have hle_all : ∀ a b : P.CompletionDomain, signalEDist P.extendedSignals a b ≤ edist a b :=
    fun a b ↦ by
      refine iSup₂_le ?_
      rintro _ ⟨φ, rfl⟩
      simpa only [ENNReal.coe_one, one_mul] using P.lipschitzWith_one_extendSignal φ a b
  refine le_antisymm (hle_all xh yh) ?_
  have hbound : ∀ p q : P.CompletionDomain × P.CompletionDomain,
      signalEDist P.extendedSignals p.1 p.2 ≤
        signalEDist P.extendedSignals q.1 q.2 + (edist p q + edist p q) := fun p q ↦ calc
    signalEDist P.extendedSignals p.1 p.2
        ≤ signalEDist P.extendedSignals p.1 q.1 +
            (signalEDist P.extendedSignals q.1 q.2 + signalEDist P.extendedSignals q.2 p.2) :=
          (signalEDist_triangle _ _ _ _).trans
            (add_le_add le_rfl (signalEDist_triangle _ _ _ _))
    _ = signalEDist P.extendedSignals q.1 q.2 +
          (signalEDist P.extendedSignals p.1 q.1 + signalEDist P.extendedSignals q.2 p.2) := by
          ac_rfl
    _ ≤ signalEDist P.extendedSignals q.1 q.2 + (edist p.1 q.1 + edist q.2 p.2) :=
          add_le_add le_rfl (add_le_add (hle_all _ _) (hle_all _ _))
    _ ≤ signalEDist P.extendedSignals q.1 q.2 + (edist p q + edist p q) := by
          rw [edist_comm q.2 p.2]
          exact add_le_add le_rfl (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hlip_real : LipschitzWith 2 (fun p : P.CompletionDomain × P.CompletionDomain ↦
      signalDist P.extendedSignals p.1 p.2) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Real.dist_eq, NNReal.coe_ofNat]
      have hfin : ∀ r : P.CompletionDomain × P.CompletionDomain,
          signalEDist P.extendedSignals r.1 r.2 ≠ ⊤ := fun r ↦
        ne_top_of_le_ne_top (edist_ne_top r.1 r.2) (hle_all r.1 r.2)
      have hed_fin : ∀ r s : P.CompletionDomain × P.CompletionDomain,
          edist r s + edist r s ≠ ⊤ := fun r s ↦
        ENNReal.add_ne_top.mpr ⟨edist_ne_top r s, edist_ne_top r s⟩
      have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin q, hed_fin p q⟩) (hbound p q)
      have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin p, hed_fin q p⟩) (hbound q p)
      rw [ENNReal.toReal_add (hfin q) (hed_fin p q), ENNReal.toReal_add (edist_ne_top p q)
        (edist_ne_top p q), ← dist_edist] at h₁
      rw [ENNReal.toReal_add (hfin p) (hed_fin q p), ENNReal.toReal_add (edist_ne_top q p)
        (edist_ne_top q p), edist_comm q p, ← dist_edist] at h₂
      have hd_p := signalDist_def P.extendedSignals p.1 p.2
      have hd_q := signalDist_def P.extendedSignals q.1 q.2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcont_rhs : Continuous (fun p : P.CompletionDomain × P.CompletionDomain ↦
      signalEDist P.extendedSignals p.1 p.2) :=
    (ENNReal.continuous_ofReal.comp hlip_real.continuous).congr fun p ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (edist_ne_top p.1 p.2) (hle_all p.1 p.2))
  have hclosed : IsClosed {p : P.CompletionDomain × P.CompletionDomain |
      edist p.1 p.2 ≤ signalEDist P.extendedSignals p.1 p.2} :=
    isClosed_le continuous_edist hcont_rhs
  have hd : DenseRange (Prod.map P.domainToCompletion P.domainToCompletion) :=
    P.denseRange_domainToCompletion.prodMap P.denseRange_domainToCompletion
  have hsub : Set.range (Prod.map P.domainToCompletion P.domainToCompletion) ⊆
      {p : P.CompletionDomain × P.CompletionDomain |
        edist p.1 p.2 ≤ signalEDist P.extendedSignals p.1 p.2} := by
    rintro _ ⟨⟨x₀, y₀⟩, rfl⟩
    change edist (P.domainToCompletion x₀) (P.domainToCompletion y₀) ≤
      signalEDist P.extendedSignals (P.domainToCompletion x₀) (P.domainToCompletion y₀)
    rw [P.isometry_domainToCompletion.edist_eq, edist_signalDomain_eq]
    refine iSup₂_le fun φ hφ ↦ ?_
    have hext : P.extendSignal ⟨φ, hφ⟩ ∈ P.extendedSignals := ⟨⟨φ, hφ⟩, rfl⟩
    have hle := edist_apply_le_signalEDist hext (P.domainToCompletion x₀) (P.domainToCompletion y₀)
    simpa only [extendSignal_domainToCompletion] using hle
  exact hclosed.closure_subset_iff.mpr hsub (hd (xh, yh))

/-- On $\hat{X}$, $D_{\hat{X}} = \hat{D}_{\hat{X}}$. -/
@[simp, grind =]
theorem signalDist_extendedSignals_eq_dist (xh yh : P.CompletionDomain) :
    signalDist P.extendedSignals xh yh = dist xh yh := by
  rw [signalDist_def, signalEDist_extendedSignals_eq_edist, dist_edist]

/-- $\hat{\Phi}$ endows $\hat{X}$ with a genuine metric
structure (`IsSignalMetric P.extendedSignals`). -/
instance instIsSignalMetricExtendedSignals : IsSignalMetric P.extendedSignals where
  edist_ne_top xh yh := by
    rw [signalEDist_extendedSignals_eq_edist]
    exact edist_ne_top xh yh
  eq_of_edist_eq_zero {xh yh} h := by
    rw [signalEDist_extendedSignals_eq_edist] at h
    exact eq_of_edist_eq_zero h

/-- Canonical isometric identification $\hat{X} \simeq_{\mathrm{iso}}
\mathrm{SignalDomain}\,\hat{\Phi}$. -/
def completionDomainIsoExtendedDomain :
    P.CompletionDomain ≃ᵢ SignalDomain P.extendedSignals where
  toEquiv := toSignalDomain P.extendedSignals
  isometry_toFun xh yh := by
    change signalEDist P.extendedSignals xh yh = edist xh yh
    exact P.signalEDist_extendedSignals_eq_edist xh yh

@[simp, grind =]
theorem completionDomainIsoExtendedDomain_apply (xh : P.CompletionDomain) :
    P.completionDomainIsoExtendedDomain xh = toSignalDomain P.extendedSignals xh := rfl

end SignalExtension

/-! ### 3. Subsubsection 4.2.1 ( — Induced Bijections and $(\hat{\Phi}, \hat{G})$) -/

section InducedBijections

variable {X : Type u} [Nonempty X] (P : PerceptionPair X) [IsSignalMetric P.signals]

/-- Group homomorphism $G \to \mathrm{Iso}(\hat{X})$ lifting each $g \in G$ to its completion
isometry $\hat{g}$ on `P.CompletionDomain`. -/
def extendGroupUniformIsoHom :
    P.GroupSpace →* UniformIsometryEquiv P.CompletionDomain P.CompletionDomain :=
  (UniformIsometryEquiv.completionMonoidHom P.Domain).comp P.groupToUniformIso

/-- Explicit definition of `PerceptionPair.extendGroupUniformIsoHom`. -/
theorem extendGroupUniformIsoHom_def :
    P.extendGroupUniformIsoHom =
      (UniformIsometryEquiv.completionMonoidHom P.Domain).comp P.groupToUniformIso := rfl

/-- `P.extendGroupUniformIsoHom` preserves uniform extended distances identically. -/
theorem isometry_extendGroupUniformIsoHom : Isometry P.extendGroupUniformIsoHom :=
  UniformIsometryEquiv.isometry_completionMap.comp P.isometry_groupToUniformIso

/-- Induced bijection $\hat{g} \in \mathrm{Perm}(\hat{X})$ associated with $g \in G$. -/
def extendGroupPerm (g : P.GroupSpace) : Equiv.Perm P.CompletionDomain :=
  (P.extendGroupUniformIsoHom g).toIsometryEquiv.toEquiv

/-- Explicit definition of `PerceptionPair.extendGroupPerm`. -/
theorem extendGroupPerm_def (g : P.GroupSpace) :
    P.extendGroupPerm g = (P.extendGroupUniformIsoHom g).toIsometryEquiv.toEquiv := rfl

/-- Group homomorphism $G \to \mathrm{Perm}(\hat{X})$ sending $g \mapsto \hat{g}$. -/
def extendGroupPermHom : P.GroupSpace →* Equiv.Perm P.CompletionDomain where
  toFun := P.extendGroupPerm
  map_one' := Equiv.ext fun xh ↦ by
    change P.extendGroupUniformIsoHom 1 xh = xh
    rw [map_one, UniformIsometryEquiv.one_apply]
  map_mul' g h := Equiv.ext fun xh ↦ by
    change P.extendGroupUniformIsoHom (g * h) xh =
      P.extendGroupUniformIsoHom g (P.extendGroupUniformIsoHom h xh)
    rw [map_mul, UniformIsometryEquiv.mul_apply]

@[simp, grind =]
theorem extendGroupPermHom_apply (g : P.GroupSpace) :
    P.extendGroupPermHom g = P.extendGroupPerm g := rfl

@[simp, grind =]
theorem extendGroupPerm_domainToCompletion (g : P.GroupSpace) (x : P.Domain) :
    P.extendGroupPerm g (P.domainToCompletion x) =
      P.domainToCompletion (P.groupToUniformIso g x) :=
  UniformIsometryEquiv.completionMap_coe (P.groupToUniformIso g) x

/-- Restriction property $\hat{g}(j(x)) = j(g(x))$ on $X$. -/
@[simp, grind =]
theorem extendGroupPerm_toCompletionDomain (g : P.GroupSpace) (x : X) :
    P.extendGroupPerm g (P.toCompletionDomain x) =
      P.toCompletionDomain (P.groupPerm g x) :=
  P.extendGroupPerm_domainToCompletion g (toSignalDomain P.signals x)

/-- Sequential characterization of $\hat{g}$: if $j(x_n) \to \hat{x}$ in $\hat{X}$,
then $j(g(x_n)) \to \hat{g}(\hat{x})$. -/
theorem tendsto_extendGroupPerm (g : P.GroupSpace) {xSeq : ℕ → X} {xh : P.CompletionDomain}
    (hx : Tendsto (fun n ↦ P.toCompletionDomain (xSeq n)) atTop (𝓝 xh)) :
    Tendsto (fun n ↦ P.toCompletionDomain (P.groupPerm g (xSeq n))) atTop
      (𝓝 (P.extendGroupPerm g xh)) := by
  have hcont : Continuous (P.extendGroupPerm g) := (P.extendGroupUniformIsoHom g).continuous
  exact ((hcont.tendsto xh).comp hx).congr fun n ↦
    P.extendGroupPerm_toCompletionDomain g (xSeq n)

/-- The map $\hat{g} : \hat{X} \to \hat{X}$ is bijective
for every $g \in G$. -/
theorem bijective_extendGroupPerm (g : P.GroupSpace) :
    Function.Bijective (P.extendGroupPerm g) :=
  (P.extendGroupPerm g).bijective

/-- $(\hat{g})^{-1} = \widehat{g^{-1}}$ for every
$g \in G$. -/
@[simp, grind =]
theorem extendGroupPerm_inv (g : P.GroupSpace) :
    (P.extendGroupPerm g)⁻¹ = P.extendGroupPerm g⁻¹ :=
  (map_inv P.extendGroupPermHom g).symm

@[simp, grind =]
theorem extendGroupPerm_symm (g : P.GroupSpace) :
    (P.extendGroupPerm g).symm = P.extendGroupPerm g⁻¹ :=
  P.extendGroupPerm_inv g

/-- For each $\varphi \in \Phi$ and $g \in G$,
$\hat{\varphi} \circ \hat{g} = \widehat{\varphi \circ g}$. -/
@[simp, grind =]
theorem compRight_extendSignal_extendGroupPerm (φ : P.Signals) (g : P.GroupSpace) :
    compRight (P.extendSignal φ) (P.extendGroupPerm g) = P.extendSignal (P.act φ g) := by
  ext xh
  have hcont : Continuous (fun z : P.CompletionDomain ↦
      compRight (P.extendSignal φ) (P.extendGroupPerm g) z) :=
    (P.lipschitzWith_one_extendSignal φ).continuous.comp (P.extendGroupUniformIsoHom g).continuous
  have hfn := P.eq_extendSignal_of_continuous (P.act φ g) hcont fun x ↦ by
    change P.extendSignal φ (P.extendGroupPerm g (P.toCompletionDomain x)) = (P.act φ g).1 x
    rw [extendGroupPerm_toCompletionDomain, extendSignal_toCompletionDomain, act_coe,
      compRight_apply]
  exact congrFun hfn xh

/-- For each $g \in G$,
$\hat{g} \in \mathrm{Aut}_{\hat{\Phi}}(\hat{X})$. -/
theorem extendGroupPerm_mem_signalAut (g : P.GroupSpace) :
    P.extendGroupPerm g ∈ signalAut P.extendedSignals := by
  rw [mem_signalAut_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact ⟨P.act φ g, (P.compRight_extendSignal_extendGroupPerm φ g).symm⟩
  · rintro _ ⟨φ, rfl⟩
    rw [extendGroupPerm_symm]
    exact ⟨P.act φ g⁻¹, (P.compRight_extendSignal_extendGroupPerm φ g⁻¹).symm⟩

/-- For each $g, h \in G$,
$\hat{g}\hat{h} = \widehat{gh}$. -/
@[simp, grind =]
theorem extendGroupPerm_mul (g h : P.GroupSpace) :
    P.extendGroupPerm (g * h) = P.extendGroupPerm g * P.extendGroupPerm h :=
  map_mul P.extendGroupPermHom g h

/-- $\widehat{\mathrm{id}_X} = \mathrm{id}_{\hat{X}}$. -/
@[simp, grind =]
theorem extendGroupPerm_one : P.extendGroupPerm 1 = 1 :=
  map_one P.extendGroupPermHom

/-- The induced subgroup $\hat{G} := \{\hat{g} : \hat{X} \to \hat{X} \mid g \in G\} \le
\mathrm{Perm}(\hat{X})$. -/
def extendedGroup : Subgroup (Equiv.Perm P.CompletionDomain) :=
  P.extendGroupPermHom.range

/-- Explicit definition of `PerceptionPair.extendedGroup`. -/
theorem extendedGroup_def : P.extendedGroup = P.extendGroupPermHom.range := rfl

/-- $\hat{G}$ is a subgroup of
$\mathrm{Aut}_{\hat{\Phi}}(\hat{X})$. -/
theorem extendedGroup_le_signalAut : P.extendedGroup ≤ signalAut P.extendedSignals := by
  rintro _ ⟨g, rfl⟩
  exact P.extendGroupPerm_mem_signalAut g

/-- The extended perception pair $(\hat{\Phi}, \hat{G})$ on
$\hat{X}$. -/
def extendedPair : PerceptionPair P.CompletionDomain where
  signals := P.extendedSignals
  group := P.extendedGroup
  group_le_aut := P.extendedGroup_le_signalAut

/-- Canonical group homomorphism $k : G \to \hat{G}$ sending $g \in G$ to $\hat{g}$. -/
def toExtendedGroup : P.GroupSpace →* P.extendedPair.GroupSpace :=
  (autSubgroupMulEquiv P.extendedPair.signals P.extendedPair.group).symm.toMonoidHom.comp
    P.extendGroupPermHom.rangeRestrict

@[simp, grind =]
theorem groupPerm_toExtendedGroup (g : P.GroupSpace) :
    P.extendedPair.groupPerm (P.toExtendedGroup g) = P.extendGroupPerm g := rfl

/-- `P.toExtendedGroup` is surjective onto $\hat{G}$. -/
theorem toExtendedGroup_surjective : Function.Surjective P.toExtendedGroup :=
  (autSubgroupMulEquiv P.extendedPair.signals P.extendedPair.group).symm.surjective.comp
    P.extendGroupPermHom.rangeRestrict_surjective

/-- The correspondence $k : G \to \hat{G}$
(`P.toExtendedGroup`) preserves extended automorphism distances identically
(`Isometry P.toExtendedGroup`). -/
theorem isometry_toExtendedGroup : Isometry P.toExtendedGroup := fun g h ↦ by
  rw [Subtype.edist_eq, Subtype.edist_eq, edist_autSpace_eq, edist_autSpace_eq,
    autEDist_eq_uniformEDist, autEDist_eq_uniformEDist, uniformEDist_def, uniformEDist_def]
  have h1 : (⨆ xh : P.CompletionDomain,
      signalEDist P.extendedPair.signals
        (toPerm P.extendedPair.signals (P.toExtendedGroup g).1 xh)
        (toPerm P.extendedPair.signals (P.toExtendedGroup h).1 xh)) =
      edist (P.extendGroupUniformIsoHom g) (P.extendGroupUniformIsoHom h) := by
    change (⨆ xh : P.CompletionDomain,
      signalEDist P.extendedSignals (P.extendGroupPerm g xh) (P.extendGroupPerm h xh)) = _
    simp_rw [P.signalEDist_extendedSignals_eq_edist]
    rfl
  rw [h1, P.isometry_extendGroupUniformIsoHom g h, Subtype.edist_eq, edist_autSpace_eq,
    autEDist_eq_uniformEDist, uniformEDist_def]

/-- `P.toExtendedGroup` is injective. -/
theorem toExtendedGroup_injective : Function.Injective P.toExtendedGroup :=
  P.isometry_toExtendedGroup.injective

/-- Canonical group isomorphism $G \simeq^* \hat{G}$. -/
def extendedGroupMulEquiv : P.GroupSpace ≃* P.extendedPair.GroupSpace :=
  MulEquiv.ofBijective P.toExtendedGroup ⟨P.toExtendedGroup_injective, P.toExtendedGroup_surjective⟩

/-- Isometric equivalence $G \simeq_{\mathrm{iso}} \hat{G}$. -/
def extendedGroupIso : P.GroupSpace ≃ᵢ P.extendedPair.GroupSpace where
  toEquiv := P.extendedGroupMulEquiv.toEquiv
  isometry_toFun := P.isometry_toExtendedGroup

@[simp, grind =]
theorem extendedGroupIso_apply (g : P.GroupSpace) :
    P.extendedGroupIso g = P.toExtendedGroup g := rfl

@[simp, grind =]
theorem act_extendedPair_toExtendedSignals (φ : P.Signals) (g : P.GroupSpace) :
    P.extendedPair.act (P.toExtendedSignals φ) (P.toExtendedGroup g) =
      P.toExtendedSignals (P.act φ g) := by
  apply Subtype.ext
  exact P.compRight_extendSignal_extendGroupPerm φ g

/-- If $\Phi$ is totally bounded and
$G$ is complete, then $\hat{G}$ is compact. -/
theorem compactSpace_extendedGroup_of_completeSpace (hΦ : TotallyBounded P.signals)
    [CompleteSpace P.GroupSpace] :
    CompactSpace P.extendedPair.GroupSpace := by
  have hcompG : _root_.IsCompact (Set.univ : Set P.GroupSpace) :=
    (P.totallyBounded_groupSpace hΦ).isCompact_of_isClosed isClosed_univ
  have : CompactSpace P.GroupSpace := ⟨hcompG⟩
  exact P.extendedGroupIso.toHomeomorph.compactSpace

/-- Natural commutativity $k(g) \circ j = j \circ g$ for every
$g \in G$. -/
theorem toExtendedGroup_comm_toCompletionDomain (g : P.GroupSpace) :
    ⇑(P.extendedPair.groupPerm (P.toExtendedGroup g)) ∘ P.toCompletionDomain =
      P.toCompletionDomain ∘ ⇑(P.groupPerm g) := by
  ext x
  exact P.extendGroupPerm_toCompletionDomain g x

/-- $\hat{g}$ is the unique element of
$\mathrm{Aut}_{\hat{\Phi}}(\hat{X})$ satisfying $\bar{g} \circ j = j \circ g$ on $X$. -/
theorem eq_extendGroupPerm_of_mem_signalAut (g : P.GroupSpace)
    {g' : Equiv.Perm P.CompletionDomain} (hg' : g' ∈ signalAut P.extendedSignals)
    (heq : ∀ x : X, g' (P.toCompletionDomain x) = P.toCompletionDomain (P.groupPerm g x)) :
    g' = P.extendGroupPerm g := by
  ext xh
  have hiso : Isometry g' := fun a b ↦ by
    simpa only [P.signalEDist_extendedSignals_eq_edist] using
      signalEDist_comp_of_mem_signalAut hg' a b
  have hclosed : IsClosed {z : P.CompletionDomain | g' z = P.extendGroupPerm g z} :=
    isClosed_eq hiso.continuous (P.extendGroupUniformIsoHom g).continuous
  have hsub : Set.range P.toCompletionDomain ⊆
      {z : P.CompletionDomain | g' z = P.extendGroupPerm g z} := by
    rintro _ ⟨x, rfl⟩
    change g' (P.toCompletionDomain x) = P.extendGroupPerm g (P.toCompletionDomain x)
    rw [heq x, extendGroupPerm_toCompletionDomain]
  exact hclosed.closure_subset_iff.mpr hsub (P.denseRange_toCompletionDomain xh)

end InducedBijections

/-! ### 4. Subsubsection 4.2.2 ( — Closures and Compactification) -/

section PerceptionPairCompactification

variable {X : Type u} [Nonempty X] (P : PerceptionPair X) [IsSignalMetric P.signals]

/-- The closed signal space $\overline{\hat{\Phi}} := \overline{\mathrm{extendedSignals}} \subseteq
\ell^\infty(\hat{X}, \mathbb{R})$. -/
def closedExtendedSignals : Set ℓ^∞(P.CompletionDomain, ℝ) :=
  closure P.extendedSignals

/-- Explicit definition of `PerceptionPair.closedExtendedSignals`. -/
theorem closedExtendedSignals_def : P.closedExtendedSignals = closure P.extendedSignals := rfl

/-- Inclusion $\hat{\Phi} \subseteq \overline{\hat{\Phi}}$. -/
theorem extendedSignals_subset_closedExtendedSignals :
    P.extendedSignals ⊆ P.closedExtendedSignals := subset_closure

/-- `P.closedExtendedSignals` is closed in $\ell^\infty(\hat{X}, \mathbb{R})$. -/
theorem isClosed_closedExtendedSignals : IsClosed P.closedExtendedSignals := isClosed_closure

/-- Every signal $\bar{\varphi} \in \overline{\hat{\Phi}}$ is `1`-Lipschitz (hence continuous) on
$\hat{X}$. -/
theorem lipschitzWith_one_of_mem_closedExtendedSignals {ψ : ℓ^∞(P.CompletionDomain, ℝ)}
    (hψ : ψ ∈ P.closedExtendedSignals) :
    LipschitzWith 1 (fun xh : P.CompletionDomain ↦ ψ xh) := by
  refine LipschitzWith.of_dist_le_mul fun xh yh ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hev : ∀ z : P.CompletionDomain,
      Continuous (fun φ : ℓ^∞(P.CompletionDomain, ℝ) ↦ φ z) := fun z ↦
    LipschitzWith.continuous (K := 1) fun φ₁ φ₂ ↦ by
      rw [ENNReal.coe_one, one_mul, edist_signal_eq_iSup]
      exact le_iSup (fun w : P.CompletionDomain ↦ edist (φ₁ w) (φ₂ w)) z
  have hclosed : IsClosed {φ : ℓ^∞(P.CompletionDomain, ℝ) | dist (φ xh) (φ yh) ≤ dist xh yh} :=
    isClosed_le ((hev xh).dist (hev yh)) continuous_const
  have hsub : P.extendedSignals ⊆
      {φ : ℓ^∞(P.CompletionDomain, ℝ) | dist (φ xh) (φ yh) ≤ dist xh yh} := by
    rintro _ ⟨φ, rfl⟩
    change dist (P.extendSignal φ xh) (P.extendSignal φ yh) ≤ dist xh yh
    rw [Real.dist_eq]
    exact P.abs_extendSignal_sub_le φ xh yh
  exact hclosed.closure_subset_iff.mpr hsub hψ

/-- When $\Phi$ is totally bounded,
$\overline{\hat{\Phi}} \subseteq \ell^\infty(\hat{X}, \mathbb{R})$ is compact. -/
theorem isCompact_closedExtendedSignals (hΦ : TotallyBounded P.signals) :
    _root_.IsCompact P.closedExtendedSignals :=
  (P.totallyBounded_extendedSignals hΦ).closure.isCompact_of_isClosed isClosed_closure

/-- Compactness of the subtype `↥P.closedExtendedSignals` when $\Phi$ is totally bounded. -/
theorem compactSpace_closedExtendedSignals (hΦ : TotallyBounded P.signals) :
    CompactSpace ↥P.closedExtendedSignals :=
  isCompact_iff_compactSpace.mp (P.isCompact_closedExtendedSignals hΦ)

/-- On $\hat{X}$,
$\overline{D}_{\hat{X}} = D_{\hat{X}}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem signalEDist_closedExtendedSignals_eq_extendedSignals (xh yh : P.CompletionDomain) :
    signalEDist P.closedExtendedSignals xh yh = signalEDist P.extendedSignals xh yh := by
  refine le_antisymm ?_ (signalEDist_mono P.extendedSignals_subset_closedExtendedSignals xh yh)
  rw [P.signalEDist_extendedSignals_eq_edist]
  refine iSup₂_le fun ψ hψ ↦ ?_
  simpa only [ENNReal.coe_one, one_mul] using
    P.lipschitzWith_one_of_mem_closedExtendedSignals hψ xh yh

/-- `signalEDist P.closedExtendedSignals` equals `edist` on $\hat{X}$. -/
@[simp, grind =]
theorem signalEDist_closedExtendedSignals_eq_edist (xh yh : P.CompletionDomain) :
    signalEDist P.closedExtendedSignals xh yh = edist xh yh :=
  (P.signalEDist_closedExtendedSignals_eq_extendedSignals xh yh).trans
    (P.signalEDist_extendedSignals_eq_edist xh yh)

/-- On $\hat{X}$, $\overline{D}_{\hat{X}} = D_{\hat{X}}$. -/
theorem signalDist_closedExtendedSignals_eq_extendedSignals (xh yh : P.CompletionDomain) :
    signalDist P.closedExtendedSignals xh yh = signalDist P.extendedSignals xh yh := by
  rw [signalDist_def, signalDist_def, P.signalEDist_closedExtendedSignals_eq_extendedSignals]

/-- `signalDist P.closedExtendedSignals` equals `dist` on $\hat{X}$. -/
@[simp, grind =]
theorem signalDist_closedExtendedSignals_eq_dist (xh yh : P.CompletionDomain) :
    signalDist P.closedExtendedSignals xh yh = dist xh yh := by
  rw [P.signalDist_closedExtendedSignals_eq_extendedSignals, P.signalDist_extendedSignals_eq_dist]

/-- $\overline{\hat{\Phi}}$ endows $\hat{X}$ with a genuine
metric structure (`IsSignalMetric P.closedExtendedSignals`). -/
instance instIsSignalMetricClosedExtendedSignals : IsSignalMetric P.closedExtendedSignals where
  edist_ne_top xh yh := by
    rw [P.signalEDist_closedExtendedSignals_eq_edist]
    exact edist_ne_top xh yh
  eq_of_edist_eq_zero {xh yh} h := by
    rw [P.signalEDist_closedExtendedSignals_eq_edist] at h
    exact eq_of_edist_eq_zero h

/-- Canonical isometric identification $\hat{X} \simeq_{\mathrm{iso}}
\mathrm{SignalDomain}\,\overline{\hat{\Phi}}$. -/
def completionDomainIsoClosedExtendedDomain :
    P.CompletionDomain ≃ᵢ SignalDomain P.closedExtendedSignals where
  toEquiv := toSignalDomain P.closedExtendedSignals
  isometry_toFun xh yh := by
    change signalEDist P.closedExtendedSignals xh yh = edist xh yh
    exact P.signalEDist_closedExtendedSignals_eq_edist xh yh

@[simp, grind =]
theorem completionDomainIsoClosedExtendedDomain_apply (xh : P.CompletionDomain) :
    P.completionDomainIsoClosedExtendedDomain xh =
      toSignalDomain P.closedExtendedSignals xh := rfl

/-- Every $\check{g} \in
\mathrm{Aut}_{\hat{\Phi}}(\hat{X})$ is a $\overline{\hat{\Phi}}$-operation. -/
theorem isSignalOperation_closedExtendedSignals_of_mem_signalAut
    {g : Equiv.Perm P.CompletionDomain} (hg : g ∈ signalAut P.extendedSignals) :
    IsSignalOperation P.closedExtendedSignals g := by
  rw [isSignalOperation_iff]
  intro ψ hψ
  have hcont : Continuous (fun φ : ℓ^∞(P.CompletionDomain, ℝ) ↦ compRight φ g) :=
    (Isometry.of_dist_eq fun φ₁ φ₂ ↦ dist_compRight_equiv φ₁ φ₂ g).continuous
  have hmaps : MapsTo (fun φ ↦ compRight φ g) P.extendedSignals P.extendedSignals :=
    fun φ hφ ↦ hg.1 φ hφ
  exact hmaps.closure hcont hψ

/-- Inclusion $\mathrm{Aut}_{\hat{\Phi}}(\hat{X}) \le
\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$. -/
theorem signalAut_extendedSignals_le_closedExtendedSignals :
    signalAut P.extendedSignals ≤ signalAut P.closedExtendedSignals := fun _ hg ↦
  ⟨P.isSignalOperation_closedExtendedSignals_of_mem_signalAut hg,
    P.isSignalOperation_closedExtendedSignals_of_mem_signalAut (inv_mem hg)⟩

/-- Inclusion $\hat{G} \le \mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$. -/
theorem extendedGroup_le_signalAut_closedExtendedSignals :
    P.extendedGroup ≤ signalAut P.closedExtendedSignals :=
  P.extendedGroup_le_signalAut.trans P.signalAut_extendedSignals_le_closedExtendedSignals

/-- The intermediate perception pair
$(\overline{\hat{\Phi}}, \hat{G})$ on $\hat{X}$. -/
def semiCompactPair : PerceptionPair P.CompletionDomain where
  signals := P.closedExtendedSignals
  group := P.extendedGroup
  group_le_aut := P.extendedGroup_le_signalAut_closedExtendedSignals

/-- Canonical identity group isomorphism identifying `P.extendedPair.GroupSpace` with
`P.semiCompactPair.GroupSpace`. -/
def extendedToSemiCompactGroup :
    P.extendedPair.GroupSpace ≃* P.semiCompactPair.GroupSpace where
  toFun g := ⟨(toPerm P.closedExtendedSignals).symm (toPerm P.extendedSignals g.1), g.2⟩
  invFun g := ⟨(toPerm P.extendedSignals).symm (toPerm P.closedExtendedSignals g.1), g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem groupPerm_extendedToSemiCompactGroup (g : P.extendedPair.GroupSpace) :
    P.semiCompactPair.groupPerm (P.extendedToSemiCompactGroup g) =
      P.extendedPair.groupPerm g := rfl

/-- `P.extendedToSemiCompactGroup` preserves automorphism distances identically because
$\overline{D}_{\hat{X}} = D_{\hat{X}}$ makes `uniformEDist` identical on both spaces. -/
theorem isometry_extendedToSemiCompactGroup : Isometry P.extendedToSemiCompactGroup := fun f g ↦ by
  rw [Subtype.edist_eq, Subtype.edist_eq, edist_autSpace_eq, edist_autSpace_eq,
    autEDist_eq_uniformEDist, autEDist_eq_uniformEDist, uniformEDist_def, uniformEDist_def]
  change (⨆ xh : P.CompletionDomain,
    signalEDist P.closedExtendedSignals (toPerm P.extendedSignals f.1 xh)
      (toPerm P.extendedSignals g.1 xh)) =
    ⨆ xh : P.CompletionDomain,
      signalEDist P.extendedSignals (toPerm P.extendedSignals f.1 xh)
        (toPerm P.extendedSignals g.1 xh)
  simp_rw [P.signalEDist_closedExtendedSignals_eq_extendedSignals]

/-- Subgroup $\hat{G}$ viewed inside $\mathrm{Iso}(\hat{X})$. -/
def extendedGroupInUniformIso :
    Subgroup (UniformIsometryEquiv (SignalDomain P.closedExtendedSignals)
      (SignalDomain P.closedExtendedSignals)) :=
  P.semiCompactPair.groupToUniformIso.range

/-- Subgroup $\mathrm{Aut}_{\hat{\Phi}}(\hat{X})$ viewed inside $\mathrm{Iso}(\hat{X})$. -/
def extendedAutInUniformIso :
    Subgroup (UniformIsometryEquiv (SignalDomain P.closedExtendedSignals)
      (SignalDomain P.closedExtendedSignals)) :=
  ((autToUniformIso P.closedExtendedSignals).comp
    (Subgroup.inclusion (H := autSubgroup P.closedExtendedSignals (signalAut P.extendedSignals))
      (K := autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))
      fun _ hg ↦ P.signalAut_extendedSignals_le_closedExtendedSignals hg)).range

/-- Inclusion $\hat{G} \le \mathrm{Aut}_{\hat{\Phi}}(\hat{X})$ inside $\mathrm{Iso}(\hat{X})$. -/
theorem extendedGroupInUniformIso_le_extendedAutInUniformIso :
    P.extendedGroupInUniformIso ≤ P.extendedAutInUniformIso := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g.1, P.extendedGroup_le_signalAut g.2⟩, rfl⟩

/-- Inclusion $\mathrm{Aut}_{\hat{\Phi}}(\hat{X}) \le
\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$ inside $\mathrm{Iso}(\hat{X})$. -/
theorem extendedAutInUniformIso_le_range_closedExtendedSignals :
    P.extendedAutInUniformIso ≤ (autToUniformIso P.closedExtendedSignals).range := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g.1, P.signalAut_extendedSignals_le_closedExtendedSignals g.2⟩, rfl⟩

/-- Inclusion $\overline{\hat{G}} \le \overline{\mathrm{Aut}_{\hat{\Phi}}(\hat{X})}$ in
$\mathrm{Iso}(\hat{X})$. -/
theorem topologicalClosure_extendedGroup_le_extendedAut :
    P.extendedGroupInUniformIso.topologicalClosure ≤
      P.extendedAutInUniformIso.topologicalClosure :=
  Subgroup.topologicalClosure_mono P.extendedGroupInUniformIso_le_extendedAutInUniformIso

/-- Inclusion $\overline{\mathrm{Aut}_{\hat{\Phi}}(\hat{X})} \le
\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$ in $\mathrm{Iso}(\hat{X})$. -/
theorem topologicalClosure_extendedAut_le_range_closedExtendedSignals :
    P.extendedAutInUniformIso.topologicalClosure ≤
      (autToUniformIso P.closedExtendedSignals).range :=
  Subgroup.topologicalClosure_minimal _ P.extendedAutInUniformIso_le_range_closedExtendedSignals
    (isClosed_range_autToUniformIso P.isClosed_closedExtendedSignals)

/-- Inclusion $\overline{\hat{G}} \le \mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$ in
$\mathrm{Iso}(\hat{X})$. -/
theorem topologicalClosure_extendedGroup_le_range_closedExtendedSignals :
    P.extendedGroupInUniformIso.topologicalClosure ≤
      (autToUniformIso P.closedExtendedSignals).range :=
  P.topologicalClosure_extendedGroup_le_extendedAut.trans
    P.topologicalClosure_extendedAut_le_range_closedExtendedSignals

/-- The closed subgroup $\overline{\hat{G}} \le \mathrm{Perm}(\hat{X})$ obtained as the closure of
$\hat{G}$ in $\mathrm{Iso}(\hat{X})$ (equivalently in
$\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$). -/
def closedExtendedGroup : Subgroup (Equiv.Perm P.CompletionDomain) :=
  ((((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
    (autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))).topologicalClosure
    ).map (Subgroup.subtype _)).map (toPerm P.closedExtendedSignals).toMonoidHom

private lemma mem_closedExtendedGroup_iff {p : Equiv.Perm P.CompletionDomain} :
    p ∈ P.closedExtendedGroup ↔
      ∃ h : p ∈ signalAut P.closedExtendedSignals,
        (⟨(toPerm P.closedExtendedSignals).symm p, h⟩ :
          ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))) ∈
          ((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
            (autSubgroup P.closedExtendedSignals
              (signalAut P.closedExtendedSignals))).topologicalClosure := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b.2, hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨(toPerm P.closedExtendedSignals).symm p, ⟨⟨_, h⟩, hb, rfl⟩,
      toPerm_apply_symm_apply P.closedExtendedSignals p⟩

/-- Explicit characterization of `PerceptionPair.closedExtendedGroup`. -/
theorem closedExtendedGroup_def (p : Equiv.Perm P.CompletionDomain) :
    p ∈ P.closedExtendedGroup ↔
      ∃ h : p ∈ signalAut P.closedExtendedSignals,
        (⟨(toPerm P.closedExtendedSignals).symm p, h⟩ :
          ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))) ∈
          ((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
            (autSubgroup P.closedExtendedSignals
              (signalAut P.closedExtendedSignals))).topologicalClosure :=
  P.mem_closedExtendedGroup_iff

/-- Inclusion $\overline{\hat{G}} \le \mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$. -/
theorem closedExtendedGroup_le_signalAut :
    P.closedExtendedGroup ≤ signalAut P.closedExtendedSignals := fun _ hp ↦
  (P.mem_closedExtendedGroup_iff.mp hp).1

/-- Inclusion $\hat{G} \le \overline{\hat{G}}$. -/
theorem extendedGroup_le_closedExtendedGroup :
    P.extendedGroup ≤ P.closedExtendedGroup := fun _ hp ↦
  P.mem_closedExtendedGroup_iff.mpr
    ⟨P.extendedGroup_le_signalAut_closedExtendedSignals hp, Subgroup.le_topologicalClosure _ hp⟩

/-- Inside $\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$,
`autSubgroup P.closedExtendedSignals P.closedExtendedGroup` coincides with the topological closure
of `autSubgroup P.closedExtendedSignals P.extendedGroup`. -/
theorem autSubgroup_closedExtendedGroup_eq_topologicalClosure :
    (autSubgroup P.closedExtendedSignals P.closedExtendedGroup).subgroupOf
      (autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)) =
      ((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
        (autSubgroup P.closedExtendedSignals
          (signalAut P.closedExtendedSignals))).topologicalClosure := by
  ext g
  rw [Subgroup.mem_subgroupOf, mem_autSubgroup_iff, P.mem_closedExtendedGroup_iff]
  exact ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨g.2, hb⟩⟩

/-- Mapping $\overline{\hat{G}}$ into $\mathrm{Iso}(\hat{X})$ yields
precisely the topological closure of $\hat{G}$ in $\mathrm{Iso}(\hat{X})$. -/
theorem map_closedExtendedGroup_eq_topologicalClosure :
    ((autSubgroup P.closedExtendedSignals P.closedExtendedGroup).subgroupOf
      (autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))).map
        (autToUniformIso P.closedExtendedSignals) =
      P.extendedGroupInUniformIso.topologicalClosure := by
  let H₀ := (autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
    (autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))
  let φ := autToUniformIso P.closedExtendedSignals
  rw [P.autSubgroup_closedExtendedGroup_eq_topologicalClosure]
  have hiso : Isometry φ := isometry_autToUniformIso P.closedExtendedSignals
  have hcl_emb : Topology.IsClosedEmbedding φ :=
    ⟨hiso.isEmbedding, isClosed_range_autToUniformIso P.isClosed_closedExtendedSignals⟩
  have hclosed_img : IsClosed (φ '' (H₀.topologicalClosure : Set _)) :=
    hcl_emb.isClosedMap _ H₀.isClosed_topologicalClosure
  have hmap_H₀ : H₀.map φ = P.extendedGroupInUniformIso := by
    ext u
    simp only [Subgroup.mem_map, H₀, Subgroup.mem_subgroupOf, mem_autSubgroup_iff,
      extendedGroupInUniformIso]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, P.extendedGroup_le_signalAut_closedExtendedSignals g.2⟩, g.2, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.topologicalClosure_minimal H₀ ?_
      (P.extendedGroupInUniformIso.isClosed_topologicalClosure.preimage hiso.continuous)
    rw [← Subgroup.map_le_iff_le_comap, hmap_H₀]
    exact P.extendedGroupInUniformIso.le_topologicalClosure
  · refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [← hmap_H₀]
      exact Subgroup.map_mono H₀.le_topologicalClosure
    · simpa only [Subgroup.coe_map] using hclosed_img

/-- The compactified perception pair $(\overline{\hat{\Phi}}, \overline{\hat{G}})$ on $\hat{X}$. -/
def compactification : PerceptionPair P.CompletionDomain where
  signals := P.closedExtendedSignals
  group := P.closedExtendedGroup
  group_le_aut := P.closedExtendedGroup_le_signalAut

/-- Underlying signal set of `P.compactification`. -/
theorem compactification_signals_eq : P.compactification.signals = P.closedExtendedSignals := rfl

/-- Underlying transformation group of `P.compactification`. -/
theorem compactification_group_eq : P.compactification.group = P.closedExtendedGroup := rfl

/-- Signal-metric instance on `P.compactification.signals`. -/
instance instIsSignalMetricCompactificationSignals : IsSignalMetric P.compactification.signals :=
  P.instIsSignalMetricClosedExtendedSignals

/-- Inclusion homomorphism $\hat{G} \hookrightarrow \overline{\hat{G}}$
(`P.semiCompactPair.GroupSpace →* P.compactification.GroupSpace`). -/
def semiCompactToCompactificationGroup :
    P.semiCompactPair.GroupSpace →* P.compactification.GroupSpace :=
  Subgroup.inclusion (H := autSubgroup P.closedExtendedSignals P.extendedGroup)
    (K := autSubgroup P.closedExtendedSignals P.closedExtendedGroup)
    fun _ hg ↦ P.extendedGroup_le_closedExtendedGroup hg

/-- `P.semiCompactToCompactificationGroup` is an isometry. -/
theorem isometry_semiCompactToCompactificationGroup :
    Isometry P.semiCompactToCompactificationGroup := fun _ _ ↦ rfl

/-- `P.semiCompactToCompactificationGroup` has dense range in $\overline{\hat{G}}$. -/
theorem denseRange_semiCompactToCompactificationGroup :
    DenseRange P.semiCompactToCompactificationGroup := by
  rintro ⟨g, hg⟩
  have hg' : toPerm P.closedExtendedSignals g ∈ P.closedExtendedGroup := hg
  obtain ⟨h_aut, h_cl⟩ := P.mem_closedExtendedGroup_iff.mp hg'
  have h_cl_set : (⟨(toPerm P.closedExtendedSignals).symm (toPerm P.closedExtendedSignals g),
      h_aut⟩ : ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals))) ∈
      closure (((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
        (autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)) :
          Set ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)))) := by
    rwa [← Subgroup.topologicalClosure_coe]
  rw [mem_closure_iff] at h_cl_set ⊢
  rintro U hU hgU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  let V' : Set ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)) :=
    Subtype.val ⁻¹' V
  obtain ⟨b, hbV', hbH⟩ := h_cl_set V' (hV.preimage continuous_subtype_val) hgU
  have hb_ext : toPerm P.closedExtendedSignals b.1 ∈ P.extendedGroup := hbH
  exact ⟨⟨b.1, P.extendedGroup_le_closedExtendedGroup hb_ext⟩, hbV', ⟨⟨b.1, hb_ext⟩, rfl⟩⟩

/-- When $\Phi$ is totally bounded,
$\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$ (`P.compactification.AutGroup`) is compact. -/
theorem compactSpace_compactification_autGroup (hΦ : TotallyBounded P.signals) :
    CompactSpace P.compactification.AutGroup := by
  have : CompactSpace P.CompletionDomain := P.compactSpace_completionDomain hΦ
  have : CompactSpace (SignalDomain P.closedExtendedSignals) :=
    P.completionDomainIsoClosedExtendedDomain.toHomeomorph.compactSpace
  exact @compactSpace_autGroup_of_isCompact P.CompletionDomain P.closedExtendedSignals
    P.instIsSignalMetricClosedExtendedSignals ‹_› (P.isCompact_closedExtendedSignals hΦ)

/-- When $\Phi$ is totally bounded,
$\overline{\hat{G}}$ (`P.compactification.GroupSpace`) is compact. -/
theorem compactSpace_compactification_groupSpace (hΦ : TotallyBounded P.signals) :
    CompactSpace P.compactification.GroupSpace := by
  have : CompactSpace ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)) :=
    P.compactSpace_compactification_autGroup hΦ
  let emb : P.compactification.GroupSpace →
      ↥(autSubgroup P.closedExtendedSignals (signalAut P.closedExtendedSignals)) :=
    fun g ↦ ⟨g.1, P.closedExtendedGroup_le_signalAut g.2⟩
  have hiso : Isometry emb := fun _ _ ↦ rfl
  have hrange : Set.range emb =
      (((autSubgroup P.closedExtendedSignals P.extendedGroup).subgroupOf
        (autSubgroup P.closedExtendedSignals
          (signalAut P.closedExtendedSignals))).topologicalClosure : Set _) := by
    ext g
    simp only [Set.mem_range, emb, SetLike.mem_coe,
      ← P.autSubgroup_closedExtendedGroup_eq_topologicalClosure, Subgroup.mem_subgroupOf,
      mem_autSubgroup_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hg ↦ ⟨⟨g.1, hg⟩, rfl⟩⟩
  have hclosed : IsClosed (Set.range emb) := by
    rw [hrange]
    exact Subgroup.isClosed_topologicalClosure _
  exact ⟨hiso.isEmbedding.isCompact_iff.mpr (by rw [image_univ]; exact hclosed.isCompact)⟩

/-- Both $\hat{G}$ and $\overline{\hat{G}}$ are
topological subgroups of $\mathrm{Aut}_{\overline{\hat{\Phi}}}(\hat{X})$, which is compact whenever
$\Phi$ is totally bounded. -/
theorem isTopologicalGroup_semiCompact_and_compactification (hΦ : TotallyBounded P.signals) :
    IsTopologicalGroup P.semiCompactPair.GroupSpace ∧
      IsTopologicalGroup P.compactification.GroupSpace ∧
      CompactSpace P.compactification.AutGroup :=
  ⟨inferInstance, inferInstance, P.compactSpace_compactification_autGroup hΦ⟩

/-- Given any perception pair $(\Phi, G)$ whose signal set $\Phi$
is totally bounded and endows $X$ with a metric structure, the perception pair
$(\overline{\hat{\Phi}}, \overline{\hat{G}})$ (`P.compactification`) is compact. -/
theorem isCompact_compactification (hΦ : TotallyBounded P.signals) :
    P.compactification.IsCompact := by
  have : CompactSpace P.CompletionDomain := P.compactSpace_completionDomain hΦ
  exact ⟨P.compactSpace_closedExtendedSignals hΦ,
    P.compactSpace_compactification_groupSpace hΦ,
    P.completionDomainIsoClosedExtendedDomain.toHomeomorph.compactSpace⟩

end PerceptionPairCompactification

/-! ### 5. Definition 5 and Theorem 32 -/

section CompactificationDefinition

variable {X : Type u} [Nonempty X]

/-- Bundled compatible dense isometric
embedding $(j^*, i^*, k^*)$ of a perception pair $P = (\Phi, G)$ into $P^* = (\Phi^*, G^*)$. -/
structure DenseIsometricEmbedding (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) where
  /-- Isometric dense embedding $j^* : X \to X^*$ on signal domains. -/
  j : P.Domain → P_star.Domain
  /-- Isometric dense embedding $i^* : \Phi \to \Phi^*$ on signal spaces. -/
  i : P.Signals → P_star.Signals
  /-- Isometric dense embedding $k^* : G \to G^*$ on equivariance groups. -/
  k : P.GroupSpace → P_star.GroupSpace
  /-- Distance preservation of $j^*$. -/
  isometry_j : Isometry j
  /-- Distance preservation of $i^*$. -/
  isometry_i : Isometry i
  /-- Distance preservation of $k^*$. -/
  isometry_k : Isometry k
  /-- Density of $j^*(X)$ in $X^*$. -/
  denseRange_j : DenseRange j
  /-- Density of $i^*(\Phi)$ in $\Phi^*$. -/
  denseRange_i : DenseRange i
  /-- Density of $k^*(G)$ in $G^*$. -/
  denseRange_k : DenseRange k
  /-- Signal commutativity $i^*(\varphi) \circ j^* = \varphi$ for every $\varphi \in \Phi$. -/
  comm_signal : ∀ (φ : P.Signals) (x : X),
    (i φ).1 ((toSignalDomain P_star.signals).symm (j (toSignalDomain P.signals x))) = φ.1 x
  /-- Group commutativity $k^*(g) \circ j^* = j^* \circ g$ on `P.Domain` for every $g \in G$. -/
  comm_group : ∀ (g : P.GroupSpace) (x : P.Domain),
    P_star.groupToUniformIso (k g) (j x) = j (P.groupToUniformIso g x)

/-- Pointwise `groupPerm` form of `DenseIsometricEmbedding.comm_group` at $x \in X$. -/
theorem DenseIsometricEmbedding.comm_groupPerm {P : PerceptionPair X} {X_star : Type v}
    [Nonempty X_star] {P_star : PerceptionPair X_star}
    (E : P.DenseIsometricEmbedding P_star) (g : P.GroupSpace) (x : X) :
    P_star.groupPerm (E.k g) ((toSignalDomain P_star.signals).symm
      (E.j (toSignalDomain P.signals x))) =
      (toSignalDomain P_star.signals).symm (E.j (toSignalDomain P.signals (P.groupPerm g x))) :=
  congrArg (toSignalDomain P_star.signals).symm (E.comm_group g (toSignalDomain P.signals x))

/-- Unbundled predicate stating that $(j, i, k)$
form a compatible dense isometric embedding of $P$ into $P^*$. -/
def IsDenseIsometricEmbeddingMaps (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star)
    (j : P.Domain → P_star.Domain) (i : P.Signals → P_star.Signals)
    (k : P.GroupSpace → P_star.GroupSpace) : Prop :=
  Isometry j ∧ DenseRange j ∧
    Isometry i ∧ DenseRange i ∧
    Isometry k ∧ DenseRange k ∧
    (∀ (φ : P.Signals) (x : X),
      (i φ).1 ((toSignalDomain P_star.signals).symm (j (toSignalDomain P.signals x))) = φ.1 x) ∧
    (∀ (g : P.GroupSpace) (x : P.Domain),
      P_star.groupToUniformIso (k g) (j x) = j (P.groupToUniformIso g x))

/-- Explicit definition of `PerceptionPair.IsDenseIsometricEmbeddingMaps`. -/
theorem isDenseIsometricEmbeddingMaps_def (P : PerceptionPair X) {X_star : Type v}
    [Nonempty X_star] (P_star : PerceptionPair X_star)
    (j : P.Domain → P_star.Domain) (i : P.Signals → P_star.Signals)
    (k : P.GroupSpace → P_star.GroupSpace) :
    P.IsDenseIsometricEmbeddingMaps P_star j i k =
      (Isometry j ∧ DenseRange j ∧
        Isometry i ∧ DenseRange i ∧
        Isometry k ∧ DenseRange k ∧
        (∀ (φ : P.Signals) (x : X),
          (i φ).1 ((toSignalDomain P_star.signals).symm (j (toSignalDomain P.signals x))) =
            φ.1 x) ∧
        (∀ (g : P.GroupSpace) (x : P.Domain),
          P_star.groupToUniformIso (k g) (j x) = j (P.groupToUniformIso g x))) := rfl

/-- A perception pair $P = (\Phi, G)$ is
isometrically embedded into $P^* = (\Phi^*, G^*)$ if there exists a compatible dense isometric
embedding `P.DenseIsometricEmbedding P_star`. -/
def IsIsometricallyEmbedded (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) : Prop :=
  Nonempty (P.DenseIsometricEmbedding P_star)

/-- Explicit definition of `PerceptionPair.IsIsometricallyEmbedded`. -/
theorem isIsometricallyEmbedded_def (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) :
    P.IsIsometricallyEmbedded P_star = Nonempty (P.DenseIsometricEmbedding P_star) := rfl

@[simp, grind =]
theorem isIsometricallyEmbedded_iff (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) :
    P.IsIsometricallyEmbedded P_star ↔ Nonempty (P.DenseIsometricEmbedding P_star) := Iff.rfl

/-- Equivalence between `P.IsIsometricallyEmbedded P_star` and existence of maps satisfying
`P.IsDenseIsometricEmbeddingMaps P_star`. -/
theorem isIsometricallyEmbedded_iff_exists_maps (P : PerceptionPair X) {X_star : Type v}
    [Nonempty X_star] (P_star : PerceptionPair X_star) :
    P.IsIsometricallyEmbedded P_star ↔
      ∃ (j : P.Domain → P_star.Domain) (i : P.Signals → P_star.Signals)
        (k : P.GroupSpace → P_star.GroupSpace),
        P.IsDenseIsometricEmbeddingMaps P_star j i k :=
  ⟨fun ⟨E⟩ ↦ ⟨E.j, E.i, E.k, E.isometry_j, E.denseRange_j, E.isometry_i, E.denseRange_i,
      E.isometry_k, E.denseRange_k, E.comm_signal, E.comm_group⟩,
    fun ⟨j, i, k, hj, hdj, hi, hdi, hk, hdk, hcs, hcg⟩ ↦
      ⟨⟨j, i, k, hj, hi, hk, hdj, hdi, hdk, hcs, hcg⟩⟩⟩

/-- $P^* = (\Phi^*, G^*)$ is a compactification
of $P = (\Phi, G)$ if $P$ is isometrically embedded into $P^*$ and $P^*$ is compact. -/
def IsCompactification (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) : Prop :=
  P.IsIsometricallyEmbedded P_star ∧ P_star.IsCompact

/-- Explicit definition of `PerceptionPair.IsCompactification`. -/
theorem isCompactification_def (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) :
    P.IsCompactification P_star = (P.IsIsometricallyEmbedded P_star ∧ P_star.IsCompact) := rfl

@[simp, grind =]
theorem isCompactification_iff (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) :
    P.IsCompactification P_star ↔ P.IsIsometricallyEmbedded P_star ∧ P_star.IsCompact := Iff.rfl

/-- Bundled compactification embedding extending `DenseIsometricEmbedding P P_star` with
compactness of the target perception pair `P_star`. -/
structure CompactificationEmbedding (P : PerceptionPair X) {X_star : Type v} [Nonempty X_star]
    (P_star : PerceptionPair X_star) extends P.DenseIsometricEmbedding P_star where
  /-- Compactness of `P_star.Signals`. -/
  compact_signals : CompactSpace P_star.Signals
  /-- Compactness of `P_star.GroupSpace`. -/
  compact_group : CompactSpace P_star.GroupSpace
  /-- Compactness of `P_star.Domain`. -/
  compact_domain : CompactSpace P_star.Domain

/-- Every `CompactificationEmbedding P P_star` witnesses `P_star.IsCompact`. -/
theorem CompactificationEmbedding.isCompact_target {P : PerceptionPair X} {X_star : Type v}
    [Nonempty X_star] {P_star : PerceptionPair X_star} (C : P.CompactificationEmbedding P_star) :
    P_star.IsCompact :=
  ⟨C.compact_signals, C.compact_group, C.compact_domain⟩

/-- Every `CompactificationEmbedding P P_star` witnesses `P.IsCompactification P_star`. -/
theorem CompactificationEmbedding.isCompactification {P : PerceptionPair X} {X_star : Type v}
    [Nonempty X_star] {P_star : PerceptionPair X_star} (C : P.CompactificationEmbedding P_star) :
    P.IsCompactification P_star :=
  ⟨⟨C.toDenseIsometricEmbedding⟩, C.isCompact_target⟩

section CanonicalCompactificationMaps

variable (P : PerceptionPair X) [IsSignalMetric P.signals]

/-- Canonical domain embedding $j_1 : P.\mathrm{Domain} \to P.\mathrm{compactification.Domain}$. -/
def toCompactificationDomain (x : P.Domain) : P.compactification.Domain :=
  P.completionDomainIsoClosedExtendedDomain (P.domainToCompletion x)

/-- Explicit definition of `PerceptionPair.toCompactificationDomain`. -/
theorem toCompactificationDomain_def (x : P.Domain) :
    P.toCompactificationDomain x =
      toSignalDomain P.closedExtendedSignals (P.domainToCompletion x) := rfl

@[simp, grind =]
theorem symm_toCompactificationDomain_toSignalDomain (x : X) :
    (toSignalDomain P.compactification.signals).symm
      (P.toCompactificationDomain (toSignalDomain P.signals x)) = P.toCompletionDomain x := rfl

/-- `P.toCompactificationDomain` is an isometry. -/
theorem isometry_toCompactificationDomain : Isometry P.toCompactificationDomain := fun x₁ x₂ ↦ by
  change edist (P.completionDomainIsoClosedExtendedDomain (P.domainToCompletion x₁))
      (P.completionDomainIsoClosedExtendedDomain (P.domainToCompletion x₂)) = edist x₁ x₂
  rw [P.completionDomainIsoClosedExtendedDomain.edist_eq, P.isometry_domainToCompletion.edist_eq]

/-- `P.toCompactificationDomain` has dense range in `P.compactification.Domain`. -/
theorem denseRange_toCompactificationDomain : DenseRange P.toCompactificationDomain :=
  P.completionDomainIsoClosedExtendedDomain.surjective.denseRange.comp
    P.denseRange_domainToCompletion P.completionDomainIsoClosedExtendedDomain.continuous

/-- Canonical signal embedding $i_1 : P.\mathrm{Signals} \to P.\mathrm{compactification.Signals}$.
-/
def toCompactificationSignals (φ : P.Signals) : P.compactification.Signals :=
  ⟨P.extendSignal φ, P.extendedSignals_subset_closedExtendedSignals ⟨φ, rfl⟩⟩

@[simp, grind =]
theorem coe_toCompactificationSignals (φ : P.Signals) :
    (P.toCompactificationSignals φ : ℓ^∞(P.CompletionDomain, ℝ)) = P.extendSignal φ := rfl

/-- `P.toCompactificationSignals` is an isometry. -/
theorem isometry_toCompactificationSignals : Isometry P.toCompactificationSignals :=
  P.isometry_extendSignal

/-- `P.toCompactificationSignals` has dense range in `P.compactification.Signals`
($\overline{\hat{\Phi}}$). -/
theorem denseRange_toCompactificationSignals : DenseRange P.toCompactificationSignals := by
  intro ⟨ψ, hψ⟩
  rw [mem_closure_iff]
  rintro U hU hψU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  obtain ⟨_, hV', ⟨φ, rfl⟩⟩ := mem_closure_iff.mp hψ V hV hψU
  exact ⟨P.toCompactificationSignals φ, hV', ⟨φ, rfl⟩⟩

/-- Canonical group homomorphism $k_1 : P.\mathrm{GroupSpace} \to^*
P.\mathrm{compactification.GroupSpace}$. -/
def toCompactificationGroup : P.GroupSpace →* P.compactification.GroupSpace :=
  P.semiCompactToCompactificationGroup.comp
    (P.extendedToSemiCompactGroup.toMonoidHom.comp P.toExtendedGroup)

/-- Explicit definition of `PerceptionPair.toCompactificationGroup`. -/
theorem toCompactificationGroup_def :
    P.toCompactificationGroup =
      P.semiCompactToCompactificationGroup.comp
        (P.extendedToSemiCompactGroup.toMonoidHom.comp P.toExtendedGroup) := rfl

@[simp, grind =]
theorem groupPerm_toCompactificationGroup (g : P.GroupSpace) :
    P.compactification.groupPerm (P.toCompactificationGroup g) = P.extendGroupPerm g := rfl

/-- `P.toCompactificationGroup` is an isometry. -/
theorem isometry_toCompactificationGroup : Isometry P.toCompactificationGroup :=
  P.isometry_semiCompactToCompactificationGroup.comp
    (P.isometry_extendedToSemiCompactGroup.comp P.isometry_toExtendedGroup)

/-- `P.toCompactificationGroup` has dense range in `P.compactification.GroupSpace`
($\overline{\hat{G}}$). -/
theorem denseRange_toCompactificationGroup : DenseRange P.toCompactificationGroup := by
  have hsurj : Function.Surjective
      (P.extendedToSemiCompactGroup.toMonoidHom.comp P.toExtendedGroup) :=
    P.extendedToSemiCompactGroup.surjective.comp P.toExtendedGroup_surjective
  exact P.denseRange_semiCompactToCompactificationGroup.comp hsurj.denseRange
    P.isometry_semiCompactToCompactificationGroup.continuous

/-- Signal compatibility $i_1(\varphi) \circ j_1 = \varphi$ for `P.compactification`. -/
theorem toCompactificationSignals_comm (φ : P.Signals) (x : X) :
    (P.toCompactificationSignals φ).1
      ((toSignalDomain P.compactification.signals).symm
        (P.toCompactificationDomain (toSignalDomain P.signals x))) = φ.1 x :=
  P.extendSignal_toCompletionDomain φ x

/-- Group compatibility $k_1(g) \circ j_1 = j_1 \circ g$ on `P.Domain` for `P.compactification`. -/
theorem toCompactificationGroup_comm (g : P.GroupSpace) (x : P.Domain) :
    P.compactification.groupToUniformIso (P.toCompactificationGroup g)
      (P.toCompactificationDomain x) =
      P.toCompactificationDomain (P.groupToUniformIso g x) := by
  change toSignalDomain P.closedExtendedSignals
      (P.extendGroupPerm g (P.domainToCompletion x)) =
    toSignalDomain P.closedExtendedSignals (P.domainToCompletion (P.groupToUniformIso g x))
  rw [extendGroupPerm_domainToCompletion]

/-- Equivariance compatibility $i_1(\varphi \circ g) = i_1(\varphi) \circ k_1(g)$ for
`P.compactification`. -/
@[simp, grind =]
theorem toCompactificationSignals_act (φ : P.Signals) (g : P.GroupSpace) :
    P.toCompactificationSignals (P.act φ g) =
      P.compactification.act (P.toCompactificationSignals φ) (P.toCompactificationGroup g) := by
  apply Subtype.ext
  exact (P.compRight_extendSignal_extendGroupPerm φ g).symm

/-- Canonical bundled `DenseIsometricEmbedding` of $P$ into `P.compactification`. -/
def denseIsometricEmbeddingCompactification : P.DenseIsometricEmbedding P.compactification where
  j := P.toCompactificationDomain
  i := P.toCompactificationSignals
  k := P.toCompactificationGroup
  isometry_j := P.isometry_toCompactificationDomain
  isometry_i := P.isometry_toCompactificationSignals
  isometry_k := P.isometry_toCompactificationGroup
  denseRange_j := P.denseRange_toCompactificationDomain
  denseRange_i := P.denseRange_toCompactificationSignals
  denseRange_k := P.denseRange_toCompactificationGroup
  comm_signal := P.toCompactificationSignals_comm
  comm_group := P.toCompactificationGroup_comm

/-- Verification that `(P.toCompactificationDomain, P.toCompactificationSignals,
P.toCompactificationGroup)` satisfy `IsDenseIsometricEmbeddingMaps`. -/
theorem isDenseIsometricEmbeddingMaps_compactification :
    P.IsDenseIsometricEmbeddingMaps P.compactification
      P.toCompactificationDomain P.toCompactificationSignals P.toCompactificationGroup :=
  ⟨P.isometry_toCompactificationDomain, P.denseRange_toCompactificationDomain,
    P.isometry_toCompactificationSignals, P.denseRange_toCompactificationSignals,
    P.isometry_toCompactificationGroup, P.denseRange_toCompactificationGroup,
    P.toCompactificationSignals_comm, P.toCompactificationGroup_comm⟩

/-- Every perception pair $P$ with `[IsSignalMetric P.signals]` is isometrically embedded into
`P.compactification`. -/
theorem isIsometricallyEmbedded_compactification :
    P.IsIsometricallyEmbedded P.compactification :=
  ⟨P.denseIsometricEmbeddingCompactification⟩

/-- Canonical bundled `CompactificationEmbedding` for `P.compactification` when `P.signals` is
totally bounded. -/
def compactificationEmbedding (hΦ : TotallyBounded P.signals) :
    P.CompactificationEmbedding P.compactification :=
  have : CompactSpace P.CompletionDomain := P.compactSpace_completionDomain hΦ
  { P.denseIsometricEmbeddingCompactification with
    compact_signals := P.compactSpace_closedExtendedSignals hΦ
    compact_group := P.compactSpace_compactification_groupSpace hΦ
    compact_domain := P.completionDomainIsoClosedExtendedDomain.toHomeomorph.compactSpace }

/-- When `P.signals` is totally bounded and `[IsSignalMetric P.signals]`, `P.compactification`
($\overline{\hat{\Phi}}, \overline{\hat{G}}$) is a compactification of $P$. -/
theorem isCompactification_compactification (hΦ : TotallyBounded P.signals) :
    P.IsCompactification P.compactification :=
  (P.compactificationEmbedding hΦ).isCompactification

/-- Every perception pair $(\Phi, G)$ with totally bounded $\Phi$ endowing $X$ with a metric
structure admits a compactification $(\Phi^*, G^*)$. -/
theorem exists_compactification (hΦ : TotallyBounded P.signals) :
    ∃ (X_star : Type u) (_ : Nonempty X_star) (P_star : PerceptionPair X_star),
      P.IsCompactification P_star :=
  ⟨P.CompletionDomain, inferInstance, P.compactification,
    P.isCompactification_compactification hΦ⟩

end CanonicalCompactificationMaps

end CompactificationDefinition

end PerceptionPair

end

end Papers.arxiv_2210_04043

