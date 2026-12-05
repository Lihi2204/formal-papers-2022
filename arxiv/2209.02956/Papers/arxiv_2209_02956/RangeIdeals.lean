module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   D. Ruiz-Casternado, "On composition ideals and dual ideals of bounded holomorphic mappings",
   arXiv:2209.02956, https://arxiv.org/abs/2209.02956. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachIdeal.Asplund
public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.MujicaLinearization
public import PaperLib.Analysis.BanachIdeal.Rosenthal
public import PaperLib.Analysis.BanachIdeal.RosenthalIdeal
public import PaperLib.Analysis.BanachIdeal.WeakCompactHull
public import Papers.arxiv_2209_02956.BoundedHolomorphicIdeal

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local and Global Range-Type Composition Ideals of Bounded Holomorphic Mappings

Formalizes Remark 2.2, Section 3.1, and Section 3.2 of M. G. Cabrera-Padilla, A. Jiménez-Vargas,
and D. Ruiz-Casternado, *On composition ideals and dual ideals of bounded holomorphic mappings*
(`arXiv:2209.02956`):

## Main declarations

* `Papers.arxiv_2209_02956.IsLocallyCompactHolomorphic`,
  `Papers.arxiv_2209_02956.isLocallyCompactHolomorphic_iff_totallyBounded`,
  `Papers.arxiv_2209_02956.IsLocallyWeaklyCompactHolomorphic`,
  `Papers.arxiv_2209_02956.IsLocallyRosenthalHolomorphic`,
  `Papers.arxiv_2209_02956.IsLocallyAsplundHolomorphic`,
  `Papers.arxiv_2209_02956.locallyCompactHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.locallyWeaklyCompactHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.locallyRosenthalHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.locallyAsplundHolomorphicIdeal`, and their bounded counterparts
  (`Proposition 3.1`, ).
* `Papers.arxiv_2209_02956.finiteRankBoundedHolomorphicIdeal_le`: every bounded-holomorphic
  ideal contains $\mathcal{H}^\infty_{\mathcal{F}}$ (`Remark 2.2`).
* `Papers.arxiv_2209_02956.finiteRankBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.approximableBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.compactBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.separableBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.weaklyCompactBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.rosenthalBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.asplundBoundedHolomorphicIdeal`: global bounded-type range ideals,
  inclusions, closedness (and non-closedness of $\mathcal{H}^\infty_{\mathcal{F}}$), injectivity,
  and surjectivity (`Proposition 3.2`, ).
* Composition representations $\mathcal{H}^\infty_{\mathcal{I}} = \mathcal{I} \circ
  \mathcal{H}^\infty$ and isometric norm equalities $\|f\|_\infty = \|f\|_{\mathcal{I} \circ
  \mathcal{H}^\infty}$ (`Proposition 3.3`, ), including
  `Papers.arxiv_2209_02956.compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm` and
  `Papers.arxiv_2209_02956.rangeBoundedHolomorphicIdeals_compNorm_eq_norm`.

## Source correspondence

* `main.tex` (`arXiv:2209.02956`, Remark 2.2, Sections 3.1–3.2):
  * Remark 2.2 — `finiteRankBoundedHolomorphicIdeal_le`.
  *  — `IsLocallyCompactHolomorphic`, `isLocallyCompactHolomorphic_iff_totallyBounded`,
    `locallyCompactHolomorphicIdeal`, `locallyWeaklyCompactHolomorphicIdeal`,
    `locallyRosenthalHolomorphicIdeal`, `locallyAsplundHolomorphicIdeal`, and bounded analogs.
  *  — `finiteRankBoundedHolomorphicIdeal` through
    `asplundBoundedHolomorphicIdeal`, inclusions, closedness,
    `not_finiteRankBoundedHolomorphicIdeal_isClosed`, injectivity, and surjectivity.
  *  — `finiteRankBoundedHolomorphicIdeal_eq_comp` through
    `asplundBoundedHolomorphicIdeal_eq_comp`, `compBoundedHolomorphicNorm_opNormIdeal_eq_norm`,
    `compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm`, and
    `rangeBoundedHolomorphicIdeals_compNorm_eq_norm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Metric NormedSpace Set TopologicalSpace
open TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal NNReal Pointwise Topology

universe u

namespace Papers.arxiv_2209_02956

/-! ### Section 3.1: Holomorphic Mappings with Local Range of Bounded Type -/

section LocalRange

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A mapping `f : E → F` is **locally compact holomorphic** on `U` (`f ∈ H_k(U, F)`) if it is
holomorphic on `U` and every `x ∈ U` has a neighborhood `W ⊆ U` with `f '' W` relatively compact
in `F`. -/
def IsLocallyCompactHolomorphic (U : Opens E) (f : E → F) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsCompact (closure (f '' W))

/-- In a complete space `F`, local relative compactness of `f '' W` is equivalent to local total
boundedness. -/
theorem isLocallyCompactHolomorphic_iff_totallyBounded [CompleteSpace F]
    {U : Opens E} {f : E → F} :
    IsLocallyCompactHolomorphic U f ↔
      DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧ TotallyBounded (f '' W) := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hc⟩ := h x hx
    exact ⟨W, hW, hWU, hc.totallyBounded.subset subset_closure⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, htb⟩ := h x hx
    exact ⟨W, hW, hWU, htb.closure.isCompact_of_isClosed isClosed_closure⟩

/-- A mapping `f : E → F` is **locally weakly compact holomorphic** on `U` (`f ∈ H_w(U, F)`)
if it is holomorphic on `U` and every `x ∈ U` has a neighborhood `W ⊆ U` with `f '' W`
relatively weakly compact. -/
def IsLocallyWeaklyCompactHolomorphic (U : Opens E) (f : E → F) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsWeaklyCompactSet (f '' W)

/-- A mapping `f : E → F` is **locally Rosenthal holomorphic** on `U` (`f ∈ H_r(U, F)`) if it is
holomorphic on `U` and every `x ∈ U` has a neighborhood `W ⊆ U` with `f '' W` a Rosenthal set. -/
def IsLocallyRosenthalHolomorphic (U : Opens E) (f : E → F) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsRosenthalSet (f '' W)

/-- A mapping `f : E → F` is **locally Asplund holomorphic** on `U` (`f ∈ H_a(U, F)`) if it is
holomorphic on `U` and every `x ∈ U` has a neighborhood `W ⊆ U` with `f '' W` an Asplund set. -/
def IsLocallyAsplundHolomorphic (U : Opens E) (f : E → F) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsAsplundSet (f '' W)

/-- Inclusion `H_k(U, F) ⊆ H_w(U, F)`. -/
theorem IsLocallyCompactHolomorphic.isLocallyWeaklyCompactHolomorphic
    {U : Opens E} {f : E → F} (hf : IsLocallyCompactHolomorphic U f) :
    IsLocallyWeaklyCompactHolomorphic U f := by
  refine ⟨hf.1, fun x hx ↦ ?_⟩
  obtain ⟨W, hW, hWU, hcomp⟩ := hf.2 x hx
  have hwc_cl : IsWeaklyCompactSet (closure (f '' W)) := by
    rw [isWeaklyCompactSet_iff]
    have himg : toWeakSpace ℂ F '' closure (f '' W) =
        toWeakSpaceCLM ℂ F '' closure (f '' W) := by
      ext z; simp [toWeakSpaceCLM_eq_toWeakSpace]
    rw [himg, (hcomp.image (toWeakSpaceCLM ℂ F).continuous).isClosed.closure_eq]
    exact hcomp.image (toWeakSpaceCLM ℂ F).continuous
  exact ⟨W, hW, hWU, hwc_cl.mono subset_closure⟩

/-- Inclusion `H_w(U, F) ⊆ H_r(U, F)`. -/
theorem IsLocallyWeaklyCompactHolomorphic.isLocallyRosenthalHolomorphic
    {U : Opens E} {f : E → F} (hf : IsLocallyWeaklyCompactHolomorphic U f) :
    IsLocallyRosenthalHolomorphic U f := by
  refine ⟨hf.1, fun x hx ↦ ?_⟩
  obtain ⟨W, hW, hWU, hwc⟩ := hf.2 x hx
  refine ⟨W, hW, hWU, ?_⟩
  rw [isRosenthalSet_def]
  refine ⟨hwc.isBounded, fun u hu ↦ ?_⟩
  obtain ⟨y, φ, hφ, hlim⟩ := isWeaklyCompactSet_iff_forall_tendsto_subseq.1 hwc u hu
  exact ⟨φ, hφ, IsWeaklyCauchy.of_tendsto_toWeakSpace hlim⟩

/-- Inclusion `H_w(U, F) ⊆ H_a(U, F)`. -/
theorem IsLocallyWeaklyCompactHolomorphic.isLocallyAsplundHolomorphic
    {U : Opens E} {f : E → F} (hf : IsLocallyWeaklyCompactHolomorphic U f) :
    IsLocallyAsplundHolomorphic U f := by
  refine ⟨hf.1, fun x hx ↦ ?_⟩
  obtain ⟨W, hW, hWU, hwc⟩ := hf.2 x hx
  exact ⟨W, hW, hWU, hwc.isAsplundSet⟩

end LocalRange

private lemma isWeaklyCompactSet_add {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t : Set F} (hs : IsWeaklyCompactSet s) (ht : IsWeaklyCompactSet t) :
    IsWeaklyCompactSet (s + t) := by
  rw [isWeaklyCompactSet_iff_forall_tendsto_subseq] at hs ht ⊢
  intro u hu
  choose a ha b hb hab using fun n ↦ Set.mem_add.1 (hu n)
  obtain ⟨x, φ, hφ, hlim₁⟩ := hs a ha
  obtain ⟨y, ψ, hψ, hlim₂⟩ := ht (b ∘ φ) (fun n ↦ hb (φ n))
  refine ⟨x + y, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have hlim₁' := hlim₁.comp hψ.tendsto_atTop
  have heq : (fun n ↦ toWeakSpace ℂ F (u ((φ ∘ ψ) n))) =
      fun n ↦ toWeakSpace ℂ F (a (φ (ψ n))) + toWeakSpace ℂ F (b (φ (ψ n))) := by
    ext n
    change toWeakSpace ℂ F (u (φ (ψ n))) = toWeakSpace ℂ F (a (φ (ψ n)) + b (φ (ψ n)))
    rw [hab (φ (ψ n))]
  rw [heq]
  exact hlim₁'.add hlim₂

private lemma isWeaklyCompactSet_smul {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) {s : Set F} (hs : IsWeaklyCompactSet s) :
    IsWeaklyCompactSet ((fun y : F ↦ c • y) '' s) := by
  rw [isWeaklyCompactSet_iff] at hs ⊢
  have himg : toWeakSpace ℂ F '' ((fun y : F ↦ c • y) '' s) =
      (fun w : WeakSpace ℂ F ↦ c • w) '' (toWeakSpace ℂ F '' s) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℂ F a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨c • a, ⟨a, ha, rfl⟩, rfl⟩
  rw [himg]
  exact ((hs.image (continuous_const_smul c)).closure).of_isClosed_subset isClosed_closure
    (closure_mono (Set.image_mono subset_closure))

private lemma isWeaklyCompactSet_image {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (S : F →L[ℂ] G) {s : Set F}
    (hs : IsWeaklyCompactSet s) : IsWeaklyCompactSet (S '' s) := by
  rw [isWeaklyCompactSet_iff] at hs ⊢
  have himg : toWeakSpace ℂ G '' (S '' s) =
      WeakSpace.map S '' (toWeakSpace ℂ F '' s) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℂ F a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨S a, ⟨a, ha, rfl⟩, rfl⟩
  rw [himg]
  exact ((hs.image (WeakSpace.map S).continuous).closure).of_isClosed_subset isClosed_closure
    (closure_mono (Set.image_mono subset_closure))

/-- The constant zero mapping is locally compact holomorphic on any open set. -/
theorem isLocallyCompactHolomorphic_zero {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens E) :
    IsLocallyCompactHolomorphic U (fun _ : E ↦ (0 : F)) := by
  refine ⟨differentiableOn_const 0, fun _ hx ↦ ⟨U, U.isOpen.mem_nhds hx, le_rfl, ?_⟩⟩
  have hsub : (fun _ : E ↦ (0 : F)) '' (U : Set E) ⊆ ({0} : Set F) :=
    Set.image_subset_iff.2 fun _ _ ↦ rfl
  exact isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_singleton)

/-- Rank-one holomorphic mappings `x ↦ g x • y` are locally compact holomorphic. -/
theorem isLocallyCompactHolomorphic_smulRight {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : Opens E) {g : E → ℂ} (hg : DifferentiableOn ℂ g U) (y : F) :
    IsLocallyCompactHolomorphic U (fun x ↦ g x • y) := by
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ y).differentiable.comp_differentiableOn hg,
    fun x hx ↦ ?_⟩
  have hcont : ContinuousAt g x := (hg.differentiableAt (U.isOpen.mem_nhds hx)).continuousAt
  refine ⟨U ∩ g ⁻¹' Metric.ball (g x) 1,
    Filter.inter_mem (U.isOpen.mem_nhds hx) (hcont (Metric.ball_mem_nhds _ zero_lt_one)),
    Set.inter_subset_left, ?_⟩
  have hK : IsCompact ((fun c : ℂ ↦ c • y) '' Metric.closedBall (g x) 1) :=
    (isCompact_closedBall (g x) 1).image (continuous_id.smul continuous_const)
  have hsub : (fun z ↦ g z • y) '' (U ∩ g ⁻¹' Metric.ball (g x) 1) ⊆
      (fun c : ℂ ↦ c • y) '' Metric.closedBall (g x) 1 := by
    rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
    exact ⟨g z, Metric.ball_subset_closedBall hz, rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Proposition 3.1 (, `i = k`): `H_k` is a holomorphic ideal. -/
def locallyCompactHolomorphicIdeal : HolomorphicIdeal.{u} where
  mem _ _ _ _ _ _ _ _ U f := IsLocallyCompactHolomorphic U f
  congr {E F} _ _ _ _ _ _ {U f g} hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ (hfg hx).symm, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hc⟩ := hf.2 x hx
    refine ⟨W, hW, hWU, ?_⟩
    have himg : g '' W = f '' W := Set.image_congr fun z hz ↦ (hfg (hWU hz)).symm
    rwa [himg]
  differentiableOn hf := hf.1
  zero_mem _ _ _ _ _ _ _ _ U := isLocallyCompactHolomorphic_zero U
  add_mem {E F} _ _ _ _ _ _ {U f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun x hx ↦ ?_⟩
    obtain ⟨W₁, hW₁, hW₁U, hc₁⟩ := hf₁.2 x hx
    obtain ⟨W₂, hW₂, hW₂U, hc₂⟩ := hf₂.2 x hx
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, Set.inter_subset_left.trans hW₁U, ?_⟩
    have hK : IsCompact (closure (f₁ '' W₁) + closure (f₂ '' W₂)) := hc₁.add hc₂
    have hsub : (f₁ + f₂) '' (W₁ ∩ W₂) ⊆ closure (f₁ '' W₁) + closure (f₂ '' W₂) := by
      rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨f₁ z, subset_closure ⟨z, hz₁, rfl⟩, f₂ z, subset_closure ⟨z, hz₂, rfl⟩, rfl⟩
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  smul_mem {E F} _ _ _ _ _ _ {U} c {f} hf := by
    refine ⟨hf.1.const_smul c, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hc⟩ := hf.2 x hx
    refine ⟨W, hW, hWU, ?_⟩
    have hK : IsCompact ((fun y : F ↦ c • y) '' closure (f '' W)) :=
      hc.image (continuous_const_smul c)
    have hsub : (c • f) '' W ⊆ (fun y : F ↦ c • y) '' closure (f '' W) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨f z, subset_closure ⟨z, hz, rfl⟩, rfl⟩
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  smulRight_mem _ _ _ _ _ _ _ _ U _ hg y := isLocallyCompactHolomorphic_smulRight U hg y
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S {f h} hf hh hUV := by
    refine ⟨S.differentiable.comp_differentiableOn (hf.1.comp hh hUV), fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hc⟩ := hf.2 (h x) (hUV hx)
    have hcont : ContinuousAt h x := (hh.differentiableAt (V.isOpen.mem_nhds hx)).continuousAt
    refine ⟨V ∩ h ⁻¹' W, Filter.inter_mem (V.isOpen.mem_nhds hx) (hcont hW),
      Set.inter_subset_left, ?_⟩
    have hK : IsCompact (S '' closure (f '' W)) := hc.image S.continuous
    have hsub : (S ∘ f ∘ h) '' (V ∩ h ⁻¹' W) ⊆ S '' closure (f '' W) := by
      rintro _ ⟨z, ⟨_, hzW⟩, rfl⟩
      exact ⟨f (h z), subset_closure ⟨h z, hzW, rfl⟩, rfl⟩
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Proposition 3.1 (, `i = w`): `H_w` is a holomorphic ideal. -/
def locallyWeaklyCompactHolomorphicIdeal : HolomorphicIdeal.{u} where
  mem _ _ _ _ _ _ _ _ U f := IsLocallyWeaklyCompactHolomorphic U f
  congr {E F} _ _ _ _ _ _ {U f g} hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ (hfg hx).symm, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hwc⟩ := hf.2 x hx
    have himg : g '' W = f '' W := Set.image_congr fun z hz ↦ (hfg (hWU hz)).symm
    exact ⟨W, hW, hWU, himg ▸ hwc⟩
  differentiableOn hf := hf.1
  zero_mem _ _ _ _ _ _ _ _ U :=
    (isLocallyCompactHolomorphic_zero U).isLocallyWeaklyCompactHolomorphic
  add_mem {E F} _ _ _ _ _ _ {U f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun x hx ↦ ?_⟩
    obtain ⟨W₁, hW₁, hW₁U, hwc₁⟩ := hf₁.2 x hx
    obtain ⟨W₂, hW₂, hW₂U, hwc₂⟩ := hf₂.2 x hx
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, Set.inter_subset_left.trans hW₁U, ?_⟩
    have hsub : (f₁ + f₂) '' (W₁ ∩ W₂) ⊆ (f₁ '' W₁) + (f₂ '' W₂) := by
      rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨f₁ z, ⟨z, hz₁, rfl⟩, f₂ z, ⟨z, hz₂, rfl⟩, rfl⟩
    exact (isWeaklyCompactSet_add hwc₁ hwc₂).mono hsub
  smul_mem {E F} _ _ _ _ _ _ {U} c {f} hf := by
    refine ⟨hf.1.const_smul c, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hwc⟩ := hf.2 x hx
    refine ⟨W, hW, hWU, ?_⟩
    have himg : (c • f) '' W = (fun y : F ↦ c • y) '' (f '' W) :=
      (Set.image_image (fun y : F ↦ c • y) f W).symm
    rw [himg]
    exact isWeaklyCompactSet_smul c hwc
  smulRight_mem _ _ _ _ _ _ _ _ U _ hg y :=
    (isLocallyCompactHolomorphic_smulRight U hg y).isLocallyWeaklyCompactHolomorphic
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S {f h} hf hh hUV := by
    refine ⟨S.differentiable.comp_differentiableOn (hf.1.comp hh hUV), fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hwc⟩ := hf.2 (h x) (hUV hx)
    have hcont : ContinuousAt h x := (hh.differentiableAt (V.isOpen.mem_nhds hx)).continuousAt
    refine ⟨V ∩ h ⁻¹' W, Filter.inter_mem (V.isOpen.mem_nhds hx) (hcont hW),
      Set.inter_subset_left, ?_⟩
    have hsub : (S ∘ f ∘ h) '' (V ∩ h ⁻¹' W) ⊆ S '' (f '' W) := by
      rintro _ ⟨z, ⟨_, hzW⟩, rfl⟩
      exact ⟨f (h z), ⟨h z, hzW, rfl⟩, rfl⟩
    exact (isWeaklyCompactSet_image S hwc).mono hsub

/-- Proposition 3.1 (, `i = r`): `H_r` is a holomorphic ideal. -/
def locallyRosenthalHolomorphicIdeal : HolomorphicIdeal.{u} where
  mem _ _ _ _ _ _ _ _ U f := IsLocallyRosenthalHolomorphic U f
  congr {E F} _ _ _ _ _ _ {U f g} hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ (hfg hx).symm, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hrs⟩ := hf.2 x hx
    have himg : g '' W = f '' W := Set.image_congr fun z hz ↦ (hfg (hWU hz)).symm
    exact ⟨W, hW, hWU, himg ▸ hrs⟩
  differentiableOn hf := hf.1
  zero_mem _ _ _ _ _ _ _ _ U :=
    (isLocallyCompactHolomorphic_zero
      U).isLocallyWeaklyCompactHolomorphic.isLocallyRosenthalHolomorphic
  add_mem {E F} _ _ _ _ _ _ {U f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun x hx ↦ ?_⟩
    obtain ⟨W₁, hW₁, hW₁U, hrs₁⟩ := hf₁.2 x hx
    obtain ⟨W₂, hW₂, hW₂U, hrs₂⟩ := hf₂.2 x hx
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, Set.inter_subset_left.trans hW₁U, ?_⟩
    have hsub : (f₁ + f₂) '' (W₁ ∩ W₂) ⊆ (f₁ '' W₁) + (f₂ '' W₂) := by
      rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨f₁ z, ⟨z, hz₁, rfl⟩, f₂ z, ⟨z, hz₂, rfl⟩, rfl⟩
    exact (hrs₁.add hrs₂).subset hsub
  smul_mem {E F} _ _ _ _ _ _ {U} c {f} hf := by
    refine ⟨hf.1.const_smul c, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hrs⟩ := hf.2 x hx
    refine ⟨W, hW, hWU, ?_⟩
    have himg : (c • f) '' W = (fun y : F ↦ c • y) '' (f '' W) :=
      (Set.image_image (fun y : F ↦ c • y) f W).symm
    rw [himg]
    exact hrs.smul c
  smulRight_mem _ _ _ _ _ _ _ _ U _ hg y :=
    (isLocallyCompactHolomorphic_smulRight U
      hg y).isLocallyWeaklyCompactHolomorphic.isLocallyRosenthalHolomorphic
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S {f h} hf hh hUV := by
    refine ⟨S.differentiable.comp_differentiableOn (hf.1.comp hh hUV), fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hrs⟩ := hf.2 (h x) (hUV hx)
    have hcont : ContinuousAt h x := (hh.differentiableAt (V.isOpen.mem_nhds hx)).continuousAt
    refine ⟨V ∩ h ⁻¹' W, Filter.inter_mem (V.isOpen.mem_nhds hx) (hcont hW),
      Set.inter_subset_left, ?_⟩
    have hsub : (S ∘ f ∘ h) '' (V ∩ h ⁻¹' W) ⊆ S '' (f '' W) := by
      rintro _ ⟨z, ⟨_, hzW⟩, rfl⟩
      exact ⟨f (h z), ⟨h z, hzW, rfl⟩, rfl⟩
    exact (hrs.image S).subset hsub

/-- Proposition 3.1 (, `i = a`): `H_a` is a holomorphic ideal. -/
def locallyAsplundHolomorphicIdeal : HolomorphicIdeal.{u} where
  mem _ _ _ _ _ _ _ _ U f := IsLocallyAsplundHolomorphic U f
  congr {E F} _ _ _ _ _ _ {U f g} hfg hf := by
    refine ⟨hf.1.congr fun x hx ↦ (hfg hx).symm, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hasp⟩ := hf.2 x hx
    have himg : g '' W = f '' W := Set.image_congr fun z hz ↦ (hfg (hWU hz)).symm
    exact ⟨W, hW, hWU, himg ▸ hasp⟩
  differentiableOn hf := hf.1
  zero_mem _ _ _ _ _ _ _ _ U :=
    (isLocallyCompactHolomorphic_zero
      U).isLocallyWeaklyCompactHolomorphic.isLocallyAsplundHolomorphic
  add_mem {E F} _ _ _ _ _ _ {U f₁ f₂} hf₁ hf₂ := by
    refine ⟨hf₁.1.add hf₂.1, fun x hx ↦ ?_⟩
    obtain ⟨W₁, hW₁, hW₁U, hasp₁⟩ := hf₁.2 x hx
    obtain ⟨W₂, hW₂, hW₂U, hasp₂⟩ := hf₂.2 x hx
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, Set.inter_subset_left.trans hW₁U, ?_⟩
    have hsub : (f₁ + f₂) '' (W₁ ∩ W₂) ⊆ (f₁ '' W₁) + (f₂ '' W₂) := by
      rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨f₁ z, ⟨z, hz₁, rfl⟩, f₂ z, ⟨z, hz₂, rfl⟩, rfl⟩
    exact (hasp₁.add hasp₂).subset hsub
  smul_mem {E F} _ _ _ _ _ _ {U} c {f} hf := by
    refine ⟨hf.1.const_smul c, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hasp⟩ := hf.2 x hx
    refine ⟨W, hW, hWU, ?_⟩
    have himg : (c • f) '' W = (fun y : F ↦ c • y) '' (f '' W) :=
      (Set.image_image (fun y : F ↦ c • y) f W).symm
    rw [himg]
    exact hasp.smul c
  smulRight_mem _ _ _ _ _ _ _ _ U _ hg y :=
    (isLocallyCompactHolomorphic_smulRight U
      hg y).isLocallyWeaklyCompactHolomorphic.isLocallyAsplundHolomorphic
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S {f h} hf hh hUV := by
    refine ⟨S.differentiable.comp_differentiableOn (hf.1.comp hh hUV), fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hWU, hasp⟩ := hf.2 (h x) (hUV hx)
    have hcont : ContinuousAt h x := (hh.differentiableAt (V.isOpen.mem_nhds hx)).continuousAt
    refine ⟨V ∩ h ⁻¹' W, Filter.inter_mem (V.isOpen.mem_nhds hx) (hcont hW),
      Set.inter_subset_left, ?_⟩
    have hsub : (S ∘ f ∘ h) '' (V ∩ h ⁻¹' W) ⊆ S '' (f '' W) := by
      rintro _ ⟨z, ⟨_, hzW⟩, rfl⟩
      exact ⟨f (h z), ⟨h z, hzW, rfl⟩, rfl⟩
    exact (hasp.image S).subset hsub

/-- Bounded locally compact holomorphic ideal `H^∞_k`. -/
def locallyCompactBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  locallyCompactHolomorphicIdeal.toBoundedHolomorphicIdeal

/-- Bounded locally weakly compact holomorphic ideal `H^∞_w`. -/
def locallyWeaklyCompactBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  locallyWeaklyCompactHolomorphicIdeal.toBoundedHolomorphicIdeal

/-- Bounded locally Rosenthal holomorphic ideal `H^∞_r`. -/
def locallyRosenthalBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  locallyRosenthalHolomorphicIdeal.toBoundedHolomorphicIdeal

/-- Bounded locally Asplund holomorphic ideal `H^∞_a`. -/
def locallyAsplundBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  locallyAsplundHolomorphicIdeal.toBoundedHolomorphicIdeal

/-! ### Section 3.2: Holomorphic Mappings with Range of Bounded Type
-/

/-- Pullback of an operator ideal `I` along Mujica's linearization `f ↦ T_f`, presented via an
equivalent range-type predicate `P` (`Section 3.2`). -/
def pullbackIdealOfLinearization (I : ContinuousLinearMap.OperatorIdeal.{u})
    (P : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
      boundedHolomorphicFunctions F U → Prop)
    (hP : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
      (f : boundedHolomorphicFunctions F U),
      P U f ↔ linearization (U := U) f ∈ I.component (geometricPredual U) F) :
    BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | P U f}
      zero_mem' := by
        change P U 0
        rw [hP, linearization_zero]
        exact I.zero_mem
      add_mem' {f₁ f₂} hf₁ hf₂ := by
        change P U (f₁ + f₂)
        rw [hP, linearization_add]
        exact I.add_mem ((hP U f₁).1 hf₁) ((hP U f₂).1 hf₂)
      smul_mem' c {f} hf := by
        change P U (c • f)
        rw [hP, linearization_smul]
        exact I.smul_mem c ((hP U f).1 hf) }
  smulLeft_mem E F _ _ _ _ _ _ U g y := by
    change P U (smulLeft g y)
    rw [hP]
    exact (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I (smulLeft g y)).1
      ((compBoundedHolomorphicIdeal I).smulLeft_mem E F U g y)
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf := by
    change P V (postcomp S (compHolomorphic h hh hUV f))
    rw [hP, linearization_postcomp, linearization_compHolomorphic]
    exact I.comp_mem (H := geometricPredual V) (E := geometricPredual U) (F := F) (G := G)
      S (linearization (U := U) f) (predualMap h hh hUV) ((hP U f).1 hf)

@[simp]
theorem mem_pullbackIdealOfLinearization_iff {I : ContinuousLinearMap.OperatorIdeal.{u}}
    {P : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E),
      boundedHolomorphicFunctions F U → Prop}
    {hP : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (U : Opens E)
      (f : boundedHolomorphicFunctions F U),
      P U f ↔ linearization (U := U) f ∈ I.component (geometricPredual U) F}
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    f ∈ (pullbackIdealOfLinearization I P hP).component E F U ↔ P U f :=
  Iff.rfl

/-- Bounded-holomorphic ideal `H^∞_F` of finite-rank bounded holomorphic mappings. -/
def finiteRankBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.finiteRankIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ FiniteDimensional ℂ (Submodule.span ℂ (Set.range (f : U →ᵇ F))))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_finiteRankIdeal_iff, hasFiniteRange_linearization_iff])

/-- Remark 2.2 (`main.tex:255-257`): every bounded-holomorphic ideal contains all finite-rank
bounded holomorphic mappings (`H^∞_F ≤ I`). -/
theorem finiteRankBoundedHolomorphicIdeal_le (I : BoundedHolomorphicIdeal.{u}) :
    finiteRankBoundedHolomorphicIdeal.{u} ≤ I := by
  intro E F _ _ _ _ _ _ U f hf
  let S : Submodule ℂ F := Submodule.span ℂ (Set.range (f : U →ᵇ F))
  have : FiniteDimensional ℂ S := hf
  let b := Module.finBasis ℂ S
  have hex : ∀ i, ∃ φ : StrongDual ℂ F, (∀ x : S, φ x = b.coord i x) ∧ ‖φ‖ =
      ‖({ toLinearMap := b.coord i,
          cont := (b.coord i).continuous_of_finiteDimensional } : StrongDual ℂ S)‖ :=
    fun i ↦ exists_extension_norm_eq S
      { toLinearMap := b.coord i
        cont := (b.coord i).continuous_of_finiteDimensional }
  choose φ hφ _ using hex
  have hsum : f = ∑ i, smulLeft (postcomp (φ i) f) (b i : F) := by
    ext x
    rw [Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply]
    have hxS : (f : U →ᵇ F) x ∈ S := Submodule.subset_span ⟨x, rfl⟩
    have hrepr : (⟨(f : U →ᵇ F) x, hxS⟩ : S) = ∑ i, b.coord i ⟨(f : U →ᵇ F) x, hxS⟩ • b i :=
      (b.sum_repr ⟨(f : U →ᵇ F) x, hxS⟩).symm
    have hval : (f : U →ᵇ F) x = ∑ i, b.coord i ⟨(f : U →ᵇ F) x, hxS⟩ • (b i : F) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
    rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smulLeft_apply, BoundedHolomorphicFunctions.postcomp_apply,
      hφ i ⟨(f : U →ᵇ F) x, hxS⟩]
  rw [hsum]
  exact Submodule.sum_mem (I.component E F U) fun i _ ↦
    I.smulLeft_mem E F U (postcomp (φ i) f) (b i : F)

/-- Remark 2.2 (`main.tex:255-257`, general holomorphic ideal case): every holomorphic ideal
contains every holomorphic mapping `f : E → F` on `U` whose range spans a finite-dimensional
subspace of `F`. -/
theorem HolomorphicIdeal.finiteRank_mem (I : HolomorphicIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : E → F} (hf : DifferentiableOn ℂ f U)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (f '' (U : Set E)))) :
    I.mem E F U f := by
  let S : Submodule ℂ F := Submodule.span ℂ (f '' (U : Set E))
  have : FiniteDimensional ℂ S := hfin
  let b := Module.finBasis ℂ S
  have hex : ∀ i, ∃ φ : StrongDual ℂ F, (∀ x : S, φ x = b.coord i x) ∧ ‖φ‖ =
      ‖({ toLinearMap := b.coord i,
          cont := (b.coord i).continuous_of_finiteDimensional } : StrongDual ℂ S)‖ :=
    fun i ↦ exists_extension_norm_eq S
      { toLinearMap := b.coord i
        cont := (b.coord i).continuous_of_finiteDimensional }
  choose φ hφ _ using hex
  have hterm : ∀ i, I.mem E F U (fun x ↦ φ i (f x) • (b i : F)) := fun i ↦
    I.smulRight_mem E F U ((φ i).differentiable.comp_differentiableOn hf) (b i : F)
  have hsum_mem : I.mem E F U (∑ i, fun x ↦ φ i (f x) • (b i : F)) := by
    classical
    refine Finset.induction_on Finset.univ (I.zero_mem E F U) fun i s hi ih ↦ ?_
    rw [Finset.sum_insert hi]
    exact I.add_mem (hterm i) ih
  refine I.congr (fun x hx ↦ ?_) hsum_mem
  rw [Finset.sum_apply]
  have hxS : f x ∈ S := Submodule.subset_span ⟨x, hx, rfl⟩
  have hrepr : (⟨f x, hxS⟩ : S) = ∑ i, b.coord i ⟨f x, hxS⟩ • b i :=
    (b.sum_repr ⟨f x, hxS⟩).symm
  have hval : f x = ∑ i, b.coord i ⟨f x, hxS⟩ • (b i : F) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
  conv_rhs => rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hφ i ⟨f x, hxS⟩]

/-- Bounded-holomorphic ideal `H^∞_{\overline{F}}` of approximable bounded holomorphic mappings. -/
def approximableBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.approximableIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ f ∈ closure {g : boundedHolomorphicFunctions F U |
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range (g : U →ᵇ F)))})
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_approximableIdeal_iff,
        linearization_mem_approximableIdeal_iff])

/-- Bounded-holomorphic ideal `H^∞_K` of compact bounded holomorphic mappings. -/
def compactBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.compactIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ IsCompact (closure (Set.range (f : U →ᵇ F))))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_compactIdeal_iff,
        isCompactOperator_linearization_iff_isCompact_closure])

/-- Bounded-holomorphic ideal `H^∞_S` of separable-range bounded holomorphic mappings. -/
def separableBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.separableIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ TopologicalSpace.IsSeparable (Set.range (f : U →ᵇ F)))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_separableIdeal_iff,
        isSeparableOperator_linearization_iff])

/-- Bounded-holomorphic ideal `H^∞_W` of weakly compact bounded holomorphic mappings. -/
def weaklyCompactBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.weaklyCompactIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ IsWeaklyCompactSet (Set.range (f : U →ᵇ F)))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_weaklyCompactIdeal_iff,
        isWeaklyCompact_linearization_iff])

/-- Bounded-holomorphic ideal `H^∞_R` of Rosenthal bounded holomorphic mappings. -/
def rosenthalBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.rosenthalIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ IsRosenthalSet (Set.range (f : U →ᵇ F)))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_rosenthalIdeal_iff]
      exact (isRosenthalOperator_linearization_iff f).symm)

/-- Bounded-holomorphic ideal `H^∞_A` of Asplund bounded holomorphic mappings. -/
def asplundBoundedHolomorphicIdeal : BoundedHolomorphicIdeal.{u} :=
  pullbackIdealOfLinearization ContinuousLinearMap.asplundIdeal
    (fun {_E F} _ _ _ _ _ _ U f ↦ IsAsplundSet (Set.range (f : U →ᵇ F)))
    (fun _ f ↦ by
      simp only [ContinuousLinearMap.mem_asplundIdeal_iff, isAsplundOperator_linearization_iff])

/-- Proposition 3.3 (, `I = F`): `H^∞_F = F ∘ H^∞` and `‖f‖_∞ = ‖f‖_{F ∘ H^∞}`. -/
theorem finiteRankBoundedHolomorphicIdeal_eq_comp :
    finiteRankBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.finiteRankIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [finiteRankBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_finiteRankIdeal_iff, hasFiniteRange_linearization_iff]

/-- Proposition 3.3 (, `I = \overline{F}`): `H^∞_{\overline{F}} = \overline{F} ∘ H^∞`.
-/
theorem approximableBoundedHolomorphicIdeal_eq_comp :
    approximableBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.approximableIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [approximableBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_approximableIdeal_iff, linearization_mem_approximableIdeal_iff]

/-- Proposition 3.3 (, `I = K`): `H^∞_K = K ∘ H^∞`. -/
theorem compactBoundedHolomorphicIdeal_eq_comp :
    compactBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.compactIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [compactBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_compactIdeal_iff, isCompactOperator_linearization_iff_isCompact_closure]

/-- Proposition 3.3 (, `I = S`): `H^∞_S = S ∘ H^∞`. -/
theorem separableBoundedHolomorphicIdeal_eq_comp :
    separableBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.separableIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [separableBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_separableIdeal_iff, isSeparableOperator_linearization_iff]

/-- Proposition 3.3 (, `I = W`): `H^∞_W = W ∘ H^∞`. -/
theorem weaklyCompactBoundedHolomorphicIdeal_eq_comp :
    weaklyCompactBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.weaklyCompactIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [weaklyCompactBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_weaklyCompactIdeal_iff, isWeaklyCompact_linearization_iff]

/-- Proposition 3.3 (, `I = R`): `H^∞_R = R ∘ H^∞`. -/
theorem rosenthalBoundedHolomorphicIdeal_eq_comp :
    rosenthalBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.rosenthalIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [rosenthalBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_rosenthalIdeal_iff]
  exact (isRosenthalOperator_linearization_iff f).symm

/-- Proposition 3.3 (, `I = A`): `H^∞_A = A ∘ H^∞`. -/
theorem asplundBoundedHolomorphicIdeal_eq_comp :
    asplundBoundedHolomorphicIdeal.{u} =
      compBoundedHolomorphicIdeal ContinuousLinearMap.asplundIdeal.{u} := by
  ext E F _ _ _ _ _ _ U f
  simp only [asplundBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff,
    mem_compBoundedHolomorphicIdeal_iff, mem_compBoundedHolomorphicIdeal_iff_linearization_mem,
    ContinuousLinearMap.mem_asplundIdeal_iff, isAsplundOperator_linearization_iff]

/-- Proposition 3.3 (, norm equality): for any operator ideal `I` endowed with the
operator norm (`I.toNormedOperatorIdeal`), `‖f‖_{I ∘ H^∞} = ‖f‖_∞` whenever `f ∈ (I ∘ H^∞)(U, F)`.
-/
theorem compBoundedHolomorphicNorm_opNormIdeal_eq_norm
    (I : ContinuousLinearMap.OperatorIdeal.{u})
    (hI : ContinuousLinearMap.NormedOperatorIdeal.{u})
    (hI_ideal : hI.toOperatorIdeal = I)
    (hI_norm : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (T : hI.component E F), hI.opNorm T = ‖(T : E →L[ℂ] F)‖)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ (compBoundedHolomorphicIdeal I).component E F U) :
    compBoundedHolomorphicNorm hI f = ‖f‖ := by
  have hf' : compBoundedHolomorphicMem hI.toOperatorIdeal f := hI_ideal ▸ hf
  rw [compBoundedHolomorphicNorm_eq_opNorm_linearization hI hf', hI_norm, norm_linearization]

/-- Proposition 3.3 (, norm equality for `I.toNormedOperatorIdeal`): for any
operator ideal `I` endowed with the operator norm (`I.toNormedOperatorIdeal`),
`‖f‖_{I ∘ H^∞} = ‖f‖_∞` whenever `f ∈ (I ∘ H^∞)(U, F)`. -/
theorem compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm
    (I : ContinuousLinearMap.OperatorIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ (compBoundedHolomorphicIdeal I).component E F U) :
    compBoundedHolomorphicNorm I.toNormedOperatorIdeal f = ‖f‖ :=
  compBoundedHolomorphicNorm_opNormIdeal_eq_norm I I.toNormedOperatorIdeal
    I.toNormedOperatorIdeal_toOperatorIdeal (fun T ↦ I.toNormedOperatorIdeal_opNorm T) hf

/-- Proposition 3.3 (, norm equality for `H^∞_F`):
`‖f‖_{F ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_F(U, F)`. -/
theorem finiteRankBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ finiteRankBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.finiteRankIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [finiteRankBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_{\overline{F}}`):
`‖f‖_{\overline{F} ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_{\overline{F}}(U, F)`. -/
theorem approximableBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ approximableBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.approximableIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [approximableBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_K`):
`‖f‖_{K ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_K(U, F)`. -/
theorem compactBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ compactBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.compactIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [compactBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_S`):
`‖f‖_{S ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_S(U, F)`. -/
theorem separableBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ separableBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.separableIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [separableBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_W`):
`‖f‖_{W ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_W(U, F)`. -/
theorem weaklyCompactBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ weaklyCompactBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.weaklyCompactIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [weaklyCompactBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_R`):
`‖f‖_{R ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_R(U, F)`. -/
theorem rosenthalBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ rosenthalBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.rosenthalIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [rosenthalBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equality for `H^∞_A`):
`‖f‖_{A ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_A(U, F)`. -/
theorem asplundBoundedHolomorphicIdeal_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : f ∈ asplundBoundedHolomorphicIdeal.{u}.component E F U) :
    compBoundedHolomorphicNorm
      ContinuousLinearMap.asplundIdeal.{u}.toNormedOperatorIdeal f = ‖f‖ := by
  rw [asplundBoundedHolomorphicIdeal_eq_comp] at hf
  exact compBoundedHolomorphicNorm_toNormedOperatorIdeal_eq_norm _ hf

/-- Proposition 3.3 (, norm equalities for all seven range ideals):
`‖f‖_{I ∘ H^∞} = ‖f‖_∞` for every `f ∈ H^∞_I(U, F)` and
`I ∈ {F, \overline{F}, K, S, W, R, A}`. -/
theorem rangeBoundedHolomorphicIdeals_compNorm_eq_norm
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} :
    (∀ f ∈ finiteRankBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.finiteRankIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ approximableBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.approximableIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ compactBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.compactIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ separableBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.separableIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ weaklyCompactBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.weaklyCompactIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ rosenthalBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.rosenthalIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) ∧
    (∀ f ∈ asplundBoundedHolomorphicIdeal.{u}.component E F U,
      compBoundedHolomorphicNorm
        ContinuousLinearMap.asplundIdeal.{u}.toNormedOperatorIdeal f = ‖f‖) :=
  ⟨fun _ hf ↦ finiteRankBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ approximableBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ compactBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ separableBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ weaklyCompactBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ rosenthalBoundedHolomorphicIdeal_compNorm_eq_norm hf,
   fun _ hf ↦ asplundBoundedHolomorphicIdeal_compNorm_eq_norm hf⟩

/-- Proposition 3.2 (, inclusions):
`H^∞_F ≤ H^∞_{\overline{F}} ≤ H^∞_K ≤ H^∞_W ≤ H^∞_R ⊓ H^∞_A` and `H^∞_K ≤ H^∞_S`. -/
theorem rangeBoundedHolomorphicIdeal_inclusions :
    finiteRankBoundedHolomorphicIdeal.{u} ≤ approximableBoundedHolomorphicIdeal.{u} ∧
      approximableBoundedHolomorphicIdeal.{u} ≤ compactBoundedHolomorphicIdeal.{u} ∧
      compactBoundedHolomorphicIdeal.{u} ≤ weaklyCompactBoundedHolomorphicIdeal.{u} ∧
      weaklyCompactBoundedHolomorphicIdeal.{u} ≤ rosenthalBoundedHolomorphicIdeal.{u} ∧
      weaklyCompactBoundedHolomorphicIdeal.{u} ≤ asplundBoundedHolomorphicIdeal.{u} ∧
      compactBoundedHolomorphicIdeal.{u} ≤ separableBoundedHolomorphicIdeal.{u} := by
  rw [finiteRankBoundedHolomorphicIdeal_eq_comp, approximableBoundedHolomorphicIdeal_eq_comp,
    compactBoundedHolomorphicIdeal_eq_comp, weaklyCompactBoundedHolomorphicIdeal_eq_comp,
    rosenthalBoundedHolomorphicIdeal_eq_comp, asplundBoundedHolomorphicIdeal_eq_comp,
    separableBoundedHolomorphicIdeal_eq_comp]
  have hmono {I J : ContinuousLinearMap.OperatorIdeal.{u}} (hIJ : I ≤ J) :
      compBoundedHolomorphicIdeal I ≤ compBoundedHolomorphicIdeal J := by
    intro E F _ _ _ _ _ _ U f hf
    change compBoundedHolomorphicMem I f at hf
    change compBoundedHolomorphicMem J f
    rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem] at hf ⊢
    exact hIJ hf
  exact ⟨hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.finiteRankIdeal_le_approximableIdeal hT,
    hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.approximableIdeal_le_compactIdeal hT,
    hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.compactIdeal_le_weaklyCompactIdeal hT,
    hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.weaklyCompactIdeal_le_rosenthalIdeal hT,
    hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.weaklyCompactIdeal_le_asplundIdeal hT,
    hmono fun {_ _} _ _ _ _ _ _ _ hT ↦
      ContinuousLinearMap.compactIdeal_le_separableIdeal hT⟩

/-- Proposition 3.2 ((1), closedness): `H^∞_{\overline{F}}, H^∞_K, H^∞_S, H^∞_W,
H^∞_R, H^∞_A` are closed bounded-holomorphic ideals. -/
theorem rangeBoundedHolomorphicIdeals_isClosed :
    approximableBoundedHolomorphicIdeal.{u}.IsClosed ∧
      compactBoundedHolomorphicIdeal.{u}.IsClosed ∧
      separableBoundedHolomorphicIdeal.{u}.IsClosed ∧
      weaklyCompactBoundedHolomorphicIdeal.{u}.IsClosed ∧
      rosenthalBoundedHolomorphicIdeal.{u}.IsClosed ∧
      asplundBoundedHolomorphicIdeal.{u}.IsClosed := by
  rw [approximableBoundedHolomorphicIdeal_eq_comp, compactBoundedHolomorphicIdeal_eq_comp,
    separableBoundedHolomorphicIdeal_eq_comp, weaklyCompactBoundedHolomorphicIdeal_eq_comp,
    rosenthalBoundedHolomorphicIdeal_eq_comp, asplundBoundedHolomorphicIdeal_eq_comp]
  exact ⟨compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_approximableIdeal,
    compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_compactIdeal,
    compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_separableIdeal,
    compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_weaklyCompactIdeal,
    compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_rosenthalIdeal,
    compBoundedHolomorphicIdeal_isClosed ContinuousLinearMap.isClosed_asplundIdeal⟩

private lemma exists_notMem_finiteRank_of_closure_mem {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hI_comp : (compBoundedHolomorphicIdeal ContinuousLinearMap.finiteRankIdeal.{u}).IsClosed)
    {T : E →L[ℂ] F}
    (hTJ : T ∈ closure (ContinuousLinearMap.finiteRankIdeal.{u}.component E F : Set (E →L[ℂ] F)))
    (hTI : T ∉ ContinuousLinearMap.finiteRankIdeal.{u}.component E F) : False := by
  let U : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let idBall : boundedHolomorphicFunctions E U :=
    of U id differentiableOn_id 1 (fun _ hz ↦ (mem_ball_zero_iff.1 hz).le)
  have hcont : Continuous (fun S : E →L[ℂ] F ↦ postcomp S idBall) := by
    rw [Metric.continuous_iff]
    intro S₀ ε hε
    refine ⟨ε / (‖idBall‖ + 1), div_pos hε (by positivity), fun S hS ↦ ?_⟩
    have hsub : postcomp S idBall - postcomp S₀ idBall = postcomp (S - S₀) idBall := by
      ext z; simp
    rw [dist_eq_norm, hsub]
    calc ‖postcomp (S - S₀) idBall‖
        ≤ ‖S - S₀‖ * ‖idBall‖ := norm_postcomp_apply_le (S - S₀) idBall
      _ < (ε / (‖idBall‖ + 1)) * (‖idBall‖ + 1) :=
          mul_lt_mul_of_nonneg_of_pos' (by rwa [dist_eq_norm] at hS : ‖S - S₀‖ < _).le
            (by linarith) (norm_nonneg _) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hpre_closed : _root_.IsClosed
      ((fun S : E →L[ℂ] F ↦ postcomp S idBall) ⁻¹'
        ((compBoundedHolomorphicIdeal ContinuousLinearMap.finiteRankIdeal.{u}).component E F U :
          Set (boundedHolomorphicFunctions F U))) :=
    (hI_comp E F U).preimage hcont
  have hsub : (ContinuousLinearMap.finiteRankIdeal.{u}.component E F : Set (E →L[ℂ] F)) ⊆
      (fun S : E →L[ℂ] F ↦ postcomp S idBall) ⁻¹'
        ((compBoundedHolomorphicIdeal ContinuousLinearMap.finiteRankIdeal.{u}).component E F U :
          Set (boundedHolomorphicFunctions F U)) := by
    intro S hS
    rw [Set.mem_preimage, SetLike.mem_coe, mem_compBoundedHolomorphicIdeal_iff,
      mem_compBoundedHolomorphicIdeal_iff_linearization_mem, linearization_postcomp]
    exact ContinuousLinearMap.finiteRankIdeal.comp_right_mem (linearization (U := U) idBall) hS
  have hTmem : postcomp T idBall ∈
      (compBoundedHolomorphicIdeal ContinuousLinearMap.finiteRankIdeal.{u}).component E F U :=
    hpre_closed.closure_subset_iff.2 hsub hTJ
  rw [mem_compBoundedHolomorphicIdeal_iff,
    mem_compBoundedHolomorphicIdeal_iff_linearization_mem, linearization_postcomp] at hTmem
  have hsurj : Function.Surjective (linearization (U := U) idBall) := by
    intro v
    let r : ℝ := 1 / (2 * (‖v‖ + 1))
    have hr_pos : 0 < r := div_pos zero_lt_one (by positivity)
    have hrv_ball : (r : ℂ) • v ∈ Metric.ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc r * ‖v‖ < r * (‖v‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hr_pos
        _ = 1 / 2 := by dsimp only [r]; field_simp
        _ < 1 := by norm_num
    refine ⟨(r⁻¹ : ℂ) • (mujicaMap U : U →ᵇ geometricPredual U) ⟨(r : ℂ) • v, hrv_ball⟩, ?_⟩
    have hid : (idBall : U →ᵇ E) ⟨(r : ℂ) • v, hrv_ball⟩ = (r : ℂ) • v := by simp [idBall]
    rw [map_smul, linearization_apply_mujicaMap, hid, smul_smul,
      show (r⁻¹ : ℂ) * (r : ℂ) = 1 from by exact_mod_cast inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hle : LinearMap.range ((T : E →L[ℂ] F) : E →ₗ[ℂ] F) ≤
      LinearMap.range
        ((T.comp (linearization (U := U) idBall) : geometricPredual U →L[ℂ] F) :
          geometricPredual U →ₗ[ℂ] F) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨γ, rfl⟩ := hsurj v
    exact ⟨γ, rfl⟩
  have hrange_eq : LinearMap.range
      ((T.comp (linearization (U := U) idBall) : geometricPredual U →L[ℂ] F) :
        geometricPredual U →ₗ[ℂ] F) =
      LinearMap.range ((T : E →L[ℂ] F) : E →ₗ[ℂ] F) :=
    le_antisymm (LinearMap.range_comp_le_range _ _) hle
  have hT_fr : T ∈ ContinuousLinearMap.finiteRankIdeal.{u}.component E F := by
    rw [ContinuousLinearMap.mem_finiteRankIdeal_iff, LinearMap.HasFiniteRange, ← hrange_eq]
    exact ContinuousLinearMap.mem_finiteRankIdeal_iff.1 hTmem
  exact hTI hT_fr

/-- Proposition 3.2 ((1), non-closedness of `H^∞_F`): `H^∞_F` is not closed,
deduced from the non-closedness of the finite-rank operator ideal `F` via postcomposition with
the inclusion of the open unit ball. -/
theorem not_finiteRankBoundedHolomorphicIdeal_isClosed :
    ¬ finiteRankBoundedHolomorphicIdeal.{u}.IsClosed := by
  intro hclosed
  rw [finiteRankBoundedHolomorphicIdeal_eq_comp] at hclosed
  apply ContinuousLinearMap.not_isClosed_finiteRankIdeal.{u}
  intro E F _ _ _ _ _ _
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun T hTJ ↦ by_contra fun hTI ↦
    exists_notMem_finiteRank_of_closure_mem hclosed hTJ hTI) subset_closure

private lemma extend_image_eq_range {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    (extend f) '' (U : Set E) = Set.range (f : U →ᵇ F) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (extend_apply f ⟨x, hx⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, z.2, extend_apply f z⟩

/-- Inclusion `H^∞_K ≤ H^∞_k` (Section 3.2). -/
theorem compactBoundedHolomorphicIdeal_le_locallyCompact :
    compactBoundedHolomorphicIdeal.{u} ≤ locallyCompactBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  change IsCompact (closure (Set.range (f : U →ᵇ F))) at hf
  change IsLocallyCompactHolomorphic U (extend f)
  refine ⟨differentiableOn_extend f, fun x hx ↦ ⟨U, U.isOpen.mem_nhds hx, le_rfl, ?_⟩⟩
  rwa [extend_image_eq_range]

/-- Inclusion `H^∞_W ≤ H^∞_w` (Section 3.2). -/
theorem weaklyCompactBoundedHolomorphicIdeal_le_locallyWeaklyCompact :
    weaklyCompactBoundedHolomorphicIdeal.{u} ≤ locallyWeaklyCompactBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  change IsWeaklyCompactSet (Set.range (f : U →ᵇ F)) at hf
  change IsLocallyWeaklyCompactHolomorphic U (extend f)
  refine ⟨differentiableOn_extend f, fun x hx ↦ ⟨U, U.isOpen.mem_nhds hx, le_rfl, ?_⟩⟩
  rwa [extend_image_eq_range]

/-- Inclusion `H^∞_R ≤ H^∞_r` (Section 3.2). -/
theorem rosenthalBoundedHolomorphicIdeal_le_locallyRosenthal :
    rosenthalBoundedHolomorphicIdeal.{u} ≤ locallyRosenthalBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  change IsRosenthalSet (Set.range (f : U →ᵇ F)) at hf
  change IsLocallyRosenthalHolomorphic U (extend f)
  refine ⟨differentiableOn_extend f, fun x hx ↦ ⟨U, U.isOpen.mem_nhds hx, le_rfl, ?_⟩⟩
  rwa [extend_image_eq_range]

/-- Inclusion `H^∞_A ≤ H^∞_a` (Section 3.2). -/
theorem asplundBoundedHolomorphicIdeal_le_locallyAsplund :
    asplundBoundedHolomorphicIdeal.{u} ≤ locallyAsplundBoundedHolomorphicIdeal.{u} := by
  intro E F _ _ _ _ _ _ U f hf
  change IsAsplundSet (Set.range (f : U →ᵇ F)) at hf
  change IsLocallyAsplundHolomorphic U (extend f)
  refine ⟨differentiableOn_extend f, fun x hx ↦ ⟨U, U.isOpen.mem_nhds hx, le_rfl, ?_⟩⟩
  rwa [extend_image_eq_range]

private lemma isInjective_of_operatorIdeal_isInjective
    {I : ContinuousLinearMap.OperatorIdeal.{u}} (hI : I.IsInjective) :
    (compBoundedHolomorphicIdeal I).IsInjective := by
  intro E F G _ _ _ _ _ _ _ _ _ U f ι hιf
  change compBoundedHolomorphicMem I (postcomp ι.toContinuousLinearMap f) at hιf
  change compBoundedHolomorphicMem I f
  rw [mem_compBoundedHolomorphicIdeal_iff_linearization_mem] at hιf ⊢
  rw [linearization_postcomp] at hιf
  exact hI.mem_of_isometry ι.isometry hιf

private lemma range_compHolomorphic_eq_of_surjOn {H E F : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Opens H} {U : Opens E} (f : boundedHolomorphicFunctions F U)
    {π : H → E} (hπ : DifferentiableOn ℂ π V) (hVU : Set.MapsTo π V U)
    (hsurj : Set.SurjOn π V U) :
    Set.range (compHolomorphic π hπ hVU f : V →ᵇ F) = Set.range (f : U →ᵇ F) := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨π v.1, hVU v.2⟩, (compHolomorphic_apply (h := π) hπ hVU f v).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨v, hvV, hπv⟩ := hsurj u.2
    refine ⟨⟨v, hvV⟩, ?_⟩
    rw [compHolomorphic_apply]
    congr 1
    exact Subtype.ext hπv

/-- Proposition 3.2 ((2), injectivity): `H^∞_K, H^∞_S, H^∞_W, H^∞_R, H^∞_A` are
injective bounded-holomorphic ideals. -/
theorem rangeBoundedHolomorphicIdeals_isInjective :
    compactBoundedHolomorphicIdeal.{u}.IsInjective ∧
      separableBoundedHolomorphicIdeal.{u}.IsInjective ∧
      weaklyCompactBoundedHolomorphicIdeal.{u}.IsInjective ∧
      rosenthalBoundedHolomorphicIdeal.{u}.IsInjective ∧
      asplundBoundedHolomorphicIdeal.{u}.IsInjective := by
  rw [compactBoundedHolomorphicIdeal_eq_comp, separableBoundedHolomorphicIdeal_eq_comp,
    weaklyCompactBoundedHolomorphicIdeal_eq_comp, rosenthalBoundedHolomorphicIdeal_eq_comp,
    asplundBoundedHolomorphicIdeal_eq_comp]
  exact ⟨isInjective_of_operatorIdeal_isInjective ContinuousLinearMap.isInjective_compactIdeal,
    isInjective_of_operatorIdeal_isInjective ContinuousLinearMap.isInjective_separableIdeal,
    isInjective_of_operatorIdeal_isInjective ContinuousLinearMap.isInjective_weaklyCompactIdeal,
    isInjective_of_operatorIdeal_isInjective ContinuousLinearMap.isInjective_rosenthalIdeal,
    isInjective_of_operatorIdeal_isInjective ContinuousLinearMap.isInjective_asplundIdeal⟩

/-- Proposition 3.2 ((2), surjectivity): `H^∞_K, H^∞_S, H^∞_W, H^∞_R, H^∞_A` are
surjective bounded-holomorphic ideals. -/
theorem rangeBoundedHolomorphicIdeals_isSurjective :
    compactBoundedHolomorphicIdeal.{u}.IsSurjective ∧
      separableBoundedHolomorphicIdeal.{u}.IsSurjective ∧
      weaklyCompactBoundedHolomorphicIdeal.{u}.IsSurjective ∧
      rosenthalBoundedHolomorphicIdeal.{u}.IsSurjective ∧
      asplundBoundedHolomorphicIdeal.{u}.IsSurjective := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H E F _ _ _ _ _ _ _ _ _ V U f π hπ hVU hsurj hπf
    simp only [compactBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff] at hπf ⊢
    rwa [range_compHolomorphic_eq_of_surjOn f hπ hVU hsurj] at hπf
  · intro H E F _ _ _ _ _ _ _ _ _ V U f π hπ hVU hsurj hπf
    simp only [separableBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff] at hπf ⊢
    rwa [range_compHolomorphic_eq_of_surjOn f hπ hVU hsurj] at hπf
  · intro H E F _ _ _ _ _ _ _ _ _ V U f π hπ hVU hsurj hπf
    simp only [weaklyCompactBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff] at hπf ⊢
    rwa [range_compHolomorphic_eq_of_surjOn f hπ hVU hsurj] at hπf
  · intro H E F _ _ _ _ _ _ _ _ _ V U f π hπ hVU hsurj hπf
    simp only [rosenthalBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff] at hπf ⊢
    rwa [range_compHolomorphic_eq_of_surjOn f hπ hVU hsurj] at hπf
  · intro H E F _ _ _ _ _ _ _ _ _ V U f π hπ hVU hsurj hπf
    simp only [asplundBoundedHolomorphicIdeal, mem_pullbackIdealOfLinearization_iff] at hπf ⊢
    rwa [range_compHolomorphic_eq_of_surjOn f hπ hVU hsurj] at hπf

end Papers.arxiv_2209_02956

end
