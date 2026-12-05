module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.IrrationalRotationConjugacy
public import PaperLib.Dynamics.Circle.SmoothDiffeoMetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.SetTheory.Descriptive.EZero

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ProductMeasure
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
import TauCeti.Topology.MetricSpace.Holder

/-!
# Regularity Classes, Space $\mathcal{H}^\infty_\alpha$, and Feldman's Criterion

Formalization of Sections 1–3 of Philipp Kunde's *There is no complete numerical invariant for
smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`):

- **Section 2.1–2.2 (Circle homeomorphisms and regularity classes)**:
  Orientation-preserving circle homeomorphisms $\mathcal{H}$, Hölder and bi-Hölder classes
  $\mathcal{H}^{0+\beta}$, $C^k$ diffeomorphisms $\mathcal{H}^k$ ($k \in \mathbb{N} \cup
  \{\infty, \omega\}$), $C^{k+\beta}$ diffeomorphisms $\mathcal{H}^{k+\beta}$, smooth
  diffeomorphisms $\mathcal{H}^\infty$, the sandwich predicate `IsRegularityFromHolderToSmooth`
  capturing regularities $(D)$ from Hölder to $C^\infty$, $\mathcal{D}$-conjugacy
  `AreConjugateIn`, and conjugacy invariance of `circleRotationNumber`.
- **Section 3 (Space $\mathcal{H}^\infty_\alpha$)**:
  The subspace `HInftyAlpha α` of smooth orientation-preserving circle diffeomorphisms with
  rotation number $\alpha \bmod 1$, closedness in `SmoothCircleDiff`, Polish space structure,
  Borel space structure, and uncountability.
- **Section 2.3 & Section 3 (Descriptive set theory, Feldman's criterion, and strategy bridge)**:
  The eventual-equality relation $E_0$ (`TauCeti.eZero` / `eZeroSeq`), continuous and Borel
  reductions, absence of complete numerical Borel invariants, Feldman's criterion (`thm:Crit`)
  proved via the Hewitt–Savage zero-one law (`exchangeableSigma_trivial_of_infinitePi`), and the
  strategy reduction theorems deriving anti-classification from Proposition 3.1 (`prop:Main`).

## Main declarations

- `Papers.«arxiv-2209.02137».orientPresHomeos`,
  `Papers.«arxiv-2209.02137».holderOrientPresHomeos`,
  `Papers.«arxiv-2209.02137».biHolderOrientPresHomeos`,
  `Papers.«arxiv-2209.02137».biHolderUnionOrientPresHomeos`,
  `Papers.«arxiv-2209.02137».ckOrientPresDiffeos`,
  `Papers.«arxiv-2209.02137».ckHolderOrientPresDiffeos`,
  `Papers.«arxiv-2209.02137».smoothOrientPresDiffeos`,
  `Papers.«arxiv-2209.02137».IsRegularityFromHolderToSmooth`,
  `Papers.«arxiv-2209.02137».AreConjugateIn`,
  `Papers.«arxiv-2209.02137».IsConjugacyGroup`,
  `Papers.«arxiv-2209.02137».conjSetoid`.
- `Papers.«arxiv-2209.02137».HInftyAlpha`,
  `Papers.«arxiv-2209.02137».isClosed_hInftyAlpha`,
  `Papers.«arxiv-2209.02137».polishSpace_hInftyAlpha`,
  `Papers.«arxiv-2209.02137».uncountable_hInftyAlpha`.
- `Papers.«arxiv-2209.02137».IsContinuousReduction`,
  `Papers.«arxiv-2209.02137».IsBorelReduction`,
  `Papers.«arxiv-2209.02137».HasNoCompleteNumericalBorelInvariant`,
  `Papers.«arxiv-2209.02137».feldman_no_complete_numerical_invariant`,
  `Papers.«arxiv-2209.02137».cor_continuous_reduction_alpha`,
  `Papers.«arxiv-2209.02137».thm_no_complete_invariant_alpha`,
  `Papers.«arxiv-2209.02137».thm_A_abstract`.
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

section RegularityClasses

/-- The set $\mathcal{H}$ of orientation-preserving circle homeomorphisms. -/
def orientPresHomeos : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  { h | IsOrientationPreservingCircleHomeo h }

/-- Definitional equality for `orientPresHomeos`. -/
lemma orientPresHomeos_def :
    orientPresHomeos = { h : UnitAddCircle ≃ₜ UnitAddCircle |
      IsOrientationPreservingCircleHomeo h } := by
  unfold orientPresHomeos; rfl

/-- Membership characterization for `orientPresHomeos`. -/
@[simp] theorem mem_orientPresHomeos_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ orientPresHomeos ↔ IsOrientationPreservingCircleHomeo h :=
  Iff.rfl

/-- Equivalence between `orientPresHomeos` and admitting a degree-$+1$ lift. -/
theorem mem_orientPresHomeos_iff_hasDegPosOneLift (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ orientPresHomeos ↔ HasDegPosOneLift h :=
  (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo h).symm

/-- Conjugation by an orientation-preserving circle homeomorphism preserves
`circleRotationNumber` (Katok--Hasselblatt Proposition 11.1.3). -/
theorem circleRotationNumber_conj_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hh : h ∈ orientPresHomeos) :
    circleRotationNumber (⇑h ∘ f ∘ ⇑h.symm) = circleRotationNumber f := by
  obtain ⟨H, hHL, hHsm, hHper⟩ := (mem_orientPresHomeos_iff_hasDegPosOneLift h).mp hh
  let F : CircleDeg1Lift := hf.lift
  have hFcont : Continuous F := F.continuous_iff_surjective.mpr hf.bijective_lift.2
  let Gfun : ℝ → ℝ := fun x ↦ H (F (H.symm x))
  have hGcont : Continuous Gfun := H.continuous.comp (hFcont.comp H.symm.continuous)
  have hGmono : Monotone Gfun :=
    hHsm.monotone.comp (F.monotone.comp (fun a b hab ↦ by
      by_contra hlt
      exact (not_le_of_gt (hHsm (lt_of_not_ge hlt)))
        (by simpa only [Homeomorph.apply_symm_apply] using hab)))
  have hHsymm_per : ∀ x : ℝ, H.symm (x + 1) = H.symm x + 1 := fun x ↦
    H.injective (by rw [Homeomorph.apply_symm_apply, hHper, Homeomorph.apply_symm_apply])
  have hGper : ∀ x : ℝ, Gfun (x + 1) = Gfun x + 1 := fun x ↦ by
    dsimp only [Gfun]
    rw [hHsymm_per, F.map_add_one, hHper]
  let G : CircleDeg1Lift := ⟨⟨Gfun, hGmono⟩, hGper⟩
  have hG_bij : Bijective G := by
    refine ⟨H.injective.comp (hf.bijective_lift.1.comp H.symm.injective), ?_⟩
    exact H.surjective.comp (hf.bijective_lift.2.comp H.symm.surjective)
  have hG_toCircle : G.toCircle = ⇑h ∘ f ∘ ⇑h.symm := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [G.toCircle_coe]
    change ((H (F (H.symm x)) : ℝ) : UnitAddCircle) = h (f (h.symm (x : UnitAddCircle)))
    have hHs : ((H.symm x : ℝ) : UnitAddCircle) = h.symm (x : UnitAddCircle) := by
      apply h.injective
      rw [← hHL.semiconj (H.symm x), Homeomorph.apply_symm_apply, h.apply_symm_apply]
    rw [hHL.semiconj, ← F.toCircle_coe, hf.toCircle_lift, hHs]
  let H_lift : CircleDeg1Lift := ⟨⟨H, hHsm.monotone⟩, hHper⟩
  have hsem_lift : Semiconj H_lift F G := fun x ↦ by
    change H (F x) = H (F (H.symm (H x)))
    rw [H.symm_apply_apply]
  have ht_eq : G.translationNumber = F.translationNumber :=
    (H_lift.translationNumber_eq_of_semiconj hsem_lift).symm
  rw [← hG_toCircle, G.circleRotationNumber_toCircle hG_bij, ht_eq]
  nth_rw 1 [← hf.toCircle_lift]
  exact (F.circleRotationNumber_toCircle hf.bijective_lift).symm

/-- **Lemma 2.2 (`lem:ConjRot`)**: if two circle homeomorphisms $h_1, h_2$ both conjugate $S$ to
an irrational rotation `circleRotation α`, then $h_1 = R_\beta \circ h_2$ for some $\beta \in
\mathbb{R}$, and in particular there is at most one conjugacy fixing $0$. -/
theorem exists_rot_comp_of_conj_irrational_rotation
    {S : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hconj₁ : ⇑h₁ ∘ S ∘ ⇑h₁.symm = circleRotation α)
    (hconj₂ : ⇑h₂ ∘ S ∘ ⇑h₂.symm = circleRotation α) :
    (∃ β : ℝ, ⇑h₁ = circleRotation β ∘ ⇑h₂) ∧
      (h₁ 0 = 0 → h₂ 0 = 0 → h₁ = h₂) := by
  have hsem₁ : Semiconj h₁ S (circleRotation α) :=
    (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := h₁) (f := S)
      (g := circleRotation α)).mpr hconj₁.symm
  have hsem₂ : Semiconj h₂ S (circleRotation α) :=
    (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := h₂) (f := S)
      (g := circleRotation α)).mpr hconj₂.symm
  refine ⟨?_, fun h0₁ h0₂ ↦ conj_irrational_rotation_unique_of_map_zero hα hsem₁ hsem₂ h0₁ h0₂⟩
  obtain ⟨β, -, hcomp⟩ := exists_circleRotation_comp_eq_of_semiconj_irrational hα hsem₁ hsem₂
  refine ⟨β, funext fun x ↦ ?_⟩
  have hx := congrFun hcomp (h₂ x)
  simpa only [comp_apply, h₂.symm_apply_apply] using hx

/-- Existence and uniqueness of an orientation-preserving basepoint-fixing conjugacy between two
circle maps conjugate to an irrational rotation (`lem:ConjUniq`). -/
theorem existsUnique_orientPres_conj_of_conj_irrational_rotation
    {S T : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {hS hT : UnitAddCircle ≃ₜ UnitAddCircle} (hhS : hS ∈ orientPresHomeos)
    (hhT : hT ∈ orientPresHomeos) (hconjS : ⇑hS ∘ S ∘ ⇑hS.symm = circleRotation α)
    (hconjT : ⇑hT ∘ T ∘ ⇑hT.symm = circleRotation α) :
    ∃! g : UnitAddCircle ≃ₜ UnitAddCircle,
      g ∈ orientPresHomeos ∧ ⇑g ∘ S ∘ ⇑g.symm = T ∧ g 0 = 0 := by
  obtain ⟨g₀, ⟨hg₀_eq, hg₀_zero⟩, huniq⟩ :=
    existsUnique_conj_comp_symm_of_conj_irrational_rotation hα hconjS hconjT
  have hg₀_mem : g₀ ∈ orientPresHomeos := by
    let c : UnitAddCircle := hT 0 - hS 0
    let g₁ : UnitAddCircle ≃ₜ UnitAddCircle := (hS.trans (Homeomorph.addLeft c)).trans hT.symm
    have hg₁_mem : g₁ ∈ orientPresHomeos := by
      rw [mem_orientPresHomeos_iff_hasDegPosOneLift] at hhS hhT ⊢
      have hadd : HasDegPosOneLift (Homeomorph.addLeft c) := by
        rw [hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo]
        exact isOrientationPreservingCircleHomeo_addLeft c
      exact hasDegPosOneLift_trans (hasDegPosOneLift_trans hhS hadd) (hasDegPosOneLift_symm hhT)
    have hg₁_zero : g₁ 0 = 0 := by
      simp only [g₁, c, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
      rw [sub_add_cancel, hT.symm_apply_apply]
    have hg₁_eq : ⇑g₁ ∘ S ∘ ⇑g₁.symm = T := by
      ext x
      apply hT.injective
      have hS_sem : Semiconj hS S (circleRotation α) :=
        (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := hS) (f := S)
          (g := circleRotation α)).mpr hconjS.symm
      have hT_sem : Semiconj hT T (circleRotation α) :=
        (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := hT) (f := T)
          (g := circleRotation α)).mpr hconjT.symm
      have hadd_symm : ∀ y : UnitAddCircle, (Homeomorph.addLeft c).symm y = -c + y := fun y ↦
        (Homeomorph.addLeft c).injective (by simp)
      simp only [g₁, comp_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
        Homeomorph.symm_symm, hadd_symm, Homeomorph.coe_addLeft]
      rw [hT.apply_symm_apply, hS_sem.eq, hS.apply_symm_apply, hT_sem.eq x]
      simp only [circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft]
      abel
    have heq : g₁ = g₀ := huniq g₁ ⟨hg₁_eq, hg₁_zero⟩
    rwa [← heq]
  exact ⟨g₀, ⟨hg₀_mem, hg₀_eq, hg₀_zero⟩, fun g ⟨_, h1, h2⟩ ↦ huniq g ⟨h1, h2⟩⟩

/-- Orientation-preserving circle homeomorphisms that are $\beta$-Hölder continuous
($\mathcal{H}^{0+\beta}$). -/
def holderOrientPresHomeos (β : ℝ) : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  { h | IsOrientationPreservingCircleHomeo h ∧ ∃ C : ℝ≥0, HolderWith C β.toNNReal h }

/-- Definitional equality for `holderOrientPresHomeos`. -/
lemma holderOrientPresHomeos_def (β : ℝ) :
    holderOrientPresHomeos β = { h : UnitAddCircle ≃ₜ UnitAddCircle |
      IsOrientationPreservingCircleHomeo h ∧ ∃ C : ℝ≥0, HolderWith C β.toNNReal h } := by
  unfold holderOrientPresHomeos; rfl

/-- Membership characterization for `holderOrientPresHomeos`. -/
@[simp] theorem mem_holderOrientPresHomeos_iff (β : ℝ) (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ holderOrientPresHomeos β ↔
      IsOrientationPreservingCircleHomeo h ∧ ∃ C : ℝ≥0, HolderWith C β.toNNReal h :=
  Iff.rfl

/-- Orientation-preserving circle homeomorphisms $h$ such that both $h$ and $h^{-1}$ are
$\beta$-Hölder continuous. -/
def biHolderOrientPresHomeos (β : ℝ) : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  { h ∈ holderOrientPresHomeos β | h.symm ∈ holderOrientPresHomeos β }

/-- Definitional equality for `biHolderOrientPresHomeos`. -/
lemma biHolderOrientPresHomeos_def (β : ℝ) :
    biHolderOrientPresHomeos β =
      { h ∈ holderOrientPresHomeos β | h.symm ∈ holderOrientPresHomeos β } := by
  unfold biHolderOrientPresHomeos; rfl

/-- Membership characterization for `biHolderOrientPresHomeos`. -/
@[simp] theorem mem_biHolderOrientPresHomeos_iff (β : ℝ) (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ biHolderOrientPresHomeos β ↔
      h ∈ holderOrientPresHomeos β ∧ h.symm ∈ holderOrientPresHomeos β :=
  Iff.rfl

/-- Orientation-preserving circle homeomorphisms that are bi-$\beta$-Hölder for some
$\beta \in (0, 1)$. -/
def biHolderUnionOrientPresHomeos : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  { h | ∃ d ∈ Ioo (0 : ℝ) 1, h ∈ biHolderOrientPresHomeos d }

/-- Definitional equality for `biHolderUnionOrientPresHomeos`. -/
lemma biHolderUnionOrientPresHomeos_def :
    biHolderUnionOrientPresHomeos =
      { h : UnitAddCircle ≃ₜ UnitAddCircle |
        ∃ d ∈ Ioo (0 : ℝ) 1, h ∈ biHolderOrientPresHomeos d } := by
  unfold biHolderUnionOrientPresHomeos; rfl

/-- Membership characterization for `biHolderUnionOrientPresHomeos`. -/
@[simp] theorem mem_biHolderUnionOrientPresHomeos_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ biHolderUnionOrientPresHomeos ↔
      ∃ d ∈ Ioo (0 : ℝ) 1, h ∈ biHolderOrientPresHomeos d :=
  Iff.rfl

/-- Orientation-preserving $C^k$ circle diffeomorphisms $\mathcal{H}^k$ for
$k \in \mathbb{N} \cup \{\infty, \omega\}$. -/
def ckOrientPresDiffeos (k : ℕ∞ω) : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  { h | IsOrientationPreservingCircleHomeo h ∧
    ∃ d : TauCeti.Diff 𝓘(ℝ) UnitAddCircle k, d.toHomeomorph = h }

/-- Definitional equality for `ckOrientPresDiffeos`. -/
lemma ckOrientPresDiffeos_def (k : ℕ∞ω) :
    ckOrientPresDiffeos k = { h : UnitAddCircle ≃ₜ UnitAddCircle |
      IsOrientationPreservingCircleHomeo h ∧
        ∃ d : TauCeti.Diff 𝓘(ℝ) UnitAddCircle k, d.toHomeomorph = h } := by
  unfold ckOrientPresDiffeos; rfl

/-- Membership characterization for `ckOrientPresDiffeos`. -/
@[simp] theorem mem_ckOrientPresDiffeos_iff (k : ℕ∞ω) (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ ckOrientPresDiffeos k ↔
      IsOrientationPreservingCircleHomeo h ∧
        ∃ d : TauCeti.Diff 𝓘(ℝ) UnitAddCircle k, d.toHomeomorph = h :=
  Iff.rfl

/-- `ckOrientPresDiffeos` is antitone in the regularity order `k`. -/
theorem ckOrientPresDiffeos_mono {k₁ k₂ : ℕ∞ω} (hk : k₁ ≤ k₂) :
    ckOrientPresDiffeos k₂ ⊆ ckOrientPresDiffeos k₁ := by
  rintro h ⟨hor, d, rfl⟩
  refine ⟨hor, ⟨d.toEquiv, d.contMDiff_toFun.of_le hk, d.contMDiff_invFun.of_le hk⟩, ?_⟩
  ext x; rfl

/-- At $k = 0$, $\mathcal{H}^0$ coincides with $\mathcal{H}$ (`orientPresHomeos`). -/
theorem ckOrientPresDiffeos_zero : ckOrientPresDiffeos 0 = orientPresHomeos := by
  ext h
  simp only [mem_ckOrientPresDiffeos_iff, mem_orientPresHomeos_iff, and_iff_left_iff_imp]
  intro _
  refine ⟨⟨h.toEquiv, contMDiff_zero_iff.mpr h.continuous,
    contMDiff_zero_iff.mpr h.symm.continuous⟩, ?_⟩
  ext x; rfl

/-- Orientation-preserving $C^{k+\beta}$ circle diffeomorphisms $\mathcal{H}^{k+\beta}$:
for $k = 0$ this is $\mathcal{H}^{0+\beta}$, and for $k \ge 1$ these are elements of
$\mathcal{H}^k$ admitting a $C^k$ degree-$+1$ lift with strictly positive derivative and
$\beta$-Hölder $k$-th derivative. -/
def ckHolderOrientPresDiffeos (k : ℕ) (β : ℝ) : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  match k with
  | 0 => holderOrientPresHomeos β
  | k + 1 =>
      { h | h ∈ ckOrientPresDiffeos (k + 1) ∧
        ∃ (H : ℝ → ℝ) (C : ℝ≥0), IsCircleMapLift H h ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
          ContDiff ℝ (k + 1) H ∧ (∀ x : ℝ, 0 < deriv H x) ∧
          HolderWith C β.toNNReal (iteratedDeriv (k + 1) H) }

/-- At $k = 0$, `ckHolderOrientPresDiffeos 0 β` coincides with `holderOrientPresHomeos β`. -/
@[simp] theorem ckHolderOrientPresDiffeos_zero (β : ℝ) :
    ckHolderOrientPresDiffeos 0 β = holderOrientPresHomeos β := by
  unfold ckHolderOrientPresDiffeos; rfl

/-- Membership characterization for `ckHolderOrientPresDiffeos (k + 1) β`. -/
theorem mem_ckHolderOrientPresDiffeos_succ_iff (k : ℕ) (β : ℝ)
    (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ ckHolderOrientPresDiffeos (k + 1) β ↔
      h ∈ ckOrientPresDiffeos (k + 1) ∧
        ∃ (H : ℝ → ℝ) (C : ℝ≥0), IsCircleMapLift H h ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
          ContDiff ℝ (k + 1) H ∧ (∀ x : ℝ, 0 < deriv H x) ∧
          HolderWith C β.toNNReal (iteratedDeriv (k + 1) H) :=
  Iff.rfl

/-- Smooth orientation-preserving circle diffeomorphisms $\mathcal{H}^\infty$. -/
noncomputable def smoothOrientPresDiffeos : Set (UnitAddCircle ≃ₜ UnitAddCircle) :=
  Set.range SmoothCircleDiff.toHomeomorph

/-- Definitional equality for `smoothOrientPresDiffeos`. -/
lemma smoothOrientPresDiffeos_def :
    smoothOrientPresDiffeos = Set.range SmoothCircleDiff.toHomeomorph := by
  unfold smoothOrientPresDiffeos; rfl

/-- Membership characterization for `smoothOrientPresDiffeos`. -/
@[simp] theorem mem_smoothOrientPresDiffeos_iff (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    h ∈ smoothOrientPresDiffeos ↔ ∃ f : SmoothCircleDiff, f.toHomeomorph = h :=
  Iff.rfl

/-- At $k = \infty$, $\mathcal{H}^\infty$ coincides with `smoothOrientPresDiffeos`. -/
theorem ckOrientPresDiffeos_infty :
    ckOrientPresDiffeos (∞ : ℕ∞ω) = smoothOrientPresDiffeos := by
  ext h
  constructor
  · rintro ⟨hor, d, rfl⟩
    have hdeg : HasDegPosOneLift d.toHomeomorph :=
      (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo d.toHomeomorph).mpr hor
    refine ⟨⟨d, mem_orientationPreservingDiffSubgroup_iff.mpr hdeg⟩, ?_⟩
    rfl
  · rintro ⟨f, rfl⟩
    exact ⟨f.isOrientationPreserving, f.toDiff, rfl⟩

/-- Predicate expressing that a regularity class $\mathcal{D}$ lies between Hölder and $C^\infty$:
$\mathcal{H}^\infty \subseteq \mathcal{D} \subseteq \mathcal{H}$ and every $h \in \mathcal{D}$ is
$\beta$-Hölder continuous for some $\beta \in (0, 1)$. -/
def IsRegularityFromHolderToSmooth (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) : Prop :=
  D ⊆ orientPresHomeos ∧ smoothOrientPresDiffeos ⊆ D ∧
    ∀ h ∈ D, ∃ d : ℝ, 0 < d ∧ d < 1 ∧ h ∈ holderOrientPresHomeos d

/-- Definitional equality for `IsRegularityFromHolderToSmooth`. -/
lemma isRegularityFromHolderToSmooth_def (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsRegularityFromHolderToSmooth D =
      (D ⊆ orientPresHomeos ∧ smoothOrientPresDiffeos ⊆ D ∧
        ∀ h ∈ D, ∃ d : ℝ, 0 < d ∧ d < 1 ∧ h ∈ holderOrientPresHomeos d) := by
  unfold IsRegularityFromHolderToSmooth; rfl

/-- Unfolding equivalence for `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_iff (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsRegularityFromHolderToSmooth D ↔
      D ⊆ orientPresHomeos ∧ smoothOrientPresDiffeos ⊆ D ∧
        ∀ h ∈ D, ∃ d : ℝ, 0 < d ∧ d < 1 ∧ h ∈ holderOrientPresHomeos d :=
  Iff.rfl

private lemma periodic_one_add_int {g : ℝ → ℝ} (hg : Function.Periodic g 1) (t : ℝ) (k : ℤ) :
    g (t + k) = g t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hg (t + (m : ℤ)), ih]
  | pred m ih =>
    have h1 := hg (t + (-(m : ℤ) - 1 : ℤ))
    have heq : t + (-(m : ℤ) - 1 : ℤ) + 1 = t + (-(m : ℤ) : ℤ) := by push_cast; ring
    rw [heq, ih] at h1
    simpa [Int.cast_sub, Int.cast_neg, add_assoc] using h1.symm

private lemma periodic_bounded_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g 1) : ∃ M : ℝ≥0, ∀ x : ℝ, ‖g x‖ ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hg.abs.continuousOn
  refine ⟨‖g x₀‖₊, fun x ↦ ?_⟩
  have hx : x = Int.fract x + ((⌊x⌋ : ℤ) : ℝ) := by rw [Int.fract]; ring
  have hgx : g x = g (Int.fract x) := by
    nth_rw 1 [hx]
    exact periodic_one_add_int hper (Int.fract x) ⌊x⌋
  rw [Real.norm_eq_abs, hgx, coe_nnNorm, Real.norm_eq_abs]
  exact hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma lipschitzWith_of_periodic_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : ∃ L : ℝ≥0, LipschitzWith L F := by
  have hderiv_cont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hderiv_per : Function.Periodic (deriv F) 1 := by
    simpa only [iteratedDeriv_one] using periodic_iteratedDeriv_of_add_const hper le_rfl
  obtain ⟨L, hL⟩ := periodic_bounded_of_continuous hderiv_cont hderiv_per
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  exact ⟨L, lipschitzWith_of_nnNorm_deriv_le hdiff
    fun x ↦ NNReal.coe_le_coe.mp (by simpa only [coe_nnNorm] using hL x)⟩

private lemma lipschitzWith_circle_of_lift {h : UnitAddCircle → UnitAddCircle} {F : ℝ → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L F)
    (hFlift : ∀ x : ℝ, h (x : UnitAddCircle) = (F x : UnitAddCircle)) :
    LipschitzWith L h := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z₂
  let x : ℝ := circleNearestLift y z₁
  have hx_coe : (x : UnitAddCircle) = z₁ := coe_circleNearestLift y z₁
  have hdist : dist x y = dist z₁ (y : UnitAddCircle) := dist_circleNearestLift_self y z₁
  nth_rw 1 [← hx_coe]
  rw [hFlift x, hFlift y, ← hdist]
  calc dist (F x : UnitAddCircle) (F y : UnitAddCircle)
      = ‖((F x - F y : ℝ) : UnitAddCircle)‖ := by rw [dist_eq_norm, AddCircle.coe_sub]
    _ ≤ |F x - F y + (0 : ℤ)| := UnitAddCircle.norm_coe_le_abs_add_int (F x - F y) 0
    _ = dist (F x) (F y) := by simp [Real.dist_eq]
    _ ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y

private lemma holderWith_of_lipschitzWith_circle {h : UnitAddCircle → UnitAddCircle} {L : ℝ≥0}
    (hh : LipschitzWith L h) {d : ℝ} (hd1 : d ≤ 1) :
    HolderWith L d.toNNReal h := by
  have hbdd : ∀ x y : UnitAddCircle, edist x y ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun x y ↦ by
    rw [edist_dist, ENNReal.coe_one, ENNReal.ofReal_le_one, dist_eq_norm]
    have h1 : ‖x - y‖ ≤ |1| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
    norm_num at h1; linarith
  have hd_le : d.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hd1)
  have hhold := hh.holderWith.of_le hbdd hd_le
  simpa using hhold

private lemma smoothCircleDiff_mem_holder {f : SmoothCircleDiff} {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) : f.toHomeomorph ∈ holderOrientPresHomeos d := by
  refine ⟨f.isOrientationPreserving, ?_⟩
  obtain ⟨L, hLF⟩ := lipschitzWith_of_periodic_deriv
    (f.contDiff_normalizedLift.of_le (WithTop.coe_le_coe.mpr le_top)) f.normalizedLift_add_one
  have hLh : LipschitzWith L f.toHomeomorph :=
    lipschitzWith_circle_of_lift hLF fun x ↦ (f.coe_normalizedLift x).symm
  exact ⟨L, holderWith_of_lipschitzWith_circle hLh hd.2.le⟩

/-- $\mathcal{H}^\infty$ satisfies `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_smoothOrientPresDiffeos :
    IsRegularityFromHolderToSmooth smoothOrientPresDiffeos := by
  refine ⟨?_, Subset.rfl, ?_⟩
  · rintro h ⟨f, rfl⟩
    exact f.isOrientationPreserving
  · rintro h ⟨f, rfl⟩
    exact ⟨1 / 2, by norm_num, by norm_num, smoothCircleDiff_mem_holder ⟨by norm_num, by norm_num⟩⟩

/-- For $1 \le k \le \infty$, $\mathcal{H}^k$ satisfies `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_ckOrientPresDiffeos {k : ℕ∞ω} (hk1 : 1 ≤ k)
    (hk_le : k ≤ (∞ : ℕ∞ω)) : IsRegularityFromHolderToSmooth (ckOrientPresDiffeos k) := by
  refine ⟨fun _ hh ↦ hh.1, ?_, ?_⟩
  · rw [← ckOrientPresDiffeos_infty]
    exact ckOrientPresDiffeos_mono hk_le
  · rintro h ⟨hor, d, rfl⟩
    have hkne : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞ω) < 1) hk1)
    obtain ⟨F, hFk, hFlift, hcases⟩ := Diffeomorph.exists_addCircle_lift d hkne
    have hFper : ∀ x : ℝ, F (x + 1) = F x + 1 := by
      rcases hcases with ⟨hper, _⟩ | ⟨hper, _⟩
      · exact hper
      · exfalso
        have hdeg : HasDegPosOneLift d.toHomeomorph :=
          (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo d.toHomeomorph).mpr hor
        obtain ⟨H, hHL, _, hHper⟩ := hdeg
        have hFL : IsCircleMapLift F d.toHomeomorph := ⟨hFk.continuous, fun x ↦ (hFlift x).symm⟩
        have hdeg_eq : circleLiftDegree F = circleLiftDegree H :=
          hFL.circleLiftDegree_eq_of_isCircleMapLift hHL
        have hdeg_F : circleLiftDegree F = -1 :=
          (eq_circleLiftDegree_of_map_add_one (d := -1) fun x ↦ by
            simpa [sub_eq_add_neg] using hper x).symm
        have hdeg_H : circleLiftDegree H = 1 :=
          (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simpa using hHper x).symm
        omega
    obtain ⟨L, hLF⟩ := lipschitzWith_of_periodic_deriv (hFk.of_le hk1) hFper
    have hLd : LipschitzWith L d.toHomeomorph :=
      lipschitzWith_circle_of_lift hLF fun x ↦ hFlift x
    exact ⟨1 / 2, by norm_num, by norm_num, hor, L,
      holderWith_of_lipschitzWith_circle hLd (by norm_num)⟩

/-- For every natural $k \ge 1$, $\mathcal{H}^k$ satisfies `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_ckNatOrientPresDiffeos {k : ℕ} (hk : 1 ≤ k) :
    IsRegularityFromHolderToSmooth (ckOrientPresDiffeos k) :=
  isRegularityFromHolderToSmooth_ckOrientPresDiffeos (by exact_mod_cast hk)
    (WithTop.coe_le_coe.mpr le_top)

/-- For $\beta \in (0, 1)$, $\mathcal{H}^{0+\beta}$ satisfies `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_holderOrientPresHomeos {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    IsRegularityFromHolderToSmooth (holderOrientPresHomeos β) := by
  refine ⟨fun _ hh ↦ hh.1, ?_, fun h hh ↦ ⟨β, hβ.1, hβ.2, hh⟩⟩
  rintro h ⟨f, rfl⟩
  exact smoothCircleDiff_mem_holder hβ

/-- For $\beta \in (0, 1)$, bi-$\beta$-Hölder orientation-preserving homeomorphisms satisfy
`IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_biHolderOrientPresHomeos {β : ℝ} (hβ : β ∈ Ioo 0 1) :
    IsRegularityFromHolderToSmooth (biHolderOrientPresHomeos β) := by
  refine ⟨fun _ hh ↦ hh.1.1, ?_, fun h hh ↦ ⟨β, hβ.1, hβ.2, hh.1⟩⟩
  rintro h ⟨f, rfl⟩
  refine ⟨smoothCircleDiff_mem_holder hβ, ?_⟩
  have hsymm : f.toHomeomorph.symm = f⁻¹.toHomeomorph := by ext x; rfl
  rw [hsymm]
  exact smoothCircleDiff_mem_holder hβ

/-- The union over $\beta \in (0, 1)$ of bi-$\beta$-Hölder orientation-preserving circle
homeomorphisms satisfies `IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_biHolderUnionOrientPresHomeos :
    IsRegularityFromHolderToSmooth biHolderUnionOrientPresHomeos := by
  refine ⟨?_, ?_, ?_⟩
  · rintro h ⟨d, _, hh⟩
    exact hh.1.1
  · rintro h ⟨f, rfl⟩
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      (isRegularityFromHolderToSmooth_biHolderOrientPresHomeos
        ⟨by norm_num, by norm_num⟩).2.1 ⟨f, rfl⟩⟩
  · rintro h ⟨d, hd, hh⟩
    exact ⟨d, hd.1, hd.2, hh.1⟩

/-- For every $k \in \mathbb{N}$ and $\beta \in (0, 1)$, $\mathcal{H}^{k+\beta}$ satisfies
`IsRegularityFromHolderToSmooth`. -/
theorem isRegularityFromHolderToSmooth_ckHolderOrientPresDiffeos (k : ℕ) {β : ℝ}
    (hβ : β ∈ Ioo 0 1) : IsRegularityFromHolderToSmooth (ckHolderOrientPresDiffeos k β) := by
  cases k with
  | zero =>
    rw [ckHolderOrientPresDiffeos_zero]
    exact isRegularityFromHolderToSmooth_holderOrientPresHomeos hβ
  | succ k =>
    have hck := isRegularityFromHolderToSmooth_ckNatOrientPresDiffeos (k := k + 1) (Nat.succ_pos k)
    refine ⟨fun h hh ↦ hck.1 hh.1, ?_, fun h hh ↦ hck.2.2 h hh.1⟩
    rintro h ⟨f, rfl⟩
    refine ⟨hck.2.1 ⟨f, rfl⟩, f.normalizedLift, ?_⟩
    have hFk1 : ContDiff ℝ (k + 1 : ℕ∞ω) f.normalizedLift :=
      f.contDiff_normalizedLift.of_le (WithTop.coe_le_coe.mpr le_top)
    have hg_cont : Continuous (iteratedDeriv (k + 1) f.normalizedLift) :=
      f.contDiff_normalizedLift.continuous_iteratedDeriv (k + 1)
        (WithTop.coe_le_coe.mpr le_top)
    have hg_per : Function.Periodic (iteratedDeriv (k + 1) f.normalizedLift) 1 :=
      periodic_iteratedDeriv_of_add_const f.normalizedLift_add_one (Nat.succ_pos k)
    obtain ⟨M, hM⟩ := periodic_bounded_of_continuous hg_cont hg_per
    have hg_diff : Differentiable ℝ (iteratedDeriv (k + 1) f.normalizedLift) :=
      f.contDiff_normalizedLift.differentiable_iteratedDeriv (k + 1)
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k + 1)))
    have hg'_cont : Continuous (deriv (iteratedDeriv (k + 1) f.normalizedLift)) := by
      rw [← iteratedDeriv_succ]
      exact f.contDiff_normalizedLift.continuous_iteratedDeriv (k + 2)
        (WithTop.coe_le_coe.mpr le_top)
    have hg'_per : Function.Periodic (deriv (iteratedDeriv (k + 1) f.normalizedLift)) 1 := by
      rw [← iteratedDeriv_succ]
      exact periodic_iteratedDeriv_of_add_const f.normalizedLift_add_one (by omega)
    obtain ⟨L, hL⟩ := periodic_bounded_of_continuous hg'_cont hg'_per
    have hLip : LipschitzWith L (iteratedDeriv (k + 1) f.normalizedLift) :=
      lipschitzWith_of_nnNorm_deriv_le hg_diff
        fun x ↦ NNReal.coe_le_coe.mp (by simpa only [coe_nnNorm] using hL x)
    have hHoldOn := (hLip.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le (fun x _ ↦ hM x)
      (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hβ.2.le))
    refine ⟨L + 2 * M, f.isCircleDeg1MapLift_normalizedLift.1, f.normalizedLift_add_one,
      hFk1, f.deriv_normalizedLift_pos, holderOnWith_univ.mp hHoldOn⟩

/-- Two smooth circle diffeomorphisms $S, T \in \mathcal{H}^\infty$ are $\mathcal{D}$-conjugate
when $h \circ T \circ h^{-1} = S$ for some $h \in \mathcal{D}$. -/
def AreConjugateIn (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) (S T : SmoothCircleDiff) : Prop :=
  ∃ h ∈ D, ⇑h ∘ ⇑T ∘ ⇑h.symm = ⇑S

/-- Definitional equality for `AreConjugateIn`. -/
lemma areConjugateIn_def (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) (S T : SmoothCircleDiff) :
    AreConjugateIn D S T = (∃ h ∈ D, ⇑h ∘ ⇑T ∘ ⇑h.symm = ⇑S) := by
  unfold AreConjugateIn; rfl

/-- Unfolding equivalence for `AreConjugateIn`. -/
theorem areConjugateIn_iff (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) (S T : SmoothCircleDiff) :
    AreConjugateIn D S T ↔ ∃ h ∈ D, ⇑h ∘ ⇑T ∘ ⇑h.symm = ⇑S :=
  Iff.rfl

/-- Monotonicity of `AreConjugateIn` with respect to inclusion of regularity classes. -/
theorem areConjugateIn_mono {D₁ D₂ : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hsub : D₁ ⊆ D₂)
    {S T : SmoothCircleDiff} (h : AreConjugateIn D₁ S T) : AreConjugateIn D₂ S T :=
  let ⟨g, hg, heq⟩ := h
  ⟨g, hsub hg, heq⟩

/-- Predicate expressing that $\mathcal{D}$ is a subgroup of circle homeomorphisms (so that
$\mathcal{D}$-conjugacy is an equivalence relation). -/
def IsConjugacyGroup (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) : Prop :=
  Homeomorph.refl _ ∈ D ∧ (∀ h ∈ D, h.symm ∈ D) ∧ (∀ h₁ ∈ D, ∀ h₂ ∈ D, h₂.trans h₁ ∈ D)

/-- Definitional equality for `IsConjugacyGroup`. -/
lemma isConjugacyGroup_def (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsConjugacyGroup D =
      (Homeomorph.refl _ ∈ D ∧ (∀ h ∈ D, h.symm ∈ D) ∧
        (∀ h₁ ∈ D, ∀ h₂ ∈ D, h₂.trans h₁ ∈ D)) := by
  unfold IsConjugacyGroup; rfl

/-- Unfolding equivalence for `IsConjugacyGroup`. -/
theorem isConjugacyGroup_iff (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsConjugacyGroup D ↔
      Homeomorph.refl _ ∈ D ∧ (∀ h ∈ D, h.symm ∈ D) ∧
        (∀ h₁ ∈ D, ∀ h₂ ∈ D, h₂.trans h₁ ∈ D) :=
  Iff.rfl

/-- The equivalence relation $E_{\mathcal{D}}$ of $\mathcal{D}$-conjugacy on $\mathcal{H}^\infty$
when $\mathcal{D}$ is a conjugacy group. -/
def conjSetoid (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) (hD : IsConjugacyGroup D) :
    Setoid SmoothCircleDiff where
  r := AreConjugateIn D
  iseqv :=
    { refl := fun S ↦ ⟨Homeomorph.refl _, hD.1, rfl⟩
      symm := fun ⟨h, hh, heq⟩ ↦ ⟨h.symm, hD.2.1 h hh, by
        ext x
        simp only [comp_apply, Homeomorph.symm_symm]
        rw [← heq]
        simp only [comp_apply, Homeomorph.symm_apply_apply]⟩
      trans := fun ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩ ↦ ⟨h₂.trans h₁, hD.2.2 h₁ hh₁ h₂ hh₂, by
        ext x
        simp only [comp_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
        rw [← heq₁, ← heq₂]
        rfl⟩ }

/-- Characterization of equivalence in `conjSetoid D hD`. -/
theorem conjSetoid_iff {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hD : IsConjugacyGroup D)
    (S T : SmoothCircleDiff) : (conjSetoid D hD).r S T ↔ AreConjugateIn D S T :=
  Iff.rfl

/-- `orientPresHomeos` is a conjugacy group. -/
theorem isConjugacyGroup_orientPresHomeos : IsConjugacyGroup orientPresHomeos := by
  refine ⟨?_, fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  · rw [mem_orientPresHomeos_iff_hasDegPosOneLift]
    exact hasDegPosOneLift_refl
  · rw [mem_orientPresHomeos_iff_hasDegPosOneLift] at hh ⊢
    exact hasDegPosOneLift_symm hh
  · rw [mem_orientPresHomeos_iff_hasDegPosOneLift] at hh₁ hh₂ ⊢
    exact hasDegPosOneLift_trans hh₂ hh₁

/-- `ckOrientPresDiffeos k` is a conjugacy group for every
$k \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem isConjugacyGroup_ckOrientPresDiffeos (k : ℕ∞ω) :
    IsConjugacyGroup (ckOrientPresDiffeos k) := by
  refine ⟨?_, fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  · exact ⟨isConjugacyGroup_orientPresHomeos.1, Diffeomorph.refl 𝓘(ℝ) UnitAddCircle k,
      by ext x; rfl⟩
  · obtain ⟨hor, d, rfl⟩ := hh
    exact ⟨isConjugacyGroup_orientPresHomeos.2.1 _ hor, d.symm, d.symm_toHomeomorph⟩
  · obtain ⟨hor₁, d₁, rfl⟩ := hh₁
    obtain ⟨hor₂, d₂, rfl⟩ := hh₂
    exact ⟨isConjugacyGroup_orientPresHomeos.2.2 _ hor₁ _ hor₂, d₂.trans d₁, by ext x; rfl⟩

/-- `smoothOrientPresDiffeos` is a conjugacy group. -/
theorem isConjugacyGroup_smoothOrientPresDiffeos :
    IsConjugacyGroup smoothOrientPresDiffeos := by
  rw [← ckOrientPresDiffeos_infty]
  exact isConjugacyGroup_ckOrientPresDiffeos (∞ : ℕ∞ω)

/-- `biHolderUnionOrientPresHomeos` is a conjugacy group. -/
theorem isConjugacyGroup_biHolderUnionOrientPresHomeos :
    IsConjugacyGroup biHolderUnionOrientPresHomeos := by
  refine ⟨?_, fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hid : HolderWith 1 (1 / 2 : ℝ).toNNReal (Homeomorph.refl UnitAddCircle) :=
      holderWith_of_lipschitzWith_circle LipschitzWith.id (by norm_num)
    exact ⟨⟨isConjugacyGroup_orientPresHomeos.1, 1, hid⟩,
      ⟨isConjugacyGroup_orientPresHomeos.1, 1, hid⟩⟩
  · rcases hh with ⟨d, hd, hh1, hh2⟩
    exact ⟨d, hd, hh2, by simpa using hh1⟩
  · rcases hh₁ with ⟨d₁, hd₁, ⟨ho₁, C₁, hC₁⟩, ⟨hos₁, C₁', hC₁'⟩⟩
    rcases hh₂ with ⟨d₂, hd₂, ⟨ho₂, C₂, hC₂⟩, ⟨hos₂, C₂', hC₂'⟩⟩
    have hd_mem : d₁ * d₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hd₁.1 hd₂.1, by nlinarith [hd₁.1, hd₁.2, hd₂.1, hd₂.2]⟩
    have hmul_nn : (d₁ * d₂).toNNReal = d₁.toNNReal * d₂.toNNReal :=
      Real.toNNReal_mul hd₁.1.le
    have hmul_comm : (d₁ * d₂).toNNReal = d₂.toNNReal * d₁.toNNReal := by
      rw [hmul_nn, mul_comm]
    refine ⟨d₁ * d₂, hd_mem, ?_, ?_⟩
    · refine ⟨isConjugacyGroup_orientPresHomeos.2.2 _ ho₁ _ ho₂,
        C₁ * C₂ ^ (d₁.toNNReal : ℝ), ?_⟩
      rw [hmul_nn]
      exact hC₁.comp hC₂
    · refine ⟨isConjugacyGroup_orientPresHomeos.2.1 _
        (isConjugacyGroup_orientPresHomeos.2.2 _ ho₁ _ ho₂),
        C₂' * C₁' ^ (d₂.toNNReal : ℝ), ?_⟩
      rw [hmul_comm]
      exact hC₂'.comp hC₁'

end RegularityClasses

section HInftyAlphaSpace

/-- Scoped Borel measurable space on `SmoothCircleDiff`. -/
noncomputable scoped instance instMeasurableSpaceSmoothCircleDiff :
    MeasurableSpace SmoothCircleDiff :=
  borel SmoothCircleDiff

/-- `SmoothCircleDiff` carries its Borel $\sigma$-algebra. -/
scoped instance instBorelSpaceSmoothCircleDiff :
    BorelSpace SmoothCircleDiff :=
  ⟨rfl⟩

/-- The space $\mathcal{H}^\infty_\alpha$ of orientation-preserving $C^\infty$ circle
diffeomorphisms with rotation number $\alpha \bmod 1$. -/
abbrev HInftyAlpha (α : ℝ) : Type :=
  { f : SmoothCircleDiff // circleRotationNumber f = Int.fract α }

/-- $\mathcal{H}^\infty_\alpha$ is a closed subset of the Polish space `SmoothCircleDiff`. -/
theorem isClosed_hInftyAlpha (α : ℝ) :
    IsClosed { f : SmoothCircleDiff | circleRotationNumber f = Int.fract α } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hunif : TendstoUniformly (fun n ↦ (u n : UnitAddCircle → UnitAddCircle))
      (f : UnitAddCircle → UnitAddCircle) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht0 := (tendsto_iff_forall_ckDist_tendsto.mp hlim) 0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hdist : dist (u n x) (f x) < ε := by
      calc dist (u n x) (f x) ≤ c0Dist (u n) f := dist_le_c0Dist (u n) f x
        _ ≤ ckDiffSeminorm 0 (u n) f := c0Dist_le_ckDiffSeminorm 0 (u n) f
        _ ≤ ckDist 0 (u n) f := ckDiffSeminorm_le_ckDist 0 (u n) f
        _ < ε := by
            simpa [Real.dist_eq, sub_zero, abs_of_nonneg (ckDist_nonneg 0 (u n) f)] using hN n hn
    rwa [dist_comm]
  exact circleRotationNumber_eq_of_tendsto_uniform
    (fun n ↦ (u n).isOrientationPreserving) f.isOrientationPreserving hunif hu

/-- $\mathcal{H}^\infty_\alpha$ is a Polish space under its subspace topology. -/
theorem polishSpace_hInftyAlpha (α : ℝ) : PolishSpace (HInftyAlpha α) :=
  (isClosed_hInftyAlpha α).polishSpace

/-- $\mathcal{H}^\infty_\alpha$ is second-countable. -/
theorem secondCountableTopology_hInftyAlpha (α : ℝ) :
    SecondCountableTopology (HInftyAlpha α) :=
  inferInstance

/-- $\mathcal{H}^\infty_\alpha$ carries its Borel $\sigma$-algebra. -/
theorem borelSpace_hInftyAlpha (α : ℝ) : BorelSpace (HInftyAlpha α) :=
  inferInstance

private noncomputable def bumpShiftLift (θ₀ t x : ℝ) : ℝ :=
  x + t * (Real.sin (2 * Real.pi * (x + θ₀)) - Real.sin (2 * Real.pi * θ₀))

private lemma contDiff_bumpShiftLift (θ₀ t : ℝ) : ContDiff ℝ ∞ (bumpShiftLift θ₀ t) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * Real.pi * (x + θ₀)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  exact contDiff_id.add (contDiff_const.mul (h1.sin.sub contDiff_const))

private lemma bumpShiftLift_add_one (θ₀ t x : ℝ) :
    bumpShiftLift θ₀ t (x + 1) = bumpShiftLift θ₀ t x + 1 := by
  dsimp only [bumpShiftLift]
  have hsin : Real.sin (2 * Real.pi * (x + 1 + θ₀)) = Real.sin (2 * Real.pi * (x + θ₀)) := by
    rw [show 2 * Real.pi * (x + 1 + θ₀) = 2 * Real.pi * (x + θ₀) + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi _
  rw [hsin]; ring

private lemma deriv_bumpShiftLift_pos {θ₀ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / (4 * Real.pi)))
    (x : ℝ) : 0 < deriv (bumpShiftLift θ₀ t) x := by
  have hd : HasDerivAt (bumpShiftLift θ₀ t)
      (1 + t * (Real.cos (2 * Real.pi * (x + θ₀)) * (2 * Real.pi))) x := by
    have hinner : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (y + θ₀)) (2 * Real.pi) x := by
      simpa using ((hasDerivAt_id x).add_const θ₀).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * (y + θ₀)))
        (Real.cos (2 * Real.pi * (x + θ₀)) * (2 * Real.pi)) x := hinner.sin
    exact (hasDerivAt_id' x).add ((hsin.sub_const _).const_mul t)
  rw [hd.deriv]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * (x + θ₀)) := Real.neg_one_le_cos _
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hbound : 2 * Real.pi * t < 1 / 2 := by
    have hlt : t < 1 / (4 * Real.pi) := ht.2
    calc 2 * Real.pi * t < 2 * Real.pi * (1 / (4 * Real.pi)) :=
          mul_lt_mul_of_pos_left hlt h2pi_pos
      _ = 1 / 2 := by field_simp; ring
  have hle : -(2 * Real.pi * t) ≤ t * (Real.cos (2 * Real.pi * (x + θ₀)) * (2 * Real.pi)) := by
    have h1 : (-1 : ℝ) * (t * (2 * Real.pi)) ≤
        Real.cos (2 * Real.pi * (x + θ₀)) * (t * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right hcos (mul_pos ht.1 h2pi_pos).le
    linarith
  linarith

private lemma exists_sin_sub_ne_zero {α : ℝ} (hα : Int.fract α ≠ 0) :
    ∃ θ₀ : ℝ, Real.sin (2 * Real.pi * (α + θ₀)) - Real.sin (2 * Real.pi * θ₀) ≠ 0 := by
  by_cases hsin : Real.sin (2 * Real.pi * α) = 0
  · refine ⟨1 / 4, ?_⟩
    have h1 : Real.sin (2 * Real.pi * (α + 1 / 4)) = Real.cos (2 * Real.pi * α) := by
      rw [show 2 * Real.pi * (α + 1 / 4) = 2 * Real.pi * α + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    have h2 : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [h1, h2]
    intro hzero
    have hcos : Real.cos (2 * Real.pi * α) = 1 := sub_eq_zero.mp hzero
    have hsin_half_sq : Real.sin (Real.pi * α) ^ 2 = 0 := by
      have hdbl : Real.cos (2 * Real.pi * α) =
          Real.cos (Real.pi * α) ^ 2 - Real.sin (Real.pi * α) ^ 2 := by
        rw [show 2 * Real.pi * α = Real.pi * α + Real.pi * α by ring, Real.cos_add]
        ring
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * α)
      linarith
    have hsin_half : Real.sin (Real.pi * α) = 0 := sq_eq_zero_iff.mp hsin_half_sq
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_half
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hαk : α = k := by
      have : Real.pi * α = Real.pi * (k : ℝ) := by linarith
      exact mul_left_cancel₀ hpi this
    exact hα (by rw [hαk, Int.fract_intCast])
  · exact ⟨0, by simpa using hsin⟩

private lemma not_countable_Ioo_pi : ¬ Countable (Ioo (0 : ℝ) (1 / (4 * Real.pi))) := by
  intro h
  have hlt : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  have h1 : (Ioo (0 : ℝ) (1 / (4 * Real.pi))).Countable := Set.countable_coe_iff.mpr h
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hlt] at h1
  exact not_le_of_gt Cardinal.aleph0_lt_continuum h1

/-- For every $\alpha \in \mathbb{R}$, the space $\mathcal{H}^\infty_\alpha$ is uncountable. -/
theorem uncountable_hInftyAlpha (α : ℝ) : ¬ Countable (HInftyAlpha α) := by
  intro hcnt
  by_cases hfrac : Int.fract α = 0
  · let Φ : Ioo (0 : ℝ) (1 / (4 * Real.pi)) → HInftyAlpha α := fun t ↦
      let h := SmoothCircleDiff.ofSmoothLift (bumpShiftLift 0 t.1)
        (contDiff_bumpShiftLift 0 t.1) (bumpShiftLift_add_one 0 t.1) (deriv_bumpShiftLift_pos t.2)
      ⟨h, by
        rw [hfrac]
        let F : CircleDeg1Lift := ⟨⟨bumpShiftLift 0 t.1,
          (strictMono_of_deriv_pos (deriv_bumpShiftLift_pos t.2)).monotone⟩,
          bumpShiftLift_add_one 0 t.1⟩
        have hF_to : F.toCircle = ⇑h := by
          ext z
          induction z using QuotientAddGroup.induction_on with | H x =>
          rw [CircleDeg1Lift.toCircle_coe]
          exact (SmoothCircleDiff.ofSmoothLift_coe _ _ _ _ x).symm
        have hF0 : F 0 = 0 := by simp [F, bumpShiftLift]
        have htr : F.translationNumber = 0 := by
          simpa only [Int.cast_zero] using
            F.translationNumber_of_eq_add_int (x := 0) (m := 0) (by simp [hF0])
        have hbij : Bijective F :=
          ⟨(strictMono_of_deriv_pos (deriv_bumpShiftLift_pos t.2)).injective, by
            have hL : IsCircleMapLift F F.toCircle :=
              ⟨(contDiff_bumpShiftLift 0 t.1).continuous, fun _ ↦ rfl⟩
            exact hL.surjective_of_degree_eq_one
              (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simp).symm⟩
        rw [← hF_to, F.circleRotationNumber_toCircle hbij, htr, Int.fract_zero]⟩
    have hinj : Injective Φ := fun t₁ t₂ heq ↦ by
      have h14 := congr_arg (fun s : HInftyAlpha α ↦ s.1 ((1 / 4 : ℝ) : UnitAddCircle)) heq
      dsimp only [Φ] at h14
      rw [SmoothCircleDiff.ofSmoothLift_coe, SmoothCircleDiff.ofSmoothLift_coe] at h14
      have hval : ∀ t : ℝ, bumpShiftLift 0 t (1 / 4) = 1 / 4 + t := fun t ↦ by
        simp only [bumpShiftLift, add_zero, mul_zero, Real.sin_zero, sub_zero]
        rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
      rw [hval, hval] at h14
      obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp h14
      have hk' : t₁.1 - t₂.1 = k := by linarith
      have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
      have h1_lt : 1 / (4 * Real.pi) < 1 := by
        rw [div_lt_one hpi]
        nlinarith [Real.two_le_pi]
      have habs : |t₁.1 - t₂.1| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk' ▸ habs)
      rw [hk0, Int.cast_zero] at hk'
      ext; linarith
    exact not_countable_Ioo_pi (hinj.countable)
  · obtain ⟨θ₀, hθ₀⟩ := exists_sin_sub_ne_zero hfrac
    let c : ℝ := Real.sin (2 * Real.pi * (α + θ₀)) - Real.sin (2 * Real.pi * θ₀)
    let Φ : Ioo (0 : ℝ) (1 / (4 * Real.pi)) → HInftyAlpha α := fun t ↦
      let h := SmoothCircleDiff.ofSmoothLift (bumpShiftLift θ₀ t.1)
        (contDiff_bumpShiftLift θ₀ t.1) (bumpShiftLift_add_one θ₀ t.1)
        (deriv_bumpShiftLift_pos t.2)
      ⟨h * SmoothCircleDiff.rot α * h⁻¹, by
        have hrot : circleRotationNumber (⇑h.toHomeomorph ∘ ⇑(SmoothCircleDiff.rot α) ∘
            ⇑h.toHomeomorph.symm) = circleRotationNumber (SmoothCircleDiff.rot α) :=
          circleRotationNumber_conj_eq (SmoothCircleDiff.rot α).isOrientationPreserving
            h.isOrientationPreserving
        have hfun : (⇑h.toHomeomorph ∘ ⇑(SmoothCircleDiff.rot α) ∘ ⇑h.toHomeomorph.symm) =
            ⇑(h * SmoothCircleDiff.rot α * h⁻¹) := by
          ext x; rfl
        rw [hfun] at hrot
        rw [hrot]
        have heq_rot : (SmoothCircleDiff.rot α : UnitAddCircle → UnitAddCircle) =
            circleRotation α := by
          ext z
          induction z using QuotientAddGroup.induction_on with | H x =>
          rw [SmoothCircleDiff.rot_coe, circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft,
            AddCircle.coe_add, add_comm]
        rw [heq_rot, circleRotationNumber_circleRotation]⟩
    have hinj : Injective Φ := fun t₁ t₂ heq ↦ by
      have h0 := congr_arg (fun s : HInftyAlpha α ↦ s.1 (0 : UnitAddCircle)) heq
      dsimp only [Φ] at h0
      have heval : ∀ t : Ioo (0 : ℝ) (1 / (4 * Real.pi)),
          (let h := SmoothCircleDiff.ofSmoothLift (bumpShiftLift θ₀ t.1)
            (contDiff_bumpShiftLift θ₀ t.1) (bumpShiftLift_add_one θ₀ t.1)
            (deriv_bumpShiftLift_pos t.2);
          (h * SmoothCircleDiff.rot α * h⁻¹) (0 : UnitAddCircle)) =
            ((α + t.1 * c : ℝ) : UnitAddCircle) := fun t ↦ by
        set h := SmoothCircleDiff.ofSmoothLift (bumpShiftLift θ₀ t.1)
          (contDiff_bumpShiftLift θ₀ t.1) (bumpShiftLift_add_one θ₀ t.1)
          (deriv_bumpShiftLift_pos t.2)
        have hh0 : h (0 : UnitAddCircle) = (0 : UnitAddCircle) := by
          have hz : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
          rw [hz, SmoothCircleDiff.ofSmoothLift_coe]
          simp [bumpShiftLift]
        have hhinv0 : h⁻¹ (0 : UnitAddCircle) = (0 : UnitAddCircle) := by
          apply h.injective
          change (h * h⁻¹) (0 : UnitAddCircle) = h 0
          rw [mul_inv_cancel, SmoothCircleDiff.one_apply, hh0]
        rw [SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply, hhinv0]
        have hz : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
        rw [hz, SmoothCircleDiff.rot_coe, zero_add, SmoothCircleDiff.ofSmoothLift_coe,
          bumpShiftLift]
      rw [heval t₁, heval t₂] at h0
      obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp h0
      have hc_bdd : |c| ≤ 2 := by
        calc |c| ≤ |Real.sin (2 * Real.pi * (α + θ₀))| + |Real.sin (2 * Real.pi * θ₀)| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
      have ht_abs : |t₁.1 - t₂.1| < 1 / (4 * Real.pi) := by
        rw [abs_lt]
        exact ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
      have hprod_lt : |(t₁.1 - t₂.1) * c| < 1 := by
        rw [abs_mul]
        calc |t₁.1 - t₂.1| * |c| ≤ |t₁.1 - t₂.1| * 2 :=
              mul_le_mul_of_nonneg_left hc_bdd (abs_nonneg _)
          _ < (1 / (4 * Real.pi)) * 2 := by linarith
          _ = 1 / (2 * Real.pi) := by field_simp; ring
          _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [Real.two_le_pi]
      have hk' : (t₁.1 - t₂.1) * c = k := by linarith
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk' ▸ hprod_lt)
      have hmul0 : (t₁.1 - t₂.1) * c = 0 := by rw [hk', hk0, Int.cast_zero]
      have ht0 : t₁.1 - t₂.1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hθ₀
      ext; linarith
    exact not_countable_Ioo_pi (hinj.countable)

/-- `SmoothCircleDiff` is uncountable. -/
theorem uncountable_smoothCircleDiff : ¬ Countable SmoothCircleDiff :=
  fun _ ↦ uncountable_hInftyAlpha 0 (Subtype.coe_injective.countable)

end HInftyAlphaSpace

section DescriptiveSetTheoryAndStrategy

/-- The eventual-equality equivalence relation $E_0$ on $\{0, 1\}^\mathbb{N}$ (`ℕ → Fin 2`). -/
def eZeroSeq : Setoid (ℕ → Fin 2) :=
  Filter.germSetoid atTop (Fin 2)

/-- Definitional equality for `eZeroSeq`. -/
lemma eZeroSeq_def : eZeroSeq = Filter.germSetoid atTop (Fin 2) := by
  unfold eZeroSeq; rfl

/-- Two sequences in `ℕ → Fin 2` are `eZeroSeq`-equivalent iff they eventually agree. -/
@[simp] theorem eZeroSeq_iff {a b : ℕ → Fin 2} :
    eZeroSeq a b ↔ ∀ᶠ n in atTop, a n = b n :=
  Iff.rfl

/-- Characterization of `eZeroSeq` using strict inequality `N < n` (as in Section 2.3). -/
theorem eZeroSeq_iff_exists_gt {a b : ℕ → Fin 2} :
    eZeroSeq a b ↔ ∃ N : ℕ, ∀ n : ℕ, N < n → a n = b n := by
  rw [eZeroSeq_iff, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN n hn.le⟩
  · rintro ⟨N, hN⟩
    exact ⟨N + 1, fun n hn ↦ hN n (Nat.lt_of_succ_le hn)⟩

/-- `eZeroSeq a b` holds iff `a` and `b` differ at only finitely many indices. -/
theorem eZeroSeq_iff_finite {a b : ℕ → Fin 2} :
    eZeroSeq a b ↔ { n | a n ≠ b n }.Finite := by
  rw [eZeroSeq_iff, ← Nat.cofinite_eq_atTop, eventually_cofinite]

/-- Alias for `TauCeti.eZero` on Cantor space `ℕ → Bool`. -/
abbrev eZeroBool : Setoid (ℕ → Bool) := TauCeti.eZero

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Canonical homeomorphism between `ℕ → Bool` and `ℕ → Fin 2`. -/
def cantorBoolEquivFin2 : (ℕ → Bool) ≃ₜ (ℕ → Fin 2) :=
  Homeomorph.piCongrRight fun _ ↦ boolEquivFin2.toHomeomorphOfDiscrete

/-- Pointwise evaluation of `cantorBoolEquivFin2`. -/
@[simp] theorem cantorBoolEquivFin2_apply (a : ℕ → Bool) (n : ℕ) :
    cantorBoolEquivFin2 a n = if a n then 1 else 0 := by
  unfold cantorBoolEquivFin2 boolEquivFin2; rfl

/-- `TauCeti.eZero` on `ℕ → Bool` corresponds via `cantorBoolEquivFin2` to `eZeroSeq` on
`ℕ → Fin 2`. -/
theorem eZeroBool_iff_eZeroSeq (a b : ℕ → Bool) :
    TauCeti.eZero a b ↔ eZeroSeq (cantorBoolEquivFin2 a) (cantorBoolEquivFin2 b) := by
  simp only [TauCeti.eZero_iff, eZeroSeq_iff, cantorBoolEquivFin2_apply]
  constructor <;> intro h <;> filter_upwards [h] with n hn
  · simp [hn]
  · by_cases ha : a n <;> by_cases hb : b n <;> simp_all

/-- Continuous reduction $E \precsim_C F$ between relations on topological spaces. -/
def IsContinuousReduction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Continuous f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)

/-- Definitional equality for `IsContinuousReduction`. -/
lemma isContinuousReduction_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    IsContinuousReduction E F =
      (∃ f : X → Y, Continuous f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)) := by
  unfold IsContinuousReduction; rfl

/-- Unfolding equivalence for `IsContinuousReduction`. -/
theorem isContinuousReduction_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    IsContinuousReduction E F ↔
      ∃ f : X → Y, Continuous f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂) :=
  Iff.rfl

/-- Borel reduction $E \precsim_{\mathcal{B}} F$ between relations on measurable spaces. -/
def IsBorelReduction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)

/-- Definitional equality for `IsBorelReduction`. -/
lemma isBorelReduction_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    IsBorelReduction E F =
      (∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)) := by
  unfold IsBorelReduction; rfl

/-- Unfolding equivalence for `IsBorelReduction`. -/
theorem isBorelReduction_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) :
    IsBorelReduction E F ↔
      ∃ f : X → Y, Measurable f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂) :=
  Iff.rfl

/-- Every continuous reduction between Borel measurable spaces is a Borel reduction. -/
theorem IsContinuousReduction.toIsBorelReduction {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [BorelSpace Y] {E : X → X → Prop} {F : Y → Y → Prop}
    (h : IsContinuousReduction E F) : IsBorelReduction E F :=
  let ⟨f, hf, hiff⟩ := h
  ⟨f, hf.measurable, hiff⟩

/-- Equivalence between `IsBorelReduction` and `Setoid.BorelReducible`. -/
theorem isBorelReduction_iff_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y) :
    IsBorelReduction (fun x₁ x₂ ↦ E x₁ x₂) (fun y₁ y₂ ↦ F y₁ y₂) ↔ E.BorelReducible F :=
  Setoid.borelReducible_iff.symm

/-- Absence of a complete numerical Borel invariant for a relation $E$ on $X$: there is no Borel
function $\varphi : X \to \mathbb{R}$ such that $x E y \iff \varphi(x) = \varphi(y)$. -/
def HasNoCompleteNumericalBorelInvariant {X : Type*} [MeasurableSpace X]
    (E : X → X → Prop) : Prop :=
  ¬ ∃ φ : X → ℝ, Measurable φ ∧ ∀ x y : X, E x y ↔ φ x = φ y

/-- Definitional equality for `HasNoCompleteNumericalBorelInvariant`. -/
lemma hasNoCompleteNumericalBorelInvariant_def {X : Type*} [MeasurableSpace X]
    (E : X → X → Prop) :
    HasNoCompleteNumericalBorelInvariant E =
      (¬ ∃ φ : X → ℝ, Measurable φ ∧ ∀ x y : X, E x y ↔ φ x = φ y) := by
  unfold HasNoCompleteNumericalBorelInvariant; rfl

/-- Unfolding equivalence for `HasNoCompleteNumericalBorelInvariant`. -/
theorem hasNoCompleteNumericalBorelInvariant_iff {X : Type*} [MeasurableSpace X]
    (E : X → X → Prop) :
    HasNoCompleteNumericalBorelInvariant E ↔
      ¬ ∃ φ : X → ℝ, Measurable φ ∧ ∀ x y : X, E x y ↔ φ x = φ y :=
  Iff.rfl

private noncomputable def fairCoinMeasure : ProbabilityMeasure Bool :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false,
    ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, smul_eq_mul]
      norm_num
      exact ENNReal.inv_two_add_inv_two⟩⟩

private noncomputable def fairBernoulliProd : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ (fairCoinMeasure : Measure Bool)

private instance instIsProbabilityMeasureFairBernoulliProd :
    IsProbabilityMeasure fairBernoulliProd := by
  unfold fairBernoulliProd; infer_instance

private lemma fairCoinMeasure_singleton (b : Bool) :
    (fairCoinMeasure : Measure Bool) {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [fairCoinMeasure]

private lemma fairBernoulliProd_singleton (a : ℕ → Bool) :
    fairBernoulliProd {a} = 0 := by
  have hle : ∀ N : ℕ, fairBernoulliProd {a} ≤ (1 / 2 : ℝ≥0∞) ^ N := fun N ↦ by
    have hsub : ({a} : Set (ℕ → Bool)) ⊆ Set.pi (Finset.range N) (fun i ↦ {a i}) := by
      intro x hx i _
      simp only [mem_singleton_iff] at hx ⊢
      rw [hx]
    calc fairBernoulliProd {a}
        ≤ fairBernoulliProd (Set.pi (Finset.range N) (fun i ↦ {a i})) := measure_mono hsub
      _ = ∏ i ∈ Finset.range N, (fairCoinMeasure : Measure Bool) {a i} :=
          Measure.infinitePi_pi (fun _ : ℕ ↦ (fairCoinMeasure : Measure Bool))
            fun i _ ↦ measurableSet_singleton (a i)
      _ = ∏ _i ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun i _ ↦ fairCoinMeasure_singleton (a i)
      _ = (1 / 2 : ℝ≥0∞) ^ N := by simp
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle)

private instance instNullSingletonClassFairBernoulliProd :
    NullSingletonClass fairBernoulliProd :=
  ⟨fairBernoulliProd_singleton⟩

private lemma fairBernoulliProd_zero_or_one_of_eZero_invariant {g : (ℕ → Bool) → ℝ}
    (hg : Measurable g) (hinv : ∀ a b : ℕ → Bool, TauCeti.eZero a b → g a = g b)
    {B : Set ℝ} (hB : MeasurableSet B) :
    fairBernoulliProd (g ⁻¹' B) = 0 ∨ fairBernoulliProd (g ⁻¹' B) = 1 := by
  refine TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi fairCoinMeasure ?_
  refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex (hg hB) ?_
  intro π hπ
  ext a
  simp only [mem_preimage]
  have hez : TauCeti.eZero (TauCeti.Probability.permReindex (α := Bool) π a) a := by
    rw [TauCeti.eZero_iff_finite]
    refine hπ.subset fun n hn ↦ ?_
    intro hfix
    change TauCeti.Probability.permReindex π a n ≠ a n at hn
    rw [TauCeti.Probability.permReindex_apply] at hn
    exact hn (congrArg a hfix)
  rw [hinv _ _ hez]

private lemma exists_atom_of_zero_one_measurable {g : (ℕ → Bool) → ℝ} (hg : Measurable g)
    (h01 : ∀ B : Set ℝ, MeasurableSet B →
      fairBernoulliProd (g ⁻¹' B) = 0 ∨ fairBernoulliProd (g ⁻¹' B) = 1) :
    ∃ c : ℝ, fairBernoulliProd (g ⁻¹' {c}) = 1 := by
  let S : Set ℝ := { t : ℝ | fairBernoulliProd (g ⁻¹' Iic t) = 1 }
  have hS_ne : S.Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty] at hnone
    have hzero : ∀ n : ℕ, fairBernoulliProd (g ⁻¹' Iic (n : ℝ)) = 0 := fun n ↦ by
      have hne1 : (n : ℝ) ∉ S := by rw [hnone]; exact notMem_empty _
      exact (h01 _ measurableSet_Iic).resolve_right hne1
    have huniv : (⋃ n : ℕ, g ⁻¹' Iic (n : ℝ)) = univ := by
      ext a
      simp only [mem_iUnion, mem_preimage, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge (g a)
    have hmeas : fairBernoulliProd univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hzero
    rw [measure_univ] at hmeas
    exact one_ne_zero hmeas
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    have hall : ∀ n : ℕ, ∃ t ∈ S, t < -(n : ℝ) := fun n ↦ not_bddBelow_iff.mp hnbdd (-(n : ℝ))
    have hneg : ∀ n : ℕ, fairBernoulliProd (g ⁻¹' Iic (-(n : ℝ))) = 1 := fun n ↦ by
      obtain ⟨t, htS, htn⟩ := hall n
      have hsub : g ⁻¹' Iic t ⊆ g ⁻¹' Iic (-(n : ℝ)) :=
        preimage_mono (Iic_subset_Iic.mpr htn.le)
      exact le_antisymm (prob_le_one) (htS ▸ measure_mono hsub)
    have hinter : (⋂ n : ℕ, g ⁻¹' Iic (-(n : ℝ))) = ∅ := by
      ext a
      simp only [mem_iInter, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-g a)
      exact ⟨n, by linarith⟩
    have hanti : Antitone (fun n : ℕ ↦ g ⁻¹' Iic (-(n : ℝ))) := fun m n hmn ↦
      preimage_mono (Iic_subset_Iic.mpr (by exact_mod_cast Int.neg_le_neg (by exact_mod_cast hmn)))
    have htend := tendsto_measure_iInter_atTop (μ := fairBernoulliProd)
      (fun n ↦ (hg measurableSet_Iic).nullMeasurableSet)
      hanti ⟨(0 : ℕ), measure_ne_top _ _⟩
    rw [hinter, measure_empty, show (⇑fairBernoulliProd ∘ fun n : ℕ ↦ g ⁻¹' Iic (-(n : ℝ))) =
      fun _ ↦ (1 : ℝ≥0∞) from funext hneg] at htend
    exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)
  let c : ℝ := sInf S
  have hc_Iic : fairBernoulliProd (g ⁻¹' Iic c) = 1 := by
    have hseq : ∀ k : ℕ, fairBernoulliProd (g ⁻¹' Iic (c + 1 / ((k : ℝ) + 1))) = 1 := fun k ↦ by
      have hlt : c < c + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right c (by positivity)
      obtain ⟨t, htS, htc⟩ := exists_lt_of_csInf_lt hS_ne hlt
      exact le_antisymm prob_le_one
        (htS ▸ measure_mono (preimage_mono (Iic_subset_Iic.mpr htc.le)))
    have hinter : (⋂ k : ℕ, g ⁻¹' Iic (c + 1 / ((k : ℝ) + 1))) = g ⁻¹' Iic c := by
      ext a
      simp only [mem_iInter, mem_preimage, mem_Iic]
      constructor
      · intro h
        have htend : Tendsto (fun k : ℕ ↦ c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ge_of_tendsto htend (Eventually.of_forall h)
      · intro ha k
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hanti : Antitone (fun k : ℕ ↦ g ⁻¹' Iic (c + 1 / ((k : ℝ) + 1))) := fun m n hmn ↦ by
      refine preimage_mono (Iic_subset_Iic.mpr ?_)
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have htend := tendsto_measure_iInter_atTop (μ := fairBernoulliProd)
      (fun k ↦ (hg measurableSet_Iic).nullMeasurableSet)
      hanti ⟨(0 : ℕ), measure_ne_top _ _⟩
    rw [hinter, show (⇑fairBernoulliProd ∘ fun k : ℕ ↦ g ⁻¹' Iic (c + 1 / ((k : ℝ) + 1))) =
      fun _ ↦ (1 : ℝ≥0∞) from funext hseq] at htend
    exact (tendsto_nhds_unique tendsto_const_nhds htend).symm
  have hc_Iio : fairBernoulliProd (g ⁻¹' Iio c) = 0 := by
    have hunion : (⋃ k : ℕ, g ⁻¹' Iic (c - 1 / ((k : ℝ) + 1))) = g ⁻¹' Iio c := by
      ext a
      simp only [mem_iUnion, mem_preimage, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨k, hk⟩
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      · intro ha
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
        exact ⟨k, by linarith⟩
    rw [← hunion]
    refine measure_iUnion_null fun k ↦ ?_
    have hnot : c - 1 / ((k : ℝ) + 1) ∉ S := fun hmem ↦ by
      have hle : c ≤ c - 1 / ((k : ℝ) + 1) := csInf_le hS_bdd hmem
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    exact (h01 _ measurableSet_Iic).resolve_right hnot
  have hle_sum : fairBernoulliProd (g ⁻¹' Iic c) ≤
      fairBernoulliProd (g ⁻¹' Iio c) + fairBernoulliProd (g ⁻¹' {c}) := by
    have hsub : Iic c ⊆ Iio c ∪ {c} := fun x hx ↦ by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr rfl
    calc fairBernoulliProd (g ⁻¹' Iic c)
        ≤ fairBernoulliProd (g ⁻¹' Iio c ∪ g ⁻¹' {c}) :=
          measure_mono (preimage_mono hsub)
      _ ≤ fairBernoulliProd (g ⁻¹' Iio c) + fairBernoulliProd (g ⁻¹' {c}) :=
          measure_union_le _ _
  rw [hc_Iic, hc_Iio, zero_add] at hle_sum
  exact ⟨c, le_antisymm prob_le_one hle_sum⟩

/-- **Feldman's criterion (`thm:Crit`)**: If $E_0 \precsim_{\mathcal{B}} E$, then $E$ admits no
complete numerical Borel invariant. Proved via the Hewitt–Savage zero-one law on
$(\{0,1\}^\mathbb{N}, (\frac{1}{2}, \frac{1}{2})^{\otimes \mathbb{N}})$. -/
theorem feldman_no_complete_numerical_invariant {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop}
    (hred : IsBorelReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b) E) :
    HasNoCompleteNumericalBorelInvariant E := by
  rintro ⟨φ, hφ, hφ_eq⟩
  obtain ⟨ψ, hψ, hψ_eq⟩ := hred
  let g : (ℕ → Bool) → ℝ := φ ∘ ψ
  have hg : Measurable g := hφ.comp hψ
  have hg_iff : ∀ a b : ℕ → Bool, TauCeti.eZero a b ↔ g a = g b := fun a b ↦
    (hψ_eq a b).trans (hφ_eq (ψ a) (ψ b))
  obtain ⟨c, hc⟩ := exists_atom_of_zero_one_measurable hg fun B hB ↦
    fairBernoulliProd_zero_or_one_of_eZero_invariant hg (fun a b h ↦ (hg_iff a b).mp h) hB
  have hne : (g ⁻¹' {c}).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hc
    exact zero_ne_one hc
  obtain ⟨a₀, ha₀⟩ := hne
  have hsub : g ⁻¹' {c} ⊆ { y : ℕ → Bool | TauCeti.eZero a₀ y } := fun y hy ↦
    (hg_iff a₀ y).mpr (ha₀.symm ▸ hy.symm)
  have hcnt : (g ⁻¹' {c}).Countable := (TauCeti.countable_setOf_eZero a₀).mono hsub
  have hzero : fairBernoulliProd (g ⁻¹' {c}) = 0 := hcnt.measure_zero fairBernoulliProd
  rw [hc] at hzero
  exact one_ne_zero hzero

/-- Variant of Feldman's criterion phrased over `ℕ → Fin 2` (`eZeroSeq`). -/
theorem feldman_no_complete_numerical_invariant_eZeroSeq {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop}
    (hred : IsBorelReduction (fun a b : ℕ → Fin 2 ↦ eZeroSeq a b) E) :
    HasNoCompleteNumericalBorelInvariant E := by
  obtain ⟨ψ, hψ, hψ_eq⟩ := hred
  refine feldman_no_complete_numerical_invariant
    ⟨ψ ∘ cantorBoolEquivFin2, hψ.comp cantorBoolEquivFin2.measurable, fun a b ↦ ?_⟩
  dsimp only [comp_apply]
  rw [eZeroBool_iff_eZeroSeq]
  exact hψ_eq (cantorBoolEquivFin2 a) (cantorBoolEquivFin2 b)

/-- Non-smoothness corollary of Feldman's criterion for setoids receiving a Borel reduction from
`TauCeti.eZero`. -/
theorem not_isSmooth_of_isBorelReduction_eZero {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hred : IsBorelReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b) (fun x y ↦ E x y)) :
    ¬ E.IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero
    ((isBorelReduction_iff_borelReducible TauCeti.eZero E).mp hred)

/-- Any measurable space receiving a Borel reduction from `TauCeti.eZero` is uncountable. -/
theorem not_countable_of_isBorelReduction_eZero {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop}
    (hred : IsBorelReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b) E) : ¬ Countable X := by
  intro hcnt
  obtain ⟨ψ, _, hψ_eq⟩ := hred
  have huniv : (⋃ x : X, ψ ⁻¹' {x}) = univ := by
    ext a; simp
  have hzero : ∀ x : X, fairBernoulliProd (ψ ⁻¹' {x}) = 0 := fun x ↦ by
    by_cases hne : (ψ ⁻¹' {x}).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hsub : ψ ⁻¹' {x} ⊆ { y : ℕ → Bool | TauCeti.eZero a₀ y } := fun y hy ↦ by
        refine (hψ_eq a₀ y).mpr ?_
        have h1 : ψ a₀ = x := ha₀
        have h2 : ψ y = x := hy
        rw [h2, ← h1]
        exact (hψ_eq a₀ a₀).mp (TauCeti.eZero.refl a₀)
      exact ((TauCeti.countable_setOf_eZero a₀).mono hsub).measure_zero fairBernoulliProd
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have h1 : fairBernoulliProd univ = 0 := by
    rw [← huniv]
    exact measure_iUnion_null hzero
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- **Strategy Bridge (Corollary 3.2, restricted to $\mathcal{H}^\infty_\alpha$)**: any continuous
map $\Psi : \{0,1\}^\mathbb{N} \to \mathcal{H}^\infty_\alpha$ satisfying `(R1)` and `(R2)` is a
continuous reduction from $E_0$ to $\mathcal{D}$-conjugacy on $\mathcal{H}^\infty_\alpha$ for every
regularity $\mathcal{D}$ from Hölder to $C^\infty$. -/
theorem cor_continuous_reduction_alpha {α : ℝ} {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) {Ψ : (ℕ → Bool) → HInftyAlpha α}
    (hΨ : Continuous Ψ)
    (hR1 : ∀ a b : ℕ → Bool,
      TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1)
    (hR2 : ∀ a b : ℕ → Bool,
      ¬ TauCeti.eZero a b →
        ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) :
    IsContinuousReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b)
      (fun S T : HInftyAlpha α ↦ AreConjugateIn D S.1 T.1) := by
  refine ⟨Ψ, hΨ, fun a b ↦ ⟨fun h ↦ areConjugateIn_mono hD.2.1 (hR1 a b h), fun h ↦ ?_⟩⟩
  by_contra hnot
  apply hR2 a b hnot
  obtain ⟨g, hgD, hgeq⟩ := h
  obtain ⟨d, hd0, hd1, hgh⟩ := hD.2.2 g hgD
  exact ⟨d, ⟨hd0, hd1⟩, g, hgh, hgeq⟩

/-- **Strategy Bridge (Corollary 3.2, ambient $\mathcal{H}^\infty$)**: the composition
$a \mapsto \Psi(a)$ into `SmoothCircleDiff` is a continuous reduction from $E_0$ to
$\mathcal{D}$-conjugacy on `SmoothCircleDiff`. -/
theorem cor_continuous_reduction {α : ℝ} {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) {Ψ : (ℕ → Bool) → HInftyAlpha α}
    (hΨ : Continuous Ψ)
    (hR1 : ∀ a b : ℕ → Bool,
      TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1)
    (hR2 : ∀ a b : ℕ → Bool,
      ¬ TauCeti.eZero a b →
        ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) :
    IsContinuousReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b) (AreConjugateIn D) := by
  refine ⟨fun a ↦ (Ψ a).1, continuous_subtype_val.comp hΨ, fun a b ↦
    ⟨fun h ↦ areConjugateIn_mono hD.2.1 (hR1 a b h), fun h ↦ ?_⟩⟩
  by_contra hnot
  apply hR2 a b hnot
  obtain ⟨g, hgD, hgeq⟩ := h
  obtain ⟨d, hd0, hd1, hgh⟩ := hD.2.2 g hgD
  exact ⟨d, ⟨hd0, hd1⟩, g, hgh, hgeq⟩

/-- **Strategy Bridge (Theorem 3.3)**: under the hypotheses of Proposition 3.1, there is no
complete numerical Borel invariant for $\mathcal{D}$-conjugacy on $\mathcal{H}^\infty_\alpha$. -/
theorem thm_no_complete_invariant_alpha {α : ℝ} {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) {Ψ : (ℕ → Bool) → HInftyAlpha α}
    (hΨ : Continuous Ψ)
    (hR1 : ∀ a b : ℕ → Bool,
      TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1)
    (hR2 : ∀ a b : ℕ → Bool,
      ¬ TauCeti.eZero a b →
        ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) :
    HasNoCompleteNumericalBorelInvariant
      (fun S T : HInftyAlpha α ↦ AreConjugateIn D S.1 T.1) :=
  feldman_no_complete_numerical_invariant
    (cor_continuous_reduction_alpha hD hΨ hR1 hR2).toIsBorelReduction

/-- **Strategy Bridge (Main Theorem A, abstract form)**: under the hypotheses of Proposition 3.1,
there is no complete numerical Borel invariant for $\mathcal{D}$-conjugacy on `SmoothCircleDiff`. -/
theorem thm_A_abstract {α : ℝ} {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) {Ψ : (ℕ → Bool) → HInftyAlpha α}
    (hΨ : Continuous Ψ)
    (hR1 : ∀ a b : ℕ → Bool,
      TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1)
    (hR2 : ∀ a b : ℕ → Bool,
      ¬ TauCeti.eZero a b →
        ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) :
    HasNoCompleteNumericalBorelInvariant (AreConjugateIn D) :=
  feldman_no_complete_numerical_invariant
    (cor_continuous_reduction hD hΨ hR1 hR2).toIsBorelReduction

/-- When $\mathcal{D}$ is also a conjugacy group, the conjugacy equivalence relation
`conjSetoid D hG` is not smooth. -/
theorem thm_A_not_isSmooth_abstract {α : ℝ} {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) (hG : IsConjugacyGroup D)
    {Ψ : (ℕ → Bool) → HInftyAlpha α} (hΨ : Continuous Ψ)
    (hR1 : ∀ a b : ℕ → Bool,
      TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1)
    (hR2 : ∀ a b : ℕ → Bool,
      ¬ TauCeti.eZero a b →
        ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) :
    ¬ (conjSetoid D hG).IsSmooth :=
  not_isSmooth_of_isBorelReduction_eZero
    (cor_continuous_reduction hD hΨ hR1 hR2).toIsBorelReduction

end DescriptiveSetTheoryAndStrategy

end Papers.arxiv_2209_02137
