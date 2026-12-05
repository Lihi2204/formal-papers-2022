module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Data.EReal.Operations

/-!
# Preliminaries and Stationarity Concepts for Nonmonotone Proximal Gradient Methods

Develops the variational-analytic preliminaries used throughout the formalization of De Marchi's
adaptive nonmonotone proximal gradient method (`arXiv:2211.04827`): effective domains, extended-real
composite objectives, inner-product smooth sum rules for Fréchet and limiting subdifferentials,
quadratic proximal optimality inequalities, equivalence of centered and general prox-boundedness
thresholds, and exact/approximate Mordukhovich (M-) stationarity.

## Main declarations

* `Papers.arxiv_2211_04827.effDom`,
  `Papers.arxiv_2211_04827.isProperPotential_erealCompositeObj`,
  `Papers.arxiv_2211_04827.lowerSemicontinuous_erealCompositeObj`,
  `Papers.arxiv_2211_04827.isLowerBounded_ereal_iff`:
  effective domain, composite regularity, and lower-boundedness guards in `EReal`.
* `Papers.arxiv_2211_04827.mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt`,
  `Papers.arxiv_2211_04827.mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt`,
  `Papers.arxiv_2211_04827.innerLimitingSubdiff_erealCompositeObj_eq`:
  Riesz-identified smooth calculus rules for regular and limiting subdifferentials.
* `Papers.arxiv_2211_04827.proxOp2_ineq_of_mem`,
  `Papers.arxiv_2211_04827.mem_innerFrechetSubdiff_of_mem_proxOp`,
  `Papers.arxiv_2211_04827.highOrderProxThreshold_two_eq_sSup_zero`,
  `Papers.arxiv_2211_04827.highOrderProxThreshold_two_eq_top_of_affine_minorant`:
  proximal optimality conditions and quadratic prox-boundedness threshold characterizations.
* `Papers.arxiv_2211_04827.IsMStationary`,
  `Papers.arxiv_2211_04827.IsEpsMStationary`,
  `Papers.arxiv_2211_04827.isEpsMStationary_zero_iff_isMStationary`,
  `Papers.arxiv_2211_04827.isEpsMStationary_erealCompositeObj_iff`,
  `Papers.arxiv_2211_04827.isEpsMStationary_of_mem_proxOp`:
  exact and approximate M-stationarity concepts and proximal residual bounds.

## Source correspondence

Read against `TeX/Text/Preliminaries.tex` and
`TeX/Text/StationarityConcepts.tex`:

* Section on Preliminaries (`eq:proxproblem`): `effDom`,
  `innerLimitingSubdiff_erealCompositeObj_eq`,
  `isHighOrderProxBounded_two_iff_exists_bddBelow`,
  `highOrderProxThreshold_two_eq_sSup_zero`,
  `highOrderProxThreshold_two_eq_top_of_affine_minorant`.
* Section on Stationarity Concepts (`eq:stationarity_prox_problem`):
  `IsMStationary`, `IsEpsMStationary`, `isEpsMStationary_zero_iff_isMStationary`,
  `mem_effDom_of_isEpsMStationary`, `isEpsMStationary_erealCompositeObj_iff`,
  `mem_innerFrechetSubdiff_of_mem_proxOp`, `isEpsMStationary_of_mem_proxOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Effective Domains and Extended-Real Composite Objectives -/

section EffectiveDomain

variable {X : Type*}

/-- Effective domain `{x | h x ≠ ⊤}` of an extended-real function `h : X → EReal`. -/
def effDom (h : X → EReal) : Set X := {x : X | h x ≠ ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def (h : X → EReal) : effDom h = {x : X | h x ≠ ⊤} := rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {h : X → EReal} {x : X} : x ∈ effDom h ↔ h x ≠ ⊤ := Iff.rfl

/-- For a proper potential `h`, membership in `effDom h` implies finite `EReal` coercion. -/
theorem coe_toReal_of_mem_effDom {h : X → EReal} (hh : VariationalAnalysis.IsProperPotential h)
    {x : X} (hx : x ∈ effDom h) : ((h x).toReal : EReal) = h x :=
  EReal.coe_toReal hx (hh.ne_bot x)

/-- Effective domain of a composite objective `(f x : EReal) + g x` equals `effDom g`. -/
@[simp, grind =]
theorem effDom_erealCompositeObj (f : X → ℝ) (g : X → EReal) :
    effDom (TauCeti.erealCompositeObj f g) = effDom g := by
  ext x
  simp [effDom_def]

/-- Adding a finite real function `f` preserves properness of `g : X → EReal`. -/
theorem isProperPotential_erealCompositeObj (f : X → ℝ) {g : X → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) :
    VariationalAnalysis.IsProperPotential (TauCeti.erealCompositeObj f g) := by
  refine ⟨TauCeti.erealCompositeObj_ne_bot hg.ne_bot, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
  refine ⟨z₀, ?_⟩
  rw [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]
  exact hz₀

/-- Real representation of a composite objective inside `effDom g` when `g` avoids `⊥`. -/
theorem erealCompositeObj_eq_coe_of_mem_effDom {f : X → ℝ} {g : X → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) {x : X} (hx : x ∈ effDom g) :
    TauCeti.erealCompositeObj f g x = ((TauCeti.compositeObj f g x : ℝ) : EReal) :=
  TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_bot x) hx

/-- Lower-boundedness of `φ : X → EReal` in `ℝ`. -/
theorem isLowerBounded_ereal_iff {φ : X → EReal} (hφ : VariationalAnalysis.IsProperPotential φ) :
    ((⊥ : EReal) < ⨅ x : X, φ x) ↔ ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ φ x := by
  constructor
  · intro hlt
    have hne_top : (⨅ x : X, φ x) ≠ ⊤ := by
      obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
      exact ne_top_of_le_ne_top hz₀ (iInf_le φ z₀)
    refine ⟨(⨅ x : X, φ x).toReal, fun x ↦ ?_⟩
    rw [EReal.coe_toReal hne_top hlt.ne']
    exact iInf_le φ x
  · rintro ⟨c, hc⟩
    exact (EReal.bot_lt_coe c).trans_le (le_iInf hc)

/-- Finite infimum real representative bounds `φ` from below at every point. -/
theorem iInf_ereal_toReal_le {φ : X → EReal} (hbot : (⊥ : EReal) < ⨅ x : X, φ x)
    {z₀ : X} (hz₀ : φ z₀ ≠ ⊤) (x : X) :
    (((⨅ y : X, φ y).toReal : ℝ) : EReal) ≤ φ x := by
  have htop : (⨅ y : X, φ y) ≠ ⊤ := ne_top_of_le_ne_top hz₀ (iInf_le φ z₀)
  rw [EReal.coe_toReal htop hbot.ne']
  exact iInf_le φ x

end EffectiveDomain

section TopologicalComposite

variable {X : Type*} [TopologicalSpace X]

private lemma lowerSemicontinuousAt_coe_add_ereal {f : X → ℝ} {g : X → EReal} {x₀ : X}
    (hf : ContinuousAt f x₀) (hg : LowerSemicontinuousAt g x₀) :
    LowerSemicontinuousAt (TauCeti.erealCompositeObj f g) x₀ := by
  intro c hc
  change c < (f x₀ : EReal) + g x₀ at hc
  generalize hgx : g x₀ = w at hc
  induction w with
  | bot =>
    rw [EReal.add_bot] at hc
    exact False.elim (not_lt_bot hc)
  | top =>
    obtain ⟨r, hcr⟩ : ∃ r : ℝ, c < (r : EReal) := by
      induction c with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => simp at hc
      | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have h1 := (tendsto_order.1 hf.tendsto).1 (f x₀ - 1) (by linarith)
    have h2 := hg _ (by
      change ((r - f x₀ + 1 : ℝ) : EReal) < g x₀
      rw [hgx]
      exact EReal.coe_lt_top _)
    filter_upwards [h1, h2] with z hz1 hz2
    change c < (f z : EReal) + g z
    refine hcr.trans_le ((?_ : (r : EReal) ≤ (f z : EReal) + ((r - f x₀ + 1 : ℝ) : EReal)).trans
      (add_le_add_right hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  | coe s =>
    rw [← EReal.coe_add] at hc
    obtain ⟨a, hca, ha_lt⟩ : ∃ a : ℝ, c < (a : EReal) ∧ a < f x₀ + s := by
      induction c with
      | bot => exact ⟨f x₀ + s - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt hc)
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hc
        exact ⟨(r + (f x₀ + s)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let δ : ℝ := (f x₀ + s - a) / 2
    have h1 : ∀ᶠ z in 𝓝 x₀, f x₀ - δ < f z :=
      (tendsto_order.1 hf.tendsto).1 (f x₀ - δ) (by dsimp only [δ]; linarith)
    have h2 : ∀ᶠ z in 𝓝 x₀, ((s - δ : ℝ) : EReal) < g z :=
      hg _ (by
        change ((s - δ : ℝ) : EReal) < g x₀
        rw [hgx, EReal.coe_lt_coe_iff]
        dsimp only [δ]
        linarith)
    filter_upwards [h1, h2] with z hz1 hz2
    change c < (f z : EReal) + g z
    refine hca.trans_le ((?_ : (a : EReal) ≤ (f z : EReal) + ((s - δ : ℝ) : EReal)).trans
      (add_le_add_right hz2.le _))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [δ] at hz1 ⊢
    linarith

/-- Lower semicontinuity of `TauCeti.erealCompositeObj f g` when `f` is continuous and `g` is
lower semicontinuous. -/
theorem lowerSemicontinuous_erealCompositeObj {f : X → ℝ} {g : X → EReal}
    (hf : Continuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (TauCeti.erealCompositeObj f g) := fun x₀ ↦
  lowerSemicontinuousAt_coe_add_ereal hf.continuousAt (hg x₀)

/-- Continuity of `g : X → EReal` relative to a subset `D ⊆ effDom g` coincides with continuity
of `x ↦ (g x).toReal` on `D` when `g` never takes `⊥`. -/
theorem continuousOn_iff_continuousOn_toReal {g : X → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    {D : Set X} (hD : D ⊆ effDom g) :
    ContinuousOn g D ↔ ContinuousOn (fun x ↦ (g x).toReal) D := by
  constructor
  · intro hg x hx
    exact (EReal.tendsto_toReal (hD hx) (hg_bot x)).comp (hg x hx)
  · intro hto x hx
    have hcoe : ContinuousWithinAt (fun y ↦ ((g y).toReal : EReal)) D x :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (hto x hx)
    refine hcoe.congr_of_eventuallyEq ?_ (EReal.coe_toReal (hD hx) (hg_bot x)).symm
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (EReal.coe_toReal (hD hy) (hg_bot y)).symm

end TopologicalComposite

/-! ### Inner-Product Smooth Sum Rules for Subdifferentials -/

section SmoothSumRules

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma toDual_eq_innerSL_local (v : X) :
    InnerProductSpace.toDual ℝ X v = innerSL ℝ v := by
  ext w
  rfl

private lemma toDual_gradient_eq_innerSL {f : X → ℝ} {x : X} :
    innerSL ℝ (gradient f x) = fderiv ℝ f x := by
  rw [← toDual_eq_innerSL_local, gradient, (InnerProductSpace.toDual ℝ X).apply_symm_apply]

/-- Exact smooth sum rule for `VariationalAnalysis.innerFrechetSubdiff` given `HasGradientAt`. -/
theorem mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt {g : X → EReal} {f : X → ℝ}
    {f' x v : X} (hf : HasGradientAt f f' x) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ g y + (f y : EReal)) x ↔
      v - f' ∈ VariationalAnalysis.innerFrechetSubdiff g x := by
  have hf_fderiv : HasFDerivAt f (innerSL ℝ f') x := by
    simpa only [toDual_eq_innerSL_local] using hf.hasFDerivAt
  simpa only [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_sub] using
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (f := g) hf_fderiv

/-- Exact smooth sum rule for `VariationalAnalysis.innerFrechetSubdiff` of `erealCompositeObj`. -/
theorem mem_innerFrechetSubdiff_erealCompositeObj_iff {f : X → ℝ} {g : X → EReal} {x v : X}
    (hf : DifferentiableAt ℝ f x) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj f g) x ↔
      v - gradient f x ∈ VariationalAnalysis.innerFrechetSubdiff g x := by
  have hfun : TauCeti.erealCompositeObj f g = fun y ↦ g y + (f y : EReal) := by
    ext y
    exact add_comm (f y : EReal) (g y)
  rw [hfun]
  exact mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt hf.hasGradientAt

/-- Set-level smooth sum rule for `VariationalAnalysis.innerFrechetSubdiff` of a composite
objective. -/
theorem innerFrechetSubdiff_erealCompositeObj_eq {f : X → ℝ} {g : X → EReal} {x : X}
    (hf : DifferentiableAt ℝ f x) :
    VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj f g) x =
      {gradient f x} + VariationalAnalysis.innerFrechetSubdiff g x := by
  ext v
  simp only [Set.singleton_add, Set.mem_image, mem_innerFrechetSubdiff_erealCompositeObj_iff hf]
  constructor
  · intro hv
    exact ⟨v - gradient f x, hv, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [add_sub_cancel_left] using hw

/-- Exact smooth sum rule for `VariationalAnalysis.innerLimitingSubdiff` of a `C¹` sum. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt {g : X → EReal} {f : X → ℝ}
    {x v : X} (hf : ContDiffAt ℝ 1 f x) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ g y + (f y : EReal)) x ↔
      v - gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_sub, toDual_gradient_eq_innerSL]
  exact VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf

/-- Exact smooth sum rule for `VariationalAnalysis.innerLimitingSubdiff` of `erealCompositeObj`. -/
theorem mem_innerLimitingSubdiff_erealCompositeObj_iff {f : X → ℝ} {g : X → EReal} {x v : X}
    (hf : ContDiffAt ℝ 1 f x) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) x ↔
      v - gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
  have hfun : TauCeti.erealCompositeObj f g = fun y ↦ g y + (f y : EReal) := by
    ext y
    exact add_comm (f y : EReal) (g y)
  rw [hfun]
  exact mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hf

/-- Minkowski sum decomposition `\partial (f + g)(x) = {\nabla f(x)} + \partial g(x)` for `f`
continuously differentiable around `x`. -/
theorem innerLimitingSubdiff_erealCompositeObj_eq {f : X → ℝ} {g : X → EReal} {x : X}
    (hf : ContDiffAt ℝ 1 f x) :
    VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) x =
      {gradient f x} + VariationalAnalysis.innerLimitingSubdiff g x := by
  ext v
  simp only [Set.singleton_add, Set.mem_image, mem_innerLimitingSubdiff_erealCompositeObj_iff hf]
  constructor
  · intro hv
    exact ⟨v - gradient f x, hv, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [add_sub_cancel_left] using hw

end SmoothSumRules

/-! ### Proximal Optimality and Prox-Boundedness Threshold Equivalences -/

section ProximalAndProxBoundedness

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quadratic expansion identity relating `‖(x - γ • grad) - y‖² / (2γ)` to the linear
perturbation `⟪grad, y - x⟫ + ‖y - x‖² / (2γ)`. -/
theorem proxObj_two_sub_eq {γ : ℝ} (hγ : γ ≠ 0) (x y grad : X) :
    ‖(x - γ • grad) - y‖ ^ 2 / (2 * γ) - ‖(x - γ • grad) - x‖ ^ 2 / (2 * γ) =
      ⟪grad, y - x⟫ + ‖y - x‖ ^ 2 / (2 * γ) := by
  have h1 : (x - γ • grad) - y = (x - y) - γ • grad := by abel
  have h2 : (x - γ • grad) - x = (-γ) • grad := by
    rw [sub_sub_cancel_left, neg_smul]
  rw [h1, h2, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_neg]
  rw [mul_pow, sq_abs, norm_sub_rev x y, real_inner_smul_right,
    real_inner_comm grad (x - y), ← neg_sub y x, inner_neg_right]
  field_simp [hγ]
  ring

/-- Global optimality inequality for `xBar ∈ highOrderProxOp g 2 γ (x - γ • grad)`. -/
theorem proxOp2_ereal_ineq_of_mem {g : X → EReal} {γ : ℝ} (hγ : 0 < γ)
    {x xBar grad : X} (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • grad))
    (z : X) :
    g xBar + ((⟪grad, xBar - x⟫ + ‖xBar - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      g z + ((⟪grad, z - x⟫ + ‖z - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  have hmin := (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hxBar)
    (Set.mem_univ z)
  simp only [VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two] at hmin
  have hshift := add_le_add_left hmin
    (((-(‖(x - γ • grad) - x‖ ^ 2 / (2 * γ)) : ℝ)) : EReal)
  have heq (w : X) :
      g w + ((‖(x - γ • grad) - w‖ ^ 2 / (2 * γ) : ℝ) : EReal) +
        (((-(‖(x - γ • grad) - x‖ ^ 2 / (2 * γ)) : ℝ)) : EReal) =
      g w + ((⟪grad, w - x⟫ + ‖w - x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
    rw [add_assoc, ← EReal.coe_add, ← sub_eq_add_neg, proxObj_two_sub_eq hγ.ne' x w grad]
  simpa only [heq] using hshift

/-- Real-valued optimality inequality for `xBar ∈ highOrderProxOp g 2 γ (x - γ • grad)` at any
comparison point `z ∈ effDom g`. -/
theorem proxOp2_toReal_ineq_of_mem {g : X → EReal} {γ : ℝ} (hγ : 0 < γ)
    {x xBar grad : X} (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • grad))
    {z : X} (hz_bot : g z ≠ ⊥) (hz_top : g z ≠ ⊤) :
    (g xBar).toReal + ⟪grad, xBar - x⟫ + ‖xBar - x‖ ^ 2 / (2 * γ) ≤
      (g z).toReal + ⟪grad, z - x⟫ + ‖z - x‖ ^ 2 / (2 * γ) := by
  have hle := proxOp2_ereal_ineq_of_mem hγ hxBar z
  have hbot_bar := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hxBar
  have htop_bar := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hxBar
  rw [← EReal.coe_toReal htop_bar hbot_bar, ← EReal.coe_toReal hz_top hz_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- Proximal-step optimality specializes at `z = x` to a quadratic decrease bound on `g`. -/
theorem proxOp2_toReal_le_self {g : X → EReal} {γ : ℝ} (hγ : 0 < γ)
    {x xBar grad : X} (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • grad))
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) :
    (g xBar).toReal + ⟪grad, xBar - x⟫ + ‖xBar - x‖ ^ 2 / (2 * γ) ≤ (g x).toReal := by
  have h := proxOp2_toReal_ineq_of_mem hγ hxBar hx_bot hx_top
  simpa only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] using h

/-- First-order necessary optimality condition for the proximal subproblem: for `0 < γ` and
`xBar ∈ highOrderProxOp g 2 γ (x - γ • gradient f x)`, we have `xBar ∈ effDom g` and
`(1 / γ) • (x - xBar) - gradient f x ∈ innerFrechetSubdiff g xBar`. -/
theorem mem_innerFrechetSubdiff_of_mem_proxOp [CompleteSpace X] {f : X → ℝ} {g : X → EReal}
    {γ : ℝ} (hγ : 0 < γ) {x xBar : X}
    (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x)) :
    xBar ∈ effDom g ∧
      (1 / γ) • (x - xBar) - gradient f x ∈ VariationalAnalysis.innerFrechetSubdiff g xBar := by
  refine ⟨VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hxBar, ?_⟩
  have h := VariationalAnalysis.mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hγ hxBar
  have hrew : (x - γ • gradient f x) - xBar = γ • ((1 / γ) • (x - xBar) - gradient f x) := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hγ.ne', one_smul]
    abel
  rw [sub_self, Real.rpow_zero, mul_one, hrew, map_smul, smul_smul,
    one_div_mul_cancel hγ.ne', one_smul] at h
  exact h

/-- For a differentiable smooth term `f` and `xBar ∈ highOrderProxOp g 2 γ (x - γ • gradient f x)`
with `0 < γ`, the proximal gradient residual vector lies in `innerFrechetSubdiff (f + g) xBar`. -/
theorem residual_mem_innerFrechetSubdiff_of_mem_proxOp [CompleteSpace X] {f : X → ℝ}
    {g : X → EReal} {γ : ℝ} (hγ : 0 < γ) {x xBar : X} (hf_diff : DifferentiableAt ℝ f xBar)
    (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x)) :
    (1 / γ) • (x - xBar) - gradient f x + gradient f xBar ∈
      VariationalAnalysis.innerFrechetSubdiff (TauCeti.erealCompositeObj f g) xBar := by
  rw [mem_innerFrechetSubdiff_erealCompositeObj_iff hf_diff]
  have hsub :
      (1 / γ) • (x - xBar) - gradient f x + gradient f xBar - gradient f xBar =
        (1 / γ) • (x - xBar) - gradient f x := by abel
  rw [hsub]
  exact (mem_innerFrechetSubdiff_of_mem_proxOp hγ hxBar).2

end ProximalAndProxBoundedness

section ProxBoundedThreshold

variable {X : Type*} [NormedAddCommGroup X]

private lemma highOrderMoreauEnv_two_origin_of_shifted {g : X → EReal} {γ₀ γ : ℝ} {x₀ : X}
    (hγ : 0 < γ) (hγ_lt : γ < γ₀)
    (hx₀ : (⊥ : EReal) < VariationalAnalysis.highOrderMoreauEnv g 2 γ₀ x₀) :
    ∃ b : ℝ, ∀ y : X, (b : EReal) ≤ g y + ((‖y‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  have hγ₀_pos : 0 < γ₀ := hγ.trans hγ_lt
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, (ℓ : EReal) ≤ VariationalAnalysis.highOrderMoreauEnv g 2 γ₀ x₀ := by
    generalize h : VariationalAnalysis.highOrderMoreauEnv g 2 γ₀ x₀ = z at hx₀ ⊢
    induction z with
    | bot => exact False.elim (lt_irrefl _ hx₀)
    | top => exact ⟨0, le_top⟩
    | coe s => exact ⟨s, le_rfl⟩
  let δ : ℝ := γ₀ / γ - 1
  have hδ : 0 < δ := sub_pos.2 ((one_lt_div hγ).2 hγ_lt)
  let c : ℝ := 1 + 1 / δ
  refine ⟨ℓ - c * ‖x₀‖ ^ 2 / (2 * γ₀), fun y ↦ ?_⟩
  have hle := hℓ.trans (VariationalAnalysis.highOrderMoreauEnv_le g 2 γ₀ x₀ y)
  simp only [VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two] at hle
  have hbound : ‖x₀ - y‖ ^ 2 / (2 * γ₀) ≤ ‖y‖ ^ 2 / (2 * γ) + c * ‖x₀‖ ^ 2 / (2 * γ₀) := by
    have hsq : ‖x₀ - y‖ ^ 2 ≤ (1 + δ) * ‖y‖ ^ 2 + c * ‖x₀‖ ^ 2 := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀‖ + ‖y‖ := by
        simpa only [sub_eq_add_neg, norm_neg] using norm_add_le x₀ (-y)
      have hsq_nonneg : 0 ≤ (‖x₀‖ + ‖y‖) := by positivity
      have h1 : ‖x₀ - y‖ ^ 2 ≤ (‖x₀‖ + ‖y‖) ^ 2 := by nlinarith [norm_nonneg (x₀ - y)]
      have hcross : 2 * ‖x₀‖ * ‖y‖ ≤ δ * ‖y‖ ^ 2 + (1 / δ) * ‖x₀‖ ^ 2 := by
        have hsq_aux : 0 ≤ (√δ * ‖y‖ - ‖x₀‖ / √δ) ^ 2 := sq_nonneg _
        have hsqrt_pos : 0 < √δ := Real.sqrt_pos.2 hδ
        have h2 : 0 ≤ δ * ‖y‖ ^ 2 - 2 * ‖x₀‖ * ‖y‖ + (1 / δ) * ‖x₀‖ ^ 2 := by
          calc 0 ≤ (√δ * ‖y‖ - ‖x₀‖ / √δ) ^ 2 := hsq_aux
            _ = (√δ) ^ 2 * ‖y‖ ^ 2 - 2 * ‖x₀‖ * ‖y‖ * (√δ / √δ) + ‖x₀‖ ^ 2 / (√δ) ^ 2 := by
                ring
            _ = δ * ‖y‖ ^ 2 - 2 * ‖x₀‖ * ‖y‖ + (1 / δ) * ‖x₀‖ ^ 2 := by
                rw [Real.sq_sqrt hδ.le, div_self hsqrt_pos.ne', mul_one, one_div_mul_eq_div]
        linarith
      dsimp only [c]
      nlinarith
    have hcoeff : (1 + δ) / (2 * γ₀) = 1 / (2 * γ) := by
      dsimp only [δ]
      field_simp [hγ.ne', hγ₀_pos.ne']
      ring
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * γ₀)
    calc ‖x₀ - y‖ ^ 2 / (2 * γ₀)
        ≤ ((1 + δ) * ‖y‖ ^ 2 + c * ‖x₀‖ ^ 2) / (2 * γ₀) := hdiv
      _ = ((1 + δ) / (2 * γ₀)) * ‖y‖ ^ 2 + c * ‖x₀‖ ^ 2 / (2 * γ₀) := by ring
      _ = ‖y‖ ^ 2 / (2 * γ) + c * ‖x₀‖ ^ 2 / (2 * γ₀) := by rw [hcoeff]; ring
  generalize hgy : g y = z at hle ⊢
  induction z with
  | bot =>
    rw [EReal.bot_add] at hle
    exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hle))
  | top =>
    exact le_top
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle ⊢
    linarith

/-- Equivalence between `VariationalAnalysis.IsHighOrderProxBounded g 2` and the existence of a
stepsize `γ > 0` for which `y ↦ g y + ‖y‖² / (2γ)` is bounded below on `X`. -/
theorem isHighOrderProxBounded_two_iff_exists_bddBelow {g : X → EReal} :
    VariationalAnalysis.IsHighOrderProxBounded g 2 ↔
      ∃ γ > (0 : ℝ), ∃ b : ℝ, ∀ y : X, (b : EReal) ≤ g y + ((‖y‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  constructor
  · rintro ⟨γ₀, hγ₀, x₀, hx₀⟩
    obtain ⟨b, hb⟩ := highOrderMoreauEnv_two_origin_of_shifted (half_pos hγ₀) (half_lt_self hγ₀) hx₀
    exact ⟨γ₀ / 2, half_pos hγ₀, b, hb⟩
  · rintro ⟨γ, hγ, b, hb⟩
    refine ⟨γ, hγ, 0, (EReal.bot_lt_coe b).trans_le ?_⟩
    refine VariationalAnalysis.le_highOrderMoreauEnv_iff.2 fun y ↦ ?_
    simpa only [VariationalAnalysis.highOrderProxObj_apply, zero_sub, norm_neg, Real.rpow_two]
      using hb y

/-- Exact equality between `VariationalAnalysis.highOrderProxThreshold g 2` and the supremum of
origin-centered quadratic minorization stepsizes `γ > 0`. -/
theorem highOrderProxThreshold_two_eq_sSup_zero {g : X → EReal} :
    VariationalAnalysis.highOrderProxThreshold g 2 =
      sSup {t : ℝ≥0∞ | ∃ γ > (0 : ℝ), t = ENNReal.ofReal γ ∧
        ∃ b : ℝ, ∀ y : X, (b : EReal) ≤ g y + ((‖y‖ ^ 2 / (2 * γ) : ℝ) : EReal)} := by
  rw [VariationalAnalysis.highOrderProxThreshold_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro t ⟨γ₀, hγ₀, rfl, x₀, hx₀⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    let γ : ℝ := max (γ₀ / 2) (γ₀ - (ε : ℝ) / 2)
    have hγ_pos : 0 < γ := (half_pos hγ₀).trans_le (le_max_left _ _)
    have hγ_lt : γ < γ₀ := max_lt (half_lt_self hγ₀) (by linarith)
    obtain ⟨b, hb⟩ := highOrderMoreauEnv_two_origin_of_shifted hγ_pos hγ_lt hx₀
    have hmem : ENNReal.ofReal γ ≤
        sSup {t : ℝ≥0∞ | ∃ γ > (0 : ℝ), t = ENNReal.ofReal γ ∧
          ∃ b : ℝ, ∀ y : X, (b : EReal) ≤ g y + ((‖y‖ ^ 2 / (2 * γ) : ℝ) : EReal)} :=
      le_sSup ⟨γ, hγ_pos, rfl, b, hb⟩
    have hle_sum : ENNReal.ofReal γ₀ ≤ ENNReal.ofReal γ + ε := by
      have hsum : γ₀ ≤ γ + ε := by
        have : γ₀ - (ε : ℝ) / 2 ≤ γ := le_max_right _ _
        linarith
      calc ENNReal.ofReal γ₀ ≤ ENNReal.ofReal (γ + ε) := ENNReal.ofReal_le_ofReal hsum
        _ ≤ ENNReal.ofReal γ + ENNReal.ofReal ε := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal γ + ε := by simp
    exact hle_sum.trans (add_le_add_left hmem _)
  · refine sSup_le ?_
    rintro t ⟨γ, hγ, rfl, b, hb⟩
    refine le_sSup ⟨γ, hγ, rfl, 0, (EReal.bot_lt_coe b).trans_le ?_⟩
    refine VariationalAnalysis.le_highOrderMoreauEnv_iff.2 fun y ↦ ?_
    simpa only [VariationalAnalysis.highOrderProxObj_apply, zero_sub, norm_neg, Real.rpow_two]
      using hb y

end ProxBoundedThreshold

section AffineMinorant

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- If `g` is bounded below by an affine functional `y ↦ ⟪a, y⟫ + b`, its quadratic
prox-boundedness threshold is infinite (`⊤`). -/
theorem highOrderProxThreshold_two_eq_top_of_affine_minorant {g : X → EReal}
    (a : X) (b : ℝ) (hmin : ∀ y : X, ((⟪a, y⟫ + b : ℝ) : EReal) ≤ g y) :
    VariationalAnalysis.highOrderProxThreshold g 2 = ⊤ := by
  rw [VariationalAnalysis.highOrderProxThreshold_def, sSup_eq_top]
  intro t ht
  have hbr : t < ENNReal.ofReal (t.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal ht.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  refine ⟨ENNReal.ofReal (t.toReal + 1), ⟨t.toReal + 1, by positivity, rfl, 0, ?_⟩, hbr⟩
  let γ : ℝ := t.toReal + 1
  have hγ : 0 < γ := by positivity
  refine (EReal.bot_lt_coe (b - γ / 2 * ‖a‖ ^ 2)).trans_le ?_
  refine VariationalAnalysis.le_highOrderMoreauEnv_iff.2 fun y ↦ ?_
  refine le_trans ?_ (add_le_add_left (hmin y) _)
  rw [zero_sub, norm_neg, Real.rpow_two, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsq : 0 ≤ ‖y + γ • a‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hγ.le,
    real_inner_smul_right, real_inner_comm a y] at hsq
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * γ)
  have hclean : (‖y‖ ^ 2 + 2 * (γ * ⟪a, y⟫) + (γ * ‖a‖) ^ 2) / (2 * γ) =
      ⟪a, y⟫ + ‖y‖ ^ 2 / (2 * γ) + γ / 2 * ‖a‖ ^ 2 := by
    field_simp [hγ.ne']
    ring
  rw [zero_div] at hdiv
  dsimp only [γ] at hdiv hclean ⊢
  linarith

end AffineMinorant

/-! ### Exact and Approximate M-Stationarity Concepts -/

section Stationarity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Mordukhovich (M-) stationarity of `x` for `h : X → EReal`: `0 ∈ innerLimitingSubdiff h x`. -/
def IsMStationary (h : X → EReal) (x : X) : Prop :=
  (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff h x

/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def (h : X → EReal) (x : X) :
    IsMStationary h x = ((0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff h x) := rfl

/-- Characterization of `IsMStationary`. -/
@[simp, grind =]
theorem isMStationary_iff {h : X → EReal} {x : X} :
    IsMStationary h x ↔ (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff h x := Iff.rfl

/-- Every M-stationary point belongs to `effDom h`. -/
theorem mem_effDom_of_isMStationary {h : X → EReal} {x : X} (hx : IsMStationary h x) :
    x ∈ effDom h := hx.2.1

/-- Fermat necessary condition: every local minimizer of `h` at which `h` is finite is
M-stationary. -/
theorem isMStationary_of_isLocalMin {h : X → EReal} {x : X}
    (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) (hmin : IsLocalMin h x) : IsMStationary h x := by
  have h0 : (0 : X) ∈ VariationalAnalysis.innerFrechetSubdiff h x := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin
  exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff h x h0

/-- Approximate (`ε`-M-) stationarity of `x` for `h : X → EReal`: `innerLimitingSubdiff h x` is
nonempty and its distance from `0` is at most `ε`. The nonemptiness conjunct guards against
`Metric.infDist 0 ∅ = 0` so points outside `effDom h` are never spuriously stationary. -/
def IsEpsMStationary (h : X → EReal) (x : X) (ε : ℝ) : Prop :=
  (VariationalAnalysis.innerLimitingSubdiff h x).Nonempty ∧
    Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff h x) ≤ ε

/-- Definitional unfolding of `IsEpsMStationary`. -/
theorem isEpsMStationary_def (h : X → EReal) (x : X) (ε : ℝ) :
    IsEpsMStationary h x ε = ((VariationalAnalysis.innerLimitingSubdiff h x).Nonempty ∧
      Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff h x) ≤ ε) := rfl

/-- Characterization of `IsEpsMStationary`. -/
@[simp, grind =]
theorem isEpsMStationary_iff {h : X → EReal} {x : X} {ε : ℝ} :
    IsEpsMStationary h x ε ↔ (VariationalAnalysis.innerLimitingSubdiff h x).Nonempty ∧
      Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff h x) ≤ ε := Iff.rfl

/-- Every `ε`-M-stationary point of `h` belongs to `effDom h`. -/
theorem mem_effDom_of_isEpsMStationary {h : X → EReal} {x : X} {ε : ℝ}
    (hx : IsEpsMStationary h x ε) : x ∈ effDom h := by
  obtain ⟨v, hv⟩ := hx.1
  exact hv.2.1

/-- For `ε = 0`, `IsEpsMStationary h x 0` reduces to exact M-stationarity `IsMStationary h x`
by closedness of `innerLimitingSubdiff h x`. -/
theorem isEpsMStationary_zero_iff_isMStationary {h : X → EReal} {x : X} :
    IsEpsMStationary h x 0 ↔ IsMStationary h x := by
  constructor
  · rintro ⟨hne, hdist⟩
    have hle : Metric.infDist (0 : X) (VariationalAnalysis.innerLimitingSubdiff h x) = 0 :=
      le_antisymm hdist Metric.infDist_nonneg
    exact ((VariationalAnalysis.isClosed_innerLimitingSubdiff h x).mem_iff_infDist_zero hne).2 hle
  · intro hx
    exact ⟨⟨0, hx⟩, by rw [Metric.infDist_zero_of_mem hx]⟩

/-- A limiting subgradient of norm at most `ε` certifies `ε`-M-stationarity. -/
theorem isEpsMStationary_of_mem_innerLimitingSubdiff {h : X → EReal} {x v : X} {ε : ℝ}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff h x) (hnorm : ‖v‖ ≤ ε) :
    IsEpsMStationary h x ε :=
  ⟨⟨v, hv⟩, (Metric.infDist_le_dist_of_mem hv).trans (by
    simpa only [dist_zero_left] using hnorm)⟩

/-- A Fréchet subgradient of norm at most `ε` certifies `ε`-M-stationarity. -/
theorem isEpsMStationary_of_mem_innerFrechetSubdiff {h : X → EReal} {x v : X} {ε : ℝ}
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff h x) (hnorm : ‖v‖ ≤ ε) :
    IsEpsMStationary h x ε :=
  isEpsMStationary_of_mem_innerLimitingSubdiff
    (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff h x hv) hnorm

/-- Composite `ε`-M-stationarity equivalence: when `f` is `C¹` at `x`,
`IsEpsMStationary (f + g) x ε` holds iff `∂g(x)` is nonempty and `dist(-∇f(x), ∂g(x)) ≤ ε`. -/
theorem isEpsMStationary_erealCompositeObj_iff [CompleteSpace X] {f : X → ℝ} {g : X → EReal}
    {x : X} {ε : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    IsEpsMStationary (TauCeti.erealCompositeObj f g) x ε ↔
      (VariationalAnalysis.innerLimitingSubdiff g x).Nonempty ∧
        Metric.infDist (-gradient f x) (VariationalAnalysis.innerLimitingSubdiff g x) ≤ ε := by
  have himg : VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) x =
      (fun w ↦ gradient f x + w) '' VariationalAnalysis.innerLimitingSubdiff g x := by
    rw [innerLimitingSubdiff_erealCompositeObj_eq hf, Set.singleton_add]
  have hne_iff :
      (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) x).Nonempty ↔
        (VariationalAnalysis.innerLimitingSubdiff g x).Nonempty := by
    rw [himg, Set.image_nonempty]
  have h0 : (0 : X) = (fun w ↦ gradient f x + w) (-gradient f x) := by simp
  have hiso : Isometry (fun w : X ↦ gradient f x + w) := Isometry.of_dist_eq fun u v ↦ by
    simp [dist_eq_norm]
  have hdist : Metric.infDist (0 : X)
      (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) x) =
      Metric.infDist (-gradient f x) (VariationalAnalysis.innerLimitingSubdiff g x) := by
    rw [himg]
    conv_lhs => rw [h0]
    exact Metric.infDist_image hiso
  rw [isEpsMStationary_iff, hne_iff, hdist]

/-- Proximal residual stationarity bound: if `xBar ∈ highOrderProxOp g 2 γ (x - γ • gradient f x)`
with `0 < γ` and `‖(1 / γ) • (xBar - x) - gradient f xBar + gradient f x‖ ≤ ε`, then `xBar` is
`ε`-M-stationary for `f + g`. -/
theorem isEpsMStationary_of_mem_proxOp [CompleteSpace X] {f : X → ℝ} {g : X → EReal} {γ : ℝ}
    (hγ : 0 < γ) {x xBar : X} {ε : ℝ} (hf_diff : DifferentiableAt ℝ f xBar)
    (hxBar : xBar ∈ VariationalAnalysis.highOrderProxOp g 2 γ (x - γ • gradient f x))
    (hres : ‖(1 / γ) • (xBar - x) - gradient f xBar + gradient f x‖ ≤ ε) :
    IsEpsMStationary (TauCeti.erealCompositeObj f g) xBar ε := by
  refine isEpsMStationary_of_mem_innerFrechetSubdiff
    (residual_mem_innerFrechetSubdiff_of_mem_proxOp hγ hf_diff hxBar) ?_
  have hneg_vec :
      -((1 / γ) • (x - xBar) - gradient f x + gradient f xBar) =
        (1 / γ) • (xBar - x) - gradient f xBar + gradient f x := by
    rw [smul_sub, smul_sub]
    abel
  have hneg :
      ‖(1 / γ) • (x - xBar) - gradient f x + gradient f xBar‖ =
        ‖(1 / γ) • (xBar - x) - gradient f xBar + gradient f x‖ := by
    rw [← norm_neg, hneg_vec]
  rwa [hneg]

end Stationarity

end Papers.arxiv_2211_04827
end
