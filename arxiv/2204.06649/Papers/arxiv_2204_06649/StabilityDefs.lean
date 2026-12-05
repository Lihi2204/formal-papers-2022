module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.Defs
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.TopologicalShadowing
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

/-!
# Dynamical Expansiveness, Shadowing, and Topological Stability Definitions

This module formalizes the dynamical definitions from Section 4 of `arXiv:2204.06649v1`
(*Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces* by Henry Mauricio
Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms, together with basic bridges to uniform two-sided expansivity
and shadowing.

## Main declarations

- `Papers.«arxiv-2204.06649».IsTopologicallyStable`,
  `Papers.«arxiv-2204.06649».IsTopologicallyGHStable`: Walters' compact topological stability and
  Arbieto–Morales compact Gromov–Hausdorff topological stability.
- `Papers.«arxiv-2204.06649».IsCExpansiveStrictWith`,
  `Papers.«arxiv-2204.06649».IsCExpansiveWith`, `Papers.«arxiv-2204.06649».IsCExpansive`,
  `Papers.«arxiv-2204.06649».IsCTopologicallyStable`,
  `Papers.«arxiv-2204.06649».hasTwoSidedShadowing_of_hasTopologicalShadowing`:
  Lee–Nguyen–Yang variable-scale `𝒞(X)`-expansiveness and topological stability over canonical
  `Dynamics.PositiveContinuousMap` and `Dynamics.HasTopologicalShadowing`, plus the compact bridge
  to `Dynamics.HasTwoSidedShadowing` (Remark 4.2, L1152–1154).
- `Papers.«arxiv-2204.06649».IsRelaxedPointedGHApprox`,
  `Papers.«arxiv-2204.06649».IsTopologicallyPointedGHStableLiteral`,
  `Papers.«arxiv-2204.06649».IsBoundedDiamPointedGHStable`,
  `Papers.«arxiv-2204.06649».IsCTopologicallyGHStable`: literal and repaired pointed
  Gromov–Hausdorff topological stability predicates.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4
  (L1094–1162).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

universe u

/-! ### Compact Walters and Gromov–Hausdorff topological stability -/

/-- Walters' topological stability for a homeomorphism `f : X ≃ₜ X` of a metric space `X`. -/
def IsTopologicallyStable {X : Type*} [MetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X,
    ec0Dist (⇑f) (⇑g) < ENNReal.ofReal δ →
      ∃ h : C(X, X), ec0Dist (⇑h) id < ENNReal.ofReal ε ∧ Function.Semiconj h g f

@[simp, grind =]
theorem isTopologicallyStable_iff {X : Type*} [MetricSpace X] {f : X ≃ₜ X} :
    IsTopologicallyStable f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X,
        ec0Dist (⇑f) (⇑g) < ENNReal.ofReal δ →
          ∃ h : C(X, X), ec0Dist (⇑h) id < ENNReal.ofReal ε ∧ Function.Semiconj h g f := Iff.rfl

/-- Arbieto–Morales compact Gromov–Hausdorff topological stability (`GH`-stability) for a
homeomorphism `f : X ≃ₜ X` of a metric space `X : Type u`, quantified over all nonempty compact
metric spaces `Y : Type u` and homeomorphisms `g : Y ≃ₜ Y`. -/
def IsTopologicallyGHStable {X : Type u} [MetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
      c0GHDist (⇑f) (⇑g) < δ →
        ∃ h : C(Y, X), IsGHApprox ε h ∧ Function.Semiconj h g f

/-- Unfolding lemma for `IsTopologicallyGHStable`. -/
theorem isTopologicallyGHStable_def {X : Type u} [MetricSpace X] (f : X ≃ₜ X) :
    IsTopologicallyGHStable f =
      (∀ ε > 0, ∃ δ > 0,
        ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
          c0GHDist (⇑f) (⇑g) < δ →
            ∃ h : C(Y, X), IsGHApprox ε h ∧ Function.Semiconj h g f) := rfl

/-! ### Variable-scale `𝒞(X)`-expansiveness, shadowing, and topological stability -/

/-- Integer powers of `f.toEquiv : X ≃ X` agree pointwise with integer powers of `f : X ≃ₜ X`. -/
theorem homeomorph_toEquiv_zpow_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℤ) (x : X) : (f.toEquiv ^ n) x = (f ^ n) x := by
  let φ : (X ≃ₜ X) →* (X ≃ X) :=
    { toFun := Homeomorph.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ f n).symm x

/-- Strict-inequality `𝒞(X)`-expansiveness with fixed scale `e ∈ 𝒞(X)` (`dist < e`). -/
def IsCExpansiveStrictWith {X : Type*} [MetricSpace X] (e : Dynamics.PositiveContinuousMap X)
    (f : X ≃ₜ X) : Prop :=
  ∀ ⦃x y : X⦄, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) < e ((f ^ n) x)) → x = y

/-- Non-strict `𝒞(X)`-expansiveness with fixed scale `e ∈ 𝒞(X)` (`dist ≤ e`, Lee–Nguyen–Yang). -/
def IsCExpansiveWith {X : Type*} [MetricSpace X] (e : Dynamics.PositiveContinuousMap X)
    (f : X ≃ₜ X) : Prop :=
  ∀ ⦃x y : X⦄, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ e ((f ^ n) x)) → x = y

/-- Metric `𝒞(X)`-expansiveness of a homeomorphism `f : X ≃ₜ X`: existence of `δ ∈ 𝒞(X)` such
that `(∀ n : ℤ, dist (f^n x) (f^n y) < δ (f^n x)) → x = y`. -/
def IsCExpansive {X : Type*} [MetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∃ δ : Dynamics.PositiveContinuousMap X, IsCExpansiveStrictWith δ f

@[simp, grind =]
theorem isCExpansive_iff {X : Type*} [MetricSpace X] {f : X ≃ₜ X} :
    IsCExpansive f ↔ ∃ δ : Dynamics.PositiveContinuousMap X, IsCExpansiveStrictWith δ f := Iff.rfl

/-- Equivalence of strict (`<`) and non-strict (`≤`) existence of a `𝒞(X)`-expansive function. -/
theorem isCExpansive_iff_exists_isCExpansiveWith {X : Type*} [MetricSpace X] {f : X ≃ₜ X} :
    IsCExpansive f ↔ ∃ e : Dynamics.PositiveContinuousMap X, IsCExpansiveWith e f := by
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ.divConst 2 zero_lt_two, fun x y hxy ↦ hδ fun n ↦ ?_⟩
    have hle := hxy n
    rw [Dynamics.PositiveContinuousMap.divConst_apply] at hle
    linarith [δ.pos ((f ^ n) x)]
  · rintro ⟨e, he⟩
    exact ⟨e, fun x y hxy ↦ he fun n ↦ (hxy n).le⟩

/-- Every constant-scale two-sided expansive homeomorphism (`Dynamics.IsTwoSidedExpansive`) is
`𝒞(X)`-expansive. -/
theorem isCExpansive_of_isTwoSidedExpansive {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    (hf : Dynamics.IsTwoSidedExpansive f) : IsCExpansive f := by
  rw [Dynamics.isTwoSidedExpansive_iff] at hf
  rcases hf with ⟨c, hc⟩
  rw [Dynamics.isTwoSidedExpansiveWith_iff] at hc
  exact isCExpansive_iff_exists_isCExpansiveWith.mpr
    ⟨Dynamics.PositiveContinuousMap.const (X := X) c hc.1, fun x y hxy ↦ hc.2 fun n ↦ by
      simpa [Dynamics.PositiveContinuousMap.const_apply] using hxy n⟩

/-- On a nonempty compact metric space, `Dynamics.HasTopologicalShadowing f.toEquiv` implies the
classical uniform pseudo-orbit tracing property `Dynamics.HasTwoSidedShadowing` via constant
positive functions and attainment of the positive minimum of `δ ∈ 𝒞(X)` on compact `X`. -/
theorem hasTwoSidedShadowing_of_hasTopologicalShadowing {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X}
    (hf : Dynamics.HasTopologicalShadowing f.toEquiv) : Dynamics.HasTwoSidedShadowing f := by
  rw [Dynamics.hasTwoSidedShadowing_iff]
  intro ε hε
  obtain ⟨δ, hδ⟩ := Dynamics.hasTopologicalShadowing_iff.mp hf
    (Dynamics.PositiveContinuousMap.const (X := X) ε hε)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty δ.continuous.continuousOn
  refine ⟨δ x₀, δ.pos x₀, fun ξ hξ ↦ ?_⟩
  rw [Dynamics.isTwoSidedPseudoOrbit_iff] at hξ
  obtain ⟨z, hz⟩ := hδ ξ (Dynamics.isTopologicalPseudoOrbit_iff.mpr fun n ↦
    (hξ.2 n).trans_le (hx₀ (mem_univ (f (ξ n)))))
  rw [Dynamics.topologicalShadows_iff] at hz
  refine ⟨z, Dynamics.twoSidedShadows_iff.mpr ⟨hε, fun n ↦ ?_⟩⟩
  have hzn := hz n
  rw [homeomorph_toEquiv_zpow_apply, Dynamics.PositiveContinuousMap.const_apply] at hzn
  exact hzn

/-- Variable-scale `𝒞(X)`-topological stability of Lee–Nguyen–Yang for `f : X ≃ₜ X`. -/
def IsCTopologicallyStable {X : Type*} [MetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ ε : Dynamics.PositiveContinuousMap X, ∃ δ : Dynamics.PositiveContinuousMap X,
    ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) < δ (f x)) →
      ∃ h : C(X, X), Function.Semiconj h g f ∧ ∀ x : X, dist (h x) x < ε (h x)

@[simp, grind =]
theorem isCTopologicallyStable_iff {X : Type*} [MetricSpace X] {f : X ≃ₜ X} :
    IsCTopologicallyStable f ↔
      ∀ ε : Dynamics.PositiveContinuousMap X, ∃ δ : Dynamics.PositiveContinuousMap X,
        ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) < δ (f x)) →
          ∃ h : C(X, X), Function.Semiconj h g f ∧ ∀ x : X, dist (h x) x < ε (h x) := Iff.rfl

/-! ### Pointed Gromov–Hausdorff topological stability predicates -/

/-- Relaxed pointed `ε`-approximation (`dist (h y) x < ε`, distortion `< ε` on `ball y (1 / ε)`,
and `ε`-covering of `ball x (1 / ε - ε)`), capturing the pointed proximity properties of a
shadowing semiconjugacy `h : Y → X` whose basepoint value `h y` traces `x` within `ε`. -/
def IsRelaxedPointedGHApprox {Y X : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]
    (ε : ℝ) (y : Y) (x : X) (h : Y → X) : Prop :=
  0 < ε ∧ dist (h y) x < ε ∧
    edistortionOn h (Metric.ball y (1 / ε)) < ENNReal.ofReal ε ∧
    Metric.ball x (1 / ε - ε) ⊆ epsTube ε (h '' Metric.ball y (1 / ε))

@[simp, grind =]
theorem isRelaxedPointedGHApprox_iff {Y X : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace X]
    {ε : ℝ} {y : Y} {x : X} {h : Y → X} :
    IsRelaxedPointedGHApprox ε y x h ↔
      0 < ε ∧ dist (h y) x < ε ∧
        edistortionOn h (Metric.ball y (1 / ε)) < ENNReal.ofReal ε ∧
        Metric.ball x (1 / ε - ε) ⊆ epsTube ε (h '' Metric.ball y (1 / ε)) := Iff.rfl

/-- Unconditional single-point pointed `GH`-stability predicate quantifying over proper
pointed metric spaces `(Y, y)` under the literal condition
`pointedC0GHEDist x f y g < ENNReal.ofReal (δ (f x))` (accepting either pointed
`IsRelaxedPointedGHApprox` or unpointed `IsGHApprox` proximity for the semiconjugacy `h`). -/
def IsTopologicallyPointedGHStableLiteral {X : Type u} [MetricSpace X] (x : X) (f : X ≃ₜ X) :
    Prop :=
  ∀ ε : Dynamics.PositiveContinuousMap X, ∃ δ : Dynamics.PositiveContinuousMap X,
    ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (y : Y) (g : Y ≃ₜ Y),
      pointedC0GHEDist x f y g < ENNReal.ofReal (δ (f x)) →
        ∃ h : C(Y, X),
          (IsRelaxedPointedGHApprox (ε x) y x h ∨ IsGHApprox (ε x) h) ∧
            Function.Semiconj h g f

/-- Bounded-diameter pointed `GH`-stability of `(X, x, f)`: for every diameter bound `D > 0` and
scale `ε > 0`, there exists `δ > 0` such that every pointed metric space `(Y, y)` of diameter at
most `D` and homeomorphism `g : Y ≃ₜ Y` with `pointedC0GHEDist x f y g < ENNReal.ofReal δ`
admits a continuous semiconjugacy `h : C(Y, X)` with `IsRelaxedPointedGHApprox ε y x h` and
`Semiconj h g f`. -/
def IsBoundedDiamPointedGHStable {X : Type u} [MetricSpace X] (x : X) (f : X ≃ₜ X) : Prop :=
  ∀ D > 0, ∀ ε > 0, ∃ δ > 0,
    ∀ (Y : Type u) [MetricSpace Y] (y : Y) (g : Y ≃ₜ Y),
      (∀ q₁ q₂ : Y, dist q₁ q₂ ≤ D) →
      pointedC0GHEDist x f y g < ENNReal.ofReal δ →
        ∃ h : C(Y, X), IsRelaxedPointedGHApprox ε y x h ∧ Function.Semiconj h g f

/-- Variable-scale `𝒞(X)`-Gromov–Hausdorff stability of `(X, x, f)` on general (possibly
non-compact) metric spaces `(Y, y)`: for every `ε ∈ 𝒞(X)` and scalar `ε₀ > 0`, there exist
`δ ∈ 𝒞(X)` and `δ₀ > 0` such that whenever `j : Y → X` is a pointed `δ₀`-approximation satisfying
global `δ`-equivariance `dist (f (j q)) (j (g q)) < δ (f (j q))` and local `δ`-distortion, there
is a continuous semiconjugacy `h : C(Y, X)` with `Semiconj h g f`, `dist (h q) (j q) < ε (h q)`
for all `q : Y`, and `IsRelaxedPointedGHApprox ε₀ y x h`. -/
def IsCTopologicallyGHStable {X : Type u} [MetricSpace X] (x : X) (f : X ≃ₜ X) : Prop :=
  ∀ (ε : Dynamics.PositiveContinuousMap X) (ε₀ : ℝ), 0 < ε₀ →
    ∃ (δ : Dynamics.PositiveContinuousMap X) (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ (Y : Type u) [MetricSpace Y] (y : Y) (g : Y ≃ₜ Y) (j : Y → X),
        IsPointedGHApprox δ₀ y x j →
        (∀ q : Y, dist (f (j q)) (j (g q)) < δ (f (j q))) →
        (∀ q₁ q₂ : Y, dist q₁ q₂ < δ₀ → dist (j q₁) (j q₂) < dist q₁ q₂ + δ (j q₁)) →
          ∃ h : C(Y, X), Function.Semiconj h g f ∧
            (∀ q : Y, dist (h q) (j q) < ε (h q)) ∧
            IsRelaxedPointedGHApprox ε₀ y x h

end Papers.arxiv_2204_06649
