module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2211_07694.CompactDuality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Higher-Dimensional Assets: Differential Carriers, Smoothness, and Ray-Convexity Counterexample

This module develops the differential carriers and smoothness API for Section 5 of
Ennaji–Mérigot–Nenna–Pass (`arXiv:2211.07694v1`) under standard Lean axioms, together with a
two-dimensional counterexample motivating the ray-convexity hypothesis for Monge graphical
concentration. The repaired Monge graphical concentration and uniqueness theorems and the local
Lipschitz submanifold support dimension bounds are proved in
`Papers.«arxiv-2211.07694».HigherDimMonge`.

## Main declarations

* `Papers.«arxiv-2211.07694».gradX1`, `Papers.«arxiv-2211.07694».gradX2`,
  `Papers.«arxiv-2211.07694».mixedHessian12`,
  `Papers.«arxiv-2211.07694».IsMixedDiffPos`: partial Euclidean gradients, the mixed
  second-order operator $D^2_{x_1 x_2} b(x_1, x_2)$, and the positive differential condition
  $\langle D_{x_2} b(x_1, x_2), [D^2_{x_1 x_2} b(x_1, x_2)]^{-1} D_{x_1} b(x_1, x_2) \rangle > 0$.
* `Papers.«arxiv-2211.07694».IsRayConvexSet`,
  `Papers.«arxiv-2211.07694».IsContainedInLipschitzSubmanifoldOfDimAtMost`: ray-convexity for
  positive radial segments and containment in global Lipschitz graphs in linearly adapted Euclidean
  coordinates.
* `Papers.«arxiv-2211.07694».contDiff_uncurry_gradX1`,
  `Papers.«arxiv-2211.07694».contDiff_uncurry_gradX2`,
  `Papers.«arxiv-2211.07694».continuous_uncurry_mixedHessian12`,
  `Papers.«arxiv-2211.07694».hasFDerivAt_fst_payoff`,
  `Papers.«arxiv-2211.07694».hasFDerivAt_snd_payoff`,
  `Papers.«arxiv-2211.07694».hasFDerivAt_gradX1_snd`: $C^1$ regularity of partial gradients,
  continuity of `mixedHessian12`, and slice Fréchet derivative formulas for $C^2$ payoffs.
* `Papers.«arxiv-2211.07694».counterexample_unmodified_higherDimMonge`: two-dimensional Euclidean
  counterexample on compact convex rectangles with nonempty interior demonstrating that without
  ray-convexity of the twisted gradient image $D_{x_1} b(x_1, X_2)$, optimal risk couplings need
  neither concentrate on a graph over $x_1$ nor be unique.

## Source correspondence

* Section 5 (`\label{section:hdim}`, `\label{prop: higher dimensional assets monge sol}`,
  `\label{eqn: multi-marginal differential condition}`, lines 731–793):
  `gradX1`, `gradX2`, `mixedHessian12`, `IsMixedDiffPos`, `IsRayConvexSet`,
  `IsContainedInLipschitzSubmanifoldOfDimAtMost`, `counterexample_unmodified_higherDimMonge`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 0. Partial Euclidean gradients, mixed Hessians, ray-convexity, and Lipschitz graphs -/

/-- The partial Euclidean gradient $D_{x_1} b(x_1, x_2) \in \mathbb{R}^n$ of a payoff
`b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` with respect to its first vector
argument `x₁`. -/
def gradX1 {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y₁ ↦ b (y₁, x₂)) x₁)

/-- Definitional equality for `gradX1`. -/
theorem gradX1_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    gradX1 b x₁ x₂ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y₁ ↦ b (y₁, x₂)) x₁) := by
  rfl

/-- Pointwise inner-product characterization of `gradX1`. -/
@[simp, grind =]
theorem inner_gradX1 {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradX1 b x₁ x₂) v = fderiv ℝ (fun y₁ ↦ b (y₁, x₂)) x₁ v :=
  InnerProductSpace.toDual_symm_apply

/-- The partial Euclidean gradient $D_{x_2} b(x_1, x_2) \in \mathbb{R}^n$ of a payoff
`b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` with respect to its second vector
argument `x₂`. -/
def gradX2 {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y₂ ↦ b (x₁, y₂)) x₂)

/-- Definitional equality for `gradX2`. -/
theorem gradX2_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    gradX2 b x₁ x₂ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y₂ ↦ b (x₁, y₂)) x₂) := by
  rfl

/-- Pointwise inner-product characterization of `gradX2`. -/
@[simp, grind =]
theorem inner_gradX2 {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradX2 b x₁ x₂) v = fderiv ℝ (fun y₂ ↦ b (x₁, y₂)) x₂ v :=
  InnerProductSpace.toDual_symm_apply

/-- The mixed second-order derivative operator $D^2_{x_1 x_2} b(x_1, x_2)$ on
`EuclideanSpace ℝ (Fin n)`, sending a perturbation `v` in `x₂` to the directional derivative of
`y₂ ↦ gradX1 b x₁ y₂` at `x₂` along `v`. -/
def mixedHessian12 {n : ℕ} (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun y₂ ↦ gradX1 b x₁ y₂) x₂

/-- Definitional equality for `mixedHessian12`. -/
theorem mixedHessian12_def {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    mixedHessian12 b x₁ x₂ = fderiv ℝ (fun y₂ ↦ gradX1 b x₁ y₂) x₂ := by
  rfl

/-- Pointwise evaluation of `mixedHessian12`. -/
@[simp, grind =]
theorem mixedHessian12_apply {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ v : EuclideanSpace ℝ (Fin n)) :
    mixedHessian12 b x₁ x₂ v = fderiv ℝ (fun y₂ ↦ gradX1 b x₁ y₂) x₂ v := by
  rfl

/-- The positive mixed second-order differential condition at `(x₁, x₂)`: the mixed Hessian
`mixedHessian12 b x₁ x₂` is invertible as a continuous linear equivalence `e`, and
`0 < inner ℝ (gradX2 b x₁ x₂) (e.symm (gradX1 b x₁ x₂))`. -/
def IsMixedDiffPos {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    e.toContinuousLinearMap = mixedHessian12 b x₁ x₂ ∧
      0 < inner ℝ (gradX2 b x₁ x₂) (e.symm (gradX1 b x₁ x₂))

/-- Definitional equality for `IsMixedDiffPos`. -/
theorem isMixedDiffPos_def {n : ℕ}
    (b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    IsMixedDiffPos b x₁ x₂ =
      ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        e.toContinuousLinearMap = mixedHessian12 b x₁ x₂ ∧
          0 < inner ℝ (gradX2 b x₁ x₂) (e.symm (gradX1 b x₁ x₂)) := by
  rfl

/-- Equivalence characterization of `IsMixedDiffPos`. -/
@[simp, grind =]
theorem isMixedDiffPos_iff {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    IsMixedDiffPos b x₁ x₂ ↔
      ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        e.toContinuousLinearMap = mixedHessian12 b x₁ x₂ ∧
          0 < inner ℝ (gradX2 b x₁ x₂) (e.symm (gradX1 b x₁ x₂)) := by
  rfl

/-- A subset `S` of a real scalar-multiplication space is ray-convex when every positive radial
segment between `v ∈ S` and `c • v ∈ S` (`1 ≤ c`) remains inside `S`. -/
def IsRayConvexSet {E : Type*} [SMul ℝ E] (S : Set E) : Prop :=
  ∀ v ∈ S, ∀ c : ℝ, 1 ≤ c → c • v ∈ S → ∀ s ∈ Set.Icc (1 : ℝ) c, s • v ∈ S

/-- Definitional equality for `IsRayConvexSet`. -/
theorem isRayConvexSet_def {E : Type*} [SMul ℝ E] (S : Set E) :
    IsRayConvexSet S =
      ∀ v ∈ S, ∀ c : ℝ, 1 ≤ c → c • v ∈ S → ∀ s ∈ Set.Icc (1 : ℝ) c, s • v ∈ S := by
  rfl

/-- Equivalence characterization of `IsRayConvexSet`. -/
@[simp, grind =]
theorem isRayConvexSet_iff {E : Type*} [SMul ℝ E] {S : Set E} :
    IsRayConvexSet S ↔
      ∀ v ∈ S, ∀ c : ℝ, 1 ≤ c → c • v ∈ S → ∀ s ∈ Set.Icc (1 : ℝ) c, s • v ∈ S := by
  rfl

/-- Every convex subset of a real vector space is ray-convex. -/
theorem Convex.isRayConvexSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) : IsRayConvexSet S := by
  intro v hv c hc hcv s hs
  rcases eq_or_lt_of_le hc with rfl | hlt
  · simpa [le_antisymm hs.2 hs.1] using hv
  · let θ : ℝ := (s - 1) / (c - 1)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hc)
    have hθ1 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hs.2 1)
      linarith
    have hcomb : (1 - θ) • v + θ • (c • v) = s • v := by
      rw [smul_smul, ← add_smul]; congr 1
      have hne : c - 1 ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp [θ]; field_simp [hne]; ring
    exact hcomb ▸ hS hv hcv hθ1 hθ0 (by ring)

/-- Containment of a subset `S ⊆ ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` inside a
global Lipschitz graph of dimension `d ≤ k` in linearly adapted Euclidean coordinates. -/
def IsContainedInLipschitzSubmanifoldOfDimAtMost {n : ℕ} (k : ℕ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ d ≤ k,
    ∃ (e : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (2 * n + 1 - d))))
      (K : ℝ≥0)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * n + 1 - d))),
      LipschitzWith K g ∧ S ⊆ {z | (e z).2 = g (e z).1}

/-- Definitional equality for `IsContainedInLipschitzSubmanifoldOfDimAtMost`. -/
theorem isContainedInLipschitzSubmanifoldOfDimAtMost_def {n : ℕ} (k : ℕ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsContainedInLipschitzSubmanifoldOfDimAtMost k S =
      ∃ d ≤ k,
        ∃ (e : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (2 * n + 1 - d))))
          (K : ℝ≥0)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * n + 1 - d))),
          LipschitzWith K g ∧ S ⊆ {z | (e z).2 = g (e z).1} := by
  rfl

/-- Equivalence characterization of `IsContainedInLipschitzSubmanifoldOfDimAtMost`. -/
@[simp, grind =]
theorem isContainedInLipschitzSubmanifoldOfDimAtMost_iff {n : ℕ} {k : ℕ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsContainedInLipschitzSubmanifoldOfDimAtMost k S ↔
      ∃ d ≤ k,
        ∃ (e : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (2 * n + 1 - d))))
          (K : ℝ≥0)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * n + 1 - d))),
          LipschitzWith K g ∧ S ⊆ {z | (e z).2 = g (e z).1} := by
  rfl

/-- Monotonicity of `IsContainedInLipschitzSubmanifoldOfDimAtMost` in the dimension bound `k`. -/
theorem IsContainedInLipschitzSubmanifoldOfDimAtMost.mono {n k₁ k₂ : ℕ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (h : IsContainedInLipschitzSubmanifoldOfDimAtMost k₁ S) (hle : k₁ ≤ k₂) :
    IsContainedInLipschitzSubmanifoldOfDimAtMost k₂ S := by
  obtain ⟨d, hd, e, K, g, hg, hS⟩ := h
  exact ⟨d, hd.trans hle, e, K, g, hg, hS⟩

/-! #### Smoothness and derivative lemmas for `gradX1`, `gradX2`, and `mixedHessian12` -/

/-- If `b` is $C^2$, its first partial Euclidean gradient `(x₁, x₂) ↦ gradX1 b x₁ x₂` is $C^1$. -/
theorem contDiff_uncurry_gradX1 {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradX1 b p.1 p.2) := by
  have hdiff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hf : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (m := 1) (by norm_num)
  let L₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let L₂ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry
      |>.toContinuousLinearMap
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ gradX1 b p.1 p.2) =
      (L₂ ∘ L₁ ∘ fderiv ℝ b) := by
    funext p
    have hslice : HasFDerivAt (fun y₁ ↦ b (y₁, p.2))
        ((fderiv ℝ b p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) p.1 :=
      HasFDerivAt.comp (g := b) p.1 (hdiff p).hasFDerivAt (hasFDerivAt_prodMk_left p.1 p.2)
    simp [L₁, L₂, gradX1_def, hslice.fderiv]
  rw [heq]
  exact L₂.contDiff.comp (L₁.contDiff.comp hf)

/-- If `b` is $C^2$, its second partial Euclidean gradient `(x₁, x₂) ↦ gradX2 b x₁ x₂` is $C^1$. -/
theorem contDiff_uncurry_gradX2 {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradX2 b p.1 p.2) := by
  have hdiff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hf : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (m := 1) (by norm_num)
  let L₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ).flip
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let L₂ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry
      |>.toContinuousLinearMap
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ gradX2 b p.1 p.2) =
      (L₂ ∘ L₁ ∘ fderiv ℝ b) := by
    funext p
    have hslice : HasFDerivAt (fun y₂ ↦ b (p.1, y₂))
        ((fderiv ℝ b p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) p.2 :=
      HasFDerivAt.comp (g := b) p.2 (hdiff p).hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
    simp [L₁, L₂, gradX2_def, hslice.fderiv]
  rw [heq]
  exact L₂.contDiff.comp (L₁.contDiff.comp hf)

/-- If `b` is $C^2$, its mixed second-order operator `(x₁, x₂) ↦ mixedHessian12 b x₁ x₂` is
continuous. -/
theorem continuous_uncurry_mixedHessian12 {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mixedHessian12 b p.1 p.2) := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ gradX1 b p.1 p.2
  have hG : ContDiff ℝ 1 G := contDiff_uncurry_gradX1 hb
  have hG_diff : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hfG : Continuous (fderiv ℝ G) := (hG.fderiv_right (m := 0) (by norm_num)).continuous
  let R : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).flip
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mixedHessian12 b p.1 p.2) = R ∘ fderiv ℝ G := by
    funext p
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hslice : HasFDerivAt (fun y₂ ↦ G (p.1, y₂))
        ((fderiv ℝ G p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) p.2 :=
      HasFDerivAt.comp (g := G) p.2 (hG_diff p).hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
    rw [mixedHessian12_apply]
    change fderiv ℝ (fun y₂ ↦ G (p.1, y₂)) p.2 v = _
    rw [hslice.fderiv]
    rfl
  rw [heq]
  exact R.continuous.comp hfG

/-- First-variable Fréchet derivative of a $C^2$ payoff `b` represented via `gradX1`. -/
theorem hasFDerivAt_fst_payoff {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y₁ ↦ b (y₁, x₂))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradX1 b x₁ x₂)) x₁ := by
  have hd : DifferentiableAt ℝ (fun y₁ ↦ b (y₁, x₂)) x₁ :=
    ((hb.differentiable (by norm_num) (x₁, x₂)).hasFDerivAt.comp x₁
      (hasFDerivAt_prodMk_left x₁ x₂)).differentiableAt
  simpa [gradX1_def] using hd.hasFDerivAt

/-- Second-variable Fréchet derivative of a $C^2$ payoff `b` represented via `gradX2`. -/
theorem hasFDerivAt_snd_payoff {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y₂ ↦ b (x₁, y₂))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gradX2 b x₁ x₂)) x₂ := by
  have hd : DifferentiableAt ℝ (fun y₂ ↦ b (x₁, y₂)) x₂ :=
    ((hb.differentiable (by norm_num) (x₁, x₂)).hasFDerivAt.comp x₂
      (hasFDerivAt_prodMk_right x₁ x₂)).differentiableAt
  simpa [gradX2_def] using hd.hasFDerivAt

/-- Second-variable Fréchet derivative of `y₂ ↦ gradX1 b x₁ y₂` for a $C^2$ payoff `b`, given by
`mixedHessian12 b x₁ x₂`. -/
theorem hasFDerivAt_gradX1_snd {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y₂ ↦ gradX1 b x₁ y₂) (mixedHessian12 b x₁ x₂) x₂ := by
  have hG : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradX1 b p.1 p.2) :=
    (contDiff_uncurry_gradX1 hb).differentiable one_ne_zero
  have hd : DifferentiableAt ℝ (fun y₂ ↦ gradX1 b x₁ y₂) x₂ :=
    ((hG (x₁, x₂)).hasFDerivAt.comp x₂ (hasFDerivAt_prodMk_right x₁ x₂)).differentiableAt
  simpa [mixedHessian12_def] using hd.hasFDerivAt

/-! ### 1. Counterexample to the unmodified higher-dimensional Monge claim -/

section Counterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def ceVec2 (a b : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma ceVec2_zero (a b : ℝ) : ceVec2 a b 0 = a := rfl

private lemma ceVec2_one (a b : ℝ) : ceVec2 a b 1 = b := rfl

private lemma inner_ceVec2_left (a b : ℝ) (v : E2) :
    inner ℝ (ceVec2 a b) v = a * v 0 + b * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ceVec2, mul_comm]

private def ceBox2 (a₀ b₀ a₁ b₁ : ℝ) : Set E2 :=
  {x : E2 | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}

private lemma isClosed_ceBox2 (a₀ b₀ a₁ b₁ : ℝ) : IsClosed (ceBox2 a₀ b₀ a₁ b₁) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma isCompact_ceBox2 (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (ceBox2 a₀ b₀ a₁ b₁) := by
  let R : ℝ := max |a₀| |b₀| + max |a₁| |b₁| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) R)
    (isClosed_ceBox2 a₀ b₀ a₁ b₁) fun x hx ↦ ?_
  rw [mem_closedBall, dist_zero_right]
  have h0 : |x 0| ≤ max |a₀| |b₀| := abs_le_max_abs_abs hx.1.1 hx.1.2
  have h1 : |x 1| ≤ max |a₁| |b₁| := abs_le_max_abs_abs hx.2.1 hx.2.2
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [R]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  nlinarith [norm_nonneg x]

private lemma convex_ceBox2 (a₀ b₀ a₁ b₁ : ℝ) : Convex ℝ (ceBox2 a₀ b₀ a₁ b₁) := by
  let p₀ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p₁ : E2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  exact ((convex_Icc a₀ b₀).linear_preimage p₀).inter ((convex_Icc a₁ b₁).linear_preimage p₁)

private lemma interior_nonempty_ceBox2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    (interior (ceBox2 a₀ b₀ a₁ b₁)).Nonempty := by
  let U : Set E2 := {x : E2 | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hU_sub : U ⊆ ceBox2 a₀ b₀ a₁ b₁ := fun x hx ↦
    ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩
  refine ⟨ceVec2 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2), mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩⟩
  simp only [U, Set.mem_ofPred_eq, Set.mem_Ioo, ceVec2_zero, ceVec2_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma volume_ceBox2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (_h₁ : a₁ ≤ b₁) :
    volume (ceBox2 a₀ b₀ a₁ b₁) = ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹' ceBox2 a₀ b₀ a₁ b₁ =
      Set.univ.pi ![Set.Icc a₀ b₀, Set.Icc a₁ b₁] := by
    ext v
    simp only [Set.mem_preimage, ceBox2, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two]
    rfl
  rw [← hmp.measure_preimage (isClosed_ceBox2 a₀ b₀ a₁ b₁).measurableSet.nullMeasurableSet,
    hpre, volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]

private def ceC : ℝ := 4 * Real.exp 11

private def ceK : ℝ := Real.exp (2 * Real.pi)

private def ceG (y : E2) : E2 :=
  ceVec2 (Real.exp (y 0 + y 1) * Real.cos (y 1)) (Real.exp (y 0 + y 1) * Real.sin (y 1))

private def cePayoff (p : E2 × E2) : ℝ :=
  Real.exp (p.2 0 + p.2 1) * (p.1 0 * Real.cos (p.2 1) + p.1 1 * Real.sin (p.2 1)) +
    ceC * p.2 0 - ceK * p.2 1

private lemma contDiff_cePayoff : ContDiff ℝ 2 cePayoff := by
  let x₀ : E2 × E2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let x₁ : E2 × E2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let y₀ : E2 × E2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2)
  let y₁ : E2 × E2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2)
  have heq : cePayoff = fun p ↦
      Real.exp (y₀ p + y₁ p) * (x₀ p * Real.cos (y₁ p) + x₁ p * Real.sin (y₁ p)) +
        ceC * y₀ p - ceK * y₁ p := rfl
  rw [heq]
  exact (((Real.contDiff_exp.comp (y₀.contDiff.add y₁.contDiff)).mul
    ((x₀.contDiff.mul (Real.contDiff_cos.comp y₁.contDiff)).add
      (x₁.contDiff.mul (Real.contDiff_sin.comp y₁.contDiff)))).add
    (contDiff_const.mul y₀.contDiff)).sub (contDiff_const.mul y₁.contDiff)

private lemma gradX1_cePayoff (x₁ y : E2) : gradX1 cePayoff x₁ y = ceG y := by
  let L : E2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (ceG y)
  have heq : (fun z : E2 ↦ cePayoff (z, y)) =
      fun z ↦ L z + (ceC * y 0 - ceK * y 1) := by
    funext z
    have hL : L z = inner ℝ (ceG y) z := InnerProductSpace.toDual_apply_apply
    rw [hL]
    dsimp only [cePayoff, ceG]
    rw [inner_ceVec2_left]
    ring
  have hf : HasFDerivAt (fun z : E2 ↦ cePayoff (z, y)) L x₁ := by
    rw [heq]
    exact L.hasFDerivAt.add_const _
  rw [gradX1_def, hf.fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply (ceG y)

private lemma injOn_gradX1_cePayoff (x₁ : E2) :
    Set.InjOn (gradX1 cePayoff x₁) (ceBox2 (-1) 1 0 (5 * Real.pi / 2)) := by
  intro y hy y' hy' hEq
  rw [gradX1_cePayoff, gradX1_cePayoff] at hEq
  have h0 : Real.exp (y 0 + y 1) * Real.cos (y 1) =
      Real.exp (y' 0 + y' 1) * Real.cos (y' 1) := by
    simpa [ceG, ceVec2_zero] using congr_arg (fun v : E2 ↦ v 0) hEq
  have h1 : Real.exp (y 0 + y 1) * Real.sin (y 1) =
      Real.exp (y' 0 + y' 1) * Real.sin (y' 1) := by
    simpa [ceG, ceVec2_one] using congr_arg (fun v : E2 ↦ v 1) hEq
  have hexp_sq : Real.exp (y 0 + y 1) ^ 2 = Real.exp (y' 0 + y' 1) ^ 2 := by
    calc Real.exp (y 0 + y 1) ^ 2
        = Real.exp (y 0 + y 1) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (Real.exp (y 0 + y 1) * Real.cos (y 1)) ^ 2 +
            (Real.exp (y 0 + y 1) * Real.sin (y 1)) ^ 2 := by ring
      _ = (Real.exp (y' 0 + y' 1) * Real.cos (y' 1)) ^ 2 +
            (Real.exp (y' 0 + y' 1) * Real.sin (y' 1)) ^ 2 := by rw [h0, h1]
      _ = Real.exp (y' 0 + y' 1) ^ 2 * (Real.cos (y' 1) ^ 2 + Real.sin (y' 1) ^ 2) := by ring
      _ = Real.exp (y' 0 + y' 1) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hexp_eq : Real.exp (y 0 + y 1) = Real.exp (y' 0 + y' 1) := by
    nlinarith [Real.exp_pos (y 0 + y 1), Real.exp_pos (y' 0 + y' 1)]
  have hsum : y 0 + y 1 = y' 0 + y' 1 := Real.exp_injective hexp_eq
  have hne : Real.exp (y' 0 + y' 1) ≠ 0 := (Real.exp_pos _).ne'
  have hcos : Real.cos (y 1) = Real.cos (y' 1) :=
    mul_left_cancel₀ hne (hexp_eq ▸ h0)
  have hsin : Real.sin (y 1) = Real.sin (y' 1) :=
    mul_left_cancel₀ hne (hexp_eq ▸ h1)
  have hcos_diff : Real.cos |y 1 - y' 1| = 1 := by
    rw [Real.cos_abs, Real.cos_sub, hcos, hsin]
    simpa [sq] using Real.cos_sq_add_sin_sq (y' 1)
  have habs_lt : |y 1 - y' 1| < Real.pi := by
    have hdiff : y 1 - y' 1 = y' 0 - y 0 := by linarith
    have hle2 : |y' 0 - y 0| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hy.1.2, hy'.1.1], by linarith [hy.1.1, hy'.1.2]⟩
    have hle2' : |y 1 - y' 1| ≤ 2 := hdiff ▸ hle2
    linarith [Real.pi_gt_three]
  have hy1_eq : y 1 = y' 1 := by
    by_contra hne1
    have hpos : 0 < |y 1 - y' 1| := abs_pos.mpr (sub_ne_zero.mpr hne1)
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, habs_lt.le⟩ hpos
    rw [Real.cos_zero, hcos_diff] at hlt
    exact lt_irrefl 1 hlt
  have hy0_eq : y 0 = y' 0 := by linarith
  ext i
  fin_cases i
  · exact hy0_eq
  · exact hy1_eq

private lemma isMixedDiffPos_cePayoff {x₁ y : E2}
    (hx₁ : x₁ ∈ ceBox2 1 2 (-1) 1) (hy : y ∈ ceBox2 (-1) 1 0 (5 * Real.pi / 2)) :
    IsMixedDiffPos cePayoff x₁ y := by
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e₀ : E2 := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let e₁ : E2 := PiLp.single 2 (1 : Fin 2) (1 : ℝ)
  let r : ℝ := Real.exp (y 0 + y 1)
  let c : ℝ := Real.cos (y 1)
  let s : ℝ := Real.sin (y 1)
  let l₀ : E2 →L[ℝ] ℝ := (r * c) • p₀ + (r * (c - s)) • p₁
  let l₁ : E2 →L[ℝ] ℝ := (r * s) • p₀ + (r * (s + c)) • p₁
  let A : E2 →L[ℝ] E2 := l₀.smulRight e₀ + l₁.smulRight e₁
  have hG_eq : ceG = fun z : E2 ↦
      (Real.exp (p₀ z + p₁ z) * Real.cos (p₁ z)) • e₀ +
        (Real.exp (p₀ z + p₁ z) * Real.sin (p₁ z)) • e₁ := by
    ext z i
    fin_cases i <;> simp [ceG, ceVec2, p₀, p₁, e₀, e₁]
  have hexp : HasFDerivAt (fun z : E2 ↦ Real.exp (p₀ z + p₁ z)) (r • (p₀ + p₁)) y := by
    have hsum : HasFDerivAt (fun z : E2 ↦ p₀ z + p₁ z) (p₀ + p₁) y :=
      p₀.hasFDerivAt.add p₁.hasFDerivAt
    simpa [r, p₀, p₁] using hsum.exp
  have hf₀ : HasFDerivAt (fun z : E2 ↦ Real.exp (p₀ z + p₁ z) * Real.cos (p₁ z)) l₀ y := by
    have hcos : HasFDerivAt (fun z : E2 ↦ Real.cos (p₁ z)) ((-s) • p₁) y := by
      simpa [s, p₁] using p₁.hasFDerivAt.cos
    convert hexp.mul hcos using 1
    ext v
    simp only [l₀, add_apply, smul_apply, smul_eq_mul, neg_mul, p₀, p₁, c, s, r, PiLp.proj_apply]
    ring
  have hf₁ : HasFDerivAt (fun z : E2 ↦ Real.exp (p₀ z + p₁ z) * Real.sin (p₁ z)) l₁ y := by
    have hsin : HasFDerivAt (fun z : E2 ↦ Real.sin (p₁ z)) (c • p₁) y := by
      simpa [c, p₁] using p₁.hasFDerivAt.sin
    convert hexp.mul hsin using 1
    ext v
    simp only [l₁, add_apply, smul_apply, smul_eq_mul, p₀, p₁, c, s, r, PiLp.proj_apply]
    ring
  have hG_fderiv : HasFDerivAt ceG A y := by
    rw [hG_eq]
    exact (hf₀.smul_const e₀).add (hf₁.smul_const e₁)
  have hMH : mixedHessian12 cePayoff x₁ y = A := by
    rw [mixedHessian12_def, show (fun y₂ ↦ gradX1 cePayoff x₁ y₂) = ceG from
      funext (gradX1_cePayoff x₁), hG_fderiv.fderiv]
  let m₀ : E2 →L[ℝ] ℝ := (r⁻¹ * (c + s)) • p₀ + (r⁻¹ * (s - c)) • p₁
  let m₁ : E2 →L[ℝ] ℝ := (r⁻¹ * (-s)) • p₀ + (r⁻¹ * c) • p₁
  let B : E2 →L[ℝ] E2 := m₀.smulRight e₀ + m₁.smulRight e₁
  have hr_ne : r ≠ 0 := (Real.exp_pos _).ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (y 1)
  let einv : E2 ≃L[ℝ] E2 := ContinuousLinearEquiv.equivOfInverse A B
    (fun v ↦ by
      ext i
      fin_cases i
      · simp only [A, B, l₀, l₁, m₀, m₁, e₀, e₁, p₀, p₁, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Fin.zero_eta, mul_one, mul_zero, add_zero, zero_add]
        calc r⁻¹ * (c + s) * (r * c * v 0 + r * (c - s) * v 1) +
              r⁻¹ * (s - c) * (r * s * v 0 + r * (s + c) * v 1)
            = (r⁻¹ * r) * ((c ^ 2 + s ^ 2) * v 0) := by ring
          _ = v 0 := by rw [inv_mul_cancel₀ hr_ne, hcs]; ring
      · simp only [A, B, l₀, l₁, m₀, m₁, e₀, e₁, p₀, p₁, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Fin.mk_one, mul_zero, mul_one, zero_add, add_zero]
        calc r⁻¹ * -s * (r * c * v 0 + r * (c - s) * v 1) +
              r⁻¹ * c * (r * s * v 0 + r * (s + c) * v 1)
            = (r⁻¹ * r) * ((c ^ 2 + s ^ 2) * v 1) := by ring
          _ = v 1 := by rw [inv_mul_cancel₀ hr_ne, hcs]; ring)
    (fun w ↦ by
      ext i
      fin_cases i
      · simp only [A, B, l₀, l₁, m₀, m₁, e₀, e₁, p₀, p₁, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Fin.zero_eta, mul_one, mul_zero, add_zero, zero_add]
        calc r * c * (r⁻¹ * (c + s) * w 0 + r⁻¹ * (s - c) * w 1) +
              r * (c - s) * (r⁻¹ * -s * w 0 + r⁻¹ * c * w 1)
            = (r * r⁻¹) * ((c ^ 2 + s ^ 2) * w 0) := by ring
          _ = w 0 := by rw [mul_inv_cancel₀ hr_ne, hcs]; ring
      · simp only [A, B, l₀, l₁, m₀, m₁, e₀, e₁, p₀, p₁, add_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Fin.mk_one, mul_zero, mul_one, zero_add, add_zero]
        calc r * s * (r⁻¹ * (c + s) * w 0 + r⁻¹ * (s - c) * w 1) +
              r * (s + c) * (r⁻¹ * -s * w 0 + r⁻¹ * c * w 1)
            = (r * r⁻¹) * ((c ^ 2 + s ^ 2) * w 1) := by ring
          _ = w 1 := by rw [mul_inv_cancel₀ hr_ne, hcs]; ring)
  have he_symm : einv.symm (gradX1 cePayoff x₁ y) = e₀ := by
    apply einv.injective
    rw [einv.apply_symm_apply, gradX1_cePayoff]
    ext i
    fin_cases i <;>
      simp [einv, A, l₀, l₁, e₀, e₁, p₀, p₁, ceG, ceVec2, r, c, s]
  refine ⟨einv, hMH.symm, ?_⟩
  rw [he_symm, inner_gradX2]
  let y₀v : ℝ := y 0
  let y₁v : ℝ := y 1
  let q : ℝ → ℝ :=
    fun t ↦ Real.exp (y₀v + t + y₁v) * (x₁ 0 * c + x₁ 1 * s) + ceC * (y₀v + t) - ceK * y₁v
  have hline : (fun t : ℝ ↦ cePayoff (x₁, y + t • e₀)) = q := by
    funext t
    simp [cePayoff, q, y₀v, y₁v, e₀, c, s]
  have hq_deriv : HasDerivAt q (r * (x₁ 0 * c + x₁ 1 * s) + ceC) 0 := by
    have hlin1 : HasDerivAt (fun t : ℝ ↦ y₀v + t + y₁v) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add y₀v).add_const y₁v
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (y₀v + t + y₁v)) r 0 := by
      simpa [r, y₀v, y₁v] using hlin1.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ ceC * (y₀v + t)) ceC 0 := by
      simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_add y₀v).const_mul ceC
    simpa [q] using ((h1.mul_const (x₁ 0 * c + x₁ 1 * s)).add h2).sub_const (ceK * y₁v)
  have hf_dir : HasDerivAt (fun t : ℝ ↦ cePayoff (x₁, y + t • e₀))
      (fderiv ℝ (fun y₂ ↦ cePayoff (x₁, y₂)) y e₀) 0 := by
    have hy0 : y + (0 : ℝ) • e₀ = y := by simp
    have hpay : HasFDerivAt (fun y₂ ↦ cePayoff (x₁, y₂))
        (fderiv ℝ (fun y₂ ↦ cePayoff (x₁, y₂)) y) (y + (0 : ℝ) • e₀) := by
      rw [hy0]
      exact (hasFDerivAt_snd_payoff contDiff_cePayoff x₁ y).differentiableAt.hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ y + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add y
    exact hpay.comp_hasDerivAt 0 hcurve
  rw [hline] at hf_dir
  rw [hf_dir.unique hq_deriv]
  have habs_lin : |x₁ 0 * c + x₁ 1 * s| ≤ 3 := by
    have hx0 : |x₁ 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx₁.1.1], hx₁.1.2⟩
    have hx1 : |x₁ 1| ≤ 1 := abs_le.mpr hx₁.2
    calc |x₁ 0 * c + x₁ 1 * s|
        ≤ |x₁ 0 * c| + |x₁ 1 * s| := abs_add_le _ _
      _ = |x₁ 0| * |c| + |x₁ 1| * |s| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * 1 + 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one (y 1)
          · exact Real.abs_sin_le_one (y 1)
      _ = 3 := by norm_num
  have hr_le : r ≤ Real.exp 11 := by
    refine Real.exp_le_exp.mpr ?_
    linarith [hy.1.2, hy.2.2, Real.pi_lt_four]
  have hprod_ge : -3 * Real.exp 11 ≤ r * (x₁ 0 * c + x₁ 1 * s) := by
    have hlow : -3 ≤ x₁ 0 * c + x₁ 1 * s := (abs_le.mp habs_lin).1
    have hr_pos : 0 ≤ r := (Real.exp_pos _).le
    nlinarith
  dsimp [ceC]
  linarith [Real.exp_pos 11]

/-- **Counterexample to the unmodified higher-dimensional Monge claim (`arXiv:2211.07694v1`,
lines 739–746)**: in dimension `n = 2`, there exist compact convex rectangles
`X₁, X₂ ⊆ EuclideanSpace ℝ (Fin 2)` with nonempty interior, a smooth ($C^2$) payoff `b` satisfying
the global twist condition and `IsMixedDiffPos` throughout `X₁ × X₂`, a normalized bounded strictly
positive spectral function `α` (`volume {m ∈ [0, 1] | α m = 0} = 0`), a probability marginal
`μ₁ ≪ volume` on `X₁`, and a probability marginal `μ₂` on `X₂` admitting two distinct optimal
worst-case spectral risk couplings `γ₁ ≠ γ₂`: `γ₂` concentrates on a measurable Monge graph over
`x₁`, whereas `γ₁` (together with an optimal 3-marginal lift `π₁` placing zero mass on `{α = 0}`)
does not concentrate on the graph of any function over `x₁`. -/
theorem counterexample_unmodified_higherDimMonge :
    ∃ (X₁ X₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (α : ℝ → ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      (γ₁ γ₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)))
      (π₁ : Measure (∀ i : Fin 3,
        Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) i)),
      IsCompact X₁ ∧ Convex ℝ X₁ ∧ (interior X₁).Nonempty ∧
      IsCompact X₂ ∧ Convex ℝ X₂ ∧ (interior X₂).Nonempty ∧
      ContDiff ℝ 2 b ∧
      (∀ x₁ ∈ X₁, Set.InjOn (gradX1 b x₁) X₂) ∧
      (∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, IsMixedDiffPos b x₁ x₂) ∧
      IsNormalizedBoundedSpectrum α ∧
      volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0 ∧
      spectralMeasure α {0} = 0 ∧
      IsProbabilityMeasure μ₁ ∧ Measure.AbsolutelyContinuous μ₁ volume ∧ μ₁ X₁ = 1 ∧
      IsProbabilityMeasure μ₂ ∧ μ₂ X₂ = 1 ∧
      IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂])
        (effectiveSurplus (fun x ↦ b (x 0, x 1))) π₁ ∧
      tailMarginal π₁ = γ₁ ∧
      π₁ {z | (show ℝ from z 0) = 0} = 0 ∧
      IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ₁ ∧
      IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ₂ ∧
      γ₁ ≠ γ₂ ∧
      (¬ ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ∀ᵐ x ∂γ₁, x 1 = T (x 0)) ∧
      (∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Measurable T ∧ ∀ᵐ x ∂γ₂, x 1 = T (x 0)) := by
  let X₁ : Set E2 := ceBox2 1 2 (-1) 1
  let X₂ : Set E2 := ceBox2 (-1) 1 0 (5 * Real.pi / 2)
  let c₁ : ℝ := 2 / (1 + Real.exp (2 * Real.pi))
  let α₁ : ℝ := c₁
  let α₂ : ℝ := c₁ * Real.exp (2 * Real.pi)
  let α : ℝ → ℝ := fun m ↦ if m < 1 / 2 then α₁ else α₂
  let yA : E2 := ceVec2 0 0
  let yB : E2 := ceVec2 0 (2 * Real.pi)
  let μ₁ : Measure E2 := (2⁻¹ : ℝ≥0∞) • volume.restrict X₁
  let μ₂ : Measure E2 := (2⁻¹ : ℝ≥0∞) • Measure.dirac yA + (2⁻¹ : ℝ≥0∞) • Measure.dirac yB
  let A_half : Set E2 := {x : E2 | x 0 ≤ 3 / 2}
  let T_split : E2 → E2 := fun x₁ ↦ if x₁ 0 ≤ 3 / 2 then yA else yB
  let Y : Fin 3 → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E2)
  let fA : E2 → ∀ i : Fin 3, Y i := fun x₁ ↦ Fin.cons α₂ ![x₁, yA]
  let fB : E2 → ∀ i : Fin 3, Y i := fun x₁ ↦ Fin.cons α₁ ![x₁, yB]
  let fSplit : E2 → ∀ i : Fin 3, Y i :=
    fun x₁ ↦ Fin.cons (if x₁ 0 ≤ 3 / 2 then α₂ else α₁) ![x₁, T_split x₁]
  let π₁ : Measure (∀ i : Fin 3, Y i) := (2⁻¹ : ℝ≥0∞) • μ₁.map fA + (2⁻¹ : ℝ≥0∞) • μ₁.map fB
  let π₂ : Measure (∀ i : Fin 3, Y i) := μ₁.map fSplit
  let γ₁ : Measure (Fin 2 → E2) := tailMarginal π₁
  let γ₂ : Measure (Fin 2 → E2) := tailMarginal π₂
  have hc₁_pos : 0 < c₁ := div_pos two_pos (by linarith [Real.exp_pos (2 * Real.pi)])
  have hα₁_pos : 0 < α₁ := hc₁_pos
  have hexp_gt_one : 1 < Real.exp (2 * Real.pi) :=
    Real.one_lt_exp_iff.mpr (by linarith [Real.pi_gt_three])
  have hα₁_lt_α₂ : α₁ < α₂ := lt_mul_of_one_lt_right hc₁_pos hexp_gt_one
  have hα_pos : ∀ m : ℝ, 0 < α m := fun m ↦ by
    dsimp [α]; split_ifs <;> linarith
  have hα_meas : Measurable α :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hα_bdd : IsBoundedSpectralFunction α := by
    refine isBoundedSpectralFunction_iff.mpr ⟨fun m _ ↦ (hα_pos m).le, fun m₁ _ m₂ _ hle ↦ ?_⟩
    dsimp [α]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hα₁_lt_α₂.le
    · linarith
    · exact le_rfl
  have _ : IsProbabilityMeasure (spectralMeasure α) := isProbabilityMeasure_spectralMeasure hα_bdd
  have hof_half : ENNReal.ofReal (1 / 2) = (2⁻¹ : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hspec_eq : spectralMeasure α =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac α₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac α₂ := by
    classical
    ext S hS
    rw [spectralMeasure_apply_of_measurable hα_meas hS,
      Measure.restrict_apply' measurableSet_Ioo]
    have hIoo_split : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 :=
      (Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    have hpre1 : α ⁻¹' S ∩ Set.Ioo (0 : ℝ) (1 / 2) =
        if α₁ ∈ S then Set.Ioo (0 : ℝ) (1 / 2) else ∅ := by
      split_ifs with h1 <;> ext m
      · refine ⟨fun h ↦ h.2, fun hm ↦ ⟨?_, hm⟩⟩
        change (if m < 1 / 2 then α₁ else α₂) ∈ S
        simp only [hm.2, ↓reduceIte]
        exact h1
      · refine ⟨fun ⟨hS_m, hm⟩ ↦ ?_, False.elim⟩
        change (if m < 1 / 2 then α₁ else α₂) ∈ S at hS_m
        simp only [hm.2, ↓reduceIte] at hS_m
        exact h1 hS_m
    have hpre2 : α ⁻¹' S ∩ Set.Ico (1 / 2 : ℝ) 1 =
        if α₂ ∈ S then Set.Ico (1 / 2 : ℝ) 1 else ∅ := by
      split_ifs with h2 <;> ext m
      · refine ⟨fun h ↦ h.2, fun hm ↦ ⟨?_, hm⟩⟩
        change (if m < 1 / 2 then α₁ else α₂) ∈ S
        simp only [not_lt.mpr hm.1, ↓reduceIte]
        exact h2
      · refine ⟨fun ⟨hS_m, hm⟩ ↦ ?_, False.elim⟩
        change (if m < 1 / 2 then α₁ else α₂) ∈ S at hS_m
        simp only [not_lt.mpr hm.1, ↓reduceIte] at hS_m
        exact h2 hS_m
    have hpre : α ⁻¹' S ∩ Set.Ioo (0 : ℝ) 1 =
        (if α₁ ∈ S then Set.Ioo (0 : ℝ) (1 / 2) else ∅) ∪
          (if α₂ ∈ S then Set.Ico (1 / 2 : ℝ) 1 else ∅) := by
      rw [hIoo_split, Set.inter_union_distrib_left, hpre1, hpre2]
    have hdisj : Disjoint (if α₁ ∈ S then Set.Ioo (0 : ℝ) (1 / 2) else ∅)
        (if α₂ ∈ S then Set.Ico (1 / 2 : ℝ) 1 else ∅) := by
      refine Set.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      split_ifs at hm1 hm2
      · linarith [hm1.2, hm2.1]
      · exact hm2
      · exact hm1
      · exact hm1
    have hm2 : MeasurableSet (if α₂ ∈ S then Set.Ico (1 / 2 : ℝ) 1 else ∅) := by
      split_ifs <;> [exact measurableSet_Ico; exact MeasurableSet.empty]
    rw [hpre, measure_union hdisj hm2]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hS, Set.indicator, smul_eq_mul]
    have hv1 : volume (Set.Ioo (0 : ℝ) (1 / 2)) = (2⁻¹ : ℝ≥0∞) := by
      rw [Real.volume_Ioo, sub_zero, hof_half]
    have hv2 : volume (Set.Ico (1 / 2 : ℝ) 1) = (2⁻¹ : ℝ≥0∞) := by
      rw [Real.volume_Ico, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hof_half]
    by_cases hS1 : α₁ ∈ S <;> by_cases hS2 : α₂ ∈ S
    · simp only [hS1, hS2, ↓reduceIte, Pi.one_apply, mul_one, hv1, hv2,
        ENNReal.inv_two_add_inv_two]
    · simp only [hS1, hS2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero, hv1,
        measure_empty]
    · simp only [hS1, hS2, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, zero_add, hv2,
        measure_empty]
    · simp [hS1, hS2]
  have hα_norm : IsNormalizedBoundedSpectrum α := by
    refine isNormalizedBoundedSpectrum_iff.mpr ⟨hα_bdd, ?_⟩
    have hint_map : ∫ x : ℝ, x ∂(spectralMeasure α) = ∫ m in Set.Ioo (0 : ℝ) 1, α m := by
      rw [spectralMeasure_def]
      exact integral_map hα_meas.aemeasurable measurable_id.aestronglyMeasurable
    have hne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [← hint_map, hspec_eq,
      integral_add_measure
        ((integrable_dirac (a := α₁) (f := fun x : ℝ ↦ x) (by simp)).smul_measure hne_top)
        ((integrable_dirac (a := α₂) (f := fun x : ℝ ↦ x) (by simp)).smul_measure hne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    have hne : 1 + Real.exp (2 * Real.pi) ≠ 0 := by linarith [Real.exp_pos (2 * Real.pi)]
    dsimp [α₁, α₂, c₁]
    field_simp [hne]
  have hvol_zero : volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0 := by
    have hempty : {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ (hα_pos m).ne' hm.2
    rw [hempty, measure_empty]
  have hspec_zero : spectralMeasure α {0} = 0 := by
    rw [hspec_eq]
    simp [hα₁_pos.ne', (hα₁_pos.trans hα₁_lt_α₂).ne']
  have hvol_X₁ : volume X₁ = 2 := by
    have h := volume_ceBox2 (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ 1)
    norm_num at h
    exact h
  have hμ₁X₁ : μ₁ X₁ = 1 := by
    dsimp only [μ₁]
    rw [smul_apply, Measure.restrict_apply_self, hvol_X₁, smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob_μ₁ : IsProbabilityMeasure μ₁ :=
    ⟨by dsimp only [μ₁]; rw [smul_apply, Measure.restrict_apply_univ, hvol_X₁, smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hac_μ₁ : Measure.AbsolutelyContinuous μ₁ volume :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      dsimp only [μ₁]
      rw [smul_apply, Measure.restrict_apply' (isClosed_ceBox2 _ _ _ _).measurableSet,
        measure_mono_null Set.inter_subset_left hs, smul_zero]
  have hyA_mem : yA ∈ X₂ := by
    simp only [X₂, ceBox2, Set.mem_ofPred_eq, Set.mem_Icc, yA, ceVec2_zero, ceVec2_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by linarith [Real.pi_gt_three]⟩⟩
  have hyB_mem : yB ∈ X₂ := by
    simp only [X₂, ceBox2, Set.mem_ofPred_eq, Set.mem_Icc, yB, ceVec2_zero, ceVec2_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩⟩
  have hμ₂X₂ : μ₂ X₂ = 1 := by
    have hmX₂ : MeasurableSet X₂ := (isClosed_ceBox2 (-1) 1 0 (5 * Real.pi / 2)).measurableSet
    dsimp only [μ₂]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' yA hmX₂,
      Measure.dirac_apply' yB hmX₂, Set.indicator_of_mem hyA_mem, Set.indicator_of_mem hyB_mem]
    simpa using ENNReal.inv_two_add_inv_two
  have hprob_μ₂ : IsProbabilityMeasure μ₂ :=
    ⟨by
      dsimp only [μ₂]
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two⟩
  have _ : ∀ j : Fin 2, IsProbabilityMeasure (![μ₁, μ₂] j) :=
    Fin.forall_fin_two.mpr ⟨hprob_μ₁, hprob_μ₂⟩
  have _ : IsProbabilityMeasure (![μ₁, μ₂] 0) := hprob_μ₁
  have _ : IsProbabilityMeasure (![μ₁, μ₂] 1) := hprob_μ₂
  have hA_meas : MeasurableSet A_half :=
    measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const
  have hμ₁_half : μ₁ A_half = 2⁻¹ := by
    dsimp only [μ₁]
    rw [smul_apply, Measure.restrict_apply hA_meas]
    have hinter : A_half ∩ X₁ = ceBox2 1 (3 / 2) (-1) 1 := by
      ext x
      simp only [Set.mem_inter_iff, A_half, X₁, ceBox2, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hle, ⟨h1, _⟩, h2⟩; exact ⟨⟨h1, hle⟩, h2⟩
      · rintro ⟨⟨h1, hle⟩, h2⟩; exact ⟨hle, ⟨h1, by linarith⟩, h2⟩
    rw [hinter, volume_ceBox2 (by norm_num) (by norm_num),
      show (3 / 2 - 1 : ℝ) * (1 - -1) = 1 by norm_num, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  have hμ₁_compl : μ₁ A_halfᶜ = 2⁻¹ := by
    rw [prob_compl_eq_one_sub hA_meas, hμ₁_half]
    norm_num
  have hfA_meas : Measurable fA := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_const
    · exact measurable_id
    · exact measurable_const
  have hfB_meas : Measurable fB := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_const
    · exact measurable_id
    · exact measurable_const
  have hT_meas : Measurable T_split :=
    Measurable.ite hA_meas measurable_const measurable_const
  have hfSplit_meas : Measurable fSplit := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact Measurable.ite hA_meas measurable_const measurable_const
    · exact measurable_id
    · exact hT_meas
  have hhalf_add_id : (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₁ = μ₁ := by
    rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  have hπ₁_coup : TauCeti.Measure.IsMultiCoupling π₁ (augMarginals α ![μ₁, μ₂]) := by
    constructor
    intro i
    dsimp only [π₁]
    rw [Measure.map_add _ _ (measurable_pi_apply i),
      Measure.map_smul (2⁻¹ : ℝ≥0∞) (measurable_pi_apply i).aemeasurable,
      Measure.map_smul (2⁻¹ : ℝ≥0∞) (measurable_pi_apply i).aemeasurable,
      Measure.map_map (measurable_pi_apply i) hfA_meas,
      Measure.map_map (measurable_pi_apply i) hfB_meas]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · rw [augMarginals_zero]
      change ((2⁻¹ : ℝ≥0∞) • μ₁.map (fun _ ↦ α₂) +
        (2⁻¹ : ℝ≥0∞) • μ₁.map (fun _ ↦ α₁) : Measure ℝ) = spectralMeasure α
      rw [hspec_eq, add_comm]
      simp [Measure.map_const, measure_univ]
    · rw [augMarginals_succ]
      change ((2⁻¹ : ℝ≥0∞) • μ₁.map id + (2⁻¹ : ℝ≥0∞) • μ₁.map id : Measure E2) = μ₁
      simpa using hhalf_add_id
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [augMarginals_succ]
      change ((2⁻¹ : ℝ≥0∞) • μ₁.map (fun _ ↦ yA) +
        (2⁻¹ : ℝ≥0∞) • μ₁.map (fun _ ↦ yB) : Measure E2) = μ₂
      simp [μ₂, Measure.map_const, measure_univ]
  have hπ₂_coup : TauCeti.Measure.IsMultiCoupling π₂ (augMarginals α ![μ₁, μ₂]) := by
    constructor
    intro i
    dsimp only [π₂]
    rw [Measure.map_map (measurable_pi_apply i) hfSplit_meas]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · rw [augMarginals_zero, hspec_eq]
      change (μ₁.map (fun x₁ : E2 ↦ if x₁ 0 ≤ 3 / 2 then α₂ else α₁) : Measure ℝ) = _
      classical
      ext S hS
      rw [Measure.map_apply (Measurable.ite hA_meas measurable_const measurable_const) hS]
      have hpre : (fun x₁ : E2 ↦ if x₁ 0 ≤ 3 / 2 then α₂ else α₁) ⁻¹' S =
          (if α₂ ∈ S then A_half else ∅) ∪ (if α₁ ∈ S then A_halfᶜ else ∅) := by
        ext x₁
        by_cases hx : x₁ 0 ≤ 3 / 2
        · by_cases h2 : α₂ ∈ S <;> by_cases h1 : α₁ ∈ S <;> simp [A_half, hx, h1, h2]
        · by_cases h2 : α₂ ∈ S <;> by_cases h1 : α₁ ∈ S <;> simp [A_half, hx, h1, h2]
      have hdisj : Disjoint (if α₂ ∈ S then A_half else ∅) (if α₁ ∈ S then A_halfᶜ else ∅) := by
        refine Set.disjoint_left.mpr fun x hx2 hx1 ↦ ?_
        by_cases h2 : α₂ ∈ S <;> by_cases h1 : α₁ ∈ S <;> simp_all
      have hm1 : MeasurableSet (if α₁ ∈ S then A_halfᶜ else ∅) := by
        split_ifs <;> [exact hA_meas.compl; exact MeasurableSet.empty]
      rw [hpre, measure_union hdisj hm1]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ hS, Set.indicator, smul_eq_mul]
      by_cases h1 : α₁ ∈ S <;> by_cases h2 : α₂ ∈ S <;>
        simp [h1, h2, hμ₁_half, hμ₁_compl]
    · rw [augMarginals_succ]
      change (μ₁.map id : Measure E2) = μ₁
      exact Measure.map_id
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [augMarginals_succ]
      change (μ₁.map T_split : Measure E2) = μ₂
      classical
      ext S hS
      rw [Measure.map_apply hT_meas hS]
      have hpre : T_split ⁻¹' S =
          (if yA ∈ S then A_half else ∅) ∪ (if yB ∈ S then A_halfᶜ else ∅) := by
        ext x₁
        by_cases hx : x₁ 0 ≤ 3 / 2
        · by_cases h1 : yA ∈ S <;> by_cases h2 : yB ∈ S <;> simp [T_split, A_half, hx, h1, h2]
        · by_cases h1 : yA ∈ S <;> by_cases h2 : yB ∈ S <;> simp [T_split, A_half, hx, h1, h2]
      have hdisj : Disjoint (if yA ∈ S then A_half else ∅) (if yB ∈ S then A_halfᶜ else ∅) := by
        refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
        by_cases h1 : yA ∈ S <;> by_cases h2 : yB ∈ S <;> simp_all
      have hmB : MeasurableSet (if yB ∈ S then A_halfᶜ else ∅) := by
        split_ifs <;> [exact hA_meas.compl; exact MeasurableSet.empty]
      rw [hpre, measure_union hdisj hmB]
      simp only [μ₂, add_apply, smul_apply, Measure.dirac_apply' _ hS, Set.indicator, smul_eq_mul]
      by_cases h1 : yA ∈ S <;> by_cases h2 : yB ∈ S <;>
        simp [h1, h2, hμ₁_half, hμ₁_compl]
  let b' : (Fin 2 → E2) → ℝ := fun x ↦ cePayoff (x 0, x 1)
  have hb'_cont : Continuous b' :=
    contDiff_cePayoff.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have hb_int_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] → Integrable b' γ' := by
    intro γ' hγ'
    have _ : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
    let K_prod : Set (Fin 2 → E2) := Set.univ.pi ![X₁, X₂]
    have hK_comp : IsCompact K_prod := isCompact_univ_pi (Fin.forall_fin_two.mpr
      ⟨isCompact_ceBox2 _ _ _ _, isCompact_ceBox2 _ _ _ _⟩)
    have hnull : γ' K_prodᶜ = 0 := by
      have hsub : K_prodᶜ ⊆ Function.eval 0 ⁻¹' X₁ᶜ ∪ Function.eval 1 ⁻¹' X₂ᶜ := fun x hx ↦ by
        simp only [K_prod, Set.mem_compl_iff, Set.mem_univ_pi, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, not_and_or] at hx
        exact hx
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [← Measure.map_apply (measurable_pi_apply 0)
            (isClosed_ceBox2 _ _ _ _).measurableSet.compl, hγ'.marginal_eq 0]
        exact prob_compl_eq_zero_iff (isClosed_ceBox2 _ _ _ _).measurableSet |>.mpr hμ₁X₁
      · rw [← Measure.map_apply (measurable_pi_apply 1)
            (isClosed_ceBox2 _ _ _ _).measurableSet.compl, hγ'.marginal_eq 1]
        exact prob_compl_eq_zero_iff (isClosed_ceBox2 _ _ _ _).measurableSet |>.mpr hμ₂X₂
    have hon : IntegrableOn b' K_prod γ' := hb'_cont.continuousOn.integrableOn_compact hK_comp
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)] at hon
  let u₁ : E2 → ℝ := fun x₁ ↦ c₁ * Real.exp (2 * Real.pi) * x₁ 0
  let u₂ : E2 → ℝ := fun y ↦ -(c₁ * ceK * y 1)
  have hu₁_cont : Continuous u₁ :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hu₂_cont : Continuous u₂ :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).neg
  have hu₁_int : Integrable u₁ μ₁ := by
    have hon : IntegrableOn u₁ X₁ μ₁ :=
      hu₁_cont.continuousOn.integrableOn_compact (isCompact_ceBox2 _ _ _ _)
    have hae : ∀ᵐ x ∂μ₁, x ∈ X₁ :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (isClosed_ceBox2 _ _ _ _).measurableSet).mpr hμ₁X₁)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  have hu₂_int : Integrable u₂ μ₂ := by
    have hon : IntegrableOn u₂ X₂ μ₂ :=
      hu₂_cont.continuousOn.integrableOn_compact (isCompact_ceBox2 _ _ _ _)
    have hae : ∀ᵐ y ∂μ₂, y ∈ X₂ :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (isClosed_ceBox2 _ _ _ _).measurableSet).mpr hμ₂X₂)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  have hb_yA : ∀ x₁ : E2, cePayoff (x₁, yA) = x₁ 0 := fun x₁ ↦ by
    simp [cePayoff, yA, ceVec2_zero, ceVec2_one]
  have hb_yB : ∀ x₁ : E2,
      cePayoff (x₁, yB) = Real.exp (2 * Real.pi) * x₁ 0 - 2 * Real.pi * ceK := fun x₁ ↦ by
    simp only [cePayoff, yB, ceVec2_zero, ceVec2_one, zero_add, Real.cos_two_pi, mul_one,
      Real.sin_two_pi, mul_zero, add_zero]
    ring
  have hdual_pt : ∀ a ∈ ({α₁, α₂} : Set ℝ), ∀ x₁ ∈ X₁, ∀ y ∈ ({yA, yB} : Set E2),
      a * cePayoff (x₁, y) ≤ u₁ x₁ + u₂ y := by
    rintro a (rfl | rfl) x₁ hx₁ y (rfl | rfl)
    · rw [hb_yA]
      simp only [u₁, u₂, yA, ceVec2_one, mul_zero, neg_zero, add_zero, α₁]
      nlinarith [hx₁.1.1, hexp_gt_one, hc₁_pos]
    · rw [hb_yB]
      simp only [u₁, u₂, yB, ceVec2_one, α₁]
      ring_nf; exact le_rfl
    · rw [hb_yA]
      simp only [u₁, u₂, yA, ceVec2_one, mul_zero, neg_zero, add_zero, α₂]
      exact le_rfl
    · rw [hb_yB]
      simp only [u₁, u₂, yB, ceVec2_one, α₂]
      have hdiff : (c₁ * Real.exp (2 * Real.pi) * x₁ 0 + -(c₁ * ceK * (2 * Real.pi))) -
          c₁ * Real.exp (2 * Real.pi) * (Real.exp (2 * Real.pi) * x₁ 0 - 2 * Real.pi * ceK) =
          c₁ * (Real.exp (2 * Real.pi) - 1) *
            (2 * Real.pi * ceK - Real.exp (2 * Real.pi) * x₁ 0) := by ring
      have hpos : 0 ≤ c₁ * (Real.exp (2 * Real.pi) - 1) *
          (2 * Real.pi * ceK - Real.exp (2 * Real.pi) * x₁ 0) := by
        refine mul_nonneg (mul_nonneg hc₁_pos.le (by linarith)) ?_
        dsimp [ceK]
        have hx0_lt : x₁ 0 ≤ 2 := hx₁.1.2
        nlinarith [Real.pi_gt_three, Real.exp_pos (2 * Real.pi)]
      linarith
  have hmarg1 : augMarginals α ![μ₁, μ₂] 1 = μ₁ := augMarginals_succ α ![μ₁, μ₂] 0
  have hmarg2 : augMarginals α ![μ₁, μ₂] 2 = μ₂ := augMarginals_succ α ![μ₁, μ₂] 1
  have hu₁_aug : Integrable (u₁ : Y 1 → ℝ) (augMarginals α ![μ₁, μ₂] 1) := hmarg1.symm ▸ hu₁_int
  have hu₂_aug : Integrable (u₂ : Y 2 → ℝ) (augMarginals α ![μ₁, μ₂] 2) := hmarg2.symm ▸ hu₂_int
  have hupper_all : ∀ π' : Measure (∀ i : Fin 3, Y i),
      TauCeti.Measure.IsMultiCoupling π' (augMarginals α ![μ₁, μ₂]) →
      ∫ z, effectiveSurplus b' z ∂π' ≤ (∫ x₁, u₁ x₁ ∂μ₁) + ∫ y, u₂ y ∂μ₂ := by
    intro π' hπ'
    have _ : IsProbabilityMeasure (augMarginals α ![μ₁, μ₂] 0) := by
      rw [augMarginals_zero]; exact isProbabilityMeasure_spectralMeasure hα_bdd
    have _ : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure 0
    have hsurp_int : Integrable (effectiveSurplus b') π' :=
      integrable_effectiveSurplus hα_bdd hb'_cont.measurable hπ'
        (hb_int_all _ (isMultiCoupling_tailMarginal_aug hπ'))
    have hu₁_comp : Integrable (fun z : ∀ i : Fin 3, Y i ↦ u₁ (z 1)) π' :=
      memLp_one_iff_integrable.mp (hπ'.memLp_comp_eval 1 (memLp_one_iff_integrable.mpr hu₁_aug))
    have hu₂_comp : Integrable (fun z : ∀ i : Fin 3, Y i ↦ u₂ (z 2)) π' :=
      memLp_one_iff_integrable.mp (hπ'.memLp_comp_eval 2 (memLp_one_iff_integrable.mpr hu₂_aug))
    have hae0 : ∀ᵐ z ∂π', (show ℝ from z 0) ∈ ({α₁, α₂} : Set ℝ) := by
      have hmS : MeasurableSet ({α₁, α₂} : Set ℝ)ᶜ :=
        ((measurableSet_singleton α₁).union (measurableSet_singleton α₂)).compl
      rw [ae_iff]
      change π' ((Function.eval (0 : Fin 3)) ⁻¹' ({α₁, α₂} : Set ℝ)ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply 0) hmS,
        hπ'.marginal_eq 0, augMarginals_zero, hspec_eq]
      change ((2⁻¹ : ℝ≥0∞) • Measure.dirac α₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac α₂)
        ({α₁, α₂} : Set ℝ)ᶜ = 0
      simp
    have hae1 : ∀ᵐ z ∂π', (show E2 from z 1) ∈ X₁ := by
      have hmX : MeasurableSet X₁ := (isClosed_ceBox2 _ _ _ _).measurableSet
      rw [ae_iff]
      change π' ((Function.eval (1 : Fin 3)) ⁻¹' X₁ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply 1) hmX.compl, hπ'.marginal_eq 1, hmarg1]
      exact (prob_compl_eq_zero_iff hmX).mpr hμ₁X₁
    have hae2 : ∀ᵐ z ∂π', (show E2 from z 2) ∈ ({yA, yB} : Set E2) := by
      have hmY : MeasurableSet ({yA, yB} : Set E2)ᶜ :=
        ((measurableSet_singleton yA).union (measurableSet_singleton yB)).compl
      rw [ae_iff]
      change π' ((Function.eval (2 : Fin 3)) ⁻¹' ({yA, yB} : Set E2)ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply 2) hmY,
        hπ'.marginal_eq 2, hmarg2]
      change ((2⁻¹ : ℝ≥0∞) • Measure.dirac yA + (2⁻¹ : ℝ≥0∞) • Measure.dirac yB)
        ({yA, yB} : Set E2)ᶜ = 0
      simp
    have hae_le : ∀ᵐ z ∂π', effectiveSurplus b' z ≤ u₁ (z 1) + u₂ (z 2) := by
      filter_upwards [hae0, hae1, hae2] with z hz0 hz1 hz2
      simpa [effectiveSurplus_apply, b'] using hdual_pt (z 0) hz0 (z 1) hz1 (z 2) hz2
    have hi1 : ∫ z : ∀ i : Fin 3, Y i, (u₁ : Y 1 → ℝ) (z 1) ∂π' = ∫ x₁, u₁ x₁ ∂μ₁ :=
      (hπ'.integral_comp_eval 1 hu₁_aug.aestronglyMeasurable).trans (by rw [hmarg1]; rfl)
    have hi2 : ∫ z : ∀ i : Fin 3, Y i, (u₂ : Y 2 → ℝ) (z 2) ∂π' = ∫ y, u₂ y ∂μ₂ :=
      (hπ'.integral_comp_eval 2 hu₂_aug.aestronglyMeasurable).trans (by rw [hmarg2]; rfl)
    calc ∫ z, effectiveSurplus b' z ∂π'
        ≤ ∫ z, (u₁ (z 1) + u₂ (z 2)) ∂π' :=
          integral_mono_ae hsurp_int (hu₁_comp.add hu₂_comp) hae_le
      _ = (∫ z, (u₁ : Y 1 → ℝ) (z 1) ∂π') + ∫ z, (u₂ : Y 2 → ℝ) (z 2) ∂π' :=
          integral_add hu₁_comp hu₂_comp
      _ = (∫ x₁, u₁ x₁ ∂μ₁) + ∫ y, u₂ y ∂μ₂ := by rw [hi1, hi2]
  have hopt_of_ae_eq : ∀ {π' : Measure (∀ i : Fin 3, Y i)},
      TauCeti.Measure.IsMultiCoupling π' (augMarginals α ![μ₁, μ₂]) →
      (∀ᵐ z ∂π', effectiveSurplus b' z = u₁ (z 1) + u₂ (z 2)) →
      IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂]) (effectiveSurplus b') π' := by
    intro π' hπ' hae_eq
    have _ : IsProbabilityMeasure (augMarginals α ![μ₁, μ₂] 0) := by
      rw [augMarginals_zero]; exact isProbabilityMeasure_spectralMeasure hα_bdd
    have _ : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure 0
    have hsurp_int : Integrable (effectiveSurplus b') π' :=
      integrable_effectiveSurplus hα_bdd hb'_cont.measurable hπ'
        (hb_int_all _ (isMultiCoupling_tailMarginal_aug hπ'))
    have hu₁_comp : Integrable (fun z : ∀ i : Fin 3, Y i ↦ u₁ (z 1)) π' :=
      memLp_one_iff_integrable.mp (hπ'.memLp_comp_eval 1 (memLp_one_iff_integrable.mpr hu₁_aug))
    have hu₂_comp : Integrable (fun z : ∀ i : Fin 3, Y i ↦ u₂ (z 2)) π' :=
      memLp_one_iff_integrable.mp (hπ'.memLp_comp_eval 2 (memLp_one_iff_integrable.mpr hu₂_aug))
    have hi1 : ∫ z : ∀ i : Fin 3, Y i, (u₁ : Y 1 → ℝ) (z 1) ∂π' = ∫ x₁, u₁ x₁ ∂μ₁ :=
      (hπ'.integral_comp_eval 1 hu₁_aug.aestronglyMeasurable).trans (by rw [hmarg1]; rfl)
    have hi2 : ∫ z : ∀ i : Fin 3, Y i, (u₂ : Y 2 → ℝ) (z 2) ∂π' = ∫ y, u₂ y ∂μ₂ :=
      (hπ'.integral_comp_eval 2 hu₂_aug.aestronglyMeasurable).trans (by rw [hmarg2]; rfl)
    have hval : ∫ z, effectiveSurplus b' z ∂π' = (∫ x₁, u₁ x₁ ∂μ₁) + ∫ y, u₂ y ∂μ₂ := by
      rw [integral_congr_ae hae_eq, integral_add hu₁_comp hu₂_comp]
      exact congrArg₂ (· + ·) hi1 hi2
    exact isOptimalMultiPlan_iff.mpr ⟨hπ', hsurp_int, fun ρ hρ _ ↦ hval ▸ hupper_all ρ hρ⟩
  have hm_eq : MeasurableSet {z : ∀ i : Fin 3, Y i | effectiveSurplus b' z = u₁ (z 1) + u₂ (z 2)} :=
    by
      have hs_cont : Continuous (effectiveSurplus b') := by
        have hs_eq : effectiveSurplus b' = fun z : ∀ i : Fin 3, Y i ↦
            @HMul.hMul ℝ ℝ ℝ _ (z 0) (b' (fun j ↦ z j.succ)) :=
          funext (effectiveSurplus_apply b')
        rw [hs_eq]
        have hp0 : Continuous (fun z : ∀ i : Fin 3, Y i ↦ (z 0 : ℝ)) := continuous_apply (0 : Fin 3)
        have hpt : Continuous (fun z : ∀ i : Fin 3, Y i ↦ (fun j : Fin 2 ↦ z j.succ)) :=
          continuous_pi fun j ↦ continuous_apply j.succ
        exact Continuous.mul (M := ℝ) hp0 (hb'_cont.comp hpt)
      have hu_cont : Continuous (fun z : ∀ i : Fin 3, Y i ↦ u₁ (z 1) + u₂ (z 2)) :=
        ((hu₁_cont : Continuous (u₁ : Y 1 → ℝ)).comp (continuous_apply (1 : Fin 3))).add
          ((hu₂_cont : Continuous (u₂ : Y 2 → ℝ)).comp (continuous_apply (2 : Fin 3)))
      exact (isClosed_eq hs_cont hu_cont).measurableSet
  have hfA_eq : ∀ x₁ : E2, effectiveSurplus b' (fA x₁) = u₁ (fA x₁ 1) + u₂ (fA x₁ 2) := fun x₁ ↦ by
    rw [effectiveSurplus_apply]
    change α₂ * cePayoff (x₁, yA) = u₁ x₁ + u₂ yA
    rw [hb_yA]
    simp only [u₁, u₂, yA, ceVec2_one, α₂]
    ring
  have hfB_eq : ∀ x₁ : E2, effectiveSurplus b' (fB x₁) = u₁ (fB x₁ 1) + u₂ (fB x₁ 2) := fun x₁ ↦ by
    rw [effectiveSurplus_apply]
    change α₁ * cePayoff (x₁, yB) = u₁ x₁ + u₂ yB
    rw [hb_yB]
    simp only [u₁, u₂, yB, ceVec2_one, α₁]
    ring
  have hπ₁_opt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂]) (effectiveSurplus b') π₁ := by
    refine hopt_of_ae_eq hπ₁_coup ?_
    dsimp only [π₁]
    rw [ae_iff, add_apply, smul_apply, smul_apply]
    have hA0 : (μ₁.map fA) {z | ¬effectiveSurplus b' z = u₁ (z 1) + u₂ (z 2)} = 0 :=
      ae_iff.mp ((ae_map_iff hfA_meas.aemeasurable hm_eq).mpr (Filter.Eventually.of_forall hfA_eq))
    have hB0 : (μ₁.map fB) {z | ¬effectiveSurplus b' z = u₁ (z 1) + u₂ (z 2)} = 0 :=
      ae_iff.mp ((ae_map_iff hfB_meas.aemeasurable hm_eq).mpr (Filter.Eventually.of_forall hfB_eq))
    rw [hA0, hB0, smul_zero, add_zero]
  have hπ₂_opt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂]) (effectiveSurplus b') π₂ := by
    refine hopt_of_ae_eq hπ₂_coup ?_
    dsimp only [π₂]
    refine (ae_map_iff hfSplit_meas.aemeasurable hm_eq).mpr
      (Filter.Eventually.of_forall fun x₁ ↦ ?_)
    by_cases hx : x₁ 0 ≤ 3 / 2
    · have hSA : fSplit x₁ = fA x₁ := by
        dsimp only [fSplit, fA, T_split]; simp only [hx, ↓reduceIte]
      rw [hSA]; exact hfA_eq x₁
    · have hSB : fSplit x₁ = fB x₁ := by
        dsimp only [fSplit, fB, T_split]; simp only [hx, ↓reduceIte]
      rw [hSB]; exact hfB_eq x₁
  have hγ₁_opt : IsOptimalRiskCoupling α b' ![μ₁, μ₂] γ₁ :=
    ((isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα_bdd hb'_cont.measurable
      hb_int_all).mp hπ₁_opt).2.1
  have hγ₂_opt : IsOptimalRiskCoupling α b' ![μ₁, μ₂] γ₂ :=
    ((isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα_bdd hb'_cont.measurable
      hb_int_all).mp hπ₂_opt).2.1
  have hπ₁_zero : π₁ {z | (show ℝ from z 0) = 0} = 0 := by
    have hmap0 : (π₁.map (fun z : ∀ i : Fin 3, Y i ↦ z 0) : Measure ℝ) = spectralMeasure α := by
      have h := hπ₁_coup.marginal_eq 0
      rwa [augMarginals_zero] at h
    have hpre0 : {z : ∀ i : Fin 3, Y i | (show ℝ from z 0) = 0} =
        (fun z : ∀ i : Fin 3, Y i ↦ (z 0 : ℝ)) ⁻¹' ({0} : Set ℝ) := rfl
    have hm0 : Measurable (fun z : ∀ i : Fin 3, Y i ↦ (z 0 : ℝ)) := measurable_pi_apply (0 : Fin 3)
    rw [hpre0, ← Measure.map_apply hm0 (measurableSet_singleton (0 : ℝ))]
    exact (congr_arg (fun ν : Measure ℝ ↦ ν {0}) hmap0).trans hspec_zero
  have hyA_ne_yB : yA ≠ yB := by
    intro h
    have h1 := congr_arg (fun v : E2 ↦ v 1) h
    simp only [yA, yB, ceVec2_one] at h1
    exact (mul_pos two_pos Real.pi_pos).ne' h1.symm
  let tailFn : (∀ i : Fin 3, Y i) → Fin 2 → E2 := fun x j ↦ x j.succ
  have hmtail : Measurable tailFn := Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  have hγ₁_not_graph : ¬ ∃ T : E2 → E2, ∀ᵐ x ∂γ₁, x 1 = T (x 0) := by
    rintro ⟨T, hT⟩
    have hgA_meas : Measurable (fun x₁ : E2 ↦ (![x₁, yA] : Fin 2 → E2)) :=
      Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, measurable_const⟩)
    have hgB_meas : Measurable (fun x₁ : E2 ↦ (![x₁, yB] : Fin 2 → E2)) :=
      Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, measurable_const⟩)
    have hγ₁_eq : γ₁ = (2⁻¹ : ℝ≥0∞) • μ₁.map (fun x₁ ↦ ![x₁, yA]) +
        (2⁻¹ : ℝ≥0∞) • μ₁.map (fun x₁ ↦ ![x₁, yB]) := by
      have h0 : γ₁ = π₁.map tailFn := by dsimp only [γ₁]; rw [tailMarginal_def]; rfl
      rw [h0]
      dsimp only [π₁]
      rw [Measure.map_add _ _ hmtail,
        Measure.map_smul (2⁻¹ : ℝ≥0∞) hmtail.aemeasurable,
        Measure.map_smul (2⁻¹ : ℝ≥0∞) hmtail.aemeasurable,
        Measure.map_map hmtail hfA_meas, Measure.map_map hmtail hfB_meas]
      have hA_fn : tailFn ∘ fA = fun x₁ : E2 ↦ ![x₁, yA] := by ext x₁ j; fin_cases j <;> rfl
      have hB_fn : tailFn ∘ fB = fun x₁ : E2 ↦ ![x₁, yB] := by ext x₁ j; fin_cases j <;> rfl
      rw [hA_fn, hB_fn]
    have hnull_sum : ((2⁻¹ : ℝ≥0∞) • μ₁.map (fun x₁ ↦ ![x₁, yA]) +
        (2⁻¹ : ℝ≥0∞) • μ₁.map (fun x₁ ↦ ![x₁, yB])) {x | x 1 ≠ T (x 0)} = 0 :=
      hγ₁_eq ▸ ae_iff.mp hT
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_eq_zero] at hnull_sum
    have hT1 : (μ₁.map (fun x₁ ↦ ![x₁, yA])) {x | x 1 ≠ T (x 0)} = 0 :=
      (mul_eq_zero.mp hnull_sum.1).resolve_left (by norm_num)
    have hT2 : (μ₁.map (fun x₁ ↦ ![x₁, yB])) {x | x 1 ≠ T (x 0)} = 0 :=
      (mul_eq_zero.mp hnull_sum.2).resolve_left (by norm_num)
    obtain ⟨NA, hNA_sub, hNA_meas, hNA_null⟩ := exists_measurable_superset_of_null hT1
    obtain ⟨NB, hNB_sub, hNB_meas, hNB_null⟩ := exists_measurable_superset_of_null hT2
    rw [Measure.map_apply hgA_meas hNA_meas] at hNA_null
    rw [Measure.map_apply hgB_meas hNB_meas] at hNB_null
    have hunion_null : μ₁ ((fun x₁ ↦ ![x₁, yA]) ⁻¹' NA ∪ (fun x₁ ↦ ![x₁, yB]) ⁻¹' NB) = 0 :=
      measure_union_null hNA_null hNB_null
    have hne_univ : (fun x₁ ↦ ![x₁, yA]) ⁻¹' NA ∪ (fun x₁ ↦ ![x₁, yB]) ⁻¹' NB ≠ Set.univ := by
      intro huniv
      rw [huniv, measure_univ] at hunion_null
      exact one_ne_zero hunion_null
    obtain ⟨x₁, hx₁_not⟩ := Set.nonempty_compl.mpr hne_univ
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx₁_not
    have hA_eq : yA = T x₁ := by
      by_contra hne
      exact hx₁_not.1 (hNA_sub (by simpa using hne))
    have hB_eq : yB = T x₁ := by
      by_contra hne
      exact hx₁_not.2 (hNB_sub (by simpa using hne))
    exact hyA_ne_yB (hA_eq.trans hB_eq.symm)
  have hγ₂_graph : ∀ᵐ x ∂γ₂, x 1 = T_split (x 0) := by
    have hm_gr : MeasurableSet {x : Fin 2 → E2 | x 1 = T_split (x 0)} :=
      measurableSet_eq_fun (measurable_pi_apply (1 : Fin 2))
        (hT_meas.comp (measurable_pi_apply (0 : Fin 2)))
    have hγ₂_eq : γ₂ = μ₁.map (fun x₁ : E2 ↦ (![x₁, T_split x₁] : Fin 2 → E2)) := by
      have h0 : γ₂ = π₂.map tailFn := by dsimp only [γ₂]; rw [tailMarginal_def]; rfl
      rw [h0]
      dsimp only [π₂]
      rw [Measure.map_map hmtail hfSplit_meas]
      congr 1
    rw [hγ₂_eq]
    have hgS_meas : Measurable (fun x₁ : E2 ↦ (![x₁, T_split x₁] : Fin 2 → E2)) :=
      Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, hT_meas⟩)
    exact (ae_map_iff hgS_meas.aemeasurable hm_gr).mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hγ₁_ne_γ₂ : γ₁ ≠ γ₂ := fun hEq ↦ hγ₁_not_graph ⟨T_split, hEq ▸ hγ₂_graph⟩
  exact ⟨X₁, X₂, cePayoff, α, μ₁, μ₂, γ₁, γ₂, π₁,
    isCompact_ceBox2 _ _ _ _, convex_ceBox2 _ _ _ _,
    interior_nonempty_ceBox2 (by norm_num) (by norm_num),
    isCompact_ceBox2 _ _ _ _, convex_ceBox2 _ _ _ _,
    interior_nonempty_ceBox2 (by norm_num) (by linarith [Real.pi_gt_three]),
    contDiff_cePayoff, fun x₁ _ ↦ injOn_gradX1_cePayoff x₁,
    fun x₁ hx₁ x₂ hx₂ ↦ isMixedDiffPos_cePayoff hx₁ hx₂,
    hα_norm, hvol_zero, hspec_zero,
    hprob_μ₁, hac_μ₁, hμ₁X₁, hprob_μ₂, hμ₂X₂,
    hπ₁_opt, rfl, hπ₁_zero, hγ₁_opt, hγ₂_opt, hγ₁_ne_γ₂,
    hγ₁_not_graph, ⟨T_split, hT_meas, hγ₂_graph⟩⟩

end Counterexample

end Papers.arxiv_2211_07694
