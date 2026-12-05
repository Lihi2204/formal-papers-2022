module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Convertible Nonconvex Optimization

Foundational definitions for the paper *Optimization Conditions and Decomposable Algorithms for
Convertible Nonconvex Optimization* (`arXiv:2202.07316`):
- Lower-$C^k$ and upper-$C^k$ functions and first-order models (Section 1);
- Weak uniform, strong uniform, and uniform convex functions on convex domains (Section 2);
- Convertible nonconvex (CN) forms, exact CN forms, feasible sets $X(\bm{g})$, CN point sets
  $X(f)$, and slice sets $Y_g(x)$, $X_g(y)$ over `EuclideanSpace ℝ (ι ⊕ κ)` and
  `Optimization.NonlinearProgram`.

## Main declarations

* `Papers.arxiv_2202_07316.IsLowerCkOn`, `Papers.arxiv_2202_07316.IsUpperCkOn`:
  lower-$C^k$ and upper-$C^k$ functions on open sets.
* `Papers.arxiv_2202_07316.IsFirstOrderModelOn`: Noll's first-order model.
* `Papers.arxiv_2202_07316.IsWeakUniformConvexWithOn`,
  `Papers.arxiv_2202_07316.IsStrongUniformConvexWithOn`,
  `Papers.arxiv_2202_07316.IsUniformConvexOn`: second-order tangent lower-bound convexities.
* `Papers.arxiv_2202_07316.IsCNFormOn`, `Papers.arxiv_2202_07316.IsExactCNFormOn`,
  `Papers.arxiv_2202_07316.IsWeakUniformCNFormWithOn`,
  `Papers.arxiv_2202_07316.IsStrongUniformCNFormWithOn`,
  `Papers.arxiv_2202_07316.IsUniformCNFormOn`: CN representations via
  `Optimization.NonlinearProgram`.
* `Papers.arxiv_2202_07316.IsCNOn`, `Papers.arxiv_2202_07316.IsWeakUniformCNOn`,
  `Papers.arxiv_2202_07316.IsStrongUniformCNOn`, `Papers.arxiv_2202_07316.IsUniformCNOn`,
  and exact counterparts.

## Source correspondence

- `main.tex`, Section 1 (Definitions 1.1–1.2) and Section 2
  (Definitions 2.1–2.2).

## Formalization Notes

In Definition 1.2 (M3), `main.tex` omits the argument of `\limsup_{j \to \infty}`, written as
`f(y_j) \le \limsup_{j\to\infty} \le \phi(y, x)`. We record Noll's standard condition
`\limsup_{j \to \infty} \phi(y_j, x_j) \le \phi(y, x)`.
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Lower-$C^k$, Upper-$C^k$, and First-Order Models (Section 1) -/

section PrelimDefs

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is **lower-$C^k$** on an open set `U` if near each
`x₀ ∈ U` it is the pointwise maximum over a nonempty compact space `S` of a jointly continuous
family `F : EuclideanSpace ℝ ι × S → ℝ` whose $x$-derivatives up to order `k` exist and are
jointly continuous on `ball x₀ δ ×ˢ univ`. -/
def IsLowerCkOn.{u, v} {ι : Type u} [Fintype ι] (U : Set (EuclideanSpace ℝ ι)) (k : ℕ)
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsOpen U ∧ ∀ x₀ ∈ U, ∃ (δ : ℝ) (_ : 0 < δ)
    (S : Type v) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : Nonempty S)
    (F : EuclideanSpace ℝ ι → S → ℝ),
    ContinuousOn (fun p : EuclideanSpace ℝ ι × S ↦ F p.1 p.2) (Metric.ball x₀ δ ×ˢ univ) ∧
    (∀ s : S, ContDiffOn ℝ k (fun x ↦ F x s) (Metric.ball x₀ δ)) ∧
    (∀ m : ℕ, m ≤ k → ContinuousOn
      (fun p : EuclideanSpace ℝ ι × S ↦
        iteratedFDerivWithin ℝ m (fun x ↦ F x p.2) (Metric.ball x₀ δ) p.1)
      (Metric.ball x₀ δ ×ˢ univ)) ∧
    ∀ x ∈ Metric.ball x₀ δ, ∃ s₀ : S, F x s₀ = f x ∧ ∀ s : S, F x s ≤ f x

theorem isLowerCkOn_def.{u, v} {ι : Type u} [Fintype ι] (U : Set (EuclideanSpace ℝ ι)) (k : ℕ)
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsLowerCkOn.{u, v} U k f =
      (IsOpen U ∧ ∀ x₀ ∈ U, ∃ (δ : ℝ) (_ : 0 < δ)
        (S : Type v) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : Nonempty S)
        (F : EuclideanSpace ℝ ι → S → ℝ),
        ContinuousOn (fun p : EuclideanSpace ℝ ι × S ↦ F p.1 p.2) (Metric.ball x₀ δ ×ˢ univ) ∧
        (∀ s : S, ContDiffOn ℝ k (fun x ↦ F x s) (Metric.ball x₀ δ)) ∧
        (∀ m : ℕ, m ≤ k → ContinuousOn
          (fun p : EuclideanSpace ℝ ι × S ↦
            iteratedFDerivWithin ℝ m (fun x ↦ F x p.2) (Metric.ball x₀ δ) p.1)
          (Metric.ball x₀ δ ×ˢ univ)) ∧
        ∀ x ∈ Metric.ball x₀ δ, ∃ s₀ : S, F x s₀ = f x ∧ ∀ s : S, F x s ≤ f x) := by
  rfl

/-- A function `f` is **upper-$C^k$** on `U` if `-f` is lower-$C^k$ on `U`. -/
def IsUpperCkOn.{u, v} {ι : Type u} [Fintype ι] (U : Set (EuclideanSpace ℝ ι)) (k : ℕ)
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsLowerCkOn.{u, v} U k (-f)

theorem isUpperCkOn_def.{u, v} {ι : Type u} [Fintype ι] (U : Set (EuclideanSpace ℝ ι)) (k : ℕ)
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsUpperCkOn.{u, v} U k f = IsLowerCkOn.{u, v} U k (-f) := by
  rfl

/-- A function `φ : E × E → ℝ` is a **first-order model** of `f` on `ω` if `φ (·, x)` is convex
for every `x ∈ ω` and satisfies Noll's axioms (M1)–(M3), using Clarke subdifferentials
`TauCeti.clarkeSubdiff` in (M1). -/
def IsFirstOrderModelOn {ι : Type*} [Fintype ι] (ω : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ)
    (φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  (∀ x ∈ ω, ConvexOn ℝ univ (fun y ↦ φ y x)) ∧
  (∀ x ∈ ω, φ x x = f x ∧
    TauCeti.clarkeSubdiff (fun y ↦ φ y x) x ⊆ TauCeti.clarkeSubdiff f x) ∧
  (∀ x ∈ ω, ∀ y : ℕ → EuclideanSpace ℝ ι, Tendsto y atTop (𝓝 x) →
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ j, f (y j) ≤ φ (y j) x + ε j * ‖y j - x‖) ∧
  (∀ (y x : EuclideanSpace ℝ ι), x ∈ ω →
    ∀ (ySeq xSeq : ℕ → EuclideanSpace ℝ ι),
      Tendsto ySeq atTop (𝓝 y) → Tendsto xSeq atTop (𝓝 x) → (∀ j, xSeq j ∈ ω) →
      Filter.limsup (fun j ↦ φ (ySeq j) (xSeq j)) atTop ≤ φ y x)

theorem isFirstOrderModelOn_def {ι : Type*} [Fintype ι] (ω : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → ℝ)
    (φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :
    IsFirstOrderModelOn ω f φ =
      ((∀ x ∈ ω, ConvexOn ℝ univ (fun y ↦ φ y x)) ∧
      (∀ x ∈ ω, φ x x = f x ∧
        TauCeti.clarkeSubdiff (fun y ↦ φ y x) x ⊆ TauCeti.clarkeSubdiff f x) ∧
      (∀ x ∈ ω, ∀ y : ℕ → EuclideanSpace ℝ ι, Tendsto y atTop (𝓝 x) →
        ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ j, f (y j) ≤ φ (y j) x + ε j * ‖y j - x‖) ∧
      (∀ (y x : EuclideanSpace ℝ ι), x ∈ ω →
        ∀ (ySeq xSeq : ℕ → EuclideanSpace ℝ ι),
          Tendsto ySeq atTop (𝓝 y) → Tendsto xSeq atTop (𝓝 x) → (∀ j, xSeq j ∈ ω) →
          Filter.limsup (fun j ↦ φ (ySeq j) (xSeq j)) atTop ≤ φ y x)) := by
  rfl

end PrelimDefs

/-! ### 2. Product Euclidean Coordinates `ι ⊕ κ` -/

section ProductCoordinates

variable {ι κ : Type*}

/-- Embed `(x, y) : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` into
`EuclideanSpace ℝ (ι ⊕ κ)`. -/
def pairEmb (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

/-- First projection `EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι`. -/
def fstProj (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))

/-- Second projection `EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ κ`. -/
def sndProj (z : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))

theorem pairEmb_def (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    pairEmb x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by rfl

theorem fstProj_def (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstProj z = WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)) := by rfl

theorem sndProj_def (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndProj z = WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j)) := by rfl

@[simp]
theorem pairEmb_apply_inl (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (i : ι) :
    pairEmb x y (Sum.inl i) = x i := by rfl

@[simp]
theorem pairEmb_apply_inr (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (j : κ) :
    pairEmb x y (Sum.inr j) = y j := by rfl

@[simp]
theorem fstProj_apply (z : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    fstProj z i = z (Sum.inl i) := by rfl

@[simp]
theorem sndProj_apply (z : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    sndProj z j = z (Sum.inr j) := by rfl

@[simp]
theorem fstProj_pairEmb (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    fstProj (pairEmb x y) = x := by
  ext i; simp [fstProj, pairEmb]

@[simp]
theorem sndProj_pairEmb (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    sndProj (pairEmb x y) = y := by
  ext j; simp [sndProj, pairEmb]

@[simp]
theorem pairEmb_fstProj_sndProj (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    pairEmb (fstProj z) (sndProj z) = z := by
  ext s; cases s <;> simp [pairEmb, fstProj, sndProj]

@[simp]
theorem pairEmb_zero : pairEmb (0 : EuclideanSpace ℝ ι) (0 : EuclideanSpace ℝ κ) = 0 := by
  ext s; cases s <;> simp [pairEmb]

@[simp]
theorem pairEmb_add (x₁ x₂ : EuclideanSpace ℝ ι) (y₁ y₂ : EuclideanSpace ℝ κ) :
    pairEmb (x₁ + x₂) (y₁ + y₂) = pairEmb x₁ y₁ + pairEmb x₂ y₂ := by
  ext s; cases s <;> simp [pairEmb]

@[simp]
theorem pairEmb_sub (x₁ x₂ : EuclideanSpace ℝ ι) (y₁ y₂ : EuclideanSpace ℝ κ) :
    pairEmb (x₁ - x₂) (y₁ - y₂) = pairEmb x₁ y₁ - pairEmb x₂ y₂ := by
  ext s; cases s <;> simp [pairEmb]

@[simp]
theorem pairEmb_smul (c : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    pairEmb (c • x) (c • y) = c • pairEmb x y := by
  ext s; cases s <;> simp [pairEmb]

@[simp]
theorem fstProj_zero : fstProj (0 : EuclideanSpace ℝ (ι ⊕ κ)) = 0 := by
  ext i; simp [fstProj]

@[simp]
theorem sndProj_zero : sndProj (0 : EuclideanSpace ℝ (ι ⊕ κ)) = 0 := by
  ext j; simp [sndProj]

@[simp]
theorem fstProj_add (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstProj (z₁ + z₂) = fstProj z₁ + fstProj z₂ := by
  ext i; simp [fstProj]

@[simp]
theorem sndProj_add (z₁ z₂ : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndProj (z₁ + z₂) = sndProj z₁ + sndProj z₂ := by
  ext j; simp [sndProj]

@[simp]
theorem fstProj_smul (c : ℝ) (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    fstProj (c • z) = c • fstProj z := by
  ext i; simp [fstProj]

@[simp]
theorem sndProj_smul (c : ℝ) (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    sndProj (c • z) = c • sndProj z := by
  ext j; simp [sndProj]

theorem pairEmb_inj {x₁ x₂ : EuclideanSpace ℝ ι} {y₁ y₂ : EuclideanSpace ℝ κ}
    (h : pairEmb x₁ y₁ = pairEmb x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congr_arg fstProj h, by simpa using congr_arg sndProj h⟩

section FiniteCoords

variable [Fintype ι] [Fintype κ]

theorem inner_pairEmb (x₁ x₂ : EuclideanSpace ℝ ι) (y₁ y₂ : EuclideanSpace ℝ κ) :
    ⟪pairEmb x₁ y₁, pairEmb x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    pairEmb_apply_inl, pairEmb_apply_inr]

theorem norm_sq_pairEmb (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ‖pairEmb x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_pairEmb]

theorem norm_fstProj_le (z : EuclideanSpace ℝ (ι ⊕ κ)) : ‖fstProj z‖ ≤ ‖z‖ := by
  have hsq : ‖fstProj z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz := norm_sq_pairEmb (fstProj z) (sndProj z)
    rw [pairEmb_fstProj_sndProj] at hz
    nlinarith [sq_nonneg ‖sndProj z‖]
  nlinarith [norm_nonneg (fstProj z), norm_nonneg z]

theorem norm_sndProj_le (z : EuclideanSpace ℝ (ι ⊕ κ)) : ‖sndProj z‖ ≤ ‖z‖ := by
  have hsq : ‖sndProj z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz := norm_sq_pairEmb (fstProj z) (sndProj z)
    rw [pairEmb_fstProj_sndProj] at hz
    nlinarith [sq_nonneg ‖fstProj z‖]
  nlinarith [norm_nonneg (sndProj z), norm_nonneg z]

/-- Continuous linear map `fstProj`. -/
noncomputable def fstProjCLM : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mkContinuous
    { toFun := fstProj
      map_add' := fstProj_add
      map_smul' := fun c z ↦ by simp }
    1 fun z ↦ by simpa using norm_fstProj_le z

/-- Continuous linear map `sndProj`. -/
noncomputable def sndProjCLM : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.mkContinuous
    { toFun := sndProj
      map_add' := sndProj_add
      map_smul' := fun c z ↦ by simp }
    1 fun z ↦ by simpa using norm_sndProj_le z

/-- Continuous linear embedding `(x, y) ↦ pairEmb x y`. -/
noncomputable def pairEmbCLM :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (ι ⊕ κ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ pairEmb p.1 p.2
      map_add' := fun p q ↦ pairEmb_add p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ pairEmb_smul c p.1 p.2 }
    2 fun p ↦ by
      have hsq : ‖pairEmb p.1 p.2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := norm_sq_pairEmb p.1 p.2
      have h1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg p.1, norm_nonneg p]) (le_max_left _ _)
      have h2 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg p.2, norm_nonneg p]) (le_max_right _ _)
      have h3 : ‖pairEmb p.1 p.2‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        nlinarith [sq_nonneg ‖p‖]
      have h4 : 0 ≤ ‖pairEmb p.1 p.2‖ := norm_nonneg _
      have h5 : 0 ≤ 2 * ‖p‖ := mul_nonneg (by norm_num) (norm_nonneg p)
      change ‖pairEmb p.1 p.2‖ ≤ 2 * ‖p‖
      nlinarith

@[simp]
theorem fstProjCLM_apply (z : EuclideanSpace ℝ (ι ⊕ κ)) : fstProjCLM z = fstProj z := by rfl

@[simp]
theorem sndProjCLM_apply (z : EuclideanSpace ℝ (ι ⊕ κ)) : sndProjCLM z = sndProj z := by rfl

@[simp]
theorem pairEmbCLM_apply (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    pairEmbCLM p = pairEmb p.1 p.2 := by rfl

end FiniteCoords

section Continuity

theorem continuous_fstProj [Finite ι] [Finite κ] :
    Continuous (fstProj : EuclideanSpace ℝ (ι ⊕ κ) → _) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact fstProjCLM.continuous

theorem continuous_sndProj [Finite ι] [Finite κ] :
    Continuous (sndProj : EuclideanSpace ℝ (ι ⊕ κ) → _) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact sndProjCLM.continuous

theorem continuous_pairEmb [Finite ι] [Finite κ] :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairEmb p.1 p.2) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact pairEmbCLM.continuous

end Continuity

/-- Product subset `S₁ × S₂` embedded into `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def jointSet (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ)) :
    Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  {z | fstProj z ∈ S₁ ∧ sndProj z ∈ S₂}

theorem jointSet_def (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ)) :
    jointSet S₁ S₂ = {z | fstProj z ∈ S₁ ∧ sndProj z ∈ S₂} := by rfl

@[simp]
theorem mem_jointSet_iff {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {z : EuclideanSpace ℝ (ι ⊕ κ)} :
    z ∈ jointSet S₁ S₂ ↔ fstProj z ∈ S₁ ∧ sndProj z ∈ S₂ := by
  simp [jointSet]

theorem mem_jointSet_pairEmb {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} :
    pairEmb x y ∈ jointSet S₁ S₂ ↔ x ∈ S₁ ∧ y ∈ S₂ := by
  simp

@[simp]
theorem jointSet_univ_univ :
    jointSet (univ : Set (EuclideanSpace ℝ ι)) (univ : Set (EuclideanSpace ℝ κ)) = univ := by
  ext z; simp

theorem convex_jointSet {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    (h₁ : Convex ℝ S₁) (h₂ : Convex ℝ S₂) : Convex ℝ (jointSet S₁ S₂) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [mem_jointSet_iff] at hz₁ hz₂ ⊢
  refine ⟨?_, ?_⟩
  · simpa [fstProj_add, fstProj_smul] using h₁ hz₁.1 hz₂.1 ha hb hab
  · simpa [sndProj_add, sndProj_smul] using h₂ hz₁.2 hz₂.2 ha hb hab

end ProductCoordinates

/-! ### 3. Weak, Strong, and Uniform Convex Functions (Definition 2.1) -/

section UniformConvexDefs

variable {γ : Type*} [Fintype γ]

/-- A function `g : EuclideanSpace ℝ γ → ℝ` is **weak uniform convex on `S` with witness matrix
family `B`** if `S` is convex, `g` is differentiable at every point of `S`, `B z` is positive
semidefinite for `z ∈ S`, and
`⟪∇ g z, d⟫_ℝ + (1 / 2) * dᵀ B(z) d ≤ g (z + d) - g z` whenever `z ∈ S` and `z + d ∈ S`. -/
def IsWeakUniformConvexWithOn (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) (B : EuclideanSpace ℝ γ → Matrix γ γ ℝ) : Prop :=
  Convex ℝ S ∧
  (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
  (∀ z ∈ S, (B z).PosSemidef) ∧
  ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
    ⟪∇ g z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp)) ≤ g (z + d) - g z

theorem isWeakUniformConvexWithOn_def (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) (B : EuclideanSpace ℝ γ → Matrix γ γ ℝ) :
    IsWeakUniformConvexWithOn S g B =
      (Convex ℝ S ∧ (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
      (∀ z ∈ S, (B z).PosSemidef) ∧
      ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
        ⟪∇ g z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp)) ≤ g (z + d) - g z) := by
  rfl

/-- `g` is **weak uniform convex on `S`** if there exists a positive semidefinite witness
matrix family `B` satisfying `IsWeakUniformConvexWithOn S g B`. -/
def IsWeakUniformConvexOn (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) : Prop :=
  ∃ B, IsWeakUniformConvexWithOn S g B

theorem isWeakUniformConvexOn_def (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) :
    IsWeakUniformConvexOn S g = ∃ B, IsWeakUniformConvexWithOn S g B := by
  rfl

/-- `g` is **strong uniform convex on `S` with witness matrix family `B`** if `B z` is
positive definite for every `z ∈ S` and satisfies the second-order tangent lower bound. -/
def IsStrongUniformConvexWithOn (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) (B : EuclideanSpace ℝ γ → Matrix γ γ ℝ) : Prop :=
  Convex ℝ S ∧
  (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
  (∀ z ∈ S, (B z).PosDef) ∧
  ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
    ⟪∇ g z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp)) ≤ g (z + d) - g z

theorem isStrongUniformConvexWithOn_def (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) (B : EuclideanSpace ℝ γ → Matrix γ γ ℝ) :
    IsStrongUniformConvexWithOn S g B =
      (Convex ℝ S ∧ (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
      (∀ z ∈ S, (B z).PosDef) ∧
      ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
        ⟪∇ g z, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp)) ≤ g (z + d) - g z) := by
  rfl

/-- `g` is **strong uniform convex on `S`** if there exists a positive definite witness matrix
family `B` satisfying `IsStrongUniformConvexWithOn S g B`. -/
def IsStrongUniformConvexOn (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) : Prop :=
  ∃ B, IsStrongUniformConvexWithOn S g B

theorem isStrongUniformConvexOn_def (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) :
    IsStrongUniformConvexOn S g = ∃ B, IsStrongUniformConvexWithOn S g B := by
  rfl

/-- `g` is **uniform convex on `S`** (in the sense of Definition 2.1(ii), i.e. differentiable
and strongly convex with modulus `ρ > 0` on `S`). -/
def IsUniformConvexOn (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) : Prop :=
  Convex ℝ S ∧
  (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
  ∃ ρ > 0, ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
    ⟪∇ g z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ g (z + d) - g z

theorem isUniformConvexOn_def (S : Set (EuclideanSpace ℝ γ))
    (g : EuclideanSpace ℝ γ → ℝ) :
    IsUniformConvexOn S g =
      (Convex ℝ S ∧ (∀ z ∈ S, DifferentiableAt ℝ g z) ∧
      ∃ ρ > 0, ∀ z ∈ S, ∀ d : EuclideanSpace ℝ γ, z + d ∈ S →
        ⟪∇ g z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ g (z + d) - g z) := by
  rfl

end UniformConvexDefs

/-! ### 4. Convertible Nonconvex Functions (Definition 2.2) -/

section CNDefs

variable {ι κ ιCon : Type*}

/-- Feasible set `X(g)` of a CN representation `P` on `S₁ × S₂`. -/
def cnFeasibleSet (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ)) :
    Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  jointSet S₁ S₂ ∩ P.feasibleSet

theorem cnFeasibleSet_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ)) :
    cnFeasibleSet P S₁ S₂ = jointSet S₁ S₂ ∩ P.feasibleSet := by rfl

@[simp]
theorem mem_cnFeasibleSet_iff
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {z : EuclideanSpace ℝ (ι ⊕ κ)} :
    z ∈ cnFeasibleSet P S₁ S₂ ↔
      fstProj z ∈ S₁ ∧ sndProj z ∈ S₂ ∧ ∀ i : ιCon, P.eqCon i z = 0 := by
  simp only [cnFeasibleSet, mem_inter_iff, mem_jointSet_iff, NonlinearProgram.mem_feasibleSet_iff,
    NonlinearProgram.isFeasible_iff]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁.1, h₁.2, h₂⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃, fun j ↦ j.elim⟩⟩

/-- Auxiliary-variable slice `Y_g(x) = {y | (x, y) ∈ X(g)}`. -/
def ySlice (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ κ) :=
  {y | pairEmb x y ∈ cnFeasibleSet P S₁ S₂}

theorem ySlice_def (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (x : EuclideanSpace ℝ ι) :
    ySlice P S₁ S₂ x = {y | pairEmb x y ∈ cnFeasibleSet P S₁ S₂} := by rfl

@[simp]
theorem mem_ySlice_iff
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} :
    y ∈ ySlice P S₁ S₂ x ↔ pairEmb x y ∈ cnFeasibleSet P S₁ S₂ := by
  rw [ySlice_def]; rfl

/-- Primal-variable slice `X_g(y) = {x | (x, y) ∈ X(g)}`. -/
def xSlice (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (y : EuclideanSpace ℝ κ) : Set (EuclideanSpace ℝ ι) :=
  {x | pairEmb x y ∈ cnFeasibleSet P S₁ S₂}

theorem xSlice_def (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (y : EuclideanSpace ℝ κ) :
    xSlice P S₁ S₂ y = {x | pairEmb x y ∈ cnFeasibleSet P S₁ S₂} := by rfl

@[simp]
theorem mem_xSlice_iff
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} :
    x ∈ xSlice P S₁ S₂ y ↔ pairEmb x y ∈ cnFeasibleSet P S₁ S₂ := by
  rw [xSlice_def]; rfl

/-- CN point set `X(f) = {(x, y) ∈ X(g) | f(x) = g(x, y)}`. -/
def cnPointSet (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Set (EuclideanSpace ℝ (ι ⊕ κ)) :=
  {z ∈ cnFeasibleSet P S₁ S₂ | f (fstProj z) = P.obj z}

theorem cnPointSet_def (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    cnPointSet P S₁ S₂ f = {z ∈ cnFeasibleSet P S₁ S₂ | f (fstProj z) = P.obj z} := by rfl

@[simp]
theorem mem_cnPointSet_iff
    {P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty}
    {S₁ : Set (EuclideanSpace ℝ ι)} {S₂ : Set (EuclideanSpace ℝ κ)}
    {f : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ (ι ⊕ κ)} :
    z ∈ cnPointSet P S₁ S₂ f ↔ z ∈ cnFeasibleSet P S₁ S₂ ∧ f (fstProj z) = P.obj z := by
  rw [cnPointSet_def]; rfl

/-- `P` is a **convertible nonconvex (CN) form** of `f` on `S₁ × S₂`. -/
def IsCNFormOn (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  Convex ℝ S₁ ∧ Convex ℝ S₂ ∧ Nonempty ιCon ∧
  ConvexOn ℝ (jointSet S₁ S₂) P.obj ∧
  (∀ i : ιCon, ConvexOn ℝ (jointSet S₁ S₂) (P.eqCon i)) ∧
  ∀ x ∈ S₁, ∃ y : EuclideanSpace ℝ κ,
    pairEmb x y ∈ cnFeasibleSet P S₁ S₂ ∧
    f x = P.obj (pairEmb x y) ∧
    ∀ y' : EuclideanSpace ℝ κ, pairEmb x y' ∈ cnFeasibleSet P S₁ S₂ →
      f x ≤ P.obj (pairEmb x y')

theorem isCNFormOn_def (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsCNFormOn P S₁ S₂ f =
      (Convex ℝ S₁ ∧ Convex ℝ S₂ ∧ Nonempty ιCon ∧
      ConvexOn ℝ (jointSet S₁ S₂) P.obj ∧
      (∀ i : ιCon, ConvexOn ℝ (jointSet S₁ S₂) (P.eqCon i)) ∧
      ∀ x ∈ S₁, ∃ y : EuclideanSpace ℝ κ,
        pairEmb x y ∈ cnFeasibleSet P S₁ S₂ ∧
        f x = P.obj (pairEmb x y) ∧
        ∀ y' : EuclideanSpace ℝ κ, pairEmb x y' ∈ cnFeasibleSet P S₁ S₂ →
          f x ≤ P.obj (pairEmb x y')) := by
  rfl

/-- `P` is an **exact CN form** of `f` on `S₁ × S₂`. -/
def IsExactCNFormOn (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧
  ∀ z ∈ cnFeasibleSet P S₁ S₂, f (fstProj z) = P.obj z

theorem isExactCNFormOn_def (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsExactCNFormOn P S₁ S₂ f =
      (IsCNFormOn P S₁ S₂ f ∧ ∀ z ∈ cnFeasibleSet P S₁ S₂, f (fstProj z) = P.obj z) := by
  rfl

section TypedCNForms

variable [Fintype ι] [Fintype κ]

/-- `P` is a **weak uniform CN form** of `f` on `S₁ × S₂` with matrix family `B`. -/
def IsWeakUniformCNFormWithOn
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ)
    (B : EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexWithOn (jointSet S₁ S₂) P.obj B

theorem isWeakUniformCNFormWithOn_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ)
    (B : EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    IsWeakUniformCNFormWithOn P S₁ S₂ f B =
      (IsCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexWithOn (jointSet S₁ S₂) P.obj B) := by
  rfl

/-- `P` is a **weak uniform CN form** of `f` on `S₁ × S₂`. -/
def IsWeakUniformCNFormOn
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isWeakUniformCNFormOn_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsWeakUniformCNFormOn P S₁ S₂ f =
      (IsCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

/-- `P` is a **strong uniform CN form** of `f` on `S₁ × S₂` with matrix family `B`. -/
def IsStrongUniformCNFormWithOn
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ)
    (B : EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexWithOn (jointSet S₁ S₂) P.obj B

theorem isStrongUniformCNFormWithOn_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ)
    (B : EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    IsStrongUniformCNFormWithOn P S₁ S₂ f B =
      (IsCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexWithOn (jointSet S₁ S₂) P.obj B) := by
  rfl

/-- `P` is a **strong uniform CN form** of `f` on `S₁ × S₂`. -/
def IsStrongUniformCNFormOn
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isStrongUniformCNFormOn_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsStrongUniformCNFormOn P S₁ S₂ f =
      (IsCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

/-- `P` is a **uniform CN form** of `f` on `S₁ × S₂`. -/
def IsUniformCNFormOn
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧ IsUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isUniformCNFormOn_def
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty)
    (S₁ : Set (EuclideanSpace ℝ ι)) (S₂ : Set (EuclideanSpace ℝ κ))
    (f : EuclideanSpace ℝ ι → ℝ) :
    IsUniformCNFormOn P S₁ S₂ f =
      (IsCNFormOn P S₁ S₂ f ∧ IsUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

/-- `f` is a **CN function on `S₁`** (existentially over finite auxiliary space `Fin m` and
constraint index `Fin r`). -/
def IsCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsCNFormOn P S₁ S₂ f

omit [Fintype ι] in
theorem isCNOn_def (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsCNFormOn P S₁ S₂ f) := by
  rfl

/-- `f` is a **weak uniform CN function on `S₁`**. -/
def IsWeakUniformCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsWeakUniformCNFormOn P S₁ S₂ f

theorem isWeakUniformCNOn_def (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsWeakUniformCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsWeakUniformCNFormOn P S₁ S₂ f) := by
  rfl

/-- `f` is a **strong uniform CN function on `S₁`**. -/
def IsStrongUniformCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsStrongUniformCNFormOn P S₁ S₂ f

theorem isStrongUniformCNOn_def (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsStrongUniformCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsStrongUniformCNFormOn P S₁ S₂ f) := by
  rfl

/-- `f` is a **uniform CN function on `S₁`**. -/
def IsUniformCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsUniformCNFormOn P S₁ S₂ f

theorem isUniformCNOn_def (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsUniformCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsUniformCNFormOn P S₁ S₂ f) := by
  rfl

/-- `f` is an **exact CN function on `S₁`**. -/
def IsExactCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsExactCNFormOn P S₁ S₂ f

omit [Fintype ι] in
theorem isExactCNOn_def (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsExactCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsExactCNFormOn P S₁ S₂ f) := by
  rfl

/-- `f` is a **weak uniform exact CN function on `S₁`**. -/
def IsWeakUniformExactCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsExactCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isWeakUniformExactCNOn_def
    (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsWeakUniformExactCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsExactCNFormOn P S₁ S₂ f ∧ IsWeakUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

/-- `f` is a **strong uniform exact CN function on `S₁`**. -/
def IsStrongUniformExactCNOn
    (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsExactCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isStrongUniformExactCNOn_def
    (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsStrongUniformExactCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsExactCNFormOn P S₁ S₂ f ∧ IsStrongUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

/-- `f` is a **uniform exact CN function on `S₁`**. -/
def IsUniformExactCNOn (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
    (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
    IsExactCNFormOn P S₁ S₂ f ∧ IsUniformConvexOn (jointSet S₁ S₂) P.obj

theorem isUniformExactCNOn_def
    (S₁ : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) :
    IsUniformExactCNOn S₁ f =
      (∃ (m r : ℕ) (S₂ : Set (EuclideanSpace ℝ (Fin m)))
        (P : NonlinearProgram (EuclideanSpace ℝ (ι ⊕ Fin m)) (Fin r) Empty),
        IsExactCNFormOn P S₁ S₂ f ∧ IsUniformConvexOn (jointSet S₁ S₂) P.obj) := by
  rfl

end TypedCNForms

end CNDefs

end Papers.arxiv_2202_07316
