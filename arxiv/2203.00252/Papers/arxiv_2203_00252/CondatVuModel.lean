module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.BregmanProx
public import Papers.arxiv_2203_00252.Norms

/-!
# Bregman Condat–Vũ Splitting Models and Standing Assumptions (Section 5.1)

Formalizes the standing assumptions and algorithm definitions of Section 5.1 of Xin Jiang and
Lieven Vandenberghe, *"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), proved
under standard Lean axioms:

* Standing predicates: global and localized Bregman 1-strong convexity `IsBregmanStrongConvex`
  and `IsBregmanStrongConvexOn` `(e-bcv-str-cvx)` (together with Euclidean strong convexity
  `isBregmanStrongConvex_halfNormSq`), global and localized relative `L`-smoothness
  `IsRelativelySmooth` and `IsRelativelySmoothOn` `(e-bcv-lip)`, and stepsize conditions
  `CondatVuStepCond` `(e-bcv-param)` and `CondatVuStrictStepCond`.
* Bregman primal Condat–Vũ `(e-bcv)` (`IsBregmanPrimalCVStep`, `IsBregmanPrimalCVSeq`), Bregman
  dual Condat–Vũ `(e-bcv-dual)` (`IsBregmanDualCVStep`, `IsBregmanDualCVSeq`), and the unified
  formulation `(e-bcv-conv-i-primal)`–`(e-bcv-conv-i-dual)` (`BregmanCVVariant`, `cvXtilde`,
  `cvZtilde`, `IsUnifiedBregmanCVStep`, `IsUnifiedBregmanCVSeq`).
* Domain and interior membership invariants along unified Bregman Condat–Vũ sequences
  (`isUnifiedBregmanCVSeq_mem_interior`, `isUnifiedBregmanCVSeq_mem_effDom_inter_interior`).
* Reduction of Bregman primal and dual Condat–Vũ with Euclidean kernels `halfNormSq` to the
  Euclidean primal and dual Condat–Vũ methods `(e-cv)` and `(e-cv-dual)`
  (`isBregmanPrimalCVStep_halfNormSq_iff`, `isBregmanDualCVStep_halfNormSq_iff`).
-/

public section

noncomputable section

open Set
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 proximalOp halfNormSq)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

/-! ### Standing Assumptions: Bregman Strong Convexity, Relative Smoothness, Stepsizes -/

section StandingPredicates

/-- Global 1-strong convexity of a Bregman kernel `φ` with respect to a norm `p`:
`(1 / 2) * p (x - x') ^ 2 ≤ bregmanDist φ x x'` for all `x ∈ effDom φ` and
`x' ∈ interior (effDom φ)`. -/
def IsBregmanStrongConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → EReal) (p : E → ℝ) : Prop :=
  ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
    (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x'

theorem isBregmanStrongConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → EReal) (p : E → ℝ) :
    IsBregmanStrongConvex φ p ↔
      ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
        (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x' :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanStrongConvex_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} {p : E → ℝ} :
    IsBregmanStrongConvex φ p ↔
      ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
        (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x' :=
  (Iff.rfl)

/-- Localized 1-strong convexity of a Bregman kernel `φ` on a subset `C` with respect to `p`:
`(1 / 2) * p (x - x') ^ 2 ≤ bregmanDist φ x x'` for all `x ∈ C ∩ effDom φ` and
`x' ∈ C ∩ interior (effDom φ)`. -/
def IsBregmanStrongConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → EReal) (p : E → ℝ) : Prop :=
  ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
    (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x'

theorem isBregmanStrongConvexOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (φ : E → EReal) (p : E → ℝ) :
    IsBregmanStrongConvexOn C φ p ↔
      ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
        (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x' :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanStrongConvexOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {φ : E → EReal} {p : E → ℝ} :
    IsBregmanStrongConvexOn C φ p ↔
      ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
        (1 / 2 : ℝ) * (p (x - x')) ^ 2 ≤ bregmanDist φ x x' :=
  (Iff.rfl)

/-- Global Bregman 1-strong convexity coincides with localized Bregman 1-strong convexity on
`univ`. -/
theorem isBregmanStrongConvex_iff_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} {p : E → ℝ} :
    IsBregmanStrongConvex φ p ↔ IsBregmanStrongConvexOn univ φ p := by
  simp

/-- Restricting global Bregman 1-strong convexity to an arbitrary subset `C`. -/
theorem IsBregmanStrongConvex.on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} {p : E → ℝ} (h : IsBregmanStrongConvex φ p) (C : Set E) :
    IsBregmanStrongConvexOn C φ p :=
  fun x hx x' hx' ↦ h x hx.2 x' hx'.2

/-- Monotonicity of localized Bregman 1-strong convexity with respect to subsets. -/
theorem IsBregmanStrongConvexOn.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C₁ C₂ : Set E} {φ : E → EReal} {p : E → ℝ} (hsub : C₁ ⊆ C₂)
    (h : IsBregmanStrongConvexOn C₂ φ p) : IsBregmanStrongConvexOn C₁ φ p :=
  fun x hx x' hx' ↦ h x ⟨hsub hx.1, hx.2⟩ x' ⟨hsub hx'.1, hx'.2⟩

/-- The Euclidean kernel `halfNormSq` is 1-strongly convex with respect to the Hilbert norm. -/
theorem isBregmanStrongConvex_halfNormSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsBregmanStrongConvex (halfNormSq : E → EReal) norm := by
  intro x _ x' _
  rw [bregmanDist_halfNormSq]

/-- Global relative `L`-smoothness of `h` with respect to a Bregman kernel `φ` on domain `D`:
`effDom φ ⊆ D` and `h x - h x' - ⟪∇h(x'), x - x'⟫_ℝ ≤ L * bregmanDist φ x x'` for all
`x ∈ effDom φ` and `x' ∈ interior (effDom φ)`. -/
def IsRelativelySmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → EReal) (D : Set E) (h : E → ℝ) (L : ℝ) : Prop :=
  effDom φ ⊆ D ∧
    ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
      h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x'

theorem isRelativelySmooth_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → EReal) (D : Set E) (h : E → ℝ) (L : ℝ) :
    IsRelativelySmooth φ D h L ↔
      effDom φ ⊆ D ∧
        ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
          h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x' :=
  (Iff.rfl)

@[simp, grind =] theorem isRelativelySmooth_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal} {D : Set E} {h : E → ℝ} {L : ℝ} :
    IsRelativelySmooth φ D h L ↔
      effDom φ ⊆ D ∧
        ∀ x ∈ effDom φ, ∀ x' ∈ interior (effDom φ),
          h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x' :=
  (Iff.rfl)

/-- Localized relative `L`-smoothness of `h` with respect to `φ` on a subset `C` within domain
`D`: `C ∩ effDom φ ⊆ D` and `h x - h x' - ⟪∇h(x'), x - x'⟫_ℝ ≤ L * bregmanDist φ x x'` for all
`x ∈ C ∩ effDom φ` and `x' ∈ C ∩ interior (effDom φ)`. -/
def IsRelativelySmoothOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (φ : E → EReal) (D : Set E) (h : E → ℝ) (L : ℝ) : Prop :=
  C ∩ effDom φ ⊆ D ∧
    ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
      h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x'

theorem isRelativelySmoothOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (φ : E → EReal) (D : Set E) (h : E → ℝ) (L : ℝ) :
    IsRelativelySmoothOn C φ D h L ↔
      C ∩ effDom φ ⊆ D ∧
        ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
          h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x' :=
  (Iff.rfl)

@[simp, grind =] theorem isRelativelySmoothOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {φ : E → EReal} {D : Set E}
    {h : E → ℝ} {L : ℝ} :
    IsRelativelySmoothOn C φ D h L ↔
      C ∩ effDom φ ⊆ D ∧
        ∀ x ∈ C ∩ effDom φ, ∀ x' ∈ C ∩ interior (effDom φ),
          h x - h x' - ⟪gradient h x', x - x'⟫_ℝ ≤ L * bregmanDist φ x x' :=
  (Iff.rfl)

/-- Global relative `L`-smoothness coincides with localized relative `L`-smoothness on `univ`. -/
theorem isRelativelySmooth_iff_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} {D : Set E} {h : E → ℝ} {L : ℝ} :
    IsRelativelySmooth φ D h L ↔ IsRelativelySmoothOn univ φ D h L := by
  simp

/-- Restricting global relative `L`-smoothness to an arbitrary subset `C`. -/
theorem IsRelativelySmooth.on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} {D : Set E} {h : E → ℝ} {L : ℝ}
    (hs : IsRelativelySmooth φ D h L) (C : Set E) :
    IsRelativelySmoothOn C φ D h L :=
  ⟨inter_subset_right.trans hs.1, fun x hx x' hx' ↦ hs.2 x hx.2 x' hx'.2⟩

/-- Monotonicity of localized relative `L`-smoothness with respect to subsets. -/
theorem IsRelativelySmoothOn.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C₁ C₂ : Set E} {φ : E → EReal} {D : Set E} {h : E → ℝ} {L : ℝ}
    (hsub : C₁ ⊆ C₂) (hs : IsRelativelySmoothOn C₂ φ D h L) :
    IsRelativelySmoothOn C₁ φ D h L :=
  ⟨(inter_subset_inter_left _ hsub).trans hs.1,
   fun x hx x' hx' ↦ hs.2 x ⟨hsub hx.1, hx.2⟩ x' ⟨hsub hx'.1, hx'.2⟩⟩

/-- Non-strict Condat–Vũ stepsize condition `σ * τ * ‖A‖² + τ * L ≤ 1` with `τ > 0` and `σ > 0`. -/
def CondatVuStepCond {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) (L τ σ : ℝ) : Prop :=
  0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L ≤ 1

theorem condatVuStepCond_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) (L τ σ : ℝ) :
    CondatVuStepCond p q A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L ≤ 1 :=
  (Iff.rfl)

@[simp, grind =] theorem condatVuStepCond_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {L τ σ : ℝ} :
    CondatVuStepCond p q A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L ≤ 1 :=
  (Iff.rfl)

/-- Strict Condat–Vũ stepsize condition `σ * τ * ‖A‖² + τ * L < 1` with `τ > 0` and `σ > 0`. -/
def CondatVuStrictStepCond {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) (L τ σ : ℝ) : Prop :=
  0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L < 1

theorem condatVuStrictStepCond_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) (L τ σ : ℝ) :
    CondatVuStrictStepCond p q A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L < 1 :=
  (Iff.rfl)

@[simp, grind =] theorem condatVuStrictStepCond_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {L τ σ : ℝ} :
    CondatVuStrictStepCond p q A L τ σ ↔
      0 < τ ∧ 0 < σ ∧ σ * τ * (dualPairOpNorm p q A) ^ 2 + τ * L < 1 :=
  (Iff.rfl)

/-- The strict Condat–Vũ stepsize condition implies the non-strict condition. -/
theorem CondatVuStrictStepCond.condatVuStepCond {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {L τ σ : ℝ}
    (h : CondatVuStrictStepCond p q A L τ σ) : CondatVuStepCond p q A L τ σ :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-- Under `0 ≤ L`, `CondatVuStepCond` implies `σ * τ * ‖A‖² ≤ 1`. -/
theorem CondatVuStepCond.mul_opNorm_sq_le_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {L τ σ : ℝ}
    (h : CondatVuStepCond p q A L τ σ) (hL : 0 ≤ L) :
    σ * τ * (dualPairOpNorm p q A) ^ 2 ≤ 1 := by
  obtain ⟨hτ, _, hcond⟩ := h
  linarith [mul_nonneg hτ.le hL]

/-- Under `0 ≤ L`, `CondatVuStrictStepCond` implies `σ * τ * ‖A‖² < 1`. -/
theorem CondatVuStrictStepCond.mul_opNorm_sq_lt_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {L τ σ : ℝ}
    (h : CondatVuStrictStepCond p q A L τ σ) (hL : 0 ≤ L) :
    σ * τ * (dualPairOpNorm p q A) ^ 2 < 1 := by
  obtain ⟨hτ, _, hcond⟩ := h
  linarith [mul_nonneg hτ.le hL]

end StandingPredicates

/-! ### Variant Selector and Extrapolated Points -/

section VariantDefs

/-- Variant selector unifying the Bregman primal and dual Condat–Vũ algorithms. -/
inductive BregmanCVVariant
  | primal
  | dual
  deriving DecidableEq, Repr

/-- Extrapolated primal point `x̃` in the unified Condat–Vũ formulation (`2 • x₁ - x₀` for
`.primal`, `x₀` for `.dual`). -/
def cvXtilde {V : Type*} [AddCommGroup V] (v : BregmanCVVariant) (x₀ x₁ : V) : V :=
  match v with
  | .primal => 2 • x₁ - x₀
  | .dual => x₀

theorem cvXtilde_def {V : Type*} [AddCommGroup V] (v : BregmanCVVariant) (x₀ x₁ : V) :
    cvXtilde v x₀ x₁ = match v with | .primal => 2 • x₁ - x₀ | .dual => x₀ :=
  (rfl)

@[simp] theorem cvXtilde_primal {V : Type*} [AddCommGroup V] (x₀ x₁ : V) :
    cvXtilde .primal x₀ x₁ = 2 • x₁ - x₀ := (rfl)

@[simp] theorem cvXtilde_dual {V : Type*} [AddCommGroup V] (x₀ x₁ : V) :
    cvXtilde .dual x₀ x₁ = x₀ := (rfl)

/-- Extrapolated dual point `z̃` in the unified Condat–Vũ formulation (`z₀` for `.primal`,
`2 • z₁ - z₀` for `.dual`). -/
def cvZtilde {W : Type*} [AddCommGroup W] (v : BregmanCVVariant) (z₀ z₁ : W) : W :=
  match v with
  | .primal => z₀
  | .dual => 2 • z₁ - z₀

theorem cvZtilde_def {W : Type*} [AddCommGroup W] (v : BregmanCVVariant) (z₀ z₁ : W) :
    cvZtilde v z₀ z₁ = match v with | .primal => z₀ | .dual => 2 • z₁ - z₀ :=
  (rfl)

@[simp] theorem cvZtilde_primal {W : Type*} [AddCommGroup W] (z₀ z₁ : W) :
    cvZtilde .primal z₀ z₁ = z₀ := (rfl)

@[simp] theorem cvZtilde_dual {W : Type*} [AddCommGroup W] (z₀ z₁ : W) :
    cvZtilde .dual z₀ z₁ = 2 • z₁ - z₀ := (rfl)

end VariantDefs

/-! ### Bregman Condat–Vũ Algorithm Steps, Sequences, and Euclidean Specialization -/

section AlgorithmDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One iteration of the Bregman primal Condat–Vũ algorithm. -/
def IsBregmanPrimalCVStep (φP : E → EReal) (φD : F → EReal) (f : E → EReal) (g : F → EReal)
    (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
      (τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) x₁ ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
      (-(σ • A (2 • x₁ - x₀))) z₁

theorem isBregmanPrimalCVStep_def (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPrimalCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A (2 • x₁ - x₀))) z₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanPrimalCVStep_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanPrimalCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A (2 • x₁ - x₀))) z₁ :=
  (Iff.rfl)

/-- Sequence of iterates of the Bregman primal Condat–Vũ algorithm with starting points
`x 0 ∈ interior (effDom φP) ∩ D` and `z 0 ∈ interior (effDom φD)`. -/
def IsBregmanPrimalCVSeq (φP : E → EReal) (φD : F → EReal) (f : E → EReal) (g : F → EReal)
    (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x : ℕ → E) (z : ℕ → F) : Prop :=
  x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
    ∀ k : ℕ, IsBregmanPrimalCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))

theorem isBregmanPrimalCVSeq_def (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x : ℕ → E) (z : ℕ → F) :
    IsBregmanPrimalCVSeq φP φD f g D h A τ σ x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, IsBregmanPrimalCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanPrimalCVSeq_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    {x : ℕ → E} {z : ℕ → F} :
    IsBregmanPrimalCVSeq φP φD f g D h A τ σ x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, IsBregmanPrimalCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

/-- One iteration of the Bregman dual Condat–Vũ algorithm. -/
def IsBregmanDualCVStep (φP : E → EReal) (φD : F → EReal) (f : E → EReal) (g : F → EReal)
    (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀ (-(σ • A x₀)) z₁ ∧
    IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
      (τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) x₁

theorem isBregmanDualCVStep_def (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) x₁ :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanDualCVStep_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanDualCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A x₀)) z₁ ∧
        IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) x₁ :=
  (Iff.rfl)

/-- Sequence of iterates of the Bregman dual Condat–Vũ algorithm with starting points
`x 0 ∈ interior (effDom φP) ∩ D` and `z 0 ∈ interior (effDom φD)`. -/
def IsBregmanDualCVSeq (φP : E → EReal) (φD : F → EReal) (f : E → EReal) (g : F → EReal)
    (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x : ℕ → E) (z : ℕ → F) : Prop :=
  x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
    ∀ k : ℕ, IsBregmanDualCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))

theorem isBregmanDualCVSeq_def (φP : E → EReal) (φD : F → EReal) (f : E → EReal)
    (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ) (x : ℕ → E) (z : ℕ → F) :
    IsBregmanDualCVSeq φP φD f g D h A τ σ x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, IsBregmanDualCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

@[simp, grind =] theorem isBregmanDualCVSeq_iff {φP : E → EReal} {φD : F → EReal}
    {f : E → EReal} {g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    {x : ℕ → E} {z : ℕ → F} :
    IsBregmanDualCVSeq φP φD f g D h A τ σ x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ, IsBregmanDualCVStep φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

/-- Unified Bregman Condat–Vũ iteration combining primal and dual variants via `cvXtilde` and
`cvZtilde`. -/
def IsUnifiedBregmanCVStep (variant : BregmanCVVariant) (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  let xTilde := cvXtilde variant x₀ x₁
  let zTilde := cvZtilde variant z₀ z₁
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
      (τ • (ContinuousLinearMap.adjoint A zTilde + gradient h x₀)) x₁ ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
      (-(σ • A xTilde)) z₁

theorem isUnifiedBregmanCVStep_def (variant : BregmanCVVariant) (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀
          (τ • (ContinuousLinearMap.adjoint A (cvZtilde variant z₀ z₁) + gradient h x₀)) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A (cvXtilde variant x₀ x₁))) z₁ :=
  (Iff.rfl)

@[simp] theorem isUnifiedBregmanCVStep_primal_iff (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsUnifiedBregmanCVStep .primal φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanPrimalCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ :=
  (Iff.rfl)

@[simp] theorem isUnifiedBregmanCVStep_dual_iff (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsUnifiedBregmanCVStep .dual φP φD f g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanDualCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁ := by
  rw [isUnifiedBregmanCVStep_def, isBregmanDualCVStep_def, cvXtilde_dual, cvZtilde_dual, and_comm]

/-- Sequence of unified Bregman Condat–Vũ iterates with starting points
`x 0 ∈ interior (effDom φP) ∩ D` and `z 0 ∈ interior (effDom φD)`. -/
def IsUnifiedBregmanCVSeq (variant : BregmanCVVariant) (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x : ℕ → E) (z : ℕ → F) : Prop :=
  x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
    ∀ k : ℕ, IsUnifiedBregmanCVStep variant φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1))

theorem isUnifiedBregmanCVSeq_def (variant : BregmanCVVariant) (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x : ℕ → E) (z : ℕ → F) :
    IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ x z ↔
      x 0 ∈ interior (effDom φP) ∩ D ∧ z 0 ∈ interior (effDom φD) ∧
        ∀ k : ℕ,
          IsUnifiedBregmanCVStep variant φP φD f g h A τ σ (x k) (z k) (x (k + 1)) (z (k + 1)) :=
  (Iff.rfl)

@[simp] theorem isUnifiedBregmanCVSeq_primal_iff (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x : ℕ → E) (z : ℕ → F) :
    IsUnifiedBregmanCVSeq .primal φP φD f g D h A τ σ x z ↔
      IsBregmanPrimalCVSeq φP φD f g D h A τ σ x z :=
  (Iff.rfl)

@[simp] theorem isUnifiedBregmanCVSeq_dual_iff (φP : E → EReal) (φD : F → EReal)
    (f : E → EReal) (g : F → EReal) (D : Set E) (h : E → ℝ) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x : ℕ → E) (z : ℕ → F) :
    IsUnifiedBregmanCVSeq .dual φP φD f g D h A τ σ x z ↔
      IsBregmanDualCVSeq φP φD f g D h A τ σ x z := by
  simp only [isUnifiedBregmanCVSeq_def, isBregmanDualCVSeq_def, isUnifiedBregmanCVStep_dual_iff]

/-! #### Iterate Domain and Interior Membership -/

private lemma mem_effDom_of_coe_mul_mem_effDom {X : Type*} {φ : X → EReal} {c : ℝ}
    (hc : 0 < c) {x : X} (hx : x ∈ effDom (fun u ↦ (c : EReal) * φ u)) :
    x ∈ effDom φ := by
  rw [mem_effDom_iff] at hx ⊢
  intro htop
  rw [htop, EReal.coe_mul_top_of_pos hc] at hx
  exact hx rfl

/-- Updated iterates of a unified Bregman Condat–Vũ step lie in the interiors of the primal and
dual kernel domains. -/
theorem isUnifiedBregmanCVStep_mem_interior {variant : BregmanCVVariant}
    {φP : E → EReal} {φD : F → EReal} {f : E → EReal} {g : F → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F}
    (hstep : IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁) :
    x₁ ∈ interior (effDom φP) ∧ z₁ ∈ interior (effDom φD) := by
  rw [isUnifiedBregmanCVStep_def, isBregmanProx_iff, isBregmanProx_iff] at hstep
  exact ⟨hstep.1.1.2, hstep.2.1.2⟩

/-- When `0 < τ` and `0 < σ`, updated iterates of a unified Bregman Condat–Vũ step lie in
`effDom f ∩ interior (effDom φP)` and `effDom g⋆ ∩ interior (effDom φD)`. -/
theorem isUnifiedBregmanCVStep_mem_effDom_inter_interior {variant : BregmanCVVariant}
    {φP : E → EReal} {φD : F → EReal} {f : E → EReal} {g : F → EReal}
    {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁) :
    x₁ ∈ effDom f ∩ interior (effDom φP) ∧
      z₁ ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ interior (effDom φD) := by
  rw [isUnifiedBregmanCVStep_def, isBregmanProx_iff, isBregmanProx_iff] at hstep
  exact ⟨⟨mem_effDom_of_coe_mul_mem_effDom hτ hstep.1.1.1, hstep.1.1.2⟩,
    ⟨mem_effDom_of_coe_mul_mem_effDom hσ hstep.2.1.1, hstep.2.1.2⟩⟩

/-- Along any unified Bregman Condat–Vũ sequence, every iterate `(x k, z k)` belongs to
`interior (effDom φP) × interior (effDom φD)`, and for `1 ≤ k` with `0 < τ` and `0 < σ`,
`x k ∈ effDom f ∩ interior (effDom φP)` and `z k ∈ effDom g⋆ ∩ interior (effDom φD)`. -/
theorem isUnifiedBregmanCVSeq_mem_interior {variant : BregmanCVVariant}
    {φP : E → EReal} {φD : F → EReal} {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x : ℕ → E} {z : ℕ → F}
    (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ x z) :
    (∀ k : ℕ, x k ∈ interior (effDom φP) ∧ z k ∈ interior (effDom φD)) ∧
      (0 < τ → 0 < σ → ∀ k : ℕ, 1 ≤ k →
        x k ∈ effDom f ∩ interior (effDom φP) ∧
          z k ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ interior (effDom φD)) := by
  rw [isUnifiedBregmanCVSeq_def] at hseq
  obtain ⟨hx₀, hz₀, hstep⟩ := hseq
  refine ⟨?_, fun hτ hσ k hk ↦ ?_⟩
  · intro k
    cases k with
    | zero => exact ⟨hx₀.1, hz₀⟩
    | succ n => exact isUnifiedBregmanCVStep_mem_interior (hstep n)
  · cases k with
    | zero => omega
    | succ n => exact isUnifiedBregmanCVStep_mem_effDom_inter_interior hτ hσ (hstep n)

/-- Convenience projection: successor iterates `(x (k + 1), z (k + 1))` of a unified Bregman
Condat–Vũ sequence with `0 < τ` and `0 < σ` lie in `effDom f ∩ interior (effDom φP)` and
`effDom g⋆ ∩ interior (effDom φD)`. -/
theorem isUnifiedBregmanCVSeq_succ_mem_effDom_inter_interior {variant : BregmanCVVariant}
    {φP : E → EReal} {φD : F → EReal} {f : E → EReal} {g : F → EReal}
    {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ} {x : ℕ → E} {z : ℕ → F}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ x z) (k : ℕ) :
    x (k + 1) ∈ effDom f ∩ interior (effDom φP) ∧
      z (k + 1) ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ interior (effDom φD) :=
  (isUnifiedBregmanCVSeq_mem_interior hseq).2 hτ hσ (k + 1) (Nat.succ_pos k)

/-! #### Euclidean Specialization (`φP = halfNormSq`, `φD = halfNormSq`) -/

/-- With Euclidean kernels `halfNormSq`, the Bregman primal Condat–Vũ step reduces to the
classical Euclidean primal Condat–Vũ step expressed via `proximalOp`. -/
theorem isBregmanPrimalCVStep_halfNormSq_iff {f : E → EReal} {g : F → EReal}
    (hf : InGamma0 f) (hg : InGamma0 g) (h : E → ℝ) (A : E →L[ℝ] F)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPrimalCVStep halfNormSq halfNormSq f g h A τ σ x₀ z₀ x₁ z₁ ↔
      x₁ = proximalOp f τ
          (x₀ - (τ : ℝ) • (ContinuousLinearMap.adjoint A z₀ + gradient h x₀)) ∧
        z₁ = proximalOp (fenchelConjugate (innerₗ F) g) σ
          (z₀ + (σ : ℝ) • A (2 • x₁ - x₀)) := by
  rw [isBregmanPrimalCVStep_def,
    isBregmanProx_halfNormSq_smul_iff hf hτ x₀
      (ContinuousLinearMap.adjoint A z₀ + gradient h x₀) x₁,
    show -((σ : ℝ) • A (2 • x₁ - x₀)) = (σ : ℝ) • (-A (2 • x₁ - x₀)) by rw [smul_neg],
    isBregmanProx_halfNormSq_smul_iff hg.fenchelConjugate hσ z₀ (-A (2 • x₁ - x₀)) z₁,
    smul_neg, sub_neg_eq_add]

/-- With Euclidean kernels `halfNormSq`, the Bregman dual Condat–Vũ step reduces to the classical
Euclidean dual Condat–Vũ step expressed via `proximalOp`. -/
theorem isBregmanDualCVStep_halfNormSq_iff {f : E → EReal} {g : F → EReal}
    (hf : InGamma0 f) (hg : InGamma0 g) (h : E → ℝ) (A : E →L[ℝ] F)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanDualCVStep halfNormSq halfNormSq f g h A τ σ x₀ z₀ x₁ z₁ ↔
      z₁ = proximalOp (fenchelConjugate (innerₗ F) g) σ (z₀ + (σ : ℝ) • A x₀) ∧
        x₁ = proximalOp f τ
          (x₀ - (τ : ℝ) •
            (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀)) := by
  rw [isBregmanDualCVStep_def,
    show -((σ : ℝ) • A x₀) = (σ : ℝ) • (-A x₀) by rw [smul_neg],
    isBregmanProx_halfNormSq_smul_iff hg.fenchelConjugate hσ z₀ (-A x₀) z₁,
    smul_neg, sub_neg_eq_add,
    isBregmanProx_halfNormSq_smul_iff hf hτ x₀
      (ContinuousLinearMap.adjoint A (2 • z₁ - z₀) + gradient h x₀) x₁]

/-- Unified Euclidean specialization of `IsUnifiedBregmanCVStep` for `φP = halfNormSq` and
`φD = halfNormSq`. -/
theorem isUnifiedBregmanCVStep_halfNormSq_iff (variant : BregmanCVVariant)
    {f : E → EReal} {g : F → EReal} (hf : InGamma0 f) (hg : InGamma0 g)
    (h : E → ℝ) (A : E →L[ℝ] F) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsUnifiedBregmanCVStep variant halfNormSq halfNormSq f g h A τ σ x₀ z₀ x₁ z₁ ↔
      x₁ = proximalOp f τ
          (x₀ - (τ : ℝ) •
            (ContinuousLinearMap.adjoint A (cvZtilde variant z₀ z₁) + gradient h x₀)) ∧
        z₁ = proximalOp (fenchelConjugate (innerₗ F) g) σ
          (z₀ + (σ : ℝ) • A (cvXtilde variant x₀ x₁)) := by
  cases variant with
  | primal =>
    simpa using isBregmanPrimalCVStep_halfNormSq_iff hf hg h A hτ hσ x₀ z₀ x₁ z₁
  | dual =>
    rw [isUnifiedBregmanCVStep_dual_iff, cvXtilde_dual, cvZtilde_dual, and_comm]
    exact isBregmanDualCVStep_halfNormSq_iff hf hg h A hτ hσ x₀ z₀ x₁ z₁

end AlgorithmDefs

end Papers.arxiv_2203_00252

end

end
