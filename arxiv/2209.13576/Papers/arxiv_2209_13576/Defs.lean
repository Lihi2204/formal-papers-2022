module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import PaperLib.Analysis.AlmostPeriodic.Bogolyubov
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Core Definitions and Pseudometric Carriers for Metrical Levitan and Bebutov Periodicity

Foundational definitions, binary-relation operations, pseudometric function-space carriers, and
metrical Levitan/Bebutov almost periodicity and uniform recurrence notions from Sections 1 and 2
of B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `IsOmegaRhoPeriodic`, `IsRhoPeriodic`, `IsCoordOmegaRhoPeriodic`, `IsCoordRhoPeriodic`,
  `IsMultiPeriodic`, `IsTrigPoly`: $\rho$-periodic functions and trigonometric polynomials.
- `NonnegPseudometricSpace`, `supBoundedPseudometric`, `supContinuousPseudometric`,
  `l1Pseudometric`, `arctanContinuousMetric`: pseudometric function-space carriers.
- `IsLevitanStronglyAlmostPeriodic`, `IsLevitanSemiRhoPeriodic`,
  `IsLevitanSemiCoordRhoPeriodic`, `IsLevitanNormal`, `IsLevitanAlmostPeriodic`,
  `IsBebutovUniformlyRecurrent`, `IsBebutovUniformlyRecurrentType1`: metrical Levitan/Bebutov
  notions and conditions `(C0-K)`–`(C3-K)`.
- `IsLevitanNCAlmostPeriodic`, `IsUniformlyPoissonCStable`, `IsUniformlyPoissonStable`,
  `IsLevitanPreAlmostPeriodic`, `IsLevitanNAlmostPeriodic`, `IsStronglyLevitanNAlmostPeriodic`,
  `IsLevitanNAlmostPeriodicType1`: multi-dimensional Levitan and Bebutov specializations.

## Source correspondence

- `main.tex` lines 83–113, 149–212,
  218–232, 246–267, 290–317, 393–395, 498–502, 555–571.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2209_13576/Errata.lean`.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Binary Relations -/

section Relations
variable {X Y Z : Type*} {ρ : Set (Y × Z)}

/-- Image `ρ(y)` of `y` under `ρ ⊆ Y × Z`. -/
def relImage (ρ : Set (Y × Z)) (y : Y) : Set Z := {z | (y, z) ∈ ρ}
theorem relImage_def (ρ : Set (Y × Z)) (y : Y) : relImage ρ y = {z | (y, z) ∈ ρ} := by rfl
@[simp] theorem mem_relImage_iff {y : Y} {z : Z} : z ∈ relImage ρ y ↔ (y, z) ∈ ρ := by rfl
/-- Composition `σ ∘ ρ` of binary relations `ρ ⊆ X × Y` and `σ ⊆ Y × Z`. -/
def relComp (σ : Set (Y × Z)) (ρ : Set (X × Y)) : Set (X × Z) :=
  {p | ∃ y, (p.1, y) ∈ ρ ∧ (y, p.2) ∈ σ}
theorem relComp_def (σ : Set (Y × Z)) (ρ : Set (X × Y)) :
    relComp σ ρ = {p | ∃ y, (p.1, y) ∈ ρ ∧ (y, p.2) ∈ σ} := by rfl
@[simp] theorem mem_relComp_iff {σ : Set (Y × Z)} {ρ' : Set (X × Y)} {p : X × Z} :
    p ∈ relComp σ ρ' ↔ ∃ y, (p.1, y) ∈ ρ' ∧ (y, p.2) ∈ σ := by rfl
/-- Graph of `h : Y → Z` viewed as a binary relation. -/
def relGraph (h : Y → Z) : Set (Y × Z) := {p | p.2 = h p.1}
theorem relGraph_def (h : Y → Z) : relGraph h = {p | p.2 = h p.1} := by rfl
@[simp] theorem mem_relGraph_iff {h : Y → Z} {p : Y × Z} : p ∈ relGraph h ↔ p.2 = h p.1 := by rfl
/-- Domain `D(ρ)` of `ρ ⊆ Y × Z`. -/
def relDomain (ρ : Set (Y × Z)) : Set Y := {y | ∃ z, (y, z) ∈ ρ}
theorem relDomain_def (ρ : Set (Y × Z)) : relDomain ρ = {y | ∃ z, (y, z) ∈ ρ} := by rfl
@[simp] theorem mem_relDomain_iff {y : Y} : y ∈ relDomain ρ ↔ ∃ z, (y, z) ∈ ρ := by rfl
/-- Range `R(ρ)` of `ρ ⊆ Y × Z`. -/
def relRange (ρ : Set (Y × Z)) : Set Z := {z | ∃ y, (y, z) ∈ ρ}
theorem relRange_def (ρ : Set (Y × Z)) : relRange ρ = {z | ∃ y, (y, z) ∈ ρ} := by rfl
@[simp] theorem mem_relRange_iff {z : Z} : z ∈ relRange ρ ↔ ∃ y, (y, z) ∈ ρ := by rfl
/-- Identity binary relation `I` on `Y`. -/
def idRel (Y : Type*) : Set (Y × Y) := {p | p.2 = p.1}
theorem idRel_def (Y : Type*) : idRel Y = {p | p.2 = p.1} := by rfl
@[simp] theorem mem_idRel_iff {p : Y × Y} : p ∈ idRel Y ↔ p.2 = p.1 := by rfl
@[simp] theorem relImage_idRel (y : Y) : relImage (idRel Y) y = {y} := by ext z; simp [eq_comm]
/-- Scalar-multiplication relation `c I = {(y, c • y)}` on `Y`. -/
def smulRel {R : Type*} [SMul R Y] (c : R) : Set (Y × Y) := {p | p.2 = c • p.1}
theorem smulRel_def {R : Type*} [SMul R Y] (c : R) :
    smulRel (Y := Y) c = {p | p.2 = c • p.1} := by rfl
@[simp] theorem mem_smulRel_iff {R : Type*} [SMul R Y] {c : R} {p : Y × Y} :
    p ∈ smulRel c ↔ p.2 = c • p.1 := by rfl
@[simp] theorem relImage_smulRel {R : Type*} [SMul R Y] (c : R) (y : Y) :
    relImage (smulRel c) y = {c • y} := by ext z; simp
/-- Functional (single-valued) binary relation predicate. -/
def IsFunctionalRel (ρ : Set (Y × Z)) : Prop := ∀ y z₁ z₂, (y, z₁) ∈ ρ → (y, z₂) ∈ ρ → z₁ = z₂
theorem isFunctionalRel_iff :
    IsFunctionalRel ρ ↔ ∀ y z₁ z₂, (y, z₁) ∈ ρ → (y, z₂) ∈ ρ → z₁ = z₂ := by rfl
@[simp] theorem isFunctionalRel_idRel (Y : Type*) : IsFunctionalRel (idRel Y) :=
  fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm
@[simp] theorem isFunctionalRel_smulRel {R : Type*} [SMul R Y] (c : R) :
    IsFunctionalRel (smulRel (Y := Y) c) := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm
@[simp] theorem relComp_graph_subset_iff {h : Y → Z} {ρ₁ : Set (Y × Y)} {ρ₂ : Set (Z × Z)} :
    relComp (relGraph h) ρ₁ ⊆ relComp ρ₂ (relGraph h) ↔
      ∀ y₁ y₂, (y₁, y₂) ∈ ρ₁ → (h y₁, h y₂) ∈ ρ₂ := by
  refine ⟨fun hsub y₁ y₂ hy ↦ ?_, ?_⟩
  · have hmem : (y₁, h y₂) ∈ relComp (relGraph h) ρ₁ := ⟨y₂, hy, rfl⟩
    rcases hsub hmem with ⟨z, hzEq, hz⟩; dsimp only at hzEq hz; rwa [← hzEq]
  · rintro himp ⟨y, z⟩ ⟨y₂, hy, hzEq⟩; dsimp only at hy hzEq; exact ⟨h y, rfl, hzEq ▸ himp y y₂ hy⟩

section LinearPMap
variable {𝕜 : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
/-- Graph of a partially defined linear operator `A : X →ₗ.[𝕜] Y` as a binary relation. -/
def linearPMapRel (A : X →ₗ.[𝕜] Y) : Set (X × Y) := {p | ∃ hx : p.1 ∈ A.domain, p.2 = A ⟨p.1, hx⟩}
theorem linearPMapRel_def (A : X →ₗ.[𝕜] Y) :
    linearPMapRel A = {p | ∃ hx : p.1 ∈ A.domain, p.2 = A ⟨p.1, hx⟩} := by rfl
@[simp] theorem mem_linearPMapRel_iff {A : X →ₗ.[𝕜] Y} {p : X × Y} :
    p ∈ linearPMapRel A ↔ ∃ hx : p.1 ∈ A.domain, p.2 = A ⟨p.1, hx⟩ := by rfl
@[simp] theorem isFunctionalRel_linearPMapRel (A : X →ₗ.[𝕜] Y) :
    IsFunctionalRel (linearPMapRel A) := by rintro x z₁ z₂ ⟨_, h₁⟩ ⟨_, h₂⟩; exact h₁.trans h₂.symm
end LinearPMap
end Relations

/-! ### 2. Domain Translations, Pointwise Covers, and Weighted Spaces -/

section DomainAndWeighted
variable {n : ℕ} {X Y : Type*} {Λ : Set (EuclideanSpace ℝ (Fin n))}
  {τ τ₁ τ₂ : EuclideanSpace ℝ (Fin n)}

/-- Standing collection condition on `ℬ`: a nonempty family of nonempty subsets covering `X`. -/
def IsPointwiseCover (ℬ : Set (Set X)) : Prop :=
  ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧ ∀ x : X, ∃ B ∈ ℬ, x ∈ B
theorem isPointwiseCover_iff {ℬ : Set (Set X)} :
    IsPointwiseCover ℬ ↔ ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧ ∀ x : X, ∃ B ∈ ℬ, x ∈ B := by rfl
@[simp] theorem isPointwiseCover_singleton_univ [Nonempty X] :
    IsPointwiseCover ({univ} : Set (Set X)) :=
  ⟨⟨univ, rfl⟩, fun _ hB ↦ hB.symm ▸ univ_nonempty, fun _ ↦ ⟨univ, rfl, trivial⟩⟩
/-- Admissible translation semigroup `Λ'' = {τ ∈ ℝ^n | τ + Λ ⊆ Λ}`. -/
def lambdaShift (Λ : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {τ | ∀ t ∈ Λ, t + τ ∈ Λ}
theorem lambdaShift_def (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    lambdaShift Λ = {τ | ∀ t ∈ Λ, t + τ ∈ Λ} := by rfl
@[simp] theorem mem_lambdaShift_iff : τ ∈ lambdaShift Λ ↔ ∀ t ∈ Λ, t + τ ∈ Λ := by rfl
theorem zero_mem_lambdaShift (Λ : Set (EuclideanSpace ℝ (Fin n))) : 0 ∈ lambdaShift Λ := by simp
@[simp] theorem lambdaShift_univ :
    lambdaShift (univ : Set (EuclideanSpace ℝ (Fin n))) = univ := by ext; simp
theorem add_mem_lambdaShift (h₁ : τ₁ ∈ lambdaShift Λ) (h₂ : τ₂ ∈ lambdaShift Λ) :
    τ₁ + τ₂ ∈ lambdaShift Λ := fun t ht ↦ add_assoc t τ₁ τ₂ ▸ h₂ _ (h₁ t ht)
/-- Membership predicate for the weighted bounded continuous space `C_{b,ν}(Λ : Y)`, where
`ν : Λ → (0, ∞)` and `1 / ν` is locally bounded (`main.tex:178–180`). -/
def IsWeightedBoundedContinuous [NormedAddCommGroup Y]
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ν : Λ → ℝ) (u : Λ → Y) : Prop :=
  (∀ t : Λ, 0 < ν t) ∧ (∀ t₀ : Λ, ∃ U ∈ 𝓝 t₀, ∃ M : ℝ, ∀ t ∈ U, (ν t)⁻¹ ≤ M) ∧
    Continuous u ∧ ∃ C : ℝ, ∀ t : Λ, ‖u t‖ * ν t ≤ C
theorem isWeightedBoundedContinuous_iff [NormedAddCommGroup Y] {ν : Λ → ℝ} {u : Λ → Y} :
    IsWeightedBoundedContinuous Λ ν u ↔ (∀ t : Λ, 0 < ν t) ∧
      (∀ t₀ : Λ, ∃ U ∈ 𝓝 t₀, ∃ M : ℝ, ∀ t ∈ U, (ν t)⁻¹ ≤ M) ∧
      Continuous u ∧ ∃ C : ℝ, ∀ t : Λ, ‖u t‖ * ν t ≤ C := by rfl
private theorem isWeightedBoundedContinuous_nonvacuous :
    IsWeightedBoundedContinuous (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℂ)) :=
  ⟨fun _ ↦ zero_lt_one, fun _ ↦ ⟨univ, Filter.univ_mem, 1, fun _ _ ↦ by norm_num⟩,
    continuous_const, 1, fun _ ↦ by norm_num⟩
end DomainAndWeighted

/-! ### 3. Definition 1.1 and Trigonometric Polynomials -/

section PeriodicityAndTrigPoly
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] {Λ : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → X → Y}

/-- Definition 1.1(i): `(ω, ρ)`-periodicity of `F : Λ × X → Y`. -/
def IsOmegaRhoPeriodic [TopologicalSpace Y] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n)) (ρ : Set (Y × Y)) (F : EuclideanSpace ℝ (Fin n) → X → Y) :
    Prop :=
  ω ≠ 0 ∧ ω ∈ lambdaShift Λ ∧ ContinuousOn (Function.uncurry F) (Λ ×ˢ univ) ∧
    ∀ t ∈ Λ, ∀ x, F (t + ω) x ∈ relImage ρ (F t x)
theorem isOmegaRhoPeriodic_iff [TopologicalSpace Y] {ω : EuclideanSpace ℝ (Fin n)}
    {ρ : Set (Y × Y)} : IsOmegaRhoPeriodic Λ ω ρ F ↔ ω ≠ 0 ∧ ω ∈ lambdaShift Λ ∧
      ContinuousOn (Function.uncurry F) (Λ ×ˢ univ) ∧
      ∀ t ∈ Λ, ∀ x, F (t + ω) x ∈ relImage ρ (F t x) := by rfl
/-- Definition 1.1(i): `ρ`-periodicity of `F : Λ × X → Y`. -/
def IsRhoPeriodic [TopologicalSpace Y] (Λ : Set (EuclideanSpace ℝ (Fin n))) (ρ : Set (Y × Y))
    (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop := ∃ ω, IsOmegaRhoPeriodic Λ ω ρ F
theorem isRhoPeriodic_iff [TopologicalSpace Y] {ρ : Set (Y × Y)} :
    IsRhoPeriodic Λ ρ F ↔ ∃ ω, IsOmegaRhoPeriodic Λ ω ρ F := by rfl
/-- Definition 1.1(ii): coordinatewise `(ω_j, ρ_j)_{1 ≤ j ≤ n}`-periodicity of `F : Λ × X → Y`. -/
def IsCoordOmegaRhoPeriodic [TopologicalSpace Y] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (ω : Fin n → ℝ) (ρ : Fin n → Set (Y × Y)) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  (∀ j, ω j ≠ 0) ∧ (∀ j, ω j • EuclideanSpace.single j (1 : ℝ) ∈ lambdaShift Λ) ∧
    ContinuousOn (Function.uncurry F) (Λ ×ˢ univ) ∧
    ∀ j, ∀ t ∈ Λ, ∀ x, F (t + ω j • EuclideanSpace.single j (1 : ℝ)) x ∈ relImage (ρ j) (F t x)
theorem isCoordOmegaRhoPeriodic_iff [TopologicalSpace Y] {ω : Fin n → ℝ}
    {ρ : Fin n → Set (Y × Y)} : IsCoordOmegaRhoPeriodic Λ ω ρ F ↔
      (∀ j, ω j ≠ 0) ∧ (∀ j, ω j • EuclideanSpace.single j (1 : ℝ) ∈ lambdaShift Λ) ∧
      ContinuousOn (Function.uncurry F) (Λ ×ˢ univ) ∧ ∀ j, ∀ t ∈ Λ, ∀ x,
        F (t + ω j • EuclideanSpace.single j (1 : ℝ)) x ∈ relImage (ρ j) (F t x) := by rfl
/-- Definition 1.1(ii): coordinatewise `(ρ_j)_{1 ≤ j ≤ n}`-periodicity of `F : Λ × X → Y`. -/
def IsCoordRhoPeriodic [TopologicalSpace Y] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Fin n → Set (Y × Y)) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∃ ω, IsCoordOmegaRhoPeriodic Λ ω ρ F
theorem isCoordRhoPeriodic_iff [TopologicalSpace Y] {ρ : Fin n → Set (Y × Y)} :
    IsCoordRhoPeriodic Λ ρ F ↔ ∃ ω, IsCoordOmegaRhoPeriodic Λ ω ρ F := by rfl
/-- Definition 1.1(iii): multi-periodicity (`ρ_j = I` for all `j`). -/
def IsMultiPeriodic [TopologicalSpace Y] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop := IsCoordRhoPeriodic Λ (fun _ ↦ idRel Y) F
theorem isMultiPeriodic_iff [TopologicalSpace Y] :
    IsMultiPeriodic Λ F ↔ IsCoordRhoPeriodic Λ (fun _ ↦ idRel Y) F := by rfl
/-- Trigonometric polynomials `P(t; x) = ∑_{j=1}^m exp(i ⟨λ_j, t⟩) • c_j(x)` with `c_j ∈ C(X,Y)`. -/
def IsTrigPoly [NormedAddCommGroup Y] [NormedSpace ℂ Y] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∃ (m : ℕ) (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (cs : Fin m → C(X, Y)), ∀ t ∈ Λ, ∀ x,
    P t x = ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) • cs j x
theorem isTrigPoly_iff [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {P : EuclideanSpace ℝ (Fin n) → X → Y} : IsTrigPoly Λ P ↔
      ∃ (m : ℕ) (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (cs : Fin m → C(X, Y)), ∀ t ∈ Λ, ∀ x,
        P t x = ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) • cs j x := by rfl
theorem IsTrigPoly.shift [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {P : EuclideanSpace ℝ (Fin n) → X → Y} (hP : IsTrigPoly Λ P)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : τ ∈ lambdaShift Λ) :
    IsTrigPoly Λ (fun t x ↦ P (t + τ) x) := by
  rcases hP with ⟨m, freqs, cs, hEq⟩
  refine ⟨m, freqs, fun j ↦ Complex.exp (Complex.I * (inner ℝ (freqs j) τ : ℂ)) • cs j, ?_⟩
  intro t ht x; dsimp only; rw [hEq (t + τ) (hτ t ht) x]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [inner_add_right, mul_add, Complex.exp_add, mul_smul]
end PeriodicityAndTrigPoly

/-! ### 4. Pseudometric Spaces of Nonnegative Functions -/

/-- A pseudometric space `(P_K, d_K)` of nonnegative functions `α → ℝ≥0` containing `0`. -/
structure NonnegPseudometricSpace (α : Type*) where
  /-- Underlying subset `P_K ⊆ (α → ℝ≥0)`. -/
  carrier : Set (α → ℝ≥0)
  /-- The zero function belongs to `P_K`. -/
  zero_mem : (0 : α → ℝ≥0) ∈ carrier
  /-- Pseudometric structure `d_K` on `P_K`. -/
  instPseudoMetric : PseudoMetricSpace carrier

section Pseudometrics
variable {α : Type*} {n : ℕ} {Λ K : Set (EuclideanSpace ℝ (Fin n))}

/-- Distance-to-zero functional `‖g‖_{P_K} := d_K(g, 0)` on a `NonnegPseudometricSpace`. -/
def pseudonorm (P : NonnegPseudometricSpace α) (g : α → ℝ≥0) (hg : g ∈ P.carrier) : ℝ :=
  @dist P.carrier P.instPseudoMetric.toDist ⟨g, hg⟩ ⟨0, P.zero_mem⟩
theorem pseudonorm_def (P : NonnegPseudometricSpace α) (g : α → ℝ≥0) (hg : g ∈ P.carrier) :
    pseudonorm P g hg = @dist P.carrier P.instPseudoMetric.toDist ⟨g, hg⟩ ⟨0, P.zero_mem⟩ := by rfl
theorem pseudonorm_eq_dist (P : NonnegPseudometricSpace α) (g : α → ℝ≥0) (hg : g ∈ P.carrier) :
    pseudonorm P g hg = @dist P.carrier P.instPseudoMetric.toDist ⟨g, hg⟩ ⟨0, P.zero_mem⟩ := by rfl
@[simp] theorem pseudonorm_zero (P : NonnegPseudometricSpace α) :
    pseudonorm P 0 P.zero_mem = 0 := @dist_self P.carrier P.instPseudoMetric ⟨0, P.zero_mem⟩
theorem pseudonorm_nonneg (P : NonnegPseudometricSpace α) (g : α → ℝ≥0) (hg : g ∈ P.carrier) :
    0 ≤ pseudonorm P g hg := @dist_nonneg P.carrier P.instPseudoMetric ⟨g, hg⟩ ⟨0, P.zero_mem⟩
/-- Pointwise scalar multiplication `c • f` of `f : α → ℝ≥0` by `c : ℝ≥0`. -/
def nonnegScale (c : ℝ≥0) (f : α → ℝ≥0) : α → ℝ≥0 := c • f
theorem nonnegScale_def (c : ℝ≥0) (f : α → ℝ≥0) : nonnegScale c f = c • f := by rfl
@[simp] theorem nonnegScale_apply (c : ℝ≥0) (f : α → ℝ≥0) (t : α) :
    nonnegScale c f t = c * f t := by rfl
/-- Predicate that `K ⊆ ℝ^n` is compact and `K ∩ Λ` is nonempty. -/
def IsCompactInter (Λ K : Set (EuclideanSpace ℝ (Fin n))) : Prop := IsCompact K ∧ (K ∩ Λ).Nonempty
theorem isCompactInter_iff : IsCompactInter Λ K ↔ IsCompact K ∧ (K ∩ Λ).Nonempty := by rfl
@[simp] theorem isCompactInter_univ_iff :
    IsCompactInter univ K ↔ IsCompact K ∧ K.Nonempty := by simp [IsCompactInter]
theorem IsCompactInter.isCompact (h : IsCompactInter Λ K) : IsCompact K := h.1
theorem IsCompactInter.inter_nonempty (h : IsCompactInter Λ K) : (K ∩ Λ).Nonempty := h.2
theorem IsCompactInter.nonempty (h : IsCompactInter Λ K) : K.Nonempty := h.2.mono inter_subset_left
/-- Family of pseudometric spaces `P_K` indexed by compact sets `K` meeting `Λ`. -/
abbrev CompactMetricFamily (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompactInter Λ K → NonnegPseudometricSpace ↥(K ∩ Λ)
/-- Family of nonnegative weights `𝔽_K : K ∩ Λ → ℝ≥0` indexed by compact sets `K` meeting `Λ`. -/
abbrev CompactWeightFamily (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))), IsCompactInter Λ K → ↥(K ∩ Λ) → ℝ≥0

private noncomputable def toBoundedRealBCF [TopologicalSpace α]
    (g : {f : α → ℝ≥0 | Continuous f ∧ ∃ C : ℝ, ∀ t : α, (f t : ℝ) ≤ C}) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ (g.1 t : ℝ))
    (NNReal.continuous_coe.comp g.2.1) (max g.2.2.choose 0) fun t ↦ by
      simp only [NNReal.norm_eq]; exact (g.2.2.choose_spec t).trans (le_max_left _ _)
/-- Canonical pseudometric space `C_b(α, ℝ≥0)` with the supremum metric. -/
noncomputable def supBoundedPseudometric (α : Type*) [TopologicalSpace α] :
    NonnegPseudometricSpace α where
  carrier := {f : α → ℝ≥0 | Continuous f ∧ ∃ C : ℝ, ∀ t : α, (f t : ℝ) ≤ C}
  zero_mem := ⟨continuous_const, 0, fun _ ↦ le_rfl⟩
  instPseudoMetric := PseudoMetricSpace.induced toBoundedRealBCF inferInstance
@[simp] theorem mem_supBoundedPseudometric_iff [TopologicalSpace α] {g : α → ℝ≥0} :
    g ∈ (supBoundedPseudometric α).carrier ↔ Continuous g ∧ ∃ C : ℝ, ∀ t, (g t : ℝ) ≤ C := by rfl
theorem pseudonorm_supBoundedPseudometric_le_iff [TopologicalSpace α] {g : α → ℝ≥0}
    (hg : g ∈ (supBoundedPseudometric α).carrier) {ε : ℝ} (hε : 0 ≤ ε) :
    pseudonorm (supBoundedPseudometric α) g hg ≤ ε ↔ ∀ t : α, (g t : ℝ) ≤ ε := by
  have hzero : toBoundedRealBCF ⟨0, (supBoundedPseudometric α).zero_mem⟩ = 0 := by ext; rfl
  have hd : pseudonorm (supBoundedPseudometric α) g hg = dist (toBoundedRealBCF ⟨g, hg⟩)
      (toBoundedRealBCF ⟨0, (supBoundedPseudometric α).zero_mem⟩) := rfl
  rw [hd, hzero, dist_zero_right, BoundedContinuousFunction.norm_le hε]
  exact forall_congr' fun t ↦ by change ‖(g t : ℝ)‖ ≤ ε ↔ _; simp
/-- Canonical supremum pseudometric space `C_b(K ∩ Λ, ℝ≥0)` on `K ∩ Λ`. -/
noncomputable abbrev supContinuousPseudometric (Λ K : Set (EuclideanSpace ℝ (Fin n))) :
    NonnegPseudometricSpace ↥(K ∩ Λ) := supBoundedPseudometric ↥(K ∩ Λ)
theorem mem_supContinuousPseudometric_of_compact [CompactSpace ↥(K ∩ Λ)] {g : ↥(K ∩ Λ) → ℝ≥0} :
    g ∈ (supContinuousPseudometric Λ K).carrier ↔ Continuous g := by
  rw [mem_supBoundedPseudometric_iff, and_iff_left_iff_imp]; intro hg
  rcases (isCompact_range (NNReal.continuous_coe.comp hg)).bddAbove with ⟨C, hC⟩
  exact ⟨C, fun t ↦ hC ⟨t, rfl⟩⟩

private noncomputable def toSpaceL1 [MeasurableSpace α] (μ : Measure α)
    (g : {f : α → ℝ≥0 | Integrable (fun t ↦ (f t : ℝ)) μ}) : α →₁[μ] ℝ :=
  g.2.toL1 (fun t ↦ (g.1 t : ℝ))
/-- Canonical `L¹(μ)` pseudometric space of `μ`-integrable nonnegative functions on `α`. -/
noncomputable def l1Pseudometric [MeasurableSpace α] (μ : Measure α) :
    NonnegPseudometricSpace α where
  carrier := {f : α → ℝ≥0 | Integrable (fun t ↦ (f t : ℝ)) μ}
  zero_mem := integrable_zero α ℝ μ
  instPseudoMetric := PseudoMetricSpace.induced (toSpaceL1 μ) inferInstance
@[simp] theorem mem_l1Pseudometric_iff [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0} :
    g ∈ (l1Pseudometric μ).carrier ↔ Integrable (fun t ↦ (g t : ℝ)) μ := by rfl
theorem pseudonorm_l1Pseudometric_eq_integral [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0}
    (hg : g ∈ (l1Pseudometric μ).carrier) :
    pseudonorm (l1Pseudometric μ) g hg = ∫ t : α, (g t : ℝ) ∂μ := by
  have hg' : Integrable (fun t ↦ (g t : ℝ)) μ := hg
  have hzero : toSpaceL1 μ ⟨0, (l1Pseudometric μ).zero_mem⟩ = 0 := by
    change (integrable_zero α ℝ μ).toL1 (0 : α → ℝ) = 0; simp
  have hd : pseudonorm (l1Pseudometric μ) g hg =
      dist (hg'.toL1 (fun t ↦ (g t : ℝ))) (toSpaceL1 μ ⟨0, (l1Pseudometric μ).zero_mem⟩) := rfl
  rw [hd, hzero, dist_zero_right, Integrable.norm_toL1_eq_lintegral_norm]; symm
  refine (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ (g t).2)
    hg'.aestronglyMeasurable).trans ?_
  congr 1; exact lintegral_congr fun _ ↦ by simp
/-- Canonical `L¹(K)` pseudometric space of integrable nonnegative functions on `K ⊆ ℝ^n`. -/
noncomputable abbrev l1CompactPseudometric (K : Set (EuclideanSpace ℝ (Fin n))) :
    NonnegPseudometricSpace ↥K := l1Pseudometric (Measure.comap Subtype.val volume)

private noncomputable def toArctanBCF
    (g : {f : EuclideanSpace ℝ (Fin n) → ℝ≥0 | Continuous f}) : EuclideanSpace ℝ (Fin n) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.arctan (g.1 x))
    (Real.continuous_arctan.comp (NNReal.continuous_coe.comp g.2)) (Real.pi / 2) fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
/-- Metric space of continuous `f : ℝ^n → ℝ≥0` with `sup |arctan f - arctan g|` (Example 2.10). -/
noncomputable def arctanContinuousMetric (n : ℕ) :
    NonnegPseudometricSpace (EuclideanSpace ℝ (Fin n)) where
  carrier := {f : EuclideanSpace ℝ (Fin n) → ℝ≥0 | Continuous f}
  zero_mem := continuous_const
  instPseudoMetric := PseudoMetricSpace.induced toArctanBCF inferInstance
@[simp] theorem mem_arctanContinuousMetric_iff {g : EuclideanSpace ℝ (Fin n) → ℝ≥0} :
    g ∈ (arctanContinuousMetric n).carrier ↔ Continuous g := by rfl
theorem dist_arctanContinuousMetric_le_iff {f g : EuclideanSpace ℝ (Fin n) → ℝ≥0}
    (hf : f ∈ (arctanContinuousMetric n).carrier) (hg : g ∈ (arctanContinuousMetric n).carrier)
    {ε : ℝ} (hε : 0 ≤ ε) :
    @dist _ (arctanContinuousMetric n).instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩ ≤ ε ↔
      ∀ x, |Real.arctan (f x) - Real.arctan (g x)| ≤ ε := by
  have hd : @dist _ (arctanContinuousMetric n).instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩ =
      dist (toArctanBCF ⟨f, hf⟩) (toArctanBCF ⟨g, hg⟩) := rfl
  rw [hd, dist_eq_norm, BoundedContinuousFunction.norm_le hε]
  exact forall_congr' fun x ↦ by change ‖Real.arctan (f x) - Real.arctan (g x)‖ ≤ ε ↔ _; simp
theorem pseudonorm_arctanContinuousMetric_le_iff {g : EuclideanSpace ℝ (Fin n) → ℝ≥0}
    (hg : g ∈ (arctanContinuousMetric n).carrier) {ε : ℝ} (hε : 0 ≤ ε) :
    pseudonorm (arctanContinuousMetric n) g hg ≤ ε ↔ ∀ x, Real.arctan (g x) ≤ ε := by
  rw [pseudonorm_eq_dist,
    dist_arctanContinuousMetric_le_iff hg (arctanContinuousMetric n).zero_mem hε]
  refine forall_congr' fun x ↦ ?_
  have h0 : (0 : ℝ) ≤ Real.arctan (g x) := Real.arctan_nonneg.mpr (g x).2
  simp only [Pi.zero_apply, NNReal.coe_zero, Real.arctan_zero, sub_zero, abs_of_nonneg h0]
end Pseudometrics

/-! ### 5. Metrical Levitan and Bebutov Definitions and Conditions `(C0-K)`–`(C3-K)` -/

section WeightedAndConditions
variable {α X : Type*} {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
  {Λ K : Set (EuclideanSpace ℝ (Fin n))} {P : NonnegPseudometricSpace α} {B : Set X}
  {g : X → α → ℝ≥0} {hg : ∀ x ∈ B, g x ∈ P.carrier} {δ ε : ℝ}
/-- Weighted `φ`-difference `t ↦ 𝔽_K(t) * φ(‖f(t) - g(t)‖)` restricted to `K ∩ Λ`. -/
def weightedPhiDiff (φ : ℝ≥0 → ℝ≥0) (𝔽K : ↥(K ∩ Λ) → ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin n) → Y) : ↥(K ∩ Λ) → ℝ≥0 := fun t ↦ 𝔽K t * φ ‖f t.1 - g t.1‖₊
theorem weightedPhiDiff_def (φ : ℝ≥0 → ℝ≥0) (𝔽K : ↥(K ∩ Λ) → ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin n) → Y) :
    weightedPhiDiff φ 𝔽K f g = fun t ↦ 𝔽K t * φ ‖f t.1 - g t.1‖₊ := by rfl
@[simp] theorem weightedPhiDiff_apply (φ : ℝ≥0 → ℝ≥0) (𝔽K : ↥(K ∩ Λ) → ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin n) → Y) (t : ↥(K ∩ Λ)) :
    weightedPhiDiff φ 𝔽K f g t = 𝔽K t * φ ‖f t.1 - g t.1‖₊ := by rfl
/-- Totalization-safe supremum `sup_{x ∈ B} ‖g_x‖_{P_K}` valued in `ℝ≥0∞`. -/
noncomputable def supPseudonormOn (P : NonnegPseudometricSpace α) (B : Set X) (g : X → α → ℝ≥0)
    (hg : ∀ x ∈ B, g x ∈ P.carrier) : ℝ≥0∞ :=
  ⨆ (x : X) (hx : x ∈ B), ENNReal.ofReal (pseudonorm P (g x) (hg x hx))
theorem supPseudonormOn_def (P : NonnegPseudometricSpace α) (B : Set X) (g : X → α → ℝ≥0)
    (hg : ∀ x ∈ B, g x ∈ P.carrier) : supPseudonormOn P B g hg =
      ⨆ (x : X) (hx : x ∈ B), ENNReal.ofReal (pseudonorm P (g x) (hg x hx)) := by rfl
@[simp] theorem supPseudonormOn_le_ofReal_iff (hε : 0 ≤ ε) :
    supPseudonormOn P B g hg ≤ ENNReal.ofReal ε ↔
      ∀ x (hx : x ∈ B), pseudonorm P (g x) (hg x hx) ≤ ε := by
  simp only [supPseudonormOn, iSup_le_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ ENNReal.ofReal_le_ofReal_iff hε
theorem le_of_supPseudonormOn_lt_ofReal (h : supPseudonormOn P B g hg < ENNReal.ofReal ε)
    {x : X} (hx : x ∈ B) : pseudonorm P (g x) (hg x hx) < ε := by
  have hε : 0 < ε := by by_contra! hle; simp [ENNReal.ofReal_of_nonpos hle] at h
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((le_iSup₂_of_le x hx le_rfl).trans_lt h)
theorem supPseudonormOn_lt_ofReal_of_le (hδ : 0 ≤ δ) (hδε : δ < ε)
    (h : ∀ x (hx : x ∈ B), pseudonorm P (g x) (hg x hx) ≤ δ) :
    supPseudonormOn P B g hg < ENNReal.ofReal ε :=
  ((supPseudonormOn_le_ofReal_iff hδ).mpr h).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans_lt hδε)).mpr hδε)
theorem tendsto_supPseudonormOn_zero_iff {gs : ℕ → X → α → ℝ≥0}
    {hgs : ∀ k, ∀ x ∈ B, gs k x ∈ P.carrier} :
    Tendsto (fun k ↦ supPseudonormOn P B (gs k) (hgs k)) atTop (nhds 0) ↔ ∀ ε : ℝ, 0 < ε →
      ∃ k₀, ∀ k ≥ k₀, ∀ x (hx : x ∈ B), pseudonorm P (gs k x) (hgs k x hx) < ε := by
  rw [ENNReal.tendsto_nhds_zero]; refine ⟨fun h ε hε ↦ ?_, fun h r hr ↦ ?_⟩
  · rcases eventually_atTop.mp (h _ (ENNReal.ofReal_pos.mpr (half_pos hε))) with ⟨k₀, hk₀⟩
    exact ⟨k₀, fun k hk x hx ↦ by
      linarith [(supPseudonormOn_le_ofReal_iff (half_pos hε).le).mp (hk₀ k hk) x hx]⟩
  · by_cases htop : r = ⊤
    · subst htop; exact Eventually.of_forall fun _ ↦ le_top
    · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
      rcases h (r.toReal / 2) (half_pos hr') with ⟨k₀, hk₀⟩
      filter_upwards [Ici_mem_atTop k₀] with k hk
      exact (((supPseudonormOn_le_ofReal_iff (half_pos hr').le).mpr fun x hx ↦ (hk₀ k hk x hx).le
        ).trans (ENNReal.ofReal_le_ofReal (by linarith))).trans_eq (ENNReal.ofReal_toReal htop)
/-- Condition `(C0-K)`: solidity and monotonicity of `‖·‖_{P_K}` under `0 ≤ f ≤ g`. -/
def SatisfiesC0 (P : NonnegPseudometricSpace α) : Prop := ∀ {f g : α → ℝ≥0} (hg : g ∈ P.carrier),
  f ≤ g → ∃ hf : f ∈ P.carrier, pseudonorm P f hf ≤ pseudonorm P g hg
theorem satisfiesC0_iff : SatisfiesC0 P ↔ ∀ {f g : α → ℝ≥0} (hg : g ∈ P.carrier), f ≤ g →
    ∃ hf : f ∈ P.carrier, pseudonorm P f hf ≤ pseudonorm P g hg := by rfl
/-- Condition `(C1-K)`: closure under nonnegative scaling `d' f` with linear growth bound. -/
def SatisfiesC1 (P : NonnegPseudometricSpace α) : Prop :=
  (∀ (c : ℝ≥0) {f}, f ∈ P.carrier → c • f ∈ P.carrier) ∧ ∃ dP > 0, ∀ (c : ℝ≥0) {f}
    (hf : f ∈ P.carrier) (hcf : c • f ∈ P.carrier),
    pseudonorm P (c • f) hcf ≤ dP * (1 + (c : ℝ)) * pseudonorm P f hf
theorem satisfiesC1_iff : SatisfiesC1 P ↔ (∀ (c : ℝ≥0) {f}, f ∈ P.carrier → c • f ∈ P.carrier) ∧
    ∃ dP > 0, ∀ (c : ℝ≥0) {f} (hf : f ∈ P.carrier) (hcf : c • f ∈ P.carrier),
      pseudonorm P (c • f) hcf ≤ dP * (1 + (c : ℝ)) * pseudonorm P f hf := by rfl
/-- Condition `(C2-K)`: two-term domination `0 ≤ w ≤ d' (f + g)` (`d' > 0`) in `P_K`. -/
def SatisfiesC2 (P : NonnegPseudometricSpace α) : Prop :=
  ∃ eP > 0, ∀ {f g w} (hf : f ∈ P.carrier) (hg : g ∈ P.carrier) {c : ℝ≥0},
    0 < c → w ≤ c • (f + g) → ∃ hw : w ∈ P.carrier,
      pseudonorm P w hw ≤ eP * (1 + (c : ℝ)) * (pseudonorm P f hf + pseudonorm P g hg)
theorem satisfiesC2_iff : SatisfiesC2 P ↔ ∃ eP > 0, ∀ {f g w} (hf : f ∈ P.carrier)
    (hg : g ∈ P.carrier) {c : ℝ≥0}, 0 < c → w ≤ c • (f + g) → ∃ hw : w ∈ P.carrier,
      pseudonorm P w hw ≤ eP * (1 + (c : ℝ)) * (pseudonorm P f hf + pseudonorm P g hg) := by rfl
/-- Condition `(C3-K)`: three-term domination `0 ≤ w ≤ d' (f + g + h)` (`d' > 0`) in `P_K`. -/
def SatisfiesC3 (P : NonnegPseudometricSpace α) : Prop :=
  ∃ fP > 0, ∀ {f g h w} (hf : f ∈ P.carrier) (hg : g ∈ P.carrier) (hh : h ∈ P.carrier) {c : ℝ≥0},
    0 < c → w ≤ c • (f + g + h) → ∃ hw : w ∈ P.carrier, pseudonorm P w hw ≤
      fP * (1 + (c : ℝ)) * (pseudonorm P f hf + pseudonorm P g hg + pseudonorm P h hh)
theorem satisfiesC3_iff : SatisfiesC3 P ↔ ∃ fP > 0, ∀ {f g h w} (hf : f ∈ P.carrier)
    (hg : g ∈ P.carrier) (hh : h ∈ P.carrier) {c : ℝ≥0}, 0 < c → w ≤ c • (f + g + h) →
    ∃ hw : w ∈ P.carrier, pseudonorm P w hw ≤
      fP * (1 + (c : ℝ)) * (pseudonorm P f hf + pseudonorm P g hg + pseudonorm P h hh) := by rfl
end WeightedAndConditions

section MetricalClasses
variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
  {Λ Λ' K : Set (EuclideanSpace ℝ (Fin n))} {hK : IsCompactInter Λ K} {φ : ℝ≥0 → ℝ≥0}
  {𝔽 : CompactWeightFamily Λ} {ℬ : Set (Set X)} {B : Set X} {ρ : Set (Y × Y)}
  {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → X → Y}

/-- Metrical convergence on `K ∩ Λ` with `P_K`-membership for all `x : X` (Definition 2.1). -/
def ApproximatesOnCompact (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (P : CompactMetricFamily Λ) (B : Set X)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompactInter Λ K)
    (seq : ℕ → EuclideanSpace ℝ (Fin n) → X → Y) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∃ hmem : ∀ k x, weightedPhiDiff φ (𝔽 K hK) (seq k · x) (F · x) ∈ (P K hK).carrier,
    Tendsto (fun k ↦ supPseudonormOn (P K hK) B
      (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (seq k · x) (F · x)) (fun x _ ↦ hmem k x)) atTop (nhds 0)
theorem approximatesOnCompact_iff {seq : ℕ → EuclideanSpace ℝ (Fin n) → X → Y} :
    ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F ↔
      ∃ hmem : ∀ k x, weightedPhiDiff φ (𝔽 K hK) (seq k · x) (F · x) ∈ (P K hK).carrier,
        Tendsto (fun k ↦ supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
          (seq k · x) (F · x)) (fun x _ ↦ hmem k x)) atTop (nhds 0) := by rfl
/-- Definition 2.1: Levitan strong `(φ, 𝔽_K, ℬ, P_K)`-almost periodicity. -/
def IsLevitanStronglyAlmostPeriodic [TopologicalSpace X] [NormedSpace ℂ Y]
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0) (𝔽 : CompactWeightFamily Λ)
    (ℬ : Set (Set X)) (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
    ∃ seq, (∀ k, IsTrigPoly Λ (seq k)) ∧ ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F
theorem isLevitanStronglyAlmostPeriodic_iff [TopologicalSpace X] [NormedSpace ℂ Y] :
    IsLevitanStronglyAlmostPeriodic Λ φ 𝔽 ℬ P F ↔ ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
      ∃ seq, (∀ k, IsTrigPoly Λ (seq k)) ∧ ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F := by rfl
/-- Definition 2.1: Levitan semi-`(φ, ρ, 𝔽_K, ℬ, P_K)`-periodicity. -/
def IsLevitanSemiRhoPeriodic [TopologicalSpace X] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ≥0 → ℝ≥0) (ρ : Set (Y × Y)) (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
    ∃ seq, (∀ k, IsRhoPeriodic Λ ρ (seq k)) ∧ ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F
theorem isLevitanSemiRhoPeriodic_iff [TopologicalSpace X] :
    IsLevitanSemiRhoPeriodic Λ φ ρ 𝔽 ℬ P F ↔ ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
      ∃ seq, (∀ k, IsRhoPeriodic Λ ρ (seq k)) ∧ ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F := by rfl
/-- Definition 2.1: Levitan semi-`(φ, ρ_j, 𝔽_K, ℬ, P_K)_{1 ≤ j ≤ n}`-periodicity. -/
def IsLevitanSemiCoordRhoPeriodic [TopologicalSpace X] (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ≥0 → ℝ≥0) (ρs : Fin n → Set (Y × Y)) (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
    ∃ seq, (∀ k, IsCoordRhoPeriodic Λ ρs (seq k)) ∧ ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F
theorem isLevitanSemiCoordRhoPeriodic_iff [TopologicalSpace X] {ρs : Fin n → Set (Y × Y)} :
    IsLevitanSemiCoordRhoPeriodic Λ φ ρs 𝔽 ℬ P F ↔ ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K),
      ∃ seq, (∀ k, IsCoordRhoPeriodic Λ ρs (seq k)) ∧
        ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F := by rfl
/-- Definition 2.4: Levitan `(φ, R, ℬ, 𝔽_K, P_K)`-normality. -/
def IsLevitanNormal (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (R : Set (ℕ → EuclideanSpace ℝ (Fin n))) (ℬ : Set (Set X)) (𝔽 : CompactWeightFamily Λ)
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ b ∈ R, ∃ sub : ℕ → ℕ, StrictMono sub ∧
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ m' ≥ m₀,
      ∃ hmem : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + b (sub m)) x)
          (fun t ↦ F (t + b (sub m')) x) ∈ (P K hK).carrier,
        supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x))
          (fun x _ ↦ hmem x) < ENNReal.ofReal ε
theorem isLevitanNormal_iff {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} :
    IsLevitanNormal Λ φ R ℬ 𝔽 P F ↔ ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ b ∈ R,
      ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ m' ≥ m₀,
        ∃ hmem : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + b (sub m)) x)
            (fun t ↦ F (t + b (sub m')) x) ∈ (P K hK).carrier,
          supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x))
            (fun x _ ↦ hmem x) < ENNReal.ofReal ε := by rfl
/-- Definition 2.5(i): Levitan `(φ, 𝔽_K, ℬ, Λ', ρ, P_K)`-almost periodicity. -/
def IsLevitanAlmostPeriodic (Λ Λ' : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X)) (ρ : Set (Y × Y))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ ε : ℝ, 0 < ε → ∀ K (hK : IsCompactInter Λ K), ∃ l : ℝ, 0 < l ∧ ∀ t₀ ∈ Λ',
    ∃ τ ∈ closedBall t₀ l ∩ Λ', ∃ y : EuclideanSpace ℝ (Fin n) → X → Y,
      (∀ t ∈ Λ, ∀ x ∈ B, y t x ∈ relImage ρ (F t x)) ∧
      ∃ hmem : ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y · x) ∈ (P K hK).carrier,
        supPseudonormOn (P K hK) B
          (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y · x)) hmem ≤ ENNReal.ofReal ε
theorem isLevitanAlmostPeriodic_iff : IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ P F ↔
    ∀ B ∈ ℬ, ∀ ε : ℝ, 0 < ε → ∀ K (hK : IsCompactInter Λ K), ∃ l : ℝ, 0 < l ∧ ∀ t₀ ∈ Λ',
      ∃ τ ∈ closedBall t₀ l ∩ Λ', ∃ y : EuclideanSpace ℝ (Fin n) → X → Y,
        (∀ t ∈ Λ, ∀ x ∈ B, y t x ∈ relImage ρ (F t x)) ∧
        ∃ hmem : ∀ x ∈ B,
            weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y · x) ∈ (P K hK).carrier,
          supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x)
            (y · x)) hmem ≤ ENNReal.ofReal ε := by rfl
/-- Metrical Bebutov convergence along `(τ_k)` against witnesses `y_k(t, x) ∈ ρ(F(t, x))`. -/
def BebutovConvergesOn (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (ρ : Set (Y × Y)) (P : CompactMetricFamily Λ) (B : Set X)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompactInter Λ K)
    (τ : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin n) → X → Y)
    (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  (∀ k, ∀ t ∈ Λ, ∀ x ∈ B, y k t x ∈ relImage ρ (F t x)) ∧
    ∃ hmem : ∀ k, ∀ x ∈ B,
        weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ k) x) (y k · x) ∈ (P K hK).carrier,
      Tendsto (fun k ↦ supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
        (fun t ↦ F (t + τ k) x) (y k · x)) (hmem k)) atTop (nhds 0)
theorem bebutovConvergesOn_iff {τ : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin n) → X → Y} : BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F ↔
      (∀ k, ∀ t ∈ Λ, ∀ x ∈ B, y k t x ∈ relImage ρ (F t x)) ∧ ∃ hmem : ∀ k, ∀ x ∈ B,
          weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ k) x) (y k · x) ∈ (P K hK).carrier,
        Tendsto (fun k ↦ supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ F (t + τ k) x) (y k · x)) (hmem k)) atTop (nhds 0) := by rfl
/-- Definition 2.5(ii): Bebutov uniform recurrence (`k`-independent witness `y_{t; x}`). -/
def IsBebutovUniformlyRecurrent (Λ Λ' : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X)) (ρ : Set (Y × Y))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∃ τ, (∀ k, τ k ∈ Λ') ∧
    Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧ ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ (fun _ ↦ y) F
theorem isBebutovUniformlyRecurrent_iff : IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F ↔
    ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∃ τ, (∀ k, τ k ∈ Λ') ∧ Tendsto (‖τ ·‖) atTop atTop ∧
      ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ (fun _ ↦ y) F := by rfl
/-- Definition 2.5(ii): Bebutov `(φ, 𝔽_K, ℬ, Λ', ρ, P_K)`-uniform recurrence of type `1`. -/
def IsBebutovUniformlyRecurrentType1 (Λ Λ' : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X)) (ρ : Set (Y × Y))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∃ τ, (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
    ∀ K (hK : IsCompactInter Λ K), ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ (fun _ ↦ y) F
theorem isBebutovUniformlyRecurrentType1_iff :
    IsBebutovUniformlyRecurrentType1 Λ Λ' φ 𝔽 ℬ ρ P F ↔ ∀ B ∈ ℬ, ∃ τ, (∀ k, τ k ∈ Λ') ∧
      Tendsto (‖τ ·‖) atTop atTop ∧ ∀ K (hK : IsCompactInter Λ K),
        ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ (fun _ ↦ y) F := by rfl
theorem IsBebutovUniformlyRecurrentType1.isBebutovUniformlyRecurrent
    (h : IsBebutovUniformlyRecurrentType1 Λ Λ' φ 𝔽 ℬ ρ P F) :
    IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F :=
  fun B hB K hK ↦ let ⟨τ, hτ, hnorm, hK'⟩ := h B hB; ⟨τ, hτ, hnorm, hK' K hK⟩
/-- Repaired per-index witness variant of Definition 2.5(ii) (Proposition 2.6). -/
def IsBebutovUniformlyRecurrentPerK (Λ Λ' : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X)) (ρ : Set (Y × Y))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∃ τ, (∀ k, τ k ∈ Λ') ∧
    Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧ ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F
theorem isBebutovUniformlyRecurrentPerK_iff : IsBebutovUniformlyRecurrentPerK Λ Λ' φ 𝔽 ℬ ρ P F ↔
    ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∃ τ, (∀ k, τ k ∈ Λ') ∧
      Tendsto (‖τ ·‖) atTop atTop ∧ ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F := by rfl
/-- Repaired per-index witness variant of Definition 2.5(ii) of type `1`. -/
def IsBebutovUniformlyRecurrentType1PerK (Λ Λ' : Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ≥0 → ℝ≥0) (𝔽 : CompactWeightFamily Λ) (ℬ : Set (Set X)) (ρ : Set (Y × Y))
    (P : CompactMetricFamily Λ) (F : EuclideanSpace ℝ (Fin n) → X → Y) : Prop :=
  ∀ B ∈ ℬ, ∃ τ, (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
    ∀ K (hK : IsCompactInter Λ K), ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F
theorem isBebutovUniformlyRecurrentType1PerK_iff :
    IsBebutovUniformlyRecurrentType1PerK Λ Λ' φ 𝔽 ℬ ρ P F ↔ ∀ B ∈ ℬ, ∃ τ, (∀ k, τ k ∈ Λ') ∧
      Tendsto (‖τ ·‖) atTop atTop ∧ ∀ K (hK : IsCompactInter Λ K),
        ∃ y, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F := by rfl
private theorem exists_const_bebutovConvergesOn_of_functional (hρ : IsFunctionalRel ρ)
    {τ : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin n) → X → Y}
    (h : BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ y F) :
    ∃ y₀, BebutovConvergesOn Λ φ 𝔽 ρ P B K hK τ (fun _ ↦ y₀) F := by
  rcases h with ⟨hy, hmem, htend⟩
  have heq : ∀ k {x}, x ∈ B → weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ k) x) (y 0 · x) =
      weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ k) x) (y k · x) := fun k _ hx ↦ by
    ext t; simp [hρ (F t.1 _) _ _ (hy 0 t.1 t.2.2 _ hx) (hy k t.1 t.2.2 _ hx)]
  refine ⟨y 0, fun _ ↦ hy 0, fun k x hx ↦ (heq k hx).symm ▸ hmem k x hx, htend.congr fun k ↦ ?_⟩
  simp only [supPseudonormOn]; refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_; congr 1
  exact congrArg (fun g ↦ @dist _ (P K hK).instPseudoMetric.toDist g ⟨0, (P K hK).zero_mem⟩)
    (Subtype.ext (heq k hx).symm)
/-- Equivalence of `k`-independent and per-`k` Bebutov recurrence for functional `ρ`. -/
theorem isBebutovUniformlyRecurrent_iff_perK_of_isFunctionalRel (hρ : IsFunctionalRel ρ) :
    IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F ↔
      IsBebutovUniformlyRecurrentPerK Λ Λ' φ 𝔽 ℬ ρ P F :=
  ⟨fun h B hB K hK ↦ let ⟨τ, hτ, hn, y, hc⟩ := h B hB K hK; ⟨τ, hτ, hn, fun _ ↦ y, hc⟩,
   fun h B hB K hK ↦ let ⟨τ, hτ, hn, _, hc⟩ := h B hB K hK
     ⟨τ, hτ, hn, exists_const_bebutovConvergesOn_of_functional hρ hc⟩⟩
/-- Equivalence of `k`-independent and per-`k` type-`1` Bebutov recurrence for functional `ρ`. -/
theorem isBebutovUniformlyRecurrentType1_iff_perK_of_isFunctionalRel (hρ : IsFunctionalRel ρ) :
    IsBebutovUniformlyRecurrentType1 Λ Λ' φ 𝔽 ℬ ρ P F ↔
      IsBebutovUniformlyRecurrentType1PerK Λ Λ' φ 𝔽 ℬ ρ P F :=
  ⟨fun h B hB ↦ let ⟨τ, hτ, hn, hK⟩ := h B hB; ⟨τ, hτ, hn, fun K hcK ↦
     let ⟨y, hc⟩ := hK K hcK; ⟨fun _ ↦ y, hc⟩⟩,
   fun h B hB ↦ let ⟨τ, hτ, hn, hK⟩ := h B hB; ⟨τ, hτ, hn, fun K hcK ↦
     let ⟨_, hc⟩ := hK K hcK; exists_const_bebutovConvergesOn_of_functional hρ hc⟩⟩
end MetricalClasses
/-! ### 6. Subsections 2.1 & 2.2: `(N, c)`-Almost Periodicity and Multi-Dimensional Levitan AP -/
section ClassicalAndMultiDim
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] {F : EuclideanSpace ℝ (Fin n) → Y}
  {Λ' K A B : Set (EuclideanSpace ℝ (Fin n))} {c : ℂ}
private theorem continuous_weightedPhiDiff_smul [NormedSpace ℂ Y] (hF : Continuous F) (c : ℂ)
    (τ : EuclideanSpace ℝ (Fin n)) :
    Continuous (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ F (t + τ)) (c • F ·)) := by
  have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ F (t + τ)) (c • F ·) = fun t ↦ ‖F (t.1 + τ) - c • F t.1‖₊ := by ext; simp
  exact heq ▸ continuous_nnNorm.comp ((hF.comp (continuous_subtype_val.add continuous_const)).sub
    ((continuous_const (y := c)).smul (hF.comp continuous_subtype_val)))
/-- Subsection 2.1: Levitan `(N, Λ', c)`-almost periodicity of `F : ℝ^n → Y`. -/
def IsLevitanNCAlmostPeriodic [NormedSpace ℂ Y] (Λ' : Set (EuclideanSpace ℝ (Fin n))) (c : ℂ)
    (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∀ ε : ℝ, 0 < ε → ∀ K, IsCompact K → K.Nonempty →
    ∃ l : ℝ, 0 < l ∧ ∀ t₀ ∈ Λ', ∃ τ ∈ closedBall t₀ l ∩ Λ', ∀ t ∈ K, ‖F (t + τ) - c • F t‖ ≤ ε
theorem isLevitanNCAlmostPeriodic_iff [NormedSpace ℂ Y] :
    IsLevitanNCAlmostPeriodic Λ' c F ↔ Continuous F ∧ ∀ ε : ℝ, 0 < ε →
      ∀ K, IsCompact K → K.Nonempty → ∃ l : ℝ, 0 < l ∧
        ∀ t₀ ∈ Λ', ∃ τ ∈ closedBall t₀ l ∩ Λ', ∀ t ∈ K, ‖F (t + τ) - c • F t‖ ≤ ε := by rfl
/-- Bridge connecting `IsLevitanNCAlmostPeriodic` to Definition 2.5(i). -/
theorem isLevitanNCAlmostPeriodic_iff_levitanAlmostPeriodic [NormedSpace ℂ Y] (hF : Continuous F) :
    IsLevitanNCAlmostPeriodic Λ' c F ↔
      IsLevitanAlmostPeriodic univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit))
        (smulRel c) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ F t) := by
  refine ⟨?_, fun h ↦ ⟨hF, fun ε hε K hcK hneK ↦ ?_⟩⟩
  · rintro ⟨_, hAP⟩ B hB ε hε K hK; subst hB
    rcases hAP ε hε K hK.1 (isCompactInter_univ_iff.mp hK).2 with ⟨l, hl, hτ⟩
    refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩; rcases hτ t₀ ht₀ with ⟨τ, hτmem, hbound⟩
    have hmem : ∀ _x ∈ (univ : Set PUnit), weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ F (t + τ)) (c • F ·) ∈ (supContinuousPseudometric univ K).carrier :=
      fun _ _ ↦ ⟨continuous_weightedPhiDiff_smul hF c τ, ε,
        fun t ↦ by simpa [weightedPhiDiff] using hbound t.1 t.2.1⟩
    refine ⟨τ, hτmem, fun t _ ↦ c • F t, fun _ _ _ _ ↦ rfl, hmem,
      (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦
        (pseudonorm_supBoundedPseudometric_le_iff (hmem x hx) hε.le).mpr fun t ↦ ?_⟩
    simpa [weightedPhiDiff] using hbound t.1 t.2.1
  · rcases h univ rfl ε hε K (isCompactInter_univ_iff.mpr ⟨hcK, hneK⟩) with ⟨l, hl, hτ⟩
    refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩; rcases hτ t₀ ht₀ with ⟨τ, hτmem, y, hy, hmem, hsup⟩
    refine ⟨τ, hτmem, fun t ht ↦ ?_⟩
    have ht' := (pseudonorm_supBoundedPseudometric_le_iff (hmem PUnit.unit trivial) hε.le).mp
      ((supPseudonormOn_le_ofReal_iff hε.le).mp hsup PUnit.unit trivial) ⟨t, ht, trivial⟩
    have hy' : y t PUnit.unit = c • F t := hy t trivial PUnit.unit trivial
    simpa [weightedPhiDiff, hy'] using ht'
/-- Subsection 2.1: Uniform Poisson `(Λ', c)`-stability of `F : ℝ^n → Y`. -/
def IsUniformlyPoissonCStable [NormedSpace ℂ Y] (Λ' : Set (EuclideanSpace ℝ (Fin n))) (c : ℂ)
    (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∀ K, IsCompact K → K.Nonempty → ∃ τ : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - c • F t‖ ≤ ε
theorem isUniformlyPoissonCStable_iff [NormedSpace ℂ Y] :
    IsUniformlyPoissonCStable Λ' c F ↔ Continuous F ∧ ∀ K, IsCompact K → K.Nonempty →
      ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - c • F t‖ ≤ ε := by rfl
/-- Bridge connecting `IsUniformlyPoissonCStable` to Definition 2.5(ii). -/
theorem isUniformlyPoissonCStable_iff_bebutov [NormedSpace ℂ Y] (hF : Continuous F) :
    IsUniformlyPoissonCStable Λ' c F ↔
      IsBebutovUniformlyRecurrent univ Λ' id (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit))
        (smulRel c) (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ F t) := by
  refine ⟨?_, fun h ↦ ⟨hF, fun K hcK hneK ↦ ?_⟩⟩
  · rintro ⟨_, hPS⟩ B hB K hK; subst hB
    rcases hPS K hK.1 (isCompactInter_univ_iff.mp hK).2 with ⟨τ, hτ, hnorm, hconv⟩
    have _ : CompactSpace ↥(K ∩ univ) :=
      isCompact_iff_compactSpace.mp (hK.1.inter_right isClosed_univ)
    have hmem : ∀ k, ∀ _x ∈ (univ : Set PUnit),
        weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (fun t ↦ F (t + τ k))
          (c • F ·) ∈ (supContinuousPseudometric univ K).carrier := fun k _ _ ↦
      mem_supContinuousPseudometric_of_compact.mpr (continuous_weightedPhiDiff_smul hF c (τ k))
    refine ⟨τ, hτ, hnorm, fun t _ ↦ c • F t, fun _ _ _ _ _ ↦ rfl, hmem,
      tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩
    rcases hconv (ε / 2) (half_pos hε) with ⟨k₀, hk₀⟩; refine ⟨k₀, fun k hk x hx ↦ ?_⟩
    linarith [(pseudonorm_supBoundedPseudometric_le_iff (hmem k x hx) (half_pos hε).le).mpr
      fun t ↦ by simpa [weightedPhiDiff] using hk₀ k hk t.1 t.2.1]
  · rcases h univ rfl K (isCompactInter_univ_iff.mpr ⟨hcK, hneK⟩) with ⟨τ, hτ, hnorm, y, hy, hm, ht⟩
    refine ⟨τ, hτ, hnorm, fun ε hε ↦ ?_⟩
    rcases (tendsto_supPseudonormOn_zero_iff.mp ht) ε hε with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k hk t htK ↦ ?_⟩
    have hle := (pseudonorm_supBoundedPseudometric_le_iff (hm k PUnit.unit trivial) hε.le).mp
      (hk₀ k hk PUnit.unit trivial).le ⟨t, htK, trivial⟩
    have hy' : y t PUnit.unit = c • F t := hy 0 t trivial PUnit.unit trivial
    simpa [weightedPhiDiff, hy'] using hle
/-- Equivalence of `IsUniformlyPoissonCStable` with a single `K`-independent sequence. -/
theorem isUniformlyPoissonCStable_iff_exists_seq [NormedSpace ℂ Y] :
    IsUniformlyPoissonCStable Λ' c F ↔ Continuous F ∧ ∃ τ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧ ∀ K, IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - c • F t‖ ≤ ε := by
  refine ⟨fun ⟨hF, hPS⟩ ↦ ?_, fun ⟨hF, τ, hτ, hnorm, hconv⟩ ↦
    ⟨hF, fun K hcK _ ↦ ⟨τ, hτ, hnorm, hconv K hcK⟩⟩⟩
  have hex : ∀ m : ℕ, ∃ v ∈ Λ', (m : ℝ) ≤ ‖v‖ ∧
      ∀ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (m + 1),
        ‖F (t + v) - c • F t‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    rcases hPS _ (isCompact_closedBall 0 (m + 1)) ⟨0, mem_closedBall_self (by positivity)⟩
      with ⟨σ, hσ, hnorm, hconv⟩
    rcases eventually_atTop.mp (hnorm.eventually_ge_atTop (m : ℝ)) with ⟨k₁, hk₁⟩
    rcases hconv (1 / ((m : ℝ) + 1)) (by positivity) with ⟨k₂, hk₂⟩
    exact ⟨σ (max k₁ k₂), hσ _, hk₁ _ (le_max_left _ _), hk₂ _ (le_max_right _ _)⟩
  choose τ hτ hnorm hbound using hex
  refine ⟨hF, τ, hτ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun K hcK ε hε ↦ ?_⟩
  rcases hcK.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt R; obtain ⟨m₂, hm₂⟩ := exists_nat_gt (1 / ε)
  refine ⟨max m₁ m₂, fun k hk t ht ↦ ?_⟩
  refine (hbound k t (closedBall_subset_closedBall ?_ (hR ht))).trans ?_
  · linarith [show (m₁ : ℝ) ≤ k from Nat.cast_le.mpr ((le_max_left m₁ m₂).trans hk)]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    nlinarith [(div_lt_iff₀ hε).mp hm₂,
      show (m₂ : ℝ) ≤ k from Nat.cast_le.mpr ((le_max_right m₁ m₂).trans hk)]
/-- Classical uniform Poisson stability of `F : ℝ^n → Y` (`main.tex:92-93`). -/
def IsUniformlyPoissonStable (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (‖τ ·‖) atTop atTop ∧
    ∀ K, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - F t‖ ≤ ε
theorem isUniformlyPoissonStable_iff : IsUniformlyPoissonStable F ↔ Continuous F ∧
    ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (‖τ ·‖) atTop atTop ∧ ∀ K, IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t ∈ K, ‖F (t + τ k) - F t‖ ≤ ε := by rfl
theorem isUniformlyPoissonCStable_univ_one_iff [NormedSpace ℂ Y] :
    IsUniformlyPoissonCStable univ 1 F ↔ IsUniformlyPoissonStable F := by
  rw [isUniformlyPoissonCStable_iff_exists_seq, isUniformlyPoissonStable_iff]; simp
/-- Set `E(ε, N)` of `(ε, N)`-almost periods of `F : ℝ^n → Y` (`main.tex:102-106`). -/
def almostPeriodSet (F : EuclideanSpace ℝ (Fin n) → Y) (ε N : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {τ | ∀ t, ‖t‖ ≤ N → ‖F (t + τ) - F t‖ ≤ ε}
theorem almostPeriodSet_def (F : EuclideanSpace ℝ (Fin n) → Y) (ε N : ℝ) :
    almostPeriodSet F ε N = {τ | ∀ t, ‖t‖ ≤ N → ‖F (t + τ) - F t‖ ≤ ε} := by rfl
@[simp] theorem mem_almostPeriodSet_iff {ε N : ℝ} {τ : EuclideanSpace ℝ (Fin n)} :
    τ ∈ almostPeriodSet F ε N ↔ ∀ t, ‖t‖ ≤ N → ‖F (t + τ) - F t‖ ≤ ε := by rfl
theorem zero_mem_almostPeriodSet (F : EuclideanSpace ℝ (Fin n) → Y) {ε : ℝ} (hε : 0 ≤ ε) (N : ℝ) :
    0 ∈ almostPeriodSet F ε N := fun t _ ↦ by simpa using hε
theorem almostPeriodSet_mono (F : EuclideanSpace ℝ (Fin n) → Y) {ε₁ ε₂ N₁ N₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (hN : N₂ ≤ N₁) : almostPeriodSet F ε₁ N₁ ⊆ almostPeriodSet F ε₂ N₂ :=
  fun _ hτ t ht ↦ (hτ t (ht.trans hN)).trans hε
private theorem euclid_norm_le_sum (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ∑ j : Fin n, ‖x j‖ := by
  have hx : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by ext; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j, mul_one]

/-- A Cartesian product `∏_{j=1}^n E_j` of `1`D relatively dense sets is relatively dense
in `ℝ^n`. -/
theorem isRelativelyDenseEuclid_pi {E : Fin n → Set ℝ} (hE : ∀ j, IsRelativelyDense (E j)) :
    AlmostPeriodic.IsRelativelyDenseEuclid {τ : EuclideanSpace ℝ (Fin n) | ∀ j, τ j ∈ E j} := by
  choose ℓ hℓpos hℓ using hE
  refine AlmostPeriodic.isRelativelyDenseEuclid_iff.mpr ⟨(∑ j, ℓ j) + 1, by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hℓpos j).le], fun t₀ ↦ ?_⟩
  choose v hvE hvI using fun j ↦ hℓ j (t₀ j)
  refine ⟨WithLp.toLp 2 v, fun j ↦ hvE j, mem_closedBall.mpr ?_⟩; rw [dist_eq_norm]
  refine (euclid_norm_le_sum _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (by linarith))
  rcases mem_Icc.mp (hvI j) with ⟨h₁, h₂⟩
  change |v j - t₀.ofLp j| ≤ ℓ j; rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Levitan pre-almost periodicity of `F : ℝ^n → Y` (`main.tex:107-108`). -/
def IsLevitanPreAlmostPeriodic (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
    AlmostPeriodic.IsRelativelyDenseEuclid (almostPeriodSet F ε N)

theorem isLevitanPreAlmostPeriodic_iff : IsLevitanPreAlmostPeriodic F ↔ Continuous F ∧
    ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
      AlmostPeriodic.IsRelativelyDenseEuclid (almostPeriodSet F ε N) := by rfl

/-- Multi-dimensional Levitan `N`-almost periodicity (`main.tex:111-112`, following
Levitan–Zhikov condition (2), p. 54 and footnote: a coherent indexed system `E_{ε;N}` of
relatively dense sets of `(ε, N)`-almost periods satisfying `E_{η;N} ± E_{η;N} ⊆ E_{ε;N}`). -/
def IsLevitanNAlmostPeriodic (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  IsLevitanPreAlmostPeriodic F ∧
    ∃ E : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin n)),
      ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
        AlmostPeriodic.IsRelativelyDenseEuclid (E ε N) ∧ E ε N ⊆ almostPeriodSet F ε N ∧
          ∃ η : ℝ, 0 < η ∧ ∀ a ∈ E η N, ∀ b ∈ E η N, a + b ∈ E ε N ∧ a - b ∈ E ε N

theorem isLevitanNAlmostPeriodic_iff : IsLevitanNAlmostPeriodic F ↔
    IsLevitanPreAlmostPeriodic F ∧
      ∃ E : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin n)),
        ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
          AlmostPeriodic.IsRelativelyDenseEuclid (E ε N) ∧ E ε N ⊆ almostPeriodSet F ε N ∧
            ∃ η : ℝ, 0 < η ∧ ∀ a ∈ E η N, ∀ b ∈ E η N, a + b ∈ E ε N ∧ a - b ∈ E ε N := by rfl

/-- Single-step `2`-fold sum/difference property (`E_{η;N} ± E_{η;N} ⊆ E(ε, N)`) implied by
`IsLevitanNAlmostPeriodic`. -/
theorem IsLevitanNAlmostPeriodic.exists_relDense_add_sub_subset
    (hF : IsLevitanNAlmostPeriodic F) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ S ⊆ almostPeriodSet F η N,
      AlmostPeriodic.IsRelativelyDenseEuclid S ∧
        ∀ a ∈ S, ∀ b ∈ S, a + b ∈ almostPeriodSet F ε N ∧ a - b ∈ almostPeriodSet F ε N := by
  rcases hF.2 with ⟨E, hE⟩
  rcases hE N hN ε hε with ⟨_, hsubε, η, hη, hpm⟩
  rcases hE N hN η hη with ⟨hdη, hsubη, _⟩
  exact ⟨η, hη, E η N, hsubη, hdη,
    fun a ha b hb ↦ ⟨hsubε (hpm a ha b hb).1, hsubε (hpm a ha b hb).2⟩⟩

/-- Definition 2.13: strongly Levitan `N`-almost periodicity (`main.tex:555-560`) via a coherent
coordinate-product system `E_{ε;N} = ∏_{j=1}^n E^j_{ε;N}` satisfying `E_{η;N} ± E_{η;N} ⊆ E_{ε;N}`,
matching the Levitan–Zhikov indexed family required to iterate sumsets in Proposition 2.15. -/
def IsStronglyLevitanNAlmostPeriodic (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  IsLevitanPreAlmostPeriodic F ∧
    ∃ E : Fin n → ℝ → ℝ → Set ℝ,
      ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
        (∀ j, IsRelativelyDense (E j ε N)) ∧
          {τ | ∀ j, τ j ∈ E j ε N} ⊆ almostPeriodSet F ε N ∧
            ∃ η : ℝ, 0 < η ∧ ∀ j, ∀ a ∈ E j η N, ∀ b ∈ E j η N,
              a + b ∈ E j ε N ∧ a - b ∈ E j ε N

theorem isStronglyLevitanNAlmostPeriodic_iff : IsStronglyLevitanNAlmostPeriodic F ↔
    IsLevitanPreAlmostPeriodic F ∧
      ∃ E : Fin n → ℝ → ℝ → Set ℝ,
        ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
          (∀ j, IsRelativelyDense (E j ε N)) ∧
            {τ | ∀ j, τ j ∈ E j ε N} ⊆ almostPeriodSet F ε N ∧
              ∃ η : ℝ, 0 < η ∧ ∀ j, ∀ a ∈ E j η N, ∀ b ∈ E j η N,
                a + b ∈ E j ε N ∧ a - b ∈ E j ε N := by rfl

/-- Single-step `2`-fold coordinate-product sum/difference property (`E_{η;N} ± E_{η;N} ⊆ E(ε, N)`)
implied by `IsStronglyLevitanNAlmostPeriodic`. -/
theorem IsStronglyLevitanNAlmostPeriodic.exists_relDense_pi_add_sub_subset
    (hF : IsStronglyLevitanNAlmostPeriodic F) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ E : Fin n → Set ℝ,
      (∀ j, IsRelativelyDense (E j)) ∧
      {τ | ∀ j, τ j ∈ E j} ⊆ almostPeriodSet F η N ∧
      ∀ a ∈ {τ | ∀ j, τ j ∈ E j}, ∀ b ∈ {τ | ∀ j, τ j ∈ E j},
        a + b ∈ almostPeriodSet F ε N ∧ a - b ∈ almostPeriodSet F ε N := by
  rcases hF.2 with ⟨E, hE⟩
  rcases hE N hN ε hε with ⟨_, hsubε, η, hη, hpm⟩
  rcases hE N hN η hη with ⟨hdη, hsubη, _⟩
  exact ⟨η, hη, fun j ↦ E j η N, hdη, hsubη, fun a ha b hb ↦
    ⟨hsubε fun j ↦ (hpm j (a j) (ha j) (b j) (hb j)).1,
     hsubε fun j ↦ (hpm j (a j) (ha j) (b j) (hb j)).2⟩⟩

/-- Definition 2.14: Marchenko's Levitan `N`-almost periodicity of type `1`. -/
def IsLevitanNAlmostPeriodicType1 (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∃ freqs : Fin n → ℕ → ℝ, ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ j, ∀ l < k, ∃ m : ℤ, |freqs j l * τ j - 2 * Real.pi * (m : ℝ)| ≤ δ) →
      τ ∈ almostPeriodSet F ε N

theorem isLevitanNAlmostPeriodicType1_iff : IsLevitanNAlmostPeriodicType1 F ↔
    Continuous F ∧ ∃ freqs : Fin n → ℕ → ℝ, ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
        (∀ j, ∀ l < k, ∃ m : ℤ, |freqs j l * τ j - 2 * Real.pi * (m : ℝ)| ≤ δ) →
        τ ∈ almostPeriodSet F ε N := by rfl
end ClassicalAndMultiDim
end Papers.arxiv_2209_13576
