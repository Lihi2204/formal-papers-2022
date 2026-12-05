module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Core Definitions and Assumptions for Finite-Sum Minimax Optimization

Shared mathematical definitions, problem assumptions, optimality sets, and the AGDA Lyapunov
function for the formalization of `arXiv:2206.02953`.

## Main declarations

- **Monotone operators and variance**:
  `IsStronglyMonotone`, `avgOperator`, `gradVarianceAt`, `HasBoundedGradVariance`.
- **Minimax objectives and smoothness**:
  `gradOperator`, `IsComponentSmooth`, `avgObj`, `avgGradX`, `avgGradY`, `IsSCSC`.
- **Optimality sets, two-sided PL, and Lyapunov function**:
  `bestResponse`, `bestResponseMin`, `argmaxSet`, `argminBestResponse`, `IsMinimaxPoint`,
  `IsSaddlePoint`, `saddleSet`, `IsStationaryPoint`, `IsTwoSidedPL`, `lyapunov`.

## Source correspondence

From `arXiv:2206.02953` (`neurips_2022.tex`, Sections 2–4):

- , : `gradOperator`, `avgOperator`,
  `IsComponentSmooth`.
- : `IsSCSC`.
- : `IsStronglyMonotone`, `gradVarianceAt`.
- , : `IsTwoSidedPL`, `HasBoundedGradVariance`.
- : `bestResponse`, `bestResponseMin`, `lyapunov`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### Finite-Sum Operators, Strong Monotonicity, and Gradient Variance -/

section MonotoneOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `ν : E → E` on a real inner product space is `μ`-strongly monotone if
`μ > 0` and `⟪ν z₁ - ν z₂, z₁ - z₂⟫ ≥ μ * ‖z₁ - z₂‖ ^ 2` for all `z₁, z₂ : E`. -/
def IsStronglyMonotone (μ : ℝ) (ν : E → E) : Prop :=
  0 < μ ∧ ∀ z₁ z₂ : E, μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪ν z₁ - ν z₂, z₁ - z₂⟫

/-- Definitional equality for `IsStronglyMonotone`. -/
theorem isStronglyMonotone_def (μ : ℝ) (ν : E → E) :
    IsStronglyMonotone μ ν =
      (0 < μ ∧ ∀ z₁ z₂ : E, μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪ν z₁ - ν z₂, z₁ - z₂⟫) :=
  rfl

/-- Logical characterization of `IsStronglyMonotone`. -/
@[simp, grind =]
theorem isStronglyMonotone_iff {μ : ℝ} {ν : E → E} :
    IsStronglyMonotone μ ν ↔
      0 < μ ∧ ∀ z₁ z₂ : E, μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪ν z₁ - ν z₂, z₁ - z₂⟫ :=
  Iff.rfl

/-- Positivity of the strong monotonicity modulus. -/
theorem IsStronglyMonotone.pos {μ : ℝ} {ν : E → E} (h : IsStronglyMonotone μ ν) : 0 < μ :=
  h.1

/-- Strong monotonicity inequality at a pair of points. -/
theorem IsStronglyMonotone.bound {μ : ℝ} {ν : E → E} (h : IsStronglyMonotone μ ν) (z₁ z₂ : E) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪ν z₁ - ν z₂, z₁ - z₂⟫ :=
  h.2 z₁ z₂

/-- A `μ`-strongly monotone operator satisfies `μ * ‖z₁ - z₂‖ ≤ ‖ν z₁ - ν z₂‖`. -/
theorem IsStronglyMonotone.mul_norm_le {μ : ℝ} {ν : E → E} (h : IsStronglyMonotone μ ν)
    (z₁ z₂ : E) : μ * ‖z₁ - z₂‖ ≤ ‖ν z₁ - ν z₂‖ := by
  by_cases h0 : z₁ = z₂
  · subst h0
    simp
  · have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    have h1 := h.bound z₁ z₂
    have hcs : ⟪ν z₁ - ν z₂, z₁ - z₂⟫ ≤ ‖ν z₁ - ν z₂‖ * ‖z₁ - z₂‖ := real_inner_le_norm _ _
    have h2 : μ * ‖z₁ - z₂‖ * ‖z₁ - z₂‖ ≤ ‖ν z₁ - ν z₂‖ * ‖z₁ - z₂‖ := by
      nlinarith [sq ‖z₁ - z₂‖]
    exact le_of_mul_le_mul_right h2 hpos

/-- For a `μ`-strongly monotone operator with root `z*`, `μ * ‖z - z*‖ ≤ ‖ν z‖`. -/
theorem IsStronglyMonotone.mul_norm_sub_le_norm {μ : ℝ} {ν : E → E} (h : IsStronglyMonotone μ ν)
    {zStar : E} (hroot : ν zStar = 0) (z : E) : μ * ‖z - zStar‖ ≤ ‖ν z‖ := by
  simpa [hroot] using h.mul_norm_le z zStar

end MonotoneOperators

section OperatorAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-sum average operator `ν z = (1 / n) ∑ i, ω i z`. -/
noncomputable def avgOperator {n : ℕ} (ω : Fin n → E → E) (z : E) : E :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, ω i z

/-- Definitional equality for `avgOperator`. -/
theorem avgOperator_def {n : ℕ} (ω : Fin n → E → E) :
    avgOperator ω = fun z ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, ω i z :=
  rfl

/-- Evaluation formula for `avgOperator`. -/
@[simp, grind =]
theorem avgOperator_apply {n : ℕ} (ω : Fin n → E → E) (z : E) :
    avgOperator ω z = ((n : ℝ)⁻¹) • ∑ i : Fin n, ω i z :=
  rfl

/-- Sum of component operators equals `n` times `avgOperator` when `0 < n`. -/
theorem sum_eq_nsmul_avgOperator {n : ℕ} (hn : 0 < n) (ω : Fin n → E → E) (z : E) :
    ∑ i : Fin n, ω i z = (n : ℝ) • avgOperator ω z := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [avgOperator_apply, smul_smul, mul_inv_cancel₀ hne]

/-- Sum of component operators permuted by `τ : Equiv.Perm (Fin n)` equals `n • avgOperator ω z`. -/
theorem sum_perm_eq_nsmul_avgOperator {n : ℕ} (hn : 0 < n) (ω : Fin n → E → E)
    (τ : Equiv.Perm (Fin n)) (z : E) :
    ∑ i : Fin n, ω (τ i) z = (n : ℝ) • avgOperator ω z := by
  rw [Equiv.sum_comp τ (fun i ↦ ω i z), sum_eq_nsmul_avgOperator hn]

/-- If each component operator `ω i` is `l`-Lipschitz and `0 < n`, then `avgOperator ω` is
`l`-Lipschitz. -/
theorem lipschitzWith_avgOperator {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {ω : Fin n → E → E}
    (hω : ∀ i, LipschitzWith l (ω i)) : LipschitzWith l (avgOperator ω) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro z₁ z₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [avgOperator_apply, avgOperator_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hsum : ‖∑ i : Fin n, (ω i z₁ - ω i z₂)‖ ≤ ∑ _i : Fin n, (l : ℝ) * ‖z₁ - z₂‖ :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (lipschitzWith_iff_norm_sub_le.1 (hω i)) z₁ z₂)
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (ω i z₁ - ω i z₂)‖
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (l : ℝ) * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = (l : ℝ) * ‖z₁ - z₂‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- Bounded gradient variance: there exists `σ > 0` such that
`(1 / n) ∑ i, ‖ω i z - ν z‖ ^ 2 ≤ σ ^ 2` for all `z : E`. -/
def HasBoundedGradVariance {n : ℕ} (σ : ℝ) (ω : Fin n → E → E) : Prop :=
  0 < σ ∧ ∀ z : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ω i z - avgOperator ω z‖ ^ 2 ≤ σ ^ 2

/-- Definitional equality for `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_def {n : ℕ} (σ : ℝ) (ω : Fin n → E → E) :
    HasBoundedGradVariance σ ω =
      (0 < σ ∧ ∀ z : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ω i z - avgOperator ω z‖ ^ 2 ≤ σ ^ 2) :=
  rfl

/-- Logical characterization of `HasBoundedGradVariance`. -/
@[simp, grind =]
theorem hasBoundedGradVariance_iff {n : ℕ} {σ : ℝ} {ω : Fin n → E → E} :
    HasBoundedGradVariance σ ω ↔
      0 < σ ∧ ∀ z : E, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ω i z - avgOperator ω z‖ ^ 2 ≤ σ ^ 2 :=
  Iff.rfl

end OperatorAverages

section VarianceAt

variable {E : Type*} [NormedAddCommGroup E]

/-- Gradient variance at a point `z*`: `σ_*^2 = (1 / n) ∑ i, ‖ω i z*‖ ^ 2`. -/
noncomputable def gradVarianceAt {n : ℕ} (ω : Fin n → E → E) (zStar : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ω i zStar‖ ^ 2

/-- Definitional equality for `gradVarianceAt`. -/
theorem gradVarianceAt_def {n : ℕ} (ω : Fin n → E → E) (zStar : E) :
    gradVarianceAt ω zStar = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖ω i zStar‖ ^ 2 :=
  rfl

/-- `gradVarianceAt` is always nonnegative. -/
theorem gradVarianceAt_nonneg {n : ℕ} (ω : Fin n → E → E) (zStar : E) :
    0 ≤ gradVarianceAt ω zStar := by
  unfold gradVarianceAt
  positivity

end VarianceAt

/-! ### Minimax Objectives, Optimality Sets, and Lyapunov Function -/

section PureMinimaxDefs

variable {E₁ E₂ : Type*}

/-- Product-space gradient operator `ω (x, y) = (gx (x, y), -gy (x, y))` on
`WithLp 2 (E₁ × E₂)`. -/
def gradOperator [Neg E₂] (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂)
    (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (gx z, -gy z)

/-- Definitional equality for `gradOperator`. -/
theorem gradOperator_def [Neg E₂] (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂) :
    gradOperator gx gy = fun z ↦ WithLp.toLp 2 (gx z, -gy z) :=
  rfl

/-- Evaluation of `gradOperator`. -/
@[simp, grind =]
theorem gradOperator_apply [Neg E₂] (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    gradOperator gx gy z = WithLp.toLp 2 (gx z, -gy z) :=
  rfl

/-- Finite-sum scalar objective `F z = (1 / n) ∑ i, f i z`. -/
noncomputable def avgObj {n : ℕ} (f : Fin n → WithLp 2 (E₁ × E₂) → ℝ)
    (z : WithLp 2 (E₁ × E₂)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i z

/-- Definitional equality for `avgObj`. -/
theorem avgObj_def {n : ℕ} (f : Fin n → WithLp 2 (E₁ × E₂) → ℝ) :
    avgObj f = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z :=
  rfl

/-- Evaluation of `avgObj`. -/
@[simp, grind =]
theorem avgObj_apply {n : ℕ} (f : Fin n → WithLp 2 (E₁ × E₂) → ℝ) (z : WithLp 2 (E₁ × E₂)) :
    avgObj f z = (n : ℝ)⁻¹ * ∑ i : Fin n, f i z :=
  rfl

/-- Average partial `x`-gradient `(1 / n) ∑ i, gx i z`. -/
noncomputable def avgGradX [AddCommMonoid E₁] [Module ℝ E₁] {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (z : WithLp 2 (E₁ × E₂)) : E₁ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gx i z

/-- Evaluation of `avgGradX`. -/
@[simp, grind =]
theorem avgGradX_apply [AddCommMonoid E₁] [Module ℝ E₁] {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (z : WithLp 2 (E₁ × E₂)) :
    avgGradX gx z = (n : ℝ)⁻¹ • ∑ i : Fin n, gx i z :=
  rfl

/-- Average partial `y`-gradient `(1 / n) ∑ i, gy i z`. -/
noncomputable def avgGradY [AddCommMonoid E₂] [Module ℝ E₂] {n : ℕ}
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (z : WithLp 2 (E₁ × E₂)) : E₂ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gy i z

/-- Evaluation of `avgGradY`. -/
@[simp, grind =]
theorem avgGradY_apply [AddCommMonoid E₂] [Module ℝ E₂] {n : ℕ}
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (z : WithLp 2 (E₁ × E₂)) :
    avgGradY gy z = (n : ℝ)⁻¹ • ∑ i : Fin n, gy i z :=
  rfl

/-- Best response function `Φ x = sup_y F (x, y)`. -/
noncomputable def bestResponse (F : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) : ℝ :=
  sSup ((fun y : E₂ ↦ F (WithLp.toLp 2 (x, y))) '' Set.univ)

/-- Definitional equality for `bestResponse`. -/
theorem bestResponse_def (F : WithLp 2 (E₁ × E₂) → ℝ) :
    bestResponse F = fun x ↦ sSup ((fun y : E₂ ↦ F (WithLp.toLp 2 (x, y))) '' Set.univ) :=
  rfl

/-- Evaluation of `bestResponse`. -/
@[simp, grind =]
theorem bestResponse_apply (F : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) :
    bestResponse F x = sSup ((fun y : E₂ ↦ F (WithLp.toLp 2 (x, y))) '' Set.univ) :=
  rfl

/-- Global minimax value `Φ* = inf_x Φ x`. -/
noncomputable def bestResponseMin (F : WithLp 2 (E₁ × E₂) → ℝ) : ℝ :=
  sInf (bestResponse F '' Set.univ)

/-- Definitional equality for `bestResponseMin`. -/
theorem bestResponseMin_def (F : WithLp 2 (E₁ × E₂) → ℝ) :
    bestResponseMin F = sInf (bestResponse F '' Set.univ) :=
  rfl

/-- Set of inner maximizers `Y*(x) = argmax_y F (x, y)`. -/
def argmaxSet (F : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) : Set E₂ :=
  {y : E₂ | IsMaxOn (fun y' : E₂ ↦ F (WithLp.toLp 2 (x, y'))) Set.univ y}

/-- Membership characterization for `argmaxSet`. -/
@[simp, grind =]
theorem mem_argmaxSet_iff {F : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂} :
    y ∈ argmaxSet F x ↔ ∀ y' : E₂, F (WithLp.toLp 2 (x, y')) ≤ F (WithLp.toLp 2 (x, y)) := by
  constructor
  · intro hy y'
    exact hy (Set.mem_univ y')
  · intro h y' _
    exact h y'

/-- If `y ∈ argmaxSet F x`, then `bestResponse F x = F (x, y)`. -/
theorem bestResponse_eq_of_mem_argmaxSet {F : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hy : y ∈ argmaxSet F x) : bestResponse F x = F (WithLp.toLp 2 (x, y)) :=
  Optimization.sSup_image_eq_of_isMaxOn (Set.mem_univ y) hy

/-- Set of global minimizers of `Φ`: `X* = argmin_x Φ x`. -/
def argminBestResponse (F : WithLp 2 (E₁ × E₂) → ℝ) : Set E₁ :=
  {x : E₁ | IsMinOn (bestResponse F) Set.univ x}

/-- Membership characterization for `argminBestResponse`. -/
@[simp, grind =]
theorem mem_argminBestResponse_iff {F : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} :
    x ∈ argminBestResponse F ↔ ∀ x' : E₁, bestResponse F x ≤ bestResponse F x' := by
  constructor
  · intro hx x'
    exact hx (Set.mem_univ x')
  · intro h x' _
    exact h x'

/-- If `x ∈ argminBestResponse F`, then `bestResponseMin F = bestResponse F x`. -/
theorem bestResponseMin_eq_of_mem_argminBestResponse {F : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁}
    (hx : x ∈ argminBestResponse F) : bestResponseMin F = bestResponse F x := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨bestResponse F x, by rintro _ ⟨x', -, rfl⟩; exact hx (Set.mem_univ x')⟩
      ⟨x, Set.mem_univ x, rfl⟩
  · exact le_csInf ⟨bestResponse F x, x, Set.mem_univ x, rfl⟩
      (by rintro _ ⟨x', -, rfl⟩; exact hx (Set.mem_univ x'))

/-- Global minimax point: `x* ∈ argmin_x Φ x` and `y* ∈ argmax_y F (x*, y)`. -/
def IsMinimaxPoint (F : WithLp 2 (E₁ × E₂) → ℝ) (z : WithLp 2 (E₁ × E₂)) : Prop :=
  (WithLp.ofLp z).1 ∈ argminBestResponse F ∧ (WithLp.ofLp z).2 ∈ argmaxSet F (WithLp.ofLp z).1

/-- Logical characterization of `IsMinimaxPoint`. -/
@[simp, grind =]
theorem isMinimaxPoint_iff {F : WithLp 2 (E₁ × E₂) → ℝ} {z : WithLp 2 (E₁ × E₂)} :
    IsMinimaxPoint F z ↔
      (WithLp.ofLp z).1 ∈ argminBestResponse F ∧
        (WithLp.ofLp z).2 ∈ argmaxSet F (WithLp.ofLp z).1 :=
  Iff.rfl

/-- Saddle point of `F`: `F (x*, y) ≤ F (x*, y*) ≤ F (x, y*)` for all `x, y`. -/
def IsSaddlePoint (F : WithLp 2 (E₁ × E₂) → ℝ) (z : WithLp 2 (E₁ × E₂)) : Prop :=
  ∀ (x : E₁) (y : E₂),
    F (WithLp.toLp 2 ((WithLp.ofLp z).1, y)) ≤ F z ∧
      F z ≤ F (WithLp.toLp 2 (x, (WithLp.ofLp z).2))

/-- Logical characterization of `IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {F : WithLp 2 (E₁ × E₂) → ℝ} {z : WithLp 2 (E₁ × E₂)} :
    IsSaddlePoint F z ↔
      ∀ (x : E₁) (y : E₂),
        F (WithLp.toLp 2 ((WithLp.ofLp z).1, y)) ≤ F z ∧
          F z ≤ F (WithLp.toLp 2 (x, (WithLp.ofLp z).2)) :=
  Iff.rfl

/-- Set of all saddle points `Z*` of `F`. -/
def saddleSet (F : WithLp 2 (E₁ × E₂) → ℝ) : Set (WithLp 2 (E₁ × E₂)) :=
  {z | IsSaddlePoint F z}

/-- Membership characterization for `saddleSet`. -/
@[simp, grind =]
theorem mem_saddleSet_iff {F : WithLp 2 (E₁ × E₂) → ℝ} {z : WithLp 2 (E₁ × E₂)} :
    z ∈ saddleSet F ↔ IsSaddlePoint F z :=
  Iff.rfl

/-- Stationary point of `F` with partial gradients `(gx, gy)`: `gx z = 0` and `gy z = 0`. -/
def IsStationaryPoint [Zero E₁] [Zero E₂] (gx : WithLp 2 (E₁ × E₂) → E₁)
    (gy : WithLp 2 (E₁ × E₂) → E₂) (z : WithLp 2 (E₁ × E₂)) : Prop :=
  gx z = 0 ∧ gy z = 0

/-- Logical characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff [Zero E₁] [Zero E₂] {gx : WithLp 2 (E₁ × E₂) → E₁}
    {gy : WithLp 2 (E₁ × E₂) → E₂} {z : WithLp 2 (E₁ × E₂)} :
    IsStationaryPoint gx gy z ↔ gx z = 0 ∧ gy z = 0 :=
  Iff.rfl

/-- Lyapunov function `V_λ(x, y) = (Φ x - Φ*) + λ (Φ x - F (x, y))` used for AGDA-RR/AS. -/
noncomputable def lyapunov (F : WithLp 2 (E₁ × E₂) → ℝ) (lam : ℝ)
    (z : WithLp 2 (E₁ × E₂)) : ℝ :=
  (bestResponse F (WithLp.ofLp z).1 - bestResponseMin F) +
    lam * (bestResponse F (WithLp.ofLp z).1 - F z)

/-- Definitional equality for `lyapunov`. -/
theorem lyapunov_def (F : WithLp 2 (E₁ × E₂) → ℝ) (lam : ℝ) :
    lyapunov F lam = fun z ↦
      (bestResponse F (WithLp.ofLp z).1 - bestResponseMin F) +
        lam * (bestResponse F (WithLp.ofLp z).1 - F z) :=
  rfl

/-- Evaluation of `lyapunov`. -/
@[simp, grind =]
theorem lyapunov_apply (F : WithLp 2 (E₁ × E₂) → ℝ) (lam : ℝ) (z : WithLp 2 (E₁ × E₂)) :
    lyapunov F lam z =
      (bestResponse F (WithLp.ofLp z).1 - bestResponseMin F) +
        lam * (bestResponse F (WithLp.ofLp z).1 - F z) :=
  rfl

/-- For `0 ≤ lam`, when inner maximizers and a global minimax point exist,
`lyapunov F lam z ≥ 0`. -/
theorem lyapunov_nonneg {F : WithLp 2 (E₁ × E₂) → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hmax : ∀ x : E₁, (argmaxSet F x).Nonempty)
    (hmin : (argminBestResponse F).Nonempty) (z : WithLp 2 (E₁ × E₂)) :
    0 ≤ lyapunov F lam z := by
  obtain ⟨xStar, hxStar⟩ := hmin
  obtain ⟨yStar, hyStar⟩ := hmax (WithLp.ofLp z).1
  have h1 : bestResponseMin F ≤ bestResponse F (WithLp.ofLp z).1 := by
    rw [bestResponseMin_eq_of_mem_argminBestResponse hxStar]
    exact (mem_argminBestResponse_iff.1 hxStar) (WithLp.ofLp z).1
  have h2 : F z ≤ bestResponse F (WithLp.ofLp z).1 := by
    rw [bestResponse_eq_of_mem_argmaxSet hyStar]
    exact (mem_argmaxSet_iff.1 hyStar) (WithLp.ofLp z).2
  rw [lyapunov_apply]
  nlinarith

/-- For `lam > 0`, `lyapunov F lam z = 0` iff `z` is a global minimax point of `F`. -/
theorem lyapunov_eq_zero_iff_isMinimaxPoint {F : WithLp 2 (E₁ × E₂) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hmax : ∀ x : E₁, (argmaxSet F x).Nonempty)
    (hmin : (argminBestResponse F).Nonempty) (z : WithLp 2 (E₁ × E₂)) :
    lyapunov F lam z = 0 ↔ IsMinimaxPoint F z := by
  obtain ⟨xStar, hxStar⟩ := hmin
  obtain ⟨yStar, hyStar⟩ := hmax (WithLp.ofLp z).1
  have hminEq : bestResponseMin F = bestResponse F xStar :=
    bestResponseMin_eq_of_mem_argminBestResponse hxStar
  have h1 : 0 ≤ bestResponse F (WithLp.ofLp z).1 - bestResponseMin F := by
    rw [hminEq]
    linarith [(mem_argminBestResponse_iff.1 hxStar) (WithLp.ofLp z).1]
  have h2 : 0 ≤ bestResponse F (WithLp.ofLp z).1 - F z := by
    rw [bestResponse_eq_of_mem_argmaxSet hyStar]
    linarith [(mem_argmaxSet_iff.1 hyStar) (WithLp.ofLp z).2]
  constructor
  · intro hzero
    rw [lyapunov_apply] at hzero
    have ha : bestResponse F (WithLp.ofLp z).1 = bestResponseMin F := by nlinarith
    have hb : F z = bestResponse F (WithLp.ofLp z).1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_argminBestResponse_iff]
      intro x'
      rw [ha, hminEq]
      exact (mem_argminBestResponse_iff.1 hxStar) x'
    · rw [mem_argmaxSet_iff]
      intro y'
      have hle : F (WithLp.toLp 2 ((WithLp.ofLp z).1, y')) ≤ bestResponse F (WithLp.ofLp z).1 := by
        rw [bestResponse_eq_of_mem_argmaxSet hyStar]
        exact (mem_argmaxSet_iff.1 hyStar) y'
      have hz_eq : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z := rfl
      rw [hz_eq, hb]
      exact hle
  · rintro ⟨hxmin, hymax⟩
    have hz_eq : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z := rfl
    rw [lyapunov_apply, bestResponseMin_eq_of_mem_argminBestResponse hxmin,
      bestResponse_eq_of_mem_argmaxSet hymax, hz_eq]
    ring

end PureMinimaxDefs

/-! ### Smoothness, Strong Convexity–Concavity, and Two-Sided PL -/

section MinimaxAssumptions

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Two-sided Polyak–Łojasiewicz condition: `μ₁, μ₂ > 0`, inner extrema exist
for all `x` and `y`, and both `F (·, y)` and `-F (x, ·)` satisfy the PL inequality. -/
def IsTwoSidedPL (μ₁ μ₂ : ℝ) (F : WithLp 2 (E₁ × E₂) → ℝ)
    (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂) : Prop :=
  0 < μ₁ ∧ 0 < μ₂ ∧
    (∀ x : E₁, (argmaxSet F x).Nonempty) ∧
    (∀ y : E₂, {x : E₁ | IsMinOn (fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y))) Set.univ x}.Nonempty) ∧
    (∀ (x : E₁) (y : E₂),
      2 * μ₁ * (F (WithLp.toLp 2 (x, y)) -
          sInf ((fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y))) '' Set.univ)) ≤
        ‖gx (WithLp.toLp 2 (x, y))‖ ^ 2) ∧
    (∀ (x : E₁) (y : E₂),
      2 * μ₂ * (bestResponse F x - F (WithLp.toLp 2 (x, y))) ≤
        ‖gy (WithLp.toLp 2 (x, y))‖ ^ 2)

/-- Definitional equality for `IsTwoSidedPL`. -/
theorem isTwoSidedPL_def (μ₁ μ₂ : ℝ) (F : WithLp 2 (E₁ × E₂) → ℝ)
    (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂) :
    IsTwoSidedPL μ₁ μ₂ F gx gy =
      (0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ x : E₁, (argmaxSet F x).Nonempty) ∧
        (∀ y : E₂,
          {x : E₁ | IsMinOn (fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y))) Set.univ x}.Nonempty) ∧
        (∀ (x : E₁) (y : E₂),
          2 * μ₁ * (F (WithLp.toLp 2 (x, y)) -
              sInf ((fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y))) '' Set.univ)) ≤
            ‖gx (WithLp.toLp 2 (x, y))‖ ^ 2) ∧
        (∀ (x : E₁) (y : E₂),
          2 * μ₂ * (bestResponse F x - F (WithLp.toLp 2 (x, y))) ≤
            ‖gy (WithLp.toLp 2 (x, y))‖ ^ 2)) :=
  rfl

/-- Negating the second component preserves Euclidean norm on `WithLp 2 (E₁ × E₂)`, so the
difference norm of `gradOperator` equals the difference norm of the full gradient
`z ↦ WithLp.toLp 2 (gx z, gy z)`. -/
theorem norm_gradOperator_sub_eq (gx : WithLp 2 (E₁ × E₂) → E₁) (gy : WithLp 2 (E₁ × E₂) → E₂)
    (z₁ z₂ : WithLp 2 (E₁ × E₂)) :
    ‖gradOperator gx gy z₁ - gradOperator gx gy z₂‖ =
      ‖WithLp.toLp 2 (gx z₁, gy z₁) - WithLp.toLp 2 (gx z₂, gy z₂)‖ := by
  have hsq : ‖gradOperator gx gy z₁ - gradOperator gx gy z₂‖ ^ 2 =
      ‖WithLp.toLp 2 (gx z₁, gy z₁) - WithLp.toLp 2 (gx z₂, gy z₂)‖ ^ 2 := by
    simp only [gradOperator_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd]
    have hneg : ‖-gy z₁ - -gy z₂‖ = ‖gy z₁ - gy z₂‖ := by
      rw [← norm_neg]
      congr 1
      abel
    rw [hneg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end MinimaxAssumptions

section MinimaxInnerProduct

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Component smoothness: each component `f i` is `l`-smooth with
partial gradients `(gx i, gy i)` on `WithLp 2 (E₁ × E₂)`. -/
def IsComponentSmooth {n : ℕ} (l : ℝ) (f : Fin n → WithLp 2 (E₁ × E₂) → ℝ)
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) : Prop :=
  ∀ i : Fin n, TauCeti.HasLipschitzGrad l (f i) (fun z ↦ WithLp.toLp 2 (gx i z, gy i z))

/-- Definitional equality for `IsComponentSmooth`. -/
theorem isComponentSmooth_def {n : ℕ} (l : ℝ) (f : Fin n → WithLp 2 (E₁ × E₂) → ℝ)
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) :
    IsComponentSmooth l f gx gy =
      (∀ i : Fin n, TauCeti.HasLipschitzGrad l (f i) (fun z ↦ WithLp.toLp 2 (gx i z, gy i z))) :=
  rfl

/-- Logical characterization of `IsComponentSmooth`. -/
@[simp, grind =]
theorem isComponentSmooth_iff {n : ℕ} {l : ℝ} {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂} :
    IsComponentSmooth l f gx gy ↔
      ∀ i : Fin n, TauCeti.HasLipschitzGrad l (f i) (fun z ↦ WithLp.toLp 2 (gx i z, gy i z)) :=
  Iff.rfl

/-- Component smoothness implies each gradient operator `gradOperator (gx i) (gy i)` is
`l`-Lipschitz. -/
theorem IsComponentSmooth.lipschitzWith_gradOperator {n : ℕ} {l : ℝ≥0}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (h : IsComponentSmooth (l : ℝ) f gx gy) (i : Fin n) :
    LipschitzWith l (gradOperator (gx i) (gy i)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro z₁ z₂
  rw [norm_gradOperator_sub_eq]
  exact (h i).lipschitz z₁ z₂

/-- The finite-sum average of `l`-smooth components is `l`-smooth with average partial gradients. -/
theorem IsComponentSmooth.hasLipschitzGrad_avgObj {n : ℕ} (hn : 0 < n) {l : ℝ}
    {f : Fin n → WithLp 2 (E₁ × E₂) → ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (h : IsComponentSmooth l f gx gy) :
    TauCeti.HasLipschitzGrad l (avgObj f)
      (fun z ↦ WithLp.toLp 2 (avgGradX gx z, avgGradY gy z)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : 0 ≤ l := (h ⟨0, hn⟩).nonneg
  refine ⟨h0, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, f i w)
        (∑ i : Fin n, innerSL ℝ (WithLp.toLp 2 (gx i z, gy i z))) z :=
      HasFDerivAt.fun_sum fun i _ ↦ (h i).hasFDerivAt z
    have hsmul : HasFDerivAt (avgObj f)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (WithLp.toLp 2 (gx i z, gy i z))) z :=
      hsum.const_mul (n : ℝ)⁻¹
    have hder : innerSL ℝ (WithLp.toLp 2 (avgGradX gx z, avgGradY gy z)) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (WithLp.toLp 2 (gx i z, gy i z)) := by
      ext v
      simp [WithLp.prod_inner_apply, real_inner_smul_left, sum_inner, Finset.sum_add_distrib,
        mul_add]
    rwa [hder]
  · have heq : WithLp.toLp 2 (avgGradX gx z₁, avgGradY gy z₁) -
        WithLp.toLp 2 (avgGradX gx z₂, avgGradY gy z₂) =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (WithLp.toLp 2 (gx i z₁, gy i z₁) - WithLp.toLp 2 (gx i z₂, gy i z₂)) := by
      apply (WithLp.equiv 2 (E₁ × E₂)).injective
      ext <;> simp [avgGradX_apply, avgGradY_apply, smul_sub, Finset.sum_sub_distrib,
        Prod.fst_sum, Prod.snd_sum]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n,
        (WithLp.toLp 2 (gx i z₁, gy i z₁) - WithLp.toLp 2 (gx i z₂, gy i z₂))‖ ≤
        ∑ _i : Fin n, l * ‖z₁ - z₂‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (h i).lipschitz z₁ z₂)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n,
            (WithLp.toLp 2 (gx i z₁, gy i z₁) - WithLp.toLp 2 (gx i z₂, gy i z₂))‖
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, l * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = l * ‖z₁ - z₂‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

/-- Average gradient operator equals `gradOperator (avgGradX gx) (avgGradY gy)`. -/
theorem avgOperator_gradOperator_eq {n : ℕ}
    (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    avgOperator (fun i ↦ gradOperator (gx i) (gy i)) z =
      gradOperator (avgGradX gx) (avgGradY gy) z := by
  apply (WithLp.equiv 2 (E₁ × E₂)).injective
  ext <;> simp [avgOperator_apply, gradOperator_apply, avgGradX_apply, avgGradY_apply,
    Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]

/-- Bounded gradient variance on the joint gradient operator implies the `x`-coordinate gradient
variance bound `(1 / n) ∑ i, ‖gx i z - avgGradX gx z‖ ^ 2 ≤ σ ^ 2`. -/
theorem HasBoundedGradVariance.bound_x {n : ℕ} {σ : ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (z : WithLp 2 (E₁ × E₂)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z - avgGradX gx z‖ ^ 2 ≤ σ ^ 2 := by
  have h := hbgv.2 z
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gx i z - avgGradX gx z‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradOperator (gx i) (gy i) z -
            avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [avgOperator_gradOperator_eq, gradOperator_apply, gradOperator_apply,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_fst]
        linarith [sq_nonneg ‖(WithLp.toLp 2 (gx i z, -gy i z) -
          WithLp.toLp 2 (avgGradX gx z, -avgGradY gy z)).snd‖]
    _ ≤ σ ^ 2 := h

/-- Bounded gradient variance on the joint gradient operator implies the `y`-coordinate gradient
variance bound `(1 / n) ∑ i, ‖gy i z - avgGradY gy z‖ ^ 2 ≤ σ ^ 2`. -/
theorem HasBoundedGradVariance.bound_y {n : ℕ} {σ : ℝ}
    {gx : Fin n → WithLp 2 (E₁ × E₂) → E₁} {gy : Fin n → WithLp 2 (E₁ × E₂) → E₂}
    (hbgv : HasBoundedGradVariance σ (fun i ↦ gradOperator (gx i) (gy i)))
    (z : WithLp 2 (E₁ × E₂)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i z - avgGradY gy z‖ ^ 2 ≤ σ ^ 2 := by
  have h := hbgv.2 z
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gy i z - avgGradY gy z‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradOperator (gx i) (gy i) z -
            avgOperator (fun j ↦ gradOperator (gx j) (gy j)) z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [avgOperator_gradOperator_eq, gradOperator_apply, gradOperator_apply,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd]
        have hneg : ‖-gy i z - -avgGradY gy z‖ = ‖gy i z - avgGradY gy z‖ := by
          rw [← norm_neg]
          congr 1
          abel
        rw [hneg]
        linarith [sq_nonneg ‖(WithLp.toLp 2 (gx i z, -gy i z) -
          WithLp.toLp 2 (avgGradX gx z, -avgGradY gy z)).fst‖]
    _ ≤ σ ^ 2 := h

/-- Strong convexity–strong concavity: `μ > 0`, `F (·, y)` is `μ`-strongly
convex for every `y`, and `F (x, ·)` is `μ`-strongly concave for every `x`. -/
def IsSCSC (μ : ℝ) (F : WithLp 2 (E₁ × E₂) → ℝ) : Prop :=
  0 < μ ∧
    (∀ y : E₂, StrongConvexOn Set.univ μ (fun x : E₁ ↦ F (WithLp.toLp 2 (x, y)))) ∧
    (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y : E₂ ↦ F (WithLp.toLp 2 (x, y))))

/-- Definitional equality for `IsSCSC`. -/
theorem isSCSC_def (μ : ℝ) (F : WithLp 2 (E₁ × E₂) → ℝ) :
    IsSCSC μ F =
      (0 < μ ∧
        (∀ y : E₂, StrongConvexOn Set.univ μ (fun x : E₁ ↦ F (WithLp.toLp 2 (x, y)))) ∧
        (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y : E₂ ↦ F (WithLp.toLp 2 (x, y))))) :=
  rfl

/-- Logical characterization of `IsSCSC`. -/
@[simp, grind =]
theorem isSCSC_iff {μ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ} :
    IsSCSC μ F ↔
      0 < μ ∧
        (∀ y : E₂, StrongConvexOn Set.univ μ (fun x : E₁ ↦ F (WithLp.toLp 2 (x, y)))) ∧
        (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y : E₂ ↦ F (WithLp.toLp 2 (x, y)))) :=
  Iff.rfl

end MinimaxInnerProduct

end Papers.arxiv_2206_02953
