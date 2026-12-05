module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Flores-Bazán, Y. García, A. Pérez, "On a
   class of robust nonconvex quadratic optimization problems", arXiv:2210.02369 (v1),
   https://arxiv.org/abs/2210.02369. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02369.QuadraticImageConvexity
public import Papers.arxiv_2210_02369.RobustAlternative

/-!
# One-Sided Robust Nonconvex Quadratic Optimality

This module formalizes Section 4.1 (`\label{secc:uni}`, lines 570--657) of F. Flores-Bazán,
Y. García, and A. Pérez, *On a class of robust nonconvex quadratic optimization problems*
(`arXiv:2210.02369v1`), revisiting the one-sided ($\alpha = -\infty$) robust nonconvex quadratic
optimization problem under standard Lean axioms:

1. **One-sided robust problem formulation and Lagrangian**:
   one-sided robust feasibility (`IsOneSidedFeasible`, `oneSidedFeasibleSet`), global robust
   optimality (`IsOneSidedOptimal`), strict one-sided Slater regularity (`HasOneSidedSlater`), and
   the one-sided Fritz John / Lagrangian functional `oneSidedLagrangian`.
2. **One-sided epigraphical quadratic image sets and Section 4 matrices**:
   the three-dimensional worst-case epigraph `omegaWBeta` ($\Omega_W^\beta$) and five-dimensional
   corner quadratic epigraph `omegaMuBeta` ($\Omega_\mu^\beta$), the convexity implication
   `convex_omegaWBeta_of_convex_omegaMuBeta`, the four homogenized corner matrices
   `cornerH1`--`cornerH4` ($H_1, H_2, H_3, H_4$) with coordinate-permuted epigraph equivalence
   `convex_omegaMuBeta_iff_convex_cornerHEpigraph` and proportional positive-definite convexity
   criteria (`convex_omegaMuBeta_of_posDef_smul`, `convex_omegaWBeta_of_posDef_smul`), and the
   Jeyakumar--Li pencil matrices `jeyakumarW1` ($W_1$) and `jeyakumarW2` ($W_2$).
3. **Homogeneous infeasibility, one-sided robust S-lemma, and global optimality**:
   infeasibility of the strict homogenized system
   (`not_exists_homogOneSidedStrict_of_forall_feasible_nonneg`),
   the one-sided robust theorem of the alternative (`oneSided_robust_alternative_iff_not`,
   `oneSided_robust_alternative`), the one-sided robust S-lemma (`oneSided_robust_s_lemma`),
   standalone KKT sufficiency (`isOneSidedOptimal_of_kkt`), and the necessary and sufficient
   global optimality characterization (`oneSided_robust_optimality_iff`). The strict interval
   assumptions $\mu_1 < \mu_2$ and $\delta_1 < \delta_2$ stated on line 582 of the source paper
   are generalized here to $\mu_1 \le \mu_2$ and $\delta_1 \le \delta_2$ throughout the alternative,
   S-lemma, and optimality theorems, while `jeyakumarW1` and `jeyakumarW2` retain $\mu_1 < \mu_2$
   where division by $\mu_2 - \mu_1$ occurs.

## Main declarations

- `Papers.arxiv_2210_02369.IsOneSidedFeasible`,
  `Papers.arxiv_2210_02369.oneSidedFeasibleSet`,
  `Papers.arxiv_2210_02369.IsOneSidedOptimal`,
  `Papers.arxiv_2210_02369.HasOneSidedSlater`,
  `Papers.arxiv_2210_02369.oneSidedLagrangian`: one-sided robust problem predicates and
  Lagrangian functional.
- `Papers.arxiv_2210_02369.omegaWBetaMap`, `Papers.arxiv_2210_02369.omegaWBeta`,
  `Papers.arxiv_2210_02369.omegaMuBetaMap`, `Papers.arxiv_2210_02369.omegaMuBeta`,
  `Papers.arxiv_2210_02369.convex_omegaWBeta_of_convex_omegaMuBeta`: epigraphical sets
  $\Omega_W^\beta$ and $\Omega_\mu^\beta$ and convexity transfer.
- `Papers.arxiv_2210_02369.cornerH1`, `Papers.arxiv_2210_02369.cornerH2`,
  `Papers.arxiv_2210_02369.cornerH3`, `Papers.arxiv_2210_02369.cornerH4`,
  `Papers.arxiv_2210_02369.cornerHMap`, `Papers.arxiv_2210_02369.cornerHEpigraph`,
  `Papers.arxiv_2210_02369.convex_omegaMuBeta_iff_convex_cornerHEpigraph`,
  `Papers.arxiv_2210_02369.convex_omegaMuBeta_of_posDef_smul`,
  `Papers.arxiv_2210_02369.convex_omegaWBeta_of_posDef_smul`: corner homogenized matrices
  $H_1, \dots, H_4$ and proportional positive-definite convexity criteria.
- `Papers.arxiv_2210_02369.jeyakumarW1`, `Papers.arxiv_2210_02369.jeyakumarW2`:
  Jeyakumar--Li homogenized pencil matrices $W_1$ and $W_2$.
- `Papers.arxiv_2210_02369.not_exists_homogOneSidedStrict_of_forall_feasible_nonneg`,
  `Papers.arxiv_2210_02369.oneSided_robust_alternative_iff_not`,
  `Papers.arxiv_2210_02369.oneSided_robust_alternative`,
  `Papers.arxiv_2210_02369.oneSided_robust_s_lemma`,
  `Papers.arxiv_2210_02369.isOneSidedOptimal_of_kkt`,
  `Papers.arxiv_2210_02369.oneSided_robust_optimality_iff`: homogeneous infeasibility,
  one-sided robust S-lemma, and global optimality characterization.

## Source correspondence

- Section 1, Problem `(1.2)` (`\label{prob:01}`, lines 127--130) and Section 4.1, Problem `(4.1)`
  (`\label{uni0}`, lines 575--582) and Slater condition (lines 604--607): `IsOneSidedFeasible`,
  `oneSidedFeasibleSet`, `isOneSidedFeasible_iff_uncertaintySet`, `IsOneSidedOptimal`,
  `HasOneSidedSlater`, `oneSidedLagrangian`.
- Section 4.1, sets $\Omega_W^\beta$ and $\Omega_\mu^\beta$ and cited Corollary 1 of `[fbp2022]`
  (lines 586--601): `omegaWBetaMap`, `omegaWBeta`, `omegaMuBetaMap`, `omegaMuBeta`,
  `convex_omegaWBeta_of_convex_omegaMuBeta`.
- Section 4.1, Theorem 6 (`\label{minimocorregido}`, lines 603--615): `oneSided_robust_s_lemma`,
  `isOneSidedOptimal_of_kkt`, `oneSided_robust_optimality_iff`.
- Section 4.1, matrices $H_1, \dots, H_4$, homogenized system `(4.4)`, and
  Jeyakumar--Li matrices $W_1, W_2$ (lines 617--657): `cornerH1`, `cornerH2`, `cornerH3`,
  `cornerH4`, `convex_omegaMuBeta_iff_convex_cornerHEpigraph`,
  `not_exists_homogOneSidedStrict_of_forall_feasible_nonneg`, `jeyakumarW1`, `jeyakumarW2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2210_02369

/-! ### One-Sided Robust Quadratic Problem Definitions -/

section OneSidedProblem

variable {n : ℕ}

/-- One-sided robust feasibility of `x : Fin n → ℝ`: for all `μ ∈ [μ₁, μ₂]` and `δ ∈ [δ₁, δ₂]`,
`paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β`. -/
def IsOneSidedFeasible (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β

/-- Definitional expansion of `IsOneSidedFeasible`. -/
lemma isOneSidedFeasible_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) :
    IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x =
      (∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β) := by
  rfl

/-- Unfolding equivalence for `IsOneSidedFeasible`. -/
@[simp, grind =]
lemma isOneSidedFeasible_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {β μ₁ μ₂ δ₁ δ₂ : ℝ} {x : Fin n → ℝ} :
    IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x ↔
      ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x ≤ β := by
  rfl

/-- Equivalence between parameter-wise one-sided feasibility and uniform satisfaction of
`quadConstraint p.1 p.2 x ≤ β` over `uncertaintySet`. -/
theorem isOneSidedFeasible_iff_uncertaintySet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (β μ₁ μ₂ δ₁ δ₂ : ℝ) (x : Fin n → ℝ) :
    IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x ↔
      ∀ p ∈ uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂, quadConstraint p.1 p.2 x ≤ β := by
  constructor
  · rintro h ⟨B, b⟩ hp
    rcases mem_uncertaintySet_iff.mp hp with ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩
    rw [← paramConstraint_eq_quadConstraint]
    exact h μ hμ δ hδ
  · intro h μ hμ δ hδ
    rw [paramConstraint_eq_quadConstraint]
    exact h (B₁ + μ • B₂, b₁ + δ • b₂) (mem_uncertaintySet_iff.mpr ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩)

/-- Any two-sided robust feasible vector is also one-sided feasible with respect to the upper
bound `β`. -/
theorem IsRobustFeasible.isOneSidedFeasible {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {b₁ b₂ : Fin n → ℝ} {α β μ₁ μ₂ δ₁ δ₂ : ℝ} {x : Fin n → ℝ}
    (hx : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x) :
    IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x := fun μ hμ δ hδ ↦
  (isRobustFeasible_iff.mp hx μ hμ δ hδ).2

/-- The set of one-sided robust feasible vectors `x : Fin n → ℝ`. -/
def oneSidedFeasibleSet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin n → ℝ) :=
  {x | IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x}

/-- Definitional expansion of `oneSidedFeasibleSet`. -/
lemma oneSidedFeasibleSet_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    oneSidedFeasibleSet B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ =
      {x | IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x} := by
  rfl

/-- Membership characterization for `oneSidedFeasibleSet`. -/
@[simp, grind =]
lemma mem_oneSidedFeasibleSet_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {β μ₁ μ₂ δ₁ δ₂ : ℝ} {x : Fin n → ℝ} :
    x ∈ oneSidedFeasibleSet B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ ↔
      IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x := by
  rfl

/-- Global robust optimality of `x_bar : Fin n → ℝ` for minimizing `quadObj A a` over all
one-sided robust feasible vectors. -/
def IsOneSidedOptimal (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) (x_bar : Fin n → ℝ) : Prop :=
  IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ∧
    ∀ x : Fin n → ℝ, IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x →
      quadObj A a x_bar ≤ quadObj A a x

/-- Definitional expansion of `IsOneSidedOptimal`. -/
lemma isOneSidedOptimal_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) (x_bar : Fin n → ℝ) :
    IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar =
      (IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ∧
        ∀ x : Fin n → ℝ, IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x →
          quadObj A a x_bar ≤ quadObj A a x) := by
  rfl

/-- Unfolding equivalence for `IsOneSidedOptimal`. -/
@[simp, grind =]
lemma isOneSidedOptimal_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {β μ₁ μ₂ δ₁ δ₂ : ℝ} {x_bar : Fin n → ℝ} :
    IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ∧
        ∀ x : Fin n → ℝ, IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x →
          quadObj A a x_bar ≤ quadObj A a x := by
  rfl

/-- Strict one-sided Slater regularity: there exists `x₀ : Fin n → ℝ` satisfying
`paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β` for all `μ ∈ [μ₁, μ₂]` and `δ ∈ [δ₁, δ₂]`. -/
def HasOneSidedSlater (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) : Prop :=
  ∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
    paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β

/-- Definitional expansion of `HasOneSidedSlater`. -/
lemma hasOneSidedSlater_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ =
      (∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β) := by
  rfl

/-- Unfolding equivalence for `HasOneSidedSlater`. -/
@[simp, grind =]
lemma hasOneSidedSlater_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : Fin n → ℝ}
    {β μ₁ μ₂ δ₁ δ₂ : ℝ} :
    HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ x₀ : Fin n → ℝ, ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
        paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ < β := by
  rfl

/-- Reformulation of `HasOneSidedSlater` over `uncertaintySet`. -/
theorem hasOneSidedSlater_iff_uncertaintySet (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ x₀ : Fin n → ℝ, ∀ p ∈ uncertaintySet B₁ B₂ b₁ b₂ μ₁ μ₂ δ₁ δ₂,
        quadConstraint p.1 p.2 x₀ < β := by
  refine exists_congr fun x₀ ↦ ⟨fun h ⟨B, b⟩ hp ↦ ?_, fun h μ hμ δ hδ ↦ ?_⟩
  · rcases mem_uncertaintySet_iff.mp hp with ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩
    rw [← paramConstraint_eq_quadConstraint]
    exact h μ hμ δ hδ
  · rw [paramConstraint_eq_quadConstraint]
    exact h (B₁ + μ • B₂, b₁ + δ • b₂) (mem_uncertaintySet_iff.mpr ⟨⟨μ, hμ, rfl⟩, ⟨δ, hδ, rfl⟩⟩)

/-- Two-sided Slater regularity implies one-sided Slater regularity for the upper bound `β`. -/
theorem HasTwoSidedSlater.hasOneSidedSlater {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {b₁ b₂ : Fin n → ℝ} {α β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hS : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂) :
    HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ := by
  rcases hasTwoSidedSlater_iff.mp hS with ⟨x₀, hx₀⟩
  exact ⟨x₀, fun μ hμ δ hδ ↦ (hx₀ μ hμ δ hδ).2⟩

/-- One-sided Slater regularity yields a one-sided robust feasible point. -/
theorem HasOneSidedSlater.exists_isOneSidedFeasible {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {b₁ b₂ : Fin n → ℝ} {β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hS : HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂) :
    ∃ x₀ : Fin n → ℝ, IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x₀ := by
  rcases hS with ⟨x₀, hx₀⟩
  exact ⟨x₀, fun μ hμ δ hδ ↦ (hx₀ μ hμ δ hδ).le⟩

/-- The Fritz John / Lagrangian quadratic function for the one-sided robust optimization problem:
`lam₀ * (quadObj A a x + γ) + lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x - β)`. -/
def oneSidedLagrangian (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β lam₀ lam μ δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  lam₀ * (quadObj A a x + γ) + lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x - β)

/-- Definitional expansion of `oneSidedLagrangian`. -/
lemma oneSidedLagrangian_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β lam₀ lam μ δ : ℝ) :
    oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ =
      fun x ↦ lam₀ * (quadObj A a x + γ) + lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x - β) := by
  rfl

/-- Pointwise evaluation formula for `oneSidedLagrangian`. -/
@[simp, grind =]
lemma oneSidedLagrangian_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β lam₀ lam μ δ : ℝ) (x : Fin n → ℝ) :
    oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x =
      lam₀ * (quadObj A a x + γ) + lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x - β) := by
  rfl

/-- Scalar homogeneity of `oneSidedLagrangian` in the multipliers `(lam₀, lam)`. -/
lemma mul_oneSidedLagrangian (c : ℝ) (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β lam₀ lam μ δ : ℝ) (x : Fin n → ℝ) :
    c * oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x =
      oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β (c * lam₀) (c * lam) μ δ x := by
  simp only [oneSidedLagrangian_apply]
  ring

/-- Canonical quadratic-linear-constant decomposition of `oneSidedLagrangian`. -/
theorem oneSidedLagrangian_eq_quad (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β lam₀ lam μ δ : ℝ) (x : Fin n → ℝ) :
    oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (lam₀ • A + lam • (B₁ + μ • B₂)) *ᵥ x) +
        (lam₀ • a + lam • (b₁ + δ • b₂)) ⬝ᵥ x + (lam₀ * γ - lam * β) := by
  simp only [oneSidedLagrangian_apply, quadObj_apply, paramConstraint_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Canonical quadratic-linear-constant decomposition of `oneSidedLagrangian` at normalized
objective multiplier `lam₀ = 1`. -/
theorem oneSidedLagrangian_one_eq_quad (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (a b₁ b₂ : Fin n → ℝ) (γ β lam μ δ : ℝ) (x : Fin n → ℝ) :
    oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β 1 lam μ δ x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (A + lam • (B₁ + μ • B₂)) *ᵥ x) +
        (a + lam • (b₁ + δ • b₂)) ⬝ᵥ x + (γ - lam * β) := by
  rw [oneSidedLagrangian_eq_quad, one_smul, one_smul, one_mul]

end OneSidedProblem

/-! ### One-Sided Epigraphical Image Sets and Section 4 Homogenized Matrices -/

section OneSidedImageSets

variable {n : ℕ}

/-- The three-component homogenized mapping sending `y : Fin n ⊕ Unit → ℝ` to the objective value
`(1 / 2) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y)` and the two interval worst-case upper-bound values at
`δ₁` and `δ₂`. -/
def omegaWBetaMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y]

/-- Definitional expansion of `omegaWBetaMap`. -/
lemma omegaWBetaMap_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ = fun y ↦
      ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y] := by
  rfl

/-- Pointwise evaluation formula for `omegaWBetaMap`. -/
@[simp, grind =]
lemma omegaWBetaMap_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y =
      ![(1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y),
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y,
        intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y] := by
  rfl

/-- The three-dimensional one-sided epigraphical image set
`Set.range (omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 3` ($\Omega_W^\beta$). -/
def omegaWBeta (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin 3 → ℝ) :=
  Set.range (omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 3

/-- Definitional expansion of `omegaWBeta`. -/
lemma omegaWBeta_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      Set.range (omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 3 := by
  rfl

/-- Membership characterization for `omegaWBeta`. -/
@[simp, grind =]
lemma mem_omegaWBeta_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} {z : Fin 3 → ℝ} :
    z ∈ omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ y : Fin n ⊕ Unit → ℝ,
        ∀ i : Fin 3, omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y i < z i :=
  mem_range_add_posOrthant_iff _ z

/-- The five-component homogenized quadratic mapping evaluating the objective and all four corner
upper-bound constraint matrices at `(μ₁, δ₁)`, `(μ₁, δ₂)`, `(μ₂, δ₁)`, and `(μ₂, δ₂)`. -/
def omegaMuBetaMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin 5 → ℝ :=
  ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y]

/-- Definitional expansion of `omegaMuBetaMap`. -/
lemma omegaMuBetaMap_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ = fun y ↦
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y] := by
  rfl

/-- Pointwise evaluation formula for `omegaMuBetaMap`. -/
@[simp, grind =]
lemma omegaMuBetaMap_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y =
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y] := by
  rfl

/-- The five-dimensional one-sided corner quadratic epigraph
`Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5` ($\Omega_\mu^\beta$). -/
def omegaMuBeta (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin 5 → ℝ) :=
  Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5

/-- Definitional expansion of `omegaMuBeta`. -/
lemma omegaMuBeta_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5 := by
  rfl

/-- Membership characterization for `omegaMuBeta`. -/
@[simp, grind =]
lemma mem_omegaMuBeta_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} {w : Fin 5 → ℝ} :
    w ∈ omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ y : Fin n ⊕ Unit → ℝ,
        ∀ j : Fin 5, omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y j < w j :=
  mem_range_add_posOrthant_iff _ w

private def omegaBetaLiftLinear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun z := (2 : ℝ) • ![z 0, z 1, z 2, z 1, z 2]
  map_add' z₁ z₂ := by ext j; fin_cases j <;> simp [mul_add]
  map_smul' r z := by ext j; fin_cases j <;> simp [mul_left_comm]

/-- **Convexity transfer from `omegaMuBeta` to `omegaWBeta`**: when `μ₁ ≤ μ₂`, convexity of the
five-dimensional corner quadratic epigraph `omegaMuBeta` implies convexity of the three-dimensional
worst-case epigraph `omegaWBeta`. -/
theorem convex_omegaWBeta_of_convex_omegaMuBeta {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hconv : Convex ℝ (omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) :
    Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) := by
  have hpre : omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      omegaBetaLiftLinear ⁻¹' omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ := by
    ext z
    rw [mem_preimage, mem_omegaWBeta_iff, mem_omegaMuBeta_iff]
    refine exists_congr fun y ↦ ⟨fun hi j ↦ ?_, fun hj i ↦ ?_⟩
    · have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
      change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < z 0 at h0
      change intervalQuadMax _ _ μ₁ μ₂ y < z 1 at h1
      change intervalQuadMax _ _ μ₁ μ₂ y < z 2 at h2
      rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
        max_lt_iff] at h1 h2
      fin_cases j
      · change y ⬝ᵥ homogObjMatrix A a γ *ᵥ y < 2 * z 0; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y < 2 * z 1; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y < 2 * z 2; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y < 2 * z 1; linarith
      · change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y < 2 * z 2; linarith
    · have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4
      change y ⬝ᵥ homogObjMatrix A a γ *ᵥ y < 2 * z 0 at j0
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y < 2 * z 1 at j1
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y < 2 * z 2 at j2
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y < 2 * z 1 at j3
      change y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y < 2 * z 2 at j4
      fin_cases i
      · change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < z 0; linarith
      · change intervalQuadMax _ _ μ₁ μ₂ y < z 1
        rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]
        exact ⟨by linarith, by linarith⟩
      · change intervalQuadMax _ _ μ₁ μ₂ y < z 2
        rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
          max_lt_iff]
        exact ⟨by linarith, by linarith⟩
  rw [hpre]
  exact hconv.linear_preimage omegaBetaLiftLinear

/-- The first homogenized corner constraint matrix
$H_1 = H_{1, 1_\beta} = \begin{pmatrix} B_1 + \mu_1 B_2 & b_1 + \delta_1 b_2 \\
(b_1 + \delta_1 b_2)^\top & -2\beta \end{pmatrix}$. -/
def cornerH1 (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ δ₁ β : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β

/-- Definitional expansion of `cornerH1`. -/
lemma cornerH1_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ δ₁ β : ℝ) :
    cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β = homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β := by
  rfl

/-- Representation of `cornerH1` as a single `Matrix.homogQuadMatrix`. -/
theorem cornerH1_eq_homogQuadMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₁ δ₁ β : ℝ) :
    cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β =
      Matrix.homogQuadMatrix (B₁ + μ₁ • B₂) (b₁ + δ₁ • b₂) (-2 * β) := by
  rw [cornerH1_def, homogCornerMatrix_eq_homogQuadMatrix]

/-- Symmetry of `cornerH1` when `B₁` and `B₂` are symmetric. -/
theorem isSymm_cornerH1 {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (μ₁ δ₁ β : ℝ) : (cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β).IsSymm :=
  isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₁ β

/-- The second homogenized corner constraint matrix
$H_2 = H_{2, 2_\beta} = \begin{pmatrix} B_1 + \mu_2 B_2 & b_1 + \delta_2 b_2 \\
(b_1 + \delta_2 b_2)^\top & -2\beta \end{pmatrix}$. -/
def cornerH2 (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₂ δ₂ β : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β

/-- Definitional expansion of `cornerH2`. -/
lemma cornerH2_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₂ δ₂ β : ℝ) :
    cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β = homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β := by
  rfl

/-- Representation of `cornerH2` as a single `Matrix.homogQuadMatrix`. -/
theorem cornerH2_eq_homogQuadMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₂ δ₂ β : ℝ) :
    cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β =
      Matrix.homogQuadMatrix (B₁ + μ₂ • B₂) (b₁ + δ₂ • b₂) (-2 * β) := by
  rw [cornerH2_def, homogCornerMatrix_eq_homogQuadMatrix]

/-- Symmetry of `cornerH2` when `B₁` and `B₂` are symmetric. -/
theorem isSymm_cornerH2 {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (μ₂ δ₂ β : ℝ) : (cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β).IsSymm :=
  isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₂ β

/-- The third homogenized corner constraint matrix
$H_3 = H_{1, 2_\beta} = \begin{pmatrix} B_1 + \mu_1 B_2 & b_1 + \delta_2 b_2 \\
(b_1 + \delta_2 b_2)^\top & -2\beta \end{pmatrix}$. -/
def cornerH3 (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ δ₂ β : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β

/-- Definitional expansion of `cornerH3`. -/
lemma cornerH3_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ δ₂ β : ℝ) :
    cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β = homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β := by
  rfl

/-- Representation of `cornerH3` as a single `Matrix.homogQuadMatrix`. -/
theorem cornerH3_eq_homogQuadMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₁ δ₂ β : ℝ) :
    cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β =
      Matrix.homogQuadMatrix (B₁ + μ₁ • B₂) (b₁ + δ₂ • b₂) (-2 * β) := by
  rw [cornerH3_def, homogCornerMatrix_eq_homogQuadMatrix]

/-- Symmetry of `cornerH3` when `B₁` and `B₂` are symmetric. -/
theorem isSymm_cornerH3 {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (μ₁ δ₂ β : ℝ) : (cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β).IsSymm :=
  isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₂ β

/-- The fourth homogenized corner constraint matrix
$H_4 = H_{2, 1_\beta} = \begin{pmatrix} B_1 + \mu_2 B_2 & b_1 + \delta_1 b_2 \\
(b_1 + \delta_1 b_2)^\top & -2\beta \end{pmatrix}$. -/
def cornerH4 (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₂ δ₁ β : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β

/-- Definitional expansion of `cornerH4`. -/
lemma cornerH4_def (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₂ δ₁ β : ℝ) :
    cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β = homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β := by
  rfl

/-- Representation of `cornerH4` as a single `Matrix.homogQuadMatrix`. -/
theorem cornerH4_eq_homogQuadMatrix (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₂ δ₁ β : ℝ) :
    cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β =
      Matrix.homogQuadMatrix (B₁ + μ₂ • B₂) (b₁ + δ₁ • b₂) (-2 * β) := by
  rw [cornerH4_def, homogCornerMatrix_eq_homogQuadMatrix]

/-- Symmetry of `cornerH4` when `B₁` and `B₂` are symmetric. -/
theorem isSymm_cornerH4 {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (μ₂ δ₁ β : ℝ) : (cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β).IsSymm :=
  isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₁ β

/-- The five-component homogenized mapping `(y ⬝ᵥ H₀ *ᵥ y, y ⬝ᵥ H₁ *ᵥ y, y ⬝ᵥ H₂ *ᵥ y,
y ⬝ᵥ H₃ *ᵥ y, y ⬝ᵥ H₄ *ᵥ y)` ordered by `(H₀, H₁, H₂, H₃, H₄)`. -/
def cornerHMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin 5 → ℝ :=
  ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
    y ⬝ᵥ cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
    y ⬝ᵥ cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
    y ⬝ᵥ cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
    y ⬝ᵥ cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y]

/-- Definitional expansion of `cornerHMap`. -/
lemma cornerHMap_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ = fun y ↦
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
        y ⬝ᵥ cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y] := by
  rfl

/-- Pointwise evaluation formula for `cornerHMap`. -/
@[simp, grind =]
lemma cornerHMap_apply (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y =
      ![y ⬝ᵥ homogObjMatrix A a γ *ᵥ y,
        y ⬝ᵥ cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β *ᵥ y,
        y ⬝ᵥ cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β *ᵥ y,
        y ⬝ᵥ cornerH3 B₁ B₂ b₁ b₂ μ₁ δ₂ β *ᵥ y,
        y ⬝ᵥ cornerH4 B₁ B₂ b₁ b₂ μ₂ δ₁ β *ᵥ y] := by
  rfl

/-- The five-dimensional epigraphical set
`Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5` ordered by
`(H₀, H₁, H₂, H₃, H₄)`. -/
def cornerHEpigraph (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) : Set (Fin 5 → ℝ) :=
  Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5

/-- Definitional expansion of `cornerHEpigraph`. -/
lemma cornerHEpigraph_def (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ)
    (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    cornerHEpigraph A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) + posOrthant 5 := by
  rfl

/-- Membership characterization for `cornerHEpigraph`. -/
@[simp, grind =]
lemma mem_cornerHEpigraph_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} {w : Fin 5 → ℝ} :
    w ∈ cornerHEpigraph A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ y : Fin n ⊕ Unit → ℝ,
        ∀ j : Fin 5, cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y j < w j :=
  mem_range_add_posOrthant_iff _ w

private def muBetaToCornerHLinear : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun z := ![z 0, z 1, z 4, z 2, z 3]
  map_add' _ _ := by ext j; fin_cases j <;> simp
  map_smul' _ _ := by ext j; fin_cases j <;> simp

private def cornerHToMuBetaLinear : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun w := ![w 0, w 1, w 3, w 4, w 2]
  map_add' _ _ := by ext j; fin_cases j <;> simp
  map_smul' _ _ := by ext j; fin_cases j <;> simp

/-- Equivalence of range convexity between `omegaMuBetaMap` and `cornerHMap` under coordinate
permutation of the last three components. -/
theorem convex_range_omegaMuBetaMap_iff_convex_range_cornerHMap
    (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ) (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    Convex ℝ (Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) ↔
      Convex ℝ (Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) := by
  have h1 : Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) =
      muBetaToCornerHLinear ⁻¹' Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) := by
    ext z
    simp only [mem_range, mem_preimage]
    refine exists_congr fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hy]
      ext j; fin_cases j <;>
        simp [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply,
          cornerH1_def, cornerH2_def, cornerH3_def, cornerH4_def]
    · ext j; fin_cases j
      · exact (congrFun hy 0).trans rfl
      · exact (congrFun hy 1).trans rfl
      · exact (congrFun hy 3).trans rfl
      · exact (congrFun hy 4).trans rfl
      · exact (congrFun hy 2).trans rfl
  have h2 : Set.range (cornerHMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) =
      cornerHToMuBetaLinear ⁻¹' Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) := by
    ext w
    simp only [mem_range, mem_preimage]
    refine exists_congr fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hy]
      ext j; fin_cases j <;>
        simp [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply,
          cornerH1_def, cornerH2_def, cornerH3_def, cornerH4_def]
    · ext j; fin_cases j
      · exact (congrFun hy 0).trans rfl
      · exact (congrFun hy 1).trans rfl
      · exact (congrFun hy 4).trans rfl
      · exact (congrFun hy 2).trans rfl
      · exact (congrFun hy 3).trans rfl
  exact ⟨fun h ↦ h2 ▸ h.linear_preimage cornerHToMuBetaLinear,
    fun h ↦ h1 ▸ h.linear_preimage muBetaToCornerHLinear⟩

/-- Equivalence of epigraph convexity between `omegaMuBeta` and `cornerHEpigraph` (permuting the
three corner components `(H_{1,2_β}, H_{2,1_β}, H_{2,2_β})` to `(H_2, H_3, H_4)`). -/
theorem convex_omegaMuBeta_iff_convex_cornerHEpigraph
    (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (a b₁ b₂ : Fin n → ℝ) (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    Convex ℝ (omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) ↔
      Convex ℝ (cornerHEpigraph A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) := by
  have h1 : omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      muBetaToCornerHLinear ⁻¹' cornerHEpigraph A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ := by
    ext z
    rw [mem_preimage, mem_omegaMuBeta_iff, mem_cornerHEpigraph_iff]
    refine exists_congr fun y ↦ ⟨fun hj k ↦ ?_, fun hk j ↦ ?_⟩
    · have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4
      fin_cases k
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply] using j0
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH1_def]
          using j1
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH2_def]
          using j4
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH3_def]
          using j2
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH4_def]
          using j3
    · have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
      fin_cases j
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply] using k0
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH1_def]
          using k1
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH3_def]
          using k3
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH4_def]
          using k4
      · simpa [muBetaToCornerHLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH2_def]
          using k2
  have h2 : cornerHEpigraph A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      cornerHToMuBetaLinear ⁻¹' omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ := by
    ext w
    rw [mem_preimage, mem_cornerHEpigraph_iff, mem_omegaMuBeta_iff]
    refine exists_congr fun y ↦ ⟨fun hk j ↦ ?_, fun hj k ↦ ?_⟩
    · have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
      fin_cases j
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply] using k0
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH1_def]
          using k1
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH3_def]
          using k3
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH4_def]
          using k4
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH2_def]
          using k2
    · have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4
      fin_cases k
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply] using j0
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH1_def]
          using j1
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH2_def]
          using j4
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH3_def]
          using j2
      · simpa [cornerHToMuBetaLinear, cornerHMap_apply, omegaMuBetaMap_apply, cornerH4_def]
          using j3
  exact ⟨fun h ↦ h2 ▸ h.linear_preimage cornerHToMuBetaLinear,
    fun h ↦ h1 ▸ h.linear_preimage muBetaToCornerHLinear⟩

/-- Identification of `omegaMuBetaMap` with `liftedQuadMap` for `m = 4`. -/
theorem omegaMuBetaMap_eq_liftedQuadMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (a b₁ b₂ : Fin n → ℝ) (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ =
      liftedQuadMap
        ![A, B₁ + μ₁ • B₂, B₁ + μ₁ • B₂, B₁ + μ₂ • B₂, B₁ + μ₂ • B₂]
        ![a, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂]
        ![γ, -β, -β, -β, -β] := by
  have hneg : 2 * (-β) = -2 * β := by ring
  ext y j
  fin_cases j <;>
    simp [omegaMuBetaMap_apply, liftedQuadMap_apply, liftedQuadComp_apply, blockMatrix_def,
      homogObjMatrix_def, homogCornerMatrix_eq_homogQuadMatrix, hneg]

/-- When `5 ≤ n`, `A` is positive definite, and `B₁ = τ₁ • A`, `B₂ = τ₂ • A`, the five-dimensional
homogeneous range `Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)` is convex. -/
theorem convex_range_omegaMuBetaMap_of_posDef_smul {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 5 ≤ n) (hA : A.PosDef) {τ₁ τ₂ : ℝ} (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A)
    (a b₁ b₂ : Fin n → ℝ) (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    Convex ℝ (Set.range (omegaMuBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) := by
  rw [omegaMuBetaMap_eq_liftedQuadMap]
  refine convex_range_liftedQuadMap_of_posDef_smul (m := 4) hn _ _ _
    ![τ₁ + μ₁ * τ₂, τ₁ + μ₁ * τ₂, τ₁ + μ₂ * τ₂, τ₁ + μ₂ * τ₂] hA (fun i ↦ ?_)
  fin_cases i <;>
    simp [hB₁, hB₂, add_smul, mul_smul]

/-- When `5 ≤ n`, `A` is positive definite, and `B₁ = τ₁ • A`, `B₂ = τ₂ • A`, the five-dimensional
corner quadratic epigraph `omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂` is convex. -/
theorem convex_omegaMuBeta_of_posDef_smul {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 5 ≤ n) (hA : A.PosDef) {τ₁ τ₂ : ℝ} (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A)
    (a b₁ b₂ : Fin n → ℝ) (γ β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    Convex ℝ (omegaMuBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) := by
  rw [omegaMuBeta_def, omegaMuBetaMap_eq_liftedQuadMap, posOrthant_def]
  refine convex_range_liftedQuadMap_add_posOrthant_of_posDef_smul (m := 4) hn _ _ _
    ![τ₁ + μ₁ * τ₂, τ₁ + μ₁ * τ₂, τ₁ + μ₂ * τ₂, τ₁ + μ₂ * τ₂] hA (fun i ↦ ?_)
  fin_cases i <;>
    simp [hB₁, hB₂, add_smul, mul_smul]

/-- When `5 ≤ n`, `μ₁ ≤ μ₂`, `A` is positive definite, and `B₁ = τ₁ • A`, `B₂ = τ₂ • A`, the
three-dimensional one-sided worst-case epigraph `omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂` is
convex. -/
theorem convex_omegaWBeta_of_posDef_smul {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hn : 5 ≤ n) (hA : A.PosDef) {τ₁ τ₂ : ℝ} (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A)
    (a b₁ b₂ : Fin n → ℝ) (γ β : ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ₁ δ₂ : ℝ) :
    Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) :=
  convex_omegaWBeta_of_convex_omegaMuBeta hμ
    (convex_omegaMuBeta_of_posDef_smul hn hA hB₁ hB₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)

/-- The Jeyakumar--Li nominal homogenized block matrix
$W_1 = \begin{pmatrix} B_1 & b_1 + \frac{\delta_1 \mu_2 - \delta_2 \mu_1}{\mu_2 - \mu_1} b_2 \\
(b_1 + \frac{\delta_1 \mu_2 - \delta_2 \mu_1}{\mu_2 - \mu_1} b_2)^\top & -2\beta \end{pmatrix}$. -/
def jeyakumarW1 (B₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ β : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix B₁ (b₁ + ((δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁)) • b₂) (-2 * β)

/-- Definitional expansion of `jeyakumarW1`. -/
lemma jeyakumarW1_def (B₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ β : ℝ) :
    jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β =
      Matrix.homogQuadMatrix B₁ (b₁ + ((δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁)) • b₂) (-2 * β) := by
  rfl

/-- Symmetry of `jeyakumarW1` when `B₁` is symmetric. -/
theorem isSymm_jeyakumarW1 {B₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁.IsSymm)
    (b₁ b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ β : ℝ) :
    (jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β).IsSymm :=
  hB₁.homogQuadMatrix _ _

/-- The Jeyakumar--Li perturbation homogenized block matrix
$W_2 = \begin{pmatrix} B_2 & \frac{\delta_2 - \delta_1}{\mu_2 - \mu_1} b_2 \\
\frac{\delta_2 - \delta_1}{\mu_2 - \mu_1} b_2^\top & 0 \end{pmatrix}$. -/
def jeyakumarW2 (B₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix B₂ (((δ₂ - δ₁) / (μ₂ - μ₁)) • b₂) 0

/-- Definitional expansion of `jeyakumarW2`. -/
lemma jeyakumarW2_def (B₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ : ℝ) :
    jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂ =
      Matrix.homogQuadMatrix B₂ (((δ₂ - δ₁) / (μ₂ - μ₁)) • b₂) 0 := by
  rfl

/-- Symmetry of `jeyakumarW2` when `B₂` is symmetric. -/
theorem isSymm_jeyakumarW2 {B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₂ : B₂.IsSymm)
    (b₂ : Fin n → ℝ) (μ₁ μ₂ δ₁ δ₂ : ℝ) :
    (jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂).IsSymm :=
  hB₂.homogQuadMatrix _ _

/-- Explicit block-matrix representation of the Jeyakumar--Li affine pencil
`jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β + μ • jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂`. -/
theorem jeyakumarW1_add_smul_jeyakumarW2 (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    (μ₁ μ₂ δ₁ δ₂ β μ : ℝ) :
    jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β + μ • jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂ =
      Matrix.homogQuadMatrix (B₁ + μ • B₂)
        (b₁ + (((δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁) + μ * ((δ₂ - δ₁) / (μ₂ - μ₁))) • b₂))
        (-2 * β) := by
  rw [jeyakumarW1_def, jeyakumarW2_def, ← Matrix.homogQuadMatrix_smul,
    ← Matrix.homogQuadMatrix_add]
  simp [smul_smul, add_smul, add_assoc]

/-- When `μ₁ < μ₂`, evaluating the Jeyakumar--Li pencil `W₁ + μ W₂` at `μ = μ₁` recovers
`cornerH1`. -/
theorem jeyakumarW1_add_smul_jeyakumarW2_left (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (δ₁ δ₂ β : ℝ) :
    jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β + μ₁ • jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂ =
      cornerH1 B₁ B₂ b₁ b₂ μ₁ δ₁ β := by
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  have hscalar : (δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁) + μ₁ * ((δ₂ - δ₁) / (μ₂ - μ₁)) = δ₁ := by
    field_simp [hne]; ring
  rw [jeyakumarW1_add_smul_jeyakumarW2, hscalar, cornerH1_eq_homogQuadMatrix]

/-- When `μ₁ < μ₂`, evaluating the Jeyakumar--Li pencil `W₁ + μ W₂` at `μ = μ₂` recovers
`cornerH2`. -/
theorem jeyakumarW1_add_smul_jeyakumarW2_right (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (δ₁ δ₂ β : ℝ) :
    jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β + μ₂ • jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂ =
      cornerH2 B₁ B₂ b₁ b₂ μ₂ δ₂ β := by
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  have hscalar : (δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁) + μ₂ * ((δ₂ - δ₁) / (μ₂ - μ₁)) = δ₂ := by
    field_simp [hne]; ring
  rw [jeyakumarW1_add_smul_jeyakumarW2, hscalar, cornerH2_eq_homogQuadMatrix]

/-- Quadratic evaluation of the Jeyakumar--Li pencil `W₁ + μ W₂` at `x ⊕ᵥ fun _ ↦ t` when
`μ₁ < μ₂`. -/
theorem half_sumElim_dotProduct_jeyakumarPencil_mulVec (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (δ₁ δ₂ β μ : ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) *
        ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ
          (jeyakumarW1 B₁ b₁ b₂ μ₁ μ₂ δ₁ δ₂ β + μ • jeyakumarW2 B₂ b₂ μ₁ μ₂ δ₁ δ₂) *ᵥ
          (x ⊕ᵥ fun _ : Unit ↦ t)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) +
        t * ((b₁ + (((δ₁ * (μ₂ - μ) + δ₂ * (μ - μ₁)) / (μ₂ - μ₁)) • b₂)) ⬝ᵥ x) -
        β * t ^ 2 := by
  have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ.ne'
  have hscalar :
      (δ₁ * μ₂ - δ₂ * μ₁) / (μ₂ - μ₁) + μ * ((δ₂ - δ₁) / (μ₂ - μ₁)) =
        (δ₁ * (μ₂ - μ) + δ₂ * (μ - μ₁)) / (μ₂ - μ₁) := by
    field_simp [hne]; ring
  rw [jeyakumarW1_add_smul_jeyakumarW2, hscalar, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]
  ring

end OneSidedImageSets

/-! ### Homogeneous Infeasibility, One-Sided S-Lemma, and Global Optimality -/

section OneSidedOptimality

variable {n : ℕ}

private lemma neg_quad_ray_lt_zero {p q c r : ℝ} (hr1 : 1 ≤ r)
    (hrp : |q| + |c| + 1 ≤ p * r) : -p * r ^ 2 + q * r + c < 0 := by
  have hq : q ≤ |q| := le_abs_self q
  have hc : c ≤ |c| := le_abs_self c
  have h1 : -p * r + q ≤ -(|c| + 1) := by linarith
  have h2 : r * (-p * r + q) ≤ r * (-(|c| + 1)) := by nlinarith
  have h3 : r * (-(|c| + 1)) ≤ -(|c| + 1) := by nlinarith [abs_nonneg c]
  nlinarith

private lemma abs_le_add_abs_of_mem_Icc {δ₁ δ₂ δ : ℝ} (hδ : δ ∈ Set.Icc δ₁ δ₂) :
    |δ| ≤ |δ₁| + |δ₂| := by
  rcases le_or_gt 0 δ with h0 | h0
  · rw [abs_of_nonneg h0]
    linarith [hδ.2, le_abs_self δ₂, abs_nonneg δ₁]
  · rw [abs_of_neg h0]
    linarith [hδ.1, neg_le_abs δ₁, abs_nonneg δ₂]

/-- Exact characterization of `(0 : Fin 3 → ℝ) ∈ omegaWBeta` via solvability of the strict
homogenized one-sided system on `(Fin n → ℝ) × ℝ` when `μ₁ ≤ μ₂` and `δ₁ ≤ δ₂`. -/
theorem zero_mem_omegaWBeta_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) :
    (0 : Fin 3 → ℝ) ∈ omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ ↔
      ∃ (x : Fin n → ℝ) (t : ℝ),
        (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + t * (a ⬝ᵥ x) + γ * t ^ 2 < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
            (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + t * ((b₁ + δ • b₂) ⬝ᵥ x) -
              β * t ^ 2 < 0 := by
  rw [mem_omegaWBeta_iff]
  constructor
  · rintro ⟨y, hy⟩
    let x : Fin n → ℝ := y ∘ Sum.inl
    let t : ℝ := y (Sum.inr ())
    have hy_eq : y = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
    change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < 0 at hy0
    change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y < 0
      at hy1
    change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y < 0
      at hy2
    rw [hy_eq, half_sumElim_dotProduct_homogObjMatrix_mulVec] at hy0
    refine ⟨x, t, hy0, fun μ hμ_mem δ hδ_mem ↦ ?_⟩
    have h1 := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy1
    have h2 := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy2
    rw [← homogCornerMatrix_def, hy_eq, half_sumElim_dotProduct_homogCornerMatrix_mulVec] at h1 h2
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 h2 ⊢
    by_cases htb : 0 ≤ t * (b₂ ⬝ᵥ x)
    · nlinarith [hδ_mem.2]
    · nlinarith [hδ_mem.1]
  · rintro ⟨x, t, hobj, hcon⟩
    refine ⟨x ⊕ᵥ fun _ : Unit ↦ t, fun i ↦ ?_⟩
    fin_cases i
    · change (1 / 2 : ℝ) *
          ((x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ homogObjMatrix A a γ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t)) < 0
      rwa [half_sumElim_dotProduct_homogObjMatrix_mulVec]
    · change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂
          (x ⊕ᵥ fun _ : Unit ↦ t) < 0
      rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec, max_lt_iff]
      exact ⟨hcon μ₁ ⟨le_rfl, hμ⟩ δ₁ ⟨le_rfl, hδ⟩, hcon μ₂ ⟨hμ, le_rfl⟩ δ₁ ⟨le_rfl, hδ⟩⟩
    · change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂
          (x ⊕ᵥ fun _ : Unit ↦ t) < 0
      rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec, max_lt_iff]
      exact ⟨hcon μ₁ ⟨le_rfl, hμ⟩ δ₂ ⟨hδ, le_rfl⟩, hcon μ₂ ⟨hμ, le_rfl⟩ δ₂ ⟨hδ, le_rfl⟩⟩

/-- If the strict primal one-sided system `quadObj A a x + γ < 0` and
`paramConstraint B₁ B₂ b₁ b₂ μ δ x < β` (`∀ μ ∈ [μ₁, μ₂], ∀ δ ∈ [δ₁, δ₂]`) has no solution and
`μ₁ ≤ μ₂`, then `(0 : Fin 3 → ℝ) ∉ omegaWBeta`. -/
theorem zero_notMem_omegaWBeta_of_not_exists_strict {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hna : ¬ ∃ x : Fin n → ℝ,
      quadObj A a x + γ < 0 ∧
        ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x < β) :
    (0 : Fin 3 → ℝ) ∉ omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ := by
  rw [mem_omegaWBeta_iff]
  rintro ⟨y, hy⟩
  let x : Fin n → ℝ := y ∘ Sum.inl
  let t : ℝ := y (Sum.inr ())
  have hy_eq : y = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
  change (1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y) < 0 at hy0
  change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y < 0
    at hy1
  change intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y < 0
    at hy2
  by_cases ht : t = 0
  · rw [hy_eq, ht, half_sumElim_dotProduct_homogObjMatrix_mulVec] at hy0
    rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def,
      hy_eq, ht, half_sumElim_dotProduct_homogCornerMatrix_mulVec,
      half_sumElim_dotProduct_homogCornerMatrix_mulVec, max_lt_iff] at hy1
    have hA_neg : (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) < 0 := by linarith
    have hB_μ1 : (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ₁ • B₂) *ᵥ x) < 0 := by linarith [hy1.1]
    have hB_μ2 : (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ₂ • B₂) *ᵥ x) < 0 := by linarith [hy1.2]
    let M : ℝ := max ((1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ₁ • B₂) *ᵥ x))
      ((1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ₂ • B₂) *ᵥ x))
    have hM_neg : M < 0 := max_lt hB_μ1 hB_μ2
    let p₀ : ℝ := -(1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x)
    let p₁ : ℝ := -M
    have hp₀ : 0 < p₀ := by dsimp [p₀]; linarith
    have hp₁ : 0 < p₁ := by dsimp [p₁]; linarith
    let q₀ : ℝ := a ⬝ᵥ x
    let q₁ : ℝ := |b₁ ⬝ᵥ x| + (|δ₁| + |δ₂|) * |b₂ ⬝ᵥ x|
    let r : ℝ := max 1 (max ((|q₀| + |γ| + 1) / p₀) ((|q₁| + |-β| + 1) / p₁))
    have hr1 : 1 ≤ r := le_max_left _ _
    have hr0 : 0 ≤ r := by linarith
    have hr_p₀ : |q₀| + |γ| + 1 ≤ p₀ * r := by
      have hle : (|q₀| + |γ| + 1) / p₀ ≤ r :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith [(div_le_iff₀ hp₀).mp hle]
    have hr_p₁ : |q₁| + |-β| + 1 ≤ p₁ * r := by
      have hle : (|q₁| + |-β| + 1) / p₁ ≤ r :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith [(div_le_iff₀ hp₁).mp hle]
    have hobj_ray : quadObj A a (r • x) + γ < 0 := by
      have hlt := neg_quad_ray_lt_zero hr1 hr_p₀
      rw [quadObj_apply]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      dsimp [p₀, q₀] at hlt
      linarith
    apply hna ⟨r • x, hobj_ray, fun μ hμ_mem δ hδ_mem ↦ ?_⟩
    have hB_μ_le : (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) ≤ M := by
      have hexp : ∀ ν : ℝ, (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + ν • B₂) *ᵥ x) =
          (1 / 2 : ℝ) * (x ⬝ᵥ B₁ *ᵥ x) + ν * ((1 / 2 : ℝ) * (x ⬝ᵥ B₂ *ᵥ x)) := fun ν ↦ by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        ring
      dsimp [M]
      rw [hexp μ, hexp μ₁, hexp μ₂]
      by_cases hs : 0 ≤ (1 / 2 : ℝ) * (x ⬝ᵥ B₂ *ᵥ x)
      · exact le_max_of_le_right (by nlinarith [hμ_mem.2])
      · exact le_max_of_le_left (by nlinarith [hμ_mem.1])
    have hlin_le : (b₁ + δ • b₂) ⬝ᵥ x ≤ q₁ := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have h1 : b₁ ⬝ᵥ x ≤ |b₁ ⬝ᵥ x| := le_abs_self _
      have h2 : δ * (b₂ ⬝ᵥ x) ≤ |δ| * |b₂ ⬝ᵥ x| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : |δ| * |b₂ ⬝ᵥ x| ≤ (|δ₁| + |δ₂|) * |b₂ ⬝ᵥ x| :=
        mul_le_mul_of_nonneg_right (abs_le_add_abs_of_mem_Icc hδ_mem) (abs_nonneg _)
      dsimp [q₁]; linarith
    have hlt := neg_quad_ray_lt_zero hr1 hr_p₁
    rw [paramConstraint_apply]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hq_term : r * ((b₁ + δ • b₂) ⬝ᵥ x) ≤ q₁ * r := by nlinarith
    have hp_term : (1 / 2 : ℝ) * (r * (r * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x))) ≤ -p₁ * r ^ 2 := by
      have hsq : 0 ≤ r ^ 2 := sq_nonneg r
      have hmul := mul_le_mul_of_nonneg_right hB_μ_le hsq
      dsimp [p₁]; nlinarith
    linarith
  · have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    let x' : Fin n → ℝ := t⁻¹ • x
    have hobj : quadObj A a x' + γ < 0 := by
      rw [hy_eq, half_sumElim_dotProduct_homogObjMatrix_mulVec_eq_sq_mul A a γ x ht] at hy0
      nlinarith
    apply hna ⟨x', hobj, fun μ hμ_mem δ hδ_mem ↦ ?_⟩
    have hβ1 : paramConstraint B₁ B₂ b₁ b₂ μ δ₁ x' < β := by
      have hle := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy1
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hle
      nlinarith
    have hβ2 : paramConstraint B₁ B₂ b₁ b₂ μ δ₂ x' < β := by
      have hle := lt_of_le_of_lt (le_intervalQuadMax _ _ hμ_mem y) hy2
      rw [← homogCornerMatrix_def, hy_eq,
        half_sumElim_dotProduct_homogCornerMatrix_mulVec_eq_sq_mul _ _ _ _ _ _ _ x ht] at hle
      nlinarith
    rw [paramConstraint_expand] at hβ1 hβ2 ⊢
    by_cases hb2 : 0 ≤ b₂ ⬝ᵥ x'
    · nlinarith [hδ_mem.2]
    · nlinarith [hδ_mem.1]

/-- If `0 ≤ quadObj A a x + γ` holds for every one-sided feasible `x` and `μ₁ ≤ μ₂`, then
`(0 : Fin 3 → ℝ) ∉ omegaWBeta`. -/
theorem zero_notMem_omegaWBeta_of_forall_feasible_nonneg {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hall : ∀ x : Fin n → ℝ,
      IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x → 0 ≤ quadObj A a x + γ) :
    (0 : Fin 3 → ℝ) ∉ omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ := by
  refine zero_notMem_omegaWBeta_of_not_exists_strict hμ ?_
  rintro ⟨x, hobj, hcon⟩
  have hfeas : IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x :=
    fun μ hμ_mem δ hδ_mem ↦ (hcon μ hμ_mem δ hδ_mem).le
  linarith [hall x hfeas]

/-- **Infeasibility of the strict homogenized one-sided system**: if `μ₁ ≤ μ₂`, `δ₁ ≤ δ₂`, and
`0 ≤ quadObj A a x + γ` holds for every one-sided robust feasible `x : Fin n → ℝ`, then there is no
pair `(x, t) : (Fin n → ℝ) × ℝ` solving `(1 / 2) * (x ⬝ᵥ A *ᵥ x) + t * (a ⬝ᵥ x) + γ * t ^ 2 < 0`
and `(1 / 2) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + t * ((b₁ + δ • b₂) ⬝ᵥ x) - β * t ^ 2 < 0` for all
`μ ∈ [μ₁, μ₂]` and `δ ∈ [δ₁, δ₂]`. -/
theorem not_exists_homogOneSidedStrict_of_forall_feasible_nonneg
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hall : ∀ x : Fin n → ℝ,
      IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x → 0 ≤ quadObj A a x + γ) :
    ¬ ∃ (x : Fin n → ℝ) (t : ℝ),
      (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + t * (a ⬝ᵥ x) + γ * t ^ 2 < 0 ∧
        ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
          (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + t * ((b₁ + δ • b₂) ⬝ᵥ x) - β * t ^ 2 < 0 := by
  rw [← zero_mem_omegaWBeta_iff hμ hδ]
  exact zero_notMem_omegaWBeta_of_forall_feasible_nonneg hμ hall

/-- **Homogeneous system infeasibility at a one-sided optimal solution**: if `x_bar` is a global
solution of the one-sided robust problem and `μ₁ ≤ μ₂`, `δ₁ ≤ δ₂`, then the strict homogenized
system with `γ = -quadObj A a x_bar` admits no solution `(x, t)`. -/
theorem not_exists_homogOneSidedStrict_of_isOneSidedOptimal
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ} {β μ₁ μ₂ δ₁ δ₂ : ℝ}
    {x_bar : Fin n → ℝ} (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hopt : IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar) :
    ¬ ∃ (x : Fin n → ℝ) (t : ℝ),
      (1 / 2 : ℝ) * (x ⬝ᵥ A *ᵥ x) + t * (a ⬝ᵥ x) + (-quadObj A a x_bar) * t ^ 2 < 0 ∧
        ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
          (1 / 2 : ℝ) * (x ⬝ᵥ (B₁ + μ • B₂) *ᵥ x) + t * ((b₁ + δ • b₂) ⬝ᵥ x) - β * t ^ 2 < 0 := by
  refine not_exists_homogOneSidedStrict_of_forall_feasible_nonneg hμ hδ fun x hx ↦ ?_
  linarith [hopt.2 x hx]

private lemma max_corner_beta_eq_left (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ β : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl) ≤ 0) :
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ β) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      (1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ β *ᵥ y) := by
  rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_left
  simp only [homogCornerMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_homogPerturbMatrix_mulVec]
  nlinarith

private lemma max_corner_beta_eq_right (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (δ β : ℝ) {y : Fin n ⊕ Unit → ℝ}
    (hs : 0 ≤ (y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)) :
    intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ β) (homogPerturbMatrix B₂) μ₁ μ₂ y =
      (1 / 2 : ℝ) * (y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ β *ᵥ y) := by
  rw [intervalQuadMax_eq_max _ _ hμ, ← homogCornerMatrix_def, ← homogCornerMatrix_def]
  apply max_eq_right
  simp only [homogCornerMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_homogPerturbMatrix_mulVec]
  nlinarith

private lemma quadFormPair_or_of_sep_omegaWBeta {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hμ : μ₁ ≤ μ₂) {lam : Fin 3 → ℝ}
    (hsep1 : ∀ y : Fin n ⊕ Unit → ℝ,
      0 ≤ ∑ i : Fin 3, lam i * omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂ y i)
    (y : Fin n ⊕ Unit → ℝ) :
    0 ≤ y ⬝ᵥ (lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β +
        lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β) *ᵥ y ∨
      0 ≤ y ⬝ᵥ (lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β +
        lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β) *ᵥ y := by
  have hy := hsep1 y
  rw [Fin.sum_univ_three] at hy
  change 0 ≤ lam 0 * ((1 / 2 : ℝ) * (y ⬝ᵥ homogObjMatrix A a γ *ᵥ y)) +
    lam 1 * intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₁ β) (homogPerturbMatrix B₂) μ₁ μ₂ y +
    lam 2 * intervalQuadMax (homogBoundMatrix B₁ b₁ b₂ δ₂ β) (homogPerturbMatrix B₂) μ₁ μ₂ y at hy
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rcases le_total ((y ∘ Sum.inl) ⬝ᵥ B₂ *ᵥ (y ∘ Sum.inl)) 0 with hs | hs
  · left
    rw [max_corner_beta_eq_left B₁ B₂ b₁ b₂ hμ δ₁ β hs,
      max_corner_beta_eq_left B₁ B₂ b₁ b₂ hμ δ₂ β hs] at hy
    linarith
  · right
    rw [max_corner_beta_eq_right B₁ B₂ b₁ b₂ hμ δ₁ β hs,
      max_corner_beta_eq_right B₁ B₂ b₁ b₂ hμ δ₂ β hs] at hy
    linarith

private lemma oneSidedLagrangian_combo_identity
    (f₀ q₁ q₂ l₁ l₂ β μ₁ μ₂ δ₁ δ₂ l₀ m₁ m₂ ξ₁ ξ₂ μ δ : ℝ)
    (hμ_eq : (ξ₁ + ξ₂) * μ = ξ₁ * μ₁ + ξ₂ * μ₂)
    (hδ_eq : (m₁ + m₂) * δ = m₁ * δ₁ + m₂ * δ₂) :
    (l₀ * (ξ₁ + ξ₂)) * f₀ + ((m₁ + m₂) * (ξ₁ + ξ₂)) * (q₁ + μ * q₂ + l₁ + δ * l₂ - β) =
      (1 / 2 : ℝ) *
        (ξ₁ * (l₀ * (2 * f₀) + m₁ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₁ * l₂ - β)) +
            m₂ * (2 * (q₁ + μ₁ * q₂ + l₁ + δ₂ * l₂ - β))) +
          ξ₂ * (l₀ * (2 * f₀) + m₁ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₁ * l₂ - β)) +
            m₂ * (2 * (q₁ + μ₂ * q₂ + l₁ + δ₂ * l₂ - β)))) := by
  linear_combination (q₂ * (m₁ + m₂)) * hμ_eq + (l₂ * (ξ₁ + ξ₂)) * hδ_eq

/-- **One-sided robust theorem of the alternative (negation-equivalence form)**: for symmetric
matrices `A, B₁, B₂` and nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, if `omegaWBeta` is convex,
then the strict one-sided primal system `quadObj A a x + γ < 0` and
`paramConstraint B₁ B₂ b₁ b₂ μ δ x < β` (`∀ μ ∈ [μ₁, μ₂], ∀ δ ∈ [δ₁, δ₂]`) has no solution if and
only if there exist `(lam₀, lam) ∈ ℝ₊² \ {0}`, `μ ∈ [μ₁, μ₂]`, and `δ ∈ [δ₁, δ₂]` making
`oneSidedLagrangian` globally nonnegative. -/
theorem oneSided_robust_alternative_iff_not {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm)
    (hB₂ : B₂.IsSymm) (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) :
    (¬ ∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x < β) ↔
      ∃ lam₀ lam : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam ∧ (lam₀, lam) ≠ (0, 0) ∧
        ∃ μ ∈ Set.Icc μ₁ μ₂, ∃ δ ∈ Set.Icc δ₁ δ₂,
          ∀ x : Fin n → ℝ, 0 ≤ oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x := by
  constructor
  · intro hna
    obtain ⟨lam, hlam_nn, hlam_ne, hsep1⟩ :=
      exists_nonneg_sep_of_zero_notMem_add_posOrthant
        (omegaWBetaMap A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂) hΩ
        (zero_notMem_omegaWBeta_of_not_exists_strict hμ hna)
    let M₁ := lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₁ β +
      lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₁ δ₂ β
    let M₂ := lam 0 • homogObjMatrix A a γ + lam 1 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₁ β +
      lam 2 • homogCornerMatrix B₁ B₂ b₁ b₂ μ₂ δ₂ β
    have hM₁_symm : M₁.IsSymm :=
      (((isSymm_homogObjMatrix hA a γ).smul (lam 0)).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₁ β).smul (lam 1))).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₁ δ₂ β).smul (lam 2))
    have hM₂_symm : M₂.IsSymm :=
      (((isSymm_homogObjMatrix hA a γ).smul (lam 0)).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₁ β).smul (lam 1))).add
        ((isSymm_homogCornerMatrix hB₁ hB₂ b₁ b₂ μ₂ δ₂ β).smul (lam 2))
    let Ψ : (Fin n ⊕ Unit → ℝ) → Fin 2 → ℝ := fun y ↦ ![y ⬝ᵥ M₁ *ᵥ y, y ⬝ᵥ M₂ *ᵥ y]
    let pairLin : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z ↦ (z 0, z 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrange_eq : Set.range Ψ =
        pairLin ⁻¹' Set.range (fun y : Fin n ⊕ Unit → ℝ ↦ (y ⬝ᵥ M₁ *ᵥ y, y ⬝ᵥ M₂ *ᵥ y)) := by
      ext z
      simp only [Ψ, pairLin, mem_range, mem_preimage, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff]
      refine exists_congr fun y ↦ ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
      · rw [← h]; exact ⟨rfl, rfl⟩
      · ext i; fin_cases i <;> simp [h0, h1]
    have hconv2 : Convex ℝ (Set.range Ψ + posOrthant 2) := by
      rw [hrange_eq]
      exact ((Matrix.convex_image_quadFormPair hM₁_symm hM₂_symm).linear_preimage pairLin).add
        (convex_posOrthant 2)
    have h0_notMem2 : (0 : Fin 2 → ℝ) ∉ Set.range Ψ + posOrthant 2 := by
      rw [mem_range_add_posOrthant_iff]
      rintro ⟨y, hy⟩
      have h0 := hy 0; have h1 := hy 1
      simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      rcases quadFormPair_or_of_sep_omegaWBeta hμ hsep1 y with hM1 | hM2 <;> linarith
    obtain ⟨ξ, hξ_nn, hξ_ne, hsep2⟩ :=
      exists_nonneg_sep_of_zero_notMem_add_posOrthant Ψ hconv2 h0_notMem2
    let ξ₁ : ℝ := ξ 0; let ξ₂ : ℝ := ξ 1
    have hξ1_nn : 0 ≤ ξ₁ := hξ_nn 0; have hξ2_nn : 0 ≤ ξ₂ := hξ_nn 1
    have hξ_sum_pos : 0 < ξ₁ + ξ₂ := by
      by_contra! hle
      have z0 : ξ 0 = 0 := by dsimp [ξ₁, ξ₂] at *; linarith
      have z1 : ξ 1 = 0 := by dsimp [ξ₁, ξ₂] at *; linarith
      apply hξ_ne; ext i; fin_cases i
      · exact z0
      · exact z1
    let lam₀' : ℝ := lam 0 * (ξ₁ + ξ₂)
    let lam' : ℝ := (lam 1 + lam 2) * (ξ₁ + ξ₂)
    let μ : ℝ := (ξ₁ * μ₁ + ξ₂ * μ₂) / (ξ₁ + ξ₂)
    let δ : ℝ := if lam 1 + lam 2 = 0 then δ₁ else (lam 1 * δ₁ + lam 2 * δ₂) / (lam 1 + lam 2)
    have hlam0 := hlam_nn 0; have hlam1 := hlam_nn 1; have hlam2 := hlam_nn 2
    have hne' : (lam₀', lam') ≠ (0, 0) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨heq0, heq1⟩
      dsimp [lam₀', lam'] at heq0 heq1
      have z0 : lam 0 = 0 := by nlinarith
      have z12 : lam 1 + lam 2 = 0 := by nlinarith
      have z1 : lam 1 = 0 := by linarith
      have z2 : lam 2 = 0 := by linarith
      apply hlam_ne; ext i; fin_cases i
      · exact z0
      · exact z1
      · exact z2
    have hμ_mem : μ ∈ Set.Icc μ₁ μ₂ :=
      ⟨(le_div_iff₀ hξ_sum_pos).mpr (by nlinarith), (div_le_iff₀ hξ_sum_pos).mpr (by nlinarith)⟩
    have hδ_mem : δ ∈ Set.Icc δ₁ δ₂ := by
      dsimp [δ]; split_ifs with h12
      · exact ⟨le_rfl, hδ⟩
      · have hp : 0 < lam 1 + lam 2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        exact ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_le_iff₀ hp).mpr (by nlinarith)⟩
    have hμ_clear : (ξ₁ + ξ₂) * μ = ξ₁ * μ₁ + ξ₂ * μ₂ := mul_div_cancel₀ _ hξ_sum_pos.ne'
    have hδ_clear : (lam 1 + lam 2) * δ = lam 1 * δ₁ + lam 2 * δ₂ := by
      dsimp [δ]; split_ifs with h12
      · have z1 : lam 1 = 0 := by linarith
        have z2 : lam 2 = 0 := by linarith
        simp [z1, z2]
      · exact mul_div_cancel₀ _ h12
    refine ⟨lam₀', lam', by positivity, by positivity, hne', μ, hμ_mem, δ, hδ_mem, fun x ↦ ?_⟩
    let y : Fin n ⊕ Unit → ℝ := x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)
    have hy2 := hsep2 y
    rw [Fin.sum_univ_two] at hy2
    simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at hy2
    change 0 ≤ ξ₁ * (y ⬝ᵥ M₁ *ᵥ y) + ξ₂ * (y ⬝ᵥ M₂ *ᵥ y) at hy2
    have hObj1 : y ⬝ᵥ homogObjMatrix A a γ *ᵥ y = 2 * (quadObj A a x + γ) := by
      dsimp [y]; linarith [half_sumElim_one_dotProduct_homogObjMatrix_mulVec A a γ x]
    have hCor : ∀ ν η : ℝ,
        y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ ν η β *ᵥ y =
          2 * (paramConstraint B₁ B₂ b₁ b₂ ν η x - β) := fun ν η ↦ by
      dsimp [y]; linarith [half_sumElim_one_dotProduct_homogCornerMatrix_mulVec B₁ B₂ b₁ b₂ ν η β x]
    have hM1y : y ⬝ᵥ M₁ *ᵥ y =
        lam 0 * (2 * (quadObj A a x + γ)) +
          lam 1 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₁ x - β)) +
          lam 2 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₁ δ₂ x - β)) := by
      simp only [M₁, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hObj1, hCor]
    have hM2y : y ⬝ᵥ M₂ *ᵥ y =
        lam 0 * (2 * (quadObj A a x + γ)) +
          lam 1 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₁ x - β)) +
          lam 2 * (2 * (paramConstraint B₁ B₂ b₁ b₂ μ₂ δ₂ x - β)) := by
      simp only [M₂, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hObj1, hCor]
    have hident :
        oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀' lam' μ δ x =
          (1 / 2 : ℝ) * (ξ₁ * (y ⬝ᵥ M₁ *ᵥ y) + ξ₂ * (y ⬝ᵥ M₂ *ᵥ y)) := by
      rw [hM1y, hM2y, oneSidedLagrangian_apply]
      simp only [paramConstraint_expand]
      exact oneSidedLagrangian_combo_identity (quadObj A a x + γ)
        ((1 / 2 : ℝ) * (x ⬝ᵥ B₁ *ᵥ x)) ((1 / 2 : ℝ) * (x ⬝ᵥ B₂ *ᵥ x))
        (b₁ ⬝ᵥ x) (b₂ ⬝ᵥ x) β μ₁ μ₂ δ₁ δ₂ (lam 0) (lam 1) (lam 2) ξ₁ ξ₂ μ δ hμ_clear hδ_clear
    rw [hident]
    linarith
  · rintro ⟨lam₀, lam, hlam0, hlam, hne, μ, hμ_mem, δ, hδ_mem, hL⟩ ⟨x, hobj, hcon⟩
    have hβ_lt : paramConstraint B₁ B₂ b₁ b₂ μ δ x - β < 0 := by linarith [hcon μ hμ_mem δ hδ_mem]
    have hLx := hL x
    rw [oneSidedLagrangian_apply] at hLx
    have z0 : lam₀ = 0 := by nlinarith
    have z1 : lam = 0 := by nlinarith
    exact hne (by simp [z0, z1])

/-- **One-sided robust theorem of the alternative (exclusive-or form)**: for symmetric matrices
`A, B₁, B₂` and nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, if `omegaWBeta` is convex, then
exactly one (`Xor`) of the strict one-sided primal system and the nonzero dual Lagrangian
certificate holds. -/
theorem oneSided_robust_alternative {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm)
    (hB₂ : B₂.IsSymm) (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂)) :
    Xor
      (∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x < β)
      (∃ lam₀ lam : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam ∧ (lam₀, lam) ≠ (0, 0) ∧
        ∃ μ ∈ Set.Icc μ₁ μ₂, ∃ δ ∈ Set.Icc δ₁ δ₂,
          ∀ x : Fin n → ℝ, 0 ≤ oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x) := by
  have hiff := oneSided_robust_alternative_iff_not hA hB₁ hB₂ hμ hδ hΩ
  by_cases ha :
      ∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x < β
  · exact Or.inl ⟨ha, fun hb ↦ hiff.mpr hb ha⟩
  · exact Or.inr ⟨hiff.mp ha, ha⟩

/-- **One-sided robust S-lemma**: for symmetric matrices `A, B₁, B₂` and nonempty intervals
`[μ₁, μ₂]` and `[δ₁, δ₂]`, under convexity of `omegaWBeta` and strict one-sided Slater regularity,
`0 ≤ quadObj A a x + γ` holds for every one-sided robust feasible `x` if and only if there exist
`lam ≥ 0`, `μ ∈ [μ₁, μ₂]`, and `δ ∈ [δ₁, δ₂]` such that `oneSidedLagrangian` with normalized
multiplier `lam₀ = 1` is nonnegative on all of `Fin n → ℝ`. -/
theorem oneSided_robust_s_lemma {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ γ β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂) :
    (∀ x : Fin n → ℝ,
        IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x → 0 ≤ quadObj A a x + γ) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ μ ∈ Set.Icc μ₁ μ₂, ∃ δ ∈ Set.Icc δ₁ δ₂,
        ∀ x : Fin n → ℝ, 0 ≤ oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β 1 lam μ δ x := by
  constructor
  · intro hall
    have hna :
        ¬ ∃ x : Fin n → ℝ,
            quadObj A a x + γ < 0 ∧
              ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂, paramConstraint B₁ B₂ b₁ b₂ μ δ x < β := by
      rintro ⟨x, hobj, hcon⟩
      have hfeas : IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x :=
        fun μ hμ_mem δ hδ_mem ↦ (hcon μ hμ_mem δ hδ_mem).le
      linarith [hall x hfeas]
    obtain ⟨lam₀, lam, hlam0, hlam, hne, μ, hμ_mem, δ, hδ_mem, hL⟩ :=
      (oneSided_robust_alternative_iff_not hA hB₁ hB₂ hμ hδ hΩ).mp hna
    have hlam0_pos : 0 < lam₀ := by
      rcases eq_or_lt_of_le hlam0 with rfl | hpos
      · obtain ⟨x₀, hx₀⟩ := hSlater
        have hlt : paramConstraint B₁ B₂ b₁ b₂ μ δ x₀ - β < 0 := by
          linarith [hx₀ μ hμ_mem δ hδ_mem]
        have hLx₀ := hL x₀
        rw [oneSidedLagrangian_apply] at hLx₀
        have hlam_zero : lam = 0 := by nlinarith
        exact False.elim (hne (by simp [hlam_zero]))
      · exact hpos
    refine ⟨lam / lam₀, div_nonneg hlam hlam0_pos.le, μ, hμ_mem, δ, hδ_mem, fun x ↦ ?_⟩
    have hscaled : 0 ≤ lam₀⁻¹ * oneSidedLagrangian A B₁ B₂ a b₁ b₂ γ β lam₀ lam μ δ x :=
      mul_nonneg (inv_nonneg.mpr hlam0_pos.le) (hL x)
    rw [mul_oneSidedLagrangian, inv_mul_cancel₀ hlam0_pos.ne', ← div_eq_inv_mul] at hscaled
    exact hscaled
  · rintro ⟨lam, hlam, μ, hμ_mem, δ, hδ_mem, hL⟩ x hx
    have hcon : paramConstraint B₁ B₂ b₁ b₂ μ δ x - β ≤ 0 := by
      linarith [hx μ hμ_mem δ hδ_mem]
    have hLx := hL x
    rw [oneSidedLagrangian_apply] at hLx
    nlinarith

/-- **Standalone KKT sufficiency for one-sided robust optimality**: if `x_bar` is one-sided robust
feasible and there exist `lam ≥ 0`, `μ ∈ [μ₁, μ₂]`, and `δ ∈ [δ₁, δ₂]` satisfying the stationary
condition, complementary slackness, and positive semidefiniteness of `A + lam • (B₁ + μ • B₂)`,
then `x_bar` is globally optimal for the one-sided robust problem. -/
theorem isOneSidedOptimal_of_kkt {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {β μ₁ μ₂ δ₁ δ₂ lam μ δ : ℝ} {x_bar : Fin n → ℝ}
    (hx_bar : IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar)
    (hlam : 0 ≤ lam) (hμ : μ ∈ Set.Icc μ₁ μ₂) (hδ : δ ∈ Set.Icc δ₁ δ₂)
    (hstat : (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar = -(a + lam • (b₁ + δ • b₂)))
    (hcomp : lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x_bar - β) = 0)
    (hpsd : (A + lam • (B₁ + μ • B₂)).PosSemidef) :
    IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar := by
  have hQ : (A + lam • (B₁ + μ • B₂)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hstat_zero : (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar + (a + lam • (b₁ + δ • b₂)) = 0 :=
    add_eq_zero_iff_eq_neg.mpr hstat
  have hval_zero :
      (1 / 2 : ℝ) * (x_bar ⬝ᵥ (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar) +
        (a + lam • (b₁ + δ • b₂)) ⬝ᵥ x_bar + (-quadObj A a x_bar - lam * β) = 0 := by
    rw [← oneSidedLagrangian_one_eq_quad A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β lam μ δ x_bar,
      oneSidedLagrangian_apply]
    linarith [hcomp]
  have hall_quad :
      ∀ x : Fin n → ℝ,
        0 ≤ oneSidedLagrangian A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β 1 lam μ δ x := by
    simp_rw [oneSidedLagrangian_one_eq_quad]
    exact ((quad_nonneg_forall_and_nonpos_at_iff hQ (a + lam • (b₁ + δ • b₂))
      (-quadObj A a x_bar - lam * β) x_bar).mpr ⟨hpsd, hstat_zero, hval_zero⟩).1
  refine ⟨hx_bar, fun x hx ↦ ?_⟩
  have hcon : paramConstraint B₁ B₂ b₁ b₂ μ δ x - β ≤ 0 := by linarith [hx μ hμ δ hδ]
  have hLx := hall_quad x
  rw [oneSidedLagrangian_apply] at hLx
  nlinarith

/-- **Necessary and sufficient global optimality conditions for the one-sided robust quadratic
problem**: for symmetric matrices `A, B₁, B₂`, nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, and a
one-sided robust feasible point `x_bar`, under convexity of `omegaWBeta` at
`γ = -quadObj A a x_bar` and strict one-sided Slater regularity, `x_bar` is globally optimal if and
only if there exist `lam ≥ 0`, `μ ∈ [μ₁, μ₂]`, and `δ ∈ [δ₁, δ₂]` satisfying stationarity,
complementary slackness, and positive semidefiniteness of the Lagrangian Hessian. -/
theorem oneSided_robust_optimality_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) {x_bar : Fin n → ℝ}
    (hx_bar : IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar)
    (hΩ : Convex ℝ (omegaWBeta A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂) :
    IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ μ ∈ Set.Icc μ₁ μ₂, ∃ δ ∈ Set.Icc δ₁ δ₂,
        (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar = -(a + lam • (b₁ + δ • b₂)) ∧
        lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x_bar - β) = 0 ∧
        (A + lam • (B₁ + μ • B₂)).PosSemidef := by
  constructor
  · intro hopt
    have hall :
        ∀ x : Fin n → ℝ,
          IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x →
            0 ≤ quadObj A a x + (-quadObj A a x_bar) := fun x hx ↦ by
      linarith [hopt.2 x hx]
    obtain ⟨lam, hlam, μ, hμ_mem, δ, hδ_mem, hL⟩ :=
      (oneSided_robust_s_lemma hA hB₁ hB₂ hμ hδ hΩ hSlater).mp hall
    have hQ : (A + lam • (B₁ + μ • B₂)).IsSymm :=
      hA.add ((hB₁.add (hB₂.smul μ)).smul lam)
    have hle_bar :
        oneSidedLagrangian A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β 1 lam μ δ x_bar ≤ 0 := by
      rw [oneSidedLagrangian_apply]
      have hcon : paramConstraint B₁ B₂ b₁ b₂ μ δ x_bar - β ≤ 0 := by
        linarith [hx_bar μ hμ_mem δ hδ_mem]
      nlinarith
    have hkkt :
        (A + lam • (B₁ + μ • B₂)).PosSemidef ∧
          (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar + (a + lam • (b₁ + δ • b₂)) = 0 ∧
          (1 / 2 : ℝ) * (x_bar ⬝ᵥ (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar) +
            (a + lam • (b₁ + δ • b₂)) ⬝ᵥ x_bar + (-quadObj A a x_bar - lam * β) = 0 := by
      refine (quad_nonneg_forall_and_nonpos_at_iff hQ (a + lam • (b₁ + δ • b₂))
        (-quadObj A a x_bar - lam * β) x_bar).mp ⟨fun x ↦ ?_, ?_⟩
      · rw [← oneSidedLagrangian_one_eq_quad]
        exact hL x
      · rw [← oneSidedLagrangian_one_eq_quad]
        exact hle_bar
    rcases hkkt with ⟨hpsd, hstat_zero, hval_zero⟩
    have hcomp : lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x_bar - β) = 0 := by
      rw [← oneSidedLagrangian_one_eq_quad A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β lam μ δ x_bar,
        oneSidedLagrangian_apply] at hval_zero
      linarith
    exact ⟨lam, hlam, μ, hμ_mem, δ, hδ_mem, add_eq_zero_iff_eq_neg.mp hstat_zero, hcomp, hpsd⟩
  · rintro ⟨lam, hlam, μ, hμ_mem, δ, hδ_mem, hstat, hcomp, hpsd⟩
    exact isOneSidedOptimal_of_kkt hx_bar hlam hμ_mem hδ_mem hstat hcomp hpsd

/-- Corollary of `oneSided_robust_optimality_iff` under convexity of the five-dimensional corner
quadratic epigraph `omegaMuBeta`. -/
theorem oneSided_robust_optimality_iff_of_convex_omegaMuBeta
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ} {β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) {x_bar : Fin n → ℝ}
    (hx_bar : IsOneSidedFeasible B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar)
    (hΩμ : Convex ℝ (omegaMuBeta A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasOneSidedSlater B₁ B₂ b₁ b₂ β μ₁ μ₂ δ₁ δ₂) :
    IsOneSidedOptimal A B₁ B₂ a b₁ b₂ β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ μ ∈ Set.Icc μ₁ μ₂, ∃ δ ∈ Set.Icc δ₁ δ₂,
        (A + lam • (B₁ + μ • B₂)) *ᵥ x_bar = -(a + lam • (b₁ + δ • b₂)) ∧
        lam * (paramConstraint B₁ B₂ b₁ b₂ μ δ x_bar - β) = 0 ∧
        (A + lam • (B₁ + μ • B₂)).PosSemidef :=
  oneSided_robust_optimality_iff hA hB₁ hB₂ hμ hδ hx_bar
    (convex_omegaWBeta_of_convex_omegaMuBeta hμ hΩμ) hSlater

end OneSidedOptimality

end Papers.arxiv_2210_02369
