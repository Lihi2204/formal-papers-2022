module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.SelfConcordant.Defs
public import Papers.arxiv_2202_05800.SpectralApprox

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Armijo Line Search and Smooth Strongly Convex Federated Optimization

Formalization of the Armijo–Goldstein sufficient-decrease condition, terminating geometric
backtracking line search, and twice continuously differentiable smooth strongly convex
Hessian-Lipschitz local and federated objectives (`arXiv:2202.05800v2`).

## Main declarations

* **Armijo–Goldstein condition & backtracking**: `armijoCond`, `armijoCond_def`, `armijoCond_iff`,
  `armijoCond_iff_dotProduct`, `armijoCond_zero_dir`, `hasDerivAt_line_sub`,
  `satisfiesArmijo_iff_armijoCond`, `armijoCond_iff_satisfiesArmijo`,
  `armijoCond_iff_satisfiesArmijo_of_differentiableAt`, `armijoBacktrackingStep`,
  `armijoBacktrackingStep_spec`, `armijoBacktrackingStep_eq_one_of_not_exists`,
  `armijoBacktrackingStep_pos`, `armijoBacktrackingStep_le_one`,
  `armijoCond_armijoBacktrackingStep`, `armijoBacktrackingStep_eq_one_iff`,
  `armijoBacktrackingStep_zero_dir`, `armijoBacktrackingStep_eq_one_of_grad_eq_zero`,
  `not_armijoCond_div_beta_of_lt_one`, `min_le_armijoBacktrackingStep_of_forall`,
  `exists_pow_armijoCond_of_hasGradientAt`, `exists_pow_armijoCond_of_differentiableAt`,
  `exists_pow_armijoCond_of_posDef`.
* **Strongly convex smooth federated setup**: `IsLocalSmoothStronglyConvex`,
  `minimizerOfStrongConvex`, `isMinOn_minimizerOfStrongConvex`,
  `gradient_minimizerOfStrongConvex`, `eq_minimizerOfStrongConvex_of_gradient_eq_zero`,
  `sub_minimizerOfStrongConvex_sq_le`, `le_sub_minimizerOfStrongConvex`,
  `norm_sub_minimizerOfStrongConvex_le_norm_gradient`,
  `norm_gradient_le_norm_sub_minimizerOfStrongConvex`,
  `tendsto_sub_minimizerOfStrongConvex_of_tendsto_gradient`, `fedCost`, `fedCost_def`,
  `IsFedSmoothStronglyConvex`, `isFedSmoothStronglyConvex_def`, `isFedSmoothStronglyConvex_iff`,
  `avgKappa`, `avgKappa_def`, `avgKappa_pos`, `avgSmooth`, `avgSmooth_def`, `avgSmooth_pos`,
  `avgLip`, `avgLip_def`, `avgLip_nonneg`, `avgKappa_le_avgSmooth`, `hasGradientAt_fedCost`,
  `gradient_fedCost`, `hessianMat_fedCost`,
  `IsFedSmoothStronglyConvex.isLocalSmoothStronglyConvex`.

## Source correspondence

Corresponds to `JMLR/section_2.tex`, `JMLR/section_4.tex`, and
`JMLR/section_5.tex` (`arXiv:2202.05800v2`):
* Eq. (18) and Algorithm 2 (`section_4.tex:5–21`): `armijoCond`, `armijoBacktrackingStep`.
* Eq. (1), Assumption 1 (`section_2.tex:11–46`), and Theorem 10 (`section_5.tex:117`): `fedCost`,
  `IsLocalSmoothStronglyConvex`, `IsFedSmoothStronglyConvex`, `avgKappa`, `avgSmooth`, `avgLip`,
  `gradient_fedCost`, `hessianMat_fedCost`,
  `IsFedSmoothStronglyConvex.isLocalSmoothStronglyConvex`.
-/

public section

namespace Papers.arxiv_2202_05800

open Filter InnerProductSpace Matrix MeasureTheory Optimization Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### Armijo–Goldstein Condition and Terminating Backtracking Line Search -/

section ArmijoLineSearch

/-- The Armijo–Goldstein sufficient-decrease condition
$f(\theta - \eta p) \leq f(\theta) - \alpha \eta \langle p, g \rangle$. -/
@[expose]
def armijoCond {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ p g : EuclideanSpace ℝ (Fin n)) (α η : ℝ) : Prop :=
  f (θ - η • p) ≤ f θ - α * η * ⟪p, g⟫_ℝ

/-- Definitional expansion of `armijoCond`. -/
theorem armijoCond_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ p g : EuclideanSpace ℝ (Fin n)) (α η : ℝ) :
    armijoCond f θ p g α η = (f (θ - η • p) ≤ f θ - α * η * ⟪p, g⟫_ℝ) := rfl

@[simp, grind =]
theorem armijoCond_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ p g : EuclideanSpace ℝ (Fin n)) (α η : ℝ) :
    armijoCond f θ p g α η ↔ f (θ - η • p) ≤ f θ - α * η * ⟪p, g⟫_ℝ := Iff.rfl

/-- Dot-product form of `armijoCond` matching $p^{\top} g = \langle p, g \rangle$. -/
theorem armijoCond_iff_dotProduct {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ p g : EuclideanSpace ℝ (Fin n)) (α η : ℝ) :
    armijoCond f θ p g α η ↔ f (θ - η • p) ≤ f θ - α * η * (p.ofLp ⬝ᵥ g.ofLp) := by
  rw [armijoCond_iff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Zero search direction always satisfies `armijoCond`. -/
theorem armijoCond_zero_dir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ g : EuclideanSpace ℝ (Fin n)) (α η : ℝ) : armijoCond f θ 0 g α η := by
  simp

/-- Directional derivative at `0` along `t ↦ f (θ - t • p)` when `HasGradientAt f g θ`. -/
theorem hasDerivAt_line_sub {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt f g θ) :
    HasDerivAt (fun t : ℝ ↦ f (θ - t • p)) (-⟪p, g⟫_ℝ) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ θ - t • p) (-p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_sub θ
  have hf := (by simpa using hg.hasFDerivAt :
    HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin n)) g) (θ - (0 : ℝ) • p))
  simpa [Function.comp_def, toDual_apply_apply, real_inner_comm] using hf.comp_hasDerivAt 0 hγ

/-- Bridge between `Optimization.SatisfiesArmijo` along `t ↦ f (θ - t • p)` and `armijoCond`. -/
theorem satisfiesArmijo_iff_armijoCond {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α η : ℝ} (hg : HasGradientAt f g θ) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (θ - t • p)) α η ↔
      0 < η ∧ armijoCond f θ p g α η := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_line_sub hg), armijoCond_iff]
  simp only [zero_smul, sub_zero, mul_neg, ← sub_eq_add_neg]

/-- Equivalence between `armijoCond` and `Optimization.SatisfiesArmijo` for positive steps `η`. -/
theorem armijoCond_iff_satisfiesArmijo {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α η : ℝ} (hη : 0 < η) (hg : HasGradientAt f g θ) :
    armijoCond f θ p g α η ↔ Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (θ - t • p)) α η := by
  rw [satisfiesArmijo_iff_armijoCond hg, and_iff_right hη]

/-- Equivalence between `armijoCond` and `Optimization.SatisfiesArmijo` at a differentiable point
with `g = gradient f θ`. -/
theorem armijoCond_iff_satisfiesArmijo_of_differentiableAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {θ p : EuclideanSpace ℝ (Fin n)} {α η : ℝ}
    (hη : 0 < η) (hf : DifferentiableAt ℝ f θ) :
    armijoCond f θ p (gradient f θ) α η ↔
      Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (θ - t • p)) α η :=
  armijoCond_iff_satisfiesArmijo hη hf.hasGradientAt

/-- Backtracking line-search step size: the first power `β ^ k` (`k : ℕ`) satisfying `armijoCond`,
defaulting to `1` if no such power exists. -/
noncomputable def armijoBacktrackingStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ p g : EuclideanSpace ℝ (Fin n)) (α β : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k) then β ^ Nat.find h else 1

/-- Specification of `armijoBacktrackingStep` when at least one geometric step satisfies
`armijoCond`. -/
theorem armijoBacktrackingStep_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k)) :
    ∃ k : ℕ, armijoBacktrackingStep f θ p g α β = β ^ k ∧
      armijoCond f θ p g α (β ^ k) ∧ ∀ m < k, ¬ armijoCond f θ p g α (β ^ m) := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩
  rw [armijoBacktrackingStep]
  split_ifs
  rfl

/-- When no geometric power `β ^ k` satisfies `armijoCond`, `armijoBacktrackingStep` defaults to
`1`. -/
theorem armijoBacktrackingStep_eq_one_of_not_exists {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (h : ¬ ∃ k : ℕ, armijoCond f θ p g α (β ^ k)) :
    armijoBacktrackingStep f θ p g α β = 1 := by
  classical
  rw [armijoBacktrackingStep]
  split_ifs
  rfl

/-- Whenever `0 < β`, `armijoBacktrackingStep` is strictly positive. -/
theorem armijoBacktrackingStep_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hβ : 0 < β) :
    0 < armijoBacktrackingStep f θ p g α β := by
  classical
  by_cases h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k)
  · rcases armijoBacktrackingStep_spec h with ⟨k, hstep, -, -⟩
    rw [hstep]; exact pow_pos hβ k
  · rw [armijoBacktrackingStep_eq_one_of_not_exists h]; exact zero_lt_one

/-- Whenever `0 ≤ β ≤ 1`, `armijoBacktrackingStep` is at most `1`. -/
theorem armijoBacktrackingStep_le_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    armijoBacktrackingStep f θ p g α β ≤ 1 := by
  classical
  by_cases h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k)
  · rcases armijoBacktrackingStep_spec h with ⟨k, hstep, -, -⟩
    rw [hstep]; exact pow_le_one₀ hβ₀ hβ₁
  · rw [armijoBacktrackingStep_eq_one_of_not_exists h]

/-- If some power `β ^ k` satisfies `armijoCond`, then `armijoBacktrackingStep` satisfies
`armijoCond`. -/
theorem armijoCond_armijoBacktrackingStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ}
    (h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k)) :
    armijoCond f θ p g α (armijoBacktrackingStep f θ p g α β) := by
  rcases armijoBacktrackingStep_spec h with ⟨k, hstep, harm, -⟩; rwa [hstep]

/-- For `0 < β < 1` and terminating backtracking, `armijoBacktrackingStep = 1` iff the unit step
`η = 1` satisfies `armijoCond`. -/
theorem armijoBacktrackingStep_eq_one_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (h : ∃ k : ℕ, armijoCond f θ p g α (β ^ k)) :
    armijoBacktrackingStep f θ p g α β = 1 ↔ armijoCond f θ p g α 1 := by
  rcases armijoBacktrackingStep_spec h with ⟨k, hstep, harm, hmin⟩
  rw [hstep]
  refine ⟨fun hk ↦ ?_, fun h1 ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using harm
    · exact False.elim ((pow_lt_one₀ hβ₀.le hβ₁ hk_pos.ne').ne hk)
  · have hk0 : ¬ 0 < k := fun hk_pos ↦ hmin 0 hk_pos (by simpa using h1)
    simp [Nat.eq_zero_of_not_pos hk0]

/-- Backtracking along the zero direction always returns step size `1`. -/
@[simp]
theorem armijoBacktrackingStep_zero_dir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ g : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    armijoBacktrackingStep f θ 0 g α β = 1 := by
  have h : ∃ k : ℕ, armijoCond f θ 0 g α (β ^ k) := ⟨0, armijoCond_zero_dir f θ g α (β ^ 0)⟩
  rcases armijoBacktrackingStep_spec h with ⟨k, hstep, -, hmin⟩
  have hk : k = 0 := Nat.eq_zero_of_not_pos fun hk_pos ↦
    hmin 0 hk_pos (armijoCond_zero_dir f θ g α (β ^ 0))
  simp [hstep, hk]

/-- When the gradient vanishes, the Newton-type backtracking step equals `1`. -/
theorem armijoBacktrackingStep_eq_one_of_grad_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (hg : gradient f θ = 0) :
    armijoBacktrackingStep f θ (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp))
      (gradient f θ) α β = 1 := by simp [hg]

/-- Minimality of backtracking: whenever `0 < β` and `armijoBacktrackingStep < 1`, dividing the
accepted step by `β` fails `armijoCond`. -/
theorem not_armijoCond_div_beta_of_lt_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hβ₀ : 0 < β)
    (hlt : armijoBacktrackingStep f θ p g α β < 1) :
    ¬ armijoCond f θ p g α (armijoBacktrackingStep f θ p g α β / β) := by
  have hex : ∃ k : ℕ, armijoCond f θ p g α (β ^ k) := by
    by_contra hno
    rw [armijoBacktrackingStep_eq_one_of_not_exists hno] at hlt
    exact lt_irrefl 1 hlt
  rcases armijoBacktrackingStep_spec hex with ⟨k, hstep, -, hmin⟩
  rw [hstep] at hlt ⊢
  rcases k with _ | m
  · simp at hlt
  · rw [show β ^ (m + 1) / β = β ^ m by rw [pow_succ, mul_div_cancel_right₀ _ hβ₀.ne']]
    exact hmin m (Nat.lt_succ_self m)

/-- Lower bound on `armijoBacktrackingStep` from a positive threshold interval `(0, ηThresh]` on
which `armijoCond` holds uniformly. -/
theorem min_le_armijoBacktrackingStep_of_forall {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β ηThresh : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hforall : ∀ η : ℝ, 0 < η → η ≤ ηThresh → armijoCond f θ p g α η) :
    min 1 (β * ηThresh) ≤ armijoBacktrackingStep f θ p g α β := by
  rcases eq_or_lt_of_le (armijoBacktrackingStep_le_one hβ₀.le hβ₁.le) with heq | hlt
  · rw [heq]; exact min_le_left 1 (β * ηThresh)
  · have hfail := not_armijoCond_div_beta_of_lt_one hβ₀ hlt
    have hgt : ηThresh < armijoBacktrackingStep f θ p g α β / β := by
      by_contra hle; push Not at hle
      exact hfail (hforall _ (div_pos (armijoBacktrackingStep_pos hβ₀) hβ₀) hle)
    rw [mul_comm β ηThresh]
    exact min_le_of_right_le ((lt_div_iff₀ hβ₀).mp hgt).le

/-- Existence of a geometric step `β ^ k` satisfying `armijoCond` whenever `0 < ⟪p, g⟫_ℝ`,
`α < 1`, and `0 < β < 1`. -/
theorem exists_pow_armijoCond_of_hasGradientAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p g : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hg : HasGradientAt f g θ)
    (hpg : 0 < ⟪p, g⟫_ℝ) (hα : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ k : ℕ, armijoCond f θ p g α (β ^ k) := by
  have hderiv := (hasDerivAt_line_sub (p := p) hg).tendsto_slope_zero_right
  have hpow : Tendsto (fun k : ℕ ↦ β ^ k) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁,
        Filter.Eventually.of_forall fun k ↦ pow_pos hβ₀ k⟩
  have hgap : -⟪p, g⟫_ℝ < -(α * ⟪p, g⟫_ℝ) := by nlinarith
  obtain ⟨k, hk⟩ := ((hderiv.comp hpow).eventually (gt_mem_nhds hgap)).exists
  refine ⟨k, ?_⟩
  have hpos : 0 < β ^ k := pow_pos hβ₀ k
  have hk' : (β ^ k)⁻¹ * (f (θ - (β ^ k) • p) - f θ) < -(α * ⟪p, g⟫_ℝ) := by
    simpa [Function.comp_def, slope_def_field, zero_smul, sub_zero, smul_eq_mul] using hk
  have hmul : f (θ - (β ^ k) • p) - f θ < (β ^ k) * -(α * ⟪p, g⟫_ℝ) := by
    calc f (θ - (β ^ k) • p) - f θ
        = (β ^ k) * ((β ^ k)⁻¹ * (f (θ - (β ^ k) • p) - f θ)) := by field_simp [hpos.ne']
      _ < (β ^ k) * -(α * ⟪p, g⟫_ℝ) := mul_lt_mul_of_pos_left hk' hpos
  rw [armijoCond_iff]; linarith

/-- Existence of a geometric step `β ^ k` satisfying `armijoCond` at a differentiable point `θ`
with `g = gradient f θ`. -/
theorem exists_pow_armijoCond_of_differentiableAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ p : EuclideanSpace ℝ (Fin n)} {α β : ℝ} (hf : DifferentiableAt ℝ f θ)
    (hpg : 0 < ⟪p, gradient f θ⟫_ℝ) (hα : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ k : ℕ, armijoCond f θ p (gradient f θ) α (β ^ k) :=
  exists_pow_armijoCond_of_hasGradientAt hf.hasGradientAt hpg hα hβ₀ hβ₁

/-- For any positive-definite preconditioning matrix `Hhat`, the Newton-type search direction
`WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp)` always terminates Armijo backtracking when
`α < 1` and `0 < β < 1`. -/
theorem exists_pow_armijoCond_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hH : Hhat.PosDef) {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f θ) {α β : ℝ} (hα : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ k : ℕ, armijoCond f θ (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp))
      (gradient f θ) α (β ^ k) := by
  by_cases hg : gradient f θ = 0
  · exact ⟨0, by simp [hg]⟩
  · have hglp : (gradient f θ).ofLp ≠ 0 := fun h0 ↦ hg ((WithLp.ofLp_eq_zero _).mp h0)
    have hinner_pos : 0 < ⟪WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp), gradient f θ⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]
      simpa only [star_trivial] using hH.inv.dotProduct_mulVec_pos hglp
    exact exists_pow_armijoCond_of_differentiableAt hf hinner_pos hα hβ₀ hβ₁

end ArmijoLineSearch

/-! ### Twice-Differentiable Smooth Strongly Convex FL Setup -/

section StronglyConvexFL

/-- Local regularity, strong convexity, smoothness, and Hessian Lipschitz predicate on
`EuclideanSpace ℝ (Fin n)`. -/
structure IsLocalSmoothStronglyConvex {n : ℕ} (fi : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ K L : ℝ) : Prop where
  /-- `C²` regularity of the local objective. -/
  contDiff : ContDiff ℝ 2 fi
  /-- Strict positivity of the strong-convexity constant. -/
  κ_pos : 0 < κ
  /-- Nonnegativity of the Hessian Lipschitz constant. -/
  L_nonneg : 0 ≤ L
  /-- Uniform lower Loewner bound on the local Hessian. -/
  hessian_lower : ∀ θ, κ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMat fi θ
  /-- Uniform upper Loewner bound on the local Hessian. -/
  hessian_upper : ∀ θ, hessianMat fi θ ≤ K • (1 : Matrix (Fin n) (Fin n) ℝ)
  /-- Global Hessian Lipschitz bound under the Euclidean operator norm. -/
  hessian_lipschitz : ∀ θ θ', ‖hessianMat fi θ - hessianMat fi θ'‖ ≤ L * ‖θ - θ'‖

private lemma dotProduct_self_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma dotProduct_smul_one_mulVec {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp]

/-- The Hessian matrix of any `IsLocalSmoothStronglyConvex` function is positive definite
everywhere. -/
theorem IsLocalSmoothStronglyConvex.posDef_hessianMat {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ : EuclideanSpace ℝ (Fin n)) :
    (hessianMat g θ).PosDef := by
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hg.κ_pos).add_posSemidef (Matrix.le_iff.mp (hg.hessian_lower θ))

/-- Every `IsLocalSmoothStronglyConvex` function is strictly convex on `Set.univ`. -/
theorem IsLocalSmoothStronglyConvex.strictConvexOn {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) : StrictConvexOn ℝ Set.univ g :=
  Optimization.strictConvexOn_univ_of_posDef_hessianMat hg.contDiff hg.posDef_hessianMat

/-- Every `IsLocalSmoothStronglyConvex` function is convex on `Set.univ`. -/
theorem IsLocalSmoothStronglyConvex.convexOn {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) : ConvexOn ℝ Set.univ g :=
  hg.strictConvexOn.convexOn

/-- In positive dimension `[NeZero n]`, strong-convexity constant `μ` is at most smoothness
constant `K₀`. -/
theorem IsLocalSmoothStronglyConvex.κ_le_K {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) : μ ≤ K₀ := by
  let e₀ : Fin n → ℝ := Pi.single 0 1
  have hle := Matrix.dotProduct_mulVec_le_of_loewner
    ((hg.hessian_lower 0).trans (hg.hessian_upper 0)) e₀
  simpa [e₀] using hle

/-- In positive dimension `[NeZero n]`, the smoothness constant `K₀` is strictly positive. -/
theorem IsLocalSmoothStronglyConvex.K_pos {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) : 0 < K₀ :=
  lt_of_lt_of_le hg.κ_pos hg.κ_le_K

private lemma intervalIntegrable_dotProduct_hessianMat {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (x y v : EuclideanSpace ℝ (Fin n)) :
    IntervalIntegrable (fun t : ℝ ↦ v.ofLp ⬝ᵥ (hessianMat g (x + t • (y - x)) *ᵥ v.ofLp))
      volume 0 1 := by
  have hm := (continuous_hessianMat hg).comp
    (by fun_prop : Continuous fun t : ℝ ↦ x + t • (y - x))
  exact (continuous_const.dotProduct (hm.matrix_mulVec continuous_const)).intervalIntegrable 0 1

/-- Lower quadratic-form bound on `averageHessianMat g x y` for `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.dotProduct_averageHessianMat_lower {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y v : EuclideanSpace ℝ (Fin n)) :
    μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (averageHessianMat g x y *ᵥ v.ofLp) := by
  rw [dotProduct_averageHessianMat_mulVec hg.contDiff x y v v]
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1,
      μ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessianMat g (x + t • (y - x)) *ᵥ v.ofLp) := fun t _ ↦ by
    simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner (hg.hessian_lower (x + t • (y - x))) v.ofLp
  calc μ * ‖v‖ ^ 2 = ∫ _ in (0 : ℝ)..1, μ * ‖v‖ ^ 2 := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, v.ofLp ⬝ᵥ (hessianMat g (x + t • (y - x)) *ᵥ v.ofLp) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (intervalIntegrable_dotProduct_hessianMat hg.contDiff x y v) hmono

/-- Upper quadratic-form bound on `averageHessianMat g x y` for `IsLocalSmoothStronglyConvex`. -/
theorem IsLocalSmoothStronglyConvex.dotProduct_averageHessianMat_upper {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (averageHessianMat g x y *ᵥ v.ofLp) ≤ K₀ * ‖v‖ ^ 2 := by
  rw [dotProduct_averageHessianMat_mulVec hg.contDiff x y v v]
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1,
      v.ofLp ⬝ᵥ (hessianMat g (x + t • (y - x)) *ᵥ v.ofLp) ≤ K₀ * ‖v‖ ^ 2 := fun t _ ↦ by
    simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner (hg.hessian_upper (x + t • (y - x))) v.ofLp
  calc ∫ t in (0 : ℝ)..1, v.ofLp ⬝ᵥ (hessianMat g (x + t • (y - x)) *ᵥ v.ofLp)
      ≤ ∫ _ in (0 : ℝ)..1, K₀ * ‖v‖ ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_dotProduct_hessianMat hg.contDiff x y v)
          intervalIntegrable_const hmono
    _ = K₀ * ‖v‖ ^ 2 := by simp

private lemma sub_eq_integral_inner_gradient_line {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (x y : EuclideanSpace ℝ (Fin n)) :
    g y - g x = ∫ s in (0 : ℝ)..1, ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ := by
  let v := y - x
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ g (x + t • v)) ⟪v, gradient g (x + s • v)⟫_ℝ s := fun s _ ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have hd := (hg.differentiable (by norm_num) (x + s • v)).hasGradientAt.hasFDerivAt
    simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt s hγ
  have hcont : Continuous fun s : ℝ ↦ ⟪v, gradient g (x + s • v)⟫_ℝ :=
    continuous_const.inner ((hg.continuous_gradient (by norm_num)).comp (by fun_prop))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simpa only [v, one_smul, add_sub_cancel, zero_smul, add_zero] using hftc.symm

private lemma inner_line_gradient_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (x y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ = ⟪gradient g x, y - x⟫_ℝ +
      s * ((y - x).ofLp ⬝ᵥ (averageHessianMat g x (x + s • (y - x)) *ᵥ (y - x).ofLp)) := by
  let v := y - x
  have hgrad := gradient_ofLp_eq_add_averageHessianMat_mulVec hg x (x + s • v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hgrad,
    add_sub_cancel_left, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma intervalIntegral_add_mul_id (a b : ℝ) :
    (∫ s in (0 : ℝ)..1, (a + s * b)) = a + b / 2 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ a * t + t ^ 2 * (b / 2)) (a + s * b) s := fun s _ ↦ by
    have h1 := (hasDerivAt_id s).const_mul a
    have h2 := ((hasDerivAt_id s).pow 2).mul_const (b / 2)
    refine (h1.add h2).congr_deriv ?_; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  ring

/-- Second-order strong-convexity quadratic lower bound:
`g x + ⟪gradient g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ g y`. -/
theorem IsLocalSmoothStronglyConvex.quadratic_lower_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y : EuclideanSpace ℝ (Fin n)) :
    g x + ⟪gradient g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ g y := by
  have hdiff_eq := sub_eq_integral_inner_gradient_line hg.contDiff x y
  have hcont_g : Continuous fun s : ℝ ↦ ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ :=
    continuous_const.inner ((hg.contDiff.continuous_gradient (by norm_num)).comp (by fun_prop))
  have hcont_l : Continuous fun s : ℝ ↦ ⟪gradient g x, y - x⟫_ℝ + s * (μ * ‖y - x‖ ^ 2) := by
    fun_prop
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, ⟪gradient g x, y - x⟫_ℝ + s * (μ * ‖y - x‖ ^ 2) ≤
      ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ := fun s hs ↦ by
    rw [inner_line_gradient_eq hg.contDiff x y s]
    have hlow := hg.dotProduct_averageHessianMat_lower x (x + s • (y - x)) (y - x)
    nlinarith [hs.1]
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_l.intervalIntegrable 0 1) (hcont_g.intervalIntegrable 0 1) hmono
  rw [intervalIntegral_add_mul_id, ← hdiff_eq] at hint
  linarith

/-- Second-order smoothness quadratic upper bound:
`g y ≤ g x + ⟪gradient g x, y - x⟫_ℝ + (K₀ / 2) * ‖y - x‖ ^ 2`. -/
theorem IsLocalSmoothStronglyConvex.quadratic_upper_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y : EuclideanSpace ℝ (Fin n)) :
    g y ≤ g x + ⟪gradient g x, y - x⟫_ℝ + (K₀ / 2) * ‖y - x‖ ^ 2 := by
  have hdiff_eq := sub_eq_integral_inner_gradient_line hg.contDiff x y
  have hcont_g : Continuous fun s : ℝ ↦ ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ :=
    continuous_const.inner ((hg.contDiff.continuous_gradient (by norm_num)).comp (by fun_prop))
  have hcont_u : Continuous fun s : ℝ ↦ ⟪gradient g x, y - x⟫_ℝ + s * (K₀ * ‖y - x‖ ^ 2) := by
    fun_prop
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, ⟪y - x, gradient g (x + s • (y - x))⟫_ℝ ≤
      ⟪gradient g x, y - x⟫_ℝ + s * (K₀ * ‖y - x‖ ^ 2) := fun s hs ↦ by
    rw [inner_line_gradient_eq hg.contDiff x y s]
    have hup := hg.dotProduct_averageHessianMat_upper x (x + s • (y - x)) (y - x)
    nlinarith [hs.1]
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_g.intervalIntegrable 0 1) (hcont_u.intervalIntegrable 0 1) hmono
  rw [intervalIntegral_add_mul_id, ← hdiff_eq] at hint
  linarith

/-- Strong monotonicity of the gradient:
`μ * ‖y - x‖ ^ 2 ≤ ⟪gradient g y - gradient g x, y - x⟫_ℝ`. -/
theorem IsLocalSmoothStronglyConvex.inner_gradient_sub_ge {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y : EuclideanSpace ℝ (Fin n)) :
    μ * ‖y - x‖ ^ 2 ≤ ⟪gradient g y - gradient g x, y - x⟫_ℝ := by
  have hgrad := gradient_ofLp_eq_add_averageHessianMat_mulVec hg.contDiff x y
  have heq : ⟪gradient g y - gradient g x, y - x⟫_ℝ =
      (y - x).ofLp ⬝ᵥ (averageHessianMat g x y *ᵥ (y - x).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_sub 2 (gradient g y) (gradient g x), hgrad, add_sub_cancel_left]
  rw [heq]; exact hg.dotProduct_averageHessianMat_lower x y (y - x)

/-- Gradient coercivity lower bound `μ * ‖y - x‖ ≤ ‖gradient g y - gradient g x‖`. -/
theorem IsLocalSmoothStronglyConvex.norm_gradient_sub_ge {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y : EuclideanSpace ℝ (Fin n)) :
    μ * ‖y - x‖ ≤ ‖gradient g y - gradient g x‖ := by
  by_cases hxy : y = x
  · simp [hxy]
  · have h1 := hg.inner_gradient_sub_ge x y
    have h2 : ⟪gradient g y - gradient g x, y - x⟫_ℝ ≤
        ‖gradient g y - gradient g x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hmul : μ * ‖y - x‖ * ‖y - x‖ ≤ ‖gradient g y - gradient g x‖ * ‖y - x‖ := by
      linarith [show μ * ‖y - x‖ ^ 2 = μ * ‖y - x‖ * ‖y - x‖ by ring]
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))

private lemma l2_opNorm_le_of_isSymm_abs_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin n), |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ C * ‖v‖ ^ 2) :
    ‖A‖ ≤ C := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]
  intro j
  let v := hHerm.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one j
  have hvv : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = hHerm.eigenvalues j := by
    rw [hHerm.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, hv,
      one_pow, mul_one]
  rw [Real.norm_eq_abs, ← hvv]; simpa [hv] using hquad v

private lemma l2_opNorm_le_of_posSemidef_le_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {K : ℝ} (hK : 0 ≤ K)
    (hAK : A ≤ K • (1 : Matrix (Fin n) (Fin n) ℝ)) : ‖A‖ ≤ K := by
  refine l2_opNorm_le_of_isSymm_abs_quad (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hK
    fun v ↦ ?_
  have h0 : 0 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp
  have h1 : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≤ K * ‖v‖ ^ 2 := by
    simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner hAK v.ofLp
  rwa [abs_of_nonneg h0]

/-- Operator-norm bound `‖averageHessianMat g x y‖ ≤ K₀` when `0 ≤ K₀`. -/
theorem IsLocalSmoothStronglyConvex.l2_opNorm_averageHessianMat_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (hK₀ : 0 ≤ K₀)
    (x y : EuclideanSpace ℝ (Fin n)) : ‖averageHessianMat g x y‖ ≤ K₀ := by
  have hsymm := isSymm_averageHessianMat hg.contDiff x y
  have hpos : (averageHessianMat g x y).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
      fun v hv ↦ ?_
    let vv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hvv : vv ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hlow := hg.dotProduct_averageHessianMat_lower x y vv
    have hmul : 0 < μ * ‖vv‖ ^ 2 := mul_pos hg.κ_pos (sq_pos_of_pos (norm_pos_iff.mpr hvv))
    simpa only [star_trivial] using hmul.trans_le hlow
  have hle : averageHessianMat g x y ≤ K₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hsymm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul K₀)]
    intro v
    have h := hg.dotProduct_averageHessianMat_upper x y (WithLp.toLp 2 v)
    rwa [← dotProduct_smul_one_mulVec K₀ (WithLp.toLp 2 v), WithLp.ofLp_toLp] at h
  exact l2_opNorm_le_of_posSemidef_le_smul hpos.posSemidef hK₀ hle

/-- Gradient Lipschitz upper bound `‖gradient g y - gradient g x‖ ≤ K₀ * ‖y - x‖`. -/
theorem IsLocalSmoothStronglyConvex.norm_gradient_sub_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient g y - gradient g x‖ ≤ K₀ * ‖y - x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim y x]
  · have : NeZero n := ⟨hn.ne'⟩
    have hgrad := gradient_ofLp_eq_add_averageHessianMat_mulVec hg.contDiff x y
    have hsub : gradient g y - gradient g x =
        WithLp.toLp 2 (averageHessianMat g x y *ᵥ (y - x).ofLp) := by
      apply WithLp.ofLp_injective 2
      simpa only [WithLp.ofLp_sub, WithLp.ofLp_toLp, sub_eq_iff_eq_add'] using hgrad
    rw [hsub]
    exact ((averageHessianMat g x y).l2_opNorm_mulVec (y - x)).trans
      (mul_le_mul_of_nonneg_right (hg.l2_opNorm_averageHessianMat_le hg.K_pos.le x y)
        (norm_nonneg _))

/-- Existence and uniqueness of a global minimizer on `EuclideanSpace ℝ (Fin n)` for any
`IsLocalSmoothStronglyConvex` objective. -/
theorem IsLocalSmoothStronglyConvex.existsUnique_isMinOn_univ {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) :
    ∃! θStar : EuclideanSpace ℝ (Fin n), ∀ θ : EuclideanSpace ℝ (Fin n), g θStar ≤ g θ := by
  have hμ : 0 < μ := hg.κ_pos
  let R : ℝ := 2 * ‖gradient g 0‖ / μ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hcoercive : ∀ θ : EuclideanSpace ℝ (Fin n), R < ‖θ‖ → g 0 < g θ := fun θ hθ ↦ by
    have hlow := hg.quadratic_lower_bound 0 θ
    rw [sub_zero] at hlow
    have hcs : -⟪gradient g 0, θ⟫_ℝ ≤ ‖gradient g 0‖ * ‖θ‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-gradient g 0) θ
    have hμR : (μ / 2) * R = ‖gradient g 0‖ + μ / 2 := by
      dsimp [R]; field_simp [hμ.ne']
    have hstep : ‖gradient g 0‖ < (μ / 2) * ‖θ‖ := by
      linarith [mul_lt_mul_of_pos_left hθ (half_pos hμ), hμ]
    have hsq : ‖gradient g 0‖ * ‖θ‖ < (μ / 2) * ‖θ‖ ^ 2 := by
      nlinarith [hR_pos.trans hθ]
    linarith
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hg.contDiff.continuous.continuousOn
  have hmin_univ : ∀ θ : EuclideanSpace ℝ (Fin n), g θStar ≤ g θ := fun θ ↦ by
    by_cases hθ : ‖θ‖ ≤ R
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    · push Not at hθ
      exact (hmin_ball (Metric.mem_closedBall_self hR_pos.le)).trans (hcoercive θ hθ).le
  refine ⟨θStar, hmin_univ, fun θ' hmin' ↦ ?_⟩
  have hlocal : IsLocalMin g θ' := Filter.Eventually.of_forall hmin'
  have hgrad0 : gradient g θ' = 0 := TauCeti.gradient_eq_zero_iff.mpr
    (hlocal.hasFDerivAt_eq_zero (hg.contDiff.differentiable (by norm_num) θ').hasFDerivAt)
  have hlow := hg.quadratic_lower_bound θ' θStar
  rw [hgrad0, inner_zero_left, add_zero] at hlow
  have heq : g θStar = g θ' := le_antisymm (hmin_univ θ') (hmin' θStar)
  have hm : (μ / 2) * ‖θStar - θ'‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖θStar - θ'‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hm (half_pos hμ)) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- The unique global minimizer of an `IsLocalSmoothStronglyConvex` objective on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minimizerOfStrongConvex {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ K₀ L₀ : ℝ} (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) : EuclideanSpace ℝ (Fin n) :=
  hg.existsUnique_isMinOn_univ.exists.choose

/-- `minimizerOfStrongConvex` is a global minimizer on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMinOn_minimizerOfStrongConvex {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ K₀ L₀ : ℝ} (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀)
    (θ : EuclideanSpace ℝ (Fin n)) : g (minimizerOfStrongConvex g hg) ≤ g θ :=
  hg.existsUnique_isMinOn_univ.exists.choose_spec θ

/-- The gradient vanishes at `minimizerOfStrongConvex`. -/
@[simp]
theorem gradient_minimizerOfStrongConvex {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ K₀ L₀ : ℝ} (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) :
    gradient g (minimizerOfStrongConvex g hg) = 0 := by
  have hlocal : IsLocalMin g (minimizerOfStrongConvex g hg) :=
    Filter.Eventually.of_forall (isMinOn_minimizerOfStrongConvex g hg)
  exact TauCeti.gradient_eq_zero_iff.mpr (hlocal.hasFDerivAt_eq_zero
    (hg.contDiff.differentiable (by norm_num) (minimizerOfStrongConvex g hg)).hasFDerivAt)

/-- Any stationary point of an `IsLocalSmoothStronglyConvex` objective equals its unique global
minimizer. -/
theorem eq_minimizerOfStrongConvex_of_gradient_eq_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) {θ : EuclideanSpace ℝ (Fin n)}
    (hgrad : gradient g θ = 0) : θ = minimizerOfStrongConvex g hg := by
  have hcoer := hg.norm_gradient_sub_ge (minimizerOfStrongConvex g hg) θ
  rw [hgrad, gradient_minimizerOfStrongConvex, sub_zero, norm_zero] at hcoer
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hcoer hg.κ_pos) (norm_nonneg _)))

/-- Suboptimality lower bound `(μ / 2) * ‖θ - θ*‖ ^ 2 ≤ g θ - g θ*`. -/
theorem sub_minimizerOfStrongConvex_sq_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ K₀ L₀ : ℝ} (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀)
    (θ : EuclideanSpace ℝ (Fin n)) :
    (μ / 2) * ‖θ - minimizerOfStrongConvex g hg‖ ^ 2 ≤
      g θ - g (minimizerOfStrongConvex g hg) := by
  have hlow := hg.quadratic_lower_bound (minimizerOfStrongConvex g hg) θ
  rw [gradient_minimizerOfStrongConvex, inner_zero_left, add_zero] at hlow; linarith

/-- Smoothness upper bound `g θ - g θ* ≤ (K₀ / 2) * ‖θ - θ*‖ ^ 2`. -/
theorem le_sub_minimizerOfStrongConvex {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ K₀ L₀ : ℝ} (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀)
    (θ : EuclideanSpace ℝ (Fin n)) :
    g θ - g (minimizerOfStrongConvex g hg) ≤
      (K₀ / 2) * ‖θ - minimizerOfStrongConvex g hg‖ ^ 2 := by
  have hup := hg.quadratic_upper_bound (minimizerOfStrongConvex g hg) θ
  rw [gradient_minimizerOfStrongConvex, inner_zero_left, add_zero] at hup; linarith

/-- Error bound `μ * ‖θ - θ*‖ ≤ ‖gradient g θ‖`. -/
theorem norm_sub_minimizerOfStrongConvex_le_norm_gradient {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ : EuclideanSpace ℝ (Fin n)) :
    μ * ‖θ - minimizerOfStrongConvex g hg‖ ≤ ‖gradient g θ‖ := by
  simpa [gradient_minimizerOfStrongConvex] using
    hg.norm_gradient_sub_ge (minimizerOfStrongConvex g hg) θ

/-- Gradient bound `‖gradient g θ‖ ≤ K₀ * ‖θ - θ*‖`. -/
theorem norm_gradient_le_norm_sub_minimizerOfStrongConvex {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖gradient g θ‖ ≤ K₀ * ‖θ - minimizerOfStrongConvex g hg‖ := by
  simpa [gradient_minimizerOfStrongConvex] using
    hg.norm_gradient_sub_le (minimizerOfStrongConvex g hg) θ

/-- Gradient convergence `‖gradient g (θ t)‖ → 0` implies iterate convergence to
`minimizerOfStrongConvex g hg`. -/
theorem tendsto_sub_minimizerOfStrongConvex_of_tendsto_gradient {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K₀ L₀ : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K₀ L₀) {θ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htend : Tendsto (fun t ↦ ‖gradient g (θ t)‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖θ t - minimizerOfStrongConvex g hg‖) atTop (𝓝 0) ∧
      Tendsto θ atTop (𝓝 (minimizerOfStrongConvex g hg)) := by
  have hbound : Tendsto (fun t ↦ μ⁻¹ * ‖gradient g (θ t)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htend
  have hnorm : Tendsto (fun t ↦ ‖θ t - minimizerOfStrongConvex g hg‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ norm_nonneg _)
      fun t ↦ by
        rw [← inv_mul_cancel_left₀ hg.κ_pos.ne' ‖θ t - minimizerOfStrongConvex g hg‖]
        exact mul_le_mul_of_nonneg_left
          (norm_sub_minimizerOfStrongConvex_le_norm_gradient hg (θ t))
          (inv_nonneg.mpr hg.κ_pos.le)
  exact ⟨hnorm, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm⟩

/-- Global federated learning empirical objective
$f(\theta) = \frac{1}{M} \sum_{i=1}^M f_i(\theta)$. -/
@[expose]
noncomputable def fedCost {M n : ℕ} (f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, f i θ

/-- Definitional expansion of `fedCost`. -/
theorem fedCost_def {M n : ℕ} (f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : fedCost f θ = (M : ℝ)⁻¹ * ∑ i : Fin M, f i θ := rfl

/-- Federated smoothness, strong convexity, and Hessian Lipschitz assumption across all `M`
agents. -/
@[expose]
def IsFedSmoothStronglyConvex {M n : ℕ} (f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (κ K L : Fin M → ℝ) : Prop :=
  ∀ i : Fin M, IsLocalSmoothStronglyConvex (f i) (κ i) (K i) (L i)

/-- Definitional expansion of `IsFedSmoothStronglyConvex`. -/
theorem isFedSmoothStronglyConvex_def {M n : ℕ} (f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (κ K L : Fin M → ℝ) :
    IsFedSmoothStronglyConvex f κ K L =
      ∀ i : Fin M, IsLocalSmoothStronglyConvex (f i) (κ i) (K i) (L i) := rfl

@[simp, grind =]
theorem isFedSmoothStronglyConvex_iff {M n : ℕ} (f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (κ K L : Fin M → ℝ) :
    IsFedSmoothStronglyConvex f κ K L ↔
      ∀ i : Fin M, IsLocalSmoothStronglyConvex (f i) (κ i) (K i) (L i) := Iff.rfl

/-- Arithmetic average $\bar{\kappa} = \frac{1}{M} \sum_{i=1}^M \kappa_i$ of local
strong-convexity constants. -/
@[expose]
noncomputable def avgKappa {M : ℕ} (κ : Fin M → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, κ i

/-- Definitional expansion of `avgKappa`. -/
theorem avgKappa_def {M : ℕ} (κ : Fin M → ℝ) :
    avgKappa κ = (M : ℝ)⁻¹ * ∑ i : Fin M, κ i := rfl

/-- Positivity of `avgKappa` when `[NeZero M]` and every local strong-convexity constant is
positive. -/
theorem avgKappa_pos {M n : ℕ} [NeZero M] {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {κ K L : Fin M → ℝ} (hf : IsFedSmoothStronglyConvex f κ K L) : 0 < avgKappa κ :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))
    (Finset.sum_pos (fun i _ ↦ (hf i).κ_pos) Finset.univ_nonempty)

/-- Arithmetic average $\bar{K} = \frac{1}{M} \sum_{i=1}^M K_i$ of local smoothness constants. -/
@[expose]
noncomputable def avgSmooth {M : ℕ} (K : Fin M → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, K i

/-- Definitional expansion of `avgSmooth`. -/
theorem avgSmooth_def {M : ℕ} (K : Fin M → ℝ) :
    avgSmooth K = (M : ℝ)⁻¹ * ∑ i : Fin M, K i := rfl

/-- Positivity of `avgSmooth` when `[NeZero M]` and `[NeZero n]`. -/
theorem avgSmooth_pos {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) : 0 < avgSmooth K :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))
    (Finset.sum_pos (fun i _ ↦ (hf i).K_pos) Finset.univ_nonempty)

/-- Arithmetic average $\bar{L} = \frac{1}{M} \sum_{i=1}^M L_i$ of local Hessian Lipschitz
constants. -/
@[expose]
noncomputable def avgLip {M : ℕ} (L : Fin M → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ i : Fin M, L i

/-- Definitional expansion of `avgLip`. -/
theorem avgLip_def {M : ℕ} (L : Fin M → ℝ) : avgLip L = (M : ℝ)⁻¹ * ∑ i : Fin M, L i := rfl

/-- Nonnegativity of `avgLip`. -/
theorem avgLip_nonneg {M n : ℕ} {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {κ K L : Fin M → ℝ} (hf : IsFedSmoothStronglyConvex f κ K L) : 0 ≤ avgLip L :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun i _ ↦ (hf i).L_nonneg)

/-- Ordering `avgKappa κ ≤ avgSmooth K` in positive dimension `[NeZero n]`. -/
theorem avgKappa_le_avgSmooth {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) : avgKappa κ ≤ avgSmooth K :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hf i).κ_le_K)
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Gradient of `fedCost f` as the arithmetic average of local gradients. -/
theorem hasGradientAt_fedCost {M n : ℕ} {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ i : Fin M, DifferentiableAt ℝ (f i) θ) :
    HasGradientAt (fedCost f) ((M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) θ) θ := by
  have hsum : HasGradientAt (fun x ↦ ∑ i : Fin M, f i x) (∑ i : Fin M, gradient (f i) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_sum] using
      HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hf i).hasGradientAt.hasFDerivAt
  have hfun : fedCost f = fun x ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, f i x := rfl
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  simpa only [map_smul] using hsum.hasFDerivAt.const_mul (M : ℝ)⁻¹

/-- Gradient formula `gradient (fedCost f) θ = (M : ℝ)⁻¹ • ∑ i, gradient (f i) θ`. -/
theorem gradient_fedCost {M n : ℕ} {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ∀ i : Fin M, DifferentiableAt ℝ (f i) θ) :
    gradient (fedCost f) θ = (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) θ :=
  (hasGradientAt_fedCost hf).gradient

/-- Hessian matrix formula
`hessianMat (fedCost f) θ = fedAvgMatrix (fun i ↦ hessianMat (f i) θ)`. -/
theorem hessianMat_fedCost {M n : ℕ} {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i : Fin M, ContDiff ℝ 2 (f i)) (θ : EuclideanSpace ℝ (Fin n)) :
    hessianMat (fedCost f) θ = fedAvgMatrix (fun i ↦ hessianMat (f i) θ) := by
  have hgrad_fun : gradient (fedCost f) = fun x ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) x :=
    funext fun x ↦ gradient_fedCost fun i ↦ (hf i).differentiable (by norm_num) x
  have hdiff_grad : ∀ i : Fin M, DifferentiableAt ℝ (gradient (f i)) θ := fun i ↦
    ((hf i).gradient_right (m := 1) le_rfl).differentiable one_ne_zero θ
  have hop : TauCeti.hessianOperator (fedCost f) θ =
      (M : ℝ)⁻¹ • ∑ i : Fin M, TauCeti.hessianOperator (f i) θ := by
    rw [← TauCeti.fderiv_gradient, hgrad_fun]
    have hsum : HasFDerivAt (fun x ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) x)
        ((M : ℝ)⁻¹ • ∑ i : Fin M, fderiv ℝ (gradient (f i)) θ) θ :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hdiff_grad i).hasFDerivAt).const_smul (M : ℝ)⁻¹
    simpa only [TauCeti.fderiv_gradient] using hsum.fderiv
  ext a b
  rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left, hop, fedAvgMatrix_apply]
  simp only [smul_apply, sum_apply, real_inner_smul_left, sum_inner,
    TauCeti.inner_hessianOperator_left, ← hessianMat_apply]

/-- The global federated cost `fedCost f` inherits `IsLocalSmoothStronglyConvex` with averaged
constants `(avgKappa κ, avgSmooth K, avgLip L)`. -/
theorem IsFedSmoothStronglyConvex.isLocalSmoothStronglyConvex {M n : ℕ} [NeZero M]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) :
    IsLocalSmoothStronglyConvex (fedCost f) (avgKappa κ) (avgSmooth K) (avgLip L) := by
  refine ⟨contDiff_const.mul (ContDiff.sum fun i _ ↦ (hf i).contDiff), avgKappa_pos hf,
    avgLip_nonneg hf, ?_, ?_, ?_⟩
  · intro θ
    rw [hessianMat_fedCost (fun i ↦ (hf i).contDiff) θ, avgKappa_def]
    exact smul_le_fedAvgMatrix fun i ↦ (hf i).hessian_lower θ
  · intro θ
    rw [hessianMat_fedCost (fun i ↦ (hf i).contDiff) θ, avgSmooth_def]
    exact fedAvgMatrix_le_smul_sum fun i ↦ (hf i).hessian_upper θ
  · intro θ θ'
    rw [hessianMat_fedCost (fun i ↦ (hf i).contDiff) θ,
      hessianMat_fedCost (fun i ↦ (hf i).contDiff) θ', avgLip_def]
    calc ‖fedAvgMatrix (fun i ↦ hessianMat (f i) θ) -
            fedAvgMatrix (fun i ↦ hessianMat (f i) θ')‖
        ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖hessianMat (f i) θ - hessianMat (f i) θ'‖ :=
          l2_opNorm_fedAvgMatrix_sub_le _ _
      _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, L i * ‖θ - θ'‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hf i).hessian_lipschitz θ θ')
            (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ = ((M : ℝ)⁻¹ * ∑ i : Fin M, L i) * ‖θ - θ'‖ := by rw [← Finset.sum_mul, mul_assoc]

end StronglyConvexFL

end Papers.arxiv_2202_05800
