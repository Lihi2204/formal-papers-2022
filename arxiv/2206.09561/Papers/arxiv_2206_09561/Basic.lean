module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Isaiah Meyers, "Harmonic
   Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", arXiv:2206.09561,
   https://arxiv.org/abs/2206.09561, DOI: https://doi.org/10.1080/0025570X.2022.2055424.
   Original paper copyright (c) 2022 Sergiy Koshkin, Isaiah Meyers, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Damped Predator-Prey Model: Equilibria, Invariant Regions, and Local Stability

Formalization under standard Lean axioms of the damped predator-prey system
$$\dot{x} = \delta - \alpha x - \beta x y, \qquad \dot{y} = \gamma x y - \sigma y$$
on $\mathbb{R} \times \mathbb{R}$:

1. **Domains, vector field, equilibria, and boundaries**: open/closed first quadrants, invariant
   half-strip $\{0 \le x \le \delta / \alpha,\; y \ge 0\}$, parameter
   $a = \gamma \delta / \sigma - \alpha$, extinction equilibrium $(\delta / \alpha, 0)$, coexistence
   equilibrium $(\sigma / \gamma, a / \beta)$, full equilibrium classification (including
   $\alpha = 0$), and boundary evaluations on the axes and $x = \delta / \alpha$.
2. **Regularity and positive invariance**: $C^\omega$ smoothness, local Lipschitz continuity,
   Fréchet derivative via `ODE.prodMatrixCLM` of `dampedPPJacobian`, and forward invariance on
   `[0, T)`, `[0, T]`, and `[0, \infty)` of the quadrants ($\alpha \ge 0$) and half-strip
   ($\alpha > 0$).
3. **Global forward well-posedness**: global forward existence and uniqueness `dampedPPSol` on
   `closedFirstQuadrant` for $\alpha \ge 0$ and $\beta, \gamma, \delta, \sigma > 0$.
4. **Local stability and instability**: saddle instability of $(\delta / \alpha, 0)$ and local
   asymptotic stability of $(\sigma / \gamma, a / \beta)$ when $\alpha \sigma < \gamma \delta$,
   and local asymptotic stability of $(\delta / \alpha, 0)$ when $\gamma \delta < \alpha \sigma$.
5. **Concrete witnesses**: parameter witnesses for $R > 1$, $R < 1$, and $\alpha = 0$.

## Main declarations

* `openFirstQuadrant`, `closedFirstQuadrant`, `halfStrip`, `dampedPPA`, `dampedPPField`,
  `extinctEquilibrium`, `coexEquilibrium`, `dampedPPJacobian`
* `dampedPPField_eq_zero_iff`, `dampedPPField_eq_zero_of_alpha_zero_iff`,
  `coexEquilibrium_mem_openFirstQuadrant_iff`, `extinctEquilibrium_mem_closedFirstQuadrant`,
  `dampedPPField_xAxis`, `dampedPPField_yAxis`, `dampedPPField_rightEdge`
* `contDiff_dampedPPField`, `locallyLipschitzOn_dampedPPField`, `hasFDerivAt_dampedPPField`
* `isPositivelyInvariant_closedFirstQuadrant`, `isPositivelyInvariant_openFirstQuadrant`,
  `isPositivelyInvariant_halfStrip`
* `existsUnique_globalForwardODESol_dampedPP`, `dampedPPSol`,
  `dampedPPSol_isGlobalForwardODESol`, `dampedPPSol_eq_of_isGlobalForwardODESol`
* `not_isLyapunovStable_extinctEquilibrium`, `isLocallyAsymptoticallyStable_coexEquilibrium`,
  `isLocallyAsymptoticallyStable_extinctEquilibrium`

## Source correspondence

- `main.tex`: Introduction (Eq. (1)), Section 1
  ("Equilibria and invariant regions", lines 78--93), Section 6 ("Bifurcation to predator
  extinction", lines 233--242), and Section 8 ("Plant Growth", line 296, $\alpha = 0$ equilibria).
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2206_09561

/-! ### 1. Domains, Vector Field, Equilibria, and Jacobian Matrix -/

section Definitions

/-- The open first quadrant $\{(x, y) \in \mathbb{R}^2 \mid x > 0,\; y > 0\}$. -/
def openFirstQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

/-- Defining equality for `openFirstQuadrant`. -/
theorem openFirstQuadrant_def : openFirstQuadrant = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := rfl

/-- Membership characterization for `openFirstQuadrant`. -/
@[simp, grind =]
theorem mem_openFirstQuadrant_iff {p : ℝ × ℝ} : p ∈ openFirstQuadrant ↔ 0 < p.1 ∧ 0 < p.2 :=
  Iff.rfl

/-- The closed first quadrant $\{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\; y \ge 0\}$. -/
def closedFirstQuadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Defining equality for `closedFirstQuadrant`. -/
theorem closedFirstQuadrant_def : closedFirstQuadrant = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := rfl

/-- Membership characterization for `closedFirstQuadrant`. -/
@[simp, grind =]
theorem mem_closedFirstQuadrant_iff {p : ℝ × ℝ} : p ∈ closedFirstQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  Iff.rfl

/-- The invariant half-strip $\{(x, y) \in \mathbb{R}^2 \mid 0 \le x \le \delta / \alpha,\;
y \ge 0\}$. -/
def halfStrip (α δ : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ δ / α ∧ 0 ≤ p.2}

/-- Defining equality for `halfStrip`. -/
theorem halfStrip_def (α δ : ℝ) : halfStrip α δ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ δ / α ∧ 0 ≤ p.2} :=
  rfl

/-- Membership characterization for `halfStrip`. -/
@[simp, grind =]
theorem mem_halfStrip_iff {α δ : ℝ} {p : ℝ × ℝ} :
    p ∈ halfStrip α δ ↔ 0 ≤ p.1 ∧ p.1 ≤ δ / α ∧ 0 ≤ p.2 := Iff.rfl

/-- The open first quadrant is a subset of the closed first quadrant. -/
theorem openFirstQuadrant_subset_closedFirstQuadrant : openFirstQuadrant ⊆ closedFirstQuadrant :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩

/-- The invariant half-strip is a subset of the closed first quadrant. -/
theorem halfStrip_subset_closedFirstQuadrant (α δ : ℝ) : halfStrip α δ ⊆ closedFirstQuadrant :=
  fun _ hp ↦ ⟨hp.1, hp.2.2⟩

/-- `openFirstQuadrant` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_openFirstQuadrant : IsOpen openFirstQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

/-- `closedFirstQuadrant` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_closedFirstQuadrant : IsClosed closedFirstQuadrant :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)

/-- `halfStrip α δ` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_halfStrip (α δ : ℝ) : IsClosed (halfStrip α δ) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd))

/-- The effective Lotka-Volterra prey growth parameter $a = \gamma \delta / \sigma - \alpha$. -/
noncomputable def dampedPPA (α γ δ σ : ℝ) : ℝ := γ * δ / σ - α

/-- Defining equality for `dampedPPA`. -/
theorem dampedPPA_def (α γ δ σ : ℝ) : dampedPPA α γ δ σ = γ * δ / σ - α := rfl

/-- Sign characterization of `dampedPPA α γ δ σ > 0` for `σ > 0`. -/
theorem dampedPPA_pos_iff {α γ δ σ : ℝ} (hσ : 0 < σ) : 0 < dampedPPA α γ δ σ ↔ α * σ < γ * δ := by
  rw [dampedPPA_def, sub_pos, lt_div_iff₀ hσ]

/-- Sign characterization of `dampedPPA α γ δ σ ≤ 0` for `σ > 0`. -/
theorem dampedPPA_nonpos_iff {α γ δ σ : ℝ} (hσ : 0 < σ) :
    dampedPPA α γ δ σ ≤ 0 ↔ γ * δ ≤ α * σ := by
  rw [dampedPPA_def, sub_nonpos, div_le_iff₀ hσ]

/-- Sign characterization of `dampedPPA α γ δ σ < 0` for `σ > 0`. -/
theorem dampedPPA_neg_iff {α γ δ σ : ℝ} (hσ : 0 < σ) :
    dampedPPA α γ δ σ < 0 ↔ γ * δ < α * σ := by
  rw [dampedPPA_def, sub_lt_zero, div_lt_iff₀ hσ]

/-- Vector field of the damped predator-prey system:
$(x, y) \mapsto (\delta - \alpha x - \beta x y,\; \gamma x y - \sigma y)$. -/
def dampedPPField (α β γ δ σ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2)

/-- Defining equality for `dampedPPField`. -/
theorem dampedPPField_def (α β γ δ σ : ℝ) :
    dampedPPField α β γ δ σ =
      fun p ↦ (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) := rfl

/-- Pointwise evaluation of `dampedPPField`. -/
@[simp, grind =]
theorem dampedPPField_apply (α β γ δ σ : ℝ) (p : ℝ × ℝ) :
    dampedPPField α β γ δ σ p = (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2) := rfl

/-- Predator-extinction equilibrium $(\delta / \alpha, 0)$ of the damped predator-prey system. -/
noncomputable def extinctEquilibrium (α δ : ℝ) : ℝ × ℝ := (δ / α, 0)

/-- Defining equality for `extinctEquilibrium`. -/
theorem extinctEquilibrium_def (α δ : ℝ) : extinctEquilibrium α δ = (δ / α, 0) := rfl

/-- First coordinate of `extinctEquilibrium`. -/
@[simp, grind =]
theorem extinctEquilibrium_fst (α δ : ℝ) : (extinctEquilibrium α δ).1 = δ / α := rfl

/-- Second coordinate of `extinctEquilibrium`. -/
@[simp, grind =]
theorem extinctEquilibrium_snd (α δ : ℝ) : (extinctEquilibrium α δ).2 = 0 := rfl

/-- Coexistence equilibrium $(\sigma / \gamma, a / \beta)$ where
$a = \gamma \delta / \sigma - \alpha$. -/
noncomputable def coexEquilibrium (α β γ δ σ : ℝ) : ℝ × ℝ := (σ / γ, dampedPPA α γ δ σ / β)

/-- Defining equality for `coexEquilibrium`. -/
theorem coexEquilibrium_def (α β γ δ σ : ℝ) :
    coexEquilibrium α β γ δ σ = (σ / γ, dampedPPA α γ δ σ / β) := rfl

/-- First coordinate of `coexEquilibrium`. -/
@[simp, grind =]
theorem coexEquilibrium_fst (α β γ δ σ : ℝ) : (coexEquilibrium α β γ δ σ).1 = σ / γ := rfl

/-- Second coordinate of `coexEquilibrium`. -/
@[simp, grind =]
theorem coexEquilibrium_snd (α β γ δ σ : ℝ) :
    (coexEquilibrium α β γ δ σ).2 = dampedPPA α γ δ σ / β := rfl

/-- Jacobian matrix of `dampedPPField` at $p = (x, y)$:
$\begin{pmatrix} -\alpha - \beta y & -\beta x \\ \gamma y & \gamma x - \sigma \end{pmatrix}$. -/
def dampedPPJacobian (α β γ σ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -α - β * p.2 else -β * p.1)
    else (if j = 0 then γ * p.2 else γ * p.1 - σ)

/-- Defining equality for `dampedPPJacobian`. -/
theorem dampedPPJacobian_def (α β γ σ : ℝ) (p : ℝ × ℝ) :
    dampedPPJacobian α β γ σ p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -α - β * p.2 else -β * p.1)
      else (if j = 0 then γ * p.2 else γ * p.1 - σ) := rfl

/-- Entrywise evaluation of `dampedPPJacobian`. -/
@[simp, grind =]
theorem dampedPPJacobian_apply (α β γ σ : ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    dampedPPJacobian α β γ σ p i j =
      if i = 0 then (if j = 0 then -α - β * p.2 else -β * p.1)
      else (if j = 0 then γ * p.2 else γ * p.1 - σ) := rfl

end Definitions

/-! ### 2. Equilibria Classification and Boundary Vector Field Evaluations -/

section EquilibriaAndBoundaries

/-- For `α ≠ 0`, `extinctEquilibrium α δ = (δ / α, 0)` is an equilibrium of `dampedPPField`. -/
theorem dampedPPField_extinctEquilibrium {α : ℝ} (hα : α ≠ 0) (β γ δ σ : ℝ) :
    dampedPPField α β γ δ σ (extinctEquilibrium α δ) = 0 := by
  simp only [dampedPPField_apply, extinctEquilibrium_fst, extinctEquilibrium_snd]
  ext <;> simp [mul_div_cancel₀ δ hα]

/-- For `β ≠ 0`, `γ ≠ 0`, and `σ ≠ 0`, `coexEquilibrium α β γ δ σ` is an equilibrium of
`dampedPPField`. -/
theorem dampedPPField_coexEquilibrium (α : ℝ) {β γ : ℝ} (δ : ℝ) {σ : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hσ : σ ≠ 0) :
    dampedPPField α β γ δ σ (coexEquilibrium α β γ δ σ) = 0 := by
  simp only [dampedPPField_apply, coexEquilibrium_fst, coexEquilibrium_snd, dampedPPA_def]
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> field_simp [hβ, hγ, hσ] <;> ring

/-- When `α, β, γ, σ ≠ 0`, the zeros of `dampedPPField` in $\mathbb{R}^2$ are precisely the
extinction equilibrium and the coexistence equilibrium. -/
theorem dampedPPField_eq_zero_iff {α β γ δ σ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hσ : σ ≠ 0) {p : ℝ × ℝ} :
    dampedPPField α β γ δ σ p = 0 ↔
      p = extinctEquilibrium α δ ∨ p = coexEquilibrium α β γ δ σ := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ dampedPPField_extinctEquilibrium hα β γ δ σ)
    (fun h ↦ h ▸ dampedPPField_coexEquilibrium α δ hβ hγ hσ)⟩
  have h1 : δ - α * p.1 - β * p.1 * p.2 = 0 := congrArg Prod.fst hp
  have h2 : (γ * p.1 - σ) * p.2 = 0 := by
    have := congrArg Prod.snd hp; dsimp at this; linarith
  rcases mul_eq_zero.mp h2 with hgp | hy0
  · right
    have hx : p.1 = σ / γ := eq_div_of_mul_eq hγ (by linarith)
    refine Prod.ext hx (eq_div_of_mul_eq hβ ?_)
    rw [hx] at h1; rw [dampedPPA_def]
    have hstep := congrArg (· * (γ / σ)) (show β * p.2 * (σ / γ) = δ - α * (σ / γ) by linarith)
    field_simp [hγ, hσ] at hstep ⊢; linarith
  · left; rw [hy0, mul_zero, sub_zero] at h1
    exact Prod.ext (eq_div_of_mul_eq hα (by linarith)) hy0

/-- When `α = 0` and `β, γ, δ, σ > 0`, the unique equilibrium of `dampedPPField` is
`coexEquilibrium 0 β γ δ σ`. -/
theorem dampedPPField_eq_zero_of_alpha_zero_iff {β γ δ σ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) {p : ℝ × ℝ} :
    dampedPPField 0 β γ δ σ p = 0 ↔ p = coexEquilibrium 0 β γ δ σ := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ dampedPPField_coexEquilibrium 0 δ hβ.ne' hγ.ne' hσ.ne'⟩
  have h1 : δ - β * p.1 * p.2 = 0 := by
    have := congrArg Prod.fst hp; dsimp at this; linarith
  have h2 : (γ * p.1 - σ) * p.2 = 0 := by
    have := congrArg Prod.snd hp; dsimp at this; linarith
  rcases mul_eq_zero.mp h2 with hgp | hy0
  · have hx : p.1 = σ / γ := eq_div_of_mul_eq hγ.ne' (by linarith)
    refine Prod.ext hx (eq_div_of_mul_eq hβ.ne' ?_)
    rw [hx] at h1; rw [dampedPPA_def, sub_zero]
    have hstep := congrArg (· * (γ / σ)) (show β * p.2 * (σ / γ) = δ by linarith)
    field_simp [hγ.ne', hσ.ne'] at hstep ⊢; linarith
  · rw [hy0, mul_zero, sub_zero] at h1; linarith

/-- When `α = 0` and `β, γ, δ, σ > 0`, `coexEquilibrium 0 β γ δ σ` is the unique equilibrium in
`closedFirstQuadrant`. -/
theorem dampedPPField_eq_zero_of_alpha_zero_mem_closedFirstQuadrant_iff {β γ δ σ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) {p : ℝ × ℝ} :
    (p ∈ closedFirstQuadrant ∧ dampedPPField 0 β γ δ σ p = 0) ↔
      p = coexEquilibrium 0 β γ δ σ := by
  constructor
  · exact fun hp ↦ (dampedPPField_eq_zero_of_alpha_zero_iff hβ hγ hδ hσ).mp hp.2
  · rintro rfl
    refine ⟨⟨div_nonneg hσ.le hγ.le, div_nonneg ?_ hβ.le⟩,
      dampedPPField_coexEquilibrium 0 δ hβ.ne' hγ.ne' hσ.ne'⟩
    rw [dampedPPA_def, sub_zero]
    exact div_nonneg (mul_nonneg hγ.le hδ.le) hσ.le

/-- For `β, γ, σ > 0`, `coexEquilibrium α β γ δ σ` lies in the open first quadrant if and only if
`α * σ < γ * δ`. -/
theorem coexEquilibrium_mem_openFirstQuadrant_iff {α β γ δ σ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) :
    coexEquilibrium α β γ δ σ ∈ openFirstQuadrant ↔ α * σ < γ * δ := by
  rw [mem_openFirstQuadrant_iff, coexEquilibrium_fst, coexEquilibrium_snd,
    div_pos_iff_of_pos_right hβ, dampedPPA_pos_iff hσ]
  exact and_iff_right (div_pos hσ hγ)

/-- For `α > 0`, `β, γ, σ > 0`, and `α * σ < γ * δ`, `coexEquilibrium α β γ δ σ` lies in
`halfStrip α δ`. -/
theorem coexEquilibrium_mem_halfStrip {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (hR : α * σ < γ * δ) :
    coexEquilibrium α β γ δ σ ∈ halfStrip α δ := by
  have hopen := (coexEquilibrium_mem_openFirstQuadrant_iff hβ hγ hσ).mpr hR
  refine ⟨hopen.1.le, ?_, hopen.2.le⟩
  rw [coexEquilibrium_fst, div_le_div_iff₀ hγ hα]
  linarith

/-- For `α > 0` and `δ ≥ 0`, `extinctEquilibrium α δ` lies in `closedFirstQuadrant`. -/
theorem extinctEquilibrium_mem_closedFirstQuadrant {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    extinctEquilibrium α δ ∈ closedFirstQuadrant :=
  ⟨div_nonneg hδ hα.le, le_rfl⟩

/-- For `α > 0` and `δ ≥ 0`, `extinctEquilibrium α δ` lies in `halfStrip α δ`. -/
theorem extinctEquilibrium_mem_halfStrip {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    extinctEquilibrium α δ ∈ halfStrip α δ :=
  ⟨div_nonneg hδ hα.le, le_rfl, le_rfl⟩

/-- Restriction of `dampedPPField` to the $x$-axis `(x, 0)`. -/
theorem dampedPPField_xAxis (α β γ δ σ x : ℝ) :
    dampedPPField α β γ δ σ (x, 0) = (δ - α * x, 0) := by
  simp [dampedPPField_apply]

/-- Restriction of `dampedPPField` to the $y$-axis `(0, y)`. -/
theorem dampedPPField_yAxis (α β γ δ σ y : ℝ) :
    dampedPPField α β γ δ σ (0, y) = (δ, -σ * y) := by
  simp [dampedPPField_apply]

/-- Restriction of `dampedPPField` to the right boundary $x = \delta / \alpha$ of
`halfStrip α δ`. -/
theorem dampedPPField_rightEdge {α : ℝ} (hα : α ≠ 0) (β γ δ σ y : ℝ) :
    dampedPPField α β γ δ σ (δ / α, y) = (-(β * δ / α) * y, (γ * δ / α - σ) * y) := by
  rw [dampedPPField_apply]
  ext
  · dsimp; rw [← mul_div_assoc', mul_div_cancel₀ δ hα]; ring
  · dsimp; ring

end EquilibriaAndBoundaries

/-! ### 3. Regularity, Fréchet Derivative, and Positive Invariance -/

section RegularityAndInvariance

/-- `dampedPPField α β γ δ σ` is smooth (`C^n` for every `n : WithTop ℕ∞`, including `C^∞` and
`C^ω`). -/
theorem contDiff_dampedPPField (α β γ δ σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dampedPPField α β γ δ σ) := by
  change ContDiff ℝ n fun p : ℝ × ℝ ↦ (δ - α * p.1 - β * p.1 * p.2, γ * p.1 * p.2 - σ * p.2)
  exact
    ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
      ((contDiff_const.mul contDiff_fst).mul contDiff_snd)).prodMk
      (((contDiff_const.mul contDiff_fst).mul contDiff_snd).sub
        (contDiff_const.mul contDiff_snd))

/-- `dampedPPField α β γ δ σ` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_dampedPPField (α β γ δ σ : ℝ) :
    LocallyLipschitzOn Set.univ (dampedPPField α β γ δ σ) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ :=
    (contDiff_dampedPPField α β γ δ σ (n := 1)).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- The Fréchet derivative of `dampedPPField α β γ δ σ` at `p` is the continuous linear map
induced by `dampedPPJacobian α β γ σ p`. -/
theorem hasFDerivAt_dampedPPField (α β γ δ σ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (dampedPPField α β γ δ σ)
      (ODE.prodMatrixCLM (dampedPPJacobian α β γ σ p)) p := by
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt
  have hprod1 : HasFDerivAt (fun q : ℝ × ℝ ↦ β * q.1 * q.2)
      ((β * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (β • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hf1.const_mul β).fun_mul hf2
  have hprod2 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ * q.1 * q.2)
      ((γ * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (γ • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hf1.const_mul γ).fun_mul hf2
  have hcomp1 : HasFDerivAt (fun q : ℝ × ℝ ↦ δ - α * q.1 - β * q.1 * q.2)
      ((-α - β * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-β * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_const δ p).sub (hf1.const_mul α)).sub hprod1
    rwa [show 0 - α • ContinuousLinearMap.fst ℝ ℝ ℝ -
        ((β * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          p.2 • (β • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        (-α - β * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-β * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring] at h
  have hcomp2 : HasFDerivAt (fun q : ℝ × ℝ ↦ γ * q.1 * q.2 - σ * q.2)
      ((γ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (γ * p.1 - σ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := hprod2.sub (hf2.const_mul σ)
    rwa [show (γ * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (γ • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        σ • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (γ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (γ * p.1 - σ) • ContinuousLinearMap.snd ℝ ℝ ℝ from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring] at h
  have htot := hcomp1.prodMk hcomp2
  rwa [show ((-α - β * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-β * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((γ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (γ * p.1 - σ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ODE.prodMatrixCLM (dampedPPJacobian α β γ σ p) from
    ContinuousLinearMap.ext fun v ↦ by
      simp [ODE.prodMatrixCLM_apply, dampedPPJacobian_apply]] at htot

private lemma mem_nhdsWithin_Ici_of_mem_Ico {s T : ℝ} (hs : s ∈ Ico 0 T) :
    Ico 0 T ∈ 𝓝[Ici s] s :=
  mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
    fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2⟩

private lemma mem_nhdsWithin_Ioo_left_of_pos {T : ℝ} (hT : 0 < T) : Icc 0 T ∈ 𝓝[<] T :=
  mem_of_superset (Ioo_mem_nhdsLT hT) fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩

private lemma mem_closed_of_Ico {v : ℝ × ℝ → ℝ × ℝ} {T : ℝ} {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ K) (hIco : ∀ t ∈ Ico 0 T, p t ∈ K)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (v (p t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, p t ∈ K := fun t ht ↦ by
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rcases ht.1.eq_or_lt with h0 | hT
    · exact h0 ▸ hp0
    · exact hK.mem_of_tendsto ((hp t ⟨ht.1, le_rfl⟩).continuousWithinAt.mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin_Ioo_left_of_pos hT)))
        (mem_of_superset (Ioo_mem_nhdsLT hT) fun s hs ↦ hIco s ⟨hs.1.le, hs.2⟩)
  · exact hIco t ⟨ht.1, ht_lt⟩

private lemma snd_eq_exp_integral_of_hasDerivWithinAt {α β γ δ σ : ℝ}
    {p : ℝ → ℝ × ℝ} {J : Set ℝ} (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hp : ∀ t ∈ J, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) J t)
    {t : ℝ} (ht : t ∈ J) :
    (p t).2 = Real.exp (∫ u in (0 : ℝ)..t, (γ * (p u).1 - σ)) * (p 0).2 := by
  have hx_cont : ContinuousOn (fun u ↦ (p u).1) J := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).continuousWithinAt
  have hg_cont : ContinuousOn (fun u ↦ γ * (p u).1 - σ) J := fun s hs ↦
    (continuousWithinAt_const.mul (hx_cont s hs)).sub continuousWithinAt_const
  have hy_deriv : ∀ s ∈ J,
      HasDerivWithinAt (fun u ↦ (p u).2) ((γ * (p s).1 - σ) • (p s).2) J s := fun s hs ↦ by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd', dampedPPField_apply, smul_eq_mul]; ring
  simpa only [smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg_cont hy_deriv h0 ht

private lemma mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico_core {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ closedFirstQuadrant)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, p t ∈ closedFirstQuadrant := fun t ht ↦ by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hy_nn : ∀ s ∈ Ico 0 T, 0 ≤ (p s).2 := fun s hs ↦ by
    rw [snd_eq_exp_integral_of_hasDerivWithinAt ordConnected_Ico ⟨le_rfl, hT⟩ hp hs]
    exact mul_nonneg (Real.exp_pos _).le hp0.2
  have hw_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ -(p u).1) (-(δ - α * (p s).1 - β * (p s).1 * (p s).2))
        (Ici s) s := fun s hs ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).neg).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_mem_Ico hs)
  have hw_cont : ContinuousOn (fun u ↦ -(p u).1) (Ico 0 T) := fun s hs ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).neg).continuousWithinAt
  have hw_le : -(p t).1 ≤ 0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv
    (neg_nonpos.mpr hp0.1) (fun s hs hgt ↦ by
      have hxs : 0 ≤ -(p s).1 := by linarith
      have h1 : 0 ≤ α * (-(p s).1) := mul_nonneg hα hxs
      have h2 : 0 ≤ β * (-(p s).1) * (p s).2 := mul_nonneg (mul_nonneg hβ hxs) (hy_nn s hs)
      linarith) t ht
  exact ⟨by linarith, hy_nn t ht⟩

/-- Forward invariance of `closedFirstQuadrant` along solutions on `[0, T)`. -/
theorem mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ closedFirstQuadrant)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, p t ∈ closedFirstQuadrant :=
  mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
    fun t ht ↦ (hp t ht).mono Ico_subset_Ici_self

/-- Forward invariance of `closedFirstQuadrant` for `ODE.IsForwardODESolIco`. -/
theorem mem_closedFirstQuadrant_of_isForwardODESolIco {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp₀ : p₀ ∈ closedFirstQuadrant)
    (hp : ODE.IsForwardODESolIco (dampedPPField α β γ δ σ) univ p₀ T p) :
    ∀ t ∈ Ico 0 T, p t ∈ closedFirstQuadrant :=
  mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico_core hα hβ hδ (hp.apply_zero.symm ▸ hp₀)
    fun _ ht ↦ hp.hasDerivWithinAt ht

/-- Forward invariance of `closedFirstQuadrant` along solutions on `[0, T]`. -/
theorem mem_closedFirstQuadrant_of_hasDerivWithinAt_Icc {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ closedFirstQuadrant)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, p t ∈ closedFirstQuadrant :=
  mem_closed_of_Ico isClosed_closedFirstQuadrant hp0
    (mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
      fun s hs ↦ (hp s (Ico_subset_Icc_self hs)).mono Ico_subset_Icc_self) hp

/-- Forward invariance of `closedFirstQuadrant` along solutions on `[0, ∞)`. -/
theorem mem_closedFirstQuadrant_of_hasDerivWithinAt_Ici {α β γ δ σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ closedFirstQuadrant)
    (hp : ∀ t ∈ Ici 0, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ≥ 0, p t ∈ closedFirstQuadrant := fun t ht ↦
  mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico (T := t + 1) hα hβ hδ hp0
    (fun s hs ↦ hp s hs.1) t ⟨ht, by linarith⟩

/-- `closedFirstQuadrant` is positively invariant under `dampedPPField` for `α, β, δ ≥ 0`. -/
theorem isPositivelyInvariant_closedFirstQuadrant {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (γ σ : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ) closedFirstQuadrant :=
  fun _ hp hp0 _ ht ↦ mem_closedFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ hδ hp0 hp.2.2 _ ht

private lemma mem_openFirstQuadrant_of_hasDerivWithinAt_Ico_core {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ openFirstQuadrant)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, p t ∈ openFirstQuadrant := fun t ht ↦ by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hy_pos : ∀ s ∈ Ico 0 T, 0 < (p s).2 := fun s hs ↦ by
    rw [snd_eq_exp_integral_of_hasDerivWithinAt ordConnected_Ico ⟨le_rfl, hT⟩ hp hs]
    exact mul_pos (Real.exp_pos _) hp0.2
  have hw_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ -(p u).1) (-(δ - α * (p s).1 - β * (p s).1 * (p s).2))
        (Ico 0 T) s := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hp s hs)).neg
  have hw_lt : -(p t).1 < 0 := ODE.lt_of_hasDerivWithinAt_neg_of_ge hw_deriv
    (neg_lt_zero.mpr hp0.1) (fun s hs hge ↦ by
      have hxs : 0 ≤ -(p s).1 := by linarith
      have h1 : 0 ≤ α * (-(p s).1) := mul_nonneg hα hxs
      have h2 : 0 ≤ β * (-(p s).1) * (p s).2 :=
        mul_nonneg (mul_nonneg hβ hxs) (hy_pos s hs).le
      linarith) t ht
  exact ⟨by linarith, hy_pos t ht⟩

/-- Forward invariance of `openFirstQuadrant` along solutions on `[0, T)`. -/
theorem mem_openFirstQuadrant_of_hasDerivWithinAt_Ico {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ openFirstQuadrant)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, p t ∈ openFirstQuadrant :=
  mem_openFirstQuadrant_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
    fun t ht ↦ (hp t ht).mono Ico_subset_Ici_self

/-- Forward invariance of `openFirstQuadrant` along solutions on `[0, T]`. -/
theorem mem_openFirstQuadrant_of_hasDerivWithinAt_Icc {α β γ δ σ T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ openFirstQuadrant)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, p t ∈ openFirstQuadrant := fun t ht ↦ by
  have hIco := mem_openFirstQuadrant_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
    fun s hs ↦ (hp s (Ico_subset_Icc_self hs)).mono Ico_subset_Icc_self
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rcases ht.1.eq_or_lt with h0 | hT
    · exact h0 ▸ hp0
    · have hy_pos : 0 < (p t).2 := by
        rw [snd_eq_exp_integral_of_hasDerivWithinAt ordConnected_Icc ⟨le_rfl, hT.le⟩ hp
          ⟨hT.le, le_rfl⟩]
        exact mul_pos (Real.exp_pos _) hp0.2
      have hx_nn : 0 ≤ (p t).1 := (mem_closedFirstQuadrant_of_hasDerivWithinAt_Icc hα hβ hδ.le
        (openFirstQuadrant_subset_closedFirstQuadrant hp0) hp t ⟨hT.le, le_rfl⟩).1
      refine ⟨lt_of_le_of_ne hx_nn fun hzero ↦ ?_, hy_pos⟩
      have hd_fst : HasDerivWithinAt (fun u ↦ (p u).1)
          (δ - α * (p t).1 - β * (p t).1 * (p t).2) (Iic t) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          (hp t ⟨hT.le, le_rfl⟩)).mono_of_mem_nhdsWithin <|
          mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hT))
            fun _ hr ↦ ⟨hr.2.le, hr.1⟩
      have hslope : Tendsto (slope (fun u ↦ (p u).1) t) (𝓝[<] t) (𝓝 δ) := by
        have h1 : Tendsto (slope (fun u ↦ (p u).1) t) (𝓝[<] t)
            (𝓝 (δ - α * (p t).1 - β * (p t).1 * (p t).2)) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hd_fst).mono_left <|
            nhdsWithin_mono t fun _ hr ↦ ⟨le_of_lt hr, ne_of_lt hr⟩
        simpa [← hzero] using h1
      have hnonpos : ∀ᶠ s in 𝓝[<] t, slope (fun u ↦ (p u).1) t s ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hT] with s hs
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos
          (by linarith [(hIco s ⟨hs.1.le, hs.2⟩).1]) (sub_nonpos.mpr hs.2.le)
      linarith [le_of_tendsto hslope hnonpos]
  · exact hIco t ⟨ht.1, ht_lt⟩

/-- Forward invariance of `openFirstQuadrant` along solutions on `[0, ∞)`. -/
theorem mem_openFirstQuadrant_of_hasDerivWithinAt_Ici {α β γ δ σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ openFirstQuadrant)
    (hp : ∀ t ∈ Ici 0, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ≥ 0, p t ∈ openFirstQuadrant := fun t ht ↦
  mem_openFirstQuadrant_of_hasDerivWithinAt_Ico (T := t + 1) hα hβ hδ hp0
    (fun s hs ↦ hp s hs.1) t ⟨ht, by linarith⟩

/-- `openFirstQuadrant` is positively invariant under `dampedPPField` for `α, β ≥ 0` and
`δ > 0`. -/
theorem isPositivelyInvariant_openFirstQuadrant {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) (γ σ : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ) openFirstQuadrant :=
  fun _ hp hp0 _ ht ↦ mem_openFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ hδ hp0 hp.2.2 _ ht

private lemma mem_halfStrip_of_hasDerivWithinAt_Ico_core {α β γ δ σ T : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ halfStrip α δ)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, p t ∈ halfStrip α δ := fun t ht ↦ by
  have hquad := mem_closedFirstQuadrant_of_hasDerivWithinAt_Ico_core hα.le hβ hδ
    (halfStrip_subset_closedFirstQuadrant α δ hp0) hp
  have hx_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ (p u).1) (δ - α * (p s).1 - β * (p s).1 * (p s).2)
        (Ici s) s := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_mem_Ico hs)
  have hx_cont : ContinuousOn (fun u ↦ (p u).1) (Ico 0 T) := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs)).continuousWithinAt
  have hx_le : (p t).1 ≤ δ / α := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hx_cont hx_deriv hp0.2.1
    (fun s hs hgt ↦ by
      have hδα : δ < α * (p s).1 := by rw [mul_comm]; exact (div_lt_iff₀ hα).mp hgt
      have hβxy : 0 ≤ β * (p s).1 * (p s).2 :=
        mul_nonneg (mul_nonneg hβ (hquad s hs).1) (hquad s hs).2
      linarith) t ht
  exact ⟨(hquad t ht).1, hx_le, (hquad t ht).2⟩

/-- Forward invariance of `halfStrip α δ` along solutions on `[0, T)`. -/
theorem mem_halfStrip_of_hasDerivWithinAt_Ico {α β γ δ σ T : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ halfStrip α δ)
    (hp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, p t ∈ halfStrip α δ :=
  mem_halfStrip_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
    fun t ht ↦ (hp t ht).mono Ico_subset_Ici_self

/-- Forward invariance of `halfStrip α δ` along solutions on `[0, T]`. -/
theorem mem_halfStrip_of_hasDerivWithinAt_Icc {α β γ δ σ T : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ halfStrip α δ)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, p t ∈ halfStrip α δ :=
  mem_closed_of_Ico (isClosed_halfStrip α δ) hp0
    (mem_halfStrip_of_hasDerivWithinAt_Ico_core hα hβ hδ hp0
      fun s hs ↦ (hp s (Ico_subset_Icc_self hs)).mono Ico_subset_Icc_self) hp

/-- Forward invariance of `halfStrip α δ` along solutions on `[0, ∞)`. -/
theorem mem_halfStrip_of_hasDerivWithinAt_Ici {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {p : ℝ → ℝ × ℝ} (hp0 : p 0 ∈ halfStrip α δ)
    (hp : ∀ t ∈ Ici 0, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ≥ 0, p t ∈ halfStrip α δ := fun t ht ↦
  mem_halfStrip_of_hasDerivWithinAt_Ico (T := t + 1) hα hβ hδ hp0
    (fun s hs ↦ hp s hs.1) t ⟨ht, by linarith⟩

/-- `halfStrip α δ` is positively invariant under `dampedPPField` for `α > 0` and `β, δ ≥ 0`. -/
theorem isPositivelyInvariant_halfStrip {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (γ σ : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ) (halfStrip α δ) :=
  fun _ hp hp0 _ ht ↦ mem_halfStrip_of_hasDerivWithinAt_Ici hα hβ hδ hp0 hp.2.2 _ ht

end RegularityAndInvariance

/-! ### 4. Global Forward Existence, Uniqueness, and Canonical Solution -/

section GlobalExistence

/-- For `α ≥ 0`, `β, γ, δ, σ > 0`, and any initial state `p₀ ∈ closedFirstQuadrant`, there
exists a unique global forward ODE solution on `[0, ∞)`, and it remains in
`closedFirstQuadrant` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_dampedPP {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p ∧
      (∀ t ≥ 0, p t ∈ closedFirstQuadrant) ∧
      ∀ q : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ q →
          Set.EqOn q p (Set.Ici 0) := by
  have hlip := locallyLipschitzOn_dampedPPField α β γ δ σ
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ p₀) with
    ⟨p, hp, huniq⟩ | ⟨T_max, _, p, _, hp_sol, _, hexit⟩
  · exact ⟨p, hp, fun t ht ↦ isPositivelyInvariant_closedFirstQuadrant hα hβ.le hδ.le γ σ
      p (by simpa [hp.apply_zero] using hp) (hp.apply_zero.symm ▸ hp₀) t ht, huniq⟩
  · exfalso
    have hquad := mem_closedFirstQuadrant_of_isForwardODESolIco hα hβ.le hδ.le hp₀ hp_sol
    let W : ℝ → ℝ := fun t ↦ γ * (p t).1 + β * (p t).2 - γ * δ * t
    let W' : ℝ → ℝ := fun t ↦ -(α * γ * (p t).1 + β * σ * (p t).2)
    have hW_deriv : ∀ s ∈ Ico 0 T_max, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
      have hp_s := hp_sol.hasDerivWithinAt_Ici hs
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        hp_s).const_mul γ
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        hp_s).const_mul β
      have h3 : HasDerivWithinAt (fun t ↦ γ * δ * t) (γ * δ) (Ici s) s := by
        simpa using ((hasDerivAt_id' s).const_mul (γ * δ)).hasDerivWithinAt (s := Ici s)
      refine ((h1.add h2).sub h3).congr_deriv ?_
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', dampedPPField_apply,
        W']; ring
    have hW_cont : ContinuousOn W (Ico 0 T_max) :=
      ((continuousOn_const.mul (continuous_fst.comp_continuousOn hp_sol.continuousOn)).add
        (continuousOn_const.mul (continuous_snd.comp_continuousOn hp_sol.continuousOn))).sub
        (continuousOn_const.mul continuousOn_id)
    have hW_le : ∀ t ∈ Ico 0 T_max, W t ≤ W 0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt
      hW_cont hW_deriv le_rfl (fun s hs _ ↦ by
        have hx := (hquad s hs).1; have hy := (hquad s hs).2
        dsimp [W']; nlinarith [mul_nonneg hα hγ.le, mul_nonneg hβ.le hσ.le])
    let B : ℝ := γ * p₀.1 + β * p₀.2 + γ * δ * T_max
    have hB_eq : W 0 + γ * δ * T_max = B := by dsimp [W, B]; rw [hp_sol.apply_zero]; ring
    let K : Set (ℝ × ℝ) := Icc 0 (B / γ) ×ˢ Icc 0 (B / β)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod isCompact_Icc) (subset_univ K)
    have hWt₀ : γ * (p t₀).1 + β * (p t₀).2 ≤ B := by
      have h1 := hW_le t₀ ht₀
      have h2 := mul_le_mul_of_nonneg_left ht₀.2.le (mul_nonneg hγ.le hδ.le)
      dsimp [W] at h1; linarith [hB_eq]
    have hx_nn := (hquad t₀ ht₀).1; have hy_nn := (hquad t₀ ht₀).2
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨hx_nn, (le_div_iff₀ hγ).mpr (by
        have hβy := mul_nonneg hβ.le hy_nn; nlinarith)⟩,
      ⟨hy_nn, (le_div_iff₀ hβ).mpr (by
        have hγx := mul_nonneg hγ.le hx_nn; nlinarith)⟩⟩

/-- Canonical global forward ODE solution of the damped predator-prey system starting at `p₀`.
When `0 ≤ α`, `0 < β, γ, δ, σ`, and `p₀ ∈ closedFirstQuadrant`, it is the unique global forward
solution on `[0, ∞)`; outside that domain it defaults to the constant curve `fun _ ↦ p₀`. -/
noncomputable def dampedPPSol (α β γ δ σ : ℝ) (p₀ : ℝ × ℝ) : ℝ → ℝ × ℝ := by
  classical
  exact if h : 0 ≤ α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < σ ∧ p₀ ∈ closedFirstQuadrant then
    (existsUnique_globalForwardODESol_dampedPP h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2).choose
  else fun _ ↦ p₀

/-- Defining equality for `dampedPPSol`. -/
theorem dampedPPSol_def (α β γ δ σ : ℝ) (p₀ : ℝ × ℝ) :
    dampedPPSol α β γ δ σ p₀ = by
      classical
      exact if h : 0 ≤ α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < σ ∧ p₀ ∈ closedFirstQuadrant then
        (existsUnique_globalForwardODESol_dampedPP h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2).choose
      else fun _ ↦ p₀ := rfl

/-- `dampedPPSol α β γ δ σ p₀` is a global forward ODE solution on `[0, ∞)` whenever `0 ≤ α`,
`0 < β, γ, δ, σ`, and `p₀ ∈ closedFirstQuadrant`. -/
theorem dampedPPSol_isGlobalForwardODESol {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) :
    ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ (dampedPPSol α β γ δ σ p₀) := by
  classical
  rw [dampedPPSol_def]; split_ifs with h'
  · exact (existsUnique_globalForwardODESol_dampedPP h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1
      h'.2.2.2.2.1 h'.2.2.2.2.2).choose_spec.1
  · exact False.elim (h' ⟨hα, hβ, hγ, hδ, hσ, hp₀⟩)

/-- Uniqueness on `[0, ∞)`: any global forward ODE solution starting at `p₀` coincides with
`dampedPPSol α β γ δ σ p₀` on `[0, ∞)`. -/
theorem dampedPPSol_eq_of_isGlobalForwardODESol {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {q : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant)
    (hq : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ q) :
    Set.EqOn q (dampedPPSol α β γ δ σ p₀) (Set.Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_dampedPPField α β γ δ σ)
    hq (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ hp₀)

/-- Initial condition `dampedPPSol α β γ δ σ p₀ 0 = p₀`. -/
@[simp]
theorem dampedPPSol_apply_zero (α β γ δ σ : ℝ) (p₀ : ℝ × ℝ) :
    dampedPPSol α β γ δ σ p₀ 0 = p₀ := by
  classical
  rw [dampedPPSol_def]; split_ifs with h'
  · exact (existsUnique_globalForwardODESol_dampedPP h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1
      h'.2.2.2.2.1 h'.2.2.2.2.2).choose_spec.1.apply_zero
  · rfl

/-- Right-hand ODE derivative along `dampedPPSol` for `t ≥ 0`. -/
theorem dampedPPSol_hasDerivWithinAt {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (dampedPPSol α β γ δ σ p₀)
      (dampedPPField α β γ δ σ (dampedPPSol α β γ δ σ p₀ t)) (Set.Ici 0) t :=
  (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ hp₀).hasDerivWithinAt ht

/-- Classical ODE derivative along `dampedPPSol` for `t > 0`. -/
theorem dampedPPSol_hasDerivAt {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dampedPPSol α β γ δ σ p₀)
      (dampedPPField α β γ δ σ (dampedPPSol α β γ δ σ p₀ t)) t :=
  (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ hp₀).hasDerivAt ht

/-- Continuity of `dampedPPSol` on `[0, ∞)`. -/
theorem dampedPPSol_continuousOn {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) :
    ContinuousOn (dampedPPSol α β γ δ σ p₀) (Set.Ici 0) :=
  (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ hp₀).continuousOn

/-- Forward invariance of `closedFirstQuadrant` along `dampedPPSol`. -/
theorem dampedPPSol_mem_closedFirstQuadrant {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ closedFirstQuadrant) {t : ℝ} (ht : 0 ≤ t) :
    dampedPPSol α β γ δ σ p₀ t ∈ closedFirstQuadrant :=
  mem_closedFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ.le hδ.le
    (by simpa using hp₀) (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ hp₀).2.2 t ht

/-- Forward invariance of `openFirstQuadrant` along `dampedPPSol`. -/
theorem dampedPPSol_mem_openFirstQuadrant {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ openFirstQuadrant) {t : ℝ} (ht : 0 ≤ t) :
    dampedPPSol α β γ δ σ p₀ t ∈ openFirstQuadrant :=
  mem_openFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ.le hδ (by simpa using hp₀)
    (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀)).2.2 t ht

/-- Forward invariance of `halfStrip α δ` along `dampedPPSol` when `0 < α`. -/
theorem dampedPPSol_mem_halfStrip {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ halfStrip α δ) {t : ℝ} (ht : 0 ≤ t) :
    dampedPPSol α β γ δ σ p₀ t ∈ halfStrip α δ :=
  mem_halfStrip_of_hasDerivWithinAt_Ici hα hβ.le hδ.le (by simpa using hp₀)
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (halfStrip_subset_closedFirstQuadrant α δ hp₀)).2.2 t ht

end GlobalExistence

/-! ### 5. Local Stability and Instability via Jacobian Linearization -/

section LocalStability

/-- Trace of `dampedPPJacobian` at `extinctEquilibrium α δ`. -/
theorem dampedPPJacobian_extinctEquilibrium_trace (α β γ δ σ : ℝ) :
    (dampedPPJacobian α β γ σ (extinctEquilibrium α δ)).trace = -α + (γ * δ / α - σ) := by
  rw [Matrix.trace_fin_two]
  simp only [dampedPPJacobian_apply, extinctEquilibrium_fst, extinctEquilibrium_snd,
    mul_zero, sub_zero, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [mul_div_assoc']

/-- Determinant of `dampedPPJacobian` at `extinctEquilibrium α δ`. -/
theorem dampedPPJacobian_extinctEquilibrium_det {α : ℝ} (hα : α ≠ 0) (β γ δ σ : ℝ) :
    (dampedPPJacobian α β γ σ (extinctEquilibrium α δ)).det = α * σ - γ * δ := by
  rw [Matrix.det_fin_two]
  simp only [dampedPPJacobian_apply, extinctEquilibrium_fst, extinctEquilibrium_snd,
    mul_zero, sub_zero, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hα]; ring

/-- Trace of `dampedPPJacobian` at `coexEquilibrium α β γ δ σ`. -/
theorem dampedPPJacobian_coexEquilibrium_trace (α : ℝ) {β γ : ℝ} (δ : ℝ) {σ : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    (dampedPPJacobian α β γ σ (coexEquilibrium α β γ δ σ)).trace = -(γ * δ / σ) := by
  rw [Matrix.trace_fin_two]
  simp only [dampedPPJacobian_apply, coexEquilibrium_fst, coexEquilibrium_snd, dampedPPA_def,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hβ, hγ]; ring

/-- Determinant of `dampedPPJacobian` at `coexEquilibrium α β γ δ σ`. -/
theorem dampedPPJacobian_coexEquilibrium_det (α : ℝ) {β γ : ℝ} (δ : ℝ) {σ : ℝ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hσ : σ ≠ 0) :
    (dampedPPJacobian α β γ σ (coexEquilibrium α β γ δ σ)).det = γ * δ - α * σ := by
  rw [Matrix.det_fin_two]
  simp only [dampedPPJacobian_apply, coexEquilibrium_fst, coexEquilibrium_snd, dampedPPA_def,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hβ, hγ, hσ]; ring

/-- **Saddle instability of the extinction equilibrium**: when `0 < α` and `α * σ < γ * δ`,
`extinctEquilibrium α δ = (δ / α, 0)` is not Lyapunov stable. -/
theorem not_isLyapunovStable_extinctEquilibrium {α β γ δ σ : ℝ}
    (hα : 0 < α) (hR : α * σ < γ * δ) :
    ¬ ODE.IsLyapunovStable (dampedPPField α β γ δ σ) (extinctEquilibrium α δ) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (dampedPPField_extinctEquilibrium hα.ne' β γ δ σ) (contDiff_dampedPPField α β γ δ σ).contDiffAt
    (hasFDerivAt_dampedPPField α β γ δ σ (extinctEquilibrium α δ))
    (by rw [dampedPPJacobian_extinctEquilibrium_det hα.ne']; linarith)

/-- **Local asymptotic stability of the coexistence equilibrium**: when `β, γ, δ, σ > 0` and
`α * σ < γ * δ`, `coexEquilibrium α β γ δ σ` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_coexEquilibrium {α β γ δ σ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) (hR : α * σ < γ * δ) :
    ODE.IsLocallyAsymptoticallyStable (dampedPPField α β γ δ σ) (coexEquilibrium α β γ δ σ) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (dampedPPField_coexEquilibrium α δ hβ.ne' hγ.ne' hσ.ne')
    (hasFDerivAt_dampedPPField α β γ δ σ (coexEquilibrium α β γ δ σ))
    (by rw [dampedPPJacobian_coexEquilibrium_trace α δ hβ.ne' hγ.ne']
        exact neg_lt_zero.mpr (div_pos (mul_pos hγ hδ) hσ))
    (by rw [dampedPPJacobian_coexEquilibrium_det α δ hβ.ne' hγ.ne' hσ.ne']; linarith)

/-- **Local asymptotic stability of the extinction equilibrium**: in the sub-threshold regime
`γ * δ < α * σ` with `0 < α`, `extinctEquilibrium α δ = (δ / α, 0)` is locally asymptotically
stable. -/
theorem isLocallyAsymptoticallyStable_extinctEquilibrium {α β γ δ σ : ℝ}
    (hα : 0 < α) (hR : γ * δ < α * σ) :
    ODE.IsLocallyAsymptoticallyStable (dampedPPField α β γ δ σ) (extinctEquilibrium α δ) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (dampedPPField_extinctEquilibrium hα.ne' β γ δ σ)
    (hasFDerivAt_dampedPPField α β γ δ σ (extinctEquilibrium α δ))
    (by rw [dampedPPJacobian_extinctEquilibrium_trace]
        have hsub : γ * δ / α - σ < 0 := sub_lt_zero.mpr ((div_lt_iff₀ hα).mpr (by linarith))
        linarith)
    (by rw [dampedPPJacobian_extinctEquilibrium_det hα.ne']; linarith)

end LocalStability

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Coexistence-regime witness** (`α = 1, β = 2, γ = 2, δ = 2, σ = 1`, where $R = 4 > 1$):
joint satisfaction of equilibrium classification, half-strip and quadrant invariance, global
forward solution existence from `(1, 1)`, saddle instability of `(2, 0)`, and local asymptotic
stability of `(1 / 2, 3 / 2)`. -/
theorem witness_coexistence :
    extinctEquilibrium (1 : ℝ) 2 = (2, 0) ∧
    coexEquilibrium (1 : ℝ) 2 2 2 1 = (1 / 2, 3 / 2) ∧
    coexEquilibrium (1 : ℝ) 2 2 2 1 ∈ openFirstQuadrant ∧
    coexEquilibrium (1 : ℝ) 2 2 2 1 ∈ halfStrip 1 2 ∧
    dampedPPField (1 : ℝ) 2 2 2 1 (2, 0) = 0 ∧
    dampedPPField (1 : ℝ) 2 2 2 1 (1 / 2, 3 / 2) = 0 ∧
    ODE.IsPositivelyInvariant (dampedPPField (1 : ℝ) 2 2 2 1) (halfStrip 1 2) ∧
    (ODE.IsGlobalForwardODESol (dampedPPField (1 : ℝ) 2 2 2 1) univ (1, 1)
        (dampedPPSol 1 2 2 2 1 (1, 1)) ∧
      ∀ t ≥ 0, dampedPPSol (1 : ℝ) 2 2 2 1 (1, 1) t ∈ openFirstQuadrant ∩ halfStrip 1 2) ∧
    ¬ ODE.IsLyapunovStable (dampedPPField (1 : ℝ) 2 2 2 1) (2, 0) ∧
    ODE.IsLocallyAsymptoticallyStable (dampedPPField (1 : ℝ) 2 2 2 1) (1 / 2, 3 / 2) := by
  have hext : extinctEquilibrium (1 : ℝ) 2 = (2, 0) := by ext <;> simp [extinctEquilibrium]
  have hcoex : coexEquilibrium (1 : ℝ) 2 2 2 1 = (1 / 2, 3 / 2) := by
    ext <;> simp [coexEquilibrium, dampedPPA]; norm_num
  have hR : (1 : ℝ) * 1 < 2 * 2 := by norm_num
  have hp₀_open : ((1 : ℝ), (1 : ℝ)) ∈ openFirstQuadrant := by norm_num
  have hp₀_strip : ((1 : ℝ), (1 : ℝ)) ∈ halfStrip 1 2 := by norm_num
  refine ⟨hext, hcoex,
    (coexEquilibrium_mem_openFirstQuadrant_iff (by norm_num) (by norm_num) (by norm_num)).mpr hR,
    coexEquilibrium_mem_halfStrip (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR,
    hext ▸ dampedPPField_extinctEquilibrium one_ne_zero 2 2 2 1,
    hcoex ▸ dampedPPField_coexEquilibrium 1 2 (by norm_num) (by norm_num) (by norm_num),
    isPositivelyInvariant_halfStrip (by norm_num) (by norm_num) (by norm_num) 2 1,
    ⟨dampedPPSol_isGlobalForwardODESol zero_le_one (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (openFirstQuadrant_subset_closedFirstQuadrant hp₀_open),
      fun _ ht ↦ ⟨dampedPPSol_mem_openFirstQuadrant zero_le_one (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hp₀_open ht,
        dampedPPSol_mem_halfStrip zero_lt_one (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hp₀_strip ht⟩⟩,
    hext ▸ not_isLyapunovStable_extinctEquilibrium one_pos hR,
    hcoex ▸ isLocallyAsymptoticallyStable_coexEquilibrium
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR⟩

/-- **Extinction-regime witness** (`α = 2, β = 1, γ = 1, δ = 1, σ = 1`, where $R = 1/2 < 1$):
`coexEquilibrium` leaves `closedFirstQuadrant`, `(1 / 2, 0)` is locally asymptotically stable, and
the trajectory from `(1 / 4, 1)` exists globally in `openFirstQuadrant ∩ halfStrip 2 1`. -/
theorem witness_extinction :
    extinctEquilibrium (2 : ℝ) 1 = (1 / 2, 0) ∧
    coexEquilibrium (2 : ℝ) 1 1 1 1 ∉ closedFirstQuadrant ∧
    dampedPPField (2 : ℝ) 1 1 1 1 (1 / 2, 0) = 0 ∧
    (ODE.IsGlobalForwardODESol (dampedPPField (2 : ℝ) 1 1 1 1) univ (1 / 4, 1)
        (dampedPPSol 2 1 1 1 1 (1 / 4, 1)) ∧
      ∀ t ≥ 0, dampedPPSol (2 : ℝ) 1 1 1 1 (1 / 4, 1) t ∈ openFirstQuadrant ∩ halfStrip 2 1) ∧
    ODE.IsLocallyAsymptoticallyStable (dampedPPField (2 : ℝ) 1 1 1 1) (1 / 2, 0) := by
  have hext : extinctEquilibrium (2 : ℝ) 1 = (1 / 2, 0) := rfl
  have hR : (1 : ℝ) * 1 < 2 * 1 := by norm_num
  have hp₀_open : ((1 / 4 : ℝ), (1 : ℝ)) ∈ openFirstQuadrant := by norm_num
  have hp₀_strip : ((1 / 4 : ℝ), (1 : ℝ)) ∈ halfStrip 2 1 := by norm_num
  refine ⟨hext, by simp [coexEquilibrium, dampedPPA],
    hext ▸ dampedPPField_extinctEquilibrium (by norm_num) 1 1 1 1,
    ⟨dampedPPSol_isGlobalForwardODESol (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (openFirstQuadrant_subset_closedFirstQuadrant hp₀_open),
      fun _ ht ↦ ⟨dampedPPSol_mem_openFirstQuadrant (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hp₀_open ht,
        dampedPPSol_mem_halfStrip (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hp₀_strip ht⟩⟩,
    hext ▸ isLocallyAsymptoticallyStable_extinctEquilibrium (by norm_num) hR⟩

/-- **Zero-damping witness** (`α = 0, β = 1, γ = 1, δ = 1, σ = 1`): unique equilibrium `(1, 1)`,
quadrant invariance, global existence from `(1 / 2, 1 / 2)`, and local asymptotic stability of
`(1, 1)`. -/
theorem witness_alpha_zero :
    (∀ p : ℝ × ℝ, dampedPPField (0 : ℝ) 1 1 1 1 p = 0 ↔ p = (1, 1)) ∧
    ODE.IsPositivelyInvariant (dampedPPField (0 : ℝ) 1 1 1 1) openFirstQuadrant ∧
    (ODE.IsGlobalForwardODESol (dampedPPField (0 : ℝ) 1 1 1 1) univ (1 / 2, 1 / 2)
        (dampedPPSol 0 1 1 1 1 (1 / 2, 1 / 2)) ∧
      ∀ t ≥ 0, dampedPPSol (0 : ℝ) 1 1 1 1 (1 / 2, 1 / 2) t ∈ openFirstQuadrant) ∧
    ODE.IsLocallyAsymptoticallyStable (dampedPPField (0 : ℝ) 1 1 1 1) (1, 1) := by
  have hcoex : coexEquilibrium (0 : ℝ) 1 1 1 1 = (1, 1) := by
    ext <;> simp [coexEquilibrium, dampedPPA]
  have hp₀ : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openFirstQuadrant := by norm_num
  have hz : ∀ p : ℝ × ℝ, dampedPPField (0 : ℝ) 1 1 1 1 p = 0 ↔ p = (1, 1) := fun p ↦ by
    simpa [hcoex] using dampedPPField_eq_zero_of_alpha_zero_iff
      (β := 1) (γ := 1) (δ := 1) (σ := 1) one_pos one_pos one_pos one_pos (p := p)
  refine ⟨hz, isPositivelyInvariant_openFirstQuadrant le_rfl zero_le_one one_pos 1 1,
    ⟨dampedPPSol_isGlobalForwardODESol le_rfl one_pos one_pos one_pos one_pos
        (openFirstQuadrant_subset_closedFirstQuadrant hp₀),
      fun _ ht ↦ dampedPPSol_mem_openFirstQuadrant le_rfl one_pos one_pos one_pos one_pos hp₀ ht⟩,
    hcoex ▸ isLocallyAsymptoticallyStable_coexEquilibrium one_pos one_pos one_pos one_pos
      (by norm_num)⟩

end Witnesses

end Papers.arxiv_2206_09561

end
