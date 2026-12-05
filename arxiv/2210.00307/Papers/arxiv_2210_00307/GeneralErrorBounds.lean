module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2210_00307.Preliminaries

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Primal Error Bound Characterizations for General Lower Semicontinuous Inequalities

This module formalizes the first part of Section 4 (lines 814–1106) of Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`),
establishing primal criteria, modulus formulas, and directional-derivative characterizations of
local error bounds for general proper lower semicontinuous inequalities $\varphi(x) \le 0$ under
first-order Shapiro contact assumptions, under standard Lean axioms.

## Main declarations

- **Local error bounds, modulus, primal excess, and global directional error bounds**:
  `HasLocalErrorBoundWith`, `hasLocalErrorBoundWith_def`, `hasLocalErrorBoundWith_iff`,
  `HasLocalErrorBoundWith.mem_solSet`, `HasLocalErrorBoundWith.pos`, `HasLocalErrorBoundWith.mono`,
  `hasLocalErrorBoundWith_coe_iff`, `HasLocalErrorBoundAt`, `hasLocalErrorBoundAt_def`,
  `hasLocalErrorBoundAt_iff`, `HasLocalErrorBoundAt.mem_solSet`, `localErrorBoundModulus`,
  `localErrorBoundModulus_def`, `localErrorBoundModulus_le_of_hasLocalErrorBoundWith`,
  `hasLocalErrorBoundAt_iff_localErrorBoundModulus_lt_top`, `exists_hasLocalErrorBoundWith_of_lt`,
  `hasLocalErrorBoundWith_of_localErrorBoundModulus_lt`, `hadamardSublevelOne`,
  `hadamardSublevelOne_def`, `mem_hadamardSublevelOne_iff`, `primalExcessAt`, `primalExcessAt_def`,
  `limsup_frontier_eq_iInf_biSup`, `HasGlobalErrorBoundWith`, `hasGlobalErrorBoundWith_def`,
  `hasGlobalErrorBoundWith_iff`.
- **Pointwise directional-derivative characterization of primal excess**:
  `primalExcessAt_le_iff_forall_infEDist_le`.
- **Necessary and sufficient primal excess conditions for local error bounds**:
  `exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_primalExcessAt_le_of_hasLocalErrorBoundAt`,
  `hasLocalErrorBoundWith_eps_of_primalExcessAt_le`,
  `hasLocalErrorBoundWith_of_primalExcessAt_le`,
  `hasLocalErrorBoundAt_of_primalExcessAt_le`.
- **Boundary-limsup characterization and exact local error bound modulus formula**:
  `localErrorBoundModulus_eq_limsup_primalExcessAt`,
  `hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top`.
- **Equivalence criteria and global error bounds of the lower Hadamard derivative**:
  `quadTestFun`, `quadTestFun_def`, `counterexample_theorem_four_three_same_constant`,
  `exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le`,
  `hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le`,
  `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist`,
  `solSet_hadamardLowerDeriv_eq_posTangentConeAt`,
  `exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `counterexample_corollary_four_one_same_constant`,
  `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`.

## Source correspondence

- Equations `\label{3.1}`, and `\label{3.15}`
  (Section 4, lines 819–850 and 1080–1085): `HasLocalErrorBoundWith`, `HasLocalErrorBoundAt`,
  `localErrorBoundModulus`, `hadamardSublevelOne`, `primalExcessAt`,
  `limsup_frontier_eq_iInf_biSup`, `HasGlobalErrorBoundWith`.
- Proposition 4.1 (`\label{proposition:pro5}`, Equation `\label{3.14}`, lines 1026–1063):
  `primalExcessAt_le_iff_forall_infEDist_le`.
- Theorem 4.1 (`\label{theorem:th1}`, lines 843–965):
  `exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_primalExcessAt_le_of_hasLocalErrorBoundAt`,
  `hasLocalErrorBoundWith_eps_of_primalExcessAt_le`,
  `hasLocalErrorBoundWith_of_primalExcessAt_le`,
  `hasLocalErrorBoundAt_of_primalExcessAt_le`.
- Theorem 4.2 (`\label{theorem:th2}`, Equation `\label{3.12}`, lines 972–1015):
  `hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top`,
  `localErrorBoundModulus_eq_limsup_primalExcessAt`.
- Theorem 4.3 (`\label{theorem:th3}`, lines 1070–1077):
  `counterexample_theorem_four_three_same_constant`,
  `exists_ball_primalExcessAt_le_of_hasLocalErrorBoundWith`,
  `exists_ball_primalExcessAt_le_iff_exists_ball_infEDist_le`,
  `hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le`,
  `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball`,
  `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist`.
- Corollary 4.1 (unlabelled corollary after `\label{3.15}`, lines 1090–1105):
  `solSet_hadamardLowerDeriv_eq_posTangentConeAt`,
  `exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `counterexample_corollary_four_one_same_constant`,
  `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`,
  `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`.

## Formalization Notes

- **Fixed-constant sufficiency in Theorem 4.3 and Corollary 4.1(ii)
  (`arXiv:2210.00307v1`, lines 1070–1077 and 1094–1095)**: Theorem 4.3 fixes $\tau > 0$ up front
  and states that local error bound holding with constant $\tau$ is equivalent to the boundary
  excess bound $\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi,
  x)) \le \tau$ on $\mathrm{bd}(\mathbf{S}_\varphi) \cap \mathbf{B}(\bar{x}, \delta)$, and
  Corollary 4.1(ii) similarly asserts equivalence with the global error bound of
  $\varphi'_H(x, \cdot) \le 0$ with the same constant $\tau$. While the forward implication
  `(i) → (ii)` and `(ii) ↔ (iii)` hold with the exact constant $\tau$, the reverse implication
  from Theorem 4.1(ii) yields the constant $(\tau + \varepsilon + \tau\varepsilon) /
  (1 - \varepsilon - \tau\varepsilon) > \tau$, so only $\tau(\mathbf{S}_\varphi, \bar{x}) \le \tau$
  (local error bound for every $\tau' > \tau$, and existential equivalence over $\exists \tau > 0$)
  follows in general. On $\mathbb{X} = \mathbb{R}$, the smooth potential
  $\varphi(x) = x - x^2$ (`quadTestFun`) at $\bar{x} = 0$ with $\tau = 1$ satisfies all standing
  and local assumptions while $\mathbf{d}(x, \mathbf{S}_\varphi) = x > x - x^2$ for every
  $x \in (0, 1/2)$, so constant $\tau = 1$ is not attained on any ball around $0$
  (`counterexample_theorem_four_three_same_constant`,
  `counterexample_corollary_four_one_same_constant`). Both the exact same-$\tau$ forward/pointwise
  equivalences and the sharp reverse statements (for every $\tau' > \tau$, existentially over
  $\tau > 0$, and at the modulus level $\tau(\mathbf{S}_\varphi, \bar{x}) \le \tau$) are proved.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Section 4.1a: Local error bounds, modulus, primal excess, and global error bounds -/

section ErrorBoundDefinitions

/-- Pointwise *local error bound with constant* $\tau > 0$ for the inequality $\varphi(x) \le 0$ at
$\bar{x} \in \mathbf{S}_\varphi$: there exists $\delta > 0$ such that
$\mathrm{infEDist}(x, \mathbf{S}_\varphi) \le \tau [\varphi(x)]_+$ for all
$x \in B(\bar{x}, \delta)$. -/
def HasLocalErrorBoundWith {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) (τ : ℝ) : Prop :=
  xBar ∈ solSet φ ∧ 0 < τ ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
    Metric.infEDist x (solSet φ) ≤ ENNReal.ofReal τ * (φ x).toENNReal

/-- Definitional unfolding of `HasLocalErrorBoundWith`. -/
theorem hasLocalErrorBoundWith_def {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) (τ : ℝ) :
    HasLocalErrorBoundWith φ xBar τ =
      (xBar ∈ solSet φ ∧ 0 < τ ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
        Metric.infEDist x (solSet φ) ≤ ENNReal.ofReal τ * (φ x).toENNReal) := rfl

/-- Logical equivalence unfolding `HasLocalErrorBoundWith`. -/
@[simp, grind =]
theorem hasLocalErrorBoundWith_iff {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ : ℝ} :
    HasLocalErrorBoundWith φ xBar τ ↔
      xBar ∈ solSet φ ∧ 0 < τ ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
        Metric.infEDist x (solSet φ) ≤ ENNReal.ofReal τ * (φ x).toENNReal := Iff.rfl

/-- `HasLocalErrorBoundWith φ xBar τ` implies `xBar ∈ solSet φ`. -/
theorem HasLocalErrorBoundWith.mem_solSet {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ : ℝ} (h : HasLocalErrorBoundWith φ xBar τ) :
    xBar ∈ solSet φ := h.1

/-- `HasLocalErrorBoundWith φ xBar τ` implies `0 < τ`. -/
theorem HasLocalErrorBoundWith.pos {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ : ℝ} (h : HasLocalErrorBoundWith φ xBar τ) :
    0 < τ := h.2.1

/-- Monotonicity of `HasLocalErrorBoundWith` in the error-bound constant `τ ≤ τ'`. -/
theorem HasLocalErrorBoundWith.mono {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ τ' : ℝ}
    (h : HasLocalErrorBoundWith φ xBar τ) (hle : τ ≤ τ') :
    HasLocalErrorBoundWith φ xBar τ' := by
  rcases h with ⟨hxBar, hτ, δ, hδ, hball⟩
  refine ⟨hxBar, hτ.trans_le hle, δ, hδ, fun x hx ↦ (hball x hx).trans ?_⟩
  gcongr

private theorem infEDist_le_ofReal_iff_infDist_le {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Nonempty) {x : X} {r : ℝ} (hr : 0 ≤ r) :
    Metric.infEDist x S ≤ ENNReal.ofReal r ↔ Metric.infDist x S ≤ r := by
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS), ENNReal.ofReal_le_ofReal_iff hr]
  rfl

private theorem toENNReal_coe_real (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

/-- Real-valued characterization of `HasLocalErrorBoundWith` for coerced functions
`x ↦ (φ₀ x : EReal)` on pseudometric spaces in terms of `Metric.infDist` and `max (φ₀ x) 0`. -/
theorem hasLocalErrorBoundWith_coe_iff {X : Type*} [PseudoMetricSpace X]
    {φ₀ : X → ℝ} {xBar : X} {τ : ℝ} :
    HasLocalErrorBoundWith (fun x ↦ (φ₀ x : EReal)) xBar τ ↔
      φ₀ xBar ≤ 0 ∧ 0 < τ ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ,
        Metric.infDist x {z | φ₀ z ≤ 0} ≤ τ * max (φ₀ x) 0 := by
  rw [hasLocalErrorBoundWith_iff]
  have hset : solSet (fun x ↦ (φ₀ x : EReal)) = {z | φ₀ z ≤ 0} := by
    ext z
    simp [mem_solSet_iff]
  rw [hset]
  constructor
  · rintro ⟨hxBar, hτ, δ, hδ, hball⟩
    refine ⟨hxBar, hτ, δ, hδ, fun x hx ↦ ?_⟩
    have hne : ({z : X | φ₀ z ≤ 0}).Nonempty := ⟨xBar, hxBar⟩
    have hofReal : ENNReal.ofReal (φ₀ x) = ENNReal.ofReal (max (φ₀ x) 0) := by
      rcases le_total (φ₀ x) 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    have hbound := hball x hx
    rw [toENNReal_coe_real, hofReal, ← ENNReal.ofReal_mul hτ.le] at hbound
    exact (infEDist_le_ofReal_iff_infDist_le hne (mul_nonneg hτ.le (le_max_right _ _))).mp hbound
  · rintro ⟨hxBar, hτ, δ, hδ, hball⟩
    refine ⟨hxBar, hτ, δ, hδ, fun x hx ↦ ?_⟩
    have hne : ({z : X | φ₀ z ≤ 0}).Nonempty := ⟨xBar, hxBar⟩
    have hofReal : ENNReal.ofReal (φ₀ x) = ENNReal.ofReal (max (φ₀ x) 0) := by
      rcases le_total (φ₀ x) 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    rw [toENNReal_coe_real, hofReal, ← ENNReal.ofReal_mul hτ.le]
    exact (infEDist_le_ofReal_iff_infDist_le hne (mul_nonneg hτ.le (le_max_right _ _))).mpr
      (hball x hx)

/-- Existence of a *local error bound* for $\varphi(x) \le 0$ at $\bar{x} \in \mathbf{S}_\varphi$:
there exists $\tau > 0$ such that `HasLocalErrorBoundWith φ xBar τ` holds. -/
def HasLocalErrorBoundAt {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) : Prop :=
  ∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ

/-- Definitional unfolding of `HasLocalErrorBoundAt`. -/
theorem hasLocalErrorBoundAt_def {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) :
    HasLocalErrorBoundAt φ xBar = (∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ) := rfl

/-- Logical equivalence unfolding `HasLocalErrorBoundAt`. -/
@[simp, grind =]
theorem hasLocalErrorBoundAt_iff {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} :
    HasLocalErrorBoundAt φ xBar ↔ ∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ := Iff.rfl

/-- `HasLocalErrorBoundAt φ xBar` implies `xBar ∈ solSet φ`. -/
theorem HasLocalErrorBoundAt.mem_solSet {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} (h : HasLocalErrorBoundAt φ xBar) :
    xBar ∈ solSet φ := by
  rcases h with ⟨_, _, herr⟩
  exact herr.mem_solSet

/-- The *local error bound modulus* $\tau(\mathbf{S}_\varphi, \bar{x}) \in [0, \infty]$ of
$\varphi(x) \le 0$ at $\bar{x}$, defined as the infimum of $\tau > 0$ for which
`HasLocalErrorBoundWith φ xBar τ` holds (and $\infty$ if none exists). -/
noncomputable def localErrorBoundModulus {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ ∧ q = ENNReal.ofReal τ}

/-- Definitional unfolding of `localErrorBoundModulus`. -/
theorem localErrorBoundModulus_def {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) :
    localErrorBoundModulus φ xBar =
      sInf {q : ℝ≥0∞ | ∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ ∧ q = ENNReal.ofReal τ} :=
  rfl

/-- Any valid local error-bound constant `τ` upper-bounds `localErrorBoundModulus φ xBar`. -/
theorem localErrorBoundModulus_le_of_hasLocalErrorBoundWith {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ : ℝ} (h : HasLocalErrorBoundWith φ xBar τ) :
    localErrorBoundModulus φ xBar ≤ ENNReal.ofReal τ :=
  sInf_le ⟨τ, h.pos, h, rfl⟩

/-- `HasLocalErrorBoundAt φ xBar` holds if and only if `localErrorBoundModulus φ xBar < ⊤`. -/
theorem hasLocalErrorBoundAt_iff_localErrorBoundModulus_lt_top {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} :
    HasLocalErrorBoundAt φ xBar ↔ localErrorBoundModulus φ xBar < ⊤ := by
  rw [hasLocalErrorBoundAt_iff, localErrorBoundModulus_def, sInf_lt_iff]
  constructor
  · rintro ⟨τ, hτ, herr⟩
    exact ⟨ENNReal.ofReal τ, ⟨τ, hτ, herr, rfl⟩, ENNReal.ofReal_lt_top⟩
  · rintro ⟨_, ⟨τ, hτ, herr, rfl⟩, -⟩
    exact ⟨τ, hτ, herr⟩

/-- Strict upper bounds on `localErrorBoundModulus φ xBar` yield a local error-bound constant
strictly below the bound. -/
theorem exists_hasLocalErrorBoundWith_of_lt {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {q : ℝ≥0∞} (hlt : localErrorBoundModulus φ xBar < q) :
    ∃ τ > (0 : ℝ), HasLocalErrorBoundWith φ xBar τ ∧ ENNReal.ofReal τ < q := by
  rw [localErrorBoundModulus_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨_, ⟨τ, hτ, herr, rfl⟩, hq⟩
  exact ⟨τ, hτ, herr, hq⟩

/-- Every real `τ` with `localErrorBoundModulus φ xBar < ENNReal.ofReal τ` is itself a valid local
error-bound constant at `xBar`. -/
theorem hasLocalErrorBoundWith_of_localErrorBoundModulus_lt {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar : X} {τ : ℝ}
    (hlt : localErrorBoundModulus φ xBar < ENNReal.ofReal τ) :
    HasLocalErrorBoundWith φ xBar τ := by
  obtain ⟨τ₀, hτ₀, herr, hlt₀⟩ := exists_hasLocalErrorBoundWith_of_lt hlt
  have hτ_pos : 0 < τ := by
    by_contra hle
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hlt₀
    exact not_lt_zero hlt₀
  exact herr.mono ((ENNReal.ofReal_lt_ofReal_iff hτ_pos).mp hlt₀).le

/-- Unit sublevel set $\varphi'_H(x, \cdot)^{-1}(-\infty, 1] = \{h \in X \mid
\varphi'_H(x; h) \le 1\}$ of the lower Hadamard directional derivative at $x$. -/
def hadamardSublevelOne {X : Type*} [TopologicalSpace X] [Add X] [SMul ℝ X]
    (φ : X → EReal) (x : X) : Set X :=
  {h : X | hadamardLowerDeriv φ x h ≤ 1}

/-- Definitional unfolding of `hadamardSublevelOne`. -/
theorem hadamardSublevelOne_def {X : Type*} [TopologicalSpace X] [Add X] [SMul ℝ X]
    (φ : X → EReal) (x : X) :
    hadamardSublevelOne φ x = {h : X | hadamardLowerDeriv φ x h ≤ 1} := rfl

/-- Membership characterization for `hadamardSublevelOne`. -/
@[simp, grind =]
theorem mem_hadamardSublevelOne_iff {X : Type*} [TopologicalSpace X] [Add X] [SMul ℝ X]
    {φ : X → EReal} {x h : X} :
    h ∈ hadamardSublevelOne φ x ↔ hadamardLowerDeriv φ x h ≤ 1 := Iff.rfl

/-- Pointwise *primal excess*
$\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi, x))$ of the
unit Hadamard directional sublevel set beyond the Bouligand tangent cone of $\mathbf{S}_\varphi$ at
$x$. -/
noncomputable def primalExcessAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (x : X) : ℝ≥0∞ :=
  excess (hadamardSublevelOne φ x) (posTangentConeAt (solSet φ) x)

/-- Definitional unfolding of `primalExcessAt`. -/
theorem primalExcessAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (x : X) :
    primalExcessAt φ x = excess (hadamardSublevelOne φ x) (posTangentConeAt (solSet φ) x) := rfl

/-- Metric-ball $\inf$-$\sup$ representation of the filter `limsup` along `frontier S` at `xBar`:
unconditionally (including when `xBar ∉ frontier S`), `Filter.limsup F (𝓝[frontier S] xBar)` agrees
with `⨅ δ > 0, ⨆ x ∈ frontier S ∩ ball xBar δ, F x`. -/
theorem limsup_frontier_eq_iInf_biSup {X : Type*} [PseudoMetricSpace X]
    (F : X → ℝ≥0∞) (S : Set X) (xBar : X) :
    Filter.limsup F (𝓝[frontier S] xBar) =
      ⨅ δ > (0 : ℝ), ⨆ x ∈ frontier S ∩ Metric.ball xBar δ, F x := by
  rw [Filter.limsup_eq]
  apply le_antisymm
  · refine le_iInf₂ fun δ hδ ↦ sInf_le ?_
    dsimp only [Set.mem_ofPred_eq]
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx_ball hx_fr ↦ ?_⟩
    exact le_biSup F ⟨hx_fr, hx_ball⟩
  · refine le_sInf fun a ha ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at ha
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha
    rcases ha with ⟨δ, hδ, hball⟩
    refine iInf₂_le_of_le δ hδ ?_
    exact iSup₂_le fun x ⟨hx_fr, hx_ball⟩ ↦ hball hx_ball hx_fr

/-- *Global error bound with constant* $\tau > 0$ for an extended-real inequality $\psi(h) \le 0$
across the entire space $X$: $\mathbf{S}_\psi$ is nonempty and
$\mathrm{infEDist}(h, \mathbf{S}_\psi) \le \tau [\psi(h)]_+$ for all $h \in X$. -/
def HasGlobalErrorBoundWith {X : Type*} [PseudoEMetricSpace X]
    (ψ : X → EReal) (τ : ℝ) : Prop :=
  (solSet ψ).Nonempty ∧ 0 < τ ∧ ∀ h : X,
    Metric.infEDist h (solSet ψ) ≤ ENNReal.ofReal τ * (ψ h).toENNReal

/-- Definitional unfolding of `HasGlobalErrorBoundWith`. -/
theorem hasGlobalErrorBoundWith_def {X : Type*} [PseudoEMetricSpace X]
    (ψ : X → EReal) (τ : ℝ) :
    HasGlobalErrorBoundWith ψ τ =
      ((solSet ψ).Nonempty ∧ 0 < τ ∧ ∀ h : X,
        Metric.infEDist h (solSet ψ) ≤ ENNReal.ofReal τ * (ψ h).toENNReal) := rfl

/-- Logical equivalence unfolding `HasGlobalErrorBoundWith`. -/
@[simp, grind =]
theorem hasGlobalErrorBoundWith_iff {X : Type*} [PseudoEMetricSpace X]
    {ψ : X → EReal} {τ : ℝ} :
    HasGlobalErrorBoundWith ψ τ ↔
      (solSet ψ).Nonempty ∧ 0 < τ ∧ ∀ h : X,
        Metric.infEDist h (solSet ψ) ≤ ENNReal.ofReal τ * (ψ h).toENNReal := Iff.rfl

end ErrorBoundDefinitions

/-! ### Section 4.1b: Pointwise directional-derivative characterization of primal excess -/

section PrimalExcessCharacterization

private theorem primalExcessAt_le_ofReal_iff_infDist {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {x : X} (hx : x ∈ closure (solSet φ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    primalExcessAt φ x ≤ ENNReal.ofReal τ ↔
      ∀ h : X, hadamardLowerDeriv φ x h ≤ 1 →
        Metric.infDist h (posTangentConeAt (solSet φ) x) ≤ τ := by
  have hne : (posTangentConeAt (solSet φ) x).Nonempty := ⟨0, zero_mem_tangentConeAt hx⟩
  rw [primalExcessAt_def, excess_le_iff (Or.inr hne)]
  refine ⟨fun H h hh ↦ (infEDist_le_ofReal_iff_infDist_le hne hτ).mp (H h hh),
    fun H h hh ↦ (infEDist_le_ofReal_iff_infDist_le hne hτ).mpr (H h hh)⟩

/-- Positive-homogeneity equivalence between the primal excess bound
$\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^B(\mathbf{S}_\varphi, x)) \le \tau$
and the global directional estimate
$\mathrm{infEDist}(h, \mathbf{T}^B(\mathbf{S}_\varphi, x)) \le \tau [\varphi'_H(x; h)]_+$ for
$\tau > 0$ and $x \in \mathbf{S}_\varphi$. -/
theorem primalExcessAt_le_iff_forall_infEDist_le {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal}
    {τ : ℝ} (hτ : 0 < τ) {x : X} (hx : x ∈ solSet φ) :
    primalExcessAt φ x ≤ ENNReal.ofReal τ ↔
      ∀ h : X, Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤
        ENNReal.ofReal τ * (hadamardLowerDeriv φ x h).toENNReal := by
  have hx_cl : x ∈ closure (solSet φ) := subset_closure hx
  have hne : (posTangentConeAt (solSet φ) x).Nonempty := ⟨0, zero_mem_tangentConeAt hx_cl⟩
  rw [primalExcessAt_le_ofReal_iff_infDist hx_cl hτ.le]
  constructor
  · intro hex h
    rcases le_or_gt (hadamardLowerDeriv φ x h) 0 with hd_le | hd_pos
    · rw [EReal.toENNReal_of_nonpos hd_le, mul_zero]
      have hd_zero : Metric.infDist h (posTangentConeAt (solSet φ) x) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set c : ℝ := (τ + 1) / Metric.infDist h (posTangentConeAt (solSet φ) x)
        have hc : 0 < c := by positivity
        have hch_le : hadamardLowerDeriv φ x (c • h) ≤ 1 := by
          rw [hadamardLowerDeriv_smul_pos hc]
          have hnonpos : (c : EReal) * hadamardLowerDeriv φ x h ≤ 0 :=
            EReal.mul_nonpos_iff.mpr <| Or.inl ⟨EReal.coe_nonneg.mpr hc.le, hd_le⟩
          exact hnonpos.trans zero_le_one
        have hdist_le := hex (c • h) hch_le
        rw [infDist_smul_posTangentConeAt hc hx_cl] at hdist_le
        have hmul : c * Metric.infDist h (posTangentConeAt (solSet φ) x) = τ + 1 :=
          div_mul_cancel₀ (τ + 1) hpos.ne'
        linarith
      simpa using (infEDist_le_ofReal_iff_infDist_le hne le_rfl).mpr hd_zero
    · by_cases htop : hadamardLowerDeriv φ x h = ⊤
      · rw [htop, EReal.toENNReal_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hτ).ne']
        exact le_top
      · have hd_ne_bot : hadamardLowerDeriv φ x h ≠ ⊥ :=
          (EReal.bot_lt_zero.trans hd_pos).ne'
        lift hadamardLowerDeriv φ x h to ℝ using ⟨htop, hd_ne_bot⟩ with r hr
        have hr_pos : 0 < r := EReal.coe_pos.mp hd_pos
        have hscale_le : hadamardLowerDeriv φ x (r⁻¹ • h) ≤ 1 := by
          rw [hadamardLowerDeriv_smul_pos (inv_pos.mpr hr_pos), ← hr, ← EReal.coe_mul,
            inv_mul_cancel₀ hr_pos.ne', EReal.coe_one]
        have hdist := hex (r⁻¹ • h) hscale_le
        rw [infDist_smul_posTangentConeAt (inv_pos.mpr hr_pos) hx_cl,
          inv_mul_le_iff₀ hr_pos, mul_comm r τ] at hdist
        rw [toENNReal_coe_real, ← ENNReal.ofReal_mul hτ.le]
        exact (infEDist_le_ofReal_iff_infDist_le hne (by positivity)).mpr hdist
  · intro Hall h hh
    have hbound := Hall h
    have hle1 : (hadamardLowerDeriv φ x h).toENNReal ≤ 1 :=
      (EReal.toENNReal_le_toENNReal hh).trans_eq
        (by rw [← EReal.coe_one, toENNReal_coe_real, ENNReal.ofReal_one])
    have hbound' : Metric.infEDist h (posTangentConeAt (solSet φ) x) ≤ ENNReal.ofReal τ :=
      hbound.trans ((mul_le_mul_right hle1 (ENNReal.ofReal τ)).trans_eq (mul_one _))
    exact (infEDist_le_ofReal_iff_infDist_le hne hτ.le).mp hbound'

end PrimalExcessCharacterization

/-! ### Section 4.1c: Necessary and sufficient primal conditions for local error bounds -/

section NecessaryAndSufficient

/-- From first-order Shapiro contact of `A` at `x ∈ A`, points `u` near `x` satisfy
`infDist (u - x) (posTangentConeAt A x) ≤ infDist u A + ε * ‖u - x‖`. -/
private theorem exists_ball_infDist_posTangentConeAt_le_infDist_add
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} {x : X} (hsh : HasFirstOrderShapiroContactAt A x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ u ∈ Metric.ball x r,
      Metric.infDist (u - x) (posTangentConeAt A x) ≤ Metric.infDist u A + ε * ‖u - x‖ := by
  rcases hasFirstOrderShapiroContactAt_iff.mp hsh with ⟨_, hxA, H⟩
  obtain ⟨ρ, hρ, hball⟩ := H (ε / 2) (half_pos hε)
  refine ⟨ρ / 3, by positivity, fun u hu ↦ ?_⟩
  have hne : A.Nonempty := ⟨x, hxA⟩
  have hux : ‖u - x‖ < ρ / 3 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
  have hd_ux : Metric.infDist u A ≤ ‖u - x‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxA (x := u)
  refine le_of_forall_pos_le_add fun η' hη' ↦ ?_
  set η : ℝ := min (η' / (1 + ε / 2)) (ρ / 3)
  have hη_pos : 0 < η := lt_min (div_pos hη' (by positivity)) (by positivity)
  have hη_lt : Metric.infDist u A < Metric.infDist u A + η := lt_add_of_pos_right _ hη_pos
  obtain ⟨w, hwA, huw⟩ := (Metric.infDist_lt_iff hne).mp hη_lt
  rw [dist_eq_norm] at huw
  have hwx : ‖w - x‖ < ρ := by
    calc
      ‖w - x‖ ≤ ‖u - w‖ + ‖u - x‖ := by
        calc
          ‖w - x‖ = ‖(u - x) - (u - w)‖ := by congr 1; abel
          _ ≤ ‖u - x‖ + ‖u - w‖ := norm_sub_le _ _
          _ = ‖u - w‖ + ‖u - x‖ := add_comm _ _
      _ < (Metric.infDist u A + η) + ‖u - x‖ := by linarith
      _ ≤ (‖u - x‖ + ρ / 3) + ‖u - x‖ := by linarith [min_le_right (η' / (1 + ε / 2)) (ρ / 3)]
      _ < ρ := by linarith
  have hw_mem : w ∈ A ∩ Metric.ball x ρ :=
    ⟨hwA, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hwx)⟩
  have hx_mem : x ∈ A ∩ Metric.ball x ρ := ⟨hxA, Metric.mem_ball_self hρ⟩
  have hsh_wx := hball w hw_mem x hx_mem
  have htri :
      Metric.infDist (u - x) (posTangentConeAt A x) ≤
        Metric.infDist (w - x) (posTangentConeAt A x) + ‖u - w‖ := by
    simpa [dist_eq_norm] using
      Metric.infDist_le_infDist_add_dist (x := u - x) (y := w - x) (s := posTangentConeAt A x)
  have hwx_bound : ‖w - x‖ ≤ 2 * ‖u - x‖ + η := by
    calc
      ‖w - x‖ ≤ ‖u - w‖ + ‖u - x‖ := by
        calc
          ‖w - x‖ = ‖(u - x) - (u - w)‖ := by congr 1; abel
          _ ≤ ‖u - x‖ + ‖u - w‖ := norm_sub_le _ _
          _ = ‖u - w‖ + ‖u - x‖ := add_comm _ _
      _ ≤ (Metric.infDist u A + η) + ‖u - x‖ := by linarith
      _ ≤ 2 * ‖u - x‖ + η := by linarith
  have hη_prod : (1 + ε / 2) * η ≤ η' := by
    have h1 : η ≤ η' / (1 + ε / 2) := min_le_left _ _
    exact (le_div_iff₀' (by positivity)).mp h1
  calc
    Metric.infDist (u - x) (posTangentConeAt A x)
      ≤ (ε / 2) * ‖w - x‖ + (Metric.infDist u A + η) := by linarith
    _ ≤ (ε / 2) * (2 * ‖u - x‖ + η) + (Metric.infDist u A + η) := by
        gcongr
    _ = Metric.infDist u A + ε * ‖u - x‖ + (1 + ε / 2) * η := by ring
    _ ≤ Metric.infDist u A + ε * ‖u - x‖ + η' := by linarith

/-- Quantitative necessity of the primal excess bound: if $\mathbf{S}_\varphi$ has the Shapiro
first-order contact property around $\bar{x} \in \mathbf{S}_\varphi$ and $\varphi(x) \le 0$ has a
local error bound at $\bar{x}$ with constant $\tau > 0$, then there exists $r > 0$ such that
`primalExcessAt φ x ≤ ENNReal.ofReal τ` for every $x \in \mathbf{S}_\varphi \cap B(\bar{x}, r)$
with $\varphi(x) = 0$. -/
theorem exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    {τ : ℝ} (herr : HasLocalErrorBoundWith φ xBar τ) :
    ∃ r > (0 : ℝ), ∀ x ∈ solSet φ ∩ Metric.ball xBar r,
      φ x = 0 → primalExcessAt φ x ≤ ENNReal.ofReal τ := by
  have hS_ne : (solSet φ).Nonempty := ⟨xBar, hxBar⟩
  rcases hasLocalErrorBoundWith_iff.mp herr with ⟨-, hτ, δ, hδ, hball_err⟩
  rcases hasFirstOrderShapiroContactAround_iff.mp hsh with ⟨-, r₀, hr₀, hball_sh⟩
  refine ⟨min δ r₀, lt_min hδ hr₀, fun x ⟨hxS, hx_ball⟩ hx0 ↦ ?_⟩
  have hx_cl : x ∈ closure (solSet φ) := subset_closure hxS
  have hx_δ : x ∈ Metric.ball xBar δ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_ball).trans_le (min_le_left δ r₀))
  have hx_r₀ : x ∈ Metric.ball xBar r₀ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_ball).trans_le (min_le_right δ r₀))
  have hsh_x : HasFirstOrderShapiroContactAt (solSet φ) x := hball_sh x ⟨hxS, hx_r₀⟩
  rw [primalExcessAt_le_ofReal_iff_infDist hx_cl hτ.le]
  intro h hh_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η : ℝ := ε / (2 * (τ + ‖h‖ + 1))
  have hdenom_pos : 0 < τ + ‖h‖ + 1 := by positivity
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hh_lt : hadamardLowerDeriv φ x h < ((1 + η : ℝ) : EReal) :=
    hh_le.trans_lt (by exact_mod_cast lt_add_of_pos_right (1 : ℝ) hη_pos)
  obtain ⟨t, hSeq, ht_pos, ht_lim, hh_lim, hsec⟩ := exists_seq_lt_of_hadamardLowerDeriv_lt hh_lt
  by_cases hfreq : ∃ᶠ n in atTop, x + t n • hSeq n ∈ solSet φ
  · obtain ⟨ns, hns_mono, hns_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hh_mem : h ∈ posTangentConeAt (solSet φ) x :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨t ∘ ns, hSeq ∘ ns, fun k ↦ ht_pos (ns k), ht_lim.comp hns_mono.tendsto_atTop,
          hh_lim.comp hns_mono.tendsto_atTop, hns_mem⟩
    rw [Metric.infDist_zero_of_mem hh_mem]
    positivity
  · have hev_out : ∀ᶠ n in atTop, x + t n • hSeq n ∉ solSet φ := by
      simpa [Filter.not_frequently] using hfreq
    obtain ⟨r₁, hr₁, hcone_est⟩ :=
      exists_ball_infDist_posTangentConeAt_le_infDist_add hsh_x hη_pos
    set r₂ : ℝ := min r₁ (δ - dist x xBar)
    have hr₂_pos : 0 < r₂ := lt_min hr₁ (sub_pos.mpr (Metric.mem_ball.mp hx_δ))
    have hu_lim : Tendsto (fun n ↦ x + t n • hSeq n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (ht_lim.smul hh_lim)
    have hev_ball : ∀ᶠ n in atTop, x + t n • hSeq n ∈ Metric.ball x r₂ :=
      hu_lim.eventually (Metric.ball_mem_nhds x hr₂_pos)
    have hev_hdist : ∀ᶠ n in atTop, dist h (hSeq n) < ε / 2 := by
      have : Tendsto (fun n ↦ dist h (hSeq n)) atTop (𝓝 (dist h h)) :=
        tendsto_const_nhds.dist hh_lim
      rw [dist_self] at this
      exact this.eventually (Iio_mem_nhds (half_pos hε))
    have hev_hnorm : ∀ᶠ n in atTop, ‖hSeq n‖ < ‖h‖ + 1 :=
      hh_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖h‖))
    obtain ⟨n, hn_out, hn_ball, hn_hdist, hn_hnorm⟩ :=
      (hev_out.and (hev_ball.and (hev_hdist.and hev_hnorm))).exists
    set u : X := x + t n • hSeq n
    have hu_r₁ : u ∈ Metric.ball x r₁ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hn_ball).trans_le (min_le_left _ _))
    have hu_δ : u ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball]
      have h1 : dist u x < δ - dist x xBar :=
        (Metric.mem_ball.mp hn_ball).trans_le (min_le_right _ _)
      linarith [dist_triangle u x xBar]
    have hu_pos : 0 < φ u := not_le.mp fun hle ↦ hn_out (mem_solSet_iff.mpr hle)
    have hn_sec := hsec n
    rw [hx0, sub_zero] at hn_sec
    have hu_ne_top : φ u ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr (ht_pos n))] at hn_sec
      exact not_top_lt hn_sec
    lift φ u to ℝ using ⟨hu_ne_top, hprop.ne_bot u⟩ with val hval
    have hval_pos : 0 < val := EReal.coe_pos.mp hu_pos
    rw [← hval, ← EReal.coe_mul, EReal.coe_lt_coe_iff, inv_mul_lt_iff₀ (ht_pos n)] at hn_sec
    have herr_u := hball_err u hu_δ
    rw [← hval, toENNReal_coe_real, ← ENNReal.ofReal_mul hτ.le] at herr_u
    have hd_u : Metric.infDist u (solSet φ) ≤ τ * val :=
      (infEDist_le_ofReal_iff_infDist_le hS_ne (by positivity)).mp herr_u
    have hcone_u := hcone_est u hu_r₁
    have hsub_u : u - x = t n • hSeq n := add_sub_cancel_left x (t n • hSeq n)
    rw [hsub_u, infDist_smul_posTangentConeAt (ht_pos n) hx_cl, norm_smul,
      Real.norm_of_nonneg (ht_pos n).le] at hcone_u
    have hmul_bound :
        t n * Metric.infDist (hSeq n) (posTangentConeAt (solSet φ) x) ≤
          t n * (τ * (1 + η) + η * ‖hSeq n‖) := by
      have hval_le : τ * val ≤ τ * (t n * (1 + η)) :=
        mul_le_mul_of_nonneg_left hn_sec.le hτ.le
      nlinarith
    have hhSeq_dist :
        Metric.infDist (hSeq n) (posTangentConeAt (solSet φ) x) ≤
          τ * (1 + η) + η * ‖hSeq n‖ :=
      le_of_mul_le_mul_left hmul_bound (ht_pos n)
    have hη_bound : τ * η + η * ‖hSeq n‖ < ε / 2 := by
      have hsum_lt : τ + ‖hSeq n‖ < τ + ‖h‖ + 1 := by linarith
      calc
        τ * η + η * ‖hSeq n‖ = η * (τ + ‖hSeq n‖) := by ring
        _ < η * (τ + ‖h‖ + 1) := mul_lt_mul_of_pos_left hsum_lt hη_pos
        _ = ε / 2 := by
            dsimp [η]
            field_simp [hdenom_pos.ne']
    have htri_h :
        Metric.infDist h (posTangentConeAt (solSet φ) x) ≤
          Metric.infDist (hSeq n) (posTangentConeAt (solSet φ) x) + dist h (hSeq n) :=
      Metric.infDist_le_infDist_add_dist
    linarith

/-- Existential necessity of the primal excess bound: if $\mathbf{S}_\varphi$ has the Shapiro
first-order contact property around $\bar{x} \in \mathbf{S}_\varphi$ and $\varphi(x) \le 0$ has a
local error bound at $\bar{x}$, then there exist $\tau, r \in (0, \infty)$ such that
`primalExcessAt φ x ≤ ENNReal.ofReal τ` for all $x \in \mathbf{S}_\varphi \cap B(\bar{x}, r)$ with
$\varphi(x) = 0$. -/
theorem exists_primalExcessAt_le_of_hasLocalErrorBoundAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hsh : HasFirstOrderShapiroContactAround (solSet φ) xBar)
    (herr : HasLocalErrorBoundAt φ xBar) :
    ∃ τ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ solSet φ ∩ Metric.ball xBar r,
      φ x = 0 → primalExcessAt φ x ≤ ENNReal.ofReal τ := by
  rcases hasLocalErrorBoundAt_iff.mp herr with ⟨τ, hτ, herr_τ⟩
  obtain ⟨r, hr, H⟩ :=
    exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith hprop hxBar hsh herr_τ
  exact ⟨τ, hτ, r, hr, H⟩

/-- Quantitative $\varepsilon$-perturbed sufficiency of the primal excess bound: in a real Banach
space $X$, if $\mathrm{bd}(\mathbf{S}_\varphi) \subseteq \varphi^{-1}(0)$, $\varphi$ has the
epigraphical Shapiro first-order contact property at $\bar{x} \in \mathbf{S}_\varphi$, and
`primalExcessAt φ x ≤ ENNReal.ofReal τ` on $\mathrm{bd}(\mathbf{S}_\varphi) \cap B(\bar{x}, r)$,
then for every $\varepsilon > 0$ with $(1 + \tau)\varepsilon < 1$ the inequality $\varphi(x) \le 0$
has a local error bound at $\bar{x}$ with constant
$(\tau + \varepsilon + \tau\varepsilon) / (1 - \varepsilon - \tau\varepsilon)$. -/
theorem hasLocalErrorBoundWith_eps_of_primalExcessAt_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hex : ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r, primalExcessAt φ x ≤ ENNReal.ofReal τ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : (1 + τ) * ε < 1) :
    HasLocalErrorBoundWith φ xBar ((τ + ε + τ * ε) / (1 - ε - τ * ε)) := by
  set K : ℝ := (τ + ε + τ * ε) / (1 - ε - τ * ε)
  have hdenom : 0 < 1 - ε - τ * ε := by linarith
  have hnum : 0 < τ + ε + τ * ε := by positivity
  have hK_pos : 0 < K := div_pos hnum hdenom
  have hε_le_K : ε ≤ K := by
    rw [le_div_iff₀ hdenom]
    nlinarith [mul_pos hτ hε]
  have hS_cl : IsClosed (solSet φ) := isClosed_solSet_of_lowerSemicontinuous hlsc
  have hS_ne : (solSet φ).Nonempty := ⟨xBar, hxBar⟩
  by_cases hxBar_int : xBar ∈ interior (solSet φ)
  · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxBar_int)
    refine ⟨hxBar, hK_pos, δ, hδ, fun x hx ↦ ?_⟩
    rw [Metric.infEDist_zero_of_mem (hsub hx)]
    exact zero_le
  · have hxBar_fr : xBar ∈ frontier (solSet φ) := by
      rw [frontier, hS_cl.closure_eq]
      exact ⟨hxBar, hxBar_int⟩
    have hxBar_val : φ xBar = 0 := hbd xBar hxBar_fr
    have hxBar_real : (φ xBar).toReal = 0 := by simp [hxBar_val]
    obtain ⟨δ₀, hδ₀, hl1⟩ := exists_strict_l1_of_hasEpiShapiroContactAt hlsc hepi hε
    set δ₁ : ℝ := min δ₀ r
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ hr
    set δ : ℝ := min (δ₁ / 3) (ε * δ₁ / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨hxBar, hK_pos, δ, hδ, fun x hx_ball ↦ ?_⟩
    by_cases hxS : x ∈ solSet φ
    · rw [Metric.infEDist_zero_of_mem hxS]
      exact zero_le
    · by_cases hx_big : (δ₁ : EReal) ≤ φ x
      · have hd_le_δ : Metric.infEDist x (solSet φ) ≤ ENNReal.ofReal δ := by
          calc
            Metric.infEDist x (solSet φ) ≤ edist x xBar := Metric.infEDist_le_edist_of_mem hxBar
            _ = ENNReal.ofReal (dist x xBar) := edist_dist x xBar
            _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hx_ball).le
        have hδ_le_K : δ ≤ K * δ₁ := by
          calc
            δ ≤ ε * δ₁ / 2 := min_le_right _ _
            _ ≤ ε * δ₁ := by linarith [mul_pos hε hδ₁]
            _ ≤ K * δ₁ := mul_le_mul_of_nonneg_right hε_le_K hδ₁.le
        have hδ₁_le_φ : ENNReal.ofReal δ₁ ≤ (φ x).toENNReal := by
          rw [← toENNReal_coe_real]
          exact EReal.toENNReal_le_toENNReal hx_big
        calc
          Metric.infEDist x (solSet φ) ≤ ENNReal.ofReal (K * δ₁) :=
            hd_le_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_K)
          _ = ENNReal.ofReal K * ENNReal.ofReal δ₁ := ENNReal.ofReal_mul hK_pos.le
          _ ≤ ENNReal.ofReal K * (φ x).toENNReal := mul_le_mul_right hδ₁_le_φ _
      · push Not at hx_big
        have hx_pos : 0 < φ x := not_le.mp fun hle ↦ hxS (mem_solSet_iff.mpr hle)
        have hx_ne_top : φ x ≠ ⊤ := (hx_big.trans (EReal.coe_lt_top δ₁)).ne
        lift φ x to ℝ using ⟨hx_ne_top, hprop.ne_bot x⟩ with vx hvx
        have hvx_pos : 0 < vx := EReal.coe_pos.mp hx_pos
        have hvx_lt : vx < δ₁ := EReal.coe_lt_coe_iff.mp hx_big
        rw [toENNReal_coe_real, ← ENNReal.ofReal_mul hK_pos.le]
        refine (infEDist_le_ofReal_iff_infDist_le hS_ne (by positivity)).mpr ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' hdenom]
        set d : ℝ := Metric.infDist x (solSet φ)
        have hd_pos : 0 < d := (hS_cl.notMem_iff_infDist_pos hS_ne).mp hxS
        have hd_lt_δ : d < δ :=
          (Metric.infDist_le_dist_of_mem hxBar).trans_lt (Metric.mem_ball.mp hx_ball)
        set M : ℝ := max (d / δ) ((1 + τ) * ε)
        have hM_lt_one : M < 1 := max_lt ((div_lt_one hδ).mpr hd_lt_δ) hε1
        have hγ_step : ∀ γ : ℝ, M < γ → γ < 1 →
            (γ - ε - τ * ε) * d ≤ (τ + ε + τ * ε) * vx := by
          intro γ hMγ hγ1
          have hγ0 : 0 < γ := (lt_of_lt_of_le (by positivity) (le_max_right _ _)).trans hMγ
          obtain ⟨a, ha_fr, ha_min⟩ :=
            exists_frontier_lt_infDist_and_posTangentConeAt hS_ne hS_cl hγ0 hγ1 hxS
          have ha_lt_d : γ * ‖x - a‖ < d := (lt_min_iff.mp ha_min).1
          have ha_lt_cone : γ * ‖x - a‖ < Metric.infDist (x - a) (posTangentConeAt (solSet φ) a) :=
            (lt_min_iff.mp ha_min).2
          have haS : a ∈ solSet φ := by
            have ha_cl : a ∈ closure (solSet φ) := ha_fr.1
            rwa [hS_cl.closure_eq] at ha_cl
          have hd_lt_γδ : d < γ * δ :=
            (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hMγ)
          have hxa_lt_δ : ‖x - a‖ < δ := by nlinarith
          have ha_lt_δ₁ : dist a xBar < δ₁ := by
            have h1 : dist a x = ‖x - a‖ := by rw [dist_comm, dist_eq_norm]
            have h2 : δ ≤ δ₁ / 3 := min_le_left _ _
            linarith [dist_triangle a x xBar, Metric.mem_ball.mp hx_ball]
          have ha_δ₀ : a ∈ Metric.ball xBar δ₀ :=
            Metric.mem_ball.mpr (ha_lt_δ₁.trans_le (min_le_left δ₀ r))
          have ha_r : a ∈ Metric.ball xBar r :=
            Metric.mem_ball.mpr (ha_lt_δ₁.trans_le (min_le_right δ₀ r))
          have hx_δ₀ : x ∈ Metric.ball xBar δ₀ :=
            Metric.mem_ball.mpr
              ((Metric.mem_ball.mp hx_ball).trans_le ((min_le_left _ _).trans
                ((by linarith : δ₁ / 3 ≤ δ₁).trans (min_le_left δ₀ r))))
          have ha_val : φ a = 0 := hbd a ha_fr
          have ha_real : (φ a).toReal = 0 := by simp [ha_val]
          have hx_epi : (x, vx) ∈ realEpigraph φ := by simp [mem_realEpigraph_iff, ← hvx]
          have ha_epi : (a, (0 : ℝ)) ∈ realEpigraph φ := by simp [mem_realEpigraph_iff, ha_val]
          have hvx_δ₀ : |vx - (φ xBar).toReal| < δ₀ := by
            rw [hxBar_real, sub_zero, abs_of_pos hvx_pos]
            exact hvx_lt.trans_le (min_le_left δ₀ r)
          have ha0_δ₀ : |(0 : ℝ) - (φ xBar).toReal| < δ₀ := by simp [hxBar_real, hδ₀]
          have hsum_pos : 0 < ‖x - a‖ + |vx - 0| := by
            rw [sub_zero, abs_of_pos hvx_pos]
            linarith [norm_nonneg (x - a)]
          obtain ⟨⟨h, α⟩, hp_mem, hp_l1⟩ :=
            hl1 x vx a 0 hx_epi ha_epi hx_δ₀ hvx_δ₀ ha_δ₀ ha0_δ₀ hsum_pos
          have ha_dom : a ∈ effDom φ := solSet_subset_effDom φ haS
          rw [← ha_real,
            posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv hprop.ne_bot ha_dom]
            at hp_mem
          have hhad_le : hadamardLowerDeriv φ a h ≤ (α : EReal) := hp_mem
          have hex_a :=
            (primalExcessAt_le_iff_forall_infEDist_le hτ haS).mp (hex a ⟨ha_fr, ha_r⟩) h
          have htoENN : (hadamardLowerDeriv φ a h).toENNReal ≤ ENNReal.ofReal (max α 0) := by
            have h1 : (hadamardLowerDeriv φ a h).toENNReal ≤ (α : EReal).toENNReal :=
              EReal.toENNReal_le_toENNReal hhad_le
            rw [toENNReal_coe_real] at h1
            rcases le_total α 0 with hle | hge
            · rw [max_eq_right hle, ENNReal.ofReal_zero]
              rwa [ENNReal.ofReal_of_nonpos hle] at h1
            · rwa [max_eq_left hge]
          have hne_Ta : (posTangentConeAt (solSet φ) a).Nonempty :=
            ⟨0, zero_mem_tangentConeAt (subset_closure haS)⟩
          have hd_h_le : Metric.infDist h (posTangentConeAt (solSet φ) a) ≤ τ * max α 0 := by
            refine (infEDist_le_ofReal_iff_infDist_le hne_Ta (by positivity)).mp ?_
            calc
              Metric.infEDist h (posTangentConeAt (solSet φ) a)
                ≤ ENNReal.ofReal τ * ENNReal.ofReal (max α 0) :=
                  hex_a.trans (mul_le_mul_right htoENN _)
              _ = ENNReal.ofReal (τ * max α 0) := (ENNReal.ofReal_mul hτ.le).symm
          have hmax_le : max α 0 ≤ |vx - α| + vx := by
            rcases le_total α 0 with hle | hge
            · rw [max_eq_right hle]
              linarith [abs_nonneg (vx - α)]
            · rw [max_eq_left hge]
              have : α - vx ≤ |vx - α| := by
                rw [abs_sub_comm]
                exact le_abs_self (α - vx)
              linarith
          have htri_cone :
              Metric.infDist (x - a) (posTangentConeAt (solSet φ) a) ≤
                Metric.infDist h (posTangentConeAt (solSet φ) a) + ‖x - a - h‖ := by
            simpa [dist_eq_norm] using
              Metric.infDist_le_infDist_add_dist (x := x - a) (y := h)
                (s := posTangentConeAt (solSet φ) a)
          simp only [sub_zero, abs_of_pos hvx_pos] at hp_l1
          have hl1_a : ‖x - a - h‖ < ε * (‖x - a‖ + vx) := by
            linarith [abs_nonneg (vx - α)]
          have hl1_b : |vx - α| < ε * (‖x - a‖ + vx) := by
            linarith [norm_nonneg (x - a - h)]
          have hγ_pos_diff : 0 < γ - ε - τ * ε := by
            have : (1 + τ) * ε < γ := (le_max_right _ _).trans_lt hMγ
            linarith
          have hd_le_xa : d ≤ ‖x - a‖ := by
            simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem haS (x := x)
          have hxa_est : (γ - ε - τ * ε) * ‖x - a‖ < (τ + ε + τ * ε) * vx := by
            have hτ_prod :
                Metric.infDist h (posTangentConeAt (solSet φ) a) <
                  τ * (ε * (‖x - a‖ + vx) + vx) := by
              calc
                Metric.infDist h (posTangentConeAt (solSet φ) a) ≤ τ * max α 0 := hd_h_le
                _ ≤ τ * (|vx - α| + vx) := mul_le_mul_of_nonneg_left hmax_le hτ.le
                _ < τ * (ε * (‖x - a‖ + vx) + vx) :=
                    mul_lt_mul_of_pos_left (by linarith) hτ
            linarith
          exact (mul_le_mul_of_nonneg_left hd_le_xa hγ_pos_diff.le).trans hxa_est.le
        by_contra hlt_contra
        push Not at hlt_contra
        set gap : ℝ := (1 - ε - τ * ε) * d - (τ + ε + τ * ε) * vx
        have hgap_pos : 0 < gap := sub_pos.mpr hlt_contra
        set γ : ℝ := max ((M + 1) / 2) (1 - gap / (2 * d))
        have hMγ : M < γ := (by linarith : M < (M + 1) / 2).trans_le (le_max_left _ _)
        have hγ1 : γ < 1 := max_lt (by linarith) (sub_lt_self 1 (by positivity))
        have hγ_ge : 1 - gap / (2 * d) ≤ γ := le_max_right _ _
        have hstep := hγ_step γ hMγ hγ1
        have hmul_ge :
            (1 - gap / (2 * d) - ε - τ * ε) * d ≤ (γ - ε - τ * ε) * d :=
          mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
        have hident :
            (1 - gap / (2 * d) - ε - τ * ε) * d = (1 - ε - τ * ε) * d - gap / 2 := by
          field_simp [hd_pos.ne']
          ring
        linarith

/-- Sharp constant-any-$\tau' > \tau$ sufficiency of the primal excess bound: under the boundary
zero-level and epigraphical Shapiro contact hypotheses at $\bar{x} \in \mathbf{S}_\varphi$, if
`primalExcessAt φ x ≤ ENNReal.ofReal τ` holds on $\mathrm{bd}(\mathbf{S}_\varphi) \cap B(\bar{x},
r)$, then `HasLocalErrorBoundWith φ xBar τ'` holds for every $\tau' > \tau$. -/
theorem hasLocalErrorBoundWith_of_primalExcessAt_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hex : ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r, primalExcessAt φ x ≤ ENNReal.ofReal τ)
    {τ' : ℝ} (hτ' : τ < τ') :
    HasLocalErrorBoundWith φ xBar τ' := by
  set ε : ℝ := (τ' - τ) / (2 * (1 + τ) * (1 + τ'))
  have hτ'_pos : 0 < τ' := hτ.trans hτ'
  have h1τ : 0 < 1 + τ := by positivity
  have h1τ' : 0 < 1 + τ' := by positivity
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hτ') (by positivity)
  have hε1 : (1 + τ) * ε < 1 := by
    have heq : (1 + τ) * ε = (τ' - τ) / (2 * (1 + τ')) := by
      dsimp [ε]
      field_simp [h1τ.ne', h1τ'.ne']
    rw [heq, div_lt_one (by positivity)]
    linarith
  have herr_ε :=
    hasLocalErrorBoundWith_eps_of_primalExcessAt_le hprop hlsc hxBar hbd hepi hτ hr hex hε_pos hε1
  refine herr_ε.mono ?_
  have hdenom : 0 < 1 - ε - τ * ε := by linarith
  rw [div_le_iff₀ hdenom]
  have hprod : ε * (1 + τ) * (1 + τ') = (τ' - τ) / 2 := by
    dsimp [ε]
    field_simp [h1τ.ne', h1τ'.ne']
  nlinarith

/-- Existential sufficiency of the primal excess bound: in a real Banach space $X$, if
$\mathrm{bd}(\mathbf{S}_\varphi) \subseteq \varphi^{-1}(0)$, $\varphi$ has the epigraphical Shapiro
first-order contact property at $\bar{x} \in \mathbf{S}_\varphi$, and there exist
$\tau, r \in (0, \infty)$ such that `primalExcessAt φ x ≤ ENNReal.ofReal τ` on
$\mathrm{bd}(\mathbf{S}_\varphi) \cap B(\bar{x}, r)$, then $\varphi(x) \le 0$ has a local error
bound at $\bar{x}$. -/
theorem hasLocalErrorBoundAt_of_primalExcessAt_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {φ : X → EReal} (hprop : VariationalAnalysis.IsProperPotential φ)
    (hlsc : LowerSemicontinuous φ) {xBar : X} (hxBar : xBar ∈ solSet φ)
    (hbd : ∀ x ∈ frontier (solSet φ), φ x = 0)
    (hepi : HasEpiShapiroContactAt φ xBar)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hex : ∀ x ∈ frontier (solSet φ) ∩ Metric.ball xBar r,
      primalExcessAt φ x ≤ ENNReal.ofReal τ) :
    HasLocalErrorBoundAt φ xBar :=
  ⟨τ + 1, by positivity,
    hasLocalErrorBoundWith_of_primalExcessAt_le hprop hlsc hxBar hbd hepi hτ hr hex
      (lt_add_one τ)⟩

end NecessaryAndSufficient


end Papers.arxiv_2210_00307
