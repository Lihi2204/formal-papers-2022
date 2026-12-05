module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.Lattice

/-!
# Pasch–Hausdorff Lipschitz Approximation and Narrow Distance on Finite Measures

This module formalizes Appendix A and Appendix B of Yurii Averboukh, *"Stability analysis of mean
field type control system with major agent"* (`arXiv:2212.05736v1`):

1. **Appendix A — Approximation by Lipschitz functions (`namespace Metric`)**:
   moduli of continuity (`Metric.IsModulusOfContinuity`, `Metric.modulusOfContinuity`) on compact
   pseudometric spaces, the Pasch–Hausdorff $l$-Lipschitz infimal convolution
   $$\hat{\phi}_l(w) = \inf_{z \in W} \{\phi(z) + l \, d_W(w, z)\}$$
   (`Metric.lipschitzApprox`, `Metric.lipschitzApproxContinuousMap`), its $l$-Lipschitz regularity,
   preservation of uniform bounds, and uniform approximation error in terms of the modulus of
   continuity.
2. **Appendix B — Distance on the space of finite Borel measures (`namespace MeasureTheory`)**:
   compactness of the unit $l$-Lipschitz ball (`MeasureTheory.unitLipschitzBall`,
   `MeasureTheory.isCompact_unitLipschitzBall`), existence of countable families of finite
   $2^{-l}$-nets (`MeasureTheory.UnitLipschitzNet`, `MeasureTheory.defaultUnitLipschitzNet`), the
   dyadic Lipschitz-net distance (`MeasureTheory.narrowDist`), and proof that it defines a metric
   on `MeasureTheory.FiniteMeasure W` generating the topology of narrow convergence
   (`MeasureTheory.isOpen_iff_narrowDist`, `MeasureTheory.narrowDistMetricSpace`,
   `MeasureTheory.tendsto_narrowDist_iff_tendsto`).

## Main declarations

* `Metric.IsModulusOfContinuity`, `Metric.modulusOfContinuity`,
  `Metric.isModulusOfContinuity_modulusOfContinuity`,
  `Metric.tendsto_modulusOfContinuity_nhdsWithin_zero`:
  modulus of continuity predicate and canonical modulus of continuity on a compact space.
* `Metric.lipschitzApprox`, `Metric.lipschitzApproxContinuousMap`,
  `Metric.lipschitzWith_lipschitzApprox`, `Metric.abs_lipschitzApprox_le`,
  `Metric.abs_sub_lipschitzApprox_le_modulus`, `Metric.abs_sub_lipschitzApprox_le`:
  Pasch–Hausdorff $l$-Lipschitz approximation and its regularity and uniform error bounds.
* `MeasureTheory.unitLipschitzBall`, `MeasureTheory.isCompact_unitLipschitzBall`,
  `MeasureTheory.UnitLipschitzNet`, `MeasureTheory.nonempty_unitLipschitzNet`,
  `MeasureTheory.defaultUnitLipschitzNet`:
  Arzelà–Ascoli compactness of the unit $l$-Lipschitz ball and existence of finite $2^{-l}$-nets.
* `MeasureTheory.narrowDist`, `MeasureTheory.eq_of_narrowDist_eq_zero`,
  `MeasureTheory.narrowDist_eq_zero_iff`, `MeasureTheory.continuous_narrowDist`,
  `MeasureTheory.isOpen_iff_narrowDist`, `MeasureTheory.narrowDistMetricSpace`,
  `MeasureTheory.narrowDistMetricSpace_toTopologicalSpace_eq`,
  `MeasureTheory.tendsto_narrowDist_iff_tendsto`:
  the dyadic Lipschitz-net metric on `FiniteMeasure W` and its topological equivalence with narrow
  convergence.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Appendix A:
  * Equation `(A.1)`:
    `Metric.lipschitzApprox`, `Metric.lipschitzApproxContinuousMap`.
  * Proposition A.1:
    `Metric.lipschitzWith_lipschitzApprox`, `Metric.abs_lipschitzApprox_le`,
    `Metric.abs_sub_lipschitzApprox_le_modulus`, `Metric.abs_sub_lipschitzApprox_le`.
* Appendix B:
  * Finite $2^{-l}$-nets in the compact ball of $l$-Lipschitz functions bounded by $1$:
    `MeasureTheory.unitLipschitzBall`, `MeasureTheory.isCompact_unitLipschitzBall`,
    `MeasureTheory.UnitLipschitzNet`, `MeasureTheory.nonempty_unitLipschitzNet`,
    `MeasureTheory.defaultUnitLipschitzNet`.
  * Equation `(B.1)`:
    `MeasureTheory.narrowDist`.
  * Proposition B.1:
    `MeasureTheory.narrowDist_self`, `MeasureTheory.narrowDist_comm`,
    `MeasureTheory.narrowDist_triangle`, `MeasureTheory.eq_of_narrowDist_eq_zero`,
    `MeasureTheory.narrowDist_eq_zero_iff`, `MeasureTheory.isOpen_iff_narrowDist`,
    `MeasureTheory.narrowDistMetricSpace`,
    `MeasureTheory.narrowDistMetricSpace_toTopologicalSpace_eq`,
    `MeasureTheory.tendsto_narrowDist_iff_tendsto`.

## Formalization Notes

* In `arXiv:2212.05736v1`, Appendix A (`\label{A:prop:Lip}`, lines 613–614), equation `(A.1)`
  writes $\hat{\phi}_l(x) \triangleq \min\{\phi(z) + l d_X(w, z) : z \in X\}$ with $x$ on the
  left-hand side and $X$ in place of $W$, and the displayed error estimate writes
  $|\phi(w) - \hat{\phi}_l(z)| \le 2\omega(2C'/l)$ with $z$ in place of $w$. Both
  `Metric.abs_sub_lipschitzApprox_le_modulus` (giving the sharp factor $1$) and
  `Metric.abs_sub_lipschitzApprox_le` (retaining the factor $2$ from the source) formalize the
  pointwise estimate $|\phi(w) - \hat{\phi}_l(w)|$ at $w \in W$, with $0 < l$ made explicit.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

/-! ### Appendix A: Pasch–Hausdorff Lipschitz Approximation -/

namespace Metric

section PseudoMetricSpace

variable {W : Type*} [PseudoMetricSpace W]

/-- A function `ω : ℝ → ℝ` is a modulus of continuity for `ϕ : W → ℝ` if `|ϕ w - ϕ z| ≤ ω δ`
whenever `0 ≤ δ` and `dist w z ≤ δ`. -/
def IsModulusOfContinuity (ϕ : W → ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ w z : W, dist w z ≤ δ → |ϕ w - ϕ z| ≤ ω δ

theorem isModulusOfContinuity_def (ϕ : W → ℝ) (ω : ℝ → ℝ) :
    IsModulusOfContinuity ϕ ω =
      (∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ w z : W, dist w z ≤ δ → |ϕ w - ϕ z| ≤ ω δ) := rfl

@[grind =]
theorem isModulusOfContinuity_iff {ϕ : W → ℝ} {ω : ℝ → ℝ} :
    IsModulusOfContinuity ϕ ω ↔
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ w z : W, dist w z ≤ δ → |ϕ w - ϕ z| ≤ ω δ := Iff.rfl

/-- The Pasch–Hausdorff $l$-Lipschitz infimal convolution
$\hat{\phi}_l(w) = \inf_{z \in W} (\phi(z) + l \, \mathrm{dist}(w, z))$. -/
noncomputable def lipschitzApprox (l : ℕ) (ϕ : W → ℝ) (w : W) : ℝ :=
  ⨅ z : W, (ϕ z + (l : ℝ) * dist w z)

theorem lipschitzApprox_def (l : ℕ) (ϕ : W → ℝ) :
    lipschitzApprox l ϕ = fun w ↦ ⨅ z : W, (ϕ z + (l : ℝ) * dist w z) := rfl

@[simp, grind =]
theorem lipschitzApprox_apply (l : ℕ) (ϕ : W → ℝ) (w : W) :
    lipschitzApprox l ϕ w = ⨅ z : W, (ϕ z + (l : ℝ) * dist w z) := rfl

private def modulusSet (ϕ : C(W, ℝ)) (δ : ℝ) : Set ℝ :=
  { r : ℝ | ∃ p : W × W, dist p.1 p.2 ≤ δ ∧ r = |ϕ p.1 - ϕ p.2| }

private lemma zero_mem_modulusSet (hW : (Set.univ : Set W).Nonempty) (ϕ : C(W, ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 ∈ modulusSet ϕ δ := by
  obtain ⟨w₀, -⟩ := hW
  exact ⟨(w₀, w₀), by simp [hδ], by simp⟩

/-- The canonical minimal modulus of continuity of a continuous function `ϕ : C(W, ℝ)` on a
pseudometric space `W`, equal to
$\sup \{ |\phi(w) - \phi(z)| : \mathrm{dist}(w, z) \le \delta \}$ when $W$ is nonempty and
$\delta \ge 0$, and $0$ otherwise. -/
noncomputable def modulusOfContinuity (ϕ : C(W, ℝ)) (δ : ℝ) : ℝ :=
  @ite ℝ ((Set.univ : Set W).Nonempty ∧ 0 ≤ δ) (Classical.propDecidable _)
    (sSup { r : ℝ | ∃ p : W × W, dist p.1 p.2 ≤ δ ∧ r = |ϕ p.1 - ϕ p.2| }) 0

theorem modulusOfContinuity_def (ϕ : C(W, ℝ)) (δ : ℝ) :
    modulusOfContinuity ϕ δ =
      @ite ℝ ((Set.univ : Set W).Nonempty ∧ 0 ≤ δ) (Classical.propDecidable _)
        (sSup { r : ℝ | ∃ p : W × W, dist p.1 p.2 ≤ δ ∧ r = |ϕ p.1 - ϕ p.2| }) 0 := rfl

@[simp]
theorem modulusOfContinuity_of_neg {ϕ : C(W, ℝ)} {δ : ℝ} (hδ : δ < 0) :
    modulusOfContinuity ϕ δ = 0 := by
  classical
  rw [modulusOfContinuity_def]
  split_ifs with h
  · linarith [h.2]
  · rfl

end PseudoMetricSpace

section CompactSpace

variable {W : Type*} [PseudoMetricSpace W] [CompactSpace W]

private lemma bddAbove_modulusSet (ϕ : C(W, ℝ)) (δ : ℝ) : BddAbove (modulusSet ϕ δ) := by
  refine ⟨2 * ‖ϕ‖, ?_⟩
  rintro _ ⟨⟨w, z⟩, -, rfl⟩
  calc |ϕ w - ϕ z|
      ≤ |ϕ w| + |ϕ z| := abs_sub _ _
    _ ≤ ‖ϕ‖ + ‖ϕ‖ := add_le_add (ϕ.norm_coe_le_norm w) (ϕ.norm_coe_le_norm z)
    _ = 2 * ‖ϕ‖ := by ring

/-- The canonical modulus of continuity is everywhere nonnegative on a compact space. -/
theorem modulusOfContinuity_nonneg (ϕ : C(W, ℝ)) (δ : ℝ) :
    0 ≤ modulusOfContinuity ϕ δ := by
  classical
  rw [modulusOfContinuity_def]
  split_ifs with h
  · exact le_csSup (bddAbove_modulusSet ϕ δ) (zero_mem_modulusSet h.1 ϕ h.2)
  · exact le_rfl

/-- The canonical modulus of continuity is monotone on `[0, ∞)`. -/
theorem modulusOfContinuity_mono (ϕ : C(W, ℝ)) :
    MonotoneOn (modulusOfContinuity ϕ) (Set.Ici 0) := by
  classical
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  rw [modulusOfContinuity_def, modulusOfContinuity_def]
  by_cases hW : (Set.univ : Set W).Nonempty
  · have h₁ : (Set.univ : Set W).Nonempty ∧ 0 ≤ δ₁ := ⟨hW, hδ₁⟩
    have h₂ : (Set.univ : Set W).Nonempty ∧ 0 ≤ δ₂ := ⟨hW, hδ₂⟩
    simp only [h₁, h₂]
    refine csSup_le_csSup (bddAbove_modulusSet ϕ δ₂) ⟨0, zero_mem_modulusSet hW ϕ hδ₁⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp.trans hle, rfl⟩
  · simp [hW]

/-- `modulusOfContinuity ϕ` satisfies the modulus of continuity bound for `ϕ`. -/
theorem isModulusOfContinuity_modulusOfContinuity (ϕ : C(W, ℝ)) :
    IsModulusOfContinuity ϕ (modulusOfContinuity ϕ) := by
  classical
  intro δ hδ w z hdist
  have hcond : (Set.univ : Set W).Nonempty ∧ 0 ≤ δ := ⟨⟨w, Set.mem_univ w⟩, hδ⟩
  rw [modulusOfContinuity_def]
  simp only [hcond]
  exact le_csSup (bddAbove_modulusSet ϕ δ) ⟨(w, z), hdist, rfl⟩

/-- On a compact pseudometric space, `modulusOfContinuity ϕ δ → 0` as `δ → 0⁺` by Heine–Cantor
uniform continuity. -/
theorem tendsto_modulusOfContinuity_nhdsWithin_zero (ϕ : C(W, ℝ)) :
    Tendsto (modulusOfContinuity ϕ) (𝓝[>] 0) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hunif⟩ :=
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous ϕ.continuous) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusOfContinuity_nonneg ϕ δ),
    modulusOfContinuity_def]
  split_ifs with h
  · refine lt_of_le_of_lt (csSup_le ⟨0, zero_mem_modulusSet h.1 ϕ h.2⟩ ?_) (half_lt_self hε)
    rintro _ ⟨⟨w, z⟩, hwz, rfl⟩
    have hlt : dist w z < δ₀ := lt_of_le_of_lt hwz (lt_trans hδ.2 (half_lt_self hδ₀))
    exact (Real.dist_eq (ϕ w) (ϕ z) ▸ hunif hlt).le
  · exact hε

private lemma exists_min_lipschitzApprox [Nonempty W] {ϕ : W → ℝ} (hϕ : Continuous ϕ)
    (l : ℕ) (w : W) :
    ∃ z₀ : W, lipschitzApprox l ϕ w = ϕ z₀ + (l : ℝ) * dist w z₀ ∧
      ∀ z : W, ϕ z₀ + (l : ℝ) * dist w z₀ ≤ ϕ z + (l : ℝ) * dist w z := by
  let g : W → ℝ := fun z ↦ ϕ z + (l : ℝ) * dist w z
  have hg : Continuous g := hϕ.add (continuous_const.mul (continuous_const.dist continuous_id))
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have hmin : ∀ z : W, g z₀ ≤ g z := fun z ↦ isMinOn_iff.mp hz₀ z (Set.mem_univ z)
  have hbdd : BddBelow (Set.range g) := ⟨g z₀, by rintro _ ⟨z, rfl⟩; exact hmin z⟩
  refine ⟨z₀, ?_, hmin⟩
  exact le_antisymm (ciInf_le hbdd z₀) (le_ciInf hmin)

/-- On a nonempty compact pseudometric space, the infimum defining `lipschitzApprox l ϕ w` is
attained at some `z ∈ W`. -/
theorem exists_lipschitzApprox_eq [Nonempty W] {ϕ : W → ℝ} (hϕ : Continuous ϕ) (l : ℕ) (w : W) :
    ∃ z : W, lipschitzApprox l ϕ w = ϕ z + (l : ℝ) * dist w z := by
  obtain ⟨z₀, hz₀, -⟩ := exists_min_lipschitzApprox hϕ l w
  exact ⟨z₀, hz₀⟩

/-- Pointwise upper bound `lipschitzApprox l ϕ w ≤ ϕ z + l * dist w z` for continuous `ϕ` on a
compact space. -/
theorem lipschitzApprox_le_add_mul_dist {ϕ : W → ℝ} (hϕ : Continuous ϕ) (l : ℕ) (w z : W) :
    lipschitzApprox l ϕ w ≤ ϕ z + (l : ℝ) * dist w z := by
  have : Nonempty W := ⟨w⟩
  obtain ⟨z₀, hz₀, hmin⟩ := exists_min_lipschitzApprox hϕ l w
  exact hz₀.trans_le (hmin z)

/-- Pointwise inequality `lipschitzApprox l ϕ w ≤ ϕ w` for continuous `ϕ` on a compact space. -/
theorem lipschitzApprox_le_self {ϕ : W → ℝ} (hϕ : Continuous ϕ) (l : ℕ) (w : W) :
    lipschitzApprox l ϕ w ≤ ϕ w := by
  simpa using lipschitzApprox_le_add_mul_dist hϕ l w w

/-- For any continuous `ϕ : W → ℝ` on a compact pseudometric space `W` and `l : ℕ`, the
Pasch–Hausdorff approximation `lipschitzApprox l ϕ` is `l`-Lipschitz continuous. -/
theorem lipschitzWith_lipschitzApprox {ϕ : W → ℝ} (hϕ : Continuous ϕ) (l : ℕ) :
    LipschitzWith l (lipschitzApprox l ϕ) := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact LipschitzWith.of_dist_le_mul fun w ↦ isEmptyElim w
  · refine LipschitzWith.of_le_add_mul (l : ℝ≥0) fun w₁ w₂ ↦ ?_
    obtain ⟨z₀, hz₀⟩ := exists_lipschitzApprox_eq hϕ l w₂
    have hle := lipschitzApprox_le_add_mul_dist hϕ l w₁ z₀
    have htri : (l : ℝ) * dist w₁ z₀ ≤ (l : ℝ) * (dist w₁ w₂ + dist w₂ z₀) := by
      gcongr
      exact dist_triangle w₁ w₂ z₀
    push_cast
    linarith

/-- If `ϕ : W → ℝ` is continuous on a compact space `W` and uniformly bounded by `C'`, then
`lipschitzApprox l ϕ` is also uniformly bounded by `C'`. -/
theorem abs_lipschitzApprox_le {ϕ : W → ℝ} (hϕ : Continuous ϕ) {C' : ℝ}
    (hC' : ∀ w, |ϕ w| ≤ C') (l : ℕ) (w : W) :
    |lipschitzApprox l ϕ w| ≤ C' := by
  have : Nonempty W := ⟨w⟩
  obtain ⟨z₀, hz₀⟩ := exists_lipschitzApprox_eq hϕ l w
  have hupper : lipschitzApprox l ϕ w ≤ C' :=
    (lipschitzApprox_le_self hϕ l w).trans ((le_abs_self (ϕ w)).trans (hC' w))
  have hlower : -C' ≤ lipschitzApprox l ϕ w := by
    have h1 : -C' ≤ ϕ z₀ := neg_le_of_abs_le (hC' z₀)
    have h2 : 0 ≤ (l : ℝ) * dist w z₀ := by positivity
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Sharp uniform approximation error for the Pasch–Hausdorff $l$-Lipschitz envelope on a compact
space: if `|ϕ| ≤ C'`, `ω` is a modulus of continuity for `ϕ`, and `0 < l`, then
`|ϕ w - lipschitzApprox l ϕ w| ≤ ω (2 * C' / l)`. -/
theorem abs_sub_lipschitzApprox_le_modulus {ϕ : W → ℝ} (hϕ : Continuous ϕ) {C' : ℝ}
    (hC' : ∀ w, |ϕ w| ≤ C') {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ϕ ω)
    {l : ℕ} (hl : 0 < l) (w : W) :
    |ϕ w - lipschitzApprox l ϕ w| ≤ ω (2 * C' / l) := by
  have : Nonempty W := ⟨w⟩
  obtain ⟨z₀, hz₀⟩ := exists_lipschitzApprox_eq hϕ l w
  have hC'_nonneg : 0 ≤ C' := (abs_nonneg (ϕ w)).trans (hC' w)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hle_self : lipschitzApprox l ϕ w ≤ ϕ w := lipschitzApprox_le_self hϕ l w
  have hmul_dist : (l : ℝ) * dist w z₀ ≤ 2 * C' := by
    have hw : ϕ w ≤ C' := (le_abs_self _).trans (hC' w)
    have hz : -C' ≤ ϕ z₀ := neg_le_of_abs_le (hC' z₀)
    linarith
  have hdist : dist w z₀ ≤ 2 * C' / (l : ℝ) := (le_div_iff₀' hl_pos).mpr hmul_dist
  have hmod : |ϕ w - ϕ z₀| ≤ ω (2 * C' / (l : ℝ)) := hω (by positivity) w z₀ hdist
  rw [abs_of_nonneg (sub_nonneg.mpr hle_self)]
  have h2 : 0 ≤ (l : ℝ) * dist w z₀ := by positivity
  have h3 : ϕ w - ϕ z₀ ≤ |ϕ w - ϕ z₀| := le_abs_self _
  linarith

/-- Uniform approximation error for the Pasch–Hausdorff $l$-Lipschitz envelope with the factor `2`
from the source statement: if `|ϕ| ≤ C'`, `ω` is a modulus of continuity for `ϕ`, and `0 < l`,
then `|ϕ w - lipschitzApprox l ϕ w| ≤ 2 * ω (2 * C' / l)`. -/
theorem abs_sub_lipschitzApprox_le {ϕ : W → ℝ} (hϕ : Continuous ϕ) {C' : ℝ}
    (hC' : ∀ w, |ϕ w| ≤ C') {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ϕ ω)
    {l : ℕ} (hl : 0 < l) (w : W) :
    |ϕ w - lipschitzApprox l ϕ w| ≤ 2 * ω (2 * C' / l) := by
  have h1 := abs_sub_lipschitzApprox_le_modulus hϕ hC' hω hl w
  have hC'_nonneg : 0 ≤ C' := (abs_nonneg (ϕ w)).trans (hC' w)
  have hδ : 0 ≤ 2 * C' / (l : ℝ) := by positivity
  have hω_nonneg : 0 ≤ ω (2 * C' / (l : ℝ)) := by
    simpa using hω hδ w w (by simp [hδ])
  linarith

/-- The Pasch–Hausdorff $l$-Lipschitz approximation bundled as a continuous map `C(W, ℝ)`. -/
noncomputable def lipschitzApproxContinuousMap (l : ℕ) (ϕ : C(W, ℝ)) : C(W, ℝ) :=
  ⟨lipschitzApprox l ϕ, (lipschitzWith_lipschitzApprox ϕ.continuous l).continuous⟩

theorem lipschitzApproxContinuousMap_def (l : ℕ) (ϕ : C(W, ℝ)) :
    lipschitzApproxContinuousMap l ϕ =
      ⟨lipschitzApprox l ϕ, (lipschitzWith_lipschitzApprox ϕ.continuous l).continuous⟩ := rfl

@[simp, grind =]
theorem lipschitzApproxContinuousMap_apply (l : ℕ) (ϕ : C(W, ℝ)) (w : W) :
    lipschitzApproxContinuousMap l ϕ w = lipschitzApprox l ϕ w := rfl

/-- `lipschitzApproxContinuousMap l ϕ` is `l`-Lipschitz continuous. -/
theorem lipschitzWith_lipschitzApproxContinuousMap (l : ℕ) (ϕ : C(W, ℝ)) :
    LipschitzWith l (lipschitzApproxContinuousMap l ϕ) :=
  lipschitzWith_lipschitzApprox ϕ.continuous l

/-- The supremum norm of `lipschitzApproxContinuousMap l ϕ` does not exceed `‖ϕ‖`. -/
theorem norm_lipschitzApproxContinuousMap_le (l : ℕ) (ϕ : C(W, ℝ)) :
    ‖lipschitzApproxContinuousMap l ϕ‖ ≤ ‖ϕ‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg ϕ)).mpr fun w ↦
    abs_lipschitzApprox_le ϕ.continuous (fun z ↦ ϕ.norm_coe_le_norm z) l w

end CompactSpace

end Metric

/-! ### Appendix B: Dyadic Lipschitz-Net Distance on Finite Borel Measures -/

namespace MeasureTheory

section UnitLipschitzBall

/-- The subset of `C(W, ℝ)` consisting of `l`-Lipschitz continuous functions uniformly bounded
by `1`. -/
def unitLipschitzBall (W : Type*) [PseudoMetricSpace W] (l : ℕ) : Set C(W, ℝ) :=
  { ν : C(W, ℝ) | LipschitzWith l ν ∧ ∀ w, |ν w| ≤ 1 }

theorem unitLipschitzBall_def (W : Type*) [PseudoMetricSpace W] (l : ℕ) :
    unitLipschitzBall W l = { ν : C(W, ℝ) | LipschitzWith l ν ∧ ∀ w, |ν w| ≤ 1 } := rfl

@[simp, grind =]
theorem mem_unitLipschitzBall_iff {W : Type*} [PseudoMetricSpace W] {l : ℕ} {ν : C(W, ℝ)} :
    ν ∈ unitLipschitzBall W l ↔ LipschitzWith l ν ∧ ∀ w, |ν w| ≤ 1 := Iff.rfl

/-- The zero continuous map belongs to `unitLipschitzBall W l` for every `l : ℕ`. -/
theorem zero_mem_unitLipschitzBall {W : Type*} [PseudoMetricSpace W] (l : ℕ) :
    (0 : C(W, ℝ)) ∈ unitLipschitzBall W l :=
  ⟨(LipschitzWith.const 0).weaken zero_le, fun _ ↦ by simp⟩

/-- On a compact pseudometric space `W`, `unitLipschitzBall W l` is closed in `C(W, ℝ)`. -/
theorem isClosed_unitLipschitzBall {W : Type*} [PseudoMetricSpace W] [CompactSpace W] (l : ℕ) :
    IsClosed (unitLipschitzBall W l) := by
  have heval : ∀ w : W, Continuous (fun ν : C(W, ℝ) ↦ ν w) := fun w ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa using ContinuousMap.dist_apply_le_dist w (f := f) (g := g)).continuous
  have hset : unitLipschitzBall W l =
      (⋂ (w₁ : W) (w₂ : W), { ν : C(W, ℝ) | dist (ν w₁) (ν w₂) ≤ (l : ℝ) * dist w₁ w₂ }) ∩
        ⋂ w : W, { ν : C(W, ℝ) | |ν w| ≤ 1 } := by
    ext ν
    simp only [mem_unitLipschitzBall_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      lipschitzWith_iff_dist_le_mul, NNReal.coe_natCast]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun w₁ ↦ isClosed_iInter fun w₂ ↦
      isClosed_le ((heval w₁).dist (heval w₂)) continuous_const
  · exact isClosed_iInter fun w ↦ isClosed_le (heval w).abs continuous_const

/-- By the Arzelà–Ascoli theorem, `unitLipschitzBall W l` is a compact subset of `C(W, ℝ)`
whenever `W` is compact. -/
theorem isCompact_unitLipschitzBall {W : Type*} [PseudoMetricSpace W] [CompactSpace W] (l : ℕ) :
    IsCompact (unitLipschitzBall W l) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact W ℝ
  let A : Set (W →ᵇ ℝ) := e.symm ⁻¹' unitLipschitzBall W l
  have hclosedA : IsClosed A := (isClosed_unitLipschitzBall l).preimage e.symm.continuous
  have hin : ∀ (f : W →ᵇ ℝ) (w : W), f ∈ A → f w ∈ Set.Icc (-1 : ℝ) 1 := by
    intro f w hf
    exact abs_le.mp (hf.2 w)
  have hequi : Equicontinuous ((↑) : A → W → ℝ) := by
    intro w₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hlpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    refine ⟨ε / ((l : ℝ) + 1), div_pos hε hlpos, fun w hw ⟨f, hf⟩ ↦ ?_⟩
    have hlip : dist (f w₀) (f w) ≤ (l : ℝ) * dist w₀ w := by
      simpa [e] using hf.1.dist_le_mul w₀ w
    rw [dist_comm w₀ w] at hlip
    calc dist (f w₀) (f w)
        ≤ (l : ℝ) * dist w w₀ := hlip
      _ ≤ ((l : ℝ) + 1) * dist w w₀ := by
          gcongr
          linarith
      _ < ((l : ℝ) + 1) * (ε / ((l : ℝ) + 1)) := mul_lt_mul_of_pos_left hw hlpos
      _ = ε := mul_div_cancel₀ ε hlpos.ne'
  have hcompA : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-1 : ℝ) 1) isCompact_Icc A hclosedA
      hin hequi
  have himg : e.symm '' A = unitLipschitzBall W l := e.symm.surjective.image_preimage _
  rw [← himg]
  exact hcompA.image e.symm.continuous

end UnitLipschitzBall

section UnitLipschitzNet

/-- A countable family of finite $2^{-(n+1)}$-nets in `unitLipschitzBall W (n + 1)` for `n : ℕ`
(corresponding to Lipschitz constant $l = n + 1$). -/
structure UnitLipschitzNet (W : Type*) [MetricSpace W] [CompactSpace W] where
  /-- The finite net at index `n`, corresponding to Lipschitz constant $l = n + 1$. -/
  elems : ℕ → Finset C(W, ℝ)
  /-- Each finite net is nonempty. -/
  elems_nonempty : ∀ n, (elems n).Nonempty
  /-- Every net element belongs to `unitLipschitzBall W (n + 1)`. -/
  elems_subset : ∀ n, (↑(elems n) : Set C(W, ℝ)) ⊆ unitLipschitzBall W (n + 1)
  /-- Every `(n + 1)`-Lipschitz function bounded by `1` is uniformly within `2 ^ -(n + 1)` of an
  element of `elems n`. -/
  exists_norm_sub_le :
    ∀ n, ∀ ν ∈ unitLipschitzBall W (n + 1),
      ∃ f ∈ elems n, ∀ w, |ν w - f w| ≤ (2 : ℝ)⁻¹ ^ (n + 1)

/-- Total boundedness of `unitLipschitzBall W (n + 1)` yields a `UnitLipschitzNet W` on every
compact metric space `W`. -/
theorem nonempty_unitLipschitzNet {W : Type*} [MetricSpace W] [CompactSpace W] :
    Nonempty (UnitLipschitzNet W) := by
  classical
  have hex : ∀ n : ℕ, ∃ s : Finset C(W, ℝ),
      s.Nonempty ∧ (↑s : Set C(W, ℝ)) ⊆ unitLipschitzBall W (n + 1) ∧
        ∀ ν ∈ unitLipschitzBall W (n + 1),
          ∃ f ∈ s, ∀ w, |ν w - f w| ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    have htb := (isCompact_unitLipschitzBall (W := W) (n + 1)).totallyBounded
    obtain ⟨t, htsub, htfin, htcover⟩ :=
      Metric.finite_approx_of_totallyBounded htb ((2 : ℝ)⁻¹ ^ (n + 1)) (by positivity)
    refine ⟨insert 0 htfin.toFinset, Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro g hg
      simp only [Finset.coe_insert, Set.Finite.coe_toFinset, mem_insert_iff] at hg
      rcases hg with rfl | hgt
      · exact zero_mem_unitLipschitzBall (n + 1)
      · exact htsub hgt
    · intro ν hν
      obtain ⟨f, hft, hfball⟩ := mem_iUnion₂.mp (htcover hν)
      refine ⟨f, Finset.mem_insert_of_mem (htfin.mem_toFinset.mpr hft), fun w ↦ ?_⟩
      calc |ν w - f w|
          = dist (ν w) (f w) := (Real.dist_eq _ _).symm
        _ ≤ dist ν f := ContinuousMap.dist_apply_le_dist w
        _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := (Metric.mem_ball.mp hfball).le
  choose elems hne hsub happrox using hex
  exact ⟨⟨elems, hne, hsub, happrox⟩⟩

/-- Canonical choice of a `UnitLipschitzNet W` on a compact metric space `W`. -/
noncomputable def defaultUnitLipschitzNet (W : Type*) [MetricSpace W] [CompactSpace W] :
    UnitLipschitzNet W :=
  Classical.choice nonempty_unitLipschitzNet

end UnitLipschitzNet

private lemma abs_integral_sub_le_mass_add_mass {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] {ν : C(W, ℝ)} (hν : ∀ w, |ν w| ≤ 1) (μ μ' : FiniteMeasure W) :
    |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)| ≤
      (μ.mass : ℝ) + (μ'.mass : ℝ) := by
  have h1 : |∫ w, ν w ∂(μ : Measure W)| ≤ (μ.mass : ℝ) := by
    rw [show (μ.mass : ℝ) = (μ Set.univ : ℝ) from rfl]
    simpa only [Real.norm_eq_abs, one_mul, FiniteMeasure.measureReal_eq_coe_coeFn] using
      norm_integral_le_of_norm_le_const (μ := (μ : Measure W)) (f := fun w ↦ ν w) (C := 1)
        (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hν w)
  have h2 : |∫ w, ν w ∂(μ' : Measure W)| ≤ (μ'.mass : ℝ) := by
    rw [show (μ'.mass : ℝ) = (μ' Set.univ : ℝ) from rfl]
    simpa only [Real.norm_eq_abs, one_mul, FiniteMeasure.measureReal_eq_coe_coeFn] using
      norm_integral_le_of_norm_le_const (μ := (μ' : Measure W)) (f := fun w ↦ ν w) (C := 1)
        (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hν w)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma summable_inv_two_pow_succ_mul (M : ℝ) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * M) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hshift : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * M) =
      fun n : ℕ ↦ (2 : ℝ)⁻¹ * M * (2 : ℝ)⁻¹ ^ n := by
    ext n
    ring
  rw [hshift]
  exact hgeom.mul_left _

section NarrowDistBasic

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W]

private def narrowDistSupTerm (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) (n : ℕ) : ℝ :=
  (net.elems n).sup' (net.elems_nonempty n)
    (fun ν ↦ |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|)

private def narrowDistTerm (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n + 1) * narrowDistSupTerm net μ μ' n

private lemma narrowDistSupTerm_nonneg (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W)
    (n : ℕ) : 0 ≤ narrowDistSupTerm net μ μ' n := by
  obtain ⟨ν₀, hν₀⟩ := net.elems_nonempty n
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun ν : C(W, ℝ) ↦ |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|)
      hν₀)

private lemma narrowDistTerm_nonneg (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) (n : ℕ) :
    0 ≤ narrowDistTerm net μ μ' n :=
  mul_nonneg (by positivity) (narrowDistSupTerm_nonneg net μ μ' n)

private lemma narrowDistSupTerm_le_mass_add_mass (net : UnitLipschitzNet W)
    (μ μ' : FiniteMeasure W) (n : ℕ) :
    narrowDistSupTerm net μ μ' n ≤ (μ.mass : ℝ) + (μ'.mass : ℝ) := by
  refine Finset.sup'_le _ _ fun ν hν ↦ ?_
  exact abs_integral_sub_le_mass_add_mass (net.elems_subset n hν).2 μ μ'

private lemma summable_narrowDistTerm (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    Summable (narrowDistTerm net μ μ') := by
  refine Summable.of_nonneg_of_le (narrowDistTerm_nonneg net μ μ') (fun n ↦ ?_)
    (summable_inv_two_pow_succ_mul ((μ.mass : ℝ) + (μ'.mass : ℝ)))
  exact mul_le_mul_of_nonneg_left (narrowDistSupTerm_le_mass_add_mass net μ μ' n) (by positivity)

/-- The dyadic Lipschitz-net distance on `FiniteMeasure W`:
$$\mathbf{d}(\mu, \mu') = |\mu(W) - \mu'(W)| +
  \sum_{l=1}^\infty 2^{-l} \max_{1 \le j \le J_l}
    \left| \int_W \nu_l^j \, d\mu - \int_W \nu_l^j \, d\mu' \right|.$$ -/
noncomputable def narrowDist (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) : ℝ :=
  |(μ.mass : ℝ) - (μ'.mass : ℝ)| +
    ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) *
      (net.elems n).sup' (net.elems_nonempty n)
        (fun ν ↦ |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|)

theorem narrowDist_def (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    narrowDist net μ μ' =
      |(μ.mass : ℝ) - (μ'.mass : ℝ)| +
        ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) *
          (net.elems n).sup' (net.elems_nonempty n)
            (fun ν ↦ |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|) := rfl

/-- The series in `narrowDist net μ μ'` is summable for all `μ μ' : FiniteMeasure W`. -/
theorem summable_narrowDist_term (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      (net.elems n).sup' (net.elems_nonempty n)
        (fun ν ↦ |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|)) :=
  summable_narrowDistTerm net μ μ'

/-- `narrowDist net μ μ'` is nonnegative. -/
theorem narrowDist_nonneg (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    0 ≤ narrowDist net μ μ' :=
  add_nonneg (abs_nonneg _) (tsum_nonneg (narrowDistTerm_nonneg net μ μ'))

/-- The dyadic Lipschitz-net distance from any finite measure to itself is zero. -/
@[simp, grind =]
theorem narrowDist_self (net : UnitLipschitzNet W) (μ : FiniteMeasure W) :
    narrowDist net μ μ = 0 := by
  simp [narrowDist_def]

/-- `narrowDist net` is symmetric. -/
theorem narrowDist_comm (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    narrowDist net μ μ' = narrowDist net μ' μ := by
  rw [narrowDist_def, narrowDist_def, abs_sub_comm]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine Finset.sup'_congr (net.elems_nonempty n) rfl fun ν _ ↦ abs_sub_comm _ _

/-- `narrowDist net` satisfies the triangle inequality. -/
theorem narrowDist_triangle (net : UnitLipschitzNet W) (μ₁ μ₂ μ₃ : FiniteMeasure W) :
    narrowDist net μ₁ μ₃ ≤ narrowDist net μ₁ μ₂ + narrowDist net μ₂ μ₃ := by
  let f12 : C(W, ℝ) → ℝ :=
    fun ν ↦ |∫ w, ν w ∂(μ₁ : Measure W) - ∫ w, ν w ∂(μ₂ : Measure W)|
  let f23 : C(W, ℝ) → ℝ :=
    fun ν ↦ |∫ w, ν w ∂(μ₂ : Measure W) - ∫ w, ν w ∂(μ₃ : Measure W)|
  have hmass : |(μ₁.mass : ℝ) - (μ₃.mass : ℝ)| ≤
      |(μ₁.mass : ℝ) - (μ₂.mass : ℝ)| + |(μ₂.mass : ℝ) - (μ₃.mass : ℝ)| :=
    abs_sub_le _ _ _
  have hterm : ∀ n : ℕ, narrowDistTerm net μ₁ μ₃ n ≤
      narrowDistTerm net μ₁ μ₂ n + narrowDistTerm net μ₂ μ₃ n := by
    intro n
    simp only [narrowDistTerm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sup'_le _ _ fun ν hν ↦ ?_
    calc |∫ w, ν w ∂(μ₁ : Measure W) - ∫ w, ν w ∂(μ₃ : Measure W)|
        ≤ f12 ν + f23 ν := abs_sub_le _ _ _
      _ ≤ narrowDistSupTerm net μ₁ μ₂ n + narrowDistSupTerm net μ₂ μ₃ n :=
          add_le_add (Finset.le_sup' f12 hν) (Finset.le_sup' f23 hν)
  have htsum : ∑' n, narrowDistTerm net μ₁ μ₃ n ≤
      ∑' n, narrowDistTerm net μ₁ μ₂ n + ∑' n, narrowDistTerm net μ₂ μ₃ n := by
    rw [← (summable_narrowDistTerm net μ₁ μ₂).tsum_add (summable_narrowDistTerm net μ₂ μ₃)]
    exact (summable_narrowDistTerm net μ₁ μ₃).tsum_le_tsum hterm
      ((summable_narrowDistTerm net μ₁ μ₂).add (summable_narrowDistTerm net μ₂ μ₃))
  change |(μ₁.mass : ℝ) - (μ₃.mass : ℝ)| + ∑' n, narrowDistTerm net μ₁ μ₃ n ≤
    (|(μ₁.mass : ℝ) - (μ₂.mass : ℝ)| + ∑' n, narrowDistTerm net μ₁ μ₂ n) +
      (|(μ₂.mass : ℝ) - (μ₃.mass : ℝ)| + ∑' n, narrowDistTerm net μ₂ μ₃ n)
  linarith

/-- The difference of total masses is bounded by `narrowDist net μ μ'`. -/
theorem abs_mass_sub_le_narrowDist (net : UnitLipschitzNet W) (μ μ' : FiniteMeasure W) :
    |(μ.mass : ℝ) - (μ'.mass : ℝ)| ≤ narrowDist net μ μ' :=
  le_add_of_nonneg_right (tsum_nonneg (narrowDistTerm_nonneg net μ μ'))

/-- For every `ν ∈ net.elems n`, the integral discrepancy against `μ` and `μ'` is controlled by
`2 ^ (n + 1) * narrowDist net μ μ'`. -/
theorem abs_integral_sub_le_pow_mul_narrowDist (net : UnitLipschitzNet W)
    (μ μ' : FiniteMeasure W) {n : ℕ} {ν : C(W, ℝ)} (hν : ν ∈ net.elems n) :
    |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)| ≤
      (2 : ℝ) ^ (n + 1) * narrowDist net μ μ' := by
  have hsup : |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)| ≤
      narrowDistSupTerm net μ μ' n :=
    Finset.le_sup'
      (fun g : C(W, ℝ) ↦ |∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)|) hν
  have hle_tsum : narrowDistTerm net μ μ' n ≤ ∑' k, narrowDistTerm net μ μ' k :=
    (summable_narrowDistTerm net μ μ').le_tsum n fun k _ ↦ narrowDistTerm_nonneg net μ μ' k
  have hle_dist : narrowDistTerm net μ μ' n ≤ narrowDist net μ μ' :=
    hle_tsum.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hmul : (2 : ℝ) ^ (n + 1) * narrowDistTerm net μ μ' n = narrowDistSupTerm net μ μ' n := by
    simp only [narrowDistTerm, inv_pow]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc |∫ w, ν w ∂(μ : Measure W) - ∫ w, ν w ∂(μ' : Measure W)|
      ≤ narrowDistSupTerm net μ μ' n := hsup
    _ = (2 : ℝ) ^ (n + 1) * narrowDistTerm net μ μ' n := hmul.symm
    _ ≤ (2 : ℝ) ^ (n + 1) * narrowDist net μ μ' :=
        mul_le_mul_of_nonneg_left hle_dist (by positivity)

end NarrowDistBasic

private lemma tendsto_err_atTop {W : Type*} [PseudoMetricSpace W] [CompactSpace W]
    (ϕ : C(W, ℝ)) :
    Tendsto
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hdiv_zero : Tendsto (fun n : ℕ ↦ 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiv_pos : Tendsto (fun n : ℕ ↦ 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hdiv_zero, Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hmod : Tendsto (fun n : ℕ ↦ Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuity_nhdsWithin_zero ϕ).comp hdiv_pos
  simpa using hpow.add hmod

section NarrowDistTopology

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]

private lemma abs_integral_sub_approx_le (μ μ' : FiniteMeasure W) {ϕ g : C(W, ℝ)} {δ : ℝ}
    (hδ : ∀ w, |ϕ w - g w| ≤ δ) :
    |∫ w, ϕ w ∂(μ : Measure W) - ∫ w, ϕ w ∂(μ' : Measure W)| ≤
      |∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)| +
        δ * ((μ.mass : ℝ) + (μ'.mass : ℝ)) := by
  have hϕμ : Integrable ϕ (μ : Measure W) := (mkOfCompact ϕ).integrable _
  have hgμ : Integrable g (μ : Measure W) := (mkOfCompact g).integrable _
  have hϕμ' : Integrable ϕ (μ' : Measure W) := (mkOfCompact ϕ).integrable _
  have hgμ' : Integrable g (μ' : Measure W) := (mkOfCompact g).integrable _
  have hsplit : (∫ w, ϕ w ∂(μ : Measure W) - ∫ w, ϕ w ∂(μ' : Measure W)) =
      (∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)) +
        ((∫ w, (ϕ w - g w) ∂(μ : Measure W)) - ∫ w, (ϕ w - g w) ∂(μ' : Measure W)) := by
    rw [integral_sub hϕμ hgμ, integral_sub hϕμ' hgμ']
    ring
  have hbμ : |∫ w, (ϕ w - g w) ∂(μ : Measure W)| ≤ δ * (μ.mass : ℝ) := by
    rw [show (μ.mass : ℝ) = (μ Set.univ : ℝ) from rfl]
    simpa only [Real.norm_eq_abs, FiniteMeasure.measureReal_eq_coe_coeFn] using
      norm_integral_le_of_norm_le_const (μ := (μ : Measure W)) (f := fun w ↦ ϕ w - g w) (C := δ)
        (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hδ w)
  have hbμ' : |∫ w, (ϕ w - g w) ∂(μ' : Measure W)| ≤ δ * (μ'.mass : ℝ) := by
    rw [show (μ'.mass : ℝ) = (μ' Set.univ : ℝ) from rfl]
    simpa only [Real.norm_eq_abs, FiniteMeasure.measureReal_eq_coe_coeFn] using
      norm_integral_le_of_norm_le_const (μ := (μ' : Measure W)) (f := fun w ↦ ϕ w - g w) (C := δ)
        (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hδ w)
  rw [hsplit]
  calc |(∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)) +
          ((∫ w, (ϕ w - g w) ∂(μ : Measure W)) - ∫ w, (ϕ w - g w) ∂(μ' : Measure W))|
      ≤ |∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)| +
          |(∫ w, (ϕ w - g w) ∂(μ : Measure W)) - ∫ w, (ϕ w - g w) ∂(μ' : Measure W)| :=
        abs_add_le _ _
    _ ≤ |∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)| +
          (|∫ w, (ϕ w - g w) ∂(μ : Measure W)| + |∫ w, (ϕ w - g w) ∂(μ' : Measure W)|) :=
        add_le_add le_rfl (abs_sub _ _)
    _ ≤ |∫ w, g w ∂(μ : Measure W) - ∫ w, g w ∂(μ' : Measure W)| +
          δ * ((μ.mass : ℝ) + (μ'.mass : ℝ)) := by linarith

private lemma abs_integral_sub_le_of_norm_le_one (net : UnitLipschitzNet W)
    (μ μ' : FiniteMeasure W) {ϕ : C(W, ℝ)} (hϕ : ∀ w, |ϕ w| ≤ 1) (n : ℕ) :
    |∫ w, ϕ w ∂(μ : Measure W) - ∫ w, ϕ w ∂(μ' : Measure W)| ≤
      (2 : ℝ) ^ (n + 1) * narrowDist net μ μ' +
        ((2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ))) *
          ((μ.mass : ℝ) + (μ'.mass : ℝ)) := by
  let ϕHat : C(W, ℝ) := Metric.lipschitzApproxContinuousMap (n + 1) ϕ
  have hϕHat_mem : ϕHat ∈ unitLipschitzBall W (n + 1) :=
    ⟨Metric.lipschitzWith_lipschitzApproxContinuousMap (n + 1) ϕ,
      fun w ↦ Metric.abs_lipschitzApprox_le ϕ.continuous hϕ (n + 1) w⟩
  obtain ⟨ν, hνmem, hνapprox⟩ := net.exists_norm_sub_le n ϕHat hϕHat_mem
  have hmod : ∀ w, |ϕ w - ϕHat w| ≤ Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ)) := by
    intro w
    simpa [ϕHat, mul_one] using
      Metric.abs_sub_lipschitzApprox_le_modulus ϕ.continuous hϕ
        (Metric.isModulusOfContinuity_modulusOfContinuity ϕ) (Nat.succ_pos n) w
  have hstep1 := abs_integral_sub_approx_le μ μ' hmod
  have hstep2 := abs_integral_sub_approx_le μ μ' hνapprox
  have hstep3 := abs_integral_sub_le_pow_mul_narrowDist net μ μ' hνmem
  linarith

/-- Vanishing of `narrowDist net μ μ'` implies equality of the finite Borel measures `μ` and `μ'`.
-/
theorem eq_of_narrowDist_eq_zero {net : UnitLipschitzNet W} {μ μ' : FiniteMeasure W}
    (h : narrowDist net μ μ' = 0) : μ = μ' := by
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  let g : C(W, ℝ) := f.toContinuousMap
  let c : ℝ := ‖g‖ + 1
  have hc : 0 < c := by positivity
  let ϕ : C(W, ℝ) := c⁻¹ • g
  have hϕ_bound : ∀ w, |ϕ w| ≤ 1 := by
    intro w
    simp only [ϕ, ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    calc c⁻¹ * |g w|
        ≤ c⁻¹ * ‖g‖ := by gcongr; exact g.norm_coe_le_norm w
      _ ≤ c⁻¹ * c := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ hc.ne'
  have hbound : ∀ n : ℕ, |∫ w, ϕ w ∂(μ : Measure W) - ∫ w, ϕ w ∂(μ' : Measure W)| ≤
      ((2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ))) *
        ((μ.mass : ℝ) + (μ'.mass : ℝ)) := by
    intro n
    simpa [h] using abs_integral_sub_le_of_norm_le_one net μ μ' hϕ_bound n
  have hlim : Tendsto
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ))) *
        ((μ.mass : ℝ) + (μ'.mass : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_err_atTop ϕ).mul_const ((μ.mass : ℝ) + (μ'.mass : ℝ))
  have hle_zero : |∫ w, ϕ w ∂(μ : Measure W) - ∫ w, ϕ w ∂(μ' : Measure W)| ≤ 0 :=
    ge_of_tendsto' hlim hbound
  have hϕ_eq : ∫ w, ϕ w ∂(μ : Measure W) = ∫ w, ϕ w ∂(μ' : Measure W) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)
  have hfg : ∀ w, (f w : ℝ) = c * ϕ w := fun w ↦ by
    simp [ϕ, g, mul_inv_cancel_left₀ hc.ne']
  simp_rw [hfg, integral_const_mul]
  rw [hϕ_eq]

/-- `narrowDist net μ μ'` vanishes if and only if `μ = μ'`. -/
@[simp, grind =]
theorem narrowDist_eq_zero_iff {net : UnitLipschitzNet W} {μ μ' : FiniteMeasure W} :
    narrowDist net μ μ' = 0 ↔ μ = μ' :=
  ⟨eq_of_narrowDist_eq_zero, fun h ↦ h ▸ narrowDist_self net μ⟩

/-- `narrowDist net` is jointly continuous with respect to the product topology of narrow
convergence on `FiniteMeasure W × FiniteMeasure W`. -/
theorem continuous_narrowDist (net : UnitLipschitzNet W) :
    Continuous (fun p : FiniteMeasure W × FiniteMeasure W ↦ narrowDist net p.1 p.2) := by
  have hmass_cont : Continuous (fun μ : FiniteMeasure W ↦ (μ.mass : ℝ)) :=
    NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  have hfirst : Continuous (fun p : FiniteMeasure W × FiniteMeasure W ↦
      |(p.1.mass : ℝ) - (p.2.mass : ℝ)|) :=
    ((hmass_cont.comp continuous_fst).sub (hmass_cont.comp continuous_snd)).abs
  have hterm_cont : ∀ n : ℕ, Continuous (fun p : FiniteMeasure W × FiniteMeasure W ↦
      narrowDistTerm net p.1 p.2 n) := by
    intro n
    refine continuous_const.mul ?_
    refine Continuous.finset_sup'_apply (net.elems_nonempty n) fun ν _ ↦ ?_
    exact (((FiniteMeasure.continuous_integral_continuousMap ν).comp continuous_fst).sub
      ((FiniteMeasure.continuous_integral_continuousMap ν).comp continuous_snd)).abs
  refine hfirst.add (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  let M : ℝ := (p₀.1.mass : ℝ) + (p₀.2.mass : ℝ) + 1
  let U : Set (FiniteMeasure W × FiniteMeasure W) :=
    { p | (p.1.mass : ℝ) + (p.2.mass : ℝ) < M }
  have hU_open : IsOpen U :=
    isOpen_lt ((hmass_cont.comp continuous_fst).add (hmass_cont.comp continuous_snd))
      continuous_const
  have hp₀ : p₀ ∈ U := by
    simp [U, M]
  have hcontOn : ContinuousOn (fun p : FiniteMeasure W × FiniteMeasure W ↦
      ∑' n : ℕ, narrowDistTerm net p.1 p.2 n) U := by
    refine continuousOn_tsum (fun n ↦ (hterm_cont n).continuousOn)
      (summable_inv_two_pow_succ_mul M) fun n p hp ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (narrowDistTerm_nonneg net p.1 p.2 n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (narrowDistSupTerm_le_mass_add_mass net p.1 p.2 n).trans hp.le
  exact hcontOn.continuousAt (hU_open.mem_nhds hp₀)

private lemma exists_narrowDist_testAgainstNN_lt (net : UnitLipschitzNet W)
    (μ : FiniteMeasure W) (f : W →ᵇ ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ' : FiniteMeasure W, narrowDist net μ μ' < δ →
      dist (μ'.testAgainstNN f) (μ.testAgainstNN f) < ε := by
  let g : C(W, ℝ) := ⟨fun w ↦ (f w : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  let c : ℝ := ‖g‖ + 1
  have hc : 0 < c := by positivity
  let ϕ : C(W, ℝ) := c⁻¹ • g
  have hϕ_bound : ∀ w, |ϕ w| ≤ 1 := by
    intro w
    simp only [ϕ, ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    calc c⁻¹ * |g w|
        ≤ c⁻¹ * ‖g‖ := by gcongr; exact g.norm_coe_le_norm w
      _ ≤ c⁻¹ * c := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ hc.ne'
  let M : ℝ := 2 * (μ.mass : ℝ) + 1
  have hlim : Tendsto
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ))) *
        M)
      atTop (𝓝 0) := by
    simpa using (tendsto_err_atTop ϕ).mul_const M
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * c)))).exists
  let δ : ℝ := min 1 (ε / (2 * c * (2 : ℝ) ^ (n + 1)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), fun μ' hμ' ↦ ?_⟩
  rw [narrowDist_comm] at hμ'
  have hd_lt_one : narrowDist net μ' μ < 1 := lt_of_lt_of_le hμ' (min_le_left _ _)
  have hd_lt_pow : narrowDist net μ' μ < ε / (2 * c * (2 : ℝ) ^ (n + 1)) :=
    lt_of_lt_of_le hμ' (min_le_right _ _)
  have hmass_le : (μ'.mass : ℝ) + (μ.mass : ℝ) ≤ M := by
    have hm := (abs_mass_sub_le_narrowDist net μ' μ).trans_lt hd_lt_one
    have hm' := (abs_lt.mp hm).2
    linarith
  have hpow_term : (2 : ℝ) ^ (n + 1) * narrowDist net μ' μ < ε / (2 * c) := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    calc (2 : ℝ) ^ (n + 1) * narrowDist net μ' μ
        < (2 : ℝ) ^ (n + 1) * (ε / (2 * c * (2 : ℝ) ^ (n + 1))) :=
          mul_lt_mul_of_pos_left hd_lt_pow hp
      _ = ε / (2 * c) := by
          field_simp [hp.ne', hc.ne']
  have herr_nonneg :
      0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ)) :=
    add_nonneg (by positivity) (Metric.modulusOfContinuity_nonneg ϕ _)
  have herr_term :
      ((2 : ℝ)⁻¹ ^ (n + 1) + Metric.modulusOfContinuity ϕ (2 / ((n + 1 : ℕ) : ℝ))) *
        ((μ'.mass : ℝ) + (μ.mass : ℝ)) < ε / (2 * c) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmass_le herr_nonneg) hn
  have hϕ_est := abs_integral_sub_le_of_norm_le_one net μ' μ hϕ_bound n
  have hϕ_lt : |∫ w, ϕ w ∂(μ' : Measure W) - ∫ w, ϕ w ∂(μ : Measure W)| < ε / c := by
    have : ε / (2 * c) + ε / (2 * c) = ε / c := by
      field_simp [hc.ne']
      ring
    linarith
  have hcoe_eq : ∀ ν : FiniteMeasure W, (ν.testAgainstNN f : ℝ) = ∫ w, g w ∂(ν : Measure W) := by
    intro ν
    rw [← ENNReal.coe_toReal, FiniteMeasure.testAgainstNN_coe_eq,
      BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
    rfl
  have hgϕ : ∀ w, g w = c * ϕ w := fun w ↦ by
    simp [ϕ, mul_inv_cancel_left₀ hc.ne']
  rw [NNReal.dist_eq, hcoe_eq μ', hcoe_eq μ]
  simp_rw [hgϕ, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hc]
  calc c * |∫ w, ϕ w ∂(μ' : Measure W) - ∫ w, ϕ w ∂(μ : Measure W)|
      < c * (ε / c) := mul_lt_mul_of_pos_left hϕ_lt hc
    _ = ε := mul_div_cancel₀ ε hc.ne'

/-- Open sets in the narrow topology on `FiniteMeasure W` coincide with `narrowDist net`-open sets.
-/
theorem isOpen_iff_narrowDist (net : UnitLipschitzNet W) (s : Set (FiniteMeasure W)) :
    IsOpen s ↔ ∀ μ ∈ s, ∃ ε > 0, ∀ μ', narrowDist net μ μ' < ε → μ' ∈ s := by
  refine ⟨fun hs μ hμ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
    obtain ⟨I, u, hu, hpi_sub⟩ := isOpen_pi_iff.mp hV_open _ hμ
    have hex : ∀ T : Finset (W →ᵇ ℝ≥0), (∀ f ∈ T, IsOpen (u f) ∧ μ.testAgainstNN f ∈ u f) →
        ∃ ε > 0, ∀ μ', narrowDist net μ μ' < ε → ∀ f ∈ T, μ'.testAgainstNN f ∈ u f := by
      classical
      intro T
      refine Finset.induction_on T ?_ ?_
      · intro _
        exact ⟨1, zero_lt_one, fun _ _ _ hf ↦ absurd hf (Finset.notMem_empty _)⟩
      · intro f T _ ih hTu
        obtain ⟨ε₁, hε₁, hf_ball⟩ :=
          Metric.isOpen_iff.mp (hTu f (Finset.mem_insert_self f T)).1 _
            (hTu f (Finset.mem_insert_self f T)).2
        obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := exists_narrowDist_testAgainstNN_lt net μ f hε₁
        obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := ih (fun g hg ↦ hTu g (Finset.mem_insert_of_mem hg))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ' hμ' g hg ↦ ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgT
        · exact hf_ball (hδ₁_spec μ' (lt_of_lt_of_le hμ' (min_le_left _ _)))
        · exact hδ₂_spec μ' (lt_of_lt_of_le hμ' (min_le_right _ _)) g hgT
    obtain ⟨ε, hε, hε_spec⟩ := hex I hu
    exact ⟨ε, hε, fun μ' hμ' ↦ hpi_sub fun f hf ↦ hε_spec μ' hμ' f hf⟩
  · rw [isOpen_iff_mem_nhds]
    intro μ hμ
    obtain ⟨ε, hε, hball⟩ := h μ hμ
    have hcont : Continuous (fun μ' : FiniteMeasure W ↦ narrowDist net μ μ') :=
      (continuous_narrowDist net).comp (continuous_const.prodMk continuous_id)
    have hopen : IsOpen { μ' : FiniteMeasure W | narrowDist net μ μ' < ε } :=
      isOpen_lt hcont continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by simp [hε])) hball

/-- Metric space structure on `FiniteMeasure W` with distance `narrowDist net` whose induced
topology coincides definitionally with `FiniteMeasure.instTopologicalSpace` (the topology of narrow
convergence). -/
@[instance_reducible]
noncomputable def narrowDistMetricSpace (net : UnitLipschitzNet W) :
    MetricSpace (FiniteMeasure W) :=
  MetricSpace.ofDistTopology (narrowDist net) (narrowDist_self net) (narrowDist_comm net)
    (narrowDist_triangle net) (isOpen_iff_narrowDist net) (fun _ _ ↦ eq_of_narrowDist_eq_zero)

/-- The distance of `narrowDistMetricSpace net` is definitionally `narrowDist net`. -/
theorem narrowDistMetricSpace_dist (net : UnitLipschitzNet W) :
    (narrowDistMetricSpace net).toPseudoMetricSpace.toDist.dist = narrowDist net := rfl

/-- The topology induced by `narrowDistMetricSpace net` is definitionally equal to the narrow
topology `FiniteMeasure.instTopologicalSpace`. -/
theorem narrowDistMetricSpace_toTopologicalSpace_eq (net : UnitLipschitzNet W) :
    (narrowDistMetricSpace net).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (FiniteMeasure W)) := rfl

/-- Convergence in `narrowDist net` is equivalent to narrow convergence in `FiniteMeasure W` along
any filter. -/
theorem tendsto_narrowDist_iff_tendsto {ι : Type*} {l : Filter ι} {net : UnitLipschitzNet W}
    {μs : ι → FiniteMeasure W} {μ : FiniteMeasure W} :
    Tendsto (fun k ↦ narrowDist net (μs k) μ) l (𝓝 0) ↔ Tendsto μs l (𝓝 μ) :=
  (@tendsto_iff_dist_tendsto_zero _ _ (narrowDistMetricSpace net).toPseudoMetricSpace μs l μ).symm

end NarrowDistTopology

end MeasureTheory

end Papers.arxiv_2212_05736
