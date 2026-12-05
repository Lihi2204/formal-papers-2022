module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, "Safe Zeroth-Order
Convex Optimization Using Quadratic Local Approximations", arXiv:2211.02645,
https://arxiv.org/abs/2211.02645. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Problem Formulation, Smoothness, Feasibility, and KKT Conditions (`arXiv:2211.02645`)

Foundational problem geometry, global and domain smoothness bounds, bounded sublevel attainment,
active-constraint qualifications, interior closed-ball density, Karush–Kuhn–Tucker optimality
conditions, and the planar quadratically constrained quadratic program benchmark from Baiwei Guo,
Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, *Safe Zeroth-Order Convex
Optimization Using Quadratic Local Approximations* (`main.tex`).

## Main declarations

* `Papers.arxiv_2211_02645.szoFeasibleSet`, `Papers.arxiv_2211_02645.convex_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.isClosed_szoFeasibleSet`: inequality-constrained feasible set
  $\Omega := \{x \in \mathbb{R}^d : f_i(x) \le 0, \; \forall i \in \mathbb{Z}_1^m\}$.
* `Papers.arxiv_2211_02645.IsStrictlyFeasible`,
  `Papers.arxiv_2211_02645.isOpen_setOf_isStrictlyFeasible`,
  `Papers.arxiv_2211_02645.mem_interior_szoFeasibleSet_of_isStrictlyFeasible`: strict feasibility
  ($f_i(x) < 0$ for all $i$) and openness / interior membership.
* `Papers.arxiv_2211_02645.szoEpigraphSet`,
  `Papers.arxiv_2211_02645.isMinOn_szoFeasibleSet_iff_isMinOn_szoEpigraphSet`,
  `Papers.arxiv_2211_02645.sInf_snd_image_szoEpigraphSet`: epigraph linearization on
  $\mathbb{R}^d \times \mathbb{R}$ preserving minimizers and optimal values.
* `Papers.arxiv_2211_02645.HasSmoothnessBounds`, `Papers.arxiv_2211_02645.maxLipConst`,
  `Papers.arxiv_2211_02645.maxSmoothConst`,
  `Papers.arxiv_2211_02645.infLipConstOn`, `Papers.arxiv_2211_02645.infSmoothConstOn`: $C^1$
  regularity, global
  Lipschitz and gradient-Lipschitz bounds, bridges to `TauCeti.HasLipschitzGrad`, gradient norm
  bounds $\|\nabla f_i(x)\| \le L_i$, and maximal / infimal domain constants.
* `Papers.arxiv_2211_02645.szoSublevelSet`, `Papers.arxiv_2211_02645.HasBoundedSublevel`,
  `Papers.arxiv_2211_02645.isCompact_szoSublevelSet`,
  `Papers.arxiv_2211_02645.bddBelow_image_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.exists_isMinOn_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.sInf_image_szoFeasibleSet_eq_sInf_image_szoSublevelSet`: feasible
  sublevel
  compactness, lower boundedness, and global minimum attainment.
* `Papers.arxiv_2211_02645.szoActiveSet`, `Papers.arxiv_2211_02645.HasNonzeroActiveGradients`,
  `Papers.arxiv_2211_02645.hasNonzeroActiveGradients_of_linearIndependent`,
  `Papers.arxiv_2211_02645.inner_gradient_lt_zero_of_mem_szoActiveSet`,
  `Papers.arxiv_2211_02645.hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible`: active
  constraint set,
  weakened gradient nonvanishing qualification, LICQ implication, and Slater implication.
* `Papers.arxiv_2211_02645.exists_closedBall_subset_szoFeasibleSet`: nearby interior closed balls
  inside
  $\Omega$ around every feasible point under convexity and strict feasibility.
* `Papers.arxiv_2211_02645.IsApproxKKTPoint`, `Papers.arxiv_2211_02645.IsSzoKKTPoint`,
  `Papers.arxiv_2211_02645.isSzoKKTPoint_iff_isKKTPairOn`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_and_isMinOn_iff_exists_isSzoKKTPoint`:
  $\eta$-approximate and
  exact KKT conditions and Slater KKT optimality equivalence.
* `Papers.arxiv_2211_02645.szoQcqpObj`, `Papers.arxiv_2211_02645.szoQcqpConstraint`,
  `Papers.arxiv_2211_02645.szoQcqpInit`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_szoQcqpInit`,
  `Papers.arxiv_2211_02645.not_isStrictlyFeasible_szoQcqpConstraint_zero`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_and_isMinOn_szoQcqpObj_iff`: planar QCQP benchmark
  with strictly
  feasible initializer $(0.9, 0.9)$ and unique boundary global minimizer $(0, 0)$.

## Source correspondence

From `main.tex`:

* ,  (lines 115–133):
  `Papers.arxiv_2211_02645.szoFeasibleSet`, `Papers.arxiv_2211_02645.szoEpigraphSet`,
  `Papers.arxiv_2211_02645.isMinOn_szoFeasibleSet_iff_isMinOn_szoEpigraphSet`,
  `Papers.arxiv_2211_02645.sInf_snd_image_szoEpigraphSet`.
* ,  (lines 137–148):
  `Papers.arxiv_2211_02645.HasSmoothnessBounds`, `Papers.arxiv_2211_02645.maxLipConst`,
  `Papers.arxiv_2211_02645.maxSmoothConst`,
  `Papers.arxiv_2211_02645.infLipConstOn`, `Papers.arxiv_2211_02645.infSmoothConstOn`.
*  (lines 153–156): `Papers.arxiv_2211_02645.IsStrictlyFeasible`,
  `Papers.arxiv_2211_02645.isOpen_setOf_isStrictlyFeasible`,
  `Papers.arxiv_2211_02645.mem_interior_szoFeasibleSet_of_isStrictlyFeasible`.
*  (lines 160–164): `Papers.arxiv_2211_02645.szoSublevelSet`,
  `Papers.arxiv_2211_02645.HasBoundedSublevel`,
  `Papers.arxiv_2211_02645.isCompact_szoSublevelSet`,
  `Papers.arxiv_2211_02645.bddBelow_image_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.exists_isMinOn_szoFeasibleSet`,
  `Papers.arxiv_2211_02645.sInf_image_szoFeasibleSet_eq_sInf_image_szoSublevelSet`.
*  and Remark 5 (lines 310–316):
  `Papers.arxiv_2211_02645.szoActiveSet`, `Papers.arxiv_2211_02645.HasNonzeroActiveGradients`,
  `Papers.arxiv_2211_02645.hasNonzeroActiveGradients_of_linearIndependent`,
  `Papers.arxiv_2211_02645.inner_gradient_lt_zero_of_mem_szoActiveSet`,
  `Papers.arxiv_2211_02645.hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible`.
* ,  (lines 324–336):
  `Papers.arxiv_2211_02645.IsApproxKKTPoint`, `Papers.arxiv_2211_02645.IsSzoKKTPoint`,
  `Papers.arxiv_2211_02645.isSzoKKTPoint_iff_isKKTPairOn`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_and_isMinOn_iff_exists_isSzoKKTPoint`.
*  (lines 498–502):
  `Papers.arxiv_2211_02645.exists_closedBall_subset_szoFeasibleSet`.
*  Subsection V-A (lines 376–385):
  `Papers.arxiv_2211_02645.szoQcqpObj`, `Papers.arxiv_2211_02645.szoQcqpConstraint`,
  `Papers.arxiv_2211_02645.szoQcqpInit`,
  `Papers.arxiv_2211_02645.isStrictlyFeasible_szoQcqpInit`,
  `Papers.arxiv_2211_02645.not_isStrictlyFeasible_szoQcqpConstraint_zero`,
  `Papers.arxiv_2211_02645.mem_szoFeasibleSet_and_isMinOn_szoQcqpObj_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2211_02645

open PaperLib.Optimization.FirstOrder

/-! ### 1. Feasible set, strict feasibility, and epigraph reformulation -/

section FeasibleAndEpigraph

variable {d m : ℕ}

/-- Feasible set $\Omega := \{x \in \mathbb{R}^d : f_i(x) \le 0, \; \forall i \in \mathbb{Z}_1^m\}$
for a family of $m$ inequality constraint functions on $\mathbb{R}^d$. -/
def szoFeasibleSet (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, f i x ≤ 0}

theorem szoFeasibleSet_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    szoFeasibleSet f = {x | ∀ i, f i x ≤ 0} := rfl

@[simp, grind =] theorem mem_szoFeasibleSet_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ szoFeasibleSet f ↔ ∀ i, f i x ≤ 0 := Iff.rfl

/-- Bridge identifying `szoFeasibleSet f` with `TauCeti.ineqFeasibleSet Set.univ f`. -/
theorem szoFeasibleSet_eq_ineqFeasibleSet (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    szoFeasibleSet f = TauCeti.ineqFeasibleSet Set.univ f := by ext x; simp

@[simp, grind =] theorem szoFeasibleSet_zero :
    szoFeasibleSet (0 : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) = Set.univ := by ext x; simp

/-- If each constraint $f_i$ is convex on $\mathbb{R}^d$, then $\Omega$ is convex. -/
theorem convex_szoFeasibleSet {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : Convex ℝ (szoFeasibleSet f) := by
  rw [szoFeasibleSet_eq_ineqFeasibleSet]
  exact TauCeti.convex_ineqFeasibleSet convex_univ hf

/-- If each constraint $f_i$ is continuous on $\mathbb{R}^d$, then $\Omega$ is closed. -/
theorem isClosed_szoFeasibleSet {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Continuous (f i)) : IsClosed (szoFeasibleSet f) := by
  have heq : szoFeasibleSet f = ⋂ i, {x | f i x ≤ 0} := by ext x; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_le (hf i) continuous_const

/-- Strict feasibility (Slater condition at $x$): $f_i(x) < 0$ for every constraint $i$. -/
def IsStrictlyFeasible (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop := ∀ i, f i x < 0

theorem isStrictlyFeasible_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsStrictlyFeasible f x = ∀ i, f i x < 0 := rfl

@[simp, grind =] theorem isStrictlyFeasible_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : IsStrictlyFeasible f x ↔ ∀ i, f i x < 0 := Iff.rfl

/-- Every strictly feasible point belongs to `szoFeasibleSet f`. -/
theorem IsStrictlyFeasible.mem_szoFeasibleSet {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) : x ∈ szoFeasibleSet f :=
  fun i ↦ (hx i).le

/-- Existence of a strictly feasible point is equivalent to `TauCeti.HasSlaterCondition` on
`Set.univ`. -/
theorem exists_isStrictlyFeasible_iff_hasSlaterCondition
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} :
    (∃ x₀, IsStrictlyFeasible f x₀) ↔ TauCeti.HasSlaterCondition Set.univ f := by simp

/-- If each constraint $f_i$ is continuous, the set of strictly feasible points is open. -/
theorem isOpen_setOf_isStrictlyFeasible {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Continuous (f i)) : IsOpen {x | IsStrictlyFeasible f x} := by
  have heq : {x | IsStrictlyFeasible f x} = ⋂ i, {x | f i x < 0} := by ext x; simp
  exact heq ▸ isOpen_iInter_of_finite fun i ↦ isOpen_lt (hf i) continuous_const

/-- Under continuous constraints, any strictly feasible point lies in the topological interior of
`szoFeasibleSet f`. -/
theorem mem_interior_szoFeasibleSet_of_isStrictlyFeasible
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i))
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    x ∈ interior (szoFeasibleSet f) :=
  interior_maximal (fun _ hy ↦ IsStrictlyFeasible.mem_szoFeasibleSet hy)
    (isOpen_setOf_isStrictlyFeasible hf) hx

/-- Epigraph feasible set $\{(x, \gamma) \in \mathbb{R}^d \times \mathbb{R} :
f_0(x) - \gamma \le 0 \wedge x \in \Omega\}$ converting an unknown objective $f_0$ into the known
linear objective $(x, \gamma) \mapsto \gamma$. -/
def szoEpigraphSet (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | f₀ p.1 - p.2 ≤ 0 ∧ p.1 ∈ szoFeasibleSet f}

theorem szoEpigraphSet_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    szoEpigraphSet f₀ f = {p | f₀ p.1 - p.2 ≤ 0 ∧ p.1 ∈ szoFeasibleSet f} := rfl

@[simp, grind =] theorem mem_szoEpigraphSet_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ szoEpigraphSet f₀ f ↔ f₀ p.1 - p.2 ≤ 0 ∧ p.1 ∈ szoFeasibleSet f := Iff.rfl

section EpigraphProps

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}

/-- If $f_0$ and each $f_i$ are convex on $\mathbb{R}^d$, then `szoEpigraphSet f₀ f` is convex. -/
theorem convex_szoEpigraphSet (hf₀ : ConvexOn ℝ Set.univ f₀)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : Convex ℝ (szoEpigraphSet f₀ f) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, convex_szoFeasibleSet hf hp.2 hq.2 ha hb hab⟩
  have hconv := hf₀.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconv ⊢
  linarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]

/-- If $f_0$ and each $f_i$ are continuous, then `szoEpigraphSet f₀ f` is closed. -/
theorem isClosed_szoEpigraphSet (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) :
    IsClosed (szoEpigraphSet f₀ f) := by
  have heq : szoEpigraphSet f₀ f =
      {p : EuclideanSpace ℝ (Fin d) × ℝ | f₀ p.1 - p.2 ≤ 0} ∩
        (Prod.fst ⁻¹' szoFeasibleSet f) := by ext p; simp
  rw [heq]
  exact (isClosed_le ((hf₀.comp continuous_fst).sub continuous_snd) continuous_const).inter
    ((isClosed_szoFeasibleSet hf).preimage continuous_fst)

/-- Equivalence of minimizers between the original constrained problem on `szoFeasibleSet f` and
the linear-objective epigraph problem on `szoEpigraphSet f₀ f`. -/
theorem isMinOn_szoFeasibleSet_iff_isMinOn_szoEpigraphSet {xStar : EuclideanSpace ℝ (Fin d)} :
    IsMinOn f₀ (szoFeasibleSet f) xStar ↔
      IsMinOn Prod.snd (szoEpigraphSet f₀ f) (xStar, f₀ xStar) := by
  simp only [isMinOn_iff, mem_szoEpigraphSet_iff]
  exact ⟨fun hmin p ⟨hp₁, hp₂⟩ ↦ by linarith [hmin p.1 hp₂],
    fun hmin x hx ↦ hmin (x, f₀ x) ⟨by simp, hx⟩⟩

/-- Feasible minimizer equivalence between $(x^*, f_0(x^*))$ on `szoEpigraphSet f₀ f` and $x^*$ on
`szoFeasibleSet f`. -/
theorem mem_and_isMinOn_szoFeasibleSet_iff_szoEpigraphSet {xStar : EuclideanSpace ℝ (Fin d)} :
    (xStar ∈ szoFeasibleSet f ∧ IsMinOn f₀ (szoFeasibleSet f) xStar) ↔
      (xStar, f₀ xStar) ∈ szoEpigraphSet f₀ f ∧
        IsMinOn Prod.snd (szoEpigraphSet f₀ f) (xStar, f₀ xStar) := by
  rw [isMinOn_szoFeasibleSet_iff_isMinOn_szoEpigraphSet]; simp

/-- Equality of optimal values between the epigraph reformulation and the original constrained
optimization problem whenever the feasible set is nonempty and $f_0$ is bounded below on it. -/
theorem sInf_snd_image_szoEpigraphSet (hfeas : (szoFeasibleSet f).Nonempty)
    (hbdd : BddBelow (f₀ '' szoFeasibleSet f)) :
    sInf (Prod.snd '' szoEpigraphSet f₀ f) = sInf (f₀ '' szoFeasibleSet f) := by
  have hsub : f₀ '' szoFeasibleSet f ⊆ Prod.snd '' szoEpigraphSet f₀ f := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨(x, f₀ x), ⟨by simp, hx⟩, rfl⟩
  have hbdd_epi : BddBelow (Prod.snd '' szoEpigraphSet f₀ f) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b, ?_⟩
    rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    linarith [show b ≤ f₀ p.1 from hb ⟨p.1, hp₂, rfl⟩]
  refine le_antisymm (csInf_le_csInf hbdd_epi (hfeas.image f₀) hsub)
    (le_csInf ((hfeas.image f₀).mono hsub) ?_)
  rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
  linarith [csInf_le hbdd (mem_image_of_mem f₀ hp₂)]

end EpigraphProps

end FeasibleAndEpigraph

/-! ### 2. Smoothness bounds, maximal constants, and infimal domain constants -/

section SmoothnessAndConstants

variable {d m : ℕ}

/-- Global $C^1$ smoothness and Lipschitz bounds on the objective $f_0$ and constraints
$f_1, \dots, f_m$: each function is $C^1$ on $\mathbb{R}^d$ with global function Lipschitz constant
$L_0$ (resp. $L_i$) and global gradient Lipschitz constant $M_0$ (resp. $M_i$). -/
def HasSmoothnessBounds (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (L₀ : ℝ) (L : Fin m → ℝ) (M₀ : ℝ) (M : Fin m → ℝ) : Prop :=
  ContDiff ℝ 1 f₀ ∧
    (∀ x₁ x₂, |f₀ x₁ - f₀ x₂| ≤ L₀ * ‖x₁ - x₂‖) ∧
    (∀ x₁ x₂, ‖gradient f₀ x₁ - gradient f₀ x₂‖ ≤ M₀ * ‖x₁ - x₂‖) ∧
    ∀ i, ContDiff ℝ 1 (f i) ∧
      (∀ x₁ x₂, |f i x₁ - f i x₂| ≤ L i * ‖x₁ - x₂‖) ∧
      (∀ x₁ x₂, ‖gradient (f i) x₁ - gradient (f i) x₂‖ ≤ M i * ‖x₁ - x₂‖)

theorem hasSmoothnessBounds_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (L₀ : ℝ) (L : Fin m → ℝ) (M₀ : ℝ) (M : Fin m → ℝ) :
    HasSmoothnessBounds f₀ f L₀ L M₀ M =
      (ContDiff ℝ 1 f₀ ∧ (∀ x₁ x₂, |f₀ x₁ - f₀ x₂| ≤ L₀ * ‖x₁ - x₂‖) ∧
        (∀ x₁ x₂, ‖gradient f₀ x₁ - gradient f₀ x₂‖ ≤ M₀ * ‖x₁ - x₂‖) ∧
        ∀ i, ContDiff ℝ 1 (f i) ∧ (∀ x₁ x₂, |f i x₁ - f i x₂| ≤ L i * ‖x₁ - x₂‖) ∧
          (∀ x₁ x₂, ‖gradient (f i) x₁ - gradient (f i) x₂‖ ≤ M i * ‖x₁ - x₂‖)) := rfl

@[simp, grind =] theorem hasSmoothnessBounds_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ} :
    HasSmoothnessBounds f₀ f L₀ L M₀ M ↔
      ContDiff ℝ 1 f₀ ∧ (∀ x₁ x₂, |f₀ x₁ - f₀ x₂| ≤ L₀ * ‖x₁ - x₂‖) ∧
        (∀ x₁ x₂, ‖gradient f₀ x₁ - gradient f₀ x₂‖ ≤ M₀ * ‖x₁ - x₂‖) ∧
        ∀ i, ContDiff ℝ 1 (f i) ∧ (∀ x₁ x₂, |f i x₁ - f i x₂| ≤ L i * ‖x₁ - x₂‖) ∧
          (∀ x₁ x₂, ‖gradient (f i) x₁ - gradient (f i) x₂‖ ≤ M i * ‖x₁ - x₂‖) := Iff.rfl

private lemma nonneg_of_mul_norm_ge {K : ℝ}
    (h : ∃ x₁ x₂ : EuclideanSpace ℝ (Fin d), x₁ ≠ x₂ ∧ 0 ≤ K * ‖x₁ - x₂‖) : 0 ≤ K := by
  obtain ⟨x₁, x₂, hne, hle⟩ := h
  exact nonneg_of_mul_nonneg_left hle (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

private lemma exists_ne_euclideanSpace [NeZero d] : ∃ x : EuclideanSpace ℝ (Fin d), x ≠ 0 := by
  refine ⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), fun h ↦ ?_⟩
  have h0 : EuclideanSpace.single (0 : Fin d) (1 : ℝ) (0 : Fin d) = 0 := by rw [h]; rfl
  simp at h0

/-- Any function $g : \mathbb{R}^d \to \mathbb{R}$ differentiable at $x$ and globally $K$-Lipschitz
with $0 \le K$ satisfies $\|\nabla g(x)\| \le K$. -/
theorem norm_gradient_le_of_lip {g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ g x) (hK : 0 ≤ K)
    (hlip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖) : ‖gradient g x‖ ≤ K := by
  set v := gradient g x
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hK
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt g (innerSL ℝ v) (x + (0 : ℝ) • v) := by
      simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (‖v‖ ^ 2) 0 := by
      simpa [Function.comp_def, real_inner_self_eq_norm_sq] using
        (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (mem_Ioi.mp ht))
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope (fun s : ℝ ↦ g (x + s • v)) 0 t ≤ K * ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht]
      have h2 := hlip (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at h2
      linarith [le_abs_self (g (x + t • v) - g x)]
    exact le_of_mul_le_mul_right (by simpa [sq] using le_of_tendsto hslope hle_ev) hv_pos

namespace HasSmoothnessBounds

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- Continuous differentiability of the objective $f_0$. -/
theorem contDiff_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) : ContDiff ℝ 1 f₀ := h.1

/-- Global $L_0$-Lipschitz bound for the objective $f_0$. -/
theorem abs_sub_obj_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) : |f₀ x₁ - f₀ x₂| ≤ L₀ * ‖x₁ - x₂‖ := h.2.1 x₁ x₂

/-- Global $M_0$-Lipschitz bound for $\nabla f_0$. -/
theorem norm_gradient_obj_sub_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f₀ x₁ - gradient f₀ x₂‖ ≤ M₀ * ‖x₁ - x₂‖ := h.2.2.1 x₁ x₂

/-- Continuous differentiability of constraint $f_i$. -/
theorem contDiff_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    ContDiff ℝ 1 (f i) := (h.2.2.2 i).1

/-- Global $L_i$-Lipschitz bound for constraint $f_i$. -/
theorem abs_sub_constraint_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    |f i x₁ - f i x₂| ≤ L i * ‖x₁ - x₂‖ := (h.2.2.2 i).2.1 x₁ x₂

/-- Global $M_i$-Lipschitz bound for $\nabla f_i$. -/
theorem norm_gradient_constraint_sub_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (f i) x₁ - gradient (f i) x₂‖ ≤ M i * ‖x₁ - x₂‖ := (h.2.2.2 i).2.2 x₁ x₂

/-- Continuity of the objective $f_0$. -/
theorem continuous_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) : Continuous f₀ :=
  h.contDiff_obj.continuous

/-- Continuity of every constraint $f_i$. -/
theorem continuous_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    Continuous (f i) := (h.contDiff_constraint i).continuous

/-- Global differentiability of the objective $f_0$. -/
theorem differentiable_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) : Differentiable ℝ f₀ :=
  h.contDiff_obj.differentiable one_ne_zero

/-- Global differentiability of every constraint $f_i$. -/
theorem differentiable_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    Differentiable ℝ (f i) := (h.contDiff_constraint i).differentiable one_ne_zero

/-- Pointwise `HasGradientAt` for $f_0$ with `gradient f₀ x`. -/
theorem hasGradientAt_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (x : EuclideanSpace ℝ (Fin d)) : HasGradientAt f₀ (gradient f₀ x) x :=
  (h.differentiable_obj x).hasGradientAt

/-- Pointwise `HasGradientAt` for $f_i$ with `gradient (f i) x`. -/
theorem hasGradientAt_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : HasGradientAt (f i) (gradient (f i) x) x :=
  (h.differentiable_constraint i x).hasGradientAt

/-- Pointwise `HasFDerivAt` for $f_0$ via `innerSL ℝ (gradient f₀ x)`. -/
theorem hasFDerivAt_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt f₀ (innerSL ℝ (gradient f₀ x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt_obj x)

/-- Pointwise `HasFDerivAt` for $f_i$ via `innerSL ℝ (gradient (f i) x)`. -/
theorem hasFDerivAt_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (f i) (innerSL ℝ (gradient (f i) x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt_constraint i x)

/-- Continuity of the gradient field $\nabla f_0$. -/
theorem continuous_gradient_obj (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) :
    Continuous (gradient f₀) := by
  change Continuous fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f₀ x)
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    (h.contDiff_obj.continuous_fderiv one_ne_zero)

/-- Continuity of each constraint gradient field $\nabla f_i$. -/
theorem continuous_gradient_constraint (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    Continuous (gradient (f i)) := by
  change Continuous fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (f i) x)
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    ((h.contDiff_constraint i).continuous_fderiv one_ne_zero)

/-- In positive dimension ($d \ge 1$), the objective Lipschitz constant $L_0$ is nonnegative. -/
theorem obj_lip_nonneg [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) : 0 ≤ L₀ := by
  obtain ⟨v, hv⟩ := exists_ne_euclideanSpace (d := d)
  exact nonneg_of_mul_norm_ge ⟨v, 0, hv, (abs_nonneg _).trans (h.abs_sub_obj_le v 0)⟩

/-- In positive dimension ($d \ge 1$), each constraint Lipschitz constant $L_i$ is nonnegative. -/
theorem constraint_lip_nonneg [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    0 ≤ L i := by
  obtain ⟨v, hv⟩ := exists_ne_euclideanSpace (d := d)
  exact nonneg_of_mul_norm_ge ⟨v, 0, hv, (abs_nonneg _).trans (h.abs_sub_constraint_le i v 0)⟩

/-- In positive dimension ($d \ge 1$), the objective smoothness constant $M_0$ is nonnegative. -/
theorem obj_smooth_nonneg [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) : 0 ≤ M₀ := by
  obtain ⟨v, hv⟩ := exists_ne_euclideanSpace (d := d)
  exact nonneg_of_mul_norm_ge ⟨v, 0, hv, (norm_nonneg _).trans (h.norm_gradient_obj_sub_le v 0)⟩

/-- In positive dimension ($d \ge 1$), each constraint smoothness constant $M_i$ is nonnegative. -/
theorem constraint_smooth_nonneg [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) :
    0 ≤ M i := by
  obtain ⟨v, hv⟩ := exists_ne_euclideanSpace (d := d)
  exact nonneg_of_mul_norm_ge
    ⟨v, 0, hv, (norm_nonneg _).trans (h.norm_gradient_constraint_sub_le i v 0)⟩

/-- Bridge from `HasSmoothnessBounds` to `TauCeti.HasLipschitzGrad M₀ f₀ (gradient f₀)` in positive
dimension. -/
theorem hasLipschitzGrad_obj [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) :
    TauCeti.HasLipschitzGrad M₀ f₀ (gradient f₀) :=
  ⟨h.obj_smooth_nonneg, h.hasFDerivAt_obj, h.norm_gradient_obj_sub_le⟩

/-- Bridge from `HasSmoothnessBounds` to `TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i))`
in positive dimension. -/
theorem hasLipschitzGrad_constraint [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (i : Fin m) : TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i)) :=
  ⟨h.constraint_smooth_nonneg i, h.hasFDerivAt_constraint i, h.norm_gradient_constraint_sub_le i⟩

/-- Objective gradient norm bound $\|\nabla f_0(x)\| \le L_0$ when $0 \le L_0$. -/
theorem norm_gradient_obj_le_of_nonneg (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hL₀ : 0 ≤ L₀)
    (x : EuclideanSpace ℝ (Fin d)) : ‖gradient f₀ x‖ ≤ L₀ :=
  norm_gradient_le_of_lip (h.differentiable_obj x) hL₀ h.abs_sub_obj_le

/-- Objective gradient norm bound $\|\nabla f_0(x)\| \le L_0$ in positive dimension. -/
theorem norm_gradient_obj_le [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (x : EuclideanSpace ℝ (Fin d)) : ‖gradient f₀ x‖ ≤ L₀ :=
  h.norm_gradient_obj_le_of_nonneg h.obj_lip_nonneg x

/-- Constraint gradient norm bound $\|\nabla f_i(x)\| \le L_i$ when $0 \le L_i$. -/
theorem norm_gradient_constraint_le_of_nonneg (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) {i : Fin m}
    (hLi : 0 ≤ L i) (x : EuclideanSpace ℝ (Fin d)) : ‖gradient (f i) x‖ ≤ L i :=
  norm_gradient_le_of_lip (h.differentiable_constraint i x) hLi (h.abs_sub_constraint_le i)

/-- Constraint gradient norm bound $\|\nabla f_i(x)\| \le L_i$ in positive dimension. -/
theorem norm_gradient_constraint_le [NeZero d] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) : ‖gradient (f i) x‖ ≤ L i :=
  h.norm_gradient_constraint_le_of_nonneg (h.constraint_lip_nonneg i) x

end HasSmoothnessBounds

/-- Maximal constraint Lipschitz constant $L_{\max} := \max_{i \in \mathbb{Z}_1^m} L_i$ for a
nonempty constraint family ($m \ge 1$). -/
def maxLipConst [NeZero m] (L : Fin m → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty L

theorem maxLipConst_def [NeZero m] (L : Fin m → ℝ) :
    maxLipConst L = Finset.univ.sup' Finset.univ_nonempty L := rfl

/-- Each constraint constant $L_i$ is bounded above by `maxLipConst L`. -/
theorem le_maxLipConst [NeZero m] (L : Fin m → ℝ) (i : Fin m) : L i ≤ maxLipConst L :=
  Finset.le_sup' L (Finset.mem_univ i)

@[simp, grind =] theorem maxLipConst_le_iff [NeZero m] {L : Fin m → ℝ} {c : ℝ} :
    maxLipConst L ≤ c ↔ ∀ i, L i ≤ c := by simp [maxLipConst_def]

/-- Attainability of `maxLipConst L` by some constraint index $i$. -/
theorem exists_eq_maxLipConst [NeZero m] (L : Fin m → ℝ) : ∃ i, L i = maxLipConst L := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
  exact ⟨i, hi.symm⟩

/-- Maximal constraint gradient-Lipschitz constant $M_{\max} := \max_{i \in \mathbb{Z}_1^m} M_i$
for a nonempty constraint family ($m \ge 1$). -/
def maxSmoothConst [NeZero m] (M : Fin m → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty M

theorem maxSmoothConst_def [NeZero m] (M : Fin m → ℝ) :
    maxSmoothConst M = Finset.univ.sup' Finset.univ_nonempty M := rfl

/-- Each constraint smoothness constant $M_i$ is bounded above by `maxSmoothConst M`. -/
theorem le_maxSmoothConst [NeZero m] (M : Fin m → ℝ) (i : Fin m) : M i ≤ maxSmoothConst M :=
  Finset.le_sup' M (Finset.mem_univ i)

@[simp, grind =] theorem maxSmoothConst_le_iff [NeZero m] {M : Fin m → ℝ} {c : ℝ} :
    maxSmoothConst M ≤ c ↔ ∀ i, M i ≤ c := by simp [maxSmoothConst_def]

/-- Attainability of `maxSmoothConst M` by some constraint index $i$. -/
theorem exists_eq_maxSmoothConst [NeZero m] (M : Fin m → ℝ) : ∃ i, M i = maxSmoothConst M := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty M
  exact ⟨i, hi.symm⟩

/-- Infimal Lipschitz constant of $g$ over $\Omega$:
$L_{\mathrm{inf}}(\Omega, g) := \inf \{K \in \mathbb{R} :
|g(x_1) - g(x_2)| \le K \|x_1 - x_2\|, \; \forall x_1, x_2 \in \Omega\}$. -/
def infLipConstOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖}

theorem infLipConstOn_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    infLipConstOn Ω g = sInf {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖} := rfl

/-- Infimal gradient-Lipschitz constant of $g$ over $\Omega$:
$M_{\mathrm{inf}}(\Omega, g) := \inf \{K \in \mathbb{R} :
\|\nabla g(x_1) - \nabla g(x_2)\| \le K \|x_1 - x_2\|, \; \forall x_1, x_2 \in \Omega\}$. -/
def infSmoothConstOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖}

theorem infSmoothConstOn_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    infSmoothConstOn Ω g =
      sInf {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖} := rfl

private lemma bddBelow_of_nontrivial_dom {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nontrivial) (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hnn : ∀ x₁ x₂, 0 ≤ Ψ x₁ x₂) :
    BddBelow {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, Ψ x₁ x₂ ≤ K * ‖x₁ - x₂‖} := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hΩ
  exact ⟨0, fun K hK ↦ nonneg_of_mul_norm_ge
    ⟨x₁, x₂, hne, (hnn x₁ x₂).trans (hK x₁ hx₁ x₂ hx₂)⟩⟩

section InfConstProps

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Whenever $\Omega$ contains at least two distinct points and $g$ admits some Lipschitz constant
on $\Omega$, `0 ≤ infLipConstOn Ω g`. -/
theorem infLipConstOn_nonneg_of_nontrivial (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖}.Nonempty) :
    0 ≤ infLipConstOn Ω g := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hxy⟩ := hΩ
  exact le_csInf hne fun K hK ↦ nonneg_of_mul_norm_ge
    ⟨x₁, x₂, hxy, (abs_nonneg _).trans (hK x₁ hx₁ x₂ hx₂)⟩

/-- Whenever $\Omega$ contains at least two distinct points, any Lipschitz constant $K$ for $g$ on
$\Omega$ bounds `infLipConstOn Ω g` from above. -/
theorem infLipConstOn_le_of_nontrivial {K : ℝ} (hΩ : Ω.Nontrivial)
    (hK : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖) : infLipConstOn Ω g ≤ K :=
  csInf_le (bddBelow_of_nontrivial_dom hΩ (fun x₁ x₂ ↦ |g x₁ - g x₂|) fun _ _ ↦ abs_nonneg _) hK

private lemma abs_sub_le_infLipConstOn_mul_aux
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖}.Nonempty)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    |g x₁ - g x₂| ≤ infLipConstOn Ω g * ‖x₁ - x₂‖ := by
  by_cases hxy : x₁ = x₂
  · subst hxy; simp
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact (div_le_iff₀ hpos).mp (le_csInf hne fun K hK ↦ (div_le_iff₀ hpos).mpr (hK x₁ hx₁ x₂ hx₂))

/-- Nonnegativity and attainment of the Lipschitz bound at `infLipConstOn Ω g` on a nontrivial
domain $\Omega$ whenever a finite Lipschitz constant exists on $\Omega$. -/
theorem nonneg_and_abs_sub_le_infLipConstOn_mul (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖}.Nonempty) :
    0 ≤ infLipConstOn Ω g ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ infLipConstOn Ω g * ‖x₁ - x₂‖ :=
  ⟨infLipConstOn_nonneg_of_nontrivial hΩ hne,
    fun _ hx₁ _ hx₂ ↦ abs_sub_le_infLipConstOn_mul_aux hne hx₁ hx₂⟩

/-- For any $L' > L_{\mathrm{inf}}(\Omega, g)$ on a nontrivial domain $\Omega$ with nonempty
Lipschitz set, there exists $\tilde{L} \in [0, L')$ satisfying the Lipschitz bound on $\Omega$, and
$L'$ itself is a Lipschitz constant on $\Omega$. -/
theorem exists_lt_and_abs_sub_le_of_infLipConstOn_lt {L' : ℝ} (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ K * ‖x₁ - x₂‖}.Nonempty)
    (hL' : infLipConstOn Ω g < L') :
    (∃ L_tilde, 0 ≤ L_tilde ∧ L_tilde < L' ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ L_tilde * ‖x₁ - x₂‖) ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |g x₁ - g x₂| ≤ L' * ‖x₁ - x₂‖ :=
  ⟨⟨infLipConstOn Ω g, infLipConstOn_nonneg_of_nontrivial hΩ hne, hL',
    fun _ hx₁ _ hx₂ ↦ abs_sub_le_infLipConstOn_mul_aux hne hx₁ hx₂⟩,
    fun _ hx₁ _ hx₂ ↦ (abs_sub_le_infLipConstOn_mul_aux hne hx₁ hx₂).trans
      (mul_le_mul_of_nonneg_right hL'.le (norm_nonneg _))⟩

/-- Whenever $\Omega$ contains at least two distinct points and $\nabla g$ admits some Lipschitz
constant on $\Omega$, `0 ≤ infSmoothConstOn Ω g`. -/
theorem infSmoothConstOn_nonneg_of_nontrivial (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖}.Nonempty) :
    0 ≤ infSmoothConstOn Ω g := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hxy⟩ := hΩ
  exact le_csInf hne fun K hK ↦ nonneg_of_mul_norm_ge
    ⟨x₁, x₂, hxy, (norm_nonneg _).trans (hK x₁ hx₁ x₂ hx₂)⟩

/-- Whenever $\Omega$ contains at least two distinct points, any Lipschitz constant $K$ for
$\nabla g$ on $\Omega$ bounds `infSmoothConstOn Ω g` from above. -/
theorem infSmoothConstOn_le_of_nontrivial {K : ℝ} (hΩ : Ω.Nontrivial)
    (hK : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖) :
    infSmoothConstOn Ω g ≤ K :=
  csInf_le (bddBelow_of_nontrivial_dom hΩ (fun x₁ x₂ ↦ ‖gradient g x₁ - gradient g x₂‖)
    fun _ _ ↦ norm_nonneg _) hK

private lemma norm_gradient_sub_le_infSmoothConstOn_mul_aux
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖}.Nonempty)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    ‖gradient g x₁ - gradient g x₂‖ ≤ infSmoothConstOn Ω g * ‖x₁ - x₂‖ := by
  by_cases hxy : x₁ = x₂
  · subst hxy; simp
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact (div_le_iff₀ hpos).mp (le_csInf hne fun K hK ↦ (div_le_iff₀ hpos).mpr (hK x₁ hx₁ x₂ hx₂))

/-- Nonnegativity and attainment of the gradient Lipschitz bound at `infSmoothConstOn Ω g` on a
nontrivial domain $\Omega$ whenever a finite gradient Lipschitz constant exists on $\Omega$. -/
theorem nonneg_and_norm_gradient_sub_le_infSmoothConstOn_mul (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖}.Nonempty) :
    0 ≤ infSmoothConstOn Ω g ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ infSmoothConstOn Ω g * ‖x₁ - x₂‖ :=
  ⟨infSmoothConstOn_nonneg_of_nontrivial hΩ hne,
    fun _ hx₁ _ hx₂ ↦ norm_gradient_sub_le_infSmoothConstOn_mul_aux hne hx₁ hx₂⟩

/-- For any $M' > M_{\mathrm{inf}}(\Omega, g)$ on a nontrivial domain $\Omega$ with nonempty
gradient-Lipschitz set, there exists $\tilde{M} \in [0, M')$ satisfying the gradient Lipschitz
bound on $\Omega$, and $M'$ itself is a gradient Lipschitz constant on $\Omega$. -/
theorem exists_lt_and_norm_gradient_sub_le_of_infSmoothConstOn_lt {M' : ℝ} (hΩ : Ω.Nontrivial)
    (hne : {K : ℝ | ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω,
      ‖gradient g x₁ - gradient g x₂‖ ≤ K * ‖x₁ - x₂‖}.Nonempty)
    (hM' : infSmoothConstOn Ω g < M') :
    (∃ M_tilde, 0 ≤ M_tilde ∧ M_tilde < M' ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ M_tilde * ‖x₁ - x₂‖) ∧
      ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖gradient g x₁ - gradient g x₂‖ ≤ M' * ‖x₁ - x₂‖ :=
  ⟨⟨infSmoothConstOn Ω g, infSmoothConstOn_nonneg_of_nontrivial hΩ hne, hM',
    fun _ hx₁ _ hx₂ ↦ norm_gradient_sub_le_infSmoothConstOn_mul_aux hne hx₁ hx₂⟩,
    fun _ hx₁ _ hx₂ ↦ (norm_gradient_sub_le_infSmoothConstOn_mul_aux hne hx₁ hx₂).trans
      (mul_le_mul_of_nonneg_right hM'.le (norm_nonneg _))⟩

end InfConstProps

/-- In positive dimension ($d \ge 1$), under continuous constraints and a strictly feasible point
$x_0$, the feasible set `szoFeasibleSet f` contains at least two distinct points. -/
theorem nontrivial_szoFeasibleSet_of_isStrictlyFeasible [NeZero d]
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, Continuous (f i))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : IsStrictlyFeasible f x₀) :
    (szoFeasibleSet f).Nontrivial := by
  have hint := mem_interior_szoFeasibleSet_of_isStrictlyFeasible hf hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℝ (Fin d) := x₀ + (r / 2) • e
  have hy_dist : dist y x₀ < r := by
    rw [dist_eq_norm, show y - x₀ = (r / 2) • e by simp [y], norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hy_ne : y ≠ x₀ := fun h ↦ by
    have h0 : ‖y - x₀‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [show y - x₀ = (r / 2) • e by simp [y], norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)] at h0
    linarith
  exact ⟨y, hball hy_dist, x₀, hx₀.mem_szoFeasibleSet, hy_ne⟩

namespace HasSmoothnessBounds

variable [NeZero d] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- Under `HasSmoothnessBounds` in positive dimension with $m \ge 1$, `0 ≤ maxLipConst L`. -/
theorem maxLipConst_nonneg [NeZero m] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) :
    0 ≤ maxLipConst L := (h.constraint_lip_nonneg 0).trans (le_maxLipConst L 0)

/-- Under `HasSmoothnessBounds` in positive dimension with $m \ge 1$, `0 ≤ maxSmoothConst M`. -/
theorem maxSmoothConst_nonneg [NeZero m] (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) :
    0 ≤ maxSmoothConst M := (h.constraint_smooth_nonneg 0).trans (le_maxSmoothConst M 0)

/-- Uniform constraint gradient norm bound $\|\nabla f_i(x)\| \le L_{\max}$ in positive
dimension. -/
theorem norm_gradient_constraint_le_maxLipConst [NeZero m]
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (f i) x‖ ≤ maxLipConst L :=
  (h.norm_gradient_constraint_le i x).trans (le_maxLipConst L i)

/-- Under `HasSmoothnessBounds` and strict feasibility in positive dimension, each domain infimal
Lipschitz constant satisfies $0 \le L_{i,\mathrm{inf}} \le L_i$. -/
theorem infLipConstOn_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : IsStrictlyFeasible f x₀) (i : Fin m) :
    0 ≤ infLipConstOn (szoFeasibleSet f) (f i) ∧
      infLipConstOn (szoFeasibleSet f) (f i) ≤ L i := by
  have hΩ := nontrivial_szoFeasibleSet_of_isStrictlyFeasible h.continuous_constraint hx₀
  have hmem : L i ∈ {K : ℝ | ∀ x₁ ∈ szoFeasibleSet f, ∀ x₂ ∈ szoFeasibleSet f,
      |f i x₁ - f i x₂| ≤ K * ‖x₁ - x₂‖} := fun x₁ _ x₂ _ ↦ h.abs_sub_constraint_le i x₁ x₂
  exact ⟨infLipConstOn_nonneg_of_nontrivial hΩ ⟨L i, hmem⟩, infLipConstOn_le_of_nontrivial hΩ hmem⟩

/-- Under `HasSmoothnessBounds` and strict feasibility in positive dimension, each domain infimal
smoothness constant satisfies $0 \le M_{i,\mathrm{inf}} \le M_i$. -/
theorem infSmoothConstOn_le (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : IsStrictlyFeasible f x₀) (i : Fin m) :
    0 ≤ infSmoothConstOn (szoFeasibleSet f) (f i) ∧
      infSmoothConstOn (szoFeasibleSet f) (f i) ≤ M i := by
  have hΩ := nontrivial_szoFeasibleSet_of_isStrictlyFeasible h.continuous_constraint hx₀
  have hmem : M i ∈ {K : ℝ | ∀ x₁ ∈ szoFeasibleSet f, ∀ x₂ ∈ szoFeasibleSet f,
      ‖gradient (f i) x₁ - gradient (f i) x₂‖ ≤ K * ‖x₁ - x₂‖} :=
    fun x₁ _ x₂ _ ↦ h.norm_gradient_constraint_sub_le i x₁ x₂
  exact ⟨infSmoothConstOn_nonneg_of_nontrivial hΩ ⟨M i, hmem⟩,
    infSmoothConstOn_le_of_nontrivial hΩ hmem⟩

end HasSmoothnessBounds

end SmoothnessAndConstants

/-! ### 3. Feasible sublevel sets, compactness, and global attainment -/

section SublevelSets

variable {d m : ℕ}

/-- Feasible sublevel set $\mathcal{P}_\beta := \{x \in \Omega : f_0(x) \le \beta\}$. -/
def szoSublevelSet (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ szoFeasibleSet f | f₀ x ≤ β}

theorem szoSublevelSet_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    szoSublevelSet f₀ f β = {x ∈ szoFeasibleSet f | f₀ x ≤ β} := rfl

@[simp, grind =] theorem mem_szoSublevelSet_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ szoSublevelSet f₀ f β ↔ x ∈ szoFeasibleSet f ∧ f₀ x ≤ β := Iff.rfl

/-- Every feasible sublevel set is a subset of `szoFeasibleSet f`. -/
theorem szoSublevelSet_subset_szoFeasibleSet (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) :
    szoSublevelSet f₀ f β ⊆ szoFeasibleSet f := fun _ hx ↦ hx.1

/-- Bounded-sublevel assumption around initial point $x_0$: $\mathcal{P}_\beta$ is bounded and
contains $x_0$. -/
def HasBoundedSublevel (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  Bornology.IsBounded (szoSublevelSet f₀ f β) ∧ x₀ ∈ szoSublevelSet f₀ f β

theorem hasBoundedSublevel_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    HasBoundedSublevel f₀ f x₀ β =
      (Bornology.IsBounded (szoSublevelSet f₀ f β) ∧ x₀ ∈ szoSublevelSet f₀ f β) := rfl

@[simp, grind =] theorem hasBoundedSublevel_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ} :
    HasBoundedSublevel f₀ f x₀ β ↔
      Bornology.IsBounded (szoSublevelSet f₀ f β) ∧ x₀ ∈ szoSublevelSet f₀ f β := Iff.rfl

section SublevelProps

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Convexity of $\mathcal{P}_\beta$ when $f_0$ and all $f_i$ are convex. -/
theorem convex_szoSublevelSet (hf₀ : ConvexOn ℝ Set.univ f₀)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (β : ℝ) : Convex ℝ (szoSublevelSet f₀ f β) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_szoFeasibleSet hf hx.1 hy.1 ha hb hab, ?_⟩
  have h0 := hf₀.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h0
  have habβ : a * β + b * β = β := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

/-- Closedness of $\mathcal{P}_\beta$ when $f_0$ and all $f_i$ are continuous. -/
theorem isClosed_szoSublevelSet (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) (β : ℝ) :
    IsClosed (szoSublevelSet f₀ f β) :=
  (isClosed_szoFeasibleSet hf).inter (isClosed_le hf₀ continuous_const)

/-- Compactness of any bounded feasible sublevel set $\mathcal{P}_\beta$ under continuous $f_0$ and
$f_i$. -/
theorem isCompact_szoSublevelSet {β : ℝ} (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i))
    (hbdd : Bornology.IsBounded (szoSublevelSet f₀ f β)) : IsCompact (szoSublevelSet f₀ f β) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_szoSublevelSet hf₀ hf β) hbdd

/-- Under `HasBoundedSublevel`, $\mathcal{P}_\beta$ is nonempty. -/
theorem HasBoundedSublevel.nonempty_szoSublevelSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : HasBoundedSublevel f₀ f x₀ β) : (szoSublevelSet f₀ f β).Nonempty := ⟨x₀, h.2⟩

/-- Under `HasBoundedSublevel`, the feasible set $\Omega$ is nonempty. -/
theorem HasBoundedSublevel.nonempty_szoFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : HasBoundedSublevel f₀ f x₀ β) : (szoFeasibleSet f).Nonempty := ⟨x₀, h.2.1⟩

/-- Under `HasBoundedSublevel` and continuity of $f_0$ and $f_i$, $\mathcal{P}_\beta$ is compact. -/
theorem HasBoundedSublevel.isCompact_szoSublevelSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : HasBoundedSublevel f₀ f x₀ β) (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) :
    IsCompact (szoSublevelSet f₀ f β) :=
  Papers.arxiv_2211_02645.isCompact_szoSublevelSet hf₀ hf h.1

/-- Under `HasBoundedSublevel` and continuity of $f_0$ and $f_i$, the objective values on $\Omega$
are bounded from below. -/
theorem bddBelow_image_szoFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) (hsub : HasBoundedSublevel f₀ f x₀ β) :
    BddBelow (f₀ '' szoFeasibleSet f) := by
  obtain ⟨b, hb⟩ := (hsub.isCompact_szoSublevelSet hf₀ hf).bddBelow_image hf₀.continuousOn
  have hb_x₀ : b ≤ f₀ x₀ := hb (mem_image_of_mem f₀ hsub.2)
  refine ⟨b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxβ : f₀ x ≤ β
  · exact hb (mem_image_of_mem f₀ ⟨hx, hxβ⟩)
  · linarith [hsub.2.2]

/-- Under `HasBoundedSublevel` and continuity of $f_0$ and $f_i$, $f_0$ attains its global minimum
on $\Omega$ at a point inside $\mathcal{P}_\beta \subseteq \Omega$. -/
theorem exists_isMinOn_szoFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) (hsub : HasBoundedSublevel f₀ f x₀ β) :
    ∃ xStar ∈ szoFeasibleSet f, IsMinOn f₀ (szoFeasibleSet f) xStar := by
  obtain ⟨xStar, hxStar_sub, hmin_sub⟩ :=
    (hsub.isCompact_szoSublevelSet hf₀ hf).exists_isMinOn hsub.nonempty_szoSublevelSet
      hf₀.continuousOn
  refine ⟨xStar, hxStar_sub.1, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  by_cases hyβ : f₀ y ≤ β
  · exact hmin_sub ⟨hy, hyβ⟩
  · have hle_x₀ : f₀ xStar ≤ f₀ x₀ := hmin_sub hsub.2
    linarith [hsub.2.2]

/-- Under `HasBoundedSublevel` and continuity of $f_0$ and $f_i$, the infimum of $f_0$ over
$\Omega$ coincides with its infimum over the compact sublevel set $\mathcal{P}_\beta$. -/
theorem sInf_image_szoFeasibleSet_eq_sInf_image_szoSublevelSet
    {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) (hsub : HasBoundedSublevel f₀ f x₀ β) :
    sInf (f₀ '' szoFeasibleSet f) = sInf (f₀ '' szoSublevelSet f₀ f β) := by
  have hbdd := bddBelow_image_szoFeasibleSet hf₀ hf hsub
  have himg_sub : f₀ '' szoSublevelSet f₀ f β ⊆ f₀ '' szoFeasibleSet f :=
    image_mono (szoSublevelSet_subset_szoFeasibleSet f₀ f β)
  have hbdd_sub : BddBelow (f₀ '' szoSublevelSet f₀ f β) := hbdd.mono himg_sub
  refine le_antisymm (csInf_le_csInf hbdd (hsub.nonempty_szoSublevelSet.image f₀) himg_sub)
    (le_csInf (hsub.nonempty_szoFeasibleSet.image f₀) ?_)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxβ : f₀ x ≤ β
  · exact csInf_le hbdd_sub (mem_image_of_mem f₀ ⟨hx, hxβ⟩)
  · linarith [csInf_le hbdd_sub (mem_image_of_mem f₀ hsub.2), hsub.2.2]

end SublevelProps

end SublevelSets

/-! ### 4. Active constraint set, gradient nonvanishing qualification, and interior closed balls -/

section ActiveSetAndInterior

variable {d m : ℕ}

/-- Active constraint index set $\mathcal{A}(x) := \{i \in \mathbb{Z}_1^m : f_i(x) = 0\}$. -/
def szoActiveSet (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ f i x = 0

theorem szoActiveSet_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    szoActiveSet f x = Finset.univ.filter fun i ↦ f i x = 0 := rfl

@[simp, grind =] theorem mem_szoActiveSet_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin m} : i ∈ szoActiveSet f x ↔ f i x = 0 := by
  simp [szoActiveSet_def]

/-- Weakened active-gradient nonvanishing qualification at $x_c$:
$\nabla f_i(x_c) \ne 0$ for every $i \in \mathcal{A}(x_c)$. -/
def HasNonzeroActiveGradients (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i ∈ szoActiveSet f x_c, gradient (f i) x_c ≠ 0

theorem hasNonzeroActiveGradients_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) :
    HasNonzeroActiveGradients f x_c = ∀ i ∈ szoActiveSet f x_c, gradient (f i) x_c ≠ 0 := rfl

@[simp, grind =] theorem hasNonzeroActiveGradients_iff {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {x_c : EuclideanSpace ℝ (Fin d)} :
    HasNonzeroActiveGradients f x_c ↔ ∀ i ∈ szoActiveSet f x_c, gradient (f i) x_c ≠ 0 := Iff.rfl

section ActiveProps

variable {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}

/-- At any strictly feasible point, the active constraint set is empty. -/
theorem IsStrictlyFeasible.szoActiveSet_eq_empty {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsStrictlyFeasible f x) : szoActiveSet f x = ∅ := by ext i; simp [(hx i).ne]

/-- A feasible point with empty active set is strictly feasible. -/
theorem isStrictlyFeasible_of_mem_szoFeasibleSet_of_szoActiveSet_eq_empty
    {x : EuclideanSpace ℝ (Fin d)} (hfeas : x ∈ szoFeasibleSet f) (hact : szoActiveSet f x = ∅) :
    IsStrictlyFeasible f x := fun i ↦ by
  refine lt_of_le_of_ne (hfeas i) fun h0 ↦ ?_
  have hmem : i ∈ szoActiveSet f x := mem_szoActiveSet_iff.mpr h0
  exact Finset.notMem_empty i (hact ▸ hmem)

/-- Linear Independence Constraint Qualification (LICQ) on the active constraint gradients implies
`HasNonzeroActiveGradients`. -/
theorem hasNonzeroActiveGradients_of_linearIndependent {x_c : EuclideanSpace ℝ (Fin d)}
    (hlicq : LinearIndependent ℝ (fun i : szoActiveSet f x_c ↦ gradient (f i) x_c)) :
    HasNonzeroActiveGradients f x_c :=
  fun i hi ↦ hlicq.ne_zero ⟨i, hi⟩

/-- For any convex constraint $f_i$ differentiable at $x_c$, active at $x_c$ ($f_i(x_c) = 0$), and
strictly negative at $x_0$, the directional derivative toward $x_0$ is strictly negative:
$\langle \nabla f_i(x_c), x_0 - x_c \rangle < 0$. -/
theorem inner_gradient_lt_zero_of_mem_szoActiveSet {x_c x₀ : EuclideanSpace ℝ (Fin d)} {i : Fin m}
    (hf : ConvexOn ℝ Set.univ (f i)) (hd : DifferentiableAt ℝ (f i) x_c)
    (hi : i ∈ szoActiveSet f x_c) (hx₀ : IsStrictlyFeasible f x₀) :
    ⟪gradient (f i) x_c, x₀ - x_c⟫ < 0 := by
  have htan := hf.add_inner_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.hasGradientAt) x₀
  rw [mem_szoActiveSet_iff.mp hi, zero_add] at htan
  exact htan.trans_lt (hx₀ i)

/-- Under convex constraints and Slater's strict feasibility condition, `HasNonzeroActiveGradients`
holds automatically at every point $x_c$ where the constraints are differentiable. -/
theorem hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible
    {x_c x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hd : ∀ i, DifferentiableAt ℝ (f i) x_c)
    (hx₀ : IsStrictlyFeasible f x₀) : HasNonzeroActiveGradients f x_c := by
  intro i hi hzero
  have hlt := inner_gradient_lt_zero_of_mem_szoActiveSet (hf i) (hd i) hi hx₀
  rw [hzero, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

/-- **Interior closed-ball property:** if `szoFeasibleSet f` is convex, each $f_i$ is continuous,
and $x_0$ is strictly feasible, then inside every closed ball $\mathcal{B}_r(x)$ ($r > 0$) around
any $x \in \Omega$ there exists an interior point $x' \in \mathcal{B}_r(x)$ and radius $r' > 0$
such that $\mathcal{B}_{r'}(x') \subseteq \Omega$. -/
theorem exists_closedBall_subset_szoFeasibleSet {x₀ x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hconv : Convex ℝ (szoFeasibleSet f)) (hcont : ∀ i, Continuous (f i))
    (hx₀ : IsStrictlyFeasible f x₀) (hx : x ∈ szoFeasibleSet f) (hr : 0 < r) :
    ∃ x' ∈ closedBall x r, ∃ r' > 0, closedBall x' r' ⊆ szoFeasibleSet f := by
  have hint := mem_interior_szoFeasibleSet_of_isStrictlyFeasible hcont hx₀
  obtain ⟨δ, hδ, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let r₀ : ℝ := δ / 2
  have hr₀ : 0 < r₀ := half_pos hδ
  have hcb₀ : closedBall x₀ r₀ ⊆ szoFeasibleSet f :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hball₀
  let t : ℝ := min (1 / 2) (r / (‖x₀ - x‖ + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let x' : EuclideanSpace ℝ (Fin d) := (1 - t) • x + t • x₀
  have hx'_sub : x' - x = t • (x₀ - x) := by
    dsimp only [x']; rw [sub_smul, one_smul, smul_sub]; abel
  have hx'_mem : x' ∈ closedBall x r := by
    rw [mem_closedBall_iff_norm, hx'_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * (‖x₀ - x‖ + 1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [norm_nonneg (x₀ - x)]
  refine ⟨x', hx'_mem, t * r₀, mul_pos ht_pos hr₀, fun y hy ↦ ?_⟩
  rw [mem_closedBall_iff_norm] at hy
  let z : EuclideanSpace ℝ (Fin d) := x₀ + t⁻¹ • (y - x')
  have hz_mem : z ∈ closedBall x₀ r₀ := by
    rw [mem_closedBall_iff_norm, show z - x₀ = t⁻¹ • (y - x') by simp [z], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ht_pos.le)).trans_eq
      (inv_mul_cancel_left₀ ht_pos.ne' r₀)
  have hcomb : (1 - t) • x + t • z = y := by
    dsimp only [z, x']; rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
  exact hcomb ▸ hconv hx (hcb₀ hz_mem) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)

end ActiveProps

end ActiveSetAndInterior

/-! ### 5. Approximate and exact Karush–Kuhn–Tucker optimality conditions -/

section KKT

variable {d m : ℕ}

/-- An $\eta$-approximate Karush–Kuhn–Tucker ($\eta$-KKT) pair $(x, \lambda)$ for constrained
minimization over `szoFeasibleSet f`: $x \in \Omega$, $\lambda_i \ge 0$ for all $i$,
$\|\nabla f_0(x) + \sum_{i=1}^m \lambda_i \nabla f_i(x)\| \le \eta$, and
$|\lambda_i f_i(x)| \le \eta$ for all $i$. -/
def IsApproxKKTPoint (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) : Prop :=
  x ∈ szoFeasibleSet f ∧ (∀ i, 0 ≤ lam i) ∧
    ‖gradient f₀ x + ∑ i, lam i • gradient (f i) x‖ ≤ η ∧ ∀ i, |lam i * f i x| ≤ η

theorem isApproxKKTPoint_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    IsApproxKKTPoint f₀ f η x lam =
      (x ∈ szoFeasibleSet f ∧ (∀ i, 0 ≤ lam i) ∧
        ‖gradient f₀ x + ∑ i, lam i • gradient (f i) x‖ ≤ η ∧ ∀ i, |lam i * f i x| ≤ η) := rfl

@[simp, grind =] theorem isApproxKKTPoint_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} :
    IsApproxKKTPoint f₀ f η x lam ↔
      x ∈ szoFeasibleSet f ∧ (∀ i, 0 ≤ lam i) ∧
        ‖gradient f₀ x + ∑ i, lam i • gradient (f i) x‖ ≤ η ∧ ∀ i, |lam i * f i x| ≤ η := Iff.rfl

/-- Exact Karush–Kuhn–Tucker (KKT) pair $(x, \lambda)$ for constrained minimization over
`szoFeasibleSet f`, defined as a $0$-approximate KKT pair (`IsApproxKKTPoint f₀ f 0 x lam`). -/
def IsSzoKKTPoint (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) : Prop :=
  IsApproxKKTPoint f₀ f 0 x lam

theorem isSzoKKTPoint_def (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    IsSzoKKTPoint f₀ f x lam = IsApproxKKTPoint f₀ f 0 x lam := rfl

@[simp, grind =] theorem isSzoKKTPoint_iff {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} :
    IsSzoKKTPoint f₀ f x lam ↔
      x ∈ szoFeasibleSet f ∧ (∀ i, 0 ≤ lam i) ∧
        gradient f₀ x + ∑ i, lam i • gradient (f i) x = 0 ∧ ∀ i, lam i * f i x = 0 := by
  simp only [isSzoKKTPoint_def, isApproxKKTPoint_iff, norm_le_zero_iff, abs_nonpos_iff]

section KKTProps

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Any $\eta$-approximate KKT point forces $0 \le \eta$. -/
theorem IsApproxKKTPoint.nonneg {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ}
    (h : IsApproxKKTPoint f₀ f η x lam) : 0 ≤ η := (norm_nonneg _).trans h.2.2.1

/-- Monotonicity of `IsApproxKKTPoint` in the tolerance $\eta \le \eta'$. -/
theorem IsApproxKKTPoint.mono {η η' : ℝ} {x : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ}
    (h : IsApproxKKTPoint f₀ f η x lam) (hle : η ≤ η') : IsApproxKKTPoint f₀ f η' x lam :=
  ⟨h.1, h.2.1, h.2.2.1.trans hle, fun i ↦ (h.2.2.2 i).trans hle⟩

/-- Any feasible stationary point of $f_0$ ($\nabla f_0(x) = 0$) forms an exact KKT pair with zero
multipliers $\lambda = 0$. -/
theorem isSzoKKTPoint_zero_of_gradient_eq_zero {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ szoFeasibleSet f) (hgrad : gradient f₀ x = 0) : IsSzoKKTPoint f₀ f x 0 := by
  simp [hx, hgrad]

private lemma hasFDerivWithinAt_gradient {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) :
    HasFDerivWithinAt g (innerSL ℝ (gradient g x)) Set.univ x :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mp hg.hasGradientAt).hasFDerivWithinAt

/-- Bridge identifying `IsSzoKKTPoint f₀ f xStar lam` with `TauCeti.IsKKTPairOn Set.univ` whenever
$f_0$ and each $f_i$ are differentiable at $x^*$. -/
theorem isSzoKKTPoint_iff_isKKTPairOn {xStar : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ}
    (hf₀ : DifferentiableAt ℝ f₀ xStar) (hf : ∀ i, DifferentiableAt ℝ (f i) xStar) :
    IsSzoKKTPoint f₀ f xStar lam ↔
      TauCeti.IsKKTPairOn Set.univ f₀ f (innerSL ℝ (gradient f₀ xStar))
        (fun i ↦ innerSL ℝ (gradient (f i) xStar)) xStar lam := by
  have hlin : innerSL ℝ (gradient f₀ xStar) + ∑ i, lam i • innerSL ℝ (gradient (f i) xStar) =
      innerSL ℝ (gradient f₀ xStar + ∑ i, lam i • gradient (f i) xStar) := by
    rw [map_add, map_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul (innerSL ℝ) (lam i) _).symm
  rw [isSzoKKTPoint_iff, TauCeti.isKKTPairOn_iff, ← szoFeasibleSet_eq_ineqFeasibleSet, hlin]
  refine ⟨fun ⟨hfeas, hlam, hstat, hcompl⟩ ↦
    ⟨hfeas, hasFDerivWithinAt_gradient hf₀, fun i ↦ hasFDerivWithinAt_gradient (hf i),
      hlam, hcompl, fun x _ ↦ ?_⟩,
    fun ⟨hfeas, _, _, hlam, hcompl, hvi⟩ ↦ ⟨hfeas, hlam, ?_, hcompl⟩⟩
  · rw [hstat, map_zero, zero_apply]
  · set v := gradient f₀ xStar + ∑ i, lam i • gradient (f i) xStar
    have hv := hvi (xStar - v) (mem_univ _)
    rw [sub_sub_cancel_left, innerSL_apply_apply, inner_neg_right,
      real_inner_self_eq_norm_sq] at hv
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖v‖)))

/-- Global KKT sufficiency under convexity (without requiring Slater's condition): any exact KKT
point minimizes $f_0$ over `szoFeasibleSet f`. -/
theorem isMinOn_of_isSzoKKTPoint {xStar : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ}
    (hf₀_conv : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf₀_diff : DifferentiableAt ℝ f₀ xStar) (hf_diff : ∀ i, DifferentiableAt ℝ (f i) xStar)
    (hkkt : IsSzoKKTPoint f₀ f xStar lam) : IsMinOn f₀ (szoFeasibleSet f) xStar := by
  have hsad := (TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn convex_univ hf₀_conv hf_conv
    (hasFDerivWithinAt_gradient hf₀_diff)
    (fun i ↦ hasFDerivWithinAt_gradient (hf_diff i))).mpr
      ((isSzoKKTPoint_iff_isKKTPairOn hf₀_diff hf_diff).mp hkkt)
  exact szoFeasibleSet_eq_ineqFeasibleSet f ▸ TauCeti.isMinOn_of_isLagrangianSaddleOn hsad

/-- **Karush–Kuhn–Tucker optimality equivalence under Slater's condition:** for convex $f_0$ and
$f_i$ differentiable at $x^*$ with a strictly feasible point $x_0$, $x^*$ is a feasible global
minimizer of $f_0$ on `szoFeasibleSet f` if and only if there exists
$\lambda \in \mathbb{R}^m_{\ge 0}$ such that $(x^*, \lambda)$ is an exact KKT pair. -/
theorem mem_szoFeasibleSet_and_isMinOn_iff_exists_isSzoKKTPoint
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hf₀_conv : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf₀_diff : DifferentiableAt ℝ f₀ xStar) (hf_diff : ∀ i, DifferentiableAt ℝ (f i) xStar)
    (hsl : ∃ x₀, IsStrictlyFeasible f x₀) :
    (xStar ∈ szoFeasibleSet f ∧ IsMinOn f₀ (szoFeasibleSet f) xStar) ↔
      ∃ lam : Fin m → ℝ, IsSzoKKTPoint f₀ f xStar lam := by
  rw [szoFeasibleSet_eq_ineqFeasibleSet,
    TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn convex_univ hf₀_conv hf_conv
      (hasFDerivWithinAt_gradient hf₀_diff) (fun i ↦ hasFDerivWithinAt_gradient (hf_diff i))
      (exists_isStrictlyFeasible_iff_hasSlaterCondition.mp hsl)]
  exact exists_congr fun lam ↦ (isSzoKKTPoint_iff_isKKTPairOn hf₀_diff hf_diff).symm

end KKTProps

end KKT

/-! ### 6. Planar QCQP benchmark and joint non-vacuity witnesses -/

section PlanarQCQP

/-- Objective function $f_0(x) = 0.1 (x^{(1)})^2 + x^{(2)}$ of the planar QCQP benchmark on
$\mathbb{R}^2$. -/
def szoQcqpObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 0.1 * (x 0) ^ 2 + x 1

theorem szoQcqpObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    szoQcqpObj x = 0.1 * (x 0) ^ 2 + x 1 := rfl

@[simp, grind =] theorem szoQcqpObj_zero : szoQcqpObj 0 = 0 := by simp [szoQcqpObj_def]

/-- Constraint family $f_1(x) = -x^{(1)}$, $f_2(x) = x^{(2)} - 1$, $f_3(x) = (x^{(1)})^2 - x^{(2)}$
of the planar QCQP benchmark on $\mathbb{R}^2$. -/
def szoQcqpConstraint : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ -x 0, fun x ↦ x 1 - 1, fun x ↦ (x 0) ^ 2 - x 1]

theorem szoQcqpConstraint_def :
    szoQcqpConstraint = ![fun x ↦ -x 0, fun x ↦ x 1 - 1, fun x ↦ (x 0) ^ 2 - x 1] := rfl

@[simp, grind =] theorem szoQcqpConstraint_zero (x : EuclideanSpace ℝ (Fin 2)) :
    szoQcqpConstraint 0 x = -x 0 := rfl

@[simp, grind =] theorem szoQcqpConstraint_one (x : EuclideanSpace ℝ (Fin 2)) :
    szoQcqpConstraint 1 x = x 1 - 1 := rfl

@[simp, grind =] theorem szoQcqpConstraint_two (x : EuclideanSpace ℝ (Fin 2)) :
    szoQcqpConstraint 2 x = (x 0) ^ 2 - x 1 := rfl

/-- Initial strictly feasible point $x_0 = [0.9, 0.9]^\top \in \mathbb{R}^2$ for the planar QCQP
benchmark. -/
def szoQcqpInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.9, 0.9]

theorem szoQcqpInit_def : szoQcqpInit = WithLp.toLp 2 ![0.9, 0.9] := rfl

private lemma convexOn_coord_sq :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ (x 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
      a * b * (x 0 - y 0) ^ 2 := by
    conv_lhs => rw [← mul_one (a * (x 0) ^ 2), ← mul_one (b * (y 0) ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]

/-- Convexity of the planar QCQP objective `szoQcqpObj`. -/
theorem convexOn_szoQcqpObj : ConvexOn ℝ Set.univ szoQcqpObj := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsq := convexOn_coord_sq.2 hx hy ha hb hab
  simp only [szoQcqpObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsq ⊢
  nlinarith

/-- Convexity of all three planar QCQP constraints `szoQcqpConstraint i`. -/
theorem convexOn_szoQcqpConstraint (i : Fin 3) : ConvexOn ℝ Set.univ (szoQcqpConstraint i) := by
  fin_cases i
  · change ConvexOn ℝ Set.univ (szoQcqpConstraint 0)
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [szoQcqpConstraint_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  · change ConvexOn ℝ Set.univ (szoQcqpConstraint 1)
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [szoQcqpConstraint_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  · change ConvexOn ℝ Set.univ (szoQcqpConstraint 2)
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsq := convexOn_coord_sq.2 hx hy ha hb hab
    simp only [szoQcqpConstraint_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsq ⊢
    linarith

/-- The initial point $x_0 = [0.9, 0.9]^\top$ is strictly feasible for `szoQcqpConstraint`. -/
theorem isStrictlyFeasible_szoQcqpInit : IsStrictlyFeasible szoQcqpConstraint szoQcqpInit := by
  intro i; fin_cases i <;> norm_num [szoQcqpConstraint_def, szoQcqpInit_def]

/-- The origin $(0, 0)$ belongs to the feasible set of `szoQcqpConstraint`. -/
theorem zero_mem_szoFeasibleSet_szoQcqpConstraint :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ szoFeasibleSet szoQcqpConstraint := by
  intro i; fin_cases i <;> norm_num

/-- The origin $(0, 0)$ lies on the boundary of the feasible set and is not strictly feasible. -/
theorem not_isStrictlyFeasible_szoQcqpConstraint_zero :
    ¬ IsStrictlyFeasible szoQcqpConstraint 0 := fun h ↦ by
  have h0 := h 0; norm_num at h0

/-- At $(0, 0)$, the active constraints of `szoQcqpConstraint` are $f_1$ and $f_3$ (indices `0`
and `2`). -/
theorem szoActiveSet_szoQcqpConstraint_zero : szoActiveSet szoQcqpConstraint 0 = {0, 2} := by
  ext i; fin_cases i <;> simp

/-- The origin $(0, 0)$ globally minimizes `szoQcqpObj` over `szoFeasibleSet szoQcqpConstraint`. -/
theorem isMinOn_szoQcqpObj_zero : IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) 0 := by
  rw [isMinOn_iff]
  intro x hx
  have hx3 : (x 0) ^ 2 - x 1 ≤ 0 := hx 2
  rw [szoQcqpObj_zero, szoQcqpObj_def]
  nlinarith [sq_nonneg (x 0)]

/-- **Uniqueness of the global minimizer $(0, 0)$** for the planar QCQP benchmark: a point $x$ is
a feasible global minimizer of `szoQcqpObj` on `szoFeasibleSet szoQcqpConstraint` if and only if
$x = 0$. -/
theorem mem_szoFeasibleSet_and_isMinOn_szoQcqpObj_iff {x : EuclideanSpace ℝ (Fin 2)} :
    (x ∈ szoFeasibleSet szoQcqpConstraint ∧
      IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x) ↔ x = 0 := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩
  · have hle0 : szoQcqpObj x ≤ 0 := by simpa using hmin zero_mem_szoFeasibleSet_szoQcqpConstraint
    have hx3 : (x 0) ^ 2 - x 1 ≤ 0 := hx 2
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
      rw [szoQcqpObj_def] at hle0; nlinarith [sq_nonneg (x 0)])
    have hx1 : x 1 = 0 := by rw [szoQcqpObj_def, hx0] at hle0; nlinarith
    ext j; fin_cases j <;> [exact hx0; exact hx1]
  · rintro rfl
    exact ⟨zero_mem_szoFeasibleSet_szoQcqpConstraint, isMinOn_szoQcqpObj_zero⟩

/-- Existence and uniqueness of the feasible global minimizer for the planar QCQP benchmark. -/
theorem existsUnique_mem_szoFeasibleSet_and_isMinOn_szoQcqpObj :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      x ∈ szoFeasibleSet szoQcqpConstraint ∧
        IsMinOn szoQcqpObj (szoFeasibleSet szoQcqpConstraint) x :=
  ⟨0, ⟨zero_mem_szoFeasibleSet_szoQcqpConstraint, isMinOn_szoQcqpObj_zero⟩,
    fun _ hx ↦ mem_szoFeasibleSet_and_isMinOn_szoQcqpObj_iff.mp hx⟩

/-- Bounded-sublevel property `HasBoundedSublevel` for the planar QCQP benchmark at $x_0 =
[0.9, 0.9]^\top$ with threshold $\beta = 1$. -/
theorem hasBoundedSublevel_szoQcqp :
    HasBoundedSublevel szoQcqpObj szoQcqpConstraint szoQcqpInit 1 := by
  refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr ⟨2, ?_⟩,
    ⟨isStrictlyFeasible_szoQcqpInit.mem_szoFeasibleSet,
      by norm_num [szoQcqpObj_def, szoQcqpInit_def]⟩⟩
  intro x hx
  have hx1 : -x 0 ≤ 0 := hx.1 0
  have hx2 : x 1 - 1 ≤ 0 := hx.1 1
  have hx3 : (x 0) ^ 2 - x 1 ≤ 0 := hx.1 2
  have hsq : ‖x‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

private lemma affine_inner_props (w : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (hw : ‖w‖ ^ 2 ≤ 4) :
    ConvexOn ℝ Set.univ (fun x ↦ ⟪w, x⟫ - c) ∧
      (ContDiff ℝ 1 (fun x ↦ ⟪w, x⟫ - c) ∧
        (∀ x₁ x₂, |(⟪w, x₁⟫ - c) - (⟪w, x₂⟫ - c)| ≤ 2 * ‖x₁ - x₂‖) ∧
        (∀ x₁ x₂,
          ‖gradient (fun z ↦ ⟪w, z⟫ - c) x₁ - gradient (fun z ↦ ⟪w, z⟫ - c) x₂‖ ≤
            0 * ‖x₁ - x₂‖)) ∧
      ∀ x, gradient (fun z ↦ ⟪w, z⟫ - c) x = w := by
  have hw2 : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
  have hd : ∀ x, HasFDerivAt (fun z ↦ ⟪w, z⟫ - c) (innerSL ℝ w) x := fun x ↦ by
    simpa using ((innerSL ℝ w).hasFDerivAt (x := x)).fun_sub (hasFDerivAt_const c x)
  have hgrad : ∀ x, gradient (fun z ↦ ⟪w, z⟫ - c) x = w :=
    fun x ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hd x)).gradient
  have hcd : ContDiff ℝ 1 (fun x ↦ ⟪w, x⟫ - c) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z ↦ ⟪w, z⟫ - c) = fun _ ↦ innerSL ℝ w from funext fun x ↦ (hd x).fderiv]
    exact continuous_const
  refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩,
    ⟨hcd, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ by simp [hgrad]⟩, hgrad⟩
  · dsimp only
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [sub_sub_sub_cancel_right, ← inner_sub_right]
    exact (abs_real_inner_le_norm w (x₁ - x₂)).trans
      (mul_le_mul_of_nonneg_right hw2 (norm_nonneg _))

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}^2$ with $m = 3$ constraints
simultaneously satisfying convexity, `HasSmoothnessBounds`, `IsStrictlyFeasible`,
`HasBoundedSublevel`, and `HasNonzeroActiveGradients`. -/
theorem exists_joint_szo_assumptions_witness :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ : ℝ) (L : Fin 3 → ℝ) (M₀ : ℝ) (M : Fin 3 → ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (β : ℝ) (lam : Fin 3 → ℝ),
      ConvexOn ℝ Set.univ f₀ ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      HasSmoothnessBounds f₀ f L₀ L M₀ M ∧ IsStrictlyFeasible f x₀ ∧
      HasBoundedSublevel f₀ f x₀ β ∧ HasNonzeroActiveGradients f xStar ∧
      IsSzoKKTPoint f₀ f xStar lam ∧ IsMinOn f₀ (szoFeasibleSet f) xStar := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪w₂, x⟫ - 0
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun x ↦ ⟪w₀, x⟫ - 0, fun x ↦ ⟪w₁, x⟫ - 0, fun x ↦ ⟪w₂, x⟫ - 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let lam : Fin 3 → ℝ := ![1, 1, 0]
  have hp₀ := affine_inner_props w₀ 0 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w₀])
  have hp₁ := affine_inner_props w₁ 0 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w₁])
  have hp₂0 := affine_inner_props w₂ 0 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w₂])
  have hp₂1 := affine_inner_props w₂ 1 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [w₂])
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i <;> [exact hp₀.1; exact hp₁.1; exact hp₂1.1]
  have hsmooth : HasSmoothnessBounds f₀ f 2 (fun _ ↦ 2) 0 (fun _ ↦ 0) :=
    ⟨hp₂0.2.1.1, hp₂0.2.1.2.1, hp₂0.2.1.2.2, fun i ↦ by
      fin_cases i <;> [exact hp₀.2.1; exact hp₁.2.1; exact hp₂1.2.1]⟩
  have hx₀_sf : IsStrictlyFeasible f x₀ := fun i ↦ by
    fin_cases i <;> simp [f, x₀, w₀, w₁, w₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hsub : HasBoundedSublevel f₀ f x₀ 1 := by
    refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr ⟨2, ?_⟩,
      ⟨hx₀_sf.mem_szoFeasibleSet, ?_⟩⟩
    · intro x hx
      have h0 : -x 0 ≤ 0 := by simpa [f, w₀, PiLp.inner_apply, Fin.sum_univ_two] using hx.1 0
      have h1 : -x 1 ≤ 0 := by simpa [f, w₁, PiLp.inner_apply, Fin.sum_univ_two] using hx.1 1
      have h2 : x 0 + x 1 - 1 ≤ 0 := by
        simpa [f, w₂, PiLp.inner_apply, Fin.sum_univ_two] using hx.1 2
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      rw [mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]
    · simp [f₀, x₀, w₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hkkt : IsSzoKKTPoint f₀ f xStar lam := by
    rw [isSzoKKTPoint_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [f, xStar],
      fun i ↦ by fin_cases i <;> norm_num [lam], ?_,
      fun i ↦ by fin_cases i <;> simp [f, lam, xStar]⟩
    rw [Fin.sum_univ_three]
    change gradient f₀ xStar +
      (lam 0 • gradient (f 0) xStar + lam 1 • gradient (f 1) xStar +
        lam 2 • gradient (f 2) xStar) = 0
    rw [hp₂0.2.2, show gradient (f 0) xStar = w₀ from hp₀.2.2 xStar,
      show gradient (f 1) xStar = w₁ from hp₁.2.2 xStar,
      show gradient (f 2) xStar = w₂ from hp₂1.2.2 xStar]
    ext j; fin_cases j <;> norm_num [lam, w₀, w₁, w₂]
  exact ⟨f₀, f, 2, fun _ ↦ 2, 0, fun _ ↦ 0, x₀, xStar, 1, lam,
    hp₂0.1, hf_conv, hsmooth, hx₀_sf, hsub,
    hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible hf_conv
      (fun i ↦ hsmooth.differentiable_constraint i xStar) hx₀_sf,
    hkkt, isMinOn_of_isSzoKKTPoint hp₂0.1 hf_conv (hsmooth.differentiable_obj xStar)
      (fun i ↦ hsmooth.differentiable_constraint i xStar) hkkt⟩

end PlanarQCQP

end Papers.arxiv_2211_02645

end
