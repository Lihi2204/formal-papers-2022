module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConservationLaw.BrooksCorey
public import PaperLib.Analysis.ConservationLaw.BuckleyLeverett
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compositional S-Shaped Fractional Flows and Unit-Slope Loci

This module formalizes the compositional S-shaped fractional flow framework of
`arXiv:2207.05625v2` across $m$-component chemical composition vectors $y \in \mathbb{R}^m$,
including composition-dependent inflection, unit-slope, and interior fixed-point loci together
with quadratic Brooks–Corey viscosity constructors and non-tautology witnesses, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2207_05625.CompSpace`, `Papers.arxiv_2207_05625.IsParamSShapedFlow`:
  canonical Euclidean chemical composition space $\mathbb{R}^m$ and compositional S-shaped
  fractional flow predicate lifting `ConservationLaw.IsSShapedFlow` pointwise across compositions
  $y \in \mathbb{R}^m$.
* `Papers.arxiv_2207_05625.unitSlopeLeftAt`, `Papers.arxiv_2207_05625.unitSlopeRightAt`,
  `Papers.arxiv_2207_05625.fixedPointAt`: composition-dependent unit-slope states
  $s^{\dagger, 1}(y) < s^*(y) < s^{\dagger, 2}(y)$ and interior fixed-point locus
  $f(s_c(y), y) = s_c(y)$ with strict ordering $s^{\dagger, 1}(y) < s_c(y) < s^{\dagger, 2}(y)$.
* `Papers.arxiv_2207_05625.existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow`,
  `Papers.arxiv_2207_05625.exists_isParamSShapedFlow_compQuadraticWitness`,
  `Papers.arxiv_2207_05625.not_isParamSShapedFlow_fst`: general composition-dependent viscosity
  constructor and concrete positive and negative non-tautology witnesses on
  `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

- Source paper: `arXiv:2207.05625v2` (`Surfacecomplexx1.tex`),
  Section 2 (Assumption 1, lines 233–255).
- Assumption 1 and inflection / unit-slope equations
  (Eqs. (9)–(10), lines 235–254):
  `Papers.arxiv_2207_05625.CompSpace`, `Papers.arxiv_2207_05625.IsParamSShapedFlow`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.map_zero`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.map_one`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.sStar_mem_Ioo`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.sStar_unique`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.tendsto_deriv_zero`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.tendsto_deriv_one`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.deriv2_inflection_eq_zero`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.deriv2_eq_zero_iff`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.deriv_pos`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.deriv2_pos`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.deriv2_neg`,
  `Papers.arxiv_2207_05625.unitSlopeLeftAt`, `Papers.arxiv_2207_05625.unitSlopeLeftAt_deriv`,
  `Papers.arxiv_2207_05625.unitSlopeRightAt`,
  `Papers.arxiv_2207_05625.unitSlopeRightAt_deriv`,
  `Papers.arxiv_2207_05625.unitSlopeLeftAt_lt_sStar`,
  `Papers.arxiv_2207_05625.sStar_lt_unitSlopeRightAt`,
  `Papers.arxiv_2207_05625.fixedPointAt`,
  `Papers.arxiv_2207_05625.unitSlopeLeftAt_lt_fixedPointAt`,
  `Papers.arxiv_2207_05625.fixedPointAt_lt_unitSlopeRightAt`,
  `Papers.arxiv_2207_05625.existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow`,
  `Papers.arxiv_2207_05625.exists_isParamSShapedFlow_compQuadraticWitness`,
  `Papers.arxiv_2207_05625.not_isParamSShapedFlow_fst`.

## Formalization Notes

None. Boundary vanishing of the saturation derivative at $s = 0$ and $s = 1$ is formulated via
one-sided interior limits $\lim_{s \to 0^+} \partial_s f(s, y) = 0$ and
$\lim_{s \to 1^-} \partial_s f(s, y) = 0$ on $(0, 1)$, inherited from
`ConservationLaw.IsSShapedFlow` so that general real-exponent Brooks–Corey profiles remain covered
when $2 / \lambda + 1 \notin \mathbb{N}$.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2207_05625

/-! ### Compositional S-shaped fractional flow and unit-slope / fixed-point loci -/

section CompositionalSShapedFlow

/-- Canonical $m$-component chemical composition space $\mathbb{R}^m$ equipped with the Euclidean
$L^2$ metric structure. -/
abbrev CompSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Compositional S-shaped fractional flow predicate for $f : \mathbb{R} \to \mathbb{R}^m \to
\mathbb{R}$ with composition-dependent inflection locus $s^* : \mathbb{R}^m \to \mathbb{R}$: for
every composition $y \in \mathbb{R}^m$, the saturation slice $s \mapsto f(s, y)$ is a canonical
Buckley–Leverett S-shaped fractional flow with interior inflection point $s^*(y) \in (0, 1)$. -/
@[expose] def IsParamSShapedFlow {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (sStar : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ y, ConservationLaw.IsSShapedFlow (fun s ↦ f s y) (sStar y)

theorem isParamSShapedFlow_def {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (sStar : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsParamSShapedFlow f sStar ↔
      ∀ y, ConservationLaw.IsSShapedFlow (fun s ↦ f s y) (sStar y) := by rfl

@[simp, grind =]
theorem isParamSShapedFlow_iff {m : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (sStar : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsParamSShapedFlow f sStar ↔
      ∀ y, ConservationLaw.IsSShapedFlow (fun s ↦ f s y) (sStar y) := by rfl

namespace IsParamSShapedFlow

variable {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Pointwise specialization of a compositional S-shaped fractional flow at composition $y$. -/
theorem apply (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    ConservationLaw.IsSShapedFlow (fun s ↦ f s y) (sStar y) := hf y

/-- For every composition $y$, the inflection point $s^*(y)$ lies strictly in $(0, 1)$. -/
theorem sStar_mem_Ioo (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    sStar y ∈ Ioo 0 1 := (hf y).mem_Ioo

/-- Strict positivity $0 < s^*(y)$ of the inflection point at composition $y$. -/
theorem sStar_pos (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    0 < sStar y := (hf y).pos

/-- Strict upper bound $s^*(y) < 1$ on the inflection point at composition $y$. -/
theorem sStar_lt_one (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    sStar y < 1 := (hf y).lt_one

/-- Left boundary condition $f(0, y) = 0$ for every composition $y$. -/
theorem map_zero (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    f 0 y = 0 := (hf y).map_zero

/-- Right boundary condition $f(1, y) = 1$ for every composition $y$. -/
theorem map_one (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    f 1 y = 1 := (hf y).map_one

/-- Continuity of the saturation slice $s \mapsto f(s, y)$ on $[0, 1]$ at composition $y$. -/
theorem continuousOn (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun s ↦ f s y) (Icc 0 1) := (hf y).continuousOn

/-- Interior differentiability of the saturation slice $s \mapsto f(s, y)$ at $s \in (0, 1)$. -/
theorem differentiableAt (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : s ∈ Ioo 0 1) : DifferentiableAt ℝ (fun t ↦ f t y) s :=
  (hf y).differentiableAt hs

/-- Interior differentiability of $s \mapsto \partial_s f(s, y)$ at $s \in (0, 1)$. -/
theorem differentiableAt_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : s ∈ Ioo 0 1) : DifferentiableAt ℝ (deriv (fun t ↦ f t y)) s :=
  (hf y).differentiableAt_deriv hs

/-- Continuity of the first saturation derivative $s \mapsto \partial_s f(s, y)$ on $(0, 1)$. -/
theorem continuousOn_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (deriv (fun t ↦ f t y)) (Ioo 0 1) := (hf y).continuousOn_deriv

/-- Uniqueness of the composition-dependent inflection locus
$s^* : \mathbb{R}^m \to \mathbb{R}$. -/
theorem sStar_unique {sStar₁ sStar₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (h₁ : IsParamSShapedFlow f sStar₁) (h₂ : IsParamSShapedFlow f sStar₂) : sStar₁ = sStar₂ :=
  funext fun y ↦ (h₁ y).inflection_unique (h₂ y)

/-- Vanishing right-hand saturation derivative $\lim_{s \to 0^+} \partial_s f(s, y) = 0$. -/
theorem tendsto_deriv_zero (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (deriv (fun s ↦ f s y)) (𝓝[>] 0) (𝓝 0) :=
  (hf y).tendsto_deriv_zero

/-- Vanishing left-hand saturation derivative $\lim_{s \to 1^-} \partial_s f(s, y) = 0$. -/
theorem tendsto_deriv_one (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (deriv (fun s ↦ f s y)) (𝓝[<] 1) (𝓝 0) :=
  (hf y).tendsto_deriv_one

/-- Strict positivity $\partial_s^2 f(s, y) > 0$ on $(0, s^*(y))$. -/
theorem deriv2_pos (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ∈ Ioo 0 (sStar y)) : 0 < deriv (deriv (fun t ↦ f t y)) s :=
  (hf y).deriv2_pos hs

/-- Strict negativity $\partial_s^2 f(s, y) < 0$ on $(s^*(y), 1)$. -/
theorem deriv2_neg (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ∈ Ioo (sStar y) 1) : deriv (deriv (fun t ↦ f t y)) s < 0 :=
  (hf y).deriv2_neg hs

/-- Vanishing of the second saturation derivative $\partial_s^2 f(s^*(y), y) = 0$ along $s^*$. -/
theorem deriv2_inflection_eq_zero (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : deriv (deriv (fun s ↦ f s y)) (sStar y) = 0 :=
  (hf y).deriv2_inflection_eq_zero

/-- Exact interior characterization of the inflection point: for $s \in (0, 1)$,
$\partial_s^2 f(s, y) = 0$ holds if and only if $s = s^*(y)$. -/
theorem deriv2_eq_zero_iff (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : s ∈ Ioo 0 1) : deriv (deriv (fun t ↦ f t y)) s = 0 ↔ s = sStar y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hf.deriv2_inflection_eq_zero y⟩
  rcases lt_trichotomy s (sStar y) with hlt | rfl | hgt
  · exact False.elim ((hf.deriv2_pos y ⟨hs.1, hlt⟩).ne' h0)
  · rfl
  · exact False.elim ((hf.deriv2_neg y ⟨hgt, hs.2⟩).ne h0)

/-- Strict positivity $\partial_s f(s, y) > 0$ of the first saturation derivative on $(0, 1)$. -/
theorem deriv_pos (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ∈ Ioo 0 1) : 0 < deriv (fun t ↦ f t y) s :=
  (hf y).deriv_pos hs

/-- Strict monotonicity of $\partial_s f(\cdot, y)$ on $(0, s^*(y)]$. -/
theorem strictMonoOn_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    StrictMonoOn (deriv (fun s ↦ f s y)) (Ioc 0 (sStar y)) :=
  (hf y).strictMonoOn_deriv

/-- Strict antitonicity of $\partial_s f(\cdot, y)$ on $[s^*(y), 1)$. -/
theorem strictAntiOn_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    StrictAntiOn (deriv (fun s ↦ f s y)) (Ico (sStar y) 1) :=
  (hf y).strictAntiOn_deriv

/-- Peak slope bound $\partial_s f(s^*(y), y) > 1$ at the inflection point for composition $y$. -/
theorem one_lt_deriv_inflection (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : 1 < deriv (fun s ↦ f s y) (sStar y) :=
  (hf y).one_lt_deriv_inflection

/-- Strict monotonicity of the saturation slice $s \mapsto f(s, y)$ on $[0, 1]$. -/
theorem strictMonoOn (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    StrictMonoOn (fun s ↦ f s y) (Icc 0 1) :=
  (hf y).strictMonoOn

/-- Open unit-interval invariance: $f(s, y) \in (0, 1)$ for every $s \in (0, 1)$. -/
theorem mapsTo_Ioo (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ∈ Ioo 0 1) : f s y ∈ Ioo 0 1 :=
  (hf y).mapsTo_Ioo hs

/-- Closed unit-interval invariance: $f(s, y) \in [0, 1]$ for every $s \in [0, 1]$. -/
theorem mapsTo_Icc (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ∈ Icc 0 1) : f s y ∈ Icc 0 1 :=
  (hf y).mapsTo_Icc hs

/-- Strict convexity of $s \mapsto f(s, y)$ on $[0, s^*(y)]$ at composition $y$. -/
theorem strictConvexOn (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    StrictConvexOn ℝ (Icc 0 (sStar y)) (fun s ↦ f s y) :=
  (hf y).strictConvexOn

/-- Strict concavity of $s \mapsto f(s, y)$ on $[s^*(y), 1]$ at composition $y$. -/
theorem strictConcaveOn (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    StrictConcaveOn ℝ (Icc (sStar y) 1) (fun s ↦ f s y) :=
  (hf y).strictConcaveOn

end IsParamSShapedFlow

section UnitSlopeAndFixedPointAt

variable {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Composition-dependent left unit-slope state $s^{\dagger, 1}(y) \in (0, s^*(y))$ satisfying
$\partial_s f(s^{\dagger, 1}(y), y) = 1$. -/
def unitSlopeLeftAt (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ConservationLaw.unitSlopeLeft (hf y)

theorem unitSlopeLeftAt_def (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    unitSlopeLeftAt hf y = ConservationLaw.unitSlopeLeft (hf y) := by rfl

/-- Membership of the left unit-slope state `unitSlopeLeftAt hf y` in $(0, s^*(y))$. -/
theorem unitSlopeLeftAt_mem (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    unitSlopeLeftAt hf y ∈ Ioo 0 (sStar y) :=
  ConservationLaw.unitSlopeLeft_mem (hf y)

/-- Membership of the left unit-slope state `unitSlopeLeftAt hf y` in $(0, 1)$. -/
theorem unitSlopeLeftAt_mem_Ioo (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : unitSlopeLeftAt hf y ∈ Ioo 0 1 :=
  ConservationLaw.unitSlopeLeft_mem_Ioo (hf y)

/-- Strict ordering $s^{\dagger, 1}(y) < s^*(y)$ between the left unit-slope state and the
inflection point. -/
theorem unitSlopeLeftAt_lt_sStar (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : unitSlopeLeftAt hf y < sStar y :=
  (unitSlopeLeftAt_mem hf y).2

/-- Unit-slope identity $\partial_s f(s^{\dagger, 1}(y), y) = 1$ at the left unit-slope state. -/
@[simp, grind =]
theorem unitSlopeLeftAt_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    deriv (fun s ↦ f s y) (unitSlopeLeftAt hf y) = 1 :=
  ConservationLaw.unitSlopeLeft_deriv (hf y)

/-- Uniqueness of `unitSlopeLeftAt hf y` among states $s \in (0, s^*(y))$ with
$\partial_s f(s, y) = 1$. -/
theorem unitSlopeLeftAt_unique (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Ioo 0 (sStar y))
    (hderiv : deriv (fun t ↦ f t y) s = 1) : s = unitSlopeLeftAt hf y :=
  ConservationLaw.unitSlopeLeft_unique (hf y) hs hderiv

/-- Composition-dependent right unit-slope state $s^{\dagger, 2}(y) \in (s^*(y), 1)$ satisfying
$\partial_s f(s^{\dagger, 2}(y), y) = 1$. -/
def unitSlopeRightAt (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ConservationLaw.unitSlopeRight (hf y)

theorem unitSlopeRightAt_def (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    unitSlopeRightAt hf y = ConservationLaw.unitSlopeRight (hf y) := by rfl

/-- Membership of the right unit-slope state `unitSlopeRightAt hf y` in $(s^*(y), 1)$. -/
theorem unitSlopeRightAt_mem (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    unitSlopeRightAt hf y ∈ Ioo (sStar y) 1 :=
  ConservationLaw.unitSlopeRight_mem (hf y)

/-- Membership of the right unit-slope state `unitSlopeRightAt hf y` in $(0, 1)$. -/
theorem unitSlopeRightAt_mem_Ioo (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : unitSlopeRightAt hf y ∈ Ioo 0 1 :=
  ConservationLaw.unitSlopeRight_mem_Ioo (hf y)

/-- Strict ordering $s^*(y) < s^{\dagger, 2}(y)$ between the inflection point and the right
unit-slope state. -/
theorem sStar_lt_unitSlopeRightAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : sStar y < unitSlopeRightAt hf y :=
  (unitSlopeRightAt_mem hf y).1

/-- Unit-slope identity $\partial_s f(s^{\dagger, 2}(y), y) = 1$ at the right unit-slope state. -/
@[simp, grind =]
theorem unitSlopeRightAt_deriv (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    deriv (fun s ↦ f s y) (unitSlopeRightAt hf y) = 1 :=
  ConservationLaw.unitSlopeRight_deriv (hf y)

/-- Uniqueness of `unitSlopeRightAt hf y` among states $s \in (s^*(y), 1)$ with
$\partial_s f(s, y) = 1$. -/
theorem unitSlopeRightAt_unique (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Ioo (sStar y) 1)
    (hderiv : deriv (fun t ↦ f t y) s = 1) : s = unitSlopeRightAt hf y :=
  ConservationLaw.unitSlopeRight_unique (hf y) hs hderiv

/-- Strict ordering $s^{\dagger, 1}(y) < s^{\dagger, 2}(y)$ between the two unit-slope states. -/
theorem unitSlopeLeftAt_lt_unitSlopeRightAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : unitSlopeLeftAt hf y < unitSlopeRightAt hf y :=
  ConservationLaw.unitSlopeLeft_lt_unitSlopeRight (hf y)

/-- Composition-dependent interior fixed-point state $s_c(y) \in (0, 1)$ satisfying
$f(s_c(y), y) = s_c(y)$. -/
def fixedPointAt (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ConservationLaw.fixedPoint (hf y)

theorem fixedPointAt_def (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    fixedPointAt hf y = ConservationLaw.fixedPoint (hf y) := by rfl

/-- Membership of the interior fixed point `fixedPointAt hf y` in $(0, 1)$. -/
theorem fixedPointAt_mem (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    fixedPointAt hf y ∈ Ioo 0 1 :=
  ConservationLaw.fixedPoint_mem (hf y)

/-- Fixed-point equation $f(s_c(y), y) = s_c(y)$ at composition $y$. -/
theorem fixedPointAt_spec (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m)) :
    f (fixedPointAt hf y) y = fixedPointAt hf y :=
  ConservationLaw.fixedPoint_spec (hf y)

/-- Uniqueness of `fixedPointAt hf y` among interior fixed points $s \in (0, 1)$ satisfying
$f(s, y) = s$. -/
theorem fixedPointAt_unique (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : s ∈ Ioo 0 1) (heq : f s y = s) : s = fixedPointAt hf y :=
  ConservationLaw.fixedPoint_unique (hf y) hs heq

/-- Interior characterization of the fixed-point locus: for $s \in (0, 1)$, $f(s, y) = s$ holds if
and only if $s = s_c(y)$. -/
theorem eq_self_iff_eq_fixedPointAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    f s y = s ↔ s = fixedPointAt hf y :=
  ⟨fixedPointAt_unique hf y hs, fun h ↦ h ▸ fixedPointAt_spec hf y⟩

/-- Strict ordering $s^{\dagger, 1}(y) < s_c(y)$ between the left unit-slope state and the
interior fixed point. -/
theorem unitSlopeLeftAt_lt_fixedPointAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : unitSlopeLeftAt hf y < fixedPointAt hf y :=
  ConservationLaw.unitSlopeLeft_lt_fixedPoint (hf y)

/-- Strict ordering $s_c(y) < s^{\dagger, 2}(y)$ between the interior fixed point and the right
unit-slope state. -/
theorem fixedPointAt_lt_unitSlopeRightAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : fixedPointAt hf y < unitSlopeRightAt hf y :=
  ConservationLaw.fixedPoint_lt_unitSlopeRight (hf y)

/-- Super-unit saturation slope $1 < \partial_s f(s_c(y), y)$ at the interior fixed point. -/
theorem one_lt_deriv_fixedPointAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) : 1 < deriv (fun s ↦ f s y) (fixedPointAt hf y) :=
  ConservationLaw.one_lt_deriv_fixedPoint (hf y)

/-- Below $s_c(y)$, the saturation slice satisfies $f(s, y) < s$ for all $s \in (0, s_c(y))$. -/
theorem lt_self_of_lt_fixedPointAt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Ioo 0 (fixedPointAt hf y)) : f s y < s :=
  ConservationLaw.lt_self_of_lt_fixedPoint (hf y) hs

/-- Above $s_c(y)$, the saturation slice satisfies $s < f(s, y)$ for all $s \in (s_c(y), 1)$. -/
theorem self_lt_of_fixedPointAt_lt (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Ioo (fixedPointAt hf y) 1) : s < f s y :=
  ConservationLaw.self_lt_of_fixedPoint_lt (hf y) hs

end UnitSlopeAndFixedPointAt

/-! ### Compositional viscosity constructors and non-tautology witnesses -/

/-- For any positive composition-dependent phase viscosities $\mu_w(y) > 0$ and $\mu_o(y) > 0$ on
$\mathbb{R}^m$, the quadratic Brooks–Corey fractional flow $f(s, y) =
\frac{s^2 / \mu_w(y)}{s^2 / \mu_w(y) + (1 - s)^2 / \mu_o(y)}$ satisfies `IsParamSShapedFlow` for
a unique composition-dependent inflection locus $s^* : \mathbb{R}^m \to \mathbb{R}$. -/
theorem existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow {m : ℕ}
    {μw μo : EuclideanSpace ℝ (Fin m) → ℝ} (hμw : ∀ y, 0 < μw y) (hμo : ∀ y, 0 < μo y) :
    ∃! sStar : EuclideanSpace ℝ (Fin m) → ℝ,
      IsParamSShapedFlow
        (fun s y ↦ ConservationLaw.quadraticBrooksCoreyFlow (μw y) (μo y) s) sStar := by
  have hex : ∀ y, ∃! sy, ConservationLaw.IsSShapedFlow
      (ConservationLaw.quadraticBrooksCoreyFlow (μw y) (μo y)) sy :=
    fun y ↦ ConservationLaw.existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow (hμw y) (hμo y)
  refine ⟨fun y ↦ (hex y).choose, fun y ↦ (hex y).choose_spec.1, fun sStar' h' ↦ ?_⟩
  exact h'.sStar_unique (fun y ↦ (hex y).choose_spec.1)

/-- Concrete strictly composition-dependent S-shaped fractional flow on `EuclideanSpace ℝ (Fin 1)`
with oil viscosity $\mu_o(y) = 1 + y_0^2 > 0$: there exists a unique inflection locus `sStar`
satisfying `IsParamSShapedFlow`. -/
theorem existsUnique_isParamSShapedFlow_compQuadraticWitness :
    ∃! sStar : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsParamSShapedFlow
        (fun s (y : EuclideanSpace ℝ (Fin 1)) ↦
          ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (y 0) ^ 2) s)
        sStar :=
  existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow (fun _ ↦ zero_lt_one)
    (fun y ↦ add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (y 0)))

/-- Positive non-vacuity witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 1)`: the
composition-dependent quadratic Brooks–Corey flow with $\mu_o(y) = 1 + y_0^2$ satisfies
`IsParamSShapedFlow`. -/
theorem exists_isParamSShapedFlow_compQuadraticWitness :
    ∃ sStar : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsParamSShapedFlow
        (fun s (y : EuclideanSpace ℝ (Fin 1)) ↦
          ConservationLaw.quadraticBrooksCoreyFlow 1 (1 + (y 0) ^ 2) s)
        sStar :=
  let ⟨sStar, hS, _⟩ := existsUnique_isParamSShapedFlow_compQuadraticWitness
  ⟨sStar, hS⟩

/-- Strict composition dependence of the concrete quadratic Brooks–Corey witness on
`EuclideanSpace ℝ (Fin 1)` at $s = 1 / 2$ between $y = 0$ and $y = e_0$. -/
theorem compQuadraticWitness_ne_at_half :
    ConservationLaw.quadraticBrooksCoreyFlow 1
        (1 + ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2) (1 / 2) ≠
      ConservationLaw.quadraticBrooksCoreyFlow 1
        (1 + ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) ^ 2) (1 / 2) := by
  rw [ConservationLaw.quadraticBrooksCoreyFlow_def, ConservationLaw.quadraticBrooksCoreyFlow_def,
    PiLp.zero_apply, PiLp.single_eq_same]
  norm_num

/-- Positive non-vacuity witness for `IsParamSShapedFlow` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isParamSShapedFlow :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsParamSShapedFlow f sStar :=
  let ⟨sStar, hS⟩ := exists_isParamSShapedFlow_compQuadraticWitness
  ⟨_, sStar, hS⟩

/-- Counterwitness: the linear saturation map $(s, y) \mapsto s$ fails `IsParamSShapedFlow` for
every candidate inflection locus $s^* : \mathbb{R}^m \to \mathbb{R}$. -/
theorem not_isParamSShapedFlow_fst {m : ℕ} (sStar : EuclideanSpace ℝ (Fin m) → ℝ) :
    ¬ IsParamSShapedFlow (fun s _ ↦ s) sStar :=
  fun h ↦ ConservationLaw.not_isSShapedFlow_id (sStar 0) (h 0)

/-- Negative non-tautology witness for `IsParamSShapedFlow` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_not_isParamSShapedFlow :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (sStar : EuclideanSpace ℝ (Fin 1) → ℝ),
      ¬ IsParamSShapedFlow f sStar :=
  ⟨fun s _ ↦ s, fun _ ↦ 1 / 2, not_isParamSShapedFlow_fst _⟩

end CompositionalSShapedFlow

end Papers.arxiv_2207_05625
