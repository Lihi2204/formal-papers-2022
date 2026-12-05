module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Gaspard Jankowiak, Peter
   Szmolyan, Marie-Therese Wolfram, "Canards in a bottleneck", arXiv:2211.16652,
   https://arxiv.org/abs/2211.16652v1, DOI: https://doi.org/10.1016/j.physd.2023.133768. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Slow–Fast Stationary Fokker–Planck Model and Bottleneck Canard Geometry

Foundational analytical and dynamical-systems framework for stationary unidirectional pedestrian
flows in a corridor with a bottleneck, formalizing Section 1.2 and the slow–fast phase-space,
layer-problem, critical-manifold, and algebraic canard-branch geometry of Section 2 (together with
concrete bottleneck profiles from Sections 2–3) of Annalisa Iuorio, Gaspard Jankowiak, Peter
Szmolyan, and Marie-Therese Wolfram, *Canards in a bottleneck* (`arXiv:2211.16652v1`,
`main.tex`).

## Main declarations

- **Stationary Fokker–Planck BVP**: `Papers.arxiv_2211_16652.pedestrianFlux`,
  `Papers.arxiv_2211_16652.pedestrianFlux_def`,
  `Papers.arxiv_2211_16652.pedestrianFlux_eq_of_mem_Ioo`,
    `Papers.arxiv_2211_16652.contDiffOn_pedestrianFlux`,
      `Papers.arxiv_2211_16652.totalPedestrianFlux`,
  `Papers.arxiv_2211_16652.totalPedestrianFlux_def`,
    `Papers.arxiv_2211_16652.totalPedestrianFlux_apply`,
      `Papers.arxiv_2211_16652.IsStationarySolution`,
  `Papers.arxiv_2211_16652.isStationarySolution_def`,
    `Papers.arxiv_2211_16652.isStationarySolution_iff`,
  `Papers.arxiv_2211_16652.totalPedestrianFlux_const_of_isStationarySolution`,
  `Papers.arxiv_2211_16652.isStationarySolution_iff_const_flux`.
- **Logarithmic derivative & 3D slow/fast ODE systems**:
`Papers.arxiv_2211_16652.bottleneckLogDeriv`,
  `Papers.arxiv_2211_16652.bottleneckLogDeriv_def`,
    `Papers.arxiv_2211_16652.bottleneckLogDeriv_eq_deriv_div`,
      `Papers.arxiv_2211_16652.slowVectorField`,
  `Papers.arxiv_2211_16652.fastVectorField`,
    `Papers.arxiv_2211_16652.fastVectorField_eq_smul_slowVectorField`,
  `Papers.arxiv_2211_16652.hasDerivWithinAt_slowTrajectory`,
    `Papers.arxiv_2211_16652.isStationarySolution_iff_slowSystem`,
  `Papers.arxiv_2211_16652.hasDerivWithinAt_fastTrajectory`,
    `Papers.arxiv_2211_16652.derivWithin_fastTrajectory`.
- **Layer problem, critical manifold,
  branches & quadratic roots**: `Papers.arxiv_2211_16652.layerVectorField`,
  `Papers.arxiv_2211_16652.fastVectorField_zero`, `Papers.arxiv_2211_16652.criticalManifold`,
    `Papers.arxiv_2211_16652.attractingBranch`, `Papers.arxiv_2211_16652.repellingBranch`,
  `Papers.arxiv_2211_16652.foldLine`, `Papers.arxiv_2211_16652.setOf_layerVectorField_eq_zero`,
    `Papers.arxiv_2211_16652.criticalManifold_eq_union`,
  `Papers.arxiv_2211_16652.deriv_fastReaction`, `Papers.arxiv_2211_16652.deriv2_fastReaction`,
    `Papers.arxiv_2211_16652.upperCritRoot`, `Papers.arxiv_2211_16652.lowerCritRoot`,
  `Papers.arxiv_2211_16652.quad_eq_iff_critRoot`.
- **Euclidean phase-space metric bridge**: `Papers.arxiv_2211_16652.toEuclideanPhase`,
  `Papers.arxiv_2211_16652.dist_le_dist_toEuclideanPhase`,
    `Papers.arxiv_2211_16652.dist_toEuclideanPhase_le`,
  `Papers.arxiv_2211_16652.hausdorffDist_le_toEuclideanPhase`,
    `Papers.arxiv_2211_16652.hausdorffDist_toEuclideanPhase_le`.
- **Main bottleneck assumption,
  canard branches & concrete witnesses**: `Papers.arxiv_2211_16652.IsBottleneck`,
  `Papers.arxiv_2211_16652.IsBottleneck.bottleneckLogDeriv_eq_zero`,
    `Papers.arxiv_2211_16652.IsBottleneck.deriv_bottleneckLogDeriv_eq`,
  `Papers.arxiv_2211_16652.IsBottleneck.deriv_bottleneckLogDeriv_pos`,
    `Papers.arxiv_2211_16652.foldedSaddlePoint`,
  `Papers.arxiv_2211_16652.canardUpperBranch`, `Papers.arxiv_2211_16652.canardLowerBranch`,
    `Papers.arxiv_2211_16652.canardEntryRho`, `Papers.arxiv_2211_16652.canardExitRho`,
  `Papers.arxiv_2211_16652.canardStartPoint`, `Papers.arxiv_2211_16652.canardEndPoint`,
    `Papers.arxiv_2211_16652.quadBottleneck`, `Papers.arxiv_2211_16652.unitEndBottleneck`,
  `Papers.arxiv_2211_16652.cosineBottleneck`,
    `Papers.arxiv_2211_16652.isBottleneck_cosineBottleneck`.

## Source correspondence

- `main.tex` (`arXiv:2211.16652v1`):
  - Section 1.2 (`\eqref{eq:reduced equation}`, `\eqref{eq:reduced equation rho}`,
    `\eqref{eq:boundary conditions reduced rho}`): `Papers.arxiv_2211_16652.pedestrianFlux`,
      `Papers.arxiv_2211_16652.totalPedestrianFlux`,
    `Papers.arxiv_2211_16652.IsStationarySolution`,
      `Papers.arxiv_2211_16652.totalPedestrianFlux_const_of_isStationarySolution`,
    `Papers.arxiv_2211_16652.isStationarySolution_iff_const_flux`.
  - Section 2 (`\eqref{k-assumption}`, `\eqref{eq:gform}`, `\eqref{eq:sys}`, `\eqref{eq:bc}`,
    `\eqref{eq:sys_fast}`): `Papers.arxiv_2211_16652.IsBottleneck`,
      `Papers.arxiv_2211_16652.bottleneckLogDeriv`, `Papers.arxiv_2211_16652.slowVectorField`,
    `Papers.arxiv_2211_16652.fastVectorField`,
      `Papers.arxiv_2211_16652.fastVectorField_eq_smul_slowVectorField`,
    `Papers.arxiv_2211_16652.isStationarySolution_iff_slowSystem`,
      `Papers.arxiv_2211_16652.derivWithin_fastTrajectory`.
  - Section 2 (`\eqref{eq:laypb_k}`, `\eqref{eq:crit_man}`, `\eqref{eq:foldL}`):
    `Papers.arxiv_2211_16652.layerVectorField`, `Papers.arxiv_2211_16652.criticalManifold`,
      `Papers.arxiv_2211_16652.attractingBranch`, `Papers.arxiv_2211_16652.repellingBranch`,
    `Papers.arxiv_2211_16652.foldLine`, `Papers.arxiv_2211_16652.upperCritRoot`,
      `Papers.arxiv_2211_16652.lowerCritRoot`.
  - Section 2 (`\eqref{eq:P}`, `\eqref{eq:canorb}`, `\eqref{eq:sp_rhof}`, `\label{lem:reducedflow}`
    level-set formulas) & Section 3:
    `Papers.arxiv_2211_16652.foldedSaddlePoint`,
    `Papers.arxiv_2211_16652.canardUpperBranch`, `Papers.arxiv_2211_16652.canardLowerBranch`,
      `Papers.arxiv_2211_16652.canardEntryRho`, `Papers.arxiv_2211_16652.canardExitRho`,
    `Papers.arxiv_2211_16652.canardStartPoint`, `Papers.arxiv_2211_16652.canardEndPoint`,
      `Papers.arxiv_2211_16652.cosineBottleneck`, `Papers.arxiv_2211_16652.quadBottleneck`,
    `Papers.arxiv_2211_16652.unitEndBottleneck`.

## Formalization notes

- Statement notes on `arXiv:2211.16652v1`:
  - Section 1.1 `\eqref{eq:out}` (line 203) prints $j(L, t) = \beta \rho(0, t)$ rather than
    $j(L, t) = \beta \rho(L, t)$; `\eqref{eq:boundary conditions reduced rho}` (line 238) states
    the intended condition $j(1) =
      \beta \rho(1)$ formalized in `Papers.arxiv_2211_16652.IsStationarySolution`.
  - Section 2 `\label{lem:reducedflow}` item 8 (lines 517–518) transposes the interval annotations
    at $\xi = 1$ ($\rho_c^1 \in (0, 1/2)$ vs. $1 - \rho_c^1 \in (1/2, 1)$), whereas line 577 of the
    proof and `\eqref{eq:sp_rhof}` ($\rho_c^1 = \rho_c^+(1)$) give $\rho_c^1 \in (1/2, 1)$ and
    $1 - \rho_c^1 \in (0, 1/2)$ (`Papers.arxiv_2211_16652.half_lt_canardExitRho`,
      `Papers.arxiv_2211_16652.canardExitRho_lt_one`).
-/

@[expose] public section

open Bornology Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2211_16652

/-! ## 1. Stationary Fokker–Planck Boundary Value Problem -/

section StationaryBVP

/-- One-dimensional normalized pedestrian flux
$j(x) = -\varepsilon \rho'(x) + \rho(x)(1 - \rho(x))$ on $[0, 1]$ via `derivWithin` on
`Set.Icc 0 1`. -/
noncomputable def pedestrianFlux (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * derivWithin ρ (Set.Icc 0 1) x + ρ x * (1 - ρ x)

theorem pedestrianFlux_def (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    pedestrianFlux ε ρ x = -ε * derivWithin ρ (Set.Icc 0 1) x + ρ x * (1 - ρ x) := rfl

/-- On $(0, 1)$, `Papers.arxiv_2211_16652.pedestrianFlux` equals $-\varepsilon \rho'(x) +
  \rho(x)(1 - \rho(x))$. -/
theorem pedestrianFlux_eq_of_mem_Ioo {ε : ℝ} {ρ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    pedestrianFlux ε ρ x = -ε * deriv ρ x + ρ x * (1 - ρ x) := by
  rw [pedestrianFlux_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- If $\rho \in C^2([0, 1])$,
  then `Papers.arxiv_2211_16652.pedestrianFlux ε ρ` belongs to $C^1([0, 1])$. -/
theorem contDiffOn_pedestrianFlux {ε : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 2 ρ (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (pedestrianFlux ε ρ) (Set.Icc 0 1) := by
  have hρ1 : ContDiffOn ℝ 1 ρ (Set.Icc 0 1) := hρ.of_le (by norm_num)
  have hdρ : ContDiffOn ℝ 1 (derivWithin ρ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hρ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  exact (contDiffOn_const.mul hdρ).add (hρ1.mul (contDiffOn_const.sub hρ1))

/-- Cross-sectionally weighted total pedestrian flux $\mathrm{J}(x) = k(x) j(x)$. -/
noncomputable def totalPedestrianFlux (k : ℝ → ℝ) (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  k x * pedestrianFlux ε ρ x

theorem totalPedestrianFlux_def (k : ℝ → ℝ) (ε : ℝ) (ρ : ℝ → ℝ) :
    totalPedestrianFlux k ε ρ = fun x ↦ k x * pedestrianFlux ε ρ x := rfl

@[simp, grind =] theorem totalPedestrianFlux_apply (k : ℝ → ℝ) (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    totalPedestrianFlux k ε ρ x = k x * pedestrianFlux ε ρ x := rfl

/-- Classical $C^2([0, 1])$ stationary solution of $(k(x) j(x))' = 0$ on $[0, 1]$ with inflow and
outflow Robin boundary conditions $j(0) = \alpha (1 - \rho(0))$ and $j(1) = \beta \rho(1)$. -/
def IsStationarySolution (k : ℝ → ℝ) (α β ε : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ρ (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc 0 1, derivWithin (totalPedestrianFlux k ε ρ) (Set.Icc 0 1) x = 0) ∧
    pedestrianFlux ε ρ 0 = α * (1 - ρ 0) ∧ pedestrianFlux ε ρ 1 = β * ρ 1

theorem isStationarySolution_def (k : ℝ → ℝ) (α β ε : ℝ) (ρ : ℝ → ℝ) :
    IsStationarySolution k α β ε ρ =
      (ContDiffOn ℝ 2 ρ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1, derivWithin (totalPedestrianFlux k ε ρ) (Set.Icc 0 1) x = 0) ∧
        pedestrianFlux ε ρ 0 = α * (1 - ρ 0) ∧ pedestrianFlux ε ρ 1 = β * ρ 1) := rfl

@[simp, grind =] theorem isStationarySolution_iff {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ} :
    IsStationarySolution k α β ε ρ ↔
      ContDiffOn ℝ 2 ρ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1, derivWithin (totalPedestrianFlux k ε ρ) (Set.Icc 0 1) x = 0) ∧
        pedestrianFlux ε ρ 0 = α * (1 - ρ 0) ∧ pedestrianFlux ε ρ 1 = β * ρ 1 := Iff.rfl

section StationaryProjections

variable {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}

/-- $C^2([0, 1])$ regularity of a stationary solution. -/
theorem IsStationarySolution.contDiffOn (h : IsStationarySolution k α β ε ρ) :
    ContDiffOn ℝ 2 ρ (Set.Icc 0 1) := h.1

/-- Vanishing spatial derivative of the total pedestrian flux along a stationary solution. -/
theorem IsStationarySolution.derivWithin_totalFlux (h : IsStationarySolution k α β ε ρ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : derivWithin (totalPedestrianFlux k ε ρ) (Set.Icc 0 1) x = 0 :=
  h.2.1 x hx

/-- Left entrance boundary condition $j(0) = \alpha(1 - \rho(0))$ of a stationary solution. -/
theorem IsStationarySolution.left_bc (h : IsStationarySolution k α β ε ρ) :
    pedestrianFlux ε ρ 0 = α * (1 - ρ 0) := h.2.2.1

/-- Right exit boundary condition $j(1) = \beta \rho(1)$ of a stationary solution. -/
theorem IsStationarySolution.right_bc (h : IsStationarySolution k α β ε ρ) :
    pedestrianFlux ε ρ 1 = β * ρ 1 := h.2.2.2

end StationaryProjections

private lemma isConst_of_derivWithin_Icc_eq_zero {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc 0 1))
    (hf' : ∀ x ∈ Set.Icc 0 1, derivWithin f (Set.Icc 0 1) x = 0)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : f x = f y := by
  refine (convex_Icc 0 1).is_const_of_fderivWithin_eq_zero hf (fun z hz ↦ ?_) hx hy
  ext; simpa [derivWithin] using hf' z hz

/-- Conservation of total pedestrian flux: if $k \in C^1([0, 1])$ and $\rho$ is a stationary
solution, then $\mathrm{J}(x) = \mathrm{J}(0)$ for all $x \in [0, 1]$. -/
theorem totalPedestrianFlux_const_of_isStationarySolution {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Icc 0 1)) (hρ : IsStationarySolution k α β ε ρ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    totalPedestrianFlux k ε ρ x = totalPedestrianFlux k ε ρ 0 := by
  have hJ : ContDiffOn ℝ 1 (totalPedestrianFlux k ε ρ) (Set.Icc 0 1) :=
    hk.mul (contDiffOn_pedestrianFlux hρ.contDiffOn)
  exact isConst_of_derivWithin_Icc_eq_zero (hJ.differentiableOn one_ne_zero)
    (fun _ hz ↦ hρ.derivWithin_totalFlux hz) hx (Set.left_mem_Icc.mpr zero_le_one)

/-- First-integral reformulation of `Papers.arxiv_2211_16652.IsStationarySolution`: for positive
$k \in C^2([0, 1])$
and $\varepsilon > 0$, $\rho$ is a $C^2$ stationary solution iff $\rho \in C^1([0, 1])$ and there
exists a constant total flux $J \in \mathbb{R}$ solving
$\varepsilon \rho'(x) = \rho(x)(1 - \rho(x)) - J / k(x)$ on $[0, 1]$ with
$J / k(0) = \alpha(1 - \rho(0))$ and $J / k(1) = \beta \rho(1)$. -/
theorem isStationarySolution_iff_const_flux {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 k (Set.Icc 0 1)) (hk_pos : ∀ x ∈ Set.Icc 0 1, 0 < k x) (hε : 0 < ε) :
    IsStationarySolution k α β ε ρ ↔
      ContDiffOn ℝ 1 ρ (Set.Icc 0 1) ∧
        ∃ J : ℝ,
          (∀ x ∈ Set.Icc 0 1, ε * derivWithin ρ (Set.Icc 0 1) x = ρ x * (1 - ρ x) - J / k x) ∧
          J / k 0 = α * (1 - ρ 0) ∧ J / k 1 = β * ρ 1 := by
  have hk1 : ContDiffOn ℝ 1 k (Set.Icc 0 1) := hk.of_le (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  constructor
  · intro hρ
    refine ⟨hρ.contDiffOn.of_le (by norm_num), totalPedestrianFlux k ε ρ 0, fun x hx ↦ ?_, ?_, ?_⟩
    · have hJ := totalPedestrianFlux_const_of_isStationarySolution hk1 hρ hx
      have hjx : totalPedestrianFlux k ε ρ 0 / k x = pedestrianFlux ε ρ x := by
        rw [← hJ, totalPedestrianFlux_apply, mul_div_cancel_left₀ _ (hk_pos x hx).ne']
      rw [hjx, pedestrianFlux_def]; ring
    · rw [totalPedestrianFlux_apply, mul_div_cancel_left₀ _ (hk_pos 0 h0).ne', hρ.left_bc]
    · rw [← totalPedestrianFlux_const_of_isStationarySolution hk1 hρ h1, totalPedestrianFlux_apply,
        mul_div_cancel_left₀ _ (hk_pos 1 h1).ne', hρ.right_bc]
  · rintro ⟨hρ1, J, hode, hbc0, hbc1⟩
    have hε_ne : ε ≠ 0 := hε.ne'
    have hderiv_eq : ∀ x ∈ Set.Icc 0 1,
        derivWithin ρ (Set.Icc 0 1) x = (ρ x * (1 - ρ x) - J / k x) / ε := fun x hx ↦ by
      rw [eq_div_iff hε_ne, mul_comm, hode x hx]
    have hrhs_c1 : ContDiffOn ℝ 1 (fun x ↦ (ρ x * (1 - ρ x) - J / k x) / ε) (Set.Icc 0 1) :=
      ((hρ1.mul (contDiffOn_const.sub hρ1)).sub
        (contDiffOn_const.div hk1 fun x hx ↦ (hk_pos x hx).ne')).div_const ε
    have hρ2 : ContDiffOn ℝ 2 ρ (Set.Icc 0 1) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      exact ⟨hρ1.differentiableOn one_ne_zero, by simp, hrhs_c1.congr hderiv_eq⟩
    have hj_eq : ∀ x ∈ Set.Icc 0 1, pedestrianFlux ε ρ x = J / k x := fun x hx ↦ by
      have hx_ode := hode x hx; rw [pedestrianFlux_def]; linarith
    have hJ_const : Set.EqOn (totalPedestrianFlux k ε ρ) (fun _ ↦ J) (Set.Icc 0 1) := fun x hx ↦ by
      rw [totalPedestrianFlux_apply, hj_eq x hx, mul_div_cancel₀ _ (hk_pos x hx).ne']
    refine ⟨hρ2, fun x hx ↦ ?_, by rw [hj_eq 0 h0, hbc0], by rw [hj_eq 1 h1, hbc1]⟩
    rw [derivWithin_congr hJ_const (hJ_const hx)]
    exact (hasDerivWithinAt_const x (Set.Icc 0 1) J).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)

end StationaryBVP

/-! ## 2. Logarithmic Derivative and 3D Slow/Fast ODE Systems -/

section SlowFastSystems

/-- Logarithmic derivative $g(x) = k'(x) / k(x)$ of the corridor width profile on $[0, 1]$. -/
noncomputable def bottleneckLogDeriv (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin k (Set.Icc 0 1) x / k x

theorem bottleneckLogDeriv_def (k : ℝ → ℝ) (x : ℝ) :
    bottleneckLogDeriv k x = derivWithin k (Set.Icc 0 1) x / k x := rfl

/-- On $(0, 1)$, `Papers.arxiv_2211_16652.bottleneckLogDeriv k x` equals `deriv k x / k x`. -/
theorem bottleneckLogDeriv_eq_deriv_div {k : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    bottleneckLogDeriv k x = deriv k x / k x := by
  rw [bottleneckLogDeriv_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Autonomous 3D slow vector field
$(\dot{j}, \dot{\xi}, \dot{\rho}) = (-g(\xi) j, 1, (\rho(1 - \rho) - j) / \varepsilon)$. -/
noncomputable def slowVectorField (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-bottleneckLogDeriv k p.2.1 * p.1, 1, (p.2.2 * (1 - p.2.2) - p.1) / ε)

theorem slowVectorField_def (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    slowVectorField k ε p =
      (-bottleneckLogDeriv k p.2.1 * p.1, 1, (p.2.2 * (1 - p.2.2) - p.1) / ε) := rfl

@[simp, grind =] theorem slowVectorField_fst (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (slowVectorField k ε p).1 = -bottleneckLogDeriv k p.2.1 * p.1 := rfl
@[simp, grind =] theorem slowVectorField_snd_fst (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (slowVectorField k ε p).2.1 = 1 := rfl
@[simp, grind =] theorem slowVectorField_snd_snd (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (slowVectorField k ε p).2.2 = (p.2.2 * (1 - p.2.2) - p.1) / ε := rfl

/-- Autonomous 3D fast vector field in $\chi = x / \varepsilon$:
$(j', \xi', \rho') = (-\varepsilon g(\xi) j, \varepsilon, \rho(1 - \rho) - j)$. -/
noncomputable def fastVectorField (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-ε * bottleneckLogDeriv k p.2.1 * p.1, ε, p.2.2 * (1 - p.2.2) - p.1)

theorem fastVectorField_def (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    fastVectorField k ε p =
      (-ε * bottleneckLogDeriv k p.2.1 * p.1, ε, p.2.2 * (1 - p.2.2) - p.1) := rfl

@[simp, grind =] theorem fastVectorField_fst (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (fastVectorField k ε p).1 = -ε * bottleneckLogDeriv k p.2.1 * p.1 := rfl
@[simp, grind =] theorem fastVectorField_snd_fst (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (fastVectorField k ε p).2.1 = ε := rfl
@[simp, grind =] theorem fastVectorField_snd_snd (k : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    (fastVectorField k ε p).2.2 = p.2.2 * (1 - p.2.2) - p.1 := rfl

/-- Rescaling `fastVectorField k ε p = ε • slowVectorField k ε p` for $\varepsilon \ne 0$. -/
theorem fastVectorField_eq_smul_slowVectorField (k : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (p : ℝ × ℝ × ℝ) : fastVectorField k ε p = ε • slowVectorField k ε p := by
  ext <;> simp [mul_assoc, mul_div_cancel₀ _ hε]

/-- Along any stationary solution $\rho$, $x \mapsto (j(x), x, \rho(x))$ has within-$[0, 1]$
derivative equal to `slowVectorField`. -/
theorem hasDerivWithinAt_slowTrajectory {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Icc 0 1)) (hk_pos : ∀ x ∈ Set.Icc 0 1, 0 < k x) (hε : 0 < ε)
    (hρ : IsStationarySolution k α β ε ρ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun y ↦ (pedestrianFlux ε ρ y, y, ρ y))
      (slowVectorField k ε (pedestrianFlux ε ρ x, x, ρ x)) (Set.Icc 0 1) x := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 1) x := uniqueDiffOn_Icc zero_lt_one x hx
  have hj_diff : DifferentiableWithinAt ℝ (pedestrianFlux ε ρ) (Set.Icc 0 1) x :=
    (contDiffOn_pedestrianFlux hρ.contDiffOn).differentiableOn one_ne_zero x hx
  have hk_diff : DifferentiableWithinAt ℝ k (Set.Icc 0 1) x :=
    hk.differentiableOn one_ne_zero x hx
  have hρ_diff : DifferentiableWithinAt ℝ ρ (Set.Icc 0 1) x :=
    (hρ.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero x hx
  have hprod : HasDerivWithinAt (totalPedestrianFlux k ε ρ)
      (derivWithin k (Set.Icc 0 1) x * pedestrianFlux ε ρ x +
        k x * derivWithin (pedestrianFlux ε ρ) (Set.Icc 0 1) x) (Set.Icc 0 1) x :=
    hk_diff.hasDerivWithinAt.mul hj_diff.hasDerivWithinAt
  have hprod0 := hprod.derivWithin hu
  rw [hρ.derivWithin_totalFlux hx] at hprod0
  have hkx_ne : k x ≠ 0 := (hk_pos x hx).ne'
  have hj_eq : derivWithin (pedestrianFlux ε ρ) (Set.Icc 0 1) x =
      -bottleneckLogDeriv k x * pedestrianFlux ε ρ x := by
    rw [bottleneckLogDeriv_def]; field_simp; linarith
  have hρ_eq : derivWithin ρ (Set.Icc 0 1) x =
      (ρ x * (1 - ρ x) - pedestrianFlux ε ρ x) / ε := by
    rw [pedestrianFlux_def, eq_div_iff hε.ne']; ring
  exact (hj_eq ▸ hj_diff.hasDerivWithinAt).prodMk
    ((hasDerivWithinAt_id x _).prodMk (hρ_eq ▸ hρ_diff.hasDerivWithinAt))

/-- Equivalence between `Papers.arxiv_2211_16652.IsStationarySolution` and $C^1([0,
  1])$ trajectories
$x \mapsto (j(x), x, \rho(x))$ of the 3D slow ODE system with boundary conditions at $0$ and $1$. -/
theorem isStationarySolution_iff_slowSystem {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Icc 0 1)) (hk_pos : ∀ x ∈ Set.Icc 0 1, 0 < k x) (hε : 0 < ε) :
    IsStationarySolution k α β ε ρ ↔
      ContDiffOn ℝ 1 (fun x ↦ (pedestrianFlux ε ρ x, x, ρ x)) (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1,
          derivWithin (fun y ↦ (pedestrianFlux ε ρ y, y, ρ y)) (Set.Icc 0 1) x =
            slowVectorField k ε (pedestrianFlux ε ρ x, x, ρ x)) ∧
        pedestrianFlux ε ρ 0 = α * (1 - ρ 0) ∧ pedestrianFlux ε ρ 1 = β * ρ 1 := by
  constructor
  · intro hρ
    refine ⟨(contDiffOn_pedestrianFlux hρ.contDiffOn).prodMk
      (contDiffOn_id.prodMk (hρ.contDiffOn.of_le (by norm_num))), fun x hx ↦ ?_,
      hρ.left_bc, hρ.right_bc⟩
    exact (hasDerivWithinAt_slowTrajectory hk hk_pos hε hρ hx).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  · rintro ⟨hγ_c1, hγ_ode, hbc0, hbc1⟩
    have hj_c1 : ContDiffOn ℝ 1 (pedestrianFlux ε ρ) (Set.Icc 0 1) := hγ_c1.fst
    have hρ_c1 : ContDiffOn ℝ 1 ρ (Set.Icc 0 1) := hγ_c1.snd.snd
    have hcoord : ∀ x ∈ Set.Icc 0 1,
        derivWithin (pedestrianFlux ε ρ) (Set.Icc 0 1) x =
          -bottleneckLogDeriv k x * pedestrianFlux ε ρ x ∧
        derivWithin ρ (Set.Icc 0 1) x = (ρ x * (1 - ρ x) - pedestrianFlux ε ρ x) / ε := by
      intro x hx
      have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 1) x := uniqueDiffOn_Icc zero_lt_one x hx
      have hj0 := (hj_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have hρ0 := (hρ_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have hmk := (hj0.prodMk ((hasDerivWithinAt_id x _).prodMk hρ0)).derivWithin hu
      dsimp only [id_eq] at hmk
      rw [hγ_ode x hx, slowVectorField_def] at hmk
      exact ⟨(Prod.ext_iff.mp hmk).1.symm, (Prod.ext_iff.mp (Prod.ext_iff.mp hmk).2).2.symm⟩
    have hρ2 : ContDiffOn ℝ 2 ρ (Set.Icc 0 1) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      have hrhs : ContDiffOn ℝ 1
          (fun x ↦ (ρ x * (1 - ρ x) - pedestrianFlux ε ρ x) / ε) (Set.Icc 0 1) :=
        ((hρ_c1.mul (contDiffOn_const.sub hρ_c1)).sub hj_c1).div_const ε
      exact ⟨hρ_c1.differentiableOn one_ne_zero, by simp, hrhs.congr fun x hx ↦ (hcoord x hx).2⟩
    refine ⟨hρ2, fun x hx ↦ ?_, hbc0, hbc1⟩
    have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 1) x := uniqueDiffOn_Icc zero_lt_one x hx
    have hk_d := (hk.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hj_d : HasDerivWithinAt (pedestrianFlux ε ρ)
        (-bottleneckLogDeriv k x * pedestrianFlux ε ρ x) (Set.Icc 0 1) x :=
      (hcoord x hx).1 ▸ (hj_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hJ_d : HasDerivWithinAt (totalPedestrianFlux k ε ρ)
        (derivWithin k (Set.Icc 0 1) x * pedestrianFlux ε ρ x +
          k x * (-bottleneckLogDeriv k x * pedestrianFlux ε ρ x)) (Set.Icc 0 1) x := hk_d.mul hj_d
    have hkx_ne : k x ≠ 0 := (hk_pos x hx).ne'
    rw [hJ_d.derivWithin hu, bottleneckLogDeriv_def]; field_simp; ring

/-- Fast-scale rescaling: for $\varepsilon > 0$ and stationary $\rho$,
$\chi \mapsto (j(\varepsilon \chi), \varepsilon \chi, \rho(\varepsilon \chi))$ on
$[0, 1 / \varepsilon]$ has within-interval derivative given by `fastVectorField`. -/
theorem hasDerivWithinAt_fastTrajectory {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Icc 0 1)) (hk_pos : ∀ x ∈ Set.Icc 0 1, 0 < k x) (hε : 0 < ε)
    (hρ : IsStationarySolution k α β ε ρ) {χ : ℝ} (hχ : χ ∈ Set.Icc 0 (1 / ε)) :
    HasDerivWithinAt (fun τ ↦ (pedestrianFlux ε ρ (ε * τ), ε * τ, ρ (ε * τ)))
      (fastVectorField k ε (pedestrianFlux ε ρ (ε * χ), ε * χ, ρ (ε * χ)))
      (Set.Icc 0 (1 / ε)) χ := by
  have hmaps : Set.MapsTo (fun τ ↦ ε * τ) (Set.Icc 0 (1 / ε)) (Set.Icc 0 1) := fun τ hτ ↦
    ⟨mul_nonneg hε.le hτ.1,
      (mul_le_mul_of_nonneg_left hτ.2 hε.le).trans_eq (mul_one_div_cancel hε.ne')⟩
  have hlin : HasDerivWithinAt (fun τ ↦ ε * τ) ε (Set.Icc 0 (1 / ε)) χ := by
    simpa using (hasDerivWithinAt_id χ (Set.Icc 0 (1 / ε))).const_mul ε
  have hcomp := (hasDerivWithinAt_slowTrajectory hk hk_pos hε hρ (hmaps hχ)).scomp χ hlin hmaps
  rwa [← fastVectorField_eq_smul_slowVectorField k hε.ne'] at hcomp

/-- Fast-scale ODE equation on $[0, 1 / \varepsilon]$ in `derivWithin` form for
$\chi \mapsto (j(\varepsilon \chi), \varepsilon \chi, \rho(\varepsilon \chi))$. -/
theorem derivWithin_fastTrajectory {k : ℝ → ℝ} {α β ε : ℝ} {ρ : ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k (Set.Icc 0 1)) (hk_pos : ∀ x ∈ Set.Icc 0 1, 0 < k x) (hε : 0 < ε)
    (hρ : IsStationarySolution k α β ε ρ) {χ : ℝ} (hχ : χ ∈ Set.Icc 0 (1 / ε)) :
    derivWithin (fun τ ↦ (pedestrianFlux ε ρ (ε * τ), ε * τ, ρ (ε * τ)))
      (Set.Icc 0 (1 / ε)) χ =
      fastVectorField k ε (pedestrianFlux ε ρ (ε * χ), ε * χ, ρ (ε * χ)) :=
  (hasDerivWithinAt_fastTrajectory hk hk_pos hε hρ hχ).derivWithin
    (uniqueDiffOn_Icc (one_div_pos.mpr hε) χ hχ)

end SlowFastSystems

/-! ## 3. Layer Problem, Critical Manifold, Branches, and Fold Line -/

section LayerAndCriticalManifold

/-- Singular $\varepsilon = 0$ layer vector field $(0, 0, \rho(1 - \rho) - j)$ in $\mathbb{R}^3$. -/
def layerVectorField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 0, p.2.2 * (1 - p.2.2) - p.1)

theorem layerVectorField_def (p : ℝ × ℝ × ℝ) :
    layerVectorField p = (0, 0, p.2.2 * (1 - p.2.2) - p.1) := rfl

@[simp, grind =] theorem layerVectorField_fst (p : ℝ × ℝ × ℝ) : (layerVectorField p).1 = 0 := rfl
@[simp, grind =] theorem layerVectorField_snd_fst (p : ℝ × ℝ × ℝ) :
    (layerVectorField p).2.1 = 0 := rfl
@[simp, grind =] theorem layerVectorField_snd_snd (p : ℝ × ℝ × ℝ) :
    (layerVectorField p).2.2 = p.2.2 * (1 - p.2.2) - p.1 := rfl
@[simp, grind =] theorem fastVectorField_zero (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    fastVectorField k 0 p = layerVectorField p := by
  ext <;> simp [fastVectorField_def, layerVectorField_def]

/-- Folded critical manifold $\mathcal{C}_0 = \{ (j, \xi, \rho) \mid j = \rho(1 - \rho) \}$. -/
def criticalManifold : Set (ℝ × ℝ × ℝ) := { p | p.1 = p.2.2 * (1 - p.2.2) }

theorem criticalManifold_def :
    criticalManifold = { p : ℝ × ℝ × ℝ | p.1 = p.2.2 * (1 - p.2.2) } := rfl
@[simp, grind =] theorem mem_criticalManifold_iff {p : ℝ × ℝ × ℝ} :
    p ∈ criticalManifold ↔ p.1 = p.2.2 * (1 - p.2.2) := Iff.rfl

/-- Attracting upper branch $\mathcal{C}_0^a = \{ p \in \mathcal{C}_0 \mid 1 / 2 < \rho \}$. -/
def attractingBranch : Set (ℝ × ℝ × ℝ) := { p | p ∈ criticalManifold ∧ 1 / 2 < p.2.2 }

theorem attractingBranch_def :
    attractingBranch = { p : ℝ × ℝ × ℝ | p ∈ criticalManifold ∧ 1 / 2 < p.2.2 } := rfl
@[simp, grind =] theorem mem_attractingBranch_iff {p : ℝ × ℝ × ℝ} :
    p ∈ attractingBranch ↔ p ∈ criticalManifold ∧ 1 / 2 < p.2.2 := Iff.rfl

/-- Repelling lower branch $\mathcal{C}_0^r = \{ p \in \mathcal{C}_0 \mid \rho < 1 / 2 \}$. -/
def repellingBranch : Set (ℝ × ℝ × ℝ) := { p | p ∈ criticalManifold ∧ p.2.2 < 1 / 2 }

theorem repellingBranch_def :
    repellingBranch = { p : ℝ × ℝ × ℝ | p ∈ criticalManifold ∧ p.2.2 < 1 / 2 } := rfl
@[simp, grind =] theorem mem_repellingBranch_iff {p : ℝ × ℝ × ℝ} :
    p ∈ repellingBranch ↔ p ∈ criticalManifold ∧ p.2.2 < 1 / 2 := Iff.rfl

/-- Line of fold points $F = \{ (j, \xi, \rho) \mid j = 1 / 4 \text{ and } \rho = 1 / 2 \}$. -/
def foldLine : Set (ℝ × ℝ × ℝ) := { p | p.1 = 1 / 4 ∧ p.2.2 = 1 / 2 }

theorem foldLine_def : foldLine = { p : ℝ × ℝ × ℝ | p.1 = 1 / 4 ∧ p.2.2 = 1 / 2 } := rfl
@[simp, grind =] theorem mem_foldLine_iff {p : ℝ × ℝ × ℝ} :
    p ∈ foldLine ↔ p.1 = 1 / 4 ∧ p.2.2 = 1 / 2 := Iff.rfl

/-- A point is an equilibrium of `Papers.arxiv_2211_16652.layerVectorField` iff it lies on
`Papers.arxiv_2211_16652.criticalManifold`. -/
theorem layerVectorField_eq_zero_iff {p : ℝ × ℝ × ℝ} :
    layerVectorField p = 0 ↔ p ∈ criticalManifold := by
  simp only [Prod.ext_iff, layerVectorField_fst, layerVectorField_snd_fst,
    layerVectorField_snd_snd, Prod.fst_zero, Prod.snd_zero, true_and, mem_criticalManifold_iff]
  constructor <;> intro h <;> linarith

/-- The equilibrium set of `Papers.arxiv_2211_16652.layerVectorField` is
`Papers.arxiv_2211_16652.criticalManifold`. -/
theorem setOf_layerVectorField_eq_zero :
    { p : ℝ × ℝ × ℝ | layerVectorField p = 0 } = criticalManifold :=
  Set.ext fun _ ↦ layerVectorField_eq_zero_iff

/-- Decomposition of `Papers.arxiv_2211_16652.criticalManifold` into `attractingBranch`,
  `foldLine`, and
`repellingBranch`. -/
theorem criticalManifold_eq_union :
    criticalManifold = attractingBranch ∪ foldLine ∪ repellingBranch := by
  ext p
  simp only [Set.mem_union, mem_attractingBranch_iff, mem_foldLine_iff, mem_repellingBranch_iff,
    mem_criticalManifold_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases lt_trichotomy p.2.2 (1 / 2) with hlt | heq | hgt
    · exact Or.inr ⟨hp, hlt⟩
    · refine Or.inl (Or.inr ⟨?_, heq⟩); rw [hp, heq]; norm_num
    · exact Or.inl (Or.inl ⟨hp, hgt⟩)
  · rintro ((⟨hp, -⟩ | ⟨hp1, hp2⟩) | ⟨hp, -⟩)
    · exact hp
    · rw [hp1, hp2]; norm_num
    · exact hp

/-- `Papers.arxiv_2211_16652.attractingBranch` and `Papers.arxiv_2211_16652.foldLine` are
disjoint. -/
theorem disjoint_attractingBranch_foldLine : Disjoint attractingBranch foldLine :=
  Set.disjoint_left.mpr fun _ ha hf ↦ by linarith [ha.2, hf.2]

/-- `Papers.arxiv_2211_16652.attractingBranch` and `Papers.arxiv_2211_16652.repellingBranch` are
disjoint. -/
theorem disjoint_attractingBranch_repellingBranch : Disjoint attractingBranch repellingBranch :=
  Set.disjoint_left.mpr fun _ ha hr ↦ by linarith [ha.2, hr.2]

/-- `Papers.arxiv_2211_16652.foldLine` and `Papers.arxiv_2211_16652.repellingBranch` are
disjoint. -/
theorem disjoint_foldLine_repellingBranch : Disjoint foldLine repellingBranch :=
  Set.disjoint_left.mpr fun _ hf hr ↦ by linarith [hf.2, hr.2]

private lemma hasDerivAt_fastReaction (j ρ : ℝ) :
    HasDerivAt (fun r ↦ r * (1 - r) - j) (1 - 2 * ρ) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 * (1 - ρ) + ρ * (0 - 1)) ρ :=
    (hasDerivAt_id ρ).mul ((hasDerivAt_const ρ 1).sub (hasDerivAt_id ρ))
  exact (h1.sub_const j).congr_deriv (by ring)

/-- Fast-direction derivative $\partial_\rho(\rho(1 - \rho) - j) = 1 - 2\rho$. -/
theorem deriv_fastReaction (j ρ : ℝ) : deriv (fun r ↦ r * (1 - r) - j) ρ = 1 - 2 * ρ :=
  (hasDerivAt_fastReaction j ρ).deriv

/-- Second fast-direction derivative $\partial_{\rho\rho}(\rho(1 - \rho) - j) = -2$. -/
theorem deriv2_fastReaction (j ρ : ℝ) : deriv (deriv (fun r ↦ r * (1 - r) - j)) ρ = -2 := by
  have heq : deriv (fun r ↦ r * (1 - r) - j) = fun r ↦ 1 - 2 * r := funext (deriv_fastReaction j)
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r) (0 - 2 * 1) ρ :=
    (hasDerivAt_const ρ 1).sub ((hasDerivAt_id ρ).const_mul 2)
  rw [heq, hd.deriv]; ring

/-- Normal hyperbolicity on $\mathcal{C}_0^a$: the fast eigenvalue $1 - 2\rho$ is negative. -/
theorem deriv_fastReaction_neg_of_mem_attractingBranch {p : ℝ × ℝ × ℝ}
    (hp : p ∈ attractingBranch) : deriv (fun ρ ↦ ρ * (1 - ρ) - p.1) p.2.2 < 0 := by
  rw [deriv_fastReaction]; linarith [hp.2]

/-- Normal hyperbolicity on $\mathcal{C}_0^r$: the fast eigenvalue $1 - 2\rho$ is positive. -/
theorem deriv_fastReaction_pos_of_mem_repellingBranch {p : ℝ × ℝ × ℝ}
    (hp : p ∈ repellingBranch) : 0 < deriv (fun ρ ↦ ρ * (1 - ρ) - p.1) p.2.2 := by
  rw [deriv_fastReaction]; linarith [hp.2]

/-- Nondegenerate fold conditions along $F$: the first fast derivative vanishes while the second
fast derivative equals $-2$. -/
theorem deriv_fastReaction_foldLine {p : ℝ × ℝ × ℝ} (hp : p ∈ foldLine) :
    deriv (fun ρ ↦ ρ * (1 - ρ) - p.1) p.2.2 = 0 ∧
      deriv (deriv (fun ρ ↦ ρ * (1 - ρ) - p.1)) p.2.2 = -2 :=
  ⟨by rw [deriv_fastReaction, hp.2]; norm_num, deriv2_fastReaction p.1 p.2.2⟩

/-- Upper root $\rho^+(j) = \frac{1}{2}(1 + \sqrt{1 - 4j})$ of $\rho(1 - \rho) = j$. -/
noncomputable def upperCritRoot (j : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * j)) / 2

theorem upperCritRoot_def (j : ℝ) : upperCritRoot j = (1 + Real.sqrt (1 - 4 * j)) / 2 := rfl

/-- Lower root $\rho^-(j) = \frac{1}{2}(1 - \sqrt{1 - 4j})$ of $\rho(1 - \rho) = j$. -/
noncomputable def lowerCritRoot (j : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * j)) / 2

theorem lowerCritRoot_def (j : ℝ) : lowerCritRoot j = (1 - Real.sqrt (1 - 4 * j)) / 2 := rfl

@[simp, grind =] theorem one_sub_upperCritRoot (j : ℝ) : 1 - upperCritRoot j = lowerCritRoot j := by
  rw [upperCritRoot_def, lowerCritRoot_def]; ring
@[simp, grind =] theorem one_sub_lowerCritRoot (j : ℝ) : 1 - lowerCritRoot j = upperCritRoot j := by
  rw [upperCritRoot_def, lowerCritRoot_def]; ring
@[grind =] theorem upperCritRoot_quarter : upperCritRoot (1 / 4) = 1 / 2 := by
  rw [upperCritRoot_def]; norm_num
@[grind =] theorem lowerCritRoot_quarter : lowerCritRoot (1 / 4) = 1 / 2 := by
  rw [lowerCritRoot_def]; norm_num

/-- Reflection sum identity $\rho^+(j) + \rho^-(j) = 1$. -/
theorem upperCritRoot_add_lowerCritRoot (j : ℝ) : upperCritRoot j + lowerCritRoot j = 1 := by
  rw [upperCritRoot_def, lowerCritRoot_def]; ring

/-- `Papers.arxiv_2211_16652.upperCritRoot j` always lies in $[1/2, \infty)$. -/
theorem half_le_upperCritRoot (j : ℝ) : 1 / 2 ≤ upperCritRoot j := by
  rw [upperCritRoot_def]; linarith [Real.sqrt_nonneg (1 - 4 * j)]

/-- `Papers.arxiv_2211_16652.lowerCritRoot j` always lies in $(-\infty, 1/2]$. -/
theorem lowerCritRoot_le_half (j : ℝ) : lowerCritRoot j ≤ 1 / 2 := by
  rw [lowerCritRoot_def]; linarith [Real.sqrt_nonneg (1 - 4 * j)]

/-- For $j < 1/4$, `Papers.arxiv_2211_16652.upperCritRoot j` lies strictly above $1/2$. -/
theorem half_lt_upperCritRoot {j : ℝ} (hj : j < 1 / 4) : 1 / 2 < upperCritRoot j := by
  rw [upperCritRoot_def]; linarith [Real.sqrt_pos.mpr (show 0 < 1 - 4 * j by linarith)]

/-- For $j < 1/4$, `Papers.arxiv_2211_16652.lowerCritRoot j` lies strictly below $1/2$. -/
theorem lowerCritRoot_lt_half {j : ℝ} (hj : j < 1 / 4) : lowerCritRoot j < 1 / 2 := by
  rw [lowerCritRoot_def]; linarith [Real.sqrt_pos.mpr (show 0 < 1 - 4 * j by linarith)]

/-- For $j \le 1/4$, `Papers.arxiv_2211_16652.upperCritRoot j` satisfies $\rho(1 - \rho) = j$. -/
theorem upperCritRoot_mul_one_sub {j : ℝ} (hj : j ≤ 1 / 4) :
    upperCritRoot j * (1 - upperCritRoot j) = j := by
  have hsq : Real.sqrt (1 - 4 * j) ^ 2 = 1 - 4 * j := Real.sq_sqrt (by linarith)
  rw [one_sub_upperCritRoot, upperCritRoot_def, lowerCritRoot_def]; linarith

/-- For $j \le 1/4$, `Papers.arxiv_2211_16652.lowerCritRoot j` satisfies $\rho(1 - \rho) = j$. -/
theorem lowerCritRoot_mul_one_sub {j : ℝ} (hj : j ≤ 1 / 4) :
    lowerCritRoot j * (1 - lowerCritRoot j) = j := by
  rw [one_sub_lowerCritRoot, mul_comm, ← one_sub_upperCritRoot]
  exact upperCritRoot_mul_one_sub hj

/-- Quadratic root characterization of $\rho(1 - \rho) = j$ for $j \le 1/4$. -/
theorem quad_eq_iff_critRoot {j ρ : ℝ} (hj : j ≤ 1 / 4) :
    ρ * (1 - ρ) = j ↔ ρ = lowerCritRoot j ∨ ρ = upperCritRoot j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq : (2 * ρ - 1) ^ 2 = Real.sqrt (1 - 4 * j) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · right; rw [upperCritRoot_def]; linarith
    · left; rw [lowerCritRoot_def]; linarith
  · rintro (rfl | rfl)
    · exact lowerCritRoot_mul_one_sub hj
    · exact upperCritRoot_mul_one_sub hj

end LayerAndCriticalManifold

/-! ## 4. Euclidean Phase-Space Metric Bridge -/

section EuclideanBridge

/-- Embedding of $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ into
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def toEuclideanPhase (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

theorem toEuclideanPhase_def (p : ℝ × ℝ × ℝ) :
    toEuclideanPhase p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := rfl

@[simp, grind =] theorem toEuclideanPhase_zero (p : ℝ × ℝ × ℝ) : toEuclideanPhase p 0 = p.1 := rfl
@[simp, grind =] theorem toEuclideanPhase_one (p : ℝ × ℝ × ℝ) : toEuclideanPhase p 1 = p.2.1 := rfl
@[simp, grind =] theorem toEuclideanPhase_two (p : ℝ × ℝ × ℝ) : toEuclideanPhase p 2 = p.2.2 := rfl

private lemma dist_sq_toEuclideanPhase (p q : ℝ × ℝ × ℝ) :
    dist (toEuclideanPhase p) (toEuclideanPhase q) ^ 2 =
      dist p.1 q.1 ^ 2 + dist p.2.1 q.2.1 ^ 2 + dist p.2.2 q.2.2 ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

/-- Sup-metric distance on $\mathbb{R}^3$ is bounded by Euclidean $\ell^2$ distance. -/
theorem dist_le_dist_toEuclideanPhase (p q : ℝ × ℝ × ℝ) :
    dist p q ≤ dist (toEuclideanPhase p) (toEuclideanPhase q) := by
  have hsq := dist_sq_toEuclideanPhase p q
  have hd : 0 ≤ dist (toEuclideanPhase p) (toEuclideanPhase q) := dist_nonneg
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [← sq_le_sq₀ dist_nonneg hd]
    nlinarith [sq_nonneg (dist p.2.1 q.2.1), sq_nonneg (dist p.2.2 q.2.2)]
  · rw [← sq_le_sq₀ dist_nonneg hd]
    nlinarith [sq_nonneg (dist p.1 q.1), sq_nonneg (dist p.2.2 q.2.2)]
  · rw [← sq_le_sq₀ dist_nonneg hd]
    nlinarith [sq_nonneg (dist p.1 q.1), sq_nonneg (dist p.2.1 q.2.1)]

/-- Euclidean $\ell^2$ distance under `Papers.arxiv_2211_16652.toEuclideanPhase` is at most
$\sqrt{3}$ times
sup-distance. -/
theorem dist_toEuclideanPhase_le (p q : ℝ × ℝ × ℝ) :
    dist (toEuclideanPhase p) (toEuclideanPhase q) ≤ Real.sqrt 3 * dist p q := by
  have h1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h23 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist p.2.1 q.2.1 ≤ dist p q := by
    refine le_trans ?_ h23; rw [Prod.dist_eq]; exact le_max_left _ _
  have h3 : dist p.2.2 q.2.2 ≤ dist p q := by
    refine le_trans ?_ h23; rw [Prod.dist_eq]; exact le_max_right _ _
  have hrhs : 0 ≤ Real.sqrt 3 * dist p q := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs, dist_sq_toEuclideanPhase, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr h1, (sq_le_sq₀ dist_nonneg dist_nonneg).mpr h2,
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr h3]

private lemma isBounded_image_toEuclideanPhase {A : Set (ℝ × ℝ × ℝ)} (hbA : IsBounded A) :
    IsBounded (toEuclideanPhase '' A) := by
  rw [Metric.isBounded_iff] at hbA ⊢
  obtain ⟨C, hC⟩ := hbA
  refine ⟨Real.sqrt 3 * max C 0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact (dist_toEuclideanPhase_le p q).trans
    (mul_le_mul_of_nonneg_left ((hC hp hq).trans (le_max_left C 0)) (Real.sqrt_nonneg 3))

/-- Product Hausdorff distance is bounded by Euclidean $\ell^2$ Hausdorff distance for bounded
nonempty subsets of $\mathbb{R}^3$. -/
theorem hausdorffDist_le_toEuclideanPhase {A B : Set (ℝ × ℝ × ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    Metric.hausdorffDist A B ≤
      Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) := by
  have hfin : Metric.hausdorffEDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA.image _) (hB.image _)
      (isBounded_image_toEuclideanPhase hbA) (isBounded_image_toEuclideanPhase hbB)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set r := Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) + δ
  have hlt : Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) < r :=
    lt_add_of_pos_right _ hδ
  refine Metric.hausdorffDist_le_of_mem_dist (add_nonneg Metric.hausdorffDist_nonneg hδ.le)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨_, ⟨y, hyB, rfl⟩, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_image_of_mem _ hx) hlt hfin
    exact ⟨y, hyB, (dist_le_dist_toEuclideanPhase x y).trans hxy.le⟩
  · obtain ⟨_, ⟨x, hxA, rfl⟩, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (Set.mem_image_of_mem _ hy) hlt hfin
    rw [dist_comm] at hxy
    exact ⟨x, hxA, (dist_le_dist_toEuclideanPhase y x).trans hxy.le⟩

/-- Euclidean $\ell^2$ Hausdorff distance is at most $\sqrt{3}$ times product Hausdorff distance for
bounded nonempty subsets of $\mathbb{R}^3$. -/
theorem hausdorffDist_toEuclideanPhase_le {A B : Set (ℝ × ℝ × ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) ≤
      Real.sqrt 3 * Metric.hausdorffDist A B := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set η := δ / Real.sqrt 3
  have hη : 0 < η := div_pos hδ hsqrt_pos
  set r := Metric.hausdorffDist A B + η
  have hlt : Metric.hausdorffDist A B < r := lt_add_of_pos_right _ hη
  have hle : Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B) ≤
      Real.sqrt 3 * r := by
    refine Metric.hausdorffDist_le_of_mem_dist
      (mul_nonneg hsqrt_pos.le (add_nonneg Metric.hausdorffDist_nonneg hη.le)) ?_ ?_
    · rintro _ ⟨x, hxA, rfl⟩
      obtain ⟨y, hyB, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxA hlt hfin
      exact ⟨toEuclideanPhase y, Set.mem_image_of_mem _ hyB,
        (dist_toEuclideanPhase_le x y).trans (mul_le_mul_of_nonneg_left hxy.le hsqrt_pos.le)⟩
    · rintro _ ⟨y, hyB, rfl⟩
      obtain ⟨x, hxA, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyB hlt hfin
      rw [dist_comm] at hxy
      exact ⟨toEuclideanPhase x, Set.mem_image_of_mem _ hxA,
        (dist_toEuclideanPhase_le y x).trans (mul_le_mul_of_nonneg_left hxy.le hsqrt_pos.le)⟩
  calc
    Metric.hausdorffDist (toEuclideanPhase '' A) (toEuclideanPhase '' B)
      ≤ Real.sqrt 3 * (Metric.hausdorffDist A B + δ / Real.sqrt 3) := hle
    _ = Real.sqrt 3 * Metric.hausdorffDist A B + δ := by
      rw [mul_add, mul_div_cancel₀ _ hsqrt_pos.ne']

end EuclideanBridge

/-! ## 5. Main Bottleneck Assumption, Canard Branches, and Concrete Witnesses -/

section BottleneckAndCanards

/-- Standing bottleneck hypothesis: $k \in C^2([0, 1])$, $k > 0$ on $[0, 1]$, and $k$ attains a
unique global nondegenerate minimum on $[0, 1]$ at $x^\ast \in (0, 1)$ with $k'(x^\ast) = 0$ and
$k''(x^\ast) > 0$. -/
def IsBottleneck (k : ℝ → ℝ) (xStar : ℝ) : Prop :=
  ContDiffOn ℝ 2 k (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc 0 1, 0 < k x) ∧ xStar ∈ Set.Ioo 0 1 ∧
    (∀ x ∈ Set.Icc 0 1, x ≠ xStar → k xStar < k x) ∧
    deriv k xStar = 0 ∧ 0 < deriv (deriv k) xStar

theorem isBottleneck_def (k : ℝ → ℝ) (xStar : ℝ) :
    IsBottleneck k xStar =
      (ContDiffOn ℝ 2 k (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc 0 1, 0 < k x) ∧ xStar ∈ Set.Ioo 0 1 ∧
        (∀ x ∈ Set.Icc 0 1, x ≠ xStar → k xStar < k x) ∧
        deriv k xStar = 0 ∧ 0 < deriv (deriv k) xStar) := rfl

@[simp, grind =] theorem isBottleneck_iff {k : ℝ → ℝ} {xStar : ℝ} :
    IsBottleneck k xStar ↔
      ContDiffOn ℝ 2 k (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc 0 1, 0 < k x) ∧ xStar ∈ Set.Ioo 0 1 ∧
        (∀ x ∈ Set.Icc 0 1, x ≠ xStar → k xStar < k x) ∧
        deriv k xStar = 0 ∧ 0 < deriv (deriv k) xStar := Iff.rfl

section BottleneckProjections

variable {k : ℝ → ℝ} {xStar : ℝ}

/-- $C^2([0, 1])$ regularity of a bottleneck profile. -/
theorem IsBottleneck.contDiffOn (h : IsBottleneck k xStar) : ContDiffOn ℝ 2 k (Set.Icc 0 1) := h.1

/-- Strict positivity of a bottleneck profile on $[0, 1]$. -/
theorem IsBottleneck.pos (h : IsBottleneck k xStar) {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < k x :=
  h.2.1 x hx

/-- The minimum point $x^\ast$ lies in $(0, 1)$. -/
theorem IsBottleneck.mem_Ioo (h : IsBottleneck k xStar) : xStar ∈ Set.Ioo 0 1 := h.2.2.1

/-- The minimum point $x^\ast$ lies in $[0, 1]$. -/
theorem IsBottleneck.mem_Icc (h : IsBottleneck k xStar) : xStar ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self h.mem_Ioo

/-- Strict global minimality of $k(x^\ast)$ away from $x^\ast$ on $[0, 1]$. -/
theorem IsBottleneck.lt_of_ne (h : IsBottleneck k xStar) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hne : x ≠ xStar) : k xStar < k x := h.2.2.2.1 x hx hne

/-- Non-strict global minimality $k(x^\ast) \le k(x)$ for all $x \in [0, 1]$. -/
theorem IsBottleneck.le (h : IsBottleneck k xStar) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    k xStar ≤ k x :=
  (eq_or_ne x xStar).elim (fun hEq ↦ hEq ▸ le_rfl) fun hne ↦ (h.lt_of_ne hx hne).le

/-- At the entrance $x = 0$, $k(x^\ast) < k(0)$. -/
theorem IsBottleneck.lt_zero (h : IsBottleneck k xStar) : k xStar < k 0 :=
  h.lt_of_ne (Set.left_mem_Icc.mpr zero_le_one) h.mem_Ioo.1.ne

/-- At the exit $x = 1$, $k(x^\ast) < k(1)$. -/
theorem IsBottleneck.lt_one (h : IsBottleneck k xStar) : k xStar < k 1 :=
  h.lt_of_ne (Set.right_mem_Icc.mpr zero_le_one) h.mem_Ioo.2.ne'

/-- Critical-point condition $k'(x^\ast) = 0$. -/
theorem IsBottleneck.deriv_eq_zero (h : IsBottleneck k xStar) : deriv k xStar = 0 := h.2.2.2.2.1

/-- Nondegeneracy condition $k''(x^\ast) > 0$. -/
theorem IsBottleneck.deriv2_pos (h : IsBottleneck k xStar) : 0 < deriv (deriv k) xStar :=
  h.2.2.2.2.2

/-- The logarithmic derivative $g = k' / k$ vanishes at $x^\ast$. -/
theorem IsBottleneck.bottleneckLogDeriv_eq_zero (h : IsBottleneck k xStar) :
    bottleneckLogDeriv k xStar = 0 := by
  rw [bottleneckLogDeriv_eq_deriv_div h.mem_Ioo, h.deriv_eq_zero, zero_div]

/-- At the bottleneck minimum $x^\ast$, $g'(x^\ast) = k''(x^\ast) / k(x^\ast)$. -/
theorem IsBottleneck.deriv_bottleneckLogDeriv_eq (h : IsBottleneck k xStar) :
    deriv (bottleneckLogDeriv k) xStar = deriv (deriv k) xStar / k xStar := by
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 xStar := isOpen_Ioo.mem_nhds h.mem_Ioo
  have hev : bottleneckLogDeriv k =ᶠ[𝓝 xStar] (deriv k / k) := by
    filter_upwards [hnhds] with x hx using bottleneckLogDeriv_eq_deriv_div hx
  have hk_succ := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ)) isOpen_Ioo).mp
    (h.contDiffOn.mono Set.Ioo_subset_Icc_self)
  have hk_diff := (hk_succ.1 xStar h.mem_Ioo).differentiableAt hnhds
  have hdk_diff := (hk_succ.2.2.differentiableOn one_ne_zero xStar h.mem_Ioo).differentiableAt hnhds
  have hk_ne : k xStar ≠ 0 := (h.pos h.mem_Icc).ne'
  rw [hev.deriv_eq, (hdk_diff.hasDerivAt.div hk_diff.hasDerivAt hk_ne).deriv, h.deriv_eq_zero]
  field_simp; ring

/-- At the bottleneck minimum $x^\ast$, $g'(x^\ast) > 0$. -/
theorem IsBottleneck.deriv_bottleneckLogDeriv_pos (h : IsBottleneck k xStar) :
    0 < deriv (bottleneckLogDeriv k) xStar := by
  rw [h.deriv_bottleneckLogDeriv_eq]; exact div_pos h.deriv2_pos (h.pos h.mem_Icc)

end BottleneckProjections

/-- Primary folded-saddle canard point $p^\ast = (1/4, x^\ast, 1/2)$ on the fold line $F$. -/
noncomputable def foldedSaddlePoint (xStar : ℝ) : ℝ × ℝ × ℝ := (1 / 4, xStar, 1 / 2)

theorem foldedSaddlePoint_def (xStar : ℝ) : foldedSaddlePoint xStar = (1 / 4, xStar, 1 / 2) := rfl
@[simp, grind =] theorem foldedSaddlePoint_fst (xStar : ℝ) :
    (foldedSaddlePoint xStar).1 = 1 / 4 := rfl
@[simp, grind =] theorem foldedSaddlePoint_snd_fst (xStar : ℝ) :
    (foldedSaddlePoint xStar).2.1 = xStar := rfl
@[simp, grind =] theorem foldedSaddlePoint_snd_snd (xStar : ℝ) :
    (foldedSaddlePoint xStar).2.2 = 1 / 2 := rfl

/-- The folded saddle point $p^\ast$ lies on `Papers.arxiv_2211_16652.foldLine`. -/
theorem foldedSaddlePoint_mem_foldLine (xStar : ℝ) : foldedSaddlePoint xStar ∈ foldLine :=
  ⟨rfl, rfl⟩

/-- Upper algebraic canard branch
$\rho_c^+(\xi) = \frac{1}{2}\bigl(1 + \sqrt{1 - k(x^\ast) / k(\xi)}\bigr)$. -/
noncomputable def canardUpperBranch (k : ℝ → ℝ) (xStar ξ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - k xStar / k ξ)) / 2

theorem canardUpperBranch_def (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardUpperBranch k xStar ξ = (1 + Real.sqrt (1 - k xStar / k ξ)) / 2 := rfl

/-- Lower algebraic canard branch
$\rho_c^-(\xi) = \frac{1}{2}\bigl(1 - \sqrt{1 - k(x^\ast) / k(\xi)}\bigr)$. -/
noncomputable def canardLowerBranch (k : ℝ → ℝ) (xStar ξ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - k xStar / k ξ)) / 2

theorem canardLowerBranch_def (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardLowerBranch k xStar ξ = (1 - Real.sqrt (1 - k xStar / k ξ)) / 2 := rfl

/-- Entrance faux-canard density $\rho_c^0 = \rho_c^-(0)$. -/
noncomputable def canardEntryRho (k : ℝ → ℝ) (xStar : ℝ) : ℝ := canardLowerBranch k xStar 0

theorem canardEntryRho_def (k : ℝ → ℝ) (xStar : ℝ) :
    canardEntryRho k xStar = canardLowerBranch k xStar 0 := rfl

/-- Exit faux-canard density $\rho_c^1 = \rho_c^+(1)$. -/
noncomputable def canardExitRho (k : ℝ → ℝ) (xStar : ℝ) : ℝ := canardUpperBranch k xStar 1

theorem canardExitRho_def (k : ℝ → ℝ) (xStar : ℝ) :
    canardExitRho k xStar = canardUpperBranch k xStar 1 := rfl

/-- Entrance point $p_c^0 = (\rho_c^0(1 - \rho_c^0), 0, 1 - \rho_c^0)$ of the maximal canard. -/
noncomputable def canardStartPoint (k : ℝ → ℝ) (xStar : ℝ) : ℝ × ℝ × ℝ :=
  (canardEntryRho k xStar * (1 - canardEntryRho k xStar), 0, 1 - canardEntryRho k xStar)

theorem canardStartPoint_def (k : ℝ → ℝ) (xStar : ℝ) :
    canardStartPoint k xStar =
      (canardEntryRho k xStar * (1 - canardEntryRho k xStar), 0, 1 - canardEntryRho k xStar) := rfl
@[simp, grind =] theorem canardStartPoint_fst (k : ℝ → ℝ) (xStar : ℝ) :
    (canardStartPoint k xStar).1 = canardEntryRho k xStar * (1 - canardEntryRho k xStar) := rfl
@[simp, grind =] theorem canardStartPoint_snd_fst (k : ℝ → ℝ) (xStar : ℝ) :
    (canardStartPoint k xStar).2.1 = 0 := rfl
@[simp, grind =] theorem canardStartPoint_snd_snd (k : ℝ → ℝ) (xStar : ℝ) :
    (canardStartPoint k xStar).2.2 = 1 - canardEntryRho k xStar := rfl

/-- Exit point $p_c^1 = (\rho_c^1(1 - \rho_c^1), 1, 1 - \rho_c^1)$ of the maximal canard. -/
noncomputable def canardEndPoint (k : ℝ → ℝ) (xStar : ℝ) : ℝ × ℝ × ℝ :=
  (canardExitRho k xStar * (1 - canardExitRho k xStar), 1, 1 - canardExitRho k xStar)

theorem canardEndPoint_def (k : ℝ → ℝ) (xStar : ℝ) :
    canardEndPoint k xStar =
      (canardExitRho k xStar * (1 - canardExitRho k xStar), 1, 1 - canardExitRho k xStar) := rfl
@[simp, grind =] theorem canardEndPoint_fst (k : ℝ → ℝ) (xStar : ℝ) :
    (canardEndPoint k xStar).1 = canardExitRho k xStar * (1 - canardExitRho k xStar) := rfl
@[simp, grind =] theorem canardEndPoint_snd_fst (k : ℝ → ℝ) (xStar : ℝ) :
    (canardEndPoint k xStar).2.1 = 1 := rfl
@[simp, grind =] theorem canardEndPoint_snd_snd (k : ℝ → ℝ) (xStar : ℝ) :
    (canardEndPoint k xStar).2.2 = 1 - canardExitRho k xStar := rfl

/-- Reflection symmetry $\rho_c^+(\xi) + \rho_c^-(\xi) = 1$ across the fold line $\rho = 1/2$. -/
theorem canardUpperBranch_add_canardLowerBranch (k : ℝ → ℝ) (xStar ξ : ℝ) :
    canardUpperBranch k xStar ξ + canardLowerBranch k xStar ξ = 1 := by
  rw [canardUpperBranch_def, canardLowerBranch_def]; ring

@[simp, grind =] theorem one_sub_canardUpperBranch (k : ℝ → ℝ) (xStar ξ : ℝ) :
    1 - canardUpperBranch k xStar ξ = canardLowerBranch k xStar ξ := by
  linarith [canardUpperBranch_add_canardLowerBranch k xStar ξ]
@[simp, grind =] theorem one_sub_canardLowerBranch (k : ℝ → ℝ) (xStar ξ : ℝ) :
    1 - canardLowerBranch k xStar ξ = canardUpperBranch k xStar ξ := by
  linarith [canardUpperBranch_add_canardLowerBranch k xStar ξ]

/-- Conservation identity $k(\xi)\,\rho_c^+(\xi)(1 - \rho_c^+(\xi)) = k(x^\ast) / 4$ on $[0, 1]$. -/
theorem canardUpperBranch_flux_eq {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 1) :
    k ξ * (canardUpperBranch k xStar ξ * (1 - canardUpperBranch k xStar ξ)) = k xStar / 4 := by
  have hkξ_pos : 0 < k ξ := hk.pos hξ
  have hsq : Real.sqrt (1 - k xStar / k ξ) ^ 2 = 1 - k xStar / k ξ :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hkξ_pos).mpr (hk.le hξ)))
  have hprod : canardUpperBranch k xStar ξ * (1 - canardUpperBranch k xStar ξ) =
      k xStar / (4 * k ξ) := by
    rw [one_sub_canardUpperBranch, canardUpperBranch_def, canardLowerBranch_def]
    calc
      (1 + Real.sqrt (1 - k xStar / k ξ)) / 2 * ((1 - Real.sqrt (1 - k xStar / k ξ)) / 2)
        = (1 - Real.sqrt (1 - k xStar / k ξ) ^ 2) / 4 := by ring
      _ = k xStar / (4 * k ξ) := by rw [hsq]; ring
  have hkξ_ne : k ξ ≠ 0 := hkξ_pos.ne'
  rw [hprod]; field_simp

/-- Conservation identity $k(\xi)\,\rho_c^-(\xi)(1 - \rho_c^-(\xi)) = k(x^\ast) / 4$ on $[0, 1]$. -/
theorem canardLowerBranch_flux_eq {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 1) :
    k ξ * (canardLowerBranch k xStar ξ * (1 - canardLowerBranch k xStar ξ)) = k xStar / 4 := by
  rw [one_sub_canardLowerBranch, mul_comm (canardLowerBranch k xStar ξ),
    ← one_sub_canardUpperBranch]
  exact canardUpperBranch_flux_eq hk hξ

/-- At $\xi = x^\ast$, both canard branches pass through $\rho = 1/2$. -/
theorem canardBranches_at_xStar {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardUpperBranch k xStar xStar = 1 / 2 ∧ canardLowerBranch k xStar xStar = 1 / 2 := by
  simp [canardUpperBranch_def, canardLowerBranch_def, div_self (hk.pos hk.mem_Icc).ne']

/-- Under `Papers.arxiv_2211_16652.IsBottleneck`, $0 < \rho_c^0$. -/
theorem canardEntryRho_pos {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    0 < canardEntryRho k xStar := by
  rw [canardEntryRho_def, canardLowerBranch_def]
  have hdiv : 0 < k xStar / k 0 :=
    div_pos (hk.pos hk.mem_Icc) (hk.pos (Set.left_mem_Icc.mpr zero_le_one))
  linarith [(Real.sqrt_lt' zero_lt_one).mpr (show 1 - k xStar / k 0 < 1 ^ 2 by linarith)]

/-- Under `Papers.arxiv_2211_16652.IsBottleneck`, $\rho_c^0 < 1/2$. -/
theorem canardEntryRho_lt_half {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardEntryRho k xStar < 1 / 2 := by
  rw [canardEntryRho_def, canardLowerBranch_def]
  have hdiv : k xStar / k 0 < 1 := (div_lt_one (hk.pos (Set.left_mem_Icc.mpr zero_le_one))).mpr
    hk.lt_zero
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr hdiv)]

/-- Under `Papers.arxiv_2211_16652.IsBottleneck`, $1/2 < \rho_c^1$. -/
theorem half_lt_canardExitRho {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    1 / 2 < canardExitRho k xStar := by
  rw [canardExitRho_def, canardUpperBranch_def]
  have hdiv : k xStar / k 1 < 1 := (div_lt_one (hk.pos (Set.right_mem_Icc.mpr zero_le_one))).mpr
    hk.lt_one
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr hdiv)]

/-- Under `Papers.arxiv_2211_16652.IsBottleneck`, $\rho_c^1 < 1$. -/
theorem canardExitRho_lt_one {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardExitRho k xStar < 1 := by
  rw [canardExitRho_def, canardUpperBranch_def]
  have hdiv : 0 < k xStar / k 1 :=
    div_pos (hk.pos hk.mem_Icc) (hk.pos (Set.right_mem_Icc.mpr zero_le_one))
  linarith [(Real.sqrt_lt' zero_lt_one).mpr (show 1 - k xStar / k 1 < 1 ^ 2 by linarith)]

/-- Entrance flux relation $\rho_c^0 (1 - \rho_c^0) = k(x^\ast) / (4 k(0))$. -/
theorem canardEntryRho_mul_one_sub {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardEntryRho k xStar * (1 - canardEntryRho k xStar) = k xStar / (4 * k 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have hk0_ne : k 0 ≠ 0 := (hk.pos h0).ne'
  have hflux := canardLowerBranch_flux_eq hk h0
  rw [canardEntryRho_def]; field_simp at hflux ⊢; linarith

/-- Exit flux relation $\rho_c^1 (1 - \rho_c^1) = k(x^\ast) / (4 k(1))$. -/
theorem canardExitRho_mul_one_sub {k : ℝ → ℝ} {xStar : ℝ} (hk : IsBottleneck k xStar) :
    canardExitRho k xStar * (1 - canardExitRho k xStar) = k xStar / (4 * k 1) := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hk1_ne : k 1 ≠ 0 := (hk.pos h1).ne'
  have hflux := canardUpperBranch_flux_eq hk h1
  rw [canardExitRho_def]; field_simp at hflux ⊢; linarith

/-- Under `Papers.arxiv_2211_16652.IsBottleneck`,
  `Papers.arxiv_2211_16652.canardStartPoint` lies on `Papers.arxiv_2211_16652.attractingBranch`
  and
`Papers.arxiv_2211_16652.canardEndPoint` lies on `Papers.arxiv_2211_16652.repellingBranch`. -/
theorem canardStartPoint_mem_and_canardEndPoint_mem {k : ℝ → ℝ} {xStar : ℝ}
    (hk : IsBottleneck k xStar) :
    canardStartPoint k xStar ∈ attractingBranch ∧ canardEndPoint k xStar ∈ repellingBranch :=
  ⟨⟨by simp [mem_criticalManifold_iff]; ring,
      by simp only [canardStartPoint_snd_snd]; linarith [canardEntryRho_lt_half hk]⟩,
    ⟨by simp [mem_criticalManifold_iff]; ring,
      by simp only [canardEndPoint_snd_snd]; linarith [half_lt_canardExitRho hk]⟩⟩

/-! ### Concrete Bottleneck Profiles -/

/-- Canonical symmetric quadratic bottleneck $k(x) = 1 + (x - 1/2)^2$ on $[0, 1]$. -/
noncomputable def quadBottleneck (x : ℝ) : ℝ := 1 + (x - 1 / 2) ^ 2

theorem quadBottleneck_def (x : ℝ) : quadBottleneck x = 1 + (x - 1 / 2) ^ 2 := rfl
@[simp, grind =] theorem quadBottleneck_zero : quadBottleneck 0 = 5 / 4 := by
  rw [quadBottleneck_def]; norm_num
@[grind =] theorem quadBottleneck_half : quadBottleneck (1 / 2) = 1 := by
  rw [quadBottleneck_def]; norm_num
@[simp, grind =] theorem quadBottleneck_one : quadBottleneck 1 = 5 / 4 := by
  rw [quadBottleneck_def]; norm_num

/-- `Papers.arxiv_2211_16652.quadBottleneck` satisfies `Papers.arxiv_2211_16652.IsBottleneck` at
$x^\ast = 1/2$. -/
theorem isBottleneck_quadBottleneck : IsBottleneck quadBottleneck (1 / 2) := by
  have hd1 : ∀ x : ℝ, HasDerivAt quadBottleneck (2 * (x - 1 / 2)) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have hfn : quadBottleneck = fun y ↦ 1 + (y - 1 / 2) * (y - 1 / 2) := by
      ext y; rw [quadBottleneck_def]; ring
    rw [hfn]; exact ((hsub.mul hsub).const_add 1).congr_deriv (by ring)
  have hderiv_eq : deriv quadBottleneck = fun x ↦ 2 * (x - 1 / 2) := funext fun x ↦ (hd1 x).deriv
  refine ⟨contDiffOn_const.add ((contDiffOn_id.sub contDiffOn_const).pow 2),
    fun x _ ↦ by rw [quadBottleneck_def]; positivity, by constructor <;> norm_num, ?_,
    by rw [hderiv_eq]; norm_num, ?_⟩
  · intro x _ hne
    rw [quadBottleneck_half, quadBottleneck_def]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · rw [hderiv_eq]
    rw [(((hasDerivAt_id (1 / 2)).sub_const (1 / 2)).const_mul 2).deriv]; norm_num

/-- Unit-endpoint quadratic bottleneck $k(x) = w_m + 4(1 - w_m)(x - 1/2)^2$. -/
noncomputable def unitEndBottleneck (wM x : ℝ) : ℝ := wM + 4 * (1 - wM) * (x - 1 / 2) ^ 2

theorem unitEndBottleneck_def (wM x : ℝ) :
    unitEndBottleneck wM x = wM + 4 * (1 - wM) * (x - 1 / 2) ^ 2 := rfl
@[simp, grind =] theorem unitEndBottleneck_zero (wM : ℝ) : unitEndBottleneck wM 0 = 1 := by
  rw [unitEndBottleneck_def]; ring
@[grind =] theorem unitEndBottleneck_half (wM : ℝ) : unitEndBottleneck wM (1 / 2) = wM := by
  rw [unitEndBottleneck_def]; ring
@[simp, grind =] theorem unitEndBottleneck_one (wM : ℝ) : unitEndBottleneck wM 1 = 1 := by
  rw [unitEndBottleneck_def]; ring

/-- For every neck width $w_m \in (0, 1)$,
  `Papers.arxiv_2211_16652.unitEndBottleneck wM` satisfies
  `Papers.arxiv_2211_16652.IsBottleneck`
at $x^\ast = 1/2$. -/
theorem isBottleneck_unitEndBottleneck {wM : ℝ} (hw₀ : 0 < wM) (hw₁ : wM < 1) :
    IsBottleneck (unitEndBottleneck wM) (1 / 2) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (unitEndBottleneck wM) (8 * (1 - wM) * (x - 1 / 2)) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have hfn : unitEndBottleneck wM =
        fun y ↦ wM + (4 * (1 - wM)) * ((y - 1 / 2) * (y - 1 / 2)) := by
      ext y; rw [unitEndBottleneck_def]; ring
    rw [hfn]
    exact (((hsub.mul hsub).const_mul (4 * (1 - wM))).const_add wM).congr_deriv (by ring)
  have hderiv_eq : deriv (unitEndBottleneck wM) = fun x ↦ 8 * (1 - wM) * (x - 1 / 2) :=
    funext fun x ↦ (hd1 x).deriv
  have hw_sub : 0 < 1 - wM := sub_pos.mpr hw₁
  refine ⟨contDiffOn_const.add (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).pow 2)),
    ?_, by constructor <;> norm_num, ?_, by rw [hderiv_eq]; norm_num, ?_⟩
  · intro x _; rw [unitEndBottleneck_def]
    have hnonneg : 0 ≤ 4 * (1 - wM) * (x - 1 / 2) ^ 2 := by positivity
    linarith
  · intro x _ hne; rw [unitEndBottleneck_half, unitEndBottleneck_def]
    have hsq_pos : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hterm_pos : 0 < 4 * (1 - wM) * (x - 1 / 2) ^ 2 := by positivity
    linarith
  · rw [hderiv_eq]
    have hd2 : HasDerivAt (fun x : ℝ ↦ 8 * (1 - wM) * (x - 1 / 2)) (8 * (1 - wM) * 1) (1 / 2) :=
      ((hasDerivAt_id (1 / 2)).sub_const (1 / 2)).const_mul (8 * (1 - wM))
    rw [hd2.deriv]; linarith

/-- Asymmetric cosine bottleneck profile $k(x) = 1 + a \cos(2\pi x / b)$. -/
noncomputable def cosineBottleneck (a b x : ℝ) : ℝ := 1 + a * Real.cos (2 * Real.pi * x / b)

theorem cosineBottleneck_def (a b x : ℝ) :
    cosineBottleneck a b x = 1 + a * Real.cos (2 * Real.pi * x / b) := rfl
@[simp, grind =] theorem cosineBottleneck_example_zero :
    cosineBottleneck (3 / 10) (3 / 2) 0 = 13 / 10 := by
  rw [cosineBottleneck_def]; simp; norm_num
@[simp, grind =] theorem cosineBottleneck_example_three_quarters :
    cosineBottleneck (3 / 10) (3 / 2) (3 / 4) = 7 / 10 := by
  rw [cosineBottleneck_def, show 2 * Real.pi * (3 / 4) / (3 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num
@[simp, grind =] theorem cosineBottleneck_example_one :
    cosineBottleneck (3 / 10) (3 / 2) 1 = 17 / 20 := by
  rw [cosineBottleneck_def, show 2 * Real.pi * 1 / (3 / 2) = Real.pi / 3 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_three]
  norm_num

/-- The paper's benchmark cosine profile
$k(x) = 1 +
  \frac{3}{10} \cos\bigl(\frac{2\pi x}{3/2}\bigr)$ satisfies
  `Papers.arxiv_2211_16652.IsBottleneck` at
$x^\ast = 3/4$. -/
theorem isBottleneck_cosineBottleneck :
    IsBottleneck (cosineBottleneck (3 / 10) (3 / 2)) (3 / 4) := by
  have hfreq : ∀ x : ℝ, 2 * Real.pi * x / (3 / 2) = (4 * Real.pi / 3) * x := fun _ ↦ by ring
  have hd1 : ∀ x : ℝ, HasDerivAt (cosineBottleneck (3 / 10) (3 / 2))
      (-(2 * Real.pi / 5) * Real.sin ((4 * Real.pi / 3) * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y / (3 / 2)) (4 * Real.pi / 3) x := by
      simpa [hfreq] using (hasDerivAt_id x).const_mul (4 * Real.pi / 3)
    have hadd : HasDerivAt (cosineBottleneck (3 / 10) (3 / 2))
        (3 / 10 * (-Real.sin (2 * Real.pi * x / (3 / 2)) * (4 * Real.pi / 3))) x :=
      (((Real.hasDerivAt_cos _).comp x hlin).const_mul (3 / 10)).const_add 1
    refine hadd.congr_deriv ?_; rw [hfreq x]; ring
  have hderiv_eq : deriv (cosineBottleneck (3 / 10) (3 / 2)) =
      fun x ↦ -(2 * Real.pi / 5) * Real.sin ((4 * Real.pi / 3) * x) :=
    funext fun x ↦ (hd1 x).deriv
  refine ⟨?_, ?_, by constructor <;> norm_num, ?_, ?_, ?_⟩
  · have harg : ContDiffOn ℝ 2 (fun x : ℝ ↦ 2 * Real.pi * x / (3 / 2)) (Set.Icc 0 1) :=
      (contDiffOn_const.mul contDiffOn_id).div_const (3 / 2)
    exact contDiffOn_const.add (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn harg))
  · intro x _; rw [cosineBottleneck_def]; linarith [Real.neg_one_le_cos (2 * Real.pi * x / (3 / 2))]
  · intro x hx hne
    rw [cosineBottleneck_example_three_quarters, cosineBottleneck_def, hfreq x]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos_gt : -1 < Real.cos ((4 * Real.pi / 3) * x) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hθ0 : 0 ≤ (4 * Real.pi / 3) * x := by have hx0 := hx.1; positivity
        have hθpi : (4 * Real.pi / 3) * x < Real.pi := by nlinarith
        simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ0, hθpi.le⟩ ⟨hpi.le, le_rfl⟩ hθpi
      · set ψ := 2 * Real.pi - (4 * Real.pi / 3) * x
        have hψ0 : 0 ≤ ψ := by dsimp [ψ]; nlinarith [hx.2]
        have hψpi : ψ < Real.pi := by dsimp [ψ]; nlinarith
        have hlt_cos := Real.strictAntiOn_cos ⟨hψ0, hψpi.le⟩ ⟨hpi.le, le_rfl⟩ hψpi
        rwa [Real.cos_pi, Real.cos_two_pi_sub] at hlt_cos
    linarith
  · rw [(hd1 (3 / 4)).deriv, show (4 * Real.pi / 3) * (3 / 4) = Real.pi by ring, Real.sin_pi]
    ring
  · rw [hderiv_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ (4 * Real.pi / 3) * x) (4 * Real.pi / 3) (3 / 4) := by
      simpa using (hasDerivAt_id (3 / 4)).const_mul (4 * Real.pi / 3)
    have hd2 : HasDerivAt (fun x ↦ -(2 * Real.pi / 5) * Real.sin ((4 * Real.pi / 3) * x))
        (-(2 * Real.pi / 5) * (Real.cos ((4 * Real.pi / 3) * (3 / 4)) * (4 * Real.pi / 3)))
        (3 / 4) := ((Real.hasDerivAt_sin _).comp (3 / 4) hlin).const_mul (-(2 * Real.pi / 5))
    rw [hd2.deriv, show (4 * Real.pi / 3) * (3 / 4) = Real.pi by ring, Real.cos_pi]
    nlinarith [sq_pos_of_pos Real.pi_pos]

end BottleneckAndCanards

end Papers.arxiv_2211_16652
