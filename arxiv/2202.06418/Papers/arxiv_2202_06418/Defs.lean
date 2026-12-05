module

/- Source paper attribution (adapted work):
   Adapted from: Evangelos F. Magirou, Paraskevas Vassalos, and Nikolaos Barakitis,
   "On a Boundary Updating Method for the Scalar Stefan Problem", arXiv:2202.06418,
   https://arxiv.org/abs/2202.06418. Copyright (c) 2022 Evangelos F. Magirou, Paraskevas
   Vassalos, and Nikolaos Barakitis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.MovingBoundaryHeat.FluxIdentity
public import PaperLib.Analysis.PDE.MovingBoundaryHeat.MaximumPrinciple

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Stefan Problem and Boundary-Updating Operator Definitions (`arXiv:2202.06418v1`)

Domain predicates, fixed-boundary and free-boundary Dirichlet and Neumann problem formulations,
parabolic uniqueness theorems, the integrated boundary-updating operator $\mathcal{R}$, its
divergence-theorem reformulations, fixed-point equivalence with the homogeneous Stefan problem, and
the exact exponential benchmark solution for Magirou, Vassalos, and Barakitis
(`arXiv:2202.06418v1`).

## Main declarations

* **Admissible Stefan boundaries and fixed-boundary heat solutions**:
  `Papers.arxiv_2202_06418.IsStefanBoundary`, `Papers.arxiv_2202_06418.IsFixedBoundaryHeatSol`,
  `Papers.arxiv_2202_06418.HasHeatDivergenceFlux`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryDirichletSol`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryNeumannSol`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryLiteralNeumannSol`.
* **Free-boundary Stefan solutions and fixed-boundary uniqueness**:
  `Papers.arxiv_2202_06418.IsStefanDirichletSol`, `Papers.arxiv_2202_06418.IsStefanNeumannSol`,
  `Papers.arxiv_2202_06418.derivWithin_space_eq_of_eqOn`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryDirichletSol.eqOn`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryDirichletSol.derivWithin_eq`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryNeumannSol.eqOn`,
  `Papers.arxiv_2202_06418.IsFixedBoundaryNeumannSol.derivWithin_eq`.
* **Boundary-updating operator $\mathcal{R}$ and fixed-point correspondence**:
  `Papers.arxiv_2202_06418.boundaryFluxAt`, `Papers.arxiv_2202_06418.stefanUpdateOf`,
  `Papers.arxiv_2202_06418.dirichletUpdateOp`,
  `Papers.arxiv_2202_06418.dirichletUpdateOp_eq_of_sol`,
  `Papers.arxiv_2202_06418.neumannUpdateOp`,
  `Papers.arxiv_2202_06418.neumannUpdateOp_eq_of_sol`,
  `Papers.arxiv_2202_06418.stefanUpdateOf_eq_modRTransform`,
  `Papers.arxiv_2202_06418.stefanUpdateOf_eq_modRTransformNeumann`,
  `Papers.arxiv_2202_06418.isStefanNeumannSol_one_of_fixedPoint`,
  `Papers.arxiv_2202_06418.fixedPoint_of_isStefanNeumannSol_one`,
  `Papers.arxiv_2202_06418.isStefanDirichletSol_one_of_fixedPoint`,
  `Papers.arxiv_2202_06418.fixedPoint_of_isStefanDirichletSol_one`.
* **Exact exponential benchmark solution**:
  `Papers.arxiv_2202_06418.exactStefanU`, `Papers.arxiv_2202_06418.exactStefanS`,
  `Papers.arxiv_2202_06418.isStefanBoundary_exactStefanS`,
  `Papers.arxiv_2202_06418.isStefanDirichletSol_exactStefan`,
  `Papers.arxiv_2202_06418.isStefanNeumannSol_exactStefan`,
  `Papers.arxiv_2202_06418.isFixedBoundaryLiteralNeumannSol_exactStefan`,
  `Papers.arxiv_2202_06418.hasHeatDivergenceFlux_exactStefan`,
  `Papers.arxiv_2202_06418.dirichletUpdateOp_exactStefan`,
  `Papers.arxiv_2202_06418.neumannUpdateOp_exactStefan`.

## Source correspondence

Corresponds to `StefanVer3a.tex` (`arXiv:2202.06418v1`):

* Section 2 (, , –,
  , , ):
  `IsStefanBoundary`, `IsFixedBoundaryHeatSol`, `HasHeatDivergenceFlux`,
  `IsFixedBoundaryDirichletSol`, `IsFixedBoundaryNeumannSol`,
  `IsFixedBoundaryLiteralNeumannSol`, `IsStefanDirichletSol`, `IsStefanNeumannSol`,
  `IsFixedBoundaryDirichletSol.eqOn`, `IsFixedBoundaryNeumannSol.eqOn`.
* Section 2:
  `boundaryFluxAt`, `stefanUpdateOf`, `dirichletUpdateOp`, `neumannUpdateOp`,
  `dirichletUpdateOp_eq_of_sol`, `neumannUpdateOp_eq_of_sol`,
  `stefanUpdateOf_eq_modRTransform`, `stefanUpdateOf_eq_modRTransformNeumann`,
  `isStefanNeumannSol_one_of_fixedPoint`, `fixedPoint_of_isStefanNeumannSol_one`.
* Section 4.2: `exactStefanU`, `exactStefanS`,
  `isStefanBoundary_exactStefanS`, `isStefanDirichletSol_exactStefan`,
  `isStefanNeumannSol_exactStefan`, `isFixedBoundaryLiteralNeumannSol_exactStefan`,
  `hasHeatDivergenceFlux_exactStefan`, `dirichletUpdateOp_exactStefan`,
  `neumannUpdateOp_exactStefan`.

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2202.06418v1` Section 2:

1. **Neumann sign convention at $x = 0$ ( versus
   )**:
   Equation  writes $\frac{\partial U}{\partial x}(0, t) = h(t) \ge 0$,
   whereas physical heating at $x = 0$, the modified Neumann transform
   ($\mathcal{R}(s)(t) = \int_0^t h(z)\, dz - \int_0^{s(t)} U^s(x, t)\, dx$), the proof of
    ($-U_x(0, t) = h(t)$), and benchmark `(ii)` in
   ($T_x(0, t) = -e^t$) use the inward heat-flux convention $-U_x(0, t) = h(t) \ge 0$. Both
   conventions are formalized explicitly (`IsFixedBoundaryNeumannSol` for inward flux
   $-U_x(0, t) = h(t)$ and `IsFixedBoundaryLiteralNeumannSol` for literal $U_x(0, t) = h(t)$).
2. **Interface positivity and parabolic regularity domain in Section 2**:
   Section 2 writes $s \ge 0$ on $[0, T]$ and $U \in C(\overline{Q_{s, T}}) \cup
   C^{2, 1}(\overline{Q_{s, T}})$; `IsStefanBoundary` requires $s(t) > 0$ on $(0, T]$ so the liquid
   interval $(0, s(t))$ is nonempty at positive times, `IsFixedBoundaryHeatSol` requires both
   continuity on $\overline{Q_{s, T}}$ and interior $C^{2, 1}$ regularity on $Q_{s, T}$ together
   with spatial differentiability and continuous $U_x$ on $[0, s(t)]$ for $t \in (0, T]$, and
   `HasHeatDivergenceFlux` records the boundary-flux integrability and continuous extension of
   $U_{xx}$ used when applying the divergence theorem in .
-/

@[expose] public section

namespace Papers.arxiv_2202_06418

open scoped Topology
open MovingBoundaryHeat

/-! ### 1. Admissible Stefan boundaries -/

section Boundary

/-- Admissible moving liquid-solid interface `s` on `[0, T]` for the one-dimensional scalar Stefan
problem: positive horizon `T > 0`, initial interface at the origin `s(0) = 0`, continuity on
`[0, T]`, strict positivity `s(t) > 0` on `(0, T]`, and `C¹` regularity on `(0, T]`. -/
def IsStefanBoundary (T : ℝ) (s : ℝ → ℝ) : Prop :=
  0 < T ∧ s 0 = 0 ∧ ContinuousOn s (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioc 0 T, 0 < s t) ∧ ContDiffOn ℝ 1 s (Set.Ioc 0 T)

theorem isStefanBoundary_def (T : ℝ) (s : ℝ → ℝ) :
    IsStefanBoundary T s =
      (0 < T ∧ s 0 = 0 ∧ ContinuousOn s (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioc 0 T, 0 < s t) ∧ ContDiffOn ℝ 1 s (Set.Ioc 0 T)) := rfl

@[simp, grind =]
theorem isStefanBoundary_iff {T : ℝ} {s : ℝ → ℝ} :
    IsStefanBoundary T s ↔
      0 < T ∧ s 0 = 0 ∧ ContinuousOn s (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioc 0 T, 0 < s t) ∧ ContDiffOn ℝ 1 s (Set.Ioc 0 T) := Iff.rfl

/-- An admissible Stefan boundary has strictly positive time horizon `0 < T`. -/
theorem IsStefanBoundary.pos_T {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) : 0 < T := hs.1

/-- An admissible Stefan boundary starts at the origin `s 0 = 0`. -/
theorem IsStefanBoundary.at_zero {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) : s 0 = 0 :=
  hs.2.1

/-- An admissible Stefan boundary is continuous on `[0, T]`. -/
theorem IsStefanBoundary.continuousOn {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) :
    ContinuousOn s (Set.Icc 0 T) := hs.2.2.1

/-- An admissible Stefan boundary is strictly positive on `(0, T]`. -/
theorem IsStefanBoundary.pos_on_Ioc {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 T) : 0 < s t := hs.2.2.2.1 t ht

/-- An admissible Stefan boundary is nonnegative throughout `[0, T]`. -/
theorem IsStefanBoundary.nonneg_on_Icc {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : 0 ≤ s t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hs.at_zero.ge
  · exact (hs.pos_on_Ioc ⟨ht_pos, ht.2⟩).le

/-- An admissible Stefan boundary is `C¹` on `(0, T]`. -/
theorem IsStefanBoundary.contDiffOn {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) :
    ContDiffOn ℝ 1 s (Set.Ioc 0 T) := hs.2.2.2.2

/-- An admissible Stefan boundary is differentiable at every interior time `t ∈ (0, T)`. -/
theorem IsStefanBoundary.differentiableAt_of_mem_Ioo {T : ℝ} {s : ℝ → ℝ}
    (hs : IsStefanBoundary T s) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) : DifferentiableAt ℝ s t :=
  (hs.contDiffOn.contDiffAt (Ioc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero

/-- At an interior time `t ∈ (0, T)`, an admissible Stefan boundary has unrestricted derivative
equal to `derivWithin s (Set.Ioc 0 T) t`. -/
theorem IsStefanBoundary.hasDerivAt_of_mem_Ioo {T : ℝ} {s : ℝ → ℝ}
    (hs : IsStefanBoundary T s) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt s (derivWithin s (Set.Ioc 0 T) t) t := by
  rw [derivWithin_of_mem_nhds (Ioc_mem_nhds ht.1 ht.2)]
  exact (hs.differentiableAt_of_mem_Ioo ht).hasDerivAt

/-- The within-`(0, T]` derivative of an admissible Stefan boundary is continuous on `(0, T]`. -/
theorem IsStefanBoundary.continuousOn_derivWithin {T : ℝ} {s : ℝ → ℝ} (hs : IsStefanBoundary T s) :
    ContinuousOn (derivWithin s (Set.Ioc 0 T)) (Set.Ioc 0 T) :=
  hs.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) le_rfl

end Boundary

/-! ### 2. Fixed-boundary heat solutions and divergence-flux regularity -/

section FixedBoundary

/-- Classical solution `U` of the one-dimensional heat equation `∂ₜ U = ∂ₓ² U` on the moving
domain `movingHeatOpen s T`, continuous on `movingHeatSlab s T`, vanishing at `(0, 0)` and along
the moving interface `x = s(t)` for `t ∈ [0, T]`, and continuously differentiable in space on
`[0, s(t)]` for every `t ∈ (0, T]`. -/
def IsFixedBoundaryHeatSol (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (movingHeatSlab s T) ∧
    U 0 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 T, U (s t) t = 0) ∧
    (∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
        ContDiffAt ℝ 2 (fun y ↦ U y t) x ∧
        deriv (fun τ ↦ U x τ) t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
    (∀ ⦃t⦄, t ∈ Set.Ioc 0 T →
      DifferentiableOn ℝ (fun y ↦ U y t) (Set.Icc 0 (s t)) ∧
        ContinuousOn (fun x ↦ derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)))

theorem isFixedBoundaryHeatSol_def (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsFixedBoundaryHeatSol T s U =
      (ContinuousOn (Function.uncurry U) (movingHeatSlab s T) ∧
        U 0 0 = 0 ∧
        (∀ t ∈ Set.Icc 0 T, U (s t) t = 0) ∧
        (∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
          DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
            ContDiffAt ℝ 2 (fun y ↦ U y t) x ∧
            deriv (fun τ ↦ U x τ) t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
        (∀ ⦃t⦄, t ∈ Set.Ioc 0 T →
          DifferentiableOn ℝ (fun y ↦ U y t) (Set.Icc 0 (s t)) ∧
            ContinuousOn (fun x ↦ derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) x)
              (Set.Icc 0 (s t)))) := rfl

@[simp, grind =]
theorem isFixedBoundaryHeatSol_iff {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsFixedBoundaryHeatSol T s U ↔
      ContinuousOn (Function.uncurry U) (movingHeatSlab s T) ∧
        U 0 0 = 0 ∧
        (∀ t ∈ Set.Icc 0 T, U (s t) t = 0) ∧
        (∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
          DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
            ContDiffAt ℝ 2 (fun y ↦ U y t) x ∧
            deriv (fun τ ↦ U x τ) t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
        (∀ ⦃t⦄, t ∈ Set.Ioc 0 T →
          DifferentiableOn ℝ (fun y ↦ U y t) (Set.Icc 0 (s t)) ∧
            ContinuousOn (fun x ↦ derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) x)
              (Set.Icc 0 (s t))) := Iff.rfl

/-- Space-time continuity of a fixed-boundary heat solution on `movingHeatSlab s T`. -/
theorem IsFixedBoundaryHeatSol.continuousOn {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) : ContinuousOn (Function.uncurry U) (movingHeatSlab s T) :=
  hU.1

/-- Vanishing at `(0, 0)` of a fixed-boundary heat solution. -/
theorem IsFixedBoundaryHeatSol.at_origin {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) : U 0 0 = 0 := hU.2.1

/-- Vanishing along the moving interface `x = s(t)` for `t ∈ [0, T]`. -/
theorem IsFixedBoundaryHeatSol.at_interface {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : U (s t) t = 0 :=
  hU.2.2.1 t ht

/-- When `s 0 = 0`, a fixed-boundary heat solution vanishes everywhere on
`movingHeatRightBottomBoundary s T`. -/
theorem IsFixedBoundaryHeatSol.at_rightBottomBoundary {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) (hs0 : s 0 = 0) {x t : ℝ}
    (hp : (x, t) ∈ movingHeatRightBottomBoundary s T) : U x t = 0 := by
  rw [mem_movingHeatRightBottomBoundary_iff] at hp
  rcases hp with ⟨ht0, htT, hx0, hxs, ht_eq | hx_eq⟩
  · dsimp only at ht0 htT hx0 hxs ht_eq
    rw [ht_eq] at hxs ⊢
    rw [le_antisymm (hxs.trans hs0.le) hx0]
    exact hU.at_origin
  · dsimp only at ht0 htT hx_eq
    rw [hx_eq]
    exact hU.at_interface ⟨ht0, htT⟩

/-- Interior time differentiability of a fixed-boundary heat solution on `movingHeatOpen s T`. -/
theorem IsFixedBoundaryHeatSol.differentiableAt_time {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {x t : ℝ} (hp : (x, t) ∈ movingHeatOpen s T) :
    DifferentiableAt ℝ (fun τ ↦ U x τ) t := (hU.2.2.2.1 hp).1

/-- Interior `C²` spatial regularity of a fixed-boundary heat solution on `movingHeatOpen s T`. -/
theorem IsFixedBoundaryHeatSol.contDiffAt_space {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {x t : ℝ} (hp : (x, t) ∈ movingHeatOpen s T) :
    ContDiffAt ℝ 2 (fun y ↦ U y t) x := (hU.2.2.2.1 hp).2.1

/-- Pointwise heat equation `∂ₜ U = ∂ₓ² U` on `movingHeatOpen s T`. -/
theorem IsFixedBoundaryHeatSol.heat_eq {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {x t : ℝ} (hp : (x, t) ∈ movingHeatOpen s T) :
    deriv (fun τ ↦ U x τ) t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x := (hU.2.2.2.1 hp).2.2

/-- Interior `HasDerivAt` form of the heat equation `∂ₜ U = ∂ₓ² U` on `movingHeatOpen s T`. -/
theorem IsFixedBoundaryHeatSol.hasDerivAt_time {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {x t : ℝ} (hp : (x, t) ∈ movingHeatOpen s T) :
    HasDerivAt (fun τ ↦ U x τ) (deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) t :=
  hU.heat_eq hp ▸ (hU.differentiableAt_time hp).hasDerivAt

/-- Spatial differentiability of `y ↦ U y t` on `[0, s(t)]` for `t ∈ (0, T]`. -/
theorem IsFixedBoundaryHeatSol.differentiableOn_space {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    DifferentiableOn ℝ (fun y ↦ U y t) (Set.Icc 0 (s t)) := (hU.2.2.2.2 ht).1

/-- Continuity of the spatial derivative `x ↦ derivWithin (U · t) [0, s(t)] x` on `[0, s(t)]`
for `t ∈ (0, T]`. -/
theorem IsFixedBoundaryHeatSol.continuousOn_derivWithin_space {T : ℝ} {s : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    ContinuousOn (fun x ↦ derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)) :=
  (hU.2.2.2.2 ht).2

/-- For `t ∈ (0, T]` with `0 < s(t)` (so `UniqueDiffOn ℝ (Set.Icc 0 (s t))` holds), `y ↦ U y t`
has spatial derivative `derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0` within `[0, s(t)]` at
`x = 0`. -/
theorem IsFixedBoundaryHeatSol.hasDerivWithinAt_zero_of_mem_Ioc {T : ℝ} {s : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hst : 0 < s t) :
    HasDerivWithinAt (fun y ↦ U y t)
      (derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0) (Set.Icc 0 (s t)) 0 := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 (s t) := ⟨le_rfl, hst.le⟩
  have hd := (hU.differentiableOn_space ht 0 hx).hasDerivWithinAt
  rwa [hd.derivWithin (uniqueDiffOn_Icc hst 0 hx)]

/-- For `t ∈ (0, T]` with `0 < s(t)` (so `UniqueDiffOn ℝ (Set.Icc 0 (s t))` holds), `y ↦ U y t`
has spatial derivative `derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)` within `[0, s(t)]`
at `x = s(t)`. -/
theorem IsFixedBoundaryHeatSol.hasDerivWithinAt_right_of_mem_Ioc {T : ℝ} {s : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (hU : IsFixedBoundaryHeatSol T s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hst : 0 < s t) :
    HasDerivWithinAt (fun y ↦ U y t)
      (derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)) (Set.Icc 0 (s t)) (s t) := by
  have hx : s t ∈ Set.Icc 0 (s t) := ⟨hst.le, le_rfl⟩
  have hd := (hU.differentiableOn_space ht (s t) hx).hasDerivWithinAt
  rwa [hd.derivWithin (uniqueDiffOn_Icc hst (s t) hx)]

/-- Divergence-flux regularity on `movingHeatSlab s T`: `∂ₓ² U` extends continuously to
`movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)` and both boundary spatial derivatives are
interval-integrable on `[0, t]` for every `t ∈ [0, T]`. -/
def HasHeatDivergenceFlux (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∃ uxx : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry uxx)
      (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)) ∧
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      uxx x t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
  (∀ t ∈ Set.Icc 0 T,
    IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z))
      MeasureTheory.volume 0 t ∧
    IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0)
      MeasureTheory.volume 0 t)

theorem hasHeatDivergenceFlux_def (T : ℝ) (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    HasHeatDivergenceFlux T s U =
      ((∃ uxx : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry uxx)
          (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)) ∧
        ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
          uxx x t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
      (∀ t ∈ Set.Icc 0 T,
        IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z))
          MeasureTheory.volume 0 t ∧
        IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0)
          MeasureTheory.volume 0 t)) := rfl

@[simp, grind =]
theorem hasHeatDivergenceFlux_iff {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    HasHeatDivergenceFlux T s U ↔
      (∃ uxx : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry uxx)
          (movingHeatSlab s T ∩ (Set.univ ×ˢ Set.Ioc 0 T)) ∧
        ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
          uxx x t = deriv (fun y ↦ deriv (fun z ↦ U z t) y) x) ∧
      (∀ t ∈ Set.Icc 0 T,
        IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z))
          MeasureTheory.volume 0 t ∧
        IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0)
          MeasureTheory.volume 0 t) := Iff.rfl

/-- Right-boundary spatial derivative interval-integrability extracted from
`HasHeatDivergenceFlux`. -/
theorem HasHeatDivergenceFlux.intervalIntegrable_right {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hf : HasHeatDivergenceFlux T s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z))
      MeasureTheory.volume 0 t := (hf.2 t ht).1

/-- Left-boundary spatial derivative interval-integrability extracted from
`HasHeatDivergenceFlux`. -/
theorem HasHeatDivergenceFlux.intervalIntegrable_left {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hf : HasHeatDivergenceFlux T s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun z ↦ derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0)
      MeasureTheory.volume 0 t := (hf.2 t ht).2

/-- Solution `U` of the Fixed Boundary Dirichlet problem on `movingHeatSlab s T` with prescribed
temperature `U(0, t) = g(t)` on `[0, T]`. -/
def IsFixedBoundaryDirichletSol (T : ℝ) (s g : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  IsFixedBoundaryHeatSol T s U ∧ ∀ t ∈ Set.Icc 0 T, U 0 t = g t

theorem isFixedBoundaryDirichletSol_def (T : ℝ) (s g : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsFixedBoundaryDirichletSol T s g U =
      (IsFixedBoundaryHeatSol T s U ∧ ∀ t ∈ Set.Icc 0 T, U 0 t = g t) := rfl

@[simp, grind =]
theorem isFixedBoundaryDirichletSol_iff {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsFixedBoundaryDirichletSol T s g U ↔
      IsFixedBoundaryHeatSol T s U ∧ ∀ t ∈ Set.Icc 0 T, U 0 t = g t := Iff.rfl

/-- Underlying fixed-boundary heat solution of a Fixed Boundary Dirichlet solution. -/
theorem IsFixedBoundaryDirichletSol.heatSol {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryDirichletSol T s g U) : IsFixedBoundaryHeatSol T s U := hU.1

/-- Dirichlet boundary condition `U 0 t = g t` for `t ∈ [0, T]`. -/
theorem IsFixedBoundaryDirichletSol.at_left {T : ℝ} {s g : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryDirichletSol T s g U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : U 0 t = g t :=
  hU.2 t ht

/-- Solution `U` of the Fixed Boundary Neumann problem on `movingHeatSlab s T` under the inward
heat-flux convention `-U_x(0, t) = h(t)` for `t ∈ (0, T]`. -/
def IsFixedBoundaryNeumannSol (T : ℝ) (s h : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  IsFixedBoundaryHeatSol T s U ∧
    ∀ t ∈ Set.Ioc 0 T, -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t

theorem isFixedBoundaryNeumannSol_def (T : ℝ) (s h : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsFixedBoundaryNeumannSol T s h U =
      (IsFixedBoundaryHeatSol T s U ∧
        ∀ t ∈ Set.Ioc 0 T, -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t) := rfl

@[simp, grind =]
theorem isFixedBoundaryNeumannSol_iff {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsFixedBoundaryNeumannSol T s h U ↔
      IsFixedBoundaryHeatSol T s U ∧
        ∀ t ∈ Set.Ioc 0 T, -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t := Iff.rfl

/-- Underlying fixed-boundary heat solution of a Fixed Boundary Neumann solution. -/
theorem IsFixedBoundaryNeumannSol.heatSol {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryNeumannSol T s h U) : IsFixedBoundaryHeatSol T s U := hU.1

/-- Inward flux identity `-U_x(0, t) = h t` for `t ∈ (0, T]`. -/
theorem IsFixedBoundaryNeumannSol.flux_at_left {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryNeumannSol T s h U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t := hU.2 t ht

/-- Right spatial derivative `U_x(0, t) = -h t` for `t ∈ (0, T]`. -/
theorem IsFixedBoundaryNeumannSol.derivWithin_zero {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryNeumannSol T s h U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = -h t := by linarith [hU.flux_at_left ht]

/-- `HasDerivWithinAt` at `x = 0` with value `-h t` for a Fixed Boundary Neumann solution when
`0 < s(t)`. -/
theorem IsFixedBoundaryNeumannSol.hasDerivWithinAt_zero {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsFixedBoundaryNeumannSol T s h U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (hst : 0 < s t) :
    HasDerivWithinAt (fun y ↦ U y t) (-h t) (Set.Icc 0 (s t)) 0 :=
  hU.derivWithin_zero ht ▸ hU.heatSol.hasDerivWithinAt_zero_of_mem_Ioc ht hst

/-- Solution `U` of the Fixed Boundary Neumann problem under the literal positive-sign equation
`U_x(0, t) = h(t)` for `t ∈ (0, T]`. -/
def IsFixedBoundaryLiteralNeumannSol (T : ℝ) (s h : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  IsFixedBoundaryHeatSol T s U ∧
    ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t

theorem isFixedBoundaryLiteralNeumannSol_def (T : ℝ) (s h : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsFixedBoundaryLiteralNeumannSol T s h U =
      (IsFixedBoundaryHeatSol T s U ∧
        ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t) := rfl

@[simp, grind =]
theorem isFixedBoundaryLiteralNeumannSol_iff {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsFixedBoundaryLiteralNeumannSol T s h U ↔
      IsFixedBoundaryHeatSol T s U ∧
        ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) 0 = h t := Iff.rfl

/-- Equivalence between the literal Neumann condition `U_x(0, t) = h(t)` and the inward-flux
Neumann condition `-U_x(0, t) = -h(t)`. -/
theorem isFixedBoundaryLiteralNeumannSol_iff_neumannNeg {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsFixedBoundaryLiteralNeumannSol T s h U ↔ IsFixedBoundaryNeumannSol T s (fun t ↦ -h t) U := by
  simp only [isFixedBoundaryLiteralNeumannSol_iff, isFixedBoundaryNeumannSol_iff, neg_inj]

end FixedBoundary

/-! ### 3. Free-boundary Stefan solutions and parabolic uniqueness -/

section StefanAndUniqueness

/-- Solution `(s, U)` of the one-dimensional Dirichlet Stefan problem on `[0, T]` with spatially
varying latent-heat-to-diffusivity ratio `β` and boundary temperature `g` at `x = 0`. -/
def IsStefanDirichletSol (T : ℝ) (β g s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  IsStefanBoundary T s ∧
    IsFixedBoundaryDirichletSol T s g U ∧
    ∀ t ∈ Set.Ioc 0 T,
      β (s t) * derivWithin s (Set.Ioc 0 T) t =
        -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)

theorem isStefanDirichletSol_def (T : ℝ) (β g s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsStefanDirichletSol T β g s U =
      (IsStefanBoundary T s ∧
        IsFixedBoundaryDirichletSol T s g U ∧
        ∀ t ∈ Set.Ioc 0 T,
          β (s t) * derivWithin s (Set.Ioc 0 T) t =
            -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)) := rfl

@[simp, grind =]
theorem isStefanDirichletSol_iff {T : ℝ} {β g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsStefanDirichletSol T β g s U ↔
      IsStefanBoundary T s ∧
        IsFixedBoundaryDirichletSol T s g U ∧
        ∀ t ∈ Set.Ioc 0 T,
          β (s t) * derivWithin s (Set.Ioc 0 T) t =
            -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t) := Iff.rfl

/-- Underlying Stefan boundary of a Dirichlet Stefan solution. -/
theorem IsStefanDirichletSol.boundary {T : ℝ} {β g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanDirichletSol T β g s U) : IsStefanBoundary T s := hsol.1

/-- Underlying Fixed Boundary Dirichlet solution of a Dirichlet Stefan solution. -/
theorem IsStefanDirichletSol.fixedSol {T : ℝ} {β g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanDirichletSol T β g s U) : IsFixedBoundaryDirichletSol T s g U := hsol.2.1

/-- Interface Stefan condition `β(s(t)) s'(t) = -U_x(s(t), t)` for `t ∈ (0, T]`. -/
theorem IsStefanDirichletSol.stefan_cond {T : ℝ} {β g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanDirichletSol T β g s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    β (s t) * derivWithin s (Set.Ioc 0 T) t =
      -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t) := hsol.2.2 t ht

/-- Solution `(s, U)` of the one-dimensional Neumann Stefan problem on `[0, T]` with spatially
varying latent-heat-to-diffusivity ratio `β` and inward heat flux `h` at `x = 0`. -/
def IsStefanNeumannSol (T : ℝ) (β h s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  IsStefanBoundary T s ∧
    IsFixedBoundaryNeumannSol T s h U ∧
    ∀ t ∈ Set.Ioc 0 T,
      β (s t) * derivWithin s (Set.Ioc 0 T) t =
        -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)

theorem isStefanNeumannSol_def (T : ℝ) (β h s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsStefanNeumannSol T β h s U =
      (IsStefanBoundary T s ∧
        IsFixedBoundaryNeumannSol T s h U ∧
        ∀ t ∈ Set.Ioc 0 T,
          β (s t) * derivWithin s (Set.Ioc 0 T) t =
            -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t)) := rfl

@[simp, grind =]
theorem isStefanNeumannSol_iff {T : ℝ} {β h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsStefanNeumannSol T β h s U ↔
      IsStefanBoundary T s ∧
        IsFixedBoundaryNeumannSol T s h U ∧
        ∀ t ∈ Set.Ioc 0 T,
          β (s t) * derivWithin s (Set.Ioc 0 T) t =
            -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t) := Iff.rfl

/-- Underlying Stefan boundary of a Neumann Stefan solution. -/
theorem IsStefanNeumannSol.boundary {T : ℝ} {β h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanNeumannSol T β h s U) : IsStefanBoundary T s := hsol.1

/-- Underlying Fixed Boundary Neumann solution of a Neumann Stefan solution. -/
theorem IsStefanNeumannSol.fixedSol {T : ℝ} {β h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanNeumannSol T β h s U) : IsFixedBoundaryNeumannSol T s h U := hsol.2.1

/-- Interface Stefan condition `β(s(t)) s'(t) = -U_x(s(t), t)` for `t ∈ (0, T]`. -/
theorem IsStefanNeumannSol.stefan_cond {T : ℝ} {β h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanNeumannSol T β h s U) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    β (s t) * derivWithin s (Set.Ioc 0 T) t =
      -derivWithin (fun y ↦ U y t) (Set.Icc 0 (s t)) (s t) := hsol.2.2 t ht

/-- Pointwise agreement of `U₁` and `U₂` on `movingHeatSlab s T` implies agreement of their
spatial `derivWithin` on `[0, s(t)]` for every `t ∈ [0, T]` and `x ∈ [0, s(t)]`. -/
theorem derivWithin_space_eq_of_eqOn {T : ℝ} {s : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (heq : Set.EqOn (Function.uncurry U₁) (Function.uncurry U₂) (movingHeatSlab s T))
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 (s t)) :
    derivWithin (fun y ↦ U₁ y t) (Set.Icc 0 (s t)) x =
      derivWithin (fun y ↦ U₂ y t) (Set.Icc 0 (s t)) x := by
  have heq_slice : Set.EqOn (fun y ↦ U₁ y t) (fun y ↦ U₂ y t) (Set.Icc 0 (s t)) :=
    fun y hy ↦ @heq (y, t) (mem_movingHeatSlab_iff.mpr ⟨ht.1, ht.2, hy.1, hy.2⟩)
  exact (heq_slice.eventuallyEq_of_mem self_mem_nhdsWithin).derivWithin_eq (heq_slice hx)

/-- Uniqueness for the Fixed Boundary Dirichlet problem on `movingHeatSlab s T` when `s` is an
admissible Stefan boundary. -/
theorem IsFixedBoundaryDirichletSol.eqOn {T : ℝ} {s g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsFixedBoundaryDirichletSol T s g U₁) (h₂ : IsFixedBoundaryDirichletSol T s g U₂)
    (hs : IsStefanBoundary T s) :
    Set.EqOn (Function.uncurry U₁) (Function.uncurry U₂) (movingHeatSlab s T) := by
  refine eqOn_of_movingHeat_dirichlet hs.continuousOn h₁.heatSol.continuousOn
    h₂.heatSol.continuousOn
    (fun _ _ hp ↦ h₁.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ h₂.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ h₁.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ h₂.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ by rw [h₁.heatSol.heat_eq hp, h₂.heatSol.heat_eq hp, sub_self, sub_self]) ?_
  rintro ⟨x, t⟩ hp
  rw [mem_movingHeatBoundary_iff] at hp
  rcases hp with ⟨ht0, htT, hx0, hxs, ht_eq | hx_eq | hxs_eq⟩
  · dsimp only [Function.uncurry] at ht0 htT hx0 hxs ht_eq ⊢
    rw [ht_eq] at hxs ⊢
    rw [le_antisymm (hxs.trans hs.at_zero.le) hx0, h₁.heatSol.at_origin, h₂.heatSol.at_origin]
  · dsimp only [Function.uncurry] at ht0 htT hx_eq ⊢
    rw [hx_eq, h₁.at_left ⟨ht0, htT⟩, h₂.at_left ⟨ht0, htT⟩]
  · dsimp only [Function.uncurry] at ht0 htT hxs_eq ⊢
    rw [hxs_eq, h₁.heatSol.at_interface ⟨ht0, htT⟩, h₂.heatSol.at_interface ⟨ht0, htT⟩]

/-- Equality of spatial derivatives within `[0, s(t)]` for two Fixed Boundary Dirichlet solutions
at `t ∈ (0, T]` and `x ∈ [0, s(t)]`. -/
theorem IsFixedBoundaryDirichletSol.derivWithin_eq {T : ℝ} {s g : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsFixedBoundaryDirichletSol T s g U₁) (h₂ : IsFixedBoundaryDirichletSol T s g U₂)
    (hs : IsStefanBoundary T s) {t x : ℝ} (ht : t ∈ Set.Ioc 0 T) (hx : x ∈ Set.Icc 0 (s t)) :
    derivWithin (fun y ↦ U₁ y t) (Set.Icc 0 (s t)) x =
      derivWithin (fun y ↦ U₂ y t) (Set.Icc 0 (s t)) x :=
  derivWithin_space_eq_of_eqOn (h₁.eqOn h₂ hs) ⟨ht.1.le, ht.2⟩ hx

/-- Uniqueness for the Fixed Boundary Neumann problem on `movingHeatSlab s T` when `s` is an
admissible Stefan boundary. -/
theorem IsFixedBoundaryNeumannSol.eqOn {T : ℝ} {s h : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsFixedBoundaryNeumannSol T s h U₁) (h₂ : IsFixedBoundaryNeumannSol T s h U₂)
    (hs : IsStefanBoundary T s) :
    Set.EqOn (Function.uncurry U₁) (Function.uncurry U₂) (movingHeatSlab s T) := by
  refine eqOn_of_movingHeat_neumann hs.continuousOn h₁.heatSol.continuousOn
    h₂.heatSol.continuousOn
    (fun _ _ hp ↦ h₁.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ h₂.heatSol.differentiableAt_time hp)
    (fun _ _ hp ↦ h₁.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ h₂.heatSol.contDiffAt_space hp)
    (fun _ _ hp ↦ by rw [h₁.heatSol.heat_eq hp, h₂.heatSol.heat_eq hp, sub_self, sub_self])
    (fun t ht hst ↦ ⟨-h t, h₁.hasDerivWithinAt_zero ⟨ht.1, ht.2.le⟩ hst,
      h₂.hasDerivWithinAt_zero ⟨ht.1, ht.2.le⟩ hst⟩) ?_
  rintro ⟨x, t⟩ hp
  dsimp only [Function.uncurry]
  rw [h₁.heatSol.at_rightBottomBoundary hs.at_zero hp,
    h₂.heatSol.at_rightBottomBoundary hs.at_zero hp]

/-- Equality of spatial derivatives within `[0, s(t)]` for two Fixed Boundary Neumann solutions
at `t ∈ (0, T]` and `x ∈ [0, s(t)]`. -/
theorem IsFixedBoundaryNeumannSol.derivWithin_eq {T : ℝ} {s h : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (h₁ : IsFixedBoundaryNeumannSol T s h U₁) (h₂ : IsFixedBoundaryNeumannSol T s h U₂)
    (hs : IsStefanBoundary T s) {t x : ℝ} (ht : t ∈ Set.Ioc 0 T) (hx : x ∈ Set.Icc 0 (s t)) :
    derivWithin (fun y ↦ U₁ y t) (Set.Icc 0 (s t)) x =
      derivWithin (fun y ↦ U₂ y t) (Set.Icc 0 (s t)) x :=
  derivWithin_space_eq_of_eqOn (h₁.eqOn h₂ hs) ⟨ht.1.le, ht.2⟩ hx

end StefanAndUniqueness

/-! ### 4. Boundary-updating operator `R`, divergence identities, and fixed points -/

section BoundaryUpdate

/-- Outward heat flux `-U_x(s(z), z)` across the moving interface `x = s(z)` at time `z`. -/
noncomputable def boundaryFluxAt (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  -derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z)

theorem boundaryFluxAt_def (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (z : ℝ) :
    boundaryFluxAt s U z = -derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z) := rfl

/-- Integrated boundary-updating operator `t ↦ ∫ z in 0..t, -U_x(s(z), z)` associated with a
candidate interface `s` and temperature profile `U`. -/
noncomputable def stefanUpdateOf (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, boundaryFluxAt s U z

theorem stefanUpdateOf_def (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanUpdateOf s U t = ∫ z in (0 : ℝ)..t, boundaryFluxAt s U z := rfl

@[simp, grind =]
theorem stefanUpdateOf_zero (s : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : stefanUpdateOf s U 0 = 0 :=
  intervalIntegral.integral_same

/-- Pointwise agreement of `U₁` and `U₂` on `movingHeatSlab s T` implies agreement of
`stefanUpdateOf s U₁ t` and `stefanUpdateOf s U₂ t` for every `t ∈ [0, T]`. -/
theorem stefanUpdateOf_eq_of_eqOn {T : ℝ} {s : ℝ → ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s)
    (heq : Set.EqOn (Function.uncurry U₁) (Function.uncurry U₂) (movingHeatSlab s T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stefanUpdateOf s U₁ t = stefanUpdateOf s U₂ t := by
  rw [stefanUpdateOf_def, stefanUpdateOf_def]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
  rw [Set.uIoc_of_le ht.1] at hz
  have hz_Ioc : z ∈ Set.Ioc 0 T := ⟨hz.1, hz.2.trans ht.2⟩
  have hsz : s z ∈ Set.Icc 0 (s z) := ⟨(hs.pos_on_Ioc hz_Ioc).le, le_rfl⟩
  rw [boundaryFluxAt_def, boundaryFluxAt_def,
    derivWithin_space_eq_of_eqOn heq ⟨hz.1.le, hz_Ioc.2⟩ hsz]

/-- Boundary-updating operator `R` for the Fixed Boundary Dirichlet problem on `[0, T]`, sending a
candidate interface `s` to `stefanUpdateOf s U` for the unique Dirichlet solution `U` when one
exists, and to `0` otherwise. -/
noncomputable def dirichletUpdateOp (T : ℝ) (g s : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if hex : ∃ U, IsFixedBoundaryDirichletSol T s g U then
    stefanUpdateOf s (Classical.choose hex) t else 0

theorem dirichletUpdateOp_def (T : ℝ) (g s : ℝ → ℝ) (t : ℝ) :
    dirichletUpdateOp T g s t =
      @dite ℝ (∃ U, IsFixedBoundaryDirichletSol T s g U) (Classical.propDecidable _)
        (fun hex ↦ stefanUpdateOf s (Classical.choose hex) t) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem dirichletUpdateOp_zero (T : ℝ) (g s : ℝ → ℝ) : dirichletUpdateOp T g s 0 = 0 := by
  classical
  rw [dirichletUpdateOp_def]
  split_ifs <;> simp

/-- Well-definedness of `dirichletUpdateOp`: for any Stefan boundary `s` and any Fixed Boundary
Dirichlet solution `U`, `dirichletUpdateOp T g s t = stefanUpdateOf s U t` on `[0, T]`. -/
theorem dirichletUpdateOp_eq_of_sol {T : ℝ} {g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryDirichletSol T s g U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : dirichletUpdateOp T g s t = stefanUpdateOf s U t := by
  classical
  rw [dirichletUpdateOp_def]
  split_ifs with hex
  · exact stefanUpdateOf_eq_of_eqOn hs ((Classical.choose_spec hex).eqOn hU hs) ht
  · exact False.elim (hex ⟨U, hU⟩)

/-- Boundary-updating operator `R` for the Fixed Boundary Neumann problem on `[0, T]`, sending a
candidate interface `s` to `stefanUpdateOf s U` for the unique Neumann solution `U` when one
exists, and to `0` otherwise. -/
noncomputable def neumannUpdateOp (T : ℝ) (h s : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if hex : ∃ U, IsFixedBoundaryNeumannSol T s h U then
    stefanUpdateOf s (Classical.choose hex) t else 0

theorem neumannUpdateOp_def (T : ℝ) (h s : ℝ → ℝ) (t : ℝ) :
    neumannUpdateOp T h s t =
      @dite ℝ (∃ U, IsFixedBoundaryNeumannSol T s h U) (Classical.propDecidable _)
        (fun hex ↦ stefanUpdateOf s (Classical.choose hex) t) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem neumannUpdateOp_zero (T : ℝ) (h s : ℝ → ℝ) : neumannUpdateOp T h s 0 = 0 := by
  classical
  rw [neumannUpdateOp_def]
  split_ifs <;> simp

/-- Well-definedness of `neumannUpdateOp`: for any Stefan boundary `s` and any Fixed Boundary
Neumann solution `U`, `neumannUpdateOp T h s t = stefanUpdateOf s U t` on `[0, T]`. -/
theorem neumannUpdateOp_eq_of_sol {T : ℝ} {h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : neumannUpdateOp T h s t = stefanUpdateOf s U t := by
  classical
  rw [neumannUpdateOp_def]
  split_ifs with hex
  · exact stefanUpdateOf_eq_of_eqOn hs ((Classical.choose_spec hex).eqOn hU hs) ht
  · exact False.elim (hex ⟨U, hU⟩)

/-- Divergence-theorem reformulation of `stefanUpdateOf`: for an admissible Stefan boundary `s`
and a fixed-boundary heat solution `U` satisfying `HasHeatDivergenceFlux T s U`,
`stefanUpdateOf s U t` equals `-∫₀ᵗ U_x(0, z) dz - ∫₀^{s(t)} U(x, t) dx` for all `t ∈ [0, T]`. -/
theorem stefanUpdateOf_eq_modRTransform {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryHeatSol T s U)
    (hflux : HasHeatDivergenceFlux T s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stefanUpdateOf s U t =
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0) -
        ∫ x in (0 : ℝ)..(s t), U x t := by
  obtain ⟨⟨uxx, huxx_cont, huxx_eq⟩, hint⟩ := hflux
  rw [stefanUpdateOf_def]
  have hneg :
      (∫ z in (0 : ℝ)..t, boundaryFluxAt s U z) =
        -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z)) := by
    simp only [boundaryFluxAt_def, intervalIntegral.integral_neg]
  rw [hneg]
  exact integral_neg_deriv_rightBoundary_eq_of_heat_extension hs.pos_T hs.continuousOn hs.at_zero
    (fun τ hτ ↦ hs.pos_on_Ioc hτ) (fun τ hτ ↦ hs.differentiableAt_of_mem_Ioo hτ)
    hU.continuousOn (fun τ hτ ↦ hU.at_interface hτ) huxx_cont huxx_eq
    (fun _ _ hp ↦ hU.hasDerivAt_time hp)
    (fun _ hτ ↦ hU.continuousOn_derivWithin_space ⟨hτ.1, hτ.2.le⟩)
    (fun _ _ hp ↦ hU.contDiffAt_space hp) ht (hint t ht).1 (hint t ht).2

/-- Neumann specialization of the divergence-theorem transform: for a Fixed Boundary Neumann
solution `U` with inward flux `h` satisfying `HasHeatDivergenceFlux T s U`,
`stefanUpdateOf s U t = (∫₀ᵗ h(z) dz) - ∫₀^{s(t)} U(x, t) dx` for all `t ∈ [0, T]`. -/
theorem stefanUpdateOf_eq_modRTransformNeumann {T : ℝ} {s h : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hflux : HasHeatDivergenceFlux T s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    stefanUpdateOf s U t =
      (∫ z in (0 : ℝ)..t, h z) - ∫ x in (0 : ℝ)..(s t), U x t := by
  rw [stefanUpdateOf_eq_modRTransform hs hU.heatSol hflux ht]
  have hleft :
      -(∫ z in (0 : ℝ)..t, derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) 0) =
        ∫ z in (0 : ℝ)..t, h z := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
    rw [Set.uIoc_of_le ht.1] at hz
    exact hU.flux_at_left ⟨hz.1, hz.2.trans ht.2⟩
  rw [hleft]

private lemma derivWithin_Ioc_eq_of_integral_eq {T : ℝ} {s f : ℝ → ℝ}
    (hs_pos : ∀ t ∈ Set.Ioc 0 T, 0 < s t)
    (hf_cont : ContinuousOn f (Set.Ioc 0 T))
    (hfp : ∀ t ∈ Set.Icc 0 T, (∫ z in (0 : ℝ)..t, f z) = s t) :
    ∀ t ∈ Set.Ioc 0 T, derivWithin s (Set.Ioc 0 T) t = f t := by
  have hint : ∀ t ∈ Set.Ioc 0 T, IntervalIntegrable f MeasureTheory.volume 0 t := by
    intro t ht
    by_contra hni
    have h0 : ∫ z in (0 : ℝ)..t, f z = 0 := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le] at hni
      exact MeasureTheory.integral_undef hni
    have hpos := hs_pos t ht
    rw [← hfp t ⟨ht.1.le, ht.2⟩, h0] at hpos
    exact lt_irrefl 0 hpos
  intro t ht
  let a : ℝ := t / 2
  have ha_pos : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have haT : a ≤ T := hat.le.trans ht.2
  have hsub : Set.Icc a T ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨ha_pos.trans_le hr.1, hr.2⟩
  have hf_Icc : ContinuousOn f (Set.Icc a T) := hf_cont.mono hsub
  let g : ℝ → ℝ := fun x ↦ f (max a (min T x))
  have hg_cont : Continuous g :=
    hf_Icc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le haT (min_le_left _ _)⟩
  have hftc : HasDerivAt (fun r ↦ ∫ z in a..r, g z) (g t) t :=
    (hg_cont.integral_hasStrictDerivAt a t).hasDerivAt
  have hgt : g t = f t := by
    simp only [g, min_eq_right ht.2, max_eq_right hat.le]
  have hs_split : ∀ r ∈ Set.Icc a T, s r = s a + ∫ z in a..r, g z := by
    intro r hr
    have hr_Icc : r ∈ Set.Icc 0 T := ⟨(ha_pos.trans_le hr.1).le, hr.2⟩
    have ha_Icc : a ∈ Set.Icc 0 T := ⟨ha_pos.le, haT⟩
    have hint_ar : IntervalIntegrable f MeasureTheory.volume a r :=
      (hf_Icc.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hfg : ∫ z in a..r, f z = ∫ z in a..r, g z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hz
      simp only [g, min_eq_right (hz.2.trans hr.2), max_eq_right hz.1]
    rw [← hfp r hr_Icc, ← hfp a ha_Icc,
      ← intervalIntegral.integral_add_adjacent_intervals (hint a ⟨ha_pos, haT⟩) hint_ar, hfg]
  have hmem : Set.Icc a T ∈ 𝓝[Set.Ioc 0 T] t := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin] with r hr1 hr2
    exact ⟨hr1.le, hr2.2⟩
  have hadd : HasDerivWithinAt (fun r ↦ s a + ∫ z in a..r, g z) (f t) (Set.Icc a T) t := by
    rw [← hgt]
    simpa using hftc.hasDerivWithinAt.const_add (s a)
  have hs_dw : HasDerivWithinAt s (f t) (Set.Ioc 0 T) t :=
    (hadd.congr hs_split (hs_split t ⟨hat.le, ht.2⟩)).mono_of_mem_nhdsWithin hmem
  exact hs_dw.derivWithin (uniqueDiffOn_Ioc 0 T t ht)

private lemma stefanUpdateOf_eq_self_of_stefan_cond {T : ℝ} {s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s)
    (hstef : ∀ z ∈ Set.Ioc 0 T,
      (1 : ℝ) * derivWithin s (Set.Ioc 0 T) z =
        -derivWithin (fun y ↦ U y z) (Set.Icc 0 (s z)) (s z))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint : IntervalIntegrable (boundaryFluxAt s U) MeasureTheory.volume 0 t) :
    stefanUpdateOf s U t = s t := by
  have hs_cont : ContinuousOn s (Set.Icc 0 t) :=
    hs.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
  have hs_deriv : ∀ z ∈ Set.Ioo 0 t, HasDerivAt s (boundaryFluxAt s U z) z := by
    intro z hz
    have hz_oo : z ∈ Set.Ioo 0 T := ⟨hz.1, hz.2.trans_le ht.2⟩
    have hz_eq := hstef z ⟨hz_oo.1, hz_oo.2.le⟩
    rw [one_mul, ← boundaryFluxAt_def] at hz_eq
    exact hz_eq ▸ hs.hasDerivAt_of_mem_Ioo hz_oo
  rw [stefanUpdateOf_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hs_cont hs_deriv hint,
    hs.at_zero, sub_zero]

/-- Fixed-point sufficiency for the Neumann Stefan problem with unit latent heat `β ≡ 1`: if `s`
is an admissible Stefan boundary, `U` solves the Fixed Boundary Neumann problem on `s`,
`boundaryFluxAt s U` is continuous on `(0, T]`, and `stefanUpdateOf s U` fixes `s` on `[0, T]`,
then `(s, U)` solves the Neumann Stefan problem with `β ≡ 1`. -/
theorem isStefanNeumannSol_one_of_fixedPoint {T : ℝ} {h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryNeumannSol T s h U)
    (hcont : ContinuousOn (boundaryFluxAt s U) (Set.Ioc 0 T))
    (hfp : ∀ t ∈ Set.Icc 0 T, stefanUpdateOf s U t = s t) :
    IsStefanNeumannSol T (fun _ ↦ 1) h s U :=
  ⟨hs, hU, fun t ht ↦ by
    rw [one_mul]
    exact derivWithin_Ioc_eq_of_integral_eq (fun τ hτ ↦ hs.pos_on_Ioc hτ) hcont hfp t ht⟩

/-- Fixed-point necessity for the Neumann Stefan problem with unit latent heat `β ≡ 1`: if `(s, U)`
solves the Neumann Stefan problem with `β ≡ 1` and `boundaryFluxAt s U` is interval-integrable on
`[0, t]`, then `stefanUpdateOf s U t = s t`. -/
theorem fixedPoint_of_isStefanNeumannSol_one {T : ℝ} {h s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanNeumannSol T (fun _ ↦ 1) h s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint : IntervalIntegrable (boundaryFluxAt s U) MeasureTheory.volume 0 t) :
    stefanUpdateOf s U t = s t :=
  stefanUpdateOf_eq_self_of_stefan_cond hsol.boundary (fun _ hz ↦ hsol.stefan_cond hz) ht hint

/-- Fixed-point sufficiency for the Dirichlet Stefan problem with unit latent heat `β ≡ 1`. -/
theorem isStefanDirichletSol_one_of_fixedPoint {T : ℝ} {g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hs : IsStefanBoundary T s) (hU : IsFixedBoundaryDirichletSol T s g U)
    (hcont : ContinuousOn (boundaryFluxAt s U) (Set.Ioc 0 T))
    (hfp : ∀ t ∈ Set.Icc 0 T, stefanUpdateOf s U t = s t) :
    IsStefanDirichletSol T (fun _ ↦ 1) g s U :=
  ⟨hs, hU, fun t ht ↦ by
    rw [one_mul]
    exact derivWithin_Ioc_eq_of_integral_eq (fun τ hτ ↦ hs.pos_on_Ioc hτ) hcont hfp t ht⟩

/-- Fixed-point necessity for the Dirichlet Stefan problem with unit latent heat `β ≡ 1`. -/
theorem fixedPoint_of_isStefanDirichletSol_one {T : ℝ} {g s : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hsol : IsStefanDirichletSol T (fun _ ↦ 1) g s U) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hint : IntervalIntegrable (boundaryFluxAt s U) MeasureTheory.volume 0 t) :
    stefanUpdateOf s U t = s t :=
  stefanUpdateOf_eq_self_of_stefan_cond hsol.boundary (fun _ hz ↦ hsol.stefan_cond hz) ht hint

end BoundaryUpdate

/-! ### 5. Exact exponential Stefan benchmark solution -/

section ExactBenchmark

/-- Exact benchmark temperature profile `U(x, t) = exp (t - x) - 1` for the scalar Stefan problem
with unit latent heat. -/
noncomputable def exactStefanU (x t : ℝ) : ℝ :=
  Real.exp (t - x) - 1

theorem exactStefanU_def (x t : ℝ) : exactStefanU x t = Real.exp (t - x) - 1 := rfl

@[simp, grind =]
theorem exactStefanU_apply (x t : ℝ) : exactStefanU x t = Real.exp (t - x) - 1 := rfl

/-- Exact benchmark linear moving interface `s(t) = t` for the scalar Stefan problem with unit
latent heat. -/
def exactStefanS (t : ℝ) : ℝ := t

theorem exactStefanS_def (t : ℝ) : exactStefanS t = t := rfl

@[simp, grind =]
theorem exactStefanS_apply (t : ℝ) : exactStefanS t = t := rfl

private lemma hasDerivAt_exactStefanU_space (x t : ℝ) :
    HasDerivAt (fun y ↦ exactStefanU y t) (-Real.exp (t - x)) x := by
  have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
    simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
  simpa [exactStefanU_def] using hsub.exp.sub_const (1 : ℝ)

private lemma deriv_deriv_exactStefanU_space (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ exactStefanU z t) y) x = Real.exp (t - x) := by
  have hd1 : (fun y ↦ deriv (fun z ↦ exactStefanU z t) y) = fun y ↦ -Real.exp (t - y) :=
    funext fun y ↦ (hasDerivAt_exactStefanU_space y t).deriv
  have hd2 : HasDerivAt (fun y ↦ -Real.exp (t - y)) (Real.exp (t - x)) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id x)
    simpa using hsub.exp.fun_neg
  rw [hd1, hd2.deriv]

private lemma derivWithin_exactStefanU_Icc {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ Set.Icc 0 (exactStefanS t)) :
    derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) x =
      -Real.exp (t - x) := by
  have hst : 0 < exactStefanS t := by simpa using ht
  exact (hasDerivAt_exactStefanU_space x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hst x hx)

private lemma isFixedBoundaryHeatSol_exactStefan (T : ℝ) :
    IsFixedBoundaryHeatSol T exactStefanS exactStefanU := by
  refine ⟨?_, by simp, fun _ _ ↦ by simp, ?_, ?_⟩
  · have huc : Continuous (Function.uncurry exactStefanU) := by
      change Continuous (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1) - 1)
      fun_prop
    exact huc.continuousOn
  · intro x t _
    have hdt : HasDerivAt (fun τ ↦ exactStefanU x τ) (Real.exp (t - x)) t := by
      have hsub : HasDerivAt (fun τ ↦ τ - x) 1 t := by
        simpa using (hasDerivAt_id t).sub_const x
      simpa [exactStefanU_def] using hsub.exp.sub_const (1 : ℝ)
    have hcd : ContDiff ℝ 2 (fun y ↦ exactStefanU y t) := by
      change ContDiff ℝ 2 (fun y ↦ Real.exp (t - y) - 1)
      fun_prop
    exact ⟨hdt.differentiableAt, hcd.contDiffAt,
      by rw [deriv_deriv_exactStefanU_space, hdt.deriv]⟩
  · intro t ht
    refine ⟨fun x _ ↦ (hasDerivAt_exactStefanU_space x t).differentiableAt.differentiableWithinAt,
      ?_⟩
    have hcongr : Set.EqOn
        (fun x ↦ derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) x)
        (fun x ↦ -Real.exp (t - x)) (Set.Icc 0 (exactStefanS t)) :=
      fun x hx ↦ derivWithin_exactStefanU_Icc ht.1 hx
    exact (Continuous.continuousOn (by fun_prop)).congr hcongr

private lemma exactStefan_interface_cond {T t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (1 : ℝ) * derivWithin exactStefanS (Set.Ioc 0 T) t =
      -derivWithin (fun y ↦ exactStefanU y t) (Set.Icc 0 (exactStefanS t)) (exactStefanS t) := by
  have hds : derivWithin exactStefanS (Set.Ioc 0 T) t = 1 :=
    (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t ht)
  have hdu := derivWithin_exactStefanU_Icc (x := exactStefanS t) ht.1 ⟨ht.1.le, le_rfl⟩
  rw [hds, hdu]
  simp

/-- The linear interface `exactStefanS(t) = t` is an admissible Stefan boundary on `[0, T]` for
every `T > 0`. -/
theorem isStefanBoundary_exactStefanS {T : ℝ} (hT : 0 < T) :
    IsStefanBoundary T exactStefanS :=
  ⟨hT, rfl, continuous_id.continuousOn, fun _ ht ↦ ht.1, contDiffOn_id⟩

/-- For any `T > 0`, `(exactStefanS, exactStefanU)` solves the Dirichlet Stefan problem on `[0, T]`
with `β ≡ 1` and boundary temperature `g(t) = exp t - 1`. -/
theorem isStefanDirichletSol_exactStefan {T : ℝ} (hT : 0 < T) :
    IsStefanDirichletSol T (fun _ ↦ 1) (fun t ↦ Real.exp t - 1) exactStefanS exactStefanU :=
  ⟨isStefanBoundary_exactStefanS hT, ⟨isFixedBoundaryHeatSol_exactStefan T, fun _ _ ↦ by simp⟩,
    fun _ ht ↦ exactStefan_interface_cond ht⟩

/-- For any `T > 0`, `(exactStefanS, exactStefanU)` solves the Neumann Stefan problem on `[0, T]`
with `β ≡ 1` and inward heat flux `h(t) = exp t` at `x = 0`. -/
theorem isStefanNeumannSol_exactStefan {T : ℝ} (hT : 0 < T) :
    IsStefanNeumannSol T (fun _ ↦ 1) Real.exp exactStefanS exactStefanU := by
  refine ⟨isStefanBoundary_exactStefanS hT, ⟨isFixedBoundaryHeatSol_exactStefan T, ?_⟩,
    fun _ ht ↦ exactStefan_interface_cond ht⟩
  intro t ht
  have hdu := derivWithin_exactStefanU_Icc ht.1 ⟨le_rfl, ht.1.le⟩
  rw [hdu, sub_zero, neg_neg]

/-- Exact benchmark profile `exactStefanU` satisfies the literal Neumann boundary condition
`U_x(0, t) = -exp t` on `(0, T]`. -/
theorem isFixedBoundaryLiteralNeumannSol_exactStefan (T : ℝ) :
    IsFixedBoundaryLiteralNeumannSol T exactStefanS (fun t ↦ -Real.exp t) exactStefanU := by
  refine ⟨isFixedBoundaryHeatSol_exactStefan T, fun t ht ↦ ?_⟩
  have hdu := derivWithin_exactStefanU_Icc ht.1 ⟨le_rfl, ht.1.le⟩
  rwa [sub_zero] at hdu

/-- Divergence-flux regularity holds for `(exactStefanS, exactStefanU)` on every `[0, T]`. -/
theorem hasHeatDivergenceFlux_exactStefan (T : ℝ) :
    HasHeatDivergenceFlux T exactStefanS exactStefanU := by
  refine ⟨⟨fun x t ↦ Real.exp (t - x), ?_,
    fun x t _ ↦ (deriv_deriv_exactStefanU_space x t).symm⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have huc : Continuous (Function.uncurry fun x t : ℝ ↦ Real.exp (t - x)) := by
      change Continuous (fun p : ℝ × ℝ ↦ Real.exp (p.2 - p.1))
      fun_prop
    exact huc.continuousOn
  · refine ((continuousOn_const (c := (-1 : ℝ))).intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hdu := derivWithin_exactStefanU_Icc (x := exactStefanS z) hz.1 ⟨hz.1.le, le_rfl⟩
    simp only [exactStefanS_apply, sub_self, Real.exp_zero] at hdu
    exact hdu.symm
  · have hcont : ContinuousOn (fun z ↦ -Real.exp z) (Set.Icc 0 t) := by fun_prop
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun z hz ↦ ?_
    rw [Set.uIoc_of_le ht.1] at hz
    have hdu := derivWithin_exactStefanU_Icc hz.1 ⟨le_rfl, hz.1.le⟩
    rw [sub_zero] at hdu
    exact hdu.symm

/-- Fixed-point action of `dirichletUpdateOp` on the exact benchmark interface `exactStefanS` for
`t ∈ [0, T]`. -/
theorem dirichletUpdateOp_exactStefan {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    dirichletUpdateOp T (fun τ ↦ Real.exp τ - 1) exactStefanS t = exactStefanS t := by
  have hsol := isStefanDirichletSol_exactStefan hT
  have hflux := hasHeatDivergenceFlux_exactStefan T
  rw [dirichletUpdateOp_eq_of_sol hsol.boundary hsol.fixedSol ht]
  exact fixedPoint_of_isStefanDirichletSol_one hsol ht (hflux.intervalIntegrable_right ht).neg

/-- Fixed-point action of `neumannUpdateOp` on the exact benchmark interface `exactStefanS` for
`t ∈ [0, T]`. -/
theorem neumannUpdateOp_exactStefan {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    neumannUpdateOp T Real.exp exactStefanS t = exactStefanS t := by
  have hsol := isStefanNeumannSol_exactStefan hT
  have hflux := hasHeatDivergenceFlux_exactStefan T
  rw [neumannUpdateOp_eq_of_sol hsol.boundary hsol.fixedSol ht]
  exact fixedPoint_of_isStefanNeumannSol_one hsol ht (hflux.intervalIntegrable_right ht).neg

end ExactBenchmark

end Papers.arxiv_2202_06418
