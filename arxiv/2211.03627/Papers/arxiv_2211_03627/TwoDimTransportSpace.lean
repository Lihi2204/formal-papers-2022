module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 2D Inflow-Zero Convection Graph Hilbert Space

This module constructs the genuine trial and test Hilbert spaces for the 2D pure convection
equation `(∂_x + ∂_y) u = f` on `Ω = (0, 1) × (0, 1)` with homogeneous inflow boundary condition
`u(x, 0) = u(0, y) = 0` for `0 ≤ x, y ≤ 1`.

The trial space `TransportInflowH1` is realized as the `L²`-graph closure of `C¹`
functions on `ℝ²` vanishing on both inflow edges `{(0, y) : 0 ≤ y ≤ 1}` and
`{(x, 0) : 0 ≤ x ≤ 1}`, inside `WithLp 2 (UnitSquareL2 × UnitSquareL2)`, with norm
`(‖u‖²_{L²} + ‖(∂_x + ∂_y) u‖²_{L²})¹⁄²`. The test space `UnitSquareL2` is `L²(Ω)`.

We establish all four analytical pillars for well-posedness of the strong variational formulation:
weak directional derivative identification, the `(2 - x - y)` multiplier Poincaré/coercivity
estimate `‖u‖_{L²} ≤ 2 ‖(∂_x + ∂_y) u‖_{L²}` (and graph-norm equivalence with constant `1 / √5`),
dense range (and surjectivity) of `∂_x + ∂_y` via integration along characteristics, and
nontriviality of the trial space.

## Main declarations

* `UnitSquare`: the open unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`.
* `UnitSquareL2`: the real test Hilbert space `L²(UnitSquare)`.
* `advDir`: the convection direction `e₀ + e₁ = (1, 1)`.
* `transportInflowZeroSubmodule` and `TransportInflowH1`: the closed
  graph-norm Hilbert space of inflow-zero functions with `(∂_x + ∂_y) u ∈ L²(UnitSquare)`.
* `TransportInflowH1.valL`, `TransportInflowH1.advL`, and
  `TransportInflowH1.ofContDiff`: value/convection projections and smooth constructor.
* `TransportInflowH1.hasWeakLineDerivOn`: weak directional derivative identification
  `TauCeti.HasWeakLineDerivOn volume UnitSquare (valL u) (advL u) advDir`.
* `TransportInflowH1.norm_valL_le_two_mul_norm_advL` and
  `TransportInflowH1.norm_advL_bounds`: the `(2 - x - y)` Poincaré inequality and
  graph-norm equivalence `(1 / Real.sqrt 5) * ‖u‖ ≤ ‖advL u‖ ≤ ‖u‖`.
* `TransportInflowH1.eq_zero_of_inner_advL_eq_zero`,
  `TransportInflowH1.denseRange_advL`, and
  `TransportInflowH1.surjective_advL`: dense range and surjectivity of `advL`.
* `TransportInflowH1.instNontrivial`: nontriviality witnessed by `(x, y) ↦ x * y`.

## Source correspondence

* `main.tex` (`arXiv:2211.03627v3`, Section 5.5, equation `\label{equation:advection2D}`):
  * Domain `Ω = (0, 1) × (0, 1)`, test space `V = L²(Ω)`, and strong trial space `U` with
    graph norm and inflow condition `u(x, 0) = u(0, y) = 0`: `UnitSquare`,
    `UnitSquareL2`, `advDir`, `transportInflowZeroSubmodule`,
    `TransportInflowH1`, `TransportInflowH1.valL`,
    `TransportInflowH1.advL`, `TransportInflowH1.ofContDiff`.
  * Well-posedness bounds and range density: `TransportInflowH1.hasWeakLineDerivOn`,
    `TransportInflowH1.norm_valL_le_two_mul_norm_advL`,
    `TransportInflowH1.norm_advL_bounds`,
    `TransportInflowH1.eq_zero_of_inner_advL_eq_zero`,
    `TransportInflowH1.denseRange_advL`, `TransportInflowH1.surjective_advL`,
    `TransportInflowH1.instNontrivial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

/-! ### Domain, test space, and advection direction -/

/-- The open unit square `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
abbrev UnitSquare : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1},
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))⟩

/-- Membership characterization for `UnitSquare`. -/
theorem mem_unitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ UnitSquare ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1 :=
  Iff.rfl

/-- The real Hilbert test space `L²((0, 1) × (0, 1))`. -/
abbrev UnitSquareL2 : Type :=
  Lp ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))

/-- The 2D pure convection direction `(1, 1) = e₀ + e₁`. -/
def advDir : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

@[simp]
theorem advDir_apply_zero : advDir 0 = 1 := by
  simp [advDir]

@[simp]
theorem advDir_apply_one : advDir 1 = 1 := by
  simp [advDir]

private lemma unitSquare_subset_closedBall :
    (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp' := (mem_unitSquare_iff p).1 hp
  have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : p 0 ^ 2 ≤ 1 := by nlinarith [hp'.1.1, hp'.1.2]
    have h1 : p 1 ^ 2 ≤ 1 := by nlinarith [hp'.2.1, hp'.2.2]
    linarith
  nlinarith [norm_nonneg p]

/-- Every continuous function on `ℝ²` belongs to `L²(UnitSquare)`. -/
theorem memLp_unitSquare_of_continuous {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) :
    MemLp g 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
  hg.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 2)
    UnitSquare.isOpen.measurableSet unitSquare_subset_closedBall 2

private lemma lineDeriv_eq_fderiv_of_contDiff {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p v : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ φ p v = fderiv ℝ φ p v :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.hasLineDerivAt v).lineDeriv

/-- The directional derivative of a `C¹` function along `advDir` is continuous. -/
theorem continuous_lineDeriv_advDir {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (fun p ↦ lineDeriv ℝ φ p advDir) := by
  simp_rw [lineDeriv_eq_fderiv_of_contDiff hφ]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private def smoothAdvectionPair (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ) :
    WithLp 2 (UnitSquareL2 × UnitSquareL2) :=
  WithLp.toLp 2
    ((memLp_unitSquare_of_continuous hφ.continuous).toLp φ,
     (memLp_unitSquare_of_continuous (continuous_lineDeriv_advDir hφ)).toLp
       (fun p ↦ lineDeriv ℝ φ p advDir))

private lemma smoothAdvectionPair_zero :
    smoothAdvectionPair (fun _ ↦ (0 : ℝ)) contDiff_const = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, smoothAdvectionPair,
      WithLp.ofLp_toLp]
  · refine (MemLp.toLp_congr _ MemLp.zero (ae_of_all _ fun _ ↦ rfl)).trans ?_
    exact MemLp.toLp_zero _
  · refine (MemLp.toLp_congr _ MemLp.zero (ae_of_all _ fun p ↦ ?_)).trans
      (MemLp.toLp_zero _)
    rw [lineDeriv_eq_fderiv_of_contDiff (contDiff_const (c := (0 : ℝ)))]
    simp

private lemma smoothAdvectionPair_add {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂) :
    smoothAdvectionPair (φ₁ + φ₂) (hφ₁.add hφ₂) =
      smoothAdvectionPair φ₁ hφ₁ + smoothAdvectionPair φ₂ hφ₂ := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, smoothAdvectionPair,
      WithLp.ofLp_toLp]
  · rw [← MemLp.toLp_add]
  · rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [lineDeriv_eq_fderiv_of_contDiff (φ := φ₁ + φ₂) (hφ₁.add hφ₂),
      lineDeriv_eq_fderiv_of_contDiff hφ₁, lineDeriv_eq_fderiv_of_contDiff hφ₂,
      fderiv_add (hφ₁.differentiable one_ne_zero p) (hφ₂.differentiable one_ne_zero p)]
    rfl

private lemma smoothAdvectionPair_smul (c : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    smoothAdvectionPair (c • φ) (hφ.const_smul c) = c • smoothAdvectionPair φ hφ := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smoothAdvectionPair,
      WithLp.ofLp_toLp]
  · rw [← MemLp.toLp_const_smul]
  · rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.smul_apply]
    rw [lineDeriv_eq_fderiv_of_contDiff (φ := c • φ) (hφ.const_smul c),
      lineDeriv_eq_fderiv_of_contDiff hφ,
      fderiv_const_smul (hφ.differentiable one_ne_zero p) c]
    rfl

/-! ### Smooth inflow-vanishing submodule and its closure `TransportInflowH1` -/

private def inflowZeroSmoothSet : Set (WithLp 2 (UnitSquareL2 × UnitSquareL2)) :=
  {q | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ),
    ((∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0) ∧
     (∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0)) ∧
    q = smoothAdvectionPair φ hφ}

private def inflowZeroSmoothSubmodule : Submodule ℝ (WithLp 2 (UnitSquareL2 × UnitSquareL2)) where
  carrier := inflowZeroSmoothSet
  zero_mem' := ⟨fun _ ↦ 0, contDiff_const, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    smoothAdvectionPair_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨φ₁, hφ₁, hb₁, rfl⟩ ⟨φ₂, hφ₂, hb₂, rfl⟩
    refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩,
      (smoothAdvectionPair_add hφ₁ hφ₂).symm⟩
    · simp [hb₁.1 y hy, hb₂.1 y hy]
    · simp [hb₁.2 x hx, hb₂.2 x hx]
  smul_mem' := by
    rintro c _ ⟨φ, hφ, hb, rfl⟩
    refine ⟨c • φ, hφ.const_smul c, ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩,
      (smoothAdvectionPair_smul c hφ).symm⟩
    · simp [hb.1 y hy]
    · simp [hb.2 x hx]

private lemma span_inflowZeroSmoothSet_eq :
    Submodule.span ℝ inflowZeroSmoothSet = inflowZeroSmoothSubmodule :=
  le_antisymm (Submodule.span_le.2 (fun _ hx ↦ hx)) Submodule.subset_span

/-- Closed graph submodule of `WithLp 2 (UnitSquareL2 × UnitSquareL2)` generated by `C¹`
functions on `ℝ²` vanishing on the inflow edges `{0} × [0, 1]` and `[0, 1] × {0}`. -/
def transportInflowZeroSubmodule : ClosedSubmodule ℝ (WithLp 2 (UnitSquareL2 × UnitSquareL2)) :=
  (Submodule.span ℝ inflowZeroSmoothSet).closure

/-- The trial Hilbert space for 2D strong pure convection on `(0, 1) × (0, 1)` with homogeneous
inflow boundary condition `u(x, 0) = u(0, y) = 0`, equipped with the graph inner product
`⟪u, v⟫ = ⟪u, v⟫_{L²} + ⟪(∂_x + ∂_y) u, (∂_x + ∂_y) v⟫_{L²}`. -/
abbrev TransportInflowH1 : Type :=
  transportInflowZeroSubmodule.toSubmodule

namespace TransportInflowH1

/-- `TransportInflowH1` is complete, as a closed subspace of a Hilbert space. -/
instance instCompleteSpace : CompleteSpace TransportInflowH1 :=
  transportInflowZeroSubmodule.isClosed.completeSpace_coe

/-- Value projection `TransportInflowH1 →L[ℝ] UnitSquareL2`. -/
def valL : TransportInflowH1 →L[ℝ] UnitSquareL2 :=
  (WithLp.fstL 2 ℝ UnitSquareL2 UnitSquareL2).comp
    transportInflowZeroSubmodule.toSubmodule.subtypeL

/-- Convection projection `(∂_x + ∂_y) : TransportInflowH1 →L[ℝ] UnitSquareL2`. -/
def advL : TransportInflowH1 →L[ℝ] UnitSquareL2 :=
  (WithLp.sndL 2 ℝ UnitSquareL2 UnitSquareL2).comp
    transportInflowZeroSubmodule.toSubmodule.subtypeL

@[simp]
theorem valL_apply (u : TransportInflowH1) : valL u = u.1.fst := by
  rfl

@[simp]
theorem advL_apply (u : TransportInflowH1) : advL u = u.1.snd := by
  rfl

/-- Graph inner product formula on `TransportInflowH1`. -/
theorem inner_def (u v : TransportInflowH1) :
    ⟪u, v⟫_ℝ = ⟪valL u, valL v⟫_ℝ + ⟪advL u, advL v⟫_ℝ := by
  rfl

/-- Squared graph norm identity on `TransportInflowH1`. -/
theorem norm_sq_eq (u : TransportInflowH1) :
    ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖advL u‖ ^ 2 := by
  rw [← Submodule.norm_coe]
  exact WithLp.prod_norm_sq_eq_of_L2 u.1

/-- Embed a `C¹` function vanishing on the inflow edges `{0} × [0, 1]` and `[0, 1] × {0}` into
`TransportInflowH1`. -/
def ofContDiff (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    TransportInflowH1 :=
  ⟨smoothAdvectionPair φ hφ,
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨φ, hφ, ⟨h_left, h_bot⟩, rfl⟩)⟩

/-- Value component of `ofContDiff φ` as an `L²(UnitSquare)` class. -/
theorem valL_ofContDiff (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    valL (ofContDiff φ hφ h_left h_bot) =
      (memLp_unitSquare_of_continuous hφ.continuous).toLp φ := by
  rfl

/-- Convection component of `ofContDiff φ` as an `L²(UnitSquare)` class. -/
theorem advL_ofContDiff (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    advL (ofContDiff φ hφ h_left h_bot) =
      (memLp_unitSquare_of_continuous (continuous_lineDeriv_advDir hφ)).toLp
        (fun p ↦ lineDeriv ℝ φ p advDir) := by
  rfl

/-- Pointwise a.e. equality for the value component of `ofContDiff φ`. -/
theorem valL_ofContDiff_ae (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    valL (ofContDiff φ hφ h_left h_bot) =ᵐ[volume.restrict UnitSquare] φ :=
  (memLp_unitSquare_of_continuous hφ.continuous).coeFn_toLp

/-- Pointwise a.e. equality for the convection component of `ofContDiff φ`. -/
theorem advL_ofContDiff_ae (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    advL (ofContDiff φ hφ h_left h_bot) =ᵐ[volume.restrict UnitSquare]
      fun p ↦ lineDeriv ℝ φ p advDir :=
  (memLp_unitSquare_of_continuous (continuous_lineDeriv_advDir hφ)).coeFn_toLp

/-! ### Weak directional derivative identification -/

private def weakDerivTestFunctional (η : 𝓓(UnitSquare, ℝ)) :
    WithLp 2 (UnitSquareL2 × UnitSquareL2) →L[ℝ] ℝ :=
  ((innerSL ℝ (TauCeti.testFunctionLp (mu := volume) 2
      (TestFunction.lineDerivCLM ℝ advDir η))).comp
    (WithLp.fstL 2 ℝ UnitSquareL2 UnitSquareL2)) +
  ((innerSL ℝ (TauCeti.testFunctionLp (mu := volume) 2 η)).comp
    (WithLp.sndL 2 ℝ UnitSquareL2 UnitSquareL2))

private lemma weakDerivTestFunctional_apply (η : 𝓓(UnitSquare, ℝ))
    (q : WithLp 2 (UnitSquareL2 × UnitSquareL2)) :
    weakDerivTestFunctional η q =
      (∫ p, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin 2) → ℝ) p advDir • (q.fst : _ → ℝ) p) +
        ∫ p, (η : EuclideanSpace ℝ (Fin 2) → ℝ) p • (q.snd : _ → ℝ) p := by
  have hinner (φ : 𝓓(UnitSquare, ℝ)) (f : UnitSquareL2) :
      ⟪TauCeti.testFunctionLp (mu := volume) 2 φ, f⟫_ℝ =
        ∫ p, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p • (f : _ → ℝ) p := by
    rw [L2.inner_def, ← TauCeti.setIntegral_smul_eq_integral_smul (w := (f : _ → ℝ)) φ]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with p hp
    simp [hp, smul_eq_mul, mul_comm]
  have hd : ((TestFunction.lineDerivCLM ℝ advDir η : 𝓓(UnitSquare, ℝ)) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun p ↦ lineDeriv ℝ (η : EuclideanSpace ℝ (Fin 2) → ℝ) p advDir :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  simp only [weakDerivTestFunctional, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, hinner, hd]

private lemma weakDerivTestFunctional_smooth (η : 𝓓(UnitSquare, ℝ))
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    weakDerivTestFunctional η (smoothAdvectionPair φ hφ) = 0 := by
  have hweak_cl : TauCeti.HasWeakLineDerivOn volume UnitSquare φ
      (fun p ↦ lineDeriv ℝ φ p advDir) advDir :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hφ.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((continuous_lineDeriv_advDir hφ).locallyIntegrable.locallyIntegrableOn _)
      fun p _ ↦ by
        rw [lineDeriv_eq_fderiv_of_contDiff hφ]
        exact (hφ.differentiable one_ne_zero p).hasFDerivAt.hasLineDerivAt advDir
  have hweak : TauCeti.HasWeakLineDerivOn volume UnitSquare
      ((smoothAdvectionPair φ hφ).fst : EuclideanSpace ℝ (Fin 2) → ℝ)
      ((smoothAdvectionPair φ hφ).snd : EuclideanSpace ℝ (Fin 2) → ℝ) advDir :=
    (hweak_cl.congr_ae
      (memLp_unitSquare_of_continuous hφ.continuous).coeFn_toLp.symm).congr_ae_deriv
      (memLp_unitSquare_of_continuous (continuous_lineDeriv_advDir hφ)).coeFn_toLp.symm
  rw [weakDerivTestFunctional_apply, hweak.integral_lineDeriv_smul_eq_neg_integral_smul η,
    neg_add_cancel]

/-- Every element `u` of `TransportInflowH1` has weak directional derivative `advL u`
along `advDir` on `UnitSquare`. -/
theorem hasWeakLineDerivOn (u : TransportInflowH1) :
    TauCeti.HasWeakLineDerivOn volume UnitSquare (valL u) (advL u) advDir := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, MeasureTheory.Lp.locallyIntegrableOn (valL u) one_le_two,
      MeasureTheory.Lp.locallyIntegrableOn (advL u) one_le_two, fun η ↦ ?_⟩
  have hker : transportInflowZeroSubmodule.toSubmodule ≤
      LinearMap.ker (weakDerivTestFunctional η).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage (weakDerivTestFunctional η).continuous)
    rw [Submodule.span_le]
    rintro _ ⟨φ, hφ, _, rfl⟩
    exact weakDerivTestFunctional_smooth η hφ
  have hzero : weakDerivTestFunctional η u.1 = 0 := hker u.2
  rw [weakDerivTestFunctional_apply] at hzero
  simpa [valL_apply, advL_apply] using eq_neg_of_add_eq_zero_left hzero

/-- `TransportInflowH1.valL` is injective: every element of `TransportInflowH1` is
uniquely determined by its underlying `L²(UnitSquare)` function. -/
theorem valL_injective : Function.Injective valL := by
  intro u v huv
  have hsub : valL (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hweak0 : TauCeti.HasWeakLineDerivOn volume UnitSquare (valL (u - v))
      (fun _ ↦ (0 : ℝ)) advDir := by
    refine (TauCeti.hasWeakLineDerivOn_const (0 : ℝ)).congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))] with p hp
    rw [hsub, hp]
    rfl
  have hae : (advL (u - v) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict UnitSquare] 0 :=
    ((hasWeakLineDerivOn (u - v)).ae_eq hweak0).trans (ae_of_all _ fun _ ↦ rfl)
  have hadv : advL (u - v) = 0 :=
    Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2
      (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))).symm)
  apply sub_eq_zero.1
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simpa [valL_apply] using hsub) (by simpa [advL_apply] using hadv)

/-! ### `(2 - x - y)` multiplier Poincaré and graph-norm estimates -/

private def prodToEuclid : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodToEuclid : MeasurePreserving prodToEuclid volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (volume_preserving_finTwoArrow ℝ).symm

private lemma prodToEuclid_apply_zero (q : ℝ × ℝ) : prodToEuclid q 0 = q.1 := rfl

private lemma prodToEuclid_apply_one (q : ℝ × ℝ) : prodToEuclid q 1 = q.2 := rfl

private lemma prodToEuclid_eq_smul (q : ℝ × ℝ) :
    prodToEuclid q =
      q.1 • EuclideanSpace.single 0 1 + q.2 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;>
    simp [prodToEuclid_apply_zero, prodToEuclid_apply_one]

private lemma prodToEuclid_zero_left (y : ℝ) : prodToEuclid (0, y) = EuclideanSpace.single 1 y := by
  ext i
  fin_cases i <;>
    simp [prodToEuclid_apply_zero, prodToEuclid_apply_one]

private lemma prodToEuclid_zero_right (x : ℝ) :
    prodToEuclid (x, 0) = EuclideanSpace.single 0 x := by
  ext i
  fin_cases i <;>
    simp [prodToEuclid_apply_zero, prodToEuclid_apply_one]

private lemma continuous_prodToEuclid : Continuous prodToEuclid := by
  simp_rw [funext prodToEuclid_eq_smul]
  fun_prop

private lemma preimage_unitSquare_prodToEuclid :
    prodToEuclid ⁻¹' (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  ext q
  simp [mem_unitSquare_iff, prodToEuclid_apply_zero, prodToEuclid_apply_one]

private lemma hasDerivAt_weighted_sq_x {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t ↦ (2 - t - y) * (φ (prodToEuclid (t, y))) ^ 2)
      (-(φ (prodToEuclid (x, y)) ^ 2) +
        (2 - x - y) * (2 * φ (prodToEuclid (x, y)) *
          fderiv ℝ φ (prodToEuclid (x, y)) (EuclideanSpace.single 0 1))) x := by
  have hcurve : HasDerivAt (fun t ↦ prodToEuclid (t, y)) (EuclideanSpace.single 0 1) x := by
    simp_rw [prodToEuclid_eq_smul]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id x).smul_const
        (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)).add_const
        (y • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)
  have hf : HasDerivAt (fun t ↦ φ (prodToEuclid (t, y)))
      (fderiv ℝ φ (prodToEuclid (x, y)) (EuclideanSpace.single 0 1)) x :=
    (hφ.differentiable one_ne_zero (prodToEuclid (x, y))).hasFDerivAt.comp_hasDerivAt x hcurve
  have hw : HasDerivAt (fun t ↦ 2 - t - y) (-1) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (2 - y) - t) (-1) x :=
      (hasDerivAt_id x).const_sub (2 - y)
    convert hsub using 1
    ext t
    ring
  have hmul := hw.mul (hf.pow 2)
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hmul
  convert hmul using 1
  ring

private lemma hasDerivAt_weighted_sq_y {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t ↦ (2 - x - t) * (φ (prodToEuclid (x, t))) ^ 2)
      (-(φ (prodToEuclid (x, y)) ^ 2) +
        (2 - x - y) * (2 * φ (prodToEuclid (x, y)) *
          fderiv ℝ φ (prodToEuclid (x, y)) (EuclideanSpace.single 1 1))) y := by
  have hcurve : HasDerivAt (fun t ↦ prodToEuclid (x, t)) (EuclideanSpace.single 1 1) y := by
    simp_rw [prodToEuclid_eq_smul]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id y).smul_const (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).const_add
        (x • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1))
  have hf : HasDerivAt (fun t ↦ φ (prodToEuclid (x, t)))
      (fderiv ℝ φ (prodToEuclid (x, y)) (EuclideanSpace.single 1 1)) y :=
    (hφ.differentiable one_ne_zero (prodToEuclid (x, y))).hasFDerivAt.comp_hasDerivAt y hcurve
  have hw : HasDerivAt (fun t ↦ 2 - x - t) (-1) y :=
    (hasDerivAt_id y).const_sub (2 - x)
  have hmul := hw.mul (hf.pow 2)
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hmul
  convert hmul using 1
  ring

private lemma norm_sq_le_four_mul_norm_sq_of_contDiff {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ)
    (h_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0)
    (h_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0) :
    ‖(smoothAdvectionPair φ hφ).fst‖ ^ 2 ≤ 4 * ‖(smoothAdvectionPair φ hφ).snd‖ ^ 2 := by
  let f : ℝ × ℝ → ℝ := fun q ↦ φ (prodToEuclid q)
  let fx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ φ (prodToEuclid q) (EuclideanSpace.single 0 1)
  let fy : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ φ (prodToEuclid q) (EuclideanSpace.single 1 1)
  let g : ℝ × ℝ → ℝ := fun q ↦ (2 - q.1 - q.2) * f q ^ 2
  let gx : ℝ × ℝ → ℝ := fun q ↦ -(f q ^ 2) + (2 - q.1 - q.2) * (2 * f q * fx q)
  let gy : ℝ × ℝ → ℝ := fun q ↦ -(f q ^ 2) + (2 - q.1 - q.2) * (2 * f q * fy q)
  have hf_cont : Continuous f := hφ.continuous.comp continuous_prodToEuclid
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hfx_cont : Continuous fx :=
    (hfd_cont.comp continuous_prodToEuclid).clm_apply continuous_const
  have hfy_cont : Continuous fy :=
    (hfd_cont.comp continuous_prodToEuclid).clm_apply continuous_const
  have hgx_cont : Continuous gx := by
    refine Continuous.add (hf_cont.pow 2).neg ?_
    exact ((continuous_const.sub continuous_fst).sub continuous_snd).mul
      ((continuous_const.mul hf_cont).mul hfx_cont)
  have hgy_cont : Continuous gy := by
    refine Continuous.add (hf_cont.pow 2).neg ?_
    exact ((continuous_const.sub continuous_fst).sub continuous_snd).mul
      ((continuous_const.mul hf_cont).mul hfy_cont)
  have hgx_swap_int : IntegrableOn (fun q : ℝ × ℝ ↦ gx q.swap)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hgx_cont.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hgy_int : IntegrableOn gy (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hgy_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hgx_nonneg : 0 ≤ ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, gx q := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap _ _ gx, setIntegral_prod _ hgx_swap_int]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_weighted_sq_x hφ x y)
      ((hgx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    dsimp only [Prod.swap_prod_mk, gx]
    rw [hftc]
    have h0 : φ (prodToEuclid (0, y)) = 0 := by
      rw [prodToEuclid_zero_left]
      exact h_left y (Set.Ioo_subset_Icc_self hy)
    have hpos : 0 ≤ (2 - 1 - y) * φ (prodToEuclid (1, y)) ^ 2 :=
      mul_nonneg (by linarith [hy.2]) (sq_nonneg _)
    simpa [h0] using hpos
  have hgy_nonneg : 0 ≤ ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, gy q := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hgy_int]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_weighted_sq_y hφ x y)
      ((hgy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    dsimp only [gy]
    rw [hftc]
    have h0 : φ (prodToEuclid (x, 0)) = 0 := by
      rw [prodToEuclid_zero_right]
      exact h_bot x (Set.Ioo_subset_Icc_self hx)
    have hpos : 0 ≤ (2 - x - 1) * φ (prodToEuclid (x, 1)) ^ 2 :=
      mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
    simpa [h0] using hpos
  have hgx_int : IntegrableOn gx (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
    Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      ((hgx_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  have hgy_int' : IntegrableOn gy (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
    Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hgy_int
  let df : ℝ × ℝ → ℝ := fun q ↦ lineDeriv ℝ φ (prodToEuclid q) advDir
  have hdf_cont : Continuous df := (continuous_lineDeriv_advDir hφ).comp continuous_prodToEuclid
  have hf2_int : IntegrableOn (fun q ↦ f q ^ 2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
    ((hf_cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hdf2_int : IntegrableOn (fun q ↦ df q ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume :=
    ((hdf_cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hpt : ∀ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      gx q + gy q ≤ -(f q ^ 2) + 4 * df q ^ 2 := by
    intro q hq
    have hdfq : df q = fx q + fy q := by
      simp only [df, fx, fy, lineDeriv_eq_fderiv_of_contDiff hφ, advDir, map_add]
    have hw0 : 0 ≤ 2 - q.1 - q.2 := by linarith [hq.1.2, hq.2.2]
    have hw2 : 2 - q.1 - q.2 ≤ 2 := by linarith [hq.1.1, hq.2.1]
    have hsum : gx q + gy q = -2 * f q ^ 2 + 2 * (2 - q.1 - q.2) * (f q * df q) := by
      rw [hdfq]
      dsimp only [gx, gy]
      ring
    have habs : 2 * (2 - q.1 - q.2) * (f q * df q) ≤ 4 * (|f q| * |df q|) := by
      have h1 : 2 * (2 - q.1 - q.2) * (f q * df q) ≤ 2 * (2 - q.1 - q.2) * |f q * df q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      have h2 : 2 * (2 - q.1 - q.2) * |f q * df q| ≤ 4 * |f q * df q| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      simpa only [abs_mul] using h1.trans h2
    have hamgm : 4 * (|f q| * |df q|) ≤ f q ^ 2 + 4 * df q ^ 2 := by
      have hsq : 0 ≤ (|f q| - 2 * |df q|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f q), sq_abs (df q)]
    linarith
  have hineq : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (gx q + gy q) ≤
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (-(f q ^ 2) + 4 * df q ^ 2) :=
    setIntegral_mono_on (hgx_int.add hgy_int') (hf2_int.neg.add (hdf2_int.const_mul 4))
      (measurableSet_Ioo.prod measurableSet_Ioo) hpt
  have hsum_nonneg : 0 ≤ ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (gx q + gy q) := by
    rw [integral_add hgx_int hgy_int']
    exact add_nonneg hgx_nonneg hgy_nonneg
  have hrhs : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (-(f q ^ 2) + 4 * df q ^ 2) =
      -(∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f q ^ 2) +
        4 * ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, df q ^ 2 := by
    have hadd := integral_add hf2_int.neg (hdf2_int.const_mul 4)
    have hneg : (∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, -(f q ^ 2)) =
        -∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f q ^ 2 := integral_neg _
    have hmul4 : (∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 4 * df q ^ 2) =
        4 * ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, df q ^ 2 := integral_const_mul _ _
    rw [← hneg, ← hmul4]
    simpa only [Pi.add_apply, Pi.neg_apply] using hadd
  have hprod_bound : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f q ^ 2 ≤
      4 * ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, df q ^ 2 := by
    linarith
  have hval_sq : ‖(smoothAdvectionPair φ hφ).fst‖ ^ 2 =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f q ^ 2 := by
    have hn := (memLp_unitSquare_of_continuous hφ.continuous).norm_toLp_sq
    simp only [smoothAdvectionPair, WithLp.toLp_fst, Real.norm_eq_abs, sq_abs] at hn ⊢
    rw [hn, ← preimage_unitSquare_prodToEuclid]
    exact (measurePreserving_prodToEuclid.setIntegral_preimage_emb
      prodToEuclid.measurableEmbedding (fun p ↦ φ p ^ 2) UnitSquare).symm
  have hadv_sq : ‖(smoothAdvectionPair φ hφ).snd‖ ^ 2 =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, df q ^ 2 := by
    have hn := (memLp_unitSquare_of_continuous (continuous_lineDeriv_advDir hφ)).norm_toLp_sq
    simp only [smoothAdvectionPair, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs] at hn ⊢
    rw [hn, ← preimage_unitSquare_prodToEuclid]
    exact (measurePreserving_prodToEuclid.setIntegral_preimage_emb
      prodToEuclid.measurableEmbedding (fun p ↦ lineDeriv ℝ φ p advDir ^ 2) UnitSquare).symm
  linarith

/-- **2D Convection Poincaré Inequality**: for every `u ∈ TransportInflowH1`,
`‖valL u‖ ≤ 2 * ‖advL u‖`. -/
theorem norm_valL_le_two_mul_norm_advL (u : TransportInflowH1) :
    ‖valL u‖ ≤ 2 * ‖advL u‖ := by
  let K : Set (WithLp 2 (UnitSquareL2 × UnitSquareL2)) := {q | ‖q.fst‖ ≤ 2 * ‖q.snd‖}
  have hK_closed : IsClosed K :=
    isClosed_le (WithLp.fstL 2 ℝ UnitSquareL2 UnitSquareL2).continuous.norm
      (continuous_const.mul (WithLp.sndL 2 ℝ UnitSquareL2 UnitSquareL2).continuous.norm)
  have hsub : (inflowZeroSmoothSubmodule : Set (WithLp 2 (UnitSquareL2 × UnitSquareL2))) ⊆ K := by
    rintro _ ⟨φ, hφ, hb, rfl⟩
    change ‖(smoothAdvectionPair φ hφ).fst‖ ≤ 2 * ‖(smoothAdvectionPair φ hφ).snd‖
    have hsq := norm_sq_le_four_mul_norm_sq_of_contDiff hφ hb.1 hb.2
    have hsq' : ‖(smoothAdvectionPair φ hφ).fst‖ ^ 2 ≤
        (2 * ‖(smoothAdvectionPair φ hφ).snd‖) ^ 2 := by
      linarith
    exact le_of_sq_le_sq hsq' (mul_nonneg zero_le_two (norm_nonneg _))
  have hu : u.1 ∈ K := by
    have hu' : u.1 ∈ closure (inflowZeroSmoothSubmodule :
        Set (WithLp 2 (UnitSquareL2 × UnitSquareL2))) := by
      have hmem := u.2
      change u.1 ∈ (Submodule.span ℝ inflowZeroSmoothSet).topologicalClosure at hmem
      rw [span_inflowZeroSmoothSet_eq] at hmem
      change u.1 ∈ ((inflowZeroSmoothSubmodule.topologicalClosure :
        Submodule ℝ (WithLp 2 (UnitSquareL2 × UnitSquareL2))) : Set _) at hmem
      rwa [Submodule.topologicalClosure_coe] at hmem
    exact hK_closed.closure_subset_iff.2 hsub hu'
  have hu_mem : ‖u.1.fst‖ ≤ 2 * ‖u.1.snd‖ := hu
  simpa [valL_apply, advL_apply] using hu_mem

/-- Graph-norm lower bound `(1 / √5) * ‖u‖ ≤ ‖advL u‖` for `u : TransportInflowH1`. -/
theorem one_div_sqrt_five_mul_norm_le_norm_advL (u : TransportInflowH1) :
    (1 / Real.sqrt 5) * ‖u‖ ≤ ‖advL u‖ := by
  have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hpoinc := norm_valL_le_two_mul_norm_advL u
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 5 * ‖advL u‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖valL u‖, sq_nonneg ‖advL u‖, norm_nonneg (valL u), norm_nonneg (advL u)]
  have hle : ‖u‖ ≤ Real.sqrt 5 * ‖advL u‖ :=
    le_of_sq_le_sq hsq (mul_nonneg hsqrt5.le (norm_nonneg _))
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt5]
  linarith

/-- Upper bound `‖advL u‖ ≤ ‖u‖` for `u : TransportInflowH1`. -/
theorem norm_advL_le_norm (u : TransportInflowH1) : ‖advL u‖ ≤ ‖u‖ := by
  rw [advL_apply, ← Submodule.norm_coe]
  exact WithLp.norm_snd_le UnitSquareL2 u.1

/-- Equivalence between the convection `L²` norm `‖advL u‖` and the graph norm `‖u‖`:
`(1 / √5) * ‖u‖ ≤ ‖advL u‖ ≤ ‖u‖`. -/
theorem norm_advL_bounds (u : TransportInflowH1) :
    (1 / Real.sqrt 5) * ‖u‖ ≤ ‖advL u‖ ∧ ‖advL u‖ ≤ ‖u‖ :=
  ⟨one_div_sqrt_five_mul_norm_le_norm_advL u, norm_advL_le_norm u⟩

/-! ### Dense range and surjectivity of `advL` via characteristic integration -/

private def characteristicPrimitive (ψ : 𝓓(UnitSquare, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s in (0 : ℝ)..2, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (p - s • advDir)

private lemma contDiff_characteristicPrimitive (ψ : 𝓓(UnitSquare, ℝ)) :
    ContDiff ℝ 1 (characteristicPrimitive ψ) := by
  have hcomp : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (q.1 - q.2 • advDir)) :=
    (ψ.contDiff.of_le (by simp)).comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))
  exact hcomp.parametric_intervalIntegral

private lemma characteristicPrimitive_inflow_left (ψ : 𝓓(UnitSquare, ℝ))
    {y : ℝ} : characteristicPrimitive ψ (EuclideanSpace.single 1 y) = 0 := by
  rw [characteristicPrimitive, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro s hs
  have hs0 : 0 ≤ s := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact hs.1
  have hnot : EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) y - s • advDir ∉
      (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have h0 := (mem_unitSquare_iff _).1 hmem |>.1.1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, advDir_apply_zero, mul_one,
      PiLp.single_apply] at h0
    split_ifs at h0 with h
    · exact absurd h (by decide)
    · linarith
  exact ψ.zero_on_compl hnot

private lemma characteristicPrimitive_inflow_bot (ψ : 𝓓(UnitSquare, ℝ))
    {x : ℝ} : characteristicPrimitive ψ (EuclideanSpace.single 0 x) = 0 := by
  rw [characteristicPrimitive, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  intro s hs
  have hs0 : 0 ≤ s := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact hs.1
  have hnot : EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) x - s • advDir ∉
      (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have h1 := (mem_unitSquare_iff _).1 hmem |>.2.1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, advDir_apply_one, mul_one,
      PiLp.single_apply] at h1
    split_ifs at h1 with h
    · exact absurd h (by decide)
    · linarith
  exact ψ.zero_on_compl hnot

private lemma lineDeriv_characteristicPrimitive_eq (ψ : 𝓓(UnitSquare, ℝ))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ UnitSquare) :
    lineDeriv ℝ (characteristicPrimitive ψ) p advDir = (ψ : _ → ℝ) p := by
  let f : ℝ → ℝ := fun t ↦ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (p - t • advDir)
  have hf : Continuous f := ψ.continuous.comp (by fun_prop)
  have hshift : (fun s : ℝ ↦ characteristicPrimitive ψ (p + s • advDir)) =
      fun s ↦ (∫ t in (0 : ℝ)..2 - s, f t) - ∫ t in (0 : ℝ)..-s, f t := by
    funext s
    dsimp only [characteristicPrimitive]
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hcomp := intervalIntegral.integral_comp_sub_right f s (a := 0) (b := 2)
    rw [zero_sub, sub_eq_add_neg 2 s, ← sub_eq_add_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [f]
    congr 1
    rw [sub_smul]
    abel
  have hlin : HasLineDerivAt ℝ (characteristicPrimitive ψ) (f 0 - f 2) p advDir := by
    rw [HasLineDerivAt, hshift]
    have h1 := (hf.integral_hasStrictDerivAt 0 (2 - 0)).hasDerivAt.scomp 0
      ((hasDerivAt_id (0 : ℝ)).const_sub 2)
    have h2 := (hf.integral_hasStrictDerivAt 0 (-0)).hasDerivAt.scomp 0
      (hasDerivAt_id (0 : ℝ)).neg
    exact (h1.sub h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hp2 : p - (2 : ℝ) • advDir ∉ (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    have h0 := (mem_unitSquare_iff _).1 hmem |>.1.1
    have hp0 := (mem_unitSquare_iff p).1 hp |>.1.2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, advDir_apply_zero, mul_one] at h0
    linarith
  have hf2 : f 2 = 0 := ψ.zero_on_compl hp2
  have hf0 : f 0 = (ψ : _ → ℝ) p := by simp [f]
  rw [hlin.lineDeriv, hf0, hf2, sub_zero]

/-- Every test function `ψ : 𝓓(UnitSquare, ℝ)` lies in the range of `advL`. -/
theorem testFunctionLp_mem_range_advL (ψ : 𝓓(UnitSquare, ℝ)) :
    ∃ u : TransportInflowH1,
      advL u = TauCeti.testFunctionLp (mu := volume) (Omega := UnitSquare) 2 ψ := by
  refine ⟨ofContDiff (characteristicPrimitive ψ) (contDiff_characteristicPrimitive ψ)
    (fun _ _ ↦ characteristicPrimitive_inflow_left ψ)
    (fun _ _ ↦ characteristicPrimitive_inflow_bot ψ), ?_⟩
  apply Lp.ext
  filter_upwards [advL_ofContDiff_ae (characteristicPrimitive ψ)
      (contDiff_characteristicPrimitive ψ)
      (fun _ _ ↦ characteristicPrimitive_inflow_left ψ)
      (fun _ _ ↦ characteristicPrimitive_inflow_bot ψ),
    TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ,
    ae_restrict_mem UnitSquare.isOpen.measurableSet] with p hp1 hp2 hp3
  rw [hp1, hp2, lineDeriv_characteristicPrimitive_eq ψ hp3]

/-- Any `v ∈ UnitSquareL2` orthogonal to `advL u` for all `u ∈ TransportInflowH1` is zero. -/
theorem eq_zero_of_inner_advL_eq_zero (v : UnitSquareL2)
    (hv : ∀ u : TransportInflowH1, ⟪advL u, v⟫_ℝ = 0) : v = 0 := by
  have hint_zero : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) →
      ∫ p, g p • (v : EuclideanSpace ℝ (Fin 2) → ℝ) p = 0 := by
    intro g hg hgc hgs
    let ψ : 𝓓(UnitSquare, ℝ) := ⟨g, hg, hgc, hgs⟩
    obtain ⟨u, hu⟩ := testFunctionLp_mem_range_advL ψ
    have hinner := hv u
    rw [hu, L2.inner_def] at hinner
    have hcongr : (∫ a in (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪(TauCeti.testFunctionLp (mu := volume) 2 ψ : _ → ℝ) a, (v : _ → ℝ) a⟫_ℝ) =
        ∫ a in (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))),
          (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) a • (v : _ → ℝ) a := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ] with p hp
      simp [hp, smul_eq_mul, mul_comm]
    rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul (w := (v : _ → ℝ)) ψ] at hinner
    exact hinner
  have hae := UnitSquare.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (MeasureTheory.Lp.locallyIntegrableOn v one_le_two) hint_zero
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' UnitSquare.isOpen.measurableSet).2 hae,
    Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))]
    with p hp h0
  rw [hp, h0]
  rfl

/-- The convection operator `advL : TransportInflowH1 →L[ℝ] UnitSquareL2` has dense range. -/
theorem denseRange_advL : DenseRange (advL : TransportInflowH1 → UnitSquareL2) := by
  rw [DenseRange, dense_iff_closure_eq]
  have horth : (LinearMap.range advL.toLinearMap)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ eq_zero_of_inner_advL_eq_zero v fun u ↦ ?_
    exact (Submodule.mem_orthogonal _ v).1 hv (advL u) ⟨u, rfl⟩
  have htop : (LinearMap.range advL.toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using
    congrArg (SetLike.coe : Submodule ℝ UnitSquareL2 → Set UnitSquareL2) htop

/-- The convection operator `advL : TransportInflowH1 →L[ℝ] UnitSquareL2` is surjective
(and hence a bounded linear isomorphism onto `UnitSquareL2`). -/
theorem surjective_advL : Function.Surjective (advL : TransportInflowH1 → UnitSquareL2) := by
  have hanti : AntilipschitzWith (Real.toNNReal (Real.sqrt 5)) advL := by
    refine AddMonoidHomClass.antilipschitz_of_bound advL fun u ↦ ?_
    have h := one_div_sqrt_five_mul_norm_le_norm_advL u
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    rw [Real.coe_toNNReal _ hsqrt5.le]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt5] at h
    linarith
  have hclosed : IsClosed (Set.range (advL : TransportInflowH1 → UnitSquareL2)) :=
    hanti.isClosed_range advL.uniformContinuous
  have htop : Set.range (advL : TransportInflowH1 → UnitSquareL2) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact denseRange_advL.closure_range
  exact Set.range_eq_univ.1 htop

/-! ### Non-vacuity (`Nontrivial TransportInflowH1`) -/

/-- `TransportInflowH1` is nontrivial, witnessed by `(x, y) ↦ x * y`. -/
instance instNontrivial : Nontrivial TransportInflowH1 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 * p 1
  have hφ : ContDiff ℝ 1 φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hleft : ∀ y ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 1 y) = 0 := by
    intro y _
    simp [φ]
  have hbot : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ (EuclideanSpace.single 0 x) = 0 := by
    intro x _
    simp [φ]
  let u := ofContDiff φ hφ hleft hbot
  have hu : u ≠ 0 := by
    intro h0
    have hval0 : valL u = 0 := by rw [h0, map_zero]
    have hae0 : (valL u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict UnitSquare] 0 := by
      simpa [hval0] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))
    have haeφ : (fun p : EuclideanSpace ℝ (Fin 2) ↦ φ p) =ᵐ[volume.restrict UnitSquare] 0 :=
      (valL_ofContDiff_ae φ hφ hleft hbot).symm.trans hae0
    have hp0 : prodToEuclid ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
      change prodToEuclid (1 / 2, 1 / 2) ∈ UnitSquare
      rw [mem_unitSquare_iff, prodToEuclid_apply_zero, prodToEuclid_apply_one]
      norm_num
    have hpos : 0 < volume (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) :=
      UnitSquare.isOpen.measure_pos volume ⟨_, hp0⟩
    have hzero : volume (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
      have hae' : ∀ᵐ p ∂volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))), False := by
        filter_upwards [haeφ, ae_restrict_mem UnitSquare.isOpen.measurableSet] with p hp hmem
        have hmem' := (mem_unitSquare_iff p).1 hmem
        have hmul : 0 < φ p := mul_pos hmem'.1.1 hmem'.2.1
        simp only [Pi.zero_apply] at hp
        linarith
      have hres0 : volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) Set.univ = 0 := by
        simpa using ae_iff.1 hae'
      simpa using hres0
    exact hpos.ne' hzero
  exact ⟨⟨u, 0, hu⟩⟩

end TransportInflowH1

end Papers.arxiv_2211_03627
