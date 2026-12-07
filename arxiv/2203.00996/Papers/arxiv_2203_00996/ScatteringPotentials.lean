module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RetardedLayerPotential.KirchhoffRepresentation
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.Analysis.Sobolev.ComplexW12.ChainRule
public import PaperLib.Analysis.Sobolev.ComplexW12.RadialTrunc
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.Theodorsen

/-!
# Exterior Acoustic Scattering and Time- and Laplace-Domain Single-Layer Potentials

This module formalizes the exterior acoustic wave scattering formulation and the time- and
Laplace-domain single-layer boundary integral potentials and operators from Aldahham and Banjai
(`arXiv:2203.00996v1`, Section 1 and Section 4 introduction). All theorems in this file are proved
under standard Lean axioms, with the three-dimensional Kirchhoff representation specialization
`kirchhoff_representation_exterior_unit_speed` invoking the external boundary-integral theorem
`TauCeti.bambergerHaDuongSayas_retardedSingleLayer` (via
`TauCeti.eq_retardedSingleLayerPotential_of_mem_compl_closure`).

## Main declarations

* **Exterior scattering geometry, `H^1(Ω^+)` carrier, and wave superposition**:
  `exteriorDomain`, `exteriorOpens`, `ExteriorH1`, `ExteriorH1Complex`, `SolvesExteriorWaveIBVP`,
  `totalWave`, `uInc_zero_on_frontier_of_tsupport_subset`, `totalWave_eq_zero_on_frontier`,
  `acousticWaveOp_totalWave`, `totalWave_soundSoft_scattering`.
* **Time-domain fundamental solutions and retarded single-layer potentials (`d = 2, 3`)**:
  `waveFundKernel2D`, `retardedSingleLayer2D`, `retardedSingleLayer2D_eq_zero_of_le_dist`,
  `SolvesRetardedSingleLayerBIE2D`, `retardedSingleLayer3D_unit_eq`,
  `retardedSingleLayer3D_eq_zero_of_causal_le_dist`,
  `kirchhoff_representation_exterior_unit_speed`.
* **Laplace-domain fundamental solutions, exact Laplace bridges, and exponential bounds**:
  `laplaceWaveKernel2D`, `laplaceWaveKernel3D`, `laplace_waveFundKernel2D`,
  `laplace_retardedShift3D`, `norm_exp_mul_laplaceWaveKernel3D`, `laplaceKernelExpBound2D`,
  `norm_exp_mul_laplaceWaveKernel2D_le_of_re_ge`, `norm_exp_mul_laplaceWaveKernel2D_le`,
  `exists_pos_lt_besselK_zero`, `exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D`,
  `not_exists_bound_exp_mul_laplaceWaveKernel2D_re_pos`.
* **Laplace-domain single-layer operators and shifted-half-plane polynomial growth factors**:
  `laplaceSingleLayer2D`, `laplaceSingleLayer3D`, `laplaceSingleLayerBIE2D`,
  `laplaceSingleLayerBIE3D`, `laplaceSingleLayerBIE3D_imagAxis_eq_helmholtzSingleLayerPotential`,
  `bambergerHaDuong_singleLayer_factor_le`, `bambergerHaDuong_singleLayerInv_factor_le`.

## Source correspondence

* `template.tex`:
  * Section 1 (Eqs. (1.1)–(1.4),
    lines 107–143): `exteriorDomain`, `ExteriorH1`, `SolvesExteriorWaveIBVP`, `totalWave`,
    `totalWave_soundSoft_scattering`, `waveFundKernel2D`, `retardedSingleLayer2D`,
    `SolvesRetardedSingleLayerBIE2D`, `retardedSingleLayer3D_unit_eq`,
    `kirchhoff_representation_exterior_unit_speed`.
  * Section 4 intro (Eq. (4.1), lines 259–293): `laplaceWaveKernel2D`,
    `laplaceWaveKernel3D`, `laplace_waveFundKernel2D`, `laplace_retardedShift3D`,
    `norm_exp_mul_laplaceWaveKernel3D`, `norm_exp_mul_laplaceWaveKernel2D_le`,
    `exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D`, `laplaceSingleLayer2D`,
    `laplaceSingleLayer3D`, `laplaceSingleLayerBIE2D`, `laplaceSingleLayerBIE3D`,
    `bambergerHaDuong_singleLayer_factor_le`, `bambergerHaDuong_singleLayerInv_factor_le`.

## Formalization Notes

* In Section 4 (Eq. (4.1), lines 276–279 of `arXiv:2203.00996v1`), the bound
  `|e^{sr} K(s, r)| ≤ C(r)` is stated on the unshifted open half-plane `Re s > 0` with `C(r)`
  independent of `s`. For `d = 3`, `|e^{sr} K(s, r)| = (4 π r)⁻¹` holds identically for all
  `s ∈ ℂ` (`norm_exp_mul_laplaceWaveKernel3D`). For `d = 2`, however,
  `K(s, r) = (2 π)⁻¹ K_0(s r)` diverges logarithmically as `s → 0⁺` along `(0, ∞)`, so no
  `s`-independent constant `C(r)` can bound `|e^{sr} K(s, r)|` across all `Re s > 0`
  (`exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D`,
  `not_exists_bound_exp_mul_laplaceWaveKernel2D_re_pos`). On every shifted half-plane
  `Re s ≥ σ > 0` (the regime used by convolution quadrature contours in Sections 2–6), the uniform
  bound holds with an explicit positive constant `laplaceKernelExpBound2D σ r`
  (`norm_exp_mul_laplaceWaveKernel2D_le`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_00996

/-! ### Section 1: Exterior Acoustic Scattering Problem and Retarded Single-Layer Potentials -/

/-- Exterior domain `Ω^+ = ℝ^d \ closure Ω` of an obstacle `Ω ⊆ ℝ^d`. -/
def exteriorDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (closure Ω)ᶜ

/-- Definitional unfolding of `exteriorDomain`. -/
theorem exteriorDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    exteriorDomain Ω = (closure Ω)ᶜ := by rfl

@[simp, grind =]
theorem mem_exteriorDomain_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ exteriorDomain Ω ↔ x ∉ closure Ω := by rfl

/-- `exteriorDomain Ω` is open for every `Ω ⊆ ℝ^d`. -/
theorem isOpen_exteriorDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsOpen (exteriorDomain Ω) :=
  isClosed_closure.isOpen_compl

/-- `frontier Ω` and `exteriorDomain Ω` are disjoint. -/
theorem disjoint_frontier_exteriorDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Disjoint (frontier Ω) (exteriorDomain Ω) :=
  disjoint_left.mpr fun _ hx hnot ↦ hnot (frontier_subset_closure hx)

/-- Bundled open-set carrier `⟨Ω^+, isOpen_exteriorDomain Ω⟩` in `ℝ^d`. -/
def exteriorOpens {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨exteriorDomain Ω, isOpen_exteriorDomain Ω⟩

@[simp, grind =]
theorem coe_exteriorOpens {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (exteriorOpens Ω : Set (EuclideanSpace ℝ (Fin d))) = exteriorDomain Ω := by rfl

/-- Real first-order Hilbert Sobolev space `H^1(Ω^+) = W^{1, 2}(Ω^+)` on the exterior domain. -/
abbrev ExteriorH1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.W1p volume (exteriorOpens Ω) 2

/-- Complex first-order Hilbert Sobolev space `H^1(Ω^+; ℂ) = W^{1, 2}(Ω^+; ℂ)` on `Ω^+`. -/
abbrev ExteriorH1Complex {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  TauCeti.W12Complex volume (exteriorOpens Ω)

/-- Squared `H^1(Ω^+)` norm identity `‖w‖² = ‖value w‖_{L²(Ω^+)}² + ‖∇w‖_{L²(Ω^+)}²`. -/
theorem exteriorH1_norm_sq_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (w : ExteriorH1 Ω) :
    ‖w‖ ^ 2 = ‖TauCeti.W1p.value w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2 :=
  TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w

/-- For any bounded obstacle `Ω ⊆ ℝ^d` in positive dimension `d ≥ 1`, `exteriorDomain Ω` is
nonempty. -/
theorem exteriorDomain_nonempty_of_isBounded {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) :
    (exteriorDomain Ω).Nonempty := by
  obtain ⟨R, hR⟩ := hΩ_bdd.closure.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨(max R 0 + 1) • e₀, fun hmem ↦ ?_⟩
  have hlt : ‖(max R 0 + 1) • e₀‖ < R := mem_ball_zero_iff.mp (hR hmem)
  rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)] at hlt
  linarith [le_max_left R 0]

/-- Exterior acoustic wave initial-boundary value problem on `[0, T] × Ω^+` with `H^1(Ω^+)`
spatial regularity at each time slice, spatial continuity up to `∂Ω` coupling the exterior field
to its Dirichlet boundary values, classical `C²` temporal and spatial regularity on `Ω^+ × [0, T]`,
unit wave speed `∂_t^2 u - Δ u = 0`, homogeneous initial conditions `u(0) = ∂_t u(0) = 0` on
`Ω^+`, and Dirichlet trace `u = g` on `[0, T] × ∂Ω`. -/
def SolvesExteriorWaveIBVP {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (g u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  0 ≤ T ∧
  (∀ t ∈ Icc 0 T, ∃ w : ExteriorH1 Ω,
    ∀ᵐ x ∂volume.restrict (exteriorDomain Ω), TauCeti.W1p.value w x = u x t) ∧
  (∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦ u x t) (exteriorDomain Ω ∪ frontier Ω)) ∧
  (∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T,
    ContDiffAt ℝ 2 (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
  (∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T, TauCeti.acousticWaveOp 1 u x t = 0) ∧
  (∀ x ∈ exteriorDomain Ω, u x 0 = 0 ∧ deriv (u x) 0 = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t = g x t)

/-- Definitional unfolding of `SolvesExteriorWaveIBVP`. -/
theorem solvesExteriorWaveIBVP_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (g u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    SolvesExteriorWaveIBVP Ω T g u ↔
      0 ≤ T ∧
      (∀ t ∈ Icc 0 T, ∃ w : ExteriorH1 Ω,
        ∀ᵐ x ∂volume.restrict (exteriorDomain Ω), TauCeti.W1p.value w x = u x t) ∧
      (∀ t ∈ Icc 0 T, ContinuousOn (fun x ↦ u x t) (exteriorDomain Ω ∪ frontier Ω)) ∧
      (∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T,
        ContDiffAt ℝ 2 (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
      (∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T, TauCeti.acousticWaveOp 1 u x t = 0) ∧
      (∀ x ∈ exteriorDomain Ω, u x 0 = 0 ∧ deriv (u x) 0 = 0) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t = g x t) := by rfl

/-- Zero field solves `SolvesExteriorWaveIBVP` for zero boundary data and `0 ≤ T`. -/
theorem solvesExteriorWaveIBVP_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ}
    (hT : 0 ≤ T) :
    SolvesExteriorWaveIBVP Ω T (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨hT, fun _ _ ↦ ⟨0, ?_⟩, fun _ _ ↦ continuousOn_const,
    fun _ _ _ _ ↦ ⟨contDiffAt_const, contDiffAt_const⟩,
    fun x _ t _ ↦ TauCeti.acousticWaveOp_zero 1 x t,
    fun _ _ ↦ ⟨rfl, by simp⟩, fun _ _ _ _ ↦ rfl⟩
  rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact MeasureTheory.Lp.coeFn_zero ℝ 2 (volume.restrict (exteriorDomain Ω))

/-- Total acoustic field `u^{\mathrm{tot}}(x, t) = u(x, t) + u^{\mathrm{inc}}(x, t)` formed by
superposing the scattered wave `u` and incident wave `uInc`. -/
def totalWave {E : Type*} (u uInc : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  u x t + uInc x t

/-- Definitional unfolding of `totalWave`. -/
theorem totalWave_def {E : Type*} (u uInc : E → ℝ → ℝ) :
    totalWave u uInc = fun x t ↦ u x t + uInc x t := by rfl

@[simp, grind =]
theorem totalWave_apply {E : Type*} (u uInc : E → ℝ → ℝ) (x : E) (t : ℝ) :
    totalWave u uInc x t = u x t + uInc x t := by rfl

/-- If the initial support of the incident wave lies in `exteriorDomain Ω`, then `uInc(·, 0)`
vanishes identically on `frontier Ω`. -/
theorem uInc_zero_on_frontier_of_tsupport_subset {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {uInc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsupp : tsupport (fun x ↦ uInc x 0) ⊆ exteriorDomain Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω) :
    uInc x 0 = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y ↦ uInc y 0) fun hmem ↦
    (disjoint_frontier_exteriorDomain Ω).le_bot ⟨hx, hsupp hmem⟩

/-- Sound-soft boundary condition: if `u = -uInc` on `frontier Ω` over a time set `S`, then
`totalWave u uInc` vanishes on `frontier Ω × S`. -/
theorem totalWave_eq_zero_on_frontier {E : Type*} [TopologicalSpace E] {Ω : Set E} {S : Set ℝ}
    {u uInc : E → ℝ → ℝ} (hbc : ∀ x ∈ frontier Ω, ∀ t ∈ S, u x t = -uInc x t)
    {x : E} (hx : x ∈ frontier Ω) {t : ℝ} (ht : t ∈ S) :
    totalWave u uInc x t = 0 := by
  rw [totalWave_apply, hbc x hx t ht, neg_add_cancel]

/-- Additivity of `TauCeti.acousticWaveOp` on `totalWave u v` at points of `C²` temporal and
spatial regularity. -/
theorem acousticWaveOp_totalWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) {u v : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hut : ContDiffAt ℝ 2 (u x) t) (hvt : ContDiffAt ℝ 2 (v x) t)
    (hux : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hvx : ContDiffAt ℝ 2 (fun y ↦ v y t) x) :
    TauCeti.acousticWaveOp c (totalWave u v) x t =
      TauCeti.acousticWaveOp c u x t + TauCeti.acousticWaveOp c v x t := by
  have ht_add : iteratedDeriv 2 (totalWave u v x) t =
      iteratedDeriv 2 (u x) t + iteratedDeriv 2 (v x) t := by
    change iteratedDeriv 2 (fun s ↦ u x s + v x s) t = _
    simp only [← InnerProductSpace.laplacian_eq_iteratedDeriv_real]
    exact hut.laplacian_add hvt
  have hx_add : Δ (fun y ↦ totalWave u v y t) x =
      Δ (fun y ↦ u y t) x + Δ (fun y ↦ v y t) x :=
    hux.laplacian_add hvx
  rw [TauCeti.acousticWaveOp_def, TauCeti.acousticWaveOp_def, TauCeti.acousticWaveOp_def,
    ht_add, hx_add]
  ring

/-- Complete sound-soft scattering superposition: if `u` solves `SolvesExteriorWaveIBVP` with
boundary trace `-uInc`, and `uInc` satisfies `acousticWaveOp 1 uInc = 0` on
`exteriorDomain Ω × [0, T]` with `tsupport (uInc · 0) ⊆ exteriorDomain Ω`, `H^1(Ω^+)` time-slices,
spatial continuity on `exteriorDomain Ω ∪ frontier Ω`, and `C²` temporal and spatial regularity on
`exteriorDomain Ω × [0, T]`, then `totalWave u uInc` lies in `H^1(Ω^+)` and is continuous up to
`frontier Ω` at each `t ∈ [0, T]`, satisfies the homogeneous wave equation on
`exteriorDomain Ω × [0, T]`, equals `uInc` at `t = 0` on `exteriorDomain Ω` (while
`uInc · 0 = 0` on `frontier Ω`), and satisfies `u^{\mathrm{tot}}|_{∂Ω} = 0` on `[0, T]`. -/
theorem totalWave_soundSoft_scattering {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u uInc : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu : SolvesExteriorWaveIBVP Ω T (fun x t ↦ -uInc x t) u)
    (huInc_h1 : ∀ t ∈ Icc 0 T, ∃ w : ExteriorH1 Ω,
      ∀ᵐ x ∂volume.restrict (exteriorDomain Ω), TauCeti.W1p.value w x = uInc x t)
    (huInc_cont : ∀ t ∈ Icc 0 T,
      ContinuousOn (fun x ↦ uInc x t) (exteriorDomain Ω ∪ frontier Ω))
    (huInc_pde : ∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T, TauCeti.acousticWaveOp 1 uInc x t = 0)
    (huInc_supp : tsupport (fun x ↦ uInc x 0) ⊆ exteriorDomain Ω)
    (hreg_inc : ∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T,
      ContDiffAt ℝ 2 (uInc x) t ∧ ContDiffAt ℝ 2 (fun y ↦ uInc y t) x) :
    (∀ t ∈ Icc 0 T, ∃ w : ExteriorH1 Ω,
      ∀ᵐ x ∂volume.restrict (exteriorDomain Ω),
        TauCeti.W1p.value w x = totalWave u uInc x t) ∧
    (∀ t ∈ Icc 0 T,
      ContinuousOn (fun x ↦ totalWave u uInc x t) (exteriorDomain Ω ∪ frontier Ω)) ∧
    (∀ x ∈ exteriorDomain Ω, ∀ t ∈ Icc 0 T,
      TauCeti.acousticWaveOp 1 (totalWave u uInc) x t = 0) ∧
    (∀ x ∈ exteriorDomain Ω, totalWave u uInc x 0 = uInc x 0) ∧
    (∀ x ∈ frontier Ω, uInc x 0 = 0) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, totalWave u uInc x t = 0) := by
  obtain ⟨_, hu_h1, hu_cont, hu_reg, hu_pde, hu_ic, hu_bc⟩ := hu
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (hu_cont t ht).add (huInc_cont t ht), fun x hx t ht ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ uInc_zero_on_frontier_of_tsupport_subset huInc_supp hx,
    fun x hx t ht ↦ totalWave_eq_zero_on_frontier hu_bc hx ht⟩
  · obtain ⟨wu, hwu⟩ := hu_h1 t ht
    obtain ⟨wi, hwi⟩ := huInc_h1 t ht
    refine ⟨wu + wi, ?_⟩
    filter_upwards [TauCeti.W1p.value_add_ae wu wi, hwu, hwi] with x hadd hxu hxi
    rw [hadd, Pi.add_apply, hxu, hxi, totalWave_apply]
  · rw [acousticWaveOp_totalWave 1 (hu_reg x hx t ht).1 (hreg_inc x hx t ht).1
      (hu_reg x hx t ht).2 (hreg_inc x hx t ht).2, hu_pde x hx t ht, huInc_pde x hx t ht,
      add_zero]
  · rw [totalWave_apply, (hu_ic x hx).1, zero_add]

/-- Two-dimensional time-domain acoustic fundamental solution
`k(t, r) = H(t - r) / (2 π √(t² - r²))`, vanishing causally for `t ≤ r`. -/
def waveFundKernel2D (t r : ℝ) : ℝ :=
  if r < t then (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹ else 0

/-- Definitional unfolding of `waveFundKernel2D`. -/
theorem waveFundKernel2D_def (t r : ℝ) :
    waveFundKernel2D t r =
      if r < t then (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹ else 0 := by rfl

/-- Causal vanishing of `waveFundKernel2D` before wave arrival (`t ≤ r`). -/
@[simp, grind =]
theorem waveFundKernel2D_of_le {t r : ℝ} (h : t ≤ r) : waveFundKernel2D t r = 0 := by
  rw [waveFundKernel2D_def, ite_eq_right_iff]
  intro hlt
  linarith

/-- Explicit formula for `waveFundKernel2D` inside the strict forward light cone (`r < t`). -/
theorem waveFundKernel2D_of_lt {t r : ℝ} (h : r < t) :
    waveFundKernel2D t r = (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹ := by
  rw [waveFundKernel2D_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- Nonnegativity of `waveFundKernel2D`. -/
theorem waveFundKernel2D_nonneg (t r : ℝ) : 0 ≤ waveFundKernel2D t r := by
  rw [waveFundKernel2D_def]
  split_ifs <;> positivity

/-- Strict positivity of `waveFundKernel2D` inside the forward light cone `0 ≤ r < t`. -/
theorem waveFundKernel2D_pos {t r : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    0 < waveFundKernel2D t r := by
  rw [waveFundKernel2D_of_lt hrt]
  have hsq : 0 < t ^ 2 - r ^ 2 := by nlinarith
  positivity

/-- Two-dimensional retarded single-layer potential
`S(∂_t) φ(t, x) = ∫ τ in (0, t), ∫ y in Γ, k(t - τ, ‖x - y‖) φ(τ, y) dμHE[1](y) dτ`. -/
def retardedSingleLayer2D (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ τ in Ioo 0 t, ∫ y in Γ, waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y ∂μHE[1]

/-- Definitional unfolding of `retardedSingleLayer2D`. -/
theorem retardedSingleLayer2D_def (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    retardedSingleLayer2D Γ φ t x =
      ∫ τ in Ioo 0 t, ∫ y in Γ, waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y ∂μHE[1] := by rfl

@[simp, grind =]
theorem retardedSingleLayer2D_zero (Γ : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    retardedSingleLayer2D Γ (fun _ _ ↦ 0) t x = 0 := by
  simp [retardedSingleLayer2D_def]

/-- `retardedSingleLayer2D` vanishes for `t ≤ 0`. -/
theorem retardedSingleLayer2D_of_nonpos (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    retardedSingleLayer2D Γ φ t x = 0 := by
  rw [retardedSingleLayer2D_def, Ioo_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- Finite propagation speed for `retardedSingleLayer2D`: if `r₀ ≤ ‖x - y‖` for every `y ∈ Γ`,
then `retardedSingleLayer2D Γ φ t x = 0` for all `t ≤ r₀`. -/
theorem retardedSingleLayer2D_eq_zero_of_le_dist {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)} {r₀ t : ℝ}
    (hdist : ∀ y ∈ Γ, r₀ ≤ ‖x - y‖) (ht : t ≤ r₀) :
    retardedSingleLayer2D Γ φ t x = 0 := by
  rw [retardedSingleLayer2D_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [waveFundKernel2D_of_le (by linarith [hτ.1, hdist y hy]), zero_mul]

/-- Two-dimensional retarded single-layer boundary integral equation `V(∂_t) φ = g` on
`[0, T] × ∂Ω` with nested Bochner integrability of the retarded single-layer kernel. -/
def SolvesRetardedSingleLayerBIE2D (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (φ g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 ≤ T ∧
  ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
    (∀ τ ∈ Ioo 0 t,
      IntegrableOn (fun y ↦ waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y) (frontier Ω) μHE[1]) ∧
    IntegrableOn
      (fun τ ↦ ∫ y in frontier Ω, waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y ∂μHE[1]) (Ioo 0 t) ∧
    retardedSingleLayer2D (frontier Ω) φ t x = g t x

/-- Definitional unfolding of `SolvesRetardedSingleLayerBIE2D`. -/
theorem solvesRetardedSingleLayerBIE2D_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ)
    (φ g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    SolvesRetardedSingleLayerBIE2D Ω T φ g ↔
      0 ≤ T ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        (∀ τ ∈ Ioo 0 t,
          IntegrableOn (fun y ↦ waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y) (frontier Ω) μHE[1]) ∧
        IntegrableOn
          (fun τ ↦ ∫ y in frontier Ω, waveFundKernel2D (t - τ) ‖x - y‖ * φ τ y ∂μHE[1]) (Ioo 0 t) ∧
        retardedSingleLayer2D (frontier Ω) φ t x = g t x := by rfl

/-- At unit wave speed `c = 1`, `TauCeti.retardedSingleLayerPotential Ω 1 φ x t` reduces to
Kirchhoff's retarded integral `∫ y in frontier Ω, φ (t - ‖x - y‖) y / (4 π ‖x - y‖) ∂μHE[2]`
obtained by integrating the three-dimensional Dirac kernel `δ(t - τ - ‖x - y‖) / (4 π ‖x - y‖)`
against a causal density `φ`. -/
theorem retardedSingleLayer3D_unit_eq (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TauCeti.retardedSingleLayerPotential Ω 1 φ x t =
      ∫ y in frontier Ω, φ (t - ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) ∂μHE[2] := by
  simp [TauCeti.retardedSingleLayerPotential_def]

/-- Finite propagation speed for the three-dimensional Kirchhoff retarded single-layer potential:
if `φ` vanishes for `τ ≤ 0` on `frontier Ω` and `r₀ ≤ ‖x - y‖` for all `y ∈ frontier Ω`, then
`TauCeti.retardedSingleLayerPotential Ω 1 φ x t = 0` for all `t ≤ r₀`. -/
theorem retardedSingleLayer3D_eq_zero_of_causal_le_dist
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcausal : ∀ τ ≤ 0, ∀ y ∈ frontier Ω, φ τ y = 0)
    {x : EuclideanSpace ℝ (Fin 3)} {r₀ t : ℝ}
    (hdist : ∀ y ∈ frontier Ω, r₀ ≤ ‖x - y‖) (ht : t ≤ r₀) :
    TauCeti.retardedSingleLayerPotential Ω 1 φ x t = 0 := by
  rw [retardedSingleLayer3D_unit_eq]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [hcausal (t - ‖x - y‖) (by linarith [hdist y hy]) y hy, zero_div]

/-- Three-dimensional Kirchhoff single-layer recovery on `exteriorDomain Ω` at unit wave speed
`c = 1`: on any nonempty bounded Lipschitz obstacle `Ω ⊂ ℝ³` with connected exterior `Ω^+`, every
causal classical exterior wave solution `u` with sound-soft trace `-uInc` is recovered throughout
`exteriorDomain Ω` from any continuous causal density `φ` solving
`TauCeti.SolvesRetardedSingleLayerBIE Ω 1 φ uInc`. -/
theorem kirchhoff_representation_exterior_unit_speed
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (hΩ_ext : IsConnected (exteriorDomain Ω))
    {uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : TauCeti.IsCausalExteriorWaveSolution Ω 1 uInc u)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (univ ×ˢ frontier Ω))
    (hφ_causal : ∃ t₁ : ℝ, ∀ t ≤ t₁, ∀ y ∈ frontier Ω, φ t y = 0)
    (hφ_bie : TauCeti.SolvesRetardedSingleLayerBIE Ω 1 φ uInc)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ exteriorDomain Ω) (t : ℝ) :
    u x t = ∫ y in frontier Ω, φ (t - ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) ∂μHE[2] := by
  rw [← retardedSingleLayer3D_unit_eq]
  exact TauCeti.eq_retardedSingleLayerPotential_of_mem_compl_closure
    hΩ_ne hΩ_bdd hΩ_lip hΩ_ext zero_lt_one hu hφ_cont hφ_causal hφ_bie hx t

/-! ### Section 4 (Intro): Laplace-Domain Kernels, Exact Laplace Bridges, and Bounds -/

/-- Two-dimensional Laplace-domain wave fundamental solution `K(s, r) = (2 π)⁻¹ K_0(s r)`. -/
def laplaceWaveKernel2D (s : ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * Complex.besselK 0 (s * (r : ℂ))

/-- Definitional unfolding of `laplaceWaveKernel2D`. -/
theorem laplaceWaveKernel2D_def (s : ℂ) (r : ℝ) :
    laplaceWaveKernel2D s r = (2 * Real.pi : ℂ)⁻¹ * Complex.besselK 0 (s * (r : ℂ)) := by rfl

/-- Three-dimensional Laplace-domain wave fundamental solution `K(s, r) = exp (-s r) / (4 π r)`. -/
def laplaceWaveKernel3D (s : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-s * (r : ℂ)) / (4 * Real.pi * (r : ℂ))

/-- Definitional unfolding of `laplaceWaveKernel3D`. -/
theorem laplaceWaveKernel3D_def (s : ℂ) (r : ℝ) :
    laplaceWaveKernel3D s r = Complex.exp (-s * (r : ℂ)) / (4 * Real.pi * (r : ℂ)) := by rfl

@[simp, grind =]
theorem laplaceWaveKernel3D_zero_right (s : ℂ) : laplaceWaveKernel3D s 0 = 0 := by
  simp [laplaceWaveKernel3D_def]

/-- Nonvanishing of `laplaceWaveKernel2D s r` for `0 < s.re` and `0 < r`. -/
theorem laplaceWaveKernel2D_ne_zero {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    laplaceWaveKernel2D s r ≠ 0 := by
  rw [laplaceWaveKernel2D_def]
  refine mul_ne_zero
    (inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
  exact Complex.besselK_zero_ne_zero (by simpa [Complex.mul_re] using mul_pos hs hr)

/-- At purely imaginary Laplace parameter `s = i ξ`, `laplaceWaveKernel3D (i ξ) ‖x - y‖` agrees
with the outgoing Helmholtz kernel `TauCeti.outgoingHelmholtzKernel 1 x y ξ`. -/
theorem laplaceWaveKernel3D_imagAxis_eq_outgoingHelmholtzKernel
    (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    laplaceWaveKernel3D (Complex.I * (ξ : ℂ)) ‖x - y‖ =
      TauCeti.outgoingHelmholtzKernel 1 x y ξ := by
  rw [laplaceWaveKernel3D_def, TauCeti.outgoingHelmholtzKernel_def, div_one]
  push_cast
  ring_nf

private lemma image_neg_mul_Iio_neg_one {r : ℝ} (hr : 0 < r) :
    (fun z : ℝ ↦ -r * z) '' Iio (-1 : ℝ) = Ioi r := by
  ext t
  simp only [mem_image, mem_Iio, mem_Ioi]
  refine ⟨fun ⟨z, hz, htz⟩ ↦ by nlinarith, fun ht ↦ ⟨-t / r, ?_, by field_simp [hr.ne']⟩⟩
  rw [div_lt_iff₀ hr]; linarith

private lemma injOn_neg_mul {r : ℝ} (hr : 0 < r) :
    InjOn (fun z : ℝ ↦ -r * z) (Iio (-1 : ℝ)) :=
  fun _ _ _ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') h

private lemma hasDerivWithinAt_neg_mul (r z : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ -r * u) (-r) (Iio (-1 : ℝ)) z := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (-r)).hasDerivWithinAt

private lemma neg_mul_waveFundKernel2D_integrand (s : ℂ) {r z : ℝ} (hr : 0 < r) (hz : z < -1) :
    |-r| • (Complex.exp (-s * ((-r * z : ℝ) : ℂ)) * (waveFundKernel2D (-r * z) r : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ *
        (Complex.exp ((s * (r : ℂ)) * (z : ℂ)) / (Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  have ht_gt : r < -r * z := by nlinarith
  have hsqrt : Real.sqrt ((-r * z) ^ 2 - r ^ 2) = r * Real.sqrt (z ^ 2 - 1) := by
    rw [show (-r * z) ^ 2 - r ^ 2 = r ^ 2 * (z ^ 2 - 1) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [abs_neg, abs_of_pos hr, Complex.real_smul, waveFundKernel2D_of_lt ht_gt, hsqrt]
  push_cast
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show -s * (-(r : ℂ) * (z : ℂ)) = s * (r : ℂ) * (z : ℂ) by ring]
  field_simp [hrC, Real.pi_ne_zero]

/-- Integrability of `t ↦ exp (-s t) * waveFundKernel2D t r` on `(0, ∞)` for `0 < r`, `0 < s.re`. -/
theorem integrableOn_laplace_waveFundKernel2D {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ))
      (Ioi (0 : ℝ)) := by
  have hsr : 0 < (s * (r : ℂ)).re := by simpa [Complex.mul_re] using mul_pos hs hr
  have hwu := (Complex.besselK_zero_eq_integral_lt_neg_one hsr).1.const_mul (2 * Real.pi : ℂ)⁻¹
  have hIoi_r : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ)) (Ioi r) := by
    rw [← image_neg_mul_Iio_neg_one hr,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio
        (fun z _ ↦ hasDerivWithinAt_neg_mul r z) (injOn_neg_mul hr)]
    exact IntegrableOn.congr_fun hwu
      (fun z hz ↦ (neg_mul_waveFundKernel2D_integrand s hr hz).symm) measurableSet_Iio
  have hIoc : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ)) (Ioc 0 r) := by
    refine (integrableOn_zero (s := Ioc 0 r)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [waveFundKernel2D_of_le ht.2, Complex.ofReal_zero, mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  exact hIoc.union hIoi_r

/-- **Exact 2D Laplace-Transform Bridge**: for every distance `r > 0` and Laplace parameter `s ∈ ℂ`
with `0 < s.re`, the Laplace transform on `(0, ∞)` of `t ↦ waveFundKernel2D t r` equals
`laplaceWaveKernel2D s r = (2 π)⁻¹ K_0(s r)`. -/
theorem laplace_waveFundKernel2D {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ)) =
      laplaceWaveKernel2D s r := by
  have hsr : 0 < (s * (r : ℂ)).re := by simpa [Complex.mul_re] using mul_pos hs hr
  have hsplit : (Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ)) =
      (Ioi r).indicator
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (waveFundKernel2D t r : ℂ)) := by
    ext t
    by_cases htr : r < t
    · rw [indicator_of_mem (hr.trans htr), indicator_of_mem htr]
    · by_cases ht0 : 0 < t
      · rw [indicator_of_mem ht0, indicator_of_notMem htr,
          waveFundKernel2D_of_le (not_lt.mp htr), Complex.ofReal_zero, mul_zero]
      · rw [indicator_of_notMem ht0, indicator_of_notMem htr]
  rw [← integral_indicator measurableSet_Ioi, hsplit, integral_indicator measurableSet_Ioi,
    ← image_neg_mul_Iio_neg_one hr,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
      (fun z _ ↦ hasDerivWithinAt_neg_mul r z) (injOn_neg_mul hr),
    laplaceWaveKernel2D_def, (Complex.besselK_zero_eq_integral_lt_neg_one hsr).2,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iio fun z hz ↦
    neg_mul_waveFundKernel2D_integrand s hr hz

/-- **Exact 3D Laplace-Transform Bridge**: for every `r > 0`, `s ∈ ℂ`, and causal signal
`g : ℝ → ℂ` vanishing on `(-∞, 0]`, the Laplace transform on `(0, ∞)` of `t ↦ g(t - r) / (4 π r)`
equals `laplaceWaveKernel3D s r * ∫ τ in (0, ∞), exp (-s τ) g(τ)`. -/
theorem laplace_retardedShift3D (s : ℂ) {r : ℝ} (hr : 0 < r) {g : ℝ → ℂ}
    (hcausal : ∀ τ ≤ 0, g τ = 0) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (g (t - r) / (4 * Real.pi * (r : ℂ)))) =
      laplaceWaveKernel3D s r * ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * g τ := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (g (t - r) / (4 * Real.pi * (r : ℂ)))
  have hind : (Ioi (0 : ℝ)).indicator F = (Ioi r).indicator F := by
    ext t
    by_cases htr : r < t
    · rw [indicator_of_mem (hr.trans htr), indicator_of_mem htr]
    · by_cases ht0 : 0 < t
      · rw [indicator_of_mem ht0, indicator_of_notMem htr]
        dsimp only [F]
        rw [hcausal (t - r) (by linarith [not_lt.mp htr]), zero_div, mul_zero]
      · rw [indicator_of_notMem ht0, indicator_of_notMem htr]
  have hshift : ∀ τ : ℝ, (Ioi r).indicator F (τ + r) =
      (Ioi (0 : ℝ)).indicator
        (fun u ↦ laplaceWaveKernel3D s r * (Complex.exp (-s * (u : ℂ)) * g u)) τ := by
    intro τ
    by_cases hτ : 0 < τ
    · rw [indicator_of_mem (by linarith : r < τ + r), indicator_of_mem hτ]
      dsimp only [F]
      rw [laplaceWaveKernel3D_def, add_sub_cancel_right,
        show -s * ((τ + r : ℝ) : ℂ) = (-s * (r : ℂ)) + (-s * (τ : ℂ)) by push_cast; ring,
        Complex.exp_add]
      ring
    · rw [indicator_of_notMem (by linarith : ¬ r < τ + r), indicator_of_notMem hτ]
  calc (∫ t in Ioi (0 : ℝ), F t)
      = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator F t := (integral_indicator measurableSet_Ioi).symm
    _ = ∫ t : ℝ, (Ioi r).indicator F t := by rw [hind]
    _ = ∫ τ : ℝ, (Ioi r).indicator F (τ + r) :=
          (integral_add_right_eq_self (fun t ↦ (Ioi r).indicator F t) r).symm
    _ = ∫ τ : ℝ, (Ioi (0 : ℝ)).indicator
          (fun u ↦ laplaceWaveKernel3D s r * (Complex.exp (-s * (u : ℂ)) * g u)) τ := by
          simp_rw [hshift]
    _ = ∫ τ in Ioi (0 : ℝ), laplaceWaveKernel3D s r * (Complex.exp (-s * (τ : ℂ)) * g τ) :=
          integral_indicator measurableSet_Ioi
    _ = laplaceWaveKernel3D s r * ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * g τ :=
          integral_const_mul _ _

/-- Exact algebraic cancellation `exp (s r) * laplaceWaveKernel3D s r = (4 π r)⁻¹`. -/
theorem exp_mul_laplaceWaveKernel3D (s : ℂ) (r : ℝ) :
    Complex.exp (s * (r : ℂ)) * laplaceWaveKernel3D s r = ((4 * Real.pi * r : ℝ) : ℂ)⁻¹ := by
  rw [laplaceWaveKernel3D_def, mul_div_assoc', ← Complex.exp_add,
    show s * (r : ℂ) + -s * (r : ℂ) = 0 by ring, Complex.exp_zero, one_div]
  push_cast; rfl

/-- **Exact 3D Exponential Kernel Identity**: for every `r > 0` and every `s ∈ ℂ`,
`‖exp (s r) * laplaceWaveKernel3D s r‖ = (4 π r)⁻¹`. -/
@[grind =]
theorem norm_exp_mul_laplaceWaveKernel3D (s : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖Complex.exp (s * (r : ℂ)) * laplaceWaveKernel3D s r‖ = (4 * Real.pi * r)⁻¹ := by
  rw [exp_mul_laplaceWaveKernel3D s r, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma exp_mul_besselK_zero_le_of_ge {x₀ x : ℝ} (hx₀ : 0 < x₀) (hxx₀ : x₀ ≤ x) :
    Real.exp x * Real.besselK 0 x ≤
      max (Real.sqrt (Real.pi / 2)) (Real.exp 1 * Real.besselK 0 x₀) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have hpi : Real.pi / (2 * x) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
    have hK := (Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx_pos).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpi) (Real.exp_pos _).le)
    have hprod : Real.exp x * Real.besselK 0 x ≤ Real.sqrt (Real.pi / 2) := by
      calc Real.exp x * Real.besselK 0 x
          ≤ Real.exp x * (Real.sqrt (Real.pi / 2) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hK (Real.exp_pos x).le
        _ = Real.sqrt (Real.pi / 2) * (Real.exp x * Real.exp (-x)) := by ring
        _ = Real.sqrt (Real.pi / 2) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact hprod.trans (le_max_left _ _)
  · exact (mul_le_mul (Real.exp_le_exp.mpr hx1.le) (Real.besselK_anti_right 0 hx₀ hxx₀)
      (Real.besselK_pos 0 (hx₀.trans_le hxx₀)).le (Real.exp_pos 1).le).trans (le_max_right _ _)

/-- Explicit positive constant `(2 π)⁻¹ max √(π / 2) (e K_0(σ r))` bounding
`‖exp (s r) * laplaceWaveKernel2D s r‖` uniformly on the shifted half-plane `σ ≤ s.re`. -/
def laplaceKernelExpBound2D (σ r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * max (Real.sqrt (Real.pi / 2)) (Real.exp 1 * Real.besselK 0 (σ * r))

/-- Definitional unfolding of `laplaceKernelExpBound2D`. -/
theorem laplaceKernelExpBound2D_def (σ r : ℝ) :
    laplaceKernelExpBound2D σ r =
      (2 * Real.pi)⁻¹ *
        max (Real.sqrt (Real.pi / 2)) (Real.exp 1 * Real.besselK 0 (σ * r)) := by rfl

/-- `laplaceKernelExpBound2D σ r` is strictly positive for all `σ, r : ℝ`. -/
theorem laplaceKernelExpBound2D_pos (σ r : ℝ) : 0 < laplaceKernelExpBound2D σ r := by
  rw [laplaceKernelExpBound2D_def]
  exact mul_pos (inv_pos.mpr (by positivity))
    (lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _))

/-- **Shifted-Half-Plane 2D Exponential Kernel Bound (Two-Distance Form)**: for `0 < r₀ ≤ r`,
`0 < σ`, and `s ∈ ℂ` with `σ ≤ s.re`,
`‖exp (s r₀) * laplaceWaveKernel2D s r‖ ≤ laplaceKernelExpBound2D σ r₀`. -/
theorem norm_exp_mul_laplaceWaveKernel2D_le_of_re_ge {σ r₀ r : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀)
    (hrr : r₀ ≤ r) {s : ℂ} (hs : σ ≤ s.re) :
    ‖Complex.exp (s * (r₀ : ℂ)) * laplaceWaveKernel2D s r‖ ≤ laplaceKernelExpBound2D σ r₀ := by
  have hs_pos : 0 < s.re := hσ.trans_le hs
  have hre_r : (s * (r : ℂ)).re = s.re * r := by simp
  have hre_r₀ : (s * (r₀ : ℂ)).re = s.re * r₀ := by simp
  rw [laplaceWaveKernel2D_def, norm_mul, norm_mul, Complex.norm_exp, hre_r₀, norm_inv,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h1 : Real.exp (s.re * r₀) * ‖Complex.besselK 0 (s * (r : ℂ))‖ ≤
      Real.exp (s.re * r) * Real.besselK 0 (s.re * r) :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrr hs_pos.le))
      (hre_r ▸ Complex.norm_besselK_le 0 (s * (r : ℂ))) (norm_nonneg _) (Real.exp_pos _).le
  have h2 := exp_mul_besselK_zero_le_of_ge (mul_pos hσ hr₀) (mul_le_mul hs hrr hr₀.le hs_pos.le)
  rw [laplaceKernelExpBound2D_def]
  calc Real.exp (s.re * r₀) * ((2 * Real.pi)⁻¹ * ‖Complex.besselK 0 (s * (r : ℂ))‖)
      = (2 * Real.pi)⁻¹ * (Real.exp (s.re * r₀) * ‖Complex.besselK 0 (s * (r : ℂ))‖) := by ring
    _ ≤ (2 * Real.pi)⁻¹ *
          max (Real.sqrt (Real.pi / 2)) (Real.exp 1 * Real.besselK 0 (σ * r₀)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-- **Repaired 2D Exponential Kernel Bound**: for every `r > 0`, `σ > 0`, and `s ∈ ℂ` with
`σ ≤ s.re`, `‖exp (s r) * laplaceWaveKernel2D s r‖ ≤ laplaceKernelExpBound2D σ r`. -/
theorem norm_exp_mul_laplaceWaveKernel2D_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {s : ℂ} (hs : σ ≤ s.re) :
    ‖Complex.exp (s * (r : ℂ)) * laplaceWaveKernel2D s r‖ ≤ laplaceKernelExpBound2D σ r :=
  norm_exp_mul_laplaceWaveKernel2D_le_of_re_ge hσ hr le_rfl hs

/-- Logarithmic small-argument divergence of `Real.besselK 0`: for every real threshold `B`, there
exists `x > 0` such that `B < Real.besselK 0 x`. -/
theorem exists_pos_lt_besselK_zero (B : ℝ) :
    ∃ x : ℝ, 0 < x ∧ B < Real.besselK 0 x := by
  let M : ℝ := max B 0 + 1
  let T : ℝ := max 1 (Real.exp (1 / 2) * M)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x : ℝ := (2 * Real.cosh T)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr (mul_pos zero_lt_two (Real.cosh_pos T))
  refine ⟨x, hx_pos, ?_⟩
  have hlower_K : T * Real.exp (-(1 / 2 : ℝ)) ≤ Real.besselK 0 x := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-(1 / 2 : ℝ))) (Ioc 0 T) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (0 * t))
        (Ioc 0 T) :=
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx_pos).mono_set Ioc_subset_Ioi_self
    have hmono : (∫ _ in Ioc (0 : ℝ) T, Real.exp (-(1 / 2 : ℝ))) ≤
        ∫ t in Ioc (0 : ℝ) T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t) := by
      refine setIntegral_mono_on hconst hf measurableSet_Ioc fun t ht ↦ ?_
      have hcosh_le : Real.cosh t ≤ Real.cosh T := by
        rw [Real.cosh_eq, Real.cosh_eq]
        have h1 : 0 ≤ Real.exp T - Real.exp t := sub_nonneg.mpr (Real.exp_le_exp.mpr ht.2)
        have h2 : 0 ≤ 1 - Real.exp (-T) * Real.exp (-t) := by
          have heT : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hT_pos])
          have het : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          nlinarith [Real.exp_pos (-t)]
        have hpT : Real.exp T * Real.exp (-T) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpt : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hid : (Real.exp T + Real.exp (-T)) - (Real.exp t + Real.exp (-t)) =
            (Real.exp T - Real.exp t) * (1 - Real.exp (-T) * Real.exp (-t)) := by
          linear_combination Real.exp (-t) * hpT - Real.exp (-T) * hpt
        linarith [mul_nonneg h1 h2]
      have hxT : x * Real.cosh t ≤ 1 / 2 := by
        calc x * Real.cosh t ≤ x * Real.cosh T := mul_le_mul_of_nonneg_left hcosh_le hx_pos.le
          _ = 1 / 2 := by dsimp [x]; field_simp [(Real.cosh_pos T).ne']
      simp only [zero_mul, Real.cosh_zero, mul_one]
      exact Real.exp_le_exp.mpr (by linarith)
    have hset : (∫ t in Ioc (0 : ℝ) T, Real.exp (-x * Real.cosh t) * Real.cosh (0 * t)) ≤
        Real.besselK 0 x := by
      rw [Real.besselK_def]
      exact setIntegral_mono_set (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx_pos)
        (ae_of_all _ fun t ↦ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le)
        Ioc_subset_Ioi_self.eventuallySubset
    have heval : (∫ _ in Ioc (0 : ℝ) T, Real.exp (-(1 / 2 : ℝ))) =
        T * Real.exp (-(1 / 2 : ℝ)) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero, smul_eq_mul]
    exact heval ▸ hmono.trans hset
  have hT_ge : Real.exp (1 / 2) * M ≤ T := le_max_right _ _
  have hM_le : M ≤ T * Real.exp (-(1 / 2 : ℝ)) := by
    calc M = (Real.exp (1 / 2) * M) * Real.exp (-(1 / 2 : ℝ)) := by
          rw [mul_comm (Real.exp (1 / 2)) M, mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ T * Real.exp (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hT_ge (Real.exp_pos _).le
  have hB_lt : B < M := by dsimp [M]; linarith [le_max_left B 0]
  exact hB_lt.trans_le (hM_le.trans hlower_K)

/-- **Counterexample to the Unshifted 2D Bound on `{0 < s.re}`**: for every `r > 0` and every real
constant `C`, there exists `s ∈ ℂ` with `0 < s.re` such that
`C < ‖exp (s r) * laplaceWaveKernel2D s r‖`. -/
theorem exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ s : ℂ, 0 < s.re ∧ C < ‖Complex.exp (s * (r : ℂ)) * laplaceWaveKernel2D s r‖ := by
  let M : ℝ := max C 0 + 1
  obtain ⟨x, hx_pos, hxK⟩ := exists_pos_lt_besselK_zero (2 * Real.pi * M)
  refine ⟨((x / r : ℝ) : ℂ), by simpa using div_pos hx_pos hr, ?_⟩
  have hsr : (((x / r : ℝ) : ℂ)) * (r : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ x hr.ne']
  rw [laplaceWaveKernel2D_def, hsr, Complex.besselK_ofReal, ← Complex.ofReal_exp, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos x).le, norm_inv,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (Real.besselK_pos 0 hx_pos).le]
  have hexp_ge : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx_pos.le
  have hM_lt : M < (2 * Real.pi)⁻¹ * Real.besselK 0 x := by
    calc M = (2 * Real.pi)⁻¹ * (2 * Real.pi * M) := by field_simp [Real.pi_ne_zero]
      _ < (2 * Real.pi)⁻¹ * Real.besselK 0 x :=
          mul_lt_mul_of_pos_left hxK (by positivity)
  have hprod : (2 * Real.pi)⁻¹ * Real.besselK 0 x ≤
      Real.exp x * ((2 * Real.pi)⁻¹ * Real.besselK 0 x) :=
    le_mul_of_one_le_left (by positivity [Real.besselK_pos 0 hx_pos]) hexp_ge
  have hC_lt : C < M := by dsimp [M]; linarith [le_max_left C 0]
  exact (hC_lt.trans hM_lt).trans_le hprod

/-- Negated form of `exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D`: for `r > 0`, there is no
real constant `C` bounding `‖exp (s r) * laplaceWaveKernel2D s r‖` across all `0 < s.re`. -/
theorem not_exists_bound_exp_mul_laplaceWaveKernel2D_re_pos {r : ℝ} (hr : 0 < r) :
    ¬ ∃ C : ℝ, ∀ s : ℂ, 0 < s.re →
      ‖Complex.exp (s * (r : ℂ)) * laplaceWaveKernel2D s r‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨s, hs, hgt⟩ := exists_re_pos_lt_norm_exp_mul_laplaceWaveKernel2D hr C
  linarith [hC s hs]

/-- Two-dimensional Laplace-domain single-layer potential
`S(s) φ(x) = ∫ y in Γ, laplaceWaveKernel2D s ‖x - y‖ * φ y ∂μHE[1]`. -/
def laplaceSingleLayer2D (Γ : Set (EuclideanSpace ℝ (Fin 2))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ y in Γ, laplaceWaveKernel2D s ‖x - y‖ * φ y ∂μHE[1]

/-- Definitional unfolding of `laplaceSingleLayer2D`. -/
theorem laplaceSingleLayer2D_def (Γ : Set (EuclideanSpace ℝ (Fin 2))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceSingleLayer2D Γ s φ x =
      ∫ y in Γ, laplaceWaveKernel2D s ‖x - y‖ * φ y ∂μHE[1] := by rfl

@[simp, grind =]
theorem laplaceSingleLayer2D_zero (Γ : Set (EuclideanSpace ℝ (Fin 2))) (s : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceSingleLayer2D Γ s (fun _ ↦ 0) x = 0 := by
  simp [laplaceSingleLayer2D_def]

/-- Three-dimensional Laplace-domain single-layer potential
`S(s) φ(x) = ∫ y in Γ, laplaceWaveKernel3D s ‖x - y‖ * φ y ∂μHE[2]`. -/
def laplaceSingleLayer3D (Γ : Set (EuclideanSpace ℝ (Fin 3))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y in Γ, laplaceWaveKernel3D s ‖x - y‖ * φ y ∂μHE[2]

/-- Definitional unfolding of `laplaceSingleLayer3D`. -/
theorem laplaceSingleLayer3D_def (Γ : Set (EuclideanSpace ℝ (Fin 3))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer3D Γ s φ x =
      ∫ y in Γ, laplaceWaveKernel3D s ‖x - y‖ * φ y ∂μHE[2] := by rfl

@[simp, grind =]
theorem laplaceSingleLayer3D_zero (Γ : Set (EuclideanSpace ℝ (Fin 3))) (s : ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayer3D Γ s (fun _ ↦ 0) x = 0 := by
  simp [laplaceSingleLayer3D_def]

/-- Two-dimensional Laplace-domain single-layer boundary integral operator `V(s) φ` on `∂Ω`. -/
def laplaceSingleLayerBIE2D (Ω : Set (EuclideanSpace ℝ (Fin 2))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  laplaceSingleLayer2D (frontier Ω) s φ x

/-- Definitional unfolding of `laplaceSingleLayerBIE2D`. -/
theorem laplaceSingleLayerBIE2D_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceSingleLayerBIE2D Ω s φ x =
      ∫ y in frontier Ω, laplaceWaveKernel2D s ‖x - y‖ * φ y ∂μHE[1] := by rfl

/-- Three-dimensional Laplace-domain single-layer boundary integral operator `V(s) φ` on `∂Ω`. -/
def laplaceSingleLayerBIE3D (Ω : Set (EuclideanSpace ℝ (Fin 3))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  laplaceSingleLayer3D (frontier Ω) s φ x

/-- Definitional unfolding of `laplaceSingleLayerBIE3D`. -/
theorem laplaceSingleLayerBIE3D_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (s : ℂ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayerBIE3D Ω s φ x =
      ∫ y in frontier Ω, laplaceWaveKernel3D s ‖x - y‖ * φ y ∂μHE[2] := by rfl

/-- Compatibility of `laplaceSingleLayerBIE3D` along `s = i ξ` with
`TauCeti.helmholtzSingleLayerPotential` at unit wave speed `c = 1`. -/
theorem laplaceSingleLayerBIE3D_imagAxis_eq_helmholtzSingleLayerPotential
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ξ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceSingleLayerBIE3D Ω (Complex.I * (ξ : ℂ)) φ x =
      TauCeti.helmholtzSingleLayerPotential Ω 1 ξ φ x := by
  simp_rw [laplaceSingleLayerBIE3D_def, TauCeti.helmholtzSingleLayerPotential_def,
    laplaceWaveKernel3D_imagAxis_eq_outgoingHelmholtzKernel]

/-- Shifted-half-plane polynomial growth bound for the single-layer mapping factor: for `0 < σ` and
`s ∈ ℂ` with `σ ≤ s.re`, the right-half-plane factor `max 1 (‖s‖ ^ (-2 : ℝ)) * (‖s‖ / s.re)` is
bounded by `(max 1 (σ ^ (-2 : ℝ)) / σ) * ‖s‖ ^ (1 : ℝ)` with strictly positive prefactor. -/
theorem bambergerHaDuong_singleLayer_factor_le {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    0 < max 1 (σ ^ (-2 : ℝ)) / σ ∧
    max 1 (‖s‖ ^ (-2 : ℝ)) * (‖s‖ / s.re) ≤
      (max 1 (σ ^ (-2 : ℝ)) / σ) * ‖s‖ ^ (1 : ℝ) := by
  have hs_re : 0 < s.re := hσ.trans_le hs
  have hnorm : σ ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hrpow : ‖s‖ ^ (-2 : ℝ) ≤ σ ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hσ hnorm (by norm_num)
  have hmax : max 1 (‖s‖ ^ (-2 : ℝ)) ≤ max 1 (σ ^ (-2 : ℝ)) := max_le_max_left 1 hrpow
  have hdiv : ‖s‖ / s.re ≤ ‖s‖ / σ :=
    div_le_div_of_nonneg_left (norm_nonneg s) hσ hs
  refine ⟨div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hσ, ?_⟩
  calc max 1 (‖s‖ ^ (-2 : ℝ)) * (‖s‖ / s.re)
      ≤ max 1 (σ ^ (-2 : ℝ)) * (‖s‖ / σ) :=
        mul_le_mul hmax hdiv (div_nonneg (norm_nonneg s) hs_re.le)
          (le_trans zero_le_one (le_max_left _ _))
    _ = (max 1 (σ ^ (-2 : ℝ)) / σ) * ‖s‖ ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        ring

/-- Shifted-half-plane polynomial growth bound for the inverse single-layer mapping factor: for
`0 < σ` and `s ∈ ℂ` with `σ ≤ s.re`, the right-half-plane factor
`max 1 (‖s‖ ^ (-1 : ℝ)) * (‖s‖ ^ 2 / s.re)` is bounded by
`(max 1 (σ ^ (-1 : ℝ)) / σ) * ‖s‖ ^ (2 : ℝ)` with strictly positive prefactor. -/
theorem bambergerHaDuong_singleLayerInv_factor_le {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    0 < max 1 (σ ^ (-1 : ℝ)) / σ ∧
    max 1 (‖s‖ ^ (-1 : ℝ)) * (‖s‖ ^ 2 / s.re) ≤
      (max 1 (σ ^ (-1 : ℝ)) / σ) * ‖s‖ ^ (2 : ℝ) := by
  have hs_re : 0 < s.re := hσ.trans_le hs
  have hnorm : σ ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hrpow : ‖s‖ ^ (-1 : ℝ) ≤ σ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hσ hnorm (by norm_num)
  have hmax : max 1 (‖s‖ ^ (-1 : ℝ)) ≤ max 1 (σ ^ (-1 : ℝ)) := max_le_max_left 1 hrpow
  have hdiv : ‖s‖ ^ 2 / s.re ≤ ‖s‖ ^ 2 / σ :=
    div_le_div_of_nonneg_left (sq_nonneg ‖s‖) hσ hs
  refine ⟨div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hσ, ?_⟩
  calc max 1 (‖s‖ ^ (-1 : ℝ)) * (‖s‖ ^ 2 / s.re)
      ≤ max 1 (σ ^ (-1 : ℝ)) * (‖s‖ ^ 2 / σ) :=
        mul_le_mul hmax hdiv (div_nonneg (sq_nonneg ‖s‖) hs_re.le)
          (le_trans zero_le_one (le_max_left _ _))
    _ = (max 1 (σ ^ (-1 : ℝ)) / σ) * ‖s‖ ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        ring

end Papers.arxiv_2203_00996

end
