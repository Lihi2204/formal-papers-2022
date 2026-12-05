module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.ContinuousMHD
public import Papers.arxiv_2209_02853.Stability

import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.Gradient

/-!
# Efficient Crank–Nicolson GPAV Ensemble Implementation and Positivity

Formalization of Section 4.1 ("Crank–Nicolson") of John Carter, Daozhi Han, and Nan Jiang,
*"Second Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
Equations"* (`arXiv:2209.02853`) under standard Lean axioms.

## Main declarations
- Strong-form splitting (`Algorithm 5`, `\ref{effAlgCN}`): `IsEffAlgoCNSubproblem1`,
  `IsEffAlgoCNSubproblem2`, `inhomog_dirichlet_superposition`, `effAlgCN_superposition_equiv`,
  `effAlgCN_superposition_forward`, `isAlgoCNStep_of_effAlgCN`.
- Weak Galerkin mixed formulation & shared-operator Brezzi well-posedness:
  `galerkinDivPressureBilin`, `galerkinDivPressureBilin_flip_satisfiesInfSupWith_of_poincare`,
  `galerkinDivPressureBilin_flip_satisfiesInfSupWith`, `galerkinL2BilinL`, `galerkinGradBilinL`,
  `galerkinTemamDualL`, `isCoercive_galerkinL2Grad`, `effCNVelocityBilin`, `effCNMagneticBilin`,
  `effCNVelocityBilin_coercive`, `effCNMagneticBilin_coercive`, `IsWeakEffAlgoCNSubproblem1`,
  `IsWeakEffAlgoCNSubproblem2`, `existsUnique_galerkinSaddleSingle`,
  `existsUnique_galerkinSaddlePair`, `existsUnique_weakEffAlgoCNSubproblem1`,
  `existsUnique_weakEffAlgoCNSubproblem2`.
- Scalar updates, positivity (`Theorem 4.1`, ), and weak superposition:
  `effCNBarAvg`, `effCNScalarXi`, `effCNUpdateR`, `effCN_step_pos_of_F_pos`, `effCN_step_pos`,
  `effCN_xi_eq_ratio_of_F_pos`, `effCN_xi_eq_ratio`, `effCN_scalarEq_of_F_pos`,
  `theorem_4_1_posInCN_of_F_pos`, `theorem_4_1_posInCN`, `theorem_4_1_posInCN_init`,
  `weak_effAlgCN_superposition`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal SobolevVec Topology

section StrongEffAlgCN

/-- Strong-form Sub-problem 1 of the efficient Crank–Nicolson GPAV splitting
(`Algorithm 5`, `\eqref{sbp1}`, `MHD_submit.tex`, lines 656–664). -/
def IsEffAlgoCNSubproblem1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf uCurr BCurr uTilde BTilde :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr lamCurr : EuclideanSpace ℝ (Fin d) → ℝ)
    (uHatNext BHatNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 uHatNext Ω ∧ ContDiffOn ℝ 2 BHatNext Ω ∧
  DifferentiableOn ℝ pHatNext Ω ∧ DifferentiableOn ℝ lamHatNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uHatNext ∧ IsClassicalDivergenceFreeOn Ω BHatNext ∧
  (∀ x ∈ Ω, (1 / dt) • uHatNext x - (νBar / 2) • Δ uHatNext x + (1 / 2 : ℝ) • ∇ pHatNext x =
    fNextHalf x + (1 / dt) • uCurr x + νPrime • Δ uTilde x + (νBar / 2) • Δ uCurr x -
      (1 / 2 : ℝ) • ∇ pCurr x) ∧
  (∀ x ∈ Ω, (1 / dt) • BHatNext x - (γBar / 2) • Δ BHatNext x + (1 / 2 : ℝ) • ∇ lamHatNext x =
    gCurlNextHalf x + (1 / dt) • BCurr x + (γBar / 2) • Δ BCurr x + γPrime • Δ BTilde x -
      (1 / 2 : ℝ) • ∇ lamCurr x)

@[grind =]
theorem isEffAlgoCNSubproblem1_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf uCurr BCurr uTilde BTilde :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr lamCurr : EuclideanSpace ℝ (Fin d) → ℝ)
    (uHatNext BHatNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEffAlgoCNSubproblem1 Ω dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
        uCurr BCurr uTilde BTilde pCurr lamCurr uHatNext BHatNext pHatNext lamHatNext ↔
      ContDiffOn ℝ 2 uHatNext Ω ∧ ContDiffOn ℝ 2 BHatNext Ω ∧
      DifferentiableOn ℝ pHatNext Ω ∧ DifferentiableOn ℝ lamHatNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uHatNext ∧ IsClassicalDivergenceFreeOn Ω BHatNext ∧
      (∀ x ∈ Ω, (1 / dt) • uHatNext x - (νBar / 2) • Δ uHatNext x +
          (1 / 2 : ℝ) • ∇ pHatNext x =
        fNextHalf x + (1 / dt) • uCurr x + νPrime • Δ uTilde x + (νBar / 2) • Δ uCurr x -
          (1 / 2 : ℝ) • ∇ pCurr x) ∧
      (∀ x ∈ Ω, (1 / dt) • BHatNext x - (γBar / 2) • Δ BHatNext x +
          (1 / 2 : ℝ) • ∇ lamHatNext x =
        gCurlNextHalf x + (1 / dt) • BCurr x + (γBar / 2) • Δ BCurr x +
          γPrime • Δ BTilde x - (1 / 2 : ℝ) • ∇ lamCurr x) := by rfl

/-- Strong-form Sub-problem 2 of the efficient Crank–Nicolson GPAV splitting
(`Algorithm 5`, `\eqref{sbp2}`, `MHD_submit.tex`, lines 666–675). -/
def IsEffAlgoCNSubproblem2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 uBreveNext Ω ∧ ContDiffOn ℝ 2 BBreveNext Ω ∧
  DifferentiableOn ℝ pBreveNext Ω ∧ DifferentiableOn ℝ lamBreveNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uBreveNext ∧ IsClassicalDivergenceFreeOn Ω BBreveNext ∧
  (∀ x ∈ Ω, (1 / dt) • uBreveNext x - (νBar / 2) • Δ uBreveNext x +
      (1 / 2 : ℝ) • ∇ pBreveNext x =
    s • directionalConvection BTilde BTilde x - directionalConvection uTilde uTilde x) ∧
  (∀ x ∈ Ω, (1 / dt) • BBreveNext x - (γBar / 2) • Δ BBreveNext x +
      (1 / 2 : ℝ) • ∇ lamBreveNext x =
    directionalConvection BTilde uTilde x - directionalConvection uTilde BTilde x)

@[grind =]
theorem isEffAlgoCNSubproblem2_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEffAlgoCNSubproblem2 Ω s dt νBar γBar uTilde BTilde
        uBreveNext BBreveNext pBreveNext lamBreveNext ↔
      ContDiffOn ℝ 2 uBreveNext Ω ∧ ContDiffOn ℝ 2 BBreveNext Ω ∧
      DifferentiableOn ℝ pBreveNext Ω ∧ DifferentiableOn ℝ lamBreveNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uBreveNext ∧ IsClassicalDivergenceFreeOn Ω BBreveNext ∧
      (∀ x ∈ Ω, (1 / dt) • uBreveNext x - (νBar / 2) • Δ uBreveNext x +
          (1 / 2 : ℝ) • ∇ pBreveNext x =
        s • directionalConvection BTilde BTilde x - directionalConvection uTilde uTilde x) ∧
      (∀ x ∈ Ω, (1 / dt) • BBreveNext x - (γBar / 2) • Δ BBreveNext x +
          (1 / 2 : ℝ) • ∇ lamBreveNext x =
        directionalConvection BTilde uTilde x - directionalConvection uTilde BTilde x) := by rfl

/-- Inhomogeneous Dirichlet boundary-condition superposition (`Remark`, `MHD_submit.tex`,
lines 677–682): prescribing `uHatNext = g`, `BHatNext = h` and `uBreveNext = 0`,
`BBreveNext = 0` on `frontier Ω` ensures `uHatNext + xi • uBreveNext = g` and
`BHatNext + xi • BBreveNext = h` on `frontier Ω`. -/
theorem inhomog_dirichlet_superposition {E F : Type*} [TopologicalSpace E] [AddCommGroup F]
    [Module ℝ F] (Ω : Set E) (xi : ℝ) (uHatNext uBreveNext BHatNext BBreveNext g h : E → F)
    (huHat : ∀ x ∈ frontier Ω, uHatNext x = g x) (huBreve : ∀ x ∈ frontier Ω, uBreveNext x = 0)
    (hBHat : ∀ x ∈ frontier Ω, BHatNext x = h x) (hBBreve : ∀ x ∈ frontier Ω, BBreveNext x = 0) :
    (∀ x ∈ frontier Ω, (uHatNext + xi • uBreveNext) x = g x) ∧
      (∀ x ∈ frontier Ω, (BHatNext + xi • BBreveNext) x = h x) :=
  ⟨fun x hx ↦ by simp [huHat, huBreve, hx], fun x hx ↦ by simp [hBHat, hBBreve, hx]⟩

private lemma isClassicalDivergenceFreeOn_add_smul {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (c : ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsClassicalDivergenceFreeOn Ω u) (hv : IsClassicalDivergenceFreeOn Ω v) :
    IsClassicalDivergenceFreeOn Ω (u + c • v) := by
  refine ⟨hu.differentiableOn.add (hv.differentiableOn.const_smul c), fun x hx ↦ ?_⟩
  have hux := hu.differentiableOn.differentiableAt (hΩ.mem_nhds hx)
  have hvx := hv.differentiableOn.differentiableAt (hΩ.mem_nhds hx)
  rw [pointwiseDiv_apply, fderiv_add hux (hvx.const_smul c), fderiv_const_smul hvx,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul, ← pointwiseDiv_apply, hu.pointwiseDiv_eq_zero hx,
    ← pointwiseDiv_apply, hv.pointwiseDiv_eq_zero hx, mul_zero, add_zero]

private lemma effAlgCN_pointwise_superposition_iff {d : ℕ}
    {uCurr uNext uBreve : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pCurr pNext pBreve : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {dt μBar : ℝ} (xi : ℝ)
    {g rhsBreve : EuclideanSpace ℝ (Fin d)}
    (huCurr : ContDiffAt ℝ 2 uCurr x) (huNext : ContDiffAt ℝ 2 uNext x)
    (huBreve : ContDiffAt ℝ 2 uBreve x) (hpCurr : DifferentiableAt ℝ pCurr x)
    (hpNext : DifferentiableAt ℝ pNext x) (hpBreve : DifferentiableAt ℝ pBreve x)
    (h2 : (1 / dt) • uBreve x - (μBar / 2) • Δ uBreve x + (1 / 2 : ℝ) • ∇ pBreve x = rhsBreve) :
    (1 / dt) • (uNext - xi • uBreve) x - (μBar / 2) • Δ (uNext - xi • uBreve) x +
        (1 / 2 : ℝ) • ∇ (pNext - xi • pBreve) x =
      g + (1 / dt) • uCurr x + (μBar / 2) • Δ uCurr x - (1 / 2 : ℝ) • ∇ pCurr x ↔
      (1 / dt) • (uNext x - uCurr x) =
        xi • rhsBreve + μBar • Δ (cnAvg uCurr uNext) x - ∇ (cnAvg pCurr pNext) x + g := by
  have hS : ContDiffAt ℝ 2 (xi • uBreve) x := huBreve.const_smul xi
  have hA : ContDiffAt ℝ 2 (uCurr + uNext) x := huCurr.add huNext
  have hlapH : Δ (uNext - xi • uBreve) x = Δ uNext x - xi • Δ uBreve x := by
    rw [ContDiffAt.laplacian_sub huNext hS, InnerProductSpace.laplacian_smul xi huBreve]
  have hlapA : Δ (cnAvg uCurr uNext) x = (1 / 2 : ℝ) • Δ uCurr x + (1 / 2 : ℝ) • Δ uNext x := by
    rw [cnAvg_apply, InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hA,
      ContDiffAt.laplacian_add huCurr huNext, smul_add]
  have hgradH : ∇ (pNext - xi • pBreve) x = ∇ pNext x - xi • ∇ pBreve x := by
    rw [TauCeti.gradient_sub hpNext (hpBreve.const_smul xi), TauCeti.gradient_const_smul,
      starRingEnd_apply, star_trivial]
  have hgradA : ∇ (cnAvg pCurr pNext) x = (1 / 2 : ℝ) • ∇ pCurr x + (1 / 2 : ℝ) • ∇ pNext x := by
    rw [cnAvg_apply, TauCeti.gradient_const_smul (1 / 2 : ℝ), starRingEnd_apply, star_trivial,
      TauCeti.gradient_add hpCurr hpNext, smul_add]
  rw [hlapH, hlapA, hgradH, hgradA]
  have h2x := congrArg (xi • ·) h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_add, smul_sub, smul_smul] at h2x ⊢
  constructor <;> intro h <;> ext i <;>
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h <;>
    have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2x <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h' h2i ⊢ <;>
    linarith

/-- Exact equivalence between Sub-problem 1 (`\eqref{sbp1}`) evaluated at
`(uNext - xi • uBreveNext, ...)` and the strong-form momentum, induction, divergence-free,
and regularity conditions of `IsAlgoCNStep` (`MHD_submit.tex`, lines 648–676). -/
theorem effAlgCN_superposition_equiv {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (s dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf uCurr uNext BCurr BNext uTilde BTilde uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr pNext lamCurr lamNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) (xi : ℝ)
    (huCurr : ContDiffOn ℝ 2 uCurr Ω) (hBCurr : ContDiffOn ℝ 2 BCurr Ω)
    (hpCurr : DifferentiableOn ℝ pCurr Ω) (hlamCurr : DifferentiableOn ℝ lamCurr Ω)
    (h2 : IsEffAlgoCNSubproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext) :
    IsEffAlgoCNSubproblem1 Ω dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
        uCurr BCurr uTilde BTilde pCurr lamCurr
        (uNext - xi • uBreveNext) (BNext - xi • BBreveNext)
        (pNext - xi • pBreveNext) (lamNext - xi • lamBreveNext) ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
      DifferentiableOn ℝ (cnAvg pCurr pNext) Ω ∧ DifferentiableOn ℝ (cnAvg lamCurr lamNext) Ω ∧
      IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
      (∀ x ∈ Ω, (1 / dt) • (uNext x - uCurr x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ (cnAvg uCurr uNext) x + νPrime • Δ uTilde x -
          ∇ (cnAvg pCurr pNext) x + fNextHalf x) ∧
      (∀ x ∈ Ω, (1 / dt) • (BNext x - BCurr x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ (cnAvg BCurr BNext) x + γPrime • Δ BTilde x -
          ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) := by
  rcases h2 with ⟨hu2, hB2, hp2, hlam2, hu2Div, hB2Div, hm2, hi2⟩
  have hmom (huN : ContDiffOn ℝ 2 uNext Ω) (hpN : DifferentiableOn ℝ pNext Ω) {x} (hx : x ∈ Ω) :
      ((1 / dt) • (uNext - xi • uBreveNext) x - (νBar / 2) • Δ (uNext - xi • uBreveNext) x +
          (1 / 2 : ℝ) • ∇ (pNext - xi • pBreveNext) x =
        fNextHalf x + (1 / dt) • uCurr x + νPrime • Δ uTilde x + (νBar / 2) • Δ uCurr x -
          (1 / 2 : ℝ) • ∇ pCurr x) ↔
      ((1 / dt) • (uNext x - uCurr x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ (cnAvg uCurr uNext) x + νPrime • Δ uTilde x -
          ∇ (cnAvg pCurr pNext) x + fNextHalf x) := by
    have hnh := hΩ.mem_nhds hx
    have hiff := effAlgCN_pointwise_superposition_iff xi
      (g := fNextHalf x + νPrime • Δ uTilde x) (huCurr.contDiffAt hnh) (huN.contDiffAt hnh)
      (hu2.contDiffAt hnh) (hpCurr.differentiableAt hnh) (hpN.differentiableAt hnh)
      (hp2.differentiableAt hnh) (hm2 x hx)
    simp only [smul_sub, smul_smul, mul_comm xi s] at hiff
    rw [show fNextHalf x + (1 / dt) • uCurr x + νPrime • Δ uTilde x + (νBar / 2) • Δ uCurr x -
        (1 / 2 : ℝ) • ∇ pCurr x = (fNextHalf x + νPrime • Δ uTilde x) + (1 / dt) • uCurr x +
        (νBar / 2) • Δ uCurr x - (1 / 2 : ℝ) • ∇ pCurr x by abel, hiff]
    exact ⟨fun h ↦ by simp only [smul_sub, neg_smul] at h ⊢; rw [h]; abel,
      fun h ↦ by simp only [smul_sub, neg_smul] at h ⊢; rw [h]; abel⟩
  have hind (hBN : ContDiffOn ℝ 2 BNext Ω) (hlamN : DifferentiableOn ℝ lamNext Ω)
      {x} (hx : x ∈ Ω) :
      ((1 / dt) • (BNext - xi • BBreveNext) x - (γBar / 2) • Δ (BNext - xi • BBreveNext) x +
          (1 / 2 : ℝ) • ∇ (lamNext - xi • lamBreveNext) x =
        gCurlNextHalf x + (1 / dt) • BCurr x + (γBar / 2) • Δ BCurr x + γPrime • Δ BTilde x -
          (1 / 2 : ℝ) • ∇ lamCurr x) ↔
      ((1 / dt) • (BNext x - BCurr x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ (cnAvg BCurr BNext) x + γPrime • Δ BTilde x -
          ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) := by
    have hnh := hΩ.mem_nhds hx
    have hiff := effAlgCN_pointwise_superposition_iff xi
      (g := gCurlNextHalf x + γPrime • Δ BTilde x) (hBCurr.contDiffAt hnh) (hBN.contDiffAt hnh)
      (hB2.contDiffAt hnh) (hlamCurr.differentiableAt hnh) (hlamN.differentiableAt hnh)
      (hlam2.differentiableAt hnh) (hi2 x hx)
    simp only [smul_sub] at hiff
    rw [show gCurlNextHalf x + (1 / dt) • BCurr x + (γBar / 2) • Δ BCurr x +
        γPrime • Δ BTilde x - (1 / 2 : ℝ) • ∇ lamCurr x =
        (gCurlNextHalf x + γPrime • Δ BTilde x) + (1 / dt) • BCurr x + (γBar / 2) • Δ BCurr x -
        (1 / 2 : ℝ) • ∇ lamCurr x by abel, hiff]
    exact ⟨fun h ↦ by simp only [smul_sub] at h ⊢; rw [h]; abel,
      fun h ↦ by simp only [smul_sub] at h ⊢; rw [h]; abel⟩
  constructor
  · rintro ⟨hu1, hB1, hp1, hlam1, hu1Div, hB1Div, hm1, hi1⟩
    have huN : ContDiffOn ℝ 2 uNext Ω := by
      have hsum : ContDiffOn ℝ 2 ((uNext - xi • uBreveNext) + xi • uBreveNext) Ω :=
        hu1.add (hu2.const_smul xi)
      rwa [sub_add_cancel] at hsum
    have hBN : ContDiffOn ℝ 2 BNext Ω := by
      have hsum : ContDiffOn ℝ 2 ((BNext - xi • BBreveNext) + xi • BBreveNext) Ω :=
        hB1.add (hB2.const_smul xi)
      rwa [sub_add_cancel] at hsum
    have hpN : DifferentiableOn ℝ pNext Ω := by
      have hsum : DifferentiableOn ℝ ((pNext - xi • pBreveNext) + xi • pBreveNext) Ω :=
        hp1.add (hp2.const_smul xi)
      rwa [sub_add_cancel] at hsum
    have hlamN : DifferentiableOn ℝ lamNext Ω := by
      have hsum : DifferentiableOn ℝ ((lamNext - xi • lamBreveNext) + xi • lamBreveNext) Ω :=
        hlam1.add (hlam2.const_smul xi)
      rwa [sub_add_cancel] at hsum
    refine ⟨huN, hBN, ?_, ?_, ?_, ?_, ?_, ?_,
      fun x hx ↦ (hmom huN hpN hx).mp (hm1 x hx),
      fun x hx ↦ (hind hBN hlamN hx).mp (hi1 x hx)⟩
    · rw [cnAvg_apply]; exact (huCurr.add huN).const_smul (1 / 2 : ℝ)
    · rw [cnAvg_apply]; exact (hBCurr.add hBN).const_smul (1 / 2 : ℝ)
    · rw [cnAvg_apply]; exact (hpCurr.add hpN).const_smul (1 / 2 : ℝ)
    · rw [cnAvg_apply]; exact (hlamCurr.add hlamN).const_smul (1 / 2 : ℝ)
    · simpa only [sub_add_cancel] using isClassicalDivergenceFreeOn_add_smul hΩ xi hu1Div hu2Div
    · simpa only [sub_add_cancel] using isClassicalDivergenceFreeOn_add_smul hΩ xi hB1Div hB2Div
  · rintro ⟨huN, hBN, _, _, hpAvg, hlamAvg, huDiv, hBDiv, hm, hi⟩
    have hpN : DifferentiableOn ℝ pNext Ω := by
      have : pNext = (2 : ℝ) • cnAvg pCurr pNext - pCurr := by ext x; simp [cnAvg_apply]
      rw [this]; exact (hpAvg.const_smul 2).sub hpCurr
    have hlamN : DifferentiableOn ℝ lamNext Ω := by
      have : lamNext = (2 : ℝ) • cnAvg lamCurr lamNext - lamCurr := by ext x; simp [cnAvg_apply]
      rw [this]; exact (hlamAvg.const_smul 2).sub hlamCurr
    refine ⟨huN.sub (hu2.const_smul xi), hBN.sub (hB2.const_smul xi),
      hpN.sub (hp2.const_smul xi), hlamN.sub (hlam2.const_smul xi), ?_, ?_,
      fun x hx ↦ (hmom huN hpN hx).mpr (hm x hx),
      fun x hx ↦ (hind hBN hlamN hx).mpr (hi x hx)⟩
    · simpa only [sub_eq_add_neg, neg_smul] using
        isClassicalDivergenceFreeOn_add_smul hΩ (-xi) huDiv hu2Div
    · simpa only [sub_eq_add_neg, neg_smul] using
        isClassicalDivergenceFreeOn_add_smul hΩ (-xi) hBDiv hB2Div

/-- Forward strong-form superposition for `Algorithm 5` (`\ref{effAlgCN}`): combining solutions
of Sub-problems 1 and 2 with scalar `xi` yields the strong-form PDE and regularity conditions of
`IsAlgoCNStep`. -/
theorem effAlgCN_superposition_forward {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (s dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf uCurr BCurr uTilde BTilde
      uHatNext BHatNext uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr lamCurr pHatNext lamHatNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : ℝ) (huCurr : ContDiffOn ℝ 2 uCurr Ω) (hBCurr : ContDiffOn ℝ 2 BCurr Ω)
    (hpCurr : DifferentiableOn ℝ pCurr Ω) (hlamCurr : DifferentiableOn ℝ lamCurr Ω)
    (h1 : IsEffAlgoCNSubproblem1 Ω dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
      uCurr BCurr uTilde BTilde pCurr lamCurr uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsEffAlgoCNSubproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext) :
    let uNext := uHatNext + xi • uBreveNext; let BNext := BHatNext + xi • BBreveNext
    let pNext := pHatNext + xi • pBreveNext; let lamNext := lamHatNext + xi • lamBreveNext
    ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
    ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
    DifferentiableOn ℝ (cnAvg pCurr pNext) Ω ∧ DifferentiableOn ℝ (cnAvg lamCurr lamNext) Ω ∧
    IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
    (∀ x ∈ Ω, (1 / dt) • (uNext x - uCurr x) =
      -xi • directionalConvection uTilde uTilde x +
        (s * xi) • directionalConvection BTilde BTilde x +
        νBar • Δ (cnAvg uCurr uNext) x + νPrime • Δ uTilde x -
        ∇ (cnAvg pCurr pNext) x + fNextHalf x) ∧
    (∀ x ∈ Ω, (1 / dt) • (BNext x - BCurr x) =
      xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
        γBar • Δ (cnAvg BCurr BNext) x + γPrime • Δ BTilde x -
        ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) := by
  intro uNext BNext pNext lamNext
  refine (effAlgCN_superposition_equiv hΩ s dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
    uCurr uNext BCurr BNext uTilde BTilde uBreveNext BBreveNext pCurr pNext lamCurr lamNext
    pBreveNext lamBreveNext xi huCurr hBCurr hpCurr hlamCurr h2).mp ?_
  simpa only [uNext, BNext, pNext, lamNext, add_sub_cancel_right] using h1

/-- Full strong-form implication from Sub-problems 1 & 2 and the scalar update to
`IsAlgoCNStep` when `uTilde, BTilde` are `C²` on `Ω`. -/
theorem isAlgoCNStep_of_effAlgCN {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (gp : GPAVPair) (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uCurr BCurr uTilde BTilde uBarNext BBarNext uHatNext BHatNext uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr lamCurr pHatNext lamHatNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (rCurr rNext xi : ℝ) (huCurr : ContDiffOn ℝ 2 uCurr Ω) (hBCurr : ContDiffOn ℝ 2 BCurr Ω)
    (hpCurr : DifferentiableOn ℝ pCurr Ω) (hlamCurr : DifferentiableOn ℝ lamCurr Ω)
    (huTilde : ContDiffOn ℝ 2 uTilde Ω) (hBTilde : ContDiffOn ℝ 2 BTilde Ω)
    (h1 : IsEffAlgoCNSubproblem1 Ω dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
      uCurr BCurr uTilde BTilde pCurr lamCurr uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsEffAlgoCNSubproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext)
    (hxi : xi = gp.F rNext / strongShiftedEnergy Ω s C₀ uBarNext BBarNext)
    (hscalar :
      let uNext := uHatNext + xi • uBreveNext; let BNext := BHatNext + xi • BBreveNext
      let pNext := pHatNext + xi • pBreveNext; let lamNext := lamHatNext + xi • lamBreveNext
      let uHalf := cnAvg uCurr uNext; let BHalf := cnAvg BCurr BNext
      let pHalf := cnAvg pCurr pNext; let lamHalf := cnAvg lamCurr lamNext
      let uBarHalf := cnAvg uCurr uBarNext; let BBarHalf := cnAvg BCurr BBarNext
      let s0 := (∫ x in Ω, ⟪fNextHalf x, uBarHalf x⟫_ℝ) +
        (∫ x in Ω, s * ⟪gCurlNextHalf x, BBarHalf x⟫_ℝ) + bs
      (gp.F rNext - gp.F rCurr) / dt =
        (∫ x in Ω, ⟪uHalf x, (1 / dt) • (uNext x - uCurr x)⟫_ℝ) +
          (∫ x in Ω, s * ⟪BHalf x, (1 / dt) • (BNext x - BCurr x)⟫_ℝ) -
          (∫ x in Ω, ⟪uHalf x, -xi • directionalConvection uTilde uTilde x +
            (s * xi) • directionalConvection BTilde BTilde x +
            νBar • Δ uHalf x + νPrime • Δ uTilde x - ∇ pHalf x + fNextHalf x⟫_ℝ) -
          (∫ x in Ω, s * ⟪BHalf x, xi • directionalConvection BTilde uTilde x -
            xi • directionalConvection uTilde BTilde x +
            γBar • Δ BHalf x + γPrime • Δ BTilde x - ∇ lamHalf x + gCurlNextHalf x⟫_ℝ) +
          xi * (-(∫ x in Ω,
              (νj * ∑ i : Fin d, ‖fderiv ℝ uBarHalf x (EuclideanSpace.single i 1)‖ ^ 2 +
               s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarHalf x (EuclideanSpace.single i 1)‖ ^ 2)) + s0) +
          (1 - xi) * |s0|) :
    IsAlgoCNStep Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNextHalf gCurlNextHalf bs
      uCurr (uHatNext + xi • uBreveNext) BCurr (BHatNext + xi • BBreveNext) uTilde BTilde
      uBarNext BBarNext pCurr (pHatNext + xi • pBreveNext)
      lamCurr (lamHatNext + xi • lamBreveNext) rCurr rNext xi := by
  obtain ⟨huN, hBN, huA, hBA, hpA, hlamA, huD, hBD, hm, hi⟩ :=
    effAlgCN_superposition_forward hΩ s dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
      uCurr BCurr uTilde BTilde uHatNext BHatNext uBreveNext BBreveNext
      pCurr lamCurr pHatNext lamHatNext pBreveNext lamBreveNext xi
      huCurr hBCurr hpCurr hlamCurr h1 h2
  rw [isAlgoCNStep_iff]
  exact ⟨huN, hBN, huA, hBA, huTilde, hBTilde, hpA, hlamA, huD, hBD, hm, hi, hxi, hscalar⟩

end StrongEffAlgCN

section ScalarPositivityCN

/-- Second-order Crank–Nicolson auxiliary bar-average `vBar^{n+1} = vHat^{n+1} + vBreve^{n+1}`
(`MHD_submit.tex`, line 685). -/
def effCNBarAvg {E : Type*} [Add E] (vHat vBreve : E) : E := vHat + vBreve

theorem effCNBarAvg_def {E : Type*} [Add E] (vHat vBreve : E) :
    effCNBarAvg vHat vBreve = vHat + vBreve := by rfl

@[simp, grind =]
theorem effCNBarAvg_apply {E : Type*} [Add E] (vHat vBreve : E) :
    effCNBarAvg vHat vBreve = vHat + vBreve := by rfl

/-- Explicit linear update `\eqref{scalarCN}` for the Crank–Nicolson GPAV ratio `ξ_j`
(`MHD_submit.tex`, lines 689–695). -/
def effCNScalarXi {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rCurr : ℝ) : ℝ :=
  let D := discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext)
  let S₀ := weakForcingPairing Ω s fNextHalf gCurlNextHalf
    (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs
  (gp.F rCurr + |S₀| * dt) / (shiftedEnergy Ω s C₀ uBarNext BBarNext + dt * D + dt * (|S₀| - S₀))

theorem effCNScalarXi_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rCurr : ℝ) :
    effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr =
      (gp.F rCurr + |weakForcingPairing Ω s fNextHalf gCurlNextHalf
          (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs| * dt) /
        (shiftedEnergy Ω s C₀ uBarNext BBarNext +
          dt * discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) +
          dt * (|weakForcingPairing Ω s fNextHalf gCurlNextHalf
              (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs| -
            weakForcingPairing Ω s fNextHalf gCurlNextHalf
              (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs)) := by rfl

/-- Auxiliary variable update `\eqref{compRCN}`: `r^{n+1} = G(ξ_j E(uBar^{n+1}, BBar^{n+1}))`
(`MHD_submit.tex`, line 698). -/
def effCNUpdateR {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rCurr : ℝ) : ℝ :=
  gp.G (effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
    uCurr uBarNext BCurr BBarNext rCurr * shiftedEnergy Ω s C₀ uBarNext BBarNext)

theorem effCNUpdateR_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rCurr : ℝ) :
    effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr =
      gp.G (effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr * shiftedEnergy Ω s C₀ uBarNext BBarNext) := by rfl

section SingleStepPos

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {gp : GPAVPair} {s C₀ dt νj γj : ℝ} {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
  {uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω} {rCurr : ℝ}

private lemma effCNScalarXi_den_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) :
    0 < shiftedEnergy Ω s C₀ uBarNext BBarNext +
      dt * discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) +
      dt * (|weakForcingPairing Ω s fNextHalf gCurlNextHalf
          (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs| -
        weakForcingPairing Ω s fNextHalf gCurlNextHalf
          (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs) := by
  have hE := shiftedEnergy_pos Ω hs hC₀ uBarNext BBarNext
  have hD := discreteDissipation_nonneg Ω hs hν hγ (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext)
  have hS : 0 ≤ |weakForcingPairing Ω s fNextHalf gCurlNextHalf
      (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs| -
      weakForcingPairing Ω s fNextHalf gCurlNextHalf
        (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs := sub_nonneg.mpr (le_abs_self _)
  positivity

/-- Single-step positivity of `effCNScalarXi` and `effCNUpdateR` assuming `0 < gp.F rCurr`. -/
theorem effCN_step_pos_of_F_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rCurr) :
    let xi := effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    let rNext := effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    0 < xi ∧ 0 < rNext ∧ 0 < gp.F rNext := by
  intro xi rNext
  have hnum : 0 < gp.F rCurr + |weakForcingPairing Ω s fNextHalf gCurlNextHalf
      (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs| * dt := by positivity
  have hxi : 0 < xi := div_pos hnum (effCNScalarXi_den_pos hdt hs hC₀ hν hγ)
  have hrNext : 0 < rNext := gp.G_pos (mul_pos hxi (shiftedEnergy_pos Ω hs hC₀ uBarNext BBarNext))
  exact ⟨hxi, hrNext, gp.F_pos hrNext⟩

/-- Single-step positivity of `effCNScalarXi` and `effCNUpdateR` assuming `0 < rCurr`. -/
theorem effCN_step_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr : 0 < rCurr) :
    let xi := effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    let rNext := effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    0 < xi ∧ 0 < rNext ∧ 0 < gp.F rNext :=
  effCN_step_pos_of_F_pos hdt hs hC₀ hν hγ (gp.F_pos hr)

/-- Ratio consistency: `effCNScalarXi` equals `gp.F (effCNUpdateR ...) / E` when
`0 < gp.F rCurr`. -/
theorem effCN_xi_eq_ratio_of_F_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rCurr) :
    effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr =
      gp.F (effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr) / shiftedEnergy Ω s C₀ uBarNext BBarNext := by
  have hxi := (effCN_step_pos_of_F_pos (gp := gp) (fNextHalf := fNextHalf)
    (gCurlNextHalf := gCurlNextHalf) (bs := bs) (uCurr := uCurr) (uBarNext := uBarNext)
    (BCurr := BCurr) (BBarNext := BBarNext) (rCurr := rCurr) hdt hs hC₀ hν hγ hF).1
  have hE := shiftedEnergy_pos Ω hs hC₀ uBarNext BBarNext
  rw [effCNUpdateR_def, gp.F_G_id (mul_pos hxi hE), mul_div_cancel_right₀ _ hE.ne']

/-- Ratio consistency assuming `0 < rCurr`. -/
theorem effCN_xi_eq_ratio (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hr : 0 < rCurr) :
    effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr =
      gp.F (effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr) / shiftedEnergy Ω s C₀ uBarNext BBarNext :=
  effCN_xi_eq_ratio_of_F_pos hdt hs hC₀ hν hγ (gp.F_pos hr)

/-- Exact scalar evolution identity solved by `effCNScalarXi` and `effCNUpdateR`
(`\eqref{scalarCN}`): `(gp.F rNext - gp.F rCurr) / dt = -xi * D + xi * S₀ + (1 - xi) * |S₀|`. -/
theorem effCN_scalarEq_of_F_pos (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rCurr) :
    let xi := effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    let rNext := effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr uBarNext BCurr BBarNext rCurr
    let D := discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext)
    let S₀ := weakForcingPairing Ω s fNextHalf gCurlNextHalf
      (cnAvg uCurr uBarNext) (cnAvg BCurr BBarNext) bs
    (gp.F rNext - gp.F rCurr) / dt = xi * (-D + S₀) + (1 - xi) * |S₀| := by
  intro xi rNext D S₀
  have hxi := (effCN_step_pos_of_F_pos (gp := gp) (fNextHalf := fNextHalf)
    (gCurlNextHalf := gCurlNextHalf) (bs := bs) (uCurr := uCurr) (uBarNext := uBarNext)
    (BCurr := BCurr) (BBarNext := BBarNext) (rCurr := rCurr) hdt.le hs hC₀ hν hγ hF).1
  have hE := shiftedEnergy_pos Ω hs hC₀ uBarNext BBarNext
  have hden := effCNScalarXi_den_pos (fNextHalf := fNextHalf)
    (gCurlNextHalf := gCurlNextHalf) (bs := bs) (uCurr := uCurr) (uBarNext := uBarNext)
    (BCurr := BCurr) (BBarNext := BBarNext) hdt.le hs hC₀ hν hγ
  have hFr : gp.F rNext = xi * shiftedEnergy Ω s C₀ uBarNext BBarNext := by
    rw [show rNext = effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
        uCurr uBarNext BCurr BBarNext rCurr from rfl,
      effCNUpdateR_def, gp.F_G_id (mul_pos hxi hE)]
  have hmul : xi * (shiftedEnergy Ω s C₀ uBarNext BBarNext + dt * D + dt * (|S₀| - S₀)) =
      gp.F rCurr + |S₀| * dt := div_mul_cancel₀ _ hden.ne'
  have hdiff : gp.F rNext - gp.F rCurr = dt * (xi * (-D + S₀) + (1 - xi) * |S₀|) := by
    linear_combination hFr + hmul
  rw [hdiff, mul_div_cancel_left₀ _ hdt.ne']

end SingleStepPos

section MultiStepPos

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {gp : GPAVPair} {s C₀ dt νj γj : ℝ} {fNextHalf gCurlNextHalf : ℕ → L2Vec Ω}
  {bs : ℕ → ℝ} {u B uBar BBar : ℕ → SobolevH10Vec Ω} {r xi : ℕ → ℝ}

/-- Multi-step positivity (`Theorem 4.1`, , `MHD_submit.tex`, lines 702–709)
under `0 < gp.F (r 0)` with arbitrary forcing `(fNextHalf, gCurlNextHalf, bs)`. -/
theorem theorem_4_1_posInCN_of_F_pos
    (hxi : ∀ n : ℕ, xi n = effCNScalarXi Ω gp s C₀ dt νj γj (fNextHalf n) (gCurlNextHalf n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effCNUpdateR Ω gp s C₀ dt νj γj (fNextHalf n)
      (gCurlNextHalf n) (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hF0 : 0 < gp.F (r 0)) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < r (n + 1) ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) := by
  have hFn : ∀ n : ℕ, 0 < gp.F (r n) := fun n ↦ by
    induction n with
    | zero => exact hF0
    | succ n ih => rw [hrStep n]; exact (effCN_step_pos_of_F_pos hdt hs hC₀ hν hγ ih).2.2
  intro n
  have hs_n := effCN_step_pos_of_F_pos (gp := gp) (fNextHalf := fNextHalf n)
    (gCurlNextHalf := gCurlNextHalf n) (bs := bs n) (uCurr := u n) (uBarNext := uBar n)
    (BCurr := B n) (BBarNext := BBar n) (rCurr := r n) hdt hs hC₀ hν hγ (hFn n)
  exact ⟨by rw [hxi n]; exact hs_n.1, by rw [hrStep n]; exact hs_n.2.1, hFn n,
    by rw [hrStep n]; exact hs_n.2.2⟩

/-- `Theorem 4.1`: The Crank–Nicolson scalar `ξ_j` (`\eqref{scalarCN}`)
and auxiliary variable `r^{n+1}` (`\eqref{compRCN}`) remain strictly positive at all timesteps
whenever `0 < r 0`, even in the presence of general body forcing and boundary terms. -/
theorem theorem_4_1_posInCN
    (hxi : ∀ n : ℕ, xi n = effCNScalarXi Ω gp s C₀ dt νj γj (fNextHalf n) (gCurlNextHalf n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effCNUpdateR Ω gp s C₀ dt νj γj (fNextHalf n)
      (gCurlNextHalf n) (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) (hr0 : 0 < r 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < r n ∧ 0 < r (n + 1) ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) := by
  have hall := theorem_4_1_posInCN_of_F_pos hxi hrStep hdt hs hC₀ hν hγ (gp.F_pos hr0)
  intro n
  have hrn : 0 < r n := match n with | 0 => hr0 | k + 1 => (hall k).2.1
  exact ⟨(hall n).1, hrn, (hall n).2.1, (hall n).2.2.1, (hall n).2.2.2⟩

/-- `Theorem 4.1`, initialized from
`r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0) (B 0))`. -/
theorem theorem_4_1_posInCN_init
    (hxi : ∀ n : ℕ, xi n = effCNScalarXi Ω gp s C₀ dt νj γj (fNextHalf n) (gCurlNextHalf n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effCNUpdateR Ω gp s C₀ dt νj γj (fNextHalf n)
      (gCurlNextHalf n) (bs n) (u n) (uBar n) (B n) (BBar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0) (B 0))) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < r n ∧ 0 < r (n + 1) ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) :=
  theorem_4_1_posInCN hxi hrStep hdt hs hC₀ hν hγ
    (hr0 ▸ gp.G_pos (shiftedEnergy_pos Ω hs hC₀ (u 0) (B 0)))

end MultiStepPos

end ScalarPositivityCN

section AbstractMixedHelpers

private def mkBilinL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ)
    (hB : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) : E →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ B C fun x y ↦ by rw [Real.norm_eq_abs]; exact hB x y

private theorem mkBilinL_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ)
    (hB : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) (x : E) (y : F) :
    mkBilinL B C hB x y = B x y := rfl

private theorem abstract_bilinearComp_flip_satisfiesInfSupWith {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Xh : Submodule ℝ E) (Qh : Submodule ℝ F)
    (b0 : E →L[ℝ] F →L[ℝ] ℝ) {D : E → F → ℝ} (hb0 : ∀ v q, b0 v q = -D v q)
    {gNorm : E → ℝ} (hg0 : gNorm 0 ≤ 1)
    {c β : ℝ} (hc : 0 < c) (hpoin : ∀ v : E, c * ‖v‖ ≤ gNorm v)
    (hBB : 0 < β ∧ ∀ q : Qh, β * ‖q‖ ≤ sSup {r : ℝ | ∃ v : Xh, gNorm v.1 ≤ 1 ∧ r = |D v.1 q.1|}) :
    (b0.bilinearComp Xh.subtypeL Qh.subtypeL).flip.SatisfiesInfSupWith (c * β) := by
  let b := b0.bilinearComp Xh.subtypeL Qh.subtypeL
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨mul_pos hc hBB.1, fun q ↦ ?_⟩
  let S : Set ℝ := {r : ℝ | ∃ v : Xh, gNorm v.1 ≤ 1 ∧ r = |D v.1 q.1|}
  have hS_ne : S.Nonempty := ⟨|D (0 : Xh).1 q.1|, 0, hg0, rfl⟩
  have hS_le : sSup S ≤ c⁻¹ * ‖b.flip q‖ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ ≤ c⁻¹ := by
      rw [← Submodule.norm_coe v]
      exact ((le_inv_mul_iff₀ hc).mpr ((hpoin v.1).trans hv)).trans_eq (mul_one _)
    have hbv : b v q = b0 v.1 q.1 := rfl
    calc |D v.1 q.1|
      _ = |-D v.1 q.1| := (abs_neg _).symm
      _ = |b v q| := by rw [hbv, hb0 v.1 q.1]
      _ = ‖b.flip q v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b.flip q‖ * ‖v‖ := (b.flip q).le_opNorm v
      _ ≤ ‖b.flip q‖ * c⁻¹ := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
      _ = c⁻¹ * ‖b.flip q‖ := mul_comm _ _
  calc (c * β) * ‖q‖
    _ = c * (β * ‖q‖) := by ring
    _ ≤ c * sSup S := mul_le_mul_of_nonneg_left (hBB.2 q) hc.le
    _ ≤ c * (c⁻¹ * ‖b.flip q‖) := mul_le_mul_of_nonneg_left hS_le hc.le
    _ = ‖b.flip q‖ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private theorem abstract_isCoercive_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E →L[ℝ] E →L[ℝ] ℝ) {A₁ A₂ : E → E → ℝ}
    (hL₁ : ∀ v, L₁ v v = A₁ v v) (hL₂ : ∀ v, L₂ v v = A₂ v v)
    (hA₁ : ∀ v, 0 ≤ A₁ v v) (hA₂ : ∀ v, 0 ≤ A₂ v v)
    (hnorm : ∀ v : E, ‖v‖ * ‖v‖ = A₁ v v + A₂ v v)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCoercive (c₁ • L₁ + c₂ • L₂) := by
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun v ↦ ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, hL₁ v, hL₂ v]
  rw [mul_assoc, hnorm v, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hA₁ v))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hA₂ v))

private theorem abstract_existsUnique_saddleSingle {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Xh : Submodule ℝ E) (Qh : Submodule ℝ F) [CompleteSpace Xh] [CompleteSpace Qh]
    (Z : Submodule ℝ Xh) (b0 : E →L[ℝ] F →L[ℝ] ℝ)
    (hmem : ∀ u0 : Xh, (∀ q : Qh, b0 u0.1 q.1 = 0) ↔ u0 ∈ Z)
    {a : Xh →L[ℝ] Xh →L[ℝ] ℝ} (ha : IsCoercive a)
    {β' κ : ℝ} (hinf : (b0.bilinearComp Xh.subtypeL Qh.subtypeL).flip.SatisfiesInfSupWith β')
    (hκ : κ ≠ 0) (ℓ : StrongDual ℝ Xh) :
    ∃! up : Xh × Qh,
      (∀ vh : Xh, a up.1 vh + (b0.bilinearComp Xh.subtypeL Qh.subtypeL) vh (κ • up.2) = ℓ vh) ∧
      up.1 ∈ Z := by
  obtain ⟨α, hα, ha_coerc⟩ := ha
  let b := b0.bilinearComp Xh.subtypeL Qh.subtypeL
  have ha_ker : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    rw [sq, ← mul_assoc]; exact ha_coerc v
  obtain ⟨⟨u, pScaled⟩, ⟨hpEq, hkerEq⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_saddlePoint hα ha_ker hinf ℓ 0
  have hscale : ∀ p : Qh, κ • (κ⁻¹ • p) = p := fun p ↦ by
    rw [smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have hscale2 : ∀ p : Qh, κ⁻¹ • (κ • p) = p := fun p ↦ by
    rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
  refine ⟨(u, κ⁻¹ • pScaled),
    ⟨fun vh ↦ by simpa only [hscale pScaled] using hpEq vh,
     (hmem u).mp fun q ↦ by simpa [b] using hkerEq q⟩, ?_⟩
  rintro ⟨u', p'⟩ ⟨hp', hu'⟩
  have heq := huniq (u', κ • p')
    ⟨hp', fun q ↦ by simpa only [b, ContinuousLinearMap.bilinearComp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply] using (hmem u').mpr hu' q⟩
  have hu_eq : u' = u := congrArg Prod.fst heq
  have hp_eq : p' = κ⁻¹ • pScaled := by
    simpa only [hscale2 p', hscale2 pScaled] using congrArg (fun z : Xh × Qh ↦ κ⁻¹ • z.2) heq
  exact Prod.ext hu_eq hp_eq

end AbstractMixedHelpers

section WeakAndPositivityCN

section WeakInstances

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma norm_sq_sobolevH10Vec_eq_local (v : SobolevH10Vec Ω) :
    ‖v‖ ^ 2 = ‖sobolevH10VecValueL v‖ ^ 2 + ‖sobolevH10VecGradL v‖ ^ 2 :=
  norm_sobolevH10Vec_sq_eq v

private lemma galerkinL2Form_self_eq_norm_sq (Xh : Submodule ℝ (SobolevH10Vec Ω)) (v : Xh) :
    galerkinL2Form Xh v v = ‖sobolevH10VecValueL v.1‖ ^ 2 := by
  rw [galerkinL2Form_apply, velocityL2Form_apply, real_inner_self_eq_norm_sq]

private lemma galerkinGradForm_self_eq_norm_sq (Xh : Submodule ℝ (SobolevH10Vec Ω)) (v : Xh) :
    galerkinGradForm Xh v v = ‖sobolevH10VecGradL v.1‖ ^ 2 := by
  rw [galerkinGradForm_apply, velocityGradForm_apply, real_inner_self_eq_norm_sq]

private lemma norm_sq_eq_galerkinL2_add_galerkinGrad (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (v : Xh) : ‖v‖ * ‖v‖ = galerkinL2Form Xh v v + galerkinGradForm Xh v v := by
  rw [← sq, ← Submodule.norm_coe v, norm_sq_sobolevH10Vec_eq_local v.1,
    galerkinL2Form_self_eq_norm_sq Xh v, galerkinGradForm_self_eq_norm_sq Xh v]

/-- Galerkin restriction of `divPressureBilin Ω` to `(Xh, Qh)`. -/
def galerkinDivPressureBilin (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    Xh →L[ℝ] Qh →L[ℝ] ℝ :=
  (divPressureBilin Ω).bilinearComp Xh.subtypeL Qh.subtypeL

theorem galerkinDivPressureBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) :
    galerkinDivPressureBilin Ω Xh Qh =
      (divPressureBilin Ω).bilinearComp Xh.subtypeL Qh.subtypeL := by rfl

@[simp, grind =]
theorem galerkinDivPressureBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (v : Xh) (q : Qh) :
    galerkinDivPressureBilin Ω Xh Qh v q = divPressureBilin Ω v.1 q.1 := by rfl

/-- Explicit inf–sup condition for `(galerkinDivPressureBilin Ω Xh Qh).flip` from
`IsGradBabuskaBrezziWith Xh Qh β` and an explicit Poincaré lower bound
`∀ v, c * ‖v‖ ≤ formNorm (velocityGradForm Ω) v`. -/
theorem galerkinDivPressureBilin_flip_satisfiesInfSupWith_of_poincare
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {c β : ℝ} (hc : 0 < c)
    (hpoin : ∀ v : SobolevH10Vec Ω, c * ‖v‖ ≤ formNorm (velocityGradForm Ω) v)
    (hBB : IsGradBabuskaBrezziWith Xh Qh β) :
    (galerkinDivPressureBilin Ω Xh Qh).flip.SatisfiesInfSupWith (c * β) :=
  abstract_bilinearComp_flip_satisfiesInfSupWith Xh Qh (divPressureBilin Ω)
    (D := fun v q ↦ ⟪sobolevDivH10L v, q.1⟫_ℝ) (fun v q ↦ divPressureBilin_apply v q)
    ((formNorm_zero (velocityGradForm Ω)).le.trans zero_le_one) hc hpoin
    ((isGradBabuskaBrezziWith_iff Xh Qh β).mp hBB)

/-- Inf–sup condition for `(galerkinDivPressureBilin Ω Xh Qh).flip` on any bounded open domain `Ω`
and LBB-stable pair `(Xh, Qh)` satisfying `IsGradBabuskaBrezziWith Xh Qh β`. -/
theorem galerkinDivPressureBilin_flip_satisfiesInfSupWith
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) :
    ∃ β' > 0, (galerkinDivPressureBilin Ω Xh Qh).flip.SatisfiesInfSupWith β' := by
  obtain ⟨c, hc, hpoin⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  exact ⟨c * β, mul_pos hc ((isGradBabuskaBrezziWith_iff Xh Qh β).mp hBB).1,
    galerkinDivPressureBilin_flip_satisfiesInfSupWith_of_poincare Xh Qh hc hpoin hBB⟩

private theorem abs_galerkinL2Form_le (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    |galerkinL2Form Xh u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul, galerkinL2Form_apply, velocityL2Form_apply,
    ← Submodule.norm_coe u, ← Submodule.norm_coe v]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_sobolevH10VecValueL_le u.1) (norm_sobolevH10VecValueL_le v.1)
      (norm_nonneg _) (norm_nonneg u.1))

private theorem abs_galerkinGradForm_le (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    |galerkinGradForm Xh u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul, galerkinGradForm_apply, velocityGradForm_apply,
    ← Submodule.norm_coe u, ← Submodule.norm_coe v]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_sobolevH10VecGradL_le u.1) (norm_sobolevH10VecGradL_le v.1)
      (norm_nonneg _) (norm_nonneg u.1))

/-- Continuous bilinear `L²` form on a velocity Galerkin subspace `Xh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinL2BilinL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  mkBilinL (galerkinL2Form Xh) 1 (abs_galerkinL2Form_le Xh)

@[simp, grind =]
theorem galerkinL2BilinL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    galerkinL2BilinL Ω Xh u v = galerkinL2Form Xh u v :=
  mkBilinL_apply _ _ _ u v

/-- Continuous bilinear gradient form on a velocity Galerkin subspace `Xh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinGradBilinL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  mkBilinL (galerkinGradForm Xh) 1 (abs_galerkinGradForm_le Xh)

@[simp, grind =]
theorem galerkinGradBilinL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    galerkinGradBilinL Ω Xh u v = galerkinGradForm Xh u v :=
  mkBilinL_apply _ _ _ u v

private theorem abs_galerkinTemamForm_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    ∃ C : ℝ, ∀ w : Xh, |galerkinTemamForm hb hd1 hd3 Xh u v w| ≤ C * ‖w‖ := by
  have hCp := (exists_poincare_velocityH10 (Ω := Ω) hb).choose_spec
  obtain ⟨M, hMpos, _, hM⟩ := exists_temamCoupledConst hb hd1 hd3 hCp.1 hCp.2
  refine ⟨M * formNorm (velocityGradForm Ω) u.1 * formNorm (velocityGradForm Ω) v.1, fun w ↦ ?_⟩
  rw [galerkinTemamForm_apply, ← Submodule.norm_coe w]
  exact (hM u.1 v.1 w.1).trans (mul_le_mul_of_nonneg_left (formNorm_velocityGradForm_le_norm w.1)
    (mul_nonneg (mul_nonneg hMpos.le (formNorm_nonneg _ _)) (formNorm_nonneg _ _)))

/-- Continuous linear functional `w ↦ galerkinTemamForm hb hd1 hd3 Xh u v w` on `Xh`. -/
def galerkinTemamDualL
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Xh) :
    StrongDual ℝ Xh :=
  let h := abs_galerkinTemamForm_le hb hd1 hd3 Xh u v
  LinearMap.mkContinuous (galerkinTemamForm hb hd1 hd3 Xh u v) h.choose fun w ↦ by
    rw [Real.norm_eq_abs]; exact h.choose_spec w

@[simp, grind =]
theorem galerkinTemamDualL_apply
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Xh : Submodule ℝ (SobolevH10Vec Ω)) (u v w : Xh) :
    galerkinTemamDualL hb hd1 hd3 Xh u v w = galerkinTemamForm hb hd1 hd3 Xh u v w := by
  rfl

/-- Coercivity of any positive combination `c₁ • galerkinL2BilinL + c₂ • galerkinGradBilinL`
on `Xh`. -/
theorem isCoercive_galerkinL2Grad (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCoercive (c₁ • galerkinL2BilinL Ω Xh + c₂ • galerkinGradBilinL Ω Xh) :=
  abstract_isCoercive_scaled (galerkinL2BilinL Ω Xh) (galerkinGradBilinL Ω Xh)
    (fun v ↦ galerkinL2BilinL_apply Ω Xh v v) (fun v ↦ galerkinGradBilinL_apply Ω Xh v v)
    (fun v ↦ by
      rw [galerkinL2Form_apply, velocityL2Form_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _)
    (fun v ↦ by
      rw [galerkinGradForm_apply, velocityGradForm_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _)
    (norm_sq_eq_galerkinL2_add_galerkinGrad Xh) hc₁ hc₂

/-- Shared Crank–Nicolson velocity bilinear operator `(1 / dt) (u, v) + (νBar / 2) (∇ u, ∇ v)`
used by both Sub-problem 1 and Sub-problem 2 (`\eqref{sbp1}`–`\eqref{sbp2}`). -/
def effCNVelocityBilin (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  (1 / dt) • galerkinL2BilinL Ω Xh + (νBar / 2) • galerkinGradBilinL Ω Xh

theorem effCNVelocityBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) :
    effCNVelocityBilin Ω Xh dt νBar =
      (1 / dt) • galerkinL2BilinL Ω Xh + (νBar / 2) • galerkinGradBilinL Ω Xh := by rfl

@[simp, grind =]
theorem effCNVelocityBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) (u v : Xh) :
    effCNVelocityBilin Ω Xh dt νBar u v =
      (1 / dt) * galerkinL2Form Xh u v + (νBar / 2) * galerkinGradForm Xh u v := by
  simp only [effCNVelocityBilin_def, add_apply, smul_apply, smul_eq_mul,
    galerkinL2BilinL_apply, galerkinGradBilinL_apply]

/-- Shared Crank–Nicolson magnetic bilinear operator `(1 / dt) (B, χ) + (γBar / 2) (∇ B, ∇ χ)`
used by both Sub-problem 1 and Sub-problem 2 (`\eqref{sbp1}`–`\eqref{sbp2}`). -/
def effCNMagneticBilin (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  (1 / dt) • galerkinL2BilinL Ω Xh + (γBar / 2) • galerkinGradBilinL Ω Xh

theorem effCNMagneticBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) :
    effCNMagneticBilin Ω Xh dt γBar =
      (1 / dt) • galerkinL2BilinL Ω Xh + (γBar / 2) • galerkinGradBilinL Ω Xh := by rfl

@[simp, grind =]
theorem effCNMagneticBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) (B χ : Xh) :
    effCNMagneticBilin Ω Xh dt γBar B χ =
      (1 / dt) * galerkinL2Form Xh B χ + (γBar / 2) * galerkinGradForm Xh B χ := by
  simp only [effCNMagneticBilin_def, add_apply, smul_apply, smul_eq_mul,
    galerkinL2BilinL_apply, galerkinGradBilinL_apply]

/-- Coercivity of `effCNVelocityBilin` on `Xh` whenever `0 < dt` and `0 < νBar`. -/
theorem effCNVelocityBilin_coercive (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {dt νBar : ℝ} (hdt : 0 < dt) (hν : 0 < νBar) :
    IsCoercive (effCNVelocityBilin Ω Xh dt νBar) :=
  isCoercive_galerkinL2Grad Ω Xh (div_pos one_pos hdt) (half_pos hν)

/-- Coercivity of `effCNMagneticBilin` on `Xh` whenever `0 < dt` and `0 < γBar`. -/
theorem effCNMagneticBilin_coercive (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {dt γBar : ℝ} (hdt : 0 < dt) (hγ : 0 < γBar) :
    IsCoercive (effCNMagneticBilin Ω Xh dt γBar) :=
  isCoercive_galerkinL2Grad Ω Xh (div_pos one_pos hdt) (half_pos hγ)

/-- Weak Galerkin mixed formulation of Sub-problem 1 (`Algorithm 5`, `\eqref{sbp1}`). -/
def IsWeakEffAlgoCNSubproblem1 (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf : L2Vec Ω) (uCurr BCurr uTilde BTilde : Xh)
    (pCurr lamCurr : Qh) (uHatNext BHatNext : Xh) (pHatNext lamHatNext : Qh) : Prop :=
  (∀ vh : Xh, effCNVelocityBilin Ω Xh dt νBar uHatNext vh +
      galerkinDivPressureBilin Ω Xh Qh vh ((1 / 2 : ℝ) • pHatNext) =
    ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ + (1 / dt) * galerkinL2Form Xh uCurr vh -
      (νBar / 2) * galerkinGradForm Xh uCurr vh - νPrime * galerkinGradForm Xh uTilde vh -
      (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh vh pCurr) ∧
  uHatNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh, effCNMagneticBilin Ω Xh dt γBar BHatNext χh +
      galerkinDivPressureBilin Ω Xh Qh χh ((1 / 2 : ℝ) • lamHatNext) =
    ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ + (1 / dt) * galerkinL2Form Xh BCurr χh -
      (γBar / 2) * galerkinGradForm Xh BCurr χh - γPrime * galerkinGradForm Xh BTilde χh -
      (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh χh lamCurr) ∧
  BHatNext ∈ discretelyDivFreeSubmodule Xh Qh

@[grind =]
theorem isWeakEffAlgoCNSubproblem1_iff (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (dt νBar νPrime γBar γPrime : ℝ)
    (fNextHalf gCurlNextHalf : L2Vec Ω) (uCurr BCurr uTilde BTilde : Xh)
    (pCurr lamCurr : Qh) (uHatNext BHatNext : Xh) (pHatNext lamHatNext : Qh) :
    IsWeakEffAlgoCNSubproblem1 Xh Qh dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
        uCurr BCurr uTilde BTilde pCurr lamCurr uHatNext BHatNext pHatNext lamHatNext ↔
      (∀ vh : Xh, effCNVelocityBilin Ω Xh dt νBar uHatNext vh +
          galerkinDivPressureBilin Ω Xh Qh vh ((1 / 2 : ℝ) • pHatNext) =
        ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ + (1 / dt) * galerkinL2Form Xh uCurr vh -
          (νBar / 2) * galerkinGradForm Xh uCurr vh - νPrime * galerkinGradForm Xh uTilde vh -
          (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh vh pCurr) ∧
      uHatNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh, effCNMagneticBilin Ω Xh dt γBar BHatNext χh +
          galerkinDivPressureBilin Ω Xh Qh χh ((1 / 2 : ℝ) • lamHatNext) =
        ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ + (1 / dt) * galerkinL2Form Xh BCurr χh -
          (γBar / 2) * galerkinGradForm Xh BCurr χh - γPrime * galerkinGradForm Xh BTilde χh -
          (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh χh lamCurr) ∧
      BHatNext ∈ discretelyDivFreeSubmodule Xh Qh := by rfl

/-- Weak Galerkin mixed formulation of Sub-problem 2 (`Algorithm 5`, `\eqref{sbp2}`). -/
def IsWeakEffAlgoCNSubproblem2 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : Xh) (pBreveNext lamBreveNext : Qh) : Prop :=
  (∀ vh : Xh, effCNVelocityBilin Ω Xh dt νBar uBreveNext vh +
      galerkinDivPressureBilin Ω Xh Qh vh ((1 / 2 : ℝ) • pBreveNext) =
    s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh) ∧
  uBreveNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh, effCNMagneticBilin Ω Xh dt γBar BBreveNext χh +
      galerkinDivPressureBilin Ω Xh Qh χh ((1 / 2 : ℝ) • lamBreveNext) =
    galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh) ∧
  BBreveNext ∈ discretelyDivFreeSubmodule Xh Qh

@[grind =]
theorem isWeakEffAlgoCNSubproblem2_iff
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (s dt νBar γBar : ℝ) (uTilde BTilde uBreveNext BBreveNext : Xh)
    (pBreveNext lamBreveNext : Qh) :
    IsWeakEffAlgoCNSubproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
        uBreveNext BBreveNext pBreveNext lamBreveNext ↔
      (∀ vh : Xh, effCNVelocityBilin Ω Xh dt νBar uBreveNext vh +
          galerkinDivPressureBilin Ω Xh Qh vh ((1 / 2 : ℝ) • pBreveNext) =
        s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh) ∧
      uBreveNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh, effCNMagneticBilin Ω Xh dt γBar BBreveNext χh +
          galerkinDivPressureBilin Ω Xh Qh χh ((1 / 2 : ℝ) • lamBreveNext) =
        galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh) ∧
      BBreveNext ∈ discretelyDivFreeSubmodule Xh Qh := by rfl

/-- Shared Galerkin mixed saddle-point existence and uniqueness for any coercive bilinear operator
`a` and nonzero pressure weight `κ`. -/
theorem existsUnique_galerkinSaddleSingle
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {a : Xh →L[ℝ] Xh →L[ℝ] ℝ} (ha : IsCoercive a)
    {β κ : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hκ : κ ≠ 0) (ℓ : StrongDual ℝ Xh) :
    ∃! up : Xh × Qh,
      (∀ vh : Xh, a up.1 vh + galerkinDivPressureBilin Ω Xh Qh vh (κ • up.2) = ℓ vh) ∧
      up.1 ∈ discretelyDivFreeSubmodule Xh Qh := by
  have hinf0 := galerkinDivPressureBilin_flip_satisfiesInfSupWith hb Xh Qh hBB
  rcases hinf0 with ⟨β', _, hinf⟩
  refine abstract_existsUnique_saddleSingle Xh Qh (discretelyDivFreeSubmodule Xh Qh)
    (divPressureBilin Ω) (fun u0 ↦ ?_) ha hinf hκ ℓ
  rw [mem_discretelyDivFreeSubmodule_iff]
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · have h0 := h ⟨q, hq⟩
    rwa [divPressureBilin_apply, neg_eq_zero] at h0
  · rw [divPressureBilin_apply, neg_eq_zero]
    exact h q.1 q.2

private theorem abstract_existsUnique_saddlePair {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {Z : Submodule ℝ E} {b : E → F → ℝ} {a₁ a₂ : E → E → ℝ} {κ : ℝ} {ℓ₁ ℓ₂ : E → ℝ}
    (h1 : ∃! up : E × F, (∀ vh : E, a₁ up.1 vh + b vh (κ • up.2) = ℓ₁ vh) ∧ up.1 ∈ Z)
    (h2 : ∃! Bl : E × F, (∀ χh : E, a₂ Bl.1 χh + b χh (κ • Bl.2) = ℓ₂ χh) ∧ Bl.1 ∈ Z) :
    ∃! sol : (E × E) × (F × F),
      (∀ vh : E, a₁ sol.1.1 vh + b vh (κ • sol.2.1) = ℓ₁ vh) ∧ sol.1.1 ∈ Z ∧
      (∀ χh : E, a₂ sol.1.2 χh + b χh (κ • sol.2.2) = ℓ₂ χh) ∧ sol.1.2 ∈ Z := by
  rcases h1 with ⟨⟨u, p⟩, hu, huU⟩
  rcases h2 with ⟨⟨B, lam⟩, hB, hBU⟩
  refine ⟨((u, B), (p, lam)), ⟨hu.1, hu.2, hB.1, hB.2⟩, ?_⟩
  rintro ⟨⟨u', B'⟩, ⟨p', lam'⟩⟩ ⟨ha, hb, hc, hd⟩
  have e1 := huU (u', p') ⟨ha, hb⟩
  have e2 := hBU (B', lam') ⟨hc, hd⟩
  have eu : u' = u := congrArg Prod.fst e1
  have eB : B' = B := congrArg Prod.fst e2
  have ep : p' = p := congrArg Prod.snd e1
  have elam : lam' = lam := congrArg Prod.snd e2
  subst eu; subst eB; subst ep; subst elam; rfl

/-- Shared decoupled velocity-magnetic Galerkin mixed saddle-point solver on `(Xh, Qh)`. -/
theorem existsUnique_galerkinSaddlePair
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh]
    {a₁ a₂ : Xh →L[ℝ] Xh →L[ℝ] ℝ} (ha₁ : IsCoercive a₁) (ha₂ : IsCoercive a₂)
    {β κ : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hκ : κ ≠ 0)
    (ℓ₁ ℓ₂ : StrongDual ℝ Xh) :
    ∃! sol : (Xh × Xh) × (Qh × Qh),
      (∀ vh : Xh, a₁ sol.1.1 vh + galerkinDivPressureBilin Ω Xh Qh vh (κ • sol.2.1) = ℓ₁ vh) ∧
      sol.1.1 ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh, a₂ sol.1.2 χh + galerkinDivPressureBilin Ω Xh Qh χh (κ • sol.2.2) = ℓ₂ χh) ∧
      sol.1.2 ∈ discretelyDivFreeSubmodule Xh Qh :=
  @abstract_existsUnique_saddlePair Xh Qh _ _ _ _ (discretelyDivFreeSubmodule Xh Qh)
    (fun vh q ↦ galerkinDivPressureBilin Ω Xh Qh vh q) (fun u vh ↦ a₁ u vh) (fun B χh ↦ a₂ B χh)
    κ ℓ₁ ℓ₂
    (existsUnique_galerkinSaddleSingle hb Xh Qh ha₁ hBB hκ ℓ₁)
    (existsUnique_galerkinSaddleSingle hb Xh Qh ha₂ hBB hκ ℓ₂)

/-- Unique solvability of weak Sub-problem 1 (`Algorithm 5`, `\eqref{sbp1}`) on complete Hilbert
subspaces `(Xh, Qh)` satisfying `IsGradBabuskaBrezziWith Xh Qh β`, using the shared Brezzi
operators `effCNVelocityBilin` and `effCNMagneticBilin`. -/
theorem existsUnique_weakEffAlgoCNSubproblem1
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {β dt νBar γBar : ℝ}
    (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hdt : 0 < dt) (hν : 0 < νBar) (hγ : 0 < γBar)
    (νPrime γPrime : ℝ) (fNextHalf gCurlNextHalf : L2Vec Ω)
    (uCurr BCurr uTilde BTilde : Xh) (pCurr lamCurr : Qh) :
    ∃! sol : (Xh × Xh) × (Qh × Qh),
      IsWeakEffAlgoCNSubproblem1 Xh Qh dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
        uCurr BCurr uTilde BTilde pCurr lamCurr sol.1.1 sol.1.2 sol.2.1 sol.2.2 := by
  let b := galerkinDivPressureBilin Ω Xh Qh
  let ℓ₁ : StrongDual ℝ Xh :=
    (innerSL ℝ fNextHalf).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
    (1 / dt) • galerkinL2BilinL Ω Xh uCurr - (νBar / 2) • galerkinGradBilinL Ω Xh uCurr -
    νPrime • galerkinGradBilinL Ω Xh uTilde - (1 / 2 : ℝ) • b.flip pCurr
  let ℓ₂ : StrongDual ℝ Xh :=
    (innerSL ℝ gCurlNextHalf).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
    (1 / dt) • galerkinL2BilinL Ω Xh BCurr - (γBar / 2) • galerkinGradBilinL Ω Xh BCurr -
    γPrime • galerkinGradBilinL Ω Xh BTilde - (1 / 2 : ℝ) • b.flip lamCurr
  have hℓ₁ (vh : Xh) : ℓ₁ vh = ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ +
      (1 / dt) * galerkinL2Form Xh uCurr vh - (νBar / 2) * galerkinGradForm Xh uCurr vh -
      νPrime * galerkinGradForm Xh uTilde vh -
      (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh vh pCurr := by
    simp only [ℓ₁, b, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, galerkinL2BilinL_apply, galerkinGradBilinL_apply, smul_eq_mul]
  have hℓ₂ (χh : Xh) : ℓ₂ χh = ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ +
      (1 / dt) * galerkinL2Form Xh BCurr χh - (γBar / 2) * galerkinGradForm Xh BCurr χh -
      γPrime * galerkinGradForm Xh BTilde χh -
      (1 / 2 : ℝ) * galerkinDivPressureBilin Ω Xh Qh χh lamCurr := by
    simp only [ℓ₂, b, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, galerkinL2BilinL_apply, galerkinGradBilinL_apply, smul_eq_mul]
  simpa only [isWeakEffAlgoCNSubproblem1_iff, hℓ₁, hℓ₂] using
    existsUnique_galerkinSaddlePair hb Xh Qh (effCNVelocityBilin_coercive Ω Xh hdt hν)
      (effCNMagneticBilin_coercive Ω Xh hdt hγ) hBB (by norm_num) ℓ₁ ℓ₂

/-- Unique solvability of weak Sub-problem 2 (`Algorithm 5`, `\eqref{sbp2}`) on complete Hilbert
subspaces `(Xh, Qh)` satisfying `IsGradBabuskaBrezziWith Xh Qh β`, using the exact same shared
Brezzi operators `effCNVelocityBilin` and `effCNMagneticBilin`. -/
theorem existsUnique_weakEffAlgoCNSubproblem2
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {β s dt νBar γBar : ℝ}
    (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hdt : 0 < dt) (hν : 0 < νBar) (hγ : 0 < γBar)
    (uTilde BTilde : Xh) :
    ∃! sol : (Xh × Xh) × (Qh × Qh),
      IsWeakEffAlgoCNSubproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
        sol.1.1 sol.1.2 sol.2.1 sol.2.2 := by
  let ℓ₁ : StrongDual ℝ Xh := s • galerkinTemamDualL hb hd1 hd3 Xh BTilde BTilde -
    galerkinTemamDualL hb hd1 hd3 Xh uTilde uTilde
  let ℓ₂ : StrongDual ℝ Xh := galerkinTemamDualL hb hd1 hd3 Xh BTilde uTilde -
    galerkinTemamDualL hb hd1 hd3 Xh uTilde BTilde
  have hℓ₁ (vh : Xh) : ℓ₁ vh = s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh := by
    simp only [ℓ₁, sub_apply, smul_apply, galerkinTemamDualL_apply, smul_eq_mul]
  have hℓ₂ (χh : Xh) : ℓ₂ χh = galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh := by
    simp only [ℓ₂, sub_apply, galerkinTemamDualL_apply]
  simpa only [isWeakEffAlgoCNSubproblem2_iff, hℓ₁, hℓ₂] using
    existsUnique_galerkinSaddlePair hb Xh Qh (effCNVelocityBilin_coercive Ω Xh hdt hν)
      (effCNMagneticBilin_coercive Ω Xh hdt hγ) hBB (by norm_num) ℓ₁ ℓ₂

end WeakInstances

end WeakAndPositivityCN

section WeakSuperpositionCN

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abstract_cn_combine_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L2 Gr : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Div : E → F → ℝ)
    (hDiv_add : ∀ v q1 q2, Div v (q1 + q2) = Div v q1 + Div v q2)
    (hDiv_smul : ∀ v (c : ℝ) q, Div v (c • q) = c * Div v q)
    {dt μBar μPrime rhs2 fTerm : ℝ} (xi : ℝ)
    {wCurr wTilde wHatNext wBreveNext vh : E} {qCurr qHatNext qBreveNext : F}
    (eq1 : (1 / dt) * L2 wHatNext vh + (μBar / 2) * Gr wHatNext vh +
        Div vh ((1 / 2 : ℝ) • qHatNext) =
      fTerm + (1 / dt) * L2 wCurr vh - (μBar / 2) * Gr wCurr vh -
        μPrime * Gr wTilde vh - (1 / 2 : ℝ) * Div vh qCurr)
    (eq2 : (1 / dt) * L2 wBreveNext vh + (μBar / 2) * Gr wBreveNext vh +
        Div vh ((1 / 2 : ℝ) • qBreveNext) = rhs2) :
    L2 ((1 / dt) • ((wHatNext + xi • wBreveNext) - wCurr)) vh =
      xi * rhs2 - μBar * Gr (cnAvg wCurr (wHatNext + xi • wBreveNext)) vh -
        μPrime * Gr wTilde vh - Div vh (cnAvg qCurr (qHatNext + xi • qBreveNext)) + fTerm := by
  have hL2 : L2 ((1 / dt) • ((wHatNext + xi • wBreveNext) - wCurr)) vh =
      (1 / dt) * L2 wHatNext vh + xi * ((1 / dt) * L2 wBreveNext vh) -
        (1 / dt) * L2 wCurr vh := by
    simp only [map_smul, map_sub, map_add, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, smul_eq_mul]; ring
  have hGr : Gr (cnAvg wCurr (wHatNext + xi • wBreveNext)) vh =
      (1 / 2 : ℝ) * Gr wCurr vh + (1 / 2 : ℝ) * Gr wHatNext vh +
        xi * ((1 / 2 : ℝ) * Gr wBreveNext vh) := by
    simp only [cnAvg_apply, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul]; ring
  have hDiv : Div vh (cnAvg qCurr (qHatNext + xi • qBreveNext)) =
      (1 / 2 : ℝ) * Div vh qCurr + Div vh ((1 / 2 : ℝ) • qHatNext) +
        xi * Div vh ((1 / 2 : ℝ) • qBreveNext) := by
    rw [cnAvg_apply, hDiv_smul, hDiv_add, hDiv_add, hDiv_smul, hDiv_smul, hDiv_smul]; ring
  rw [hL2, hGr, hDiv]
  linear_combination eq1 + xi * eq2

private lemma weak_effAlgCN_combine_eq (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) {dt μBar μPrime rhs2 fTerm : ℝ} (xi : ℝ)
    {wCurr wTilde wHatNext wBreveNext vh : Xh} {qCurr qHatNext qBreveNext : Qh}
    (eq1 : (1 / dt) * galerkinL2Form Xh wHatNext vh +
        (μBar / 2) * galerkinGradForm Xh wHatNext vh +
        divPressureBilin Ω vh.1 ((1 / 2 : ℝ) • qHatNext).1 =
      fTerm + (1 / dt) * galerkinL2Form Xh wCurr vh -
        (μBar / 2) * galerkinGradForm Xh wCurr vh - μPrime * galerkinGradForm Xh wTilde vh -
        (1 / 2 : ℝ) * divPressureBilin Ω vh.1 qCurr.1)
    (eq2 : (1 / dt) * galerkinL2Form Xh wBreveNext vh +
        (μBar / 2) * galerkinGradForm Xh wBreveNext vh +
        divPressureBilin Ω vh.1 ((1 / 2 : ℝ) • qBreveNext).1 = rhs2) :
    galerkinL2Form Xh ((1 / dt) • ((wHatNext + xi • wBreveNext) - wCurr)) vh =
      xi * rhs2 - μBar * galerkinGradForm Xh (cnAvg wCurr (wHatNext + xi • wBreveNext)) vh -
        μPrime * galerkinGradForm Xh wTilde vh -
        divPressureBilin Ω vh.1 (cnAvg qCurr (qHatNext + xi • qBreveNext)).1 + fTerm :=
  abstract_cn_combine_eq (galerkinL2Form Xh) (galerkinGradForm Xh)
    (fun (v : Xh) (q : Qh) ↦ divPressureBilin Ω v.1 q.1)
    (fun v q1 q2 ↦ by simp only [Submodule.coe_add, map_add])
    (fun v c q ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]) xi eq1 eq2

private lemma abstract_cn_scalar_combine
    {lhsF lhs1 lhs2 t11 t21 t12 t22 g1 g2 gn1 gn2 g1p g2p d1 d2 a1 z h_step gB2 f1 f2
      dis s0 absS0 s xi νBar νPrime γBar γPrime : ℝ}
    (hsc : lhsF = xi * (-dis + s0) + (1 - xi) * absS0)
    (hu : lhs1 = -xi * t11 + s * xi * t21 - νBar * g1 - νPrime * g1p - d1 - a1 + f1)
    (hB : lhs2 = xi * t22 - xi * t12 - γBar * g2 - γPrime * g2p - d2 - z * h_step * gB2 + f2)
    (hg1 : g1 = gn1) (hg2 : g2 = gn2) :
    lhsF = lhs1 + s * lhs2 + xi * t11 - s * xi * t21 + νBar * gn1 + νPrime * g1p + d1 + a1 -
      f1 - s * xi * t22 + s * xi * t12 + s * γBar * gn2 + s * γPrime * g2p + s * d2 +
      s * z * h_step * gB2 - s * f2 + xi * (-dis + s0) + (1 - xi) * absS0 := by
  linear_combination hsc - hu - s * hB + νBar * hg1 + (s * γBar) * hg2

/-- Weak Galerkin superposition theorem: combining solutions of weak Sub-problem 1, weak
Sub-problem 2, `effCNBarAvg`, `effCNScalarXi`, and `effCNUpdateR` yields a full 6-conjunct
`IsAlgoCNDStep` (with `α = 0`, `αM = 0`). -/
theorem weak_effAlgCN_superposition
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (gp : GPAVPair) (s C₀ dt h νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr BCurr uTilde BTilde uHatNext BHatNext uBreveNext BBreveNext : Xh)
    (pCurr lamCurr pHatNext lamHatNext pBreveNext lamBreveNext : Qh) (rCurr : ℝ)
    (h1 : IsWeakEffAlgoCNSubproblem1 Xh Qh dt νBar νPrime γBar γPrime fNextHalf gCurlNextHalf
      uCurr BCurr uTilde BTilde pCurr lamCurr uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsWeakEffAlgoCNSubproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) (hrCurr : 0 < rCurr) :
    let uBarNext := effCNBarAvg uHatNext uBreveNext; let BBarNext := effCNBarAvg BHatNext BBreveNext
    let xi := effCNScalarXi Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr.1 uBarNext.1 BCurr.1 BBarNext.1 rCurr
    let rNext := effCNUpdateR Ω gp s C₀ dt νj γj fNextHalf gCurlNextHalf bs
      uCurr.1 uBarNext.1 BCurr.1 BBarNext.1 rCurr
    IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt 0 0 h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr (uHatNext + xi • uBreveNext)
      BCurr (BHatNext + xi • BBreveNext) uTilde BTilde uBarNext BBarNext
      pCurr (pHatNext + xi • pBreveNext) lamCurr (lamHatNext + xi • lamBreveNext)
      rCurr rNext xi := by
  intro uBarNext BBarNext xi rNext
  rcases h1 with ⟨hm1, hu1, hi1, hB1⟩
  rcases h2 with ⟨hm2, hu2, hi2, hB2⟩
  let uNext := uHatNext + xi • uBreveNext
  let BNext := BHatNext + xi • BBreveNext
  have halgp1 : ∀ vh : Xh,
      galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) vh =
        -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          νBar * galerkinGradForm Xh (cnAvg uCurr uNext) vh -
          νPrime * galerkinGradForm Xh uTilde vh -
          divPressureBilin Ω vh.1 (cnAvg pCurr (pHatNext + xi • pBreveNext)).1 -
          0 * h * galerkinGradForm Xh (uNext - uCurr) vh +
          ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ := fun vh ↦ by
    have eq1 := hm1 vh
    have eq2 := hm2 vh
    simp only [effCNVelocityBilin_apply, galerkinDivPressureBilin_apply] at eq1 eq2
    have hc := weak_effAlgCN_combine_eq Xh Qh xi eq1 eq2
    simp only [zero_mul, sub_zero]
    dsimp only [uNext]
    refine hc.trans (by ring)
  have halgp2 : ∀ χh : Xh,
      galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) χh =
        xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
          γBar * galerkinGradForm Xh (cnAvg BCurr BNext) χh -
          γPrime * galerkinGradForm Xh BTilde χh -
          divPressureBilin Ω χh.1 (cnAvg lamCurr (lamHatNext + xi • lamBreveNext)).1 -
          0 * h * galerkinGradForm Xh (BNext - BCurr) χh +
          ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ := fun χh ↦ by
    have eq1 := hi1 χh
    have eq2 := hi2 χh
    simp only [effCNMagneticBilin_apply, galerkinDivPressureBilin_apply] at eq1 eq2
    have hc := weak_effAlgCN_combine_eq Xh Qh xi eq1 eq2
    simp only [zero_mul, sub_zero]
    dsimp only [BNext]
    refine hc.trans (by ring)
  have hxi_eq : xi = gp.F rNext / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1 :=
    effCN_xi_eq_ratio hdt.le hs hC₀ hν hγ hrCurr
  rw [isAlgoCNDStep_iff]
  refine ⟨halgp1, Submodule.add_mem _ hu1 (Submodule.smul_mem _ xi hu2),
    halgp2, Submodule.add_mem _ hB1 (Submodule.smul_mem _ xi hB2), hxi_eq, ?_⟩
  have hsc0 := effCN_scalarEq_of_F_pos (gp := gp) (fNextHalf := fNextHalf)
    (gCurlNextHalf := gCurlNextHalf) (bs := bs) (uCurr := uCurr.1) (uBarNext := uBarNext.1)
    (BCurr := BCurr.1) (BBarNext := BBarNext.1) (rCurr := rCurr)
    hdt hs hC₀ hν hγ (gp.F_pos hrCurr)
  have hu_c := halgp1 (cnAvg uCurr uNext)
  have hB_c := halgp2 (cnAvg BCurr BNext)
  have hg1 := galerkinGradForm_self_eq_formNorm_sq Xh (cnAvg uCurr uNext)
  have hg2 := galerkinGradForm_self_eq_formNorm_sq Xh (cnAvg BCurr BNext)
  have hcoeU : (cnAvg uCurr uBarNext).1 = cnAvg uCurr.1 uBarNext.1 := by
    simp only [cnAvg_apply, Submodule.coe_smul, Submodule.coe_add]
  have hcoeB : (cnAvg BCurr BBarNext).1 = cnAvg BCurr.1 BBarNext.1 := by
    simp only [cnAvg_apply, Submodule.coe_smul, Submodule.coe_add]
  rw [← hcoeU, ← hcoeB] at hsc0
  dsimp only [uNext, BNext, xi, rNext] at hu_c hB_c hg1 hg2 ⊢
  exact abstract_cn_scalar_combine hsc0 hu_c hB_c hg1 hg2

end WeakSuperpositionCN

end Papers.arxiv_2209_02853

end
