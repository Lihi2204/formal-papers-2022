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

public import Papers.arxiv_2209_02853.ImplementationCN

import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.Gradient

/-!
# Efficient BDF2 GPAV Ensemble Implementation and Positivity

Formalization of Section 4.2 ("BDF2") of John Carter, Daozhi Han, and Nan Jiang, *"Second Order,
Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics Equations"*
(`arXiv:2209.02853`) under standard Lean axioms. Print typos in `Algorithm 6` (`\ref{effAlgBDF2}`)
are normalized to match `Algorithm 2`: truncated `ν'_j^n Δ` / `γ'_j^n Δ` restore `ũ^{n+1}` /
`B̃^{n+1}`, and Sub-problem 2's divergence-free constraints use `ŭ^{n+1}` / `B̆^{n+1}`.

## Main declarations
- Strong-form splitting (`Algorithm 6`, `\ref{effAlgBDF2}`): `IsEffAlgoBDF2Subproblem1`,
  `IsEffAlgoBDF2Subproblem2`, `effAlgBDF2_superposition_equiv`,
  `effAlgBDF2_superposition_forward`, `isAlgoBDF2Step_of_effAlgBDF2`.
- Weak Galerkin mixed formulation & shared-operator Brezzi well-posedness:
  `effBDF2VelocityBilin`, `effBDF2MagneticBilin`, `effBDF2VelocityBilin_coercive`,
  `effBDF2MagneticBilin_coercive`, `IsWeakEffAlgoBDF2Subproblem1`,
  `IsWeakEffAlgoBDF2Subproblem2`, `existsUnique_weakEffAlgoBDF2Subproblem1`,
  `existsUnique_weakEffAlgoBDF2Subproblem2`.
- Scalar updates, positivity (`Theorem 4.2`), and weak superposition:
  `effBDF2BarNext`, `effBDF2BarHalfNext`, `effBDF2ScalarXi`, `effBDF2UpdateRStar`,
  `effBDF2UpdateR`, `effBDF2_recoverR_extrapHalf`, `effBDF2_step_pos_of_F_pos`,
  `effBDF2_step_pos`, `effBDF2_xi_eq_ratio_of_F_pos`, `effBDF2_xi_eq_ratio`,
  `effBDF2_scalarEq_of_F_pos`, `theorem_4_2_posInBDF2_of_F_pos`, `theorem_4_2_posInBDF2`,
  `theorem_4_2_posInBDF2_init`, `weak_effAlgBDF2_superposition`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal SobolevVec Topology

section StrongEffAlgBDF2

/-- Strong-form Sub-problem 1 of the efficient BDF2 GPAV splitting (`Algorithm 6`,
`\eqref{sbp1BDF2}`, `MHD_submit.tex`, lines 715–722), restoring the truncated `Δ \tilde{u}^{n+1}`
and `Δ \tilde{B}^{n+1}` factors. -/
def IsEffAlgoBDF2Subproblem1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 uHatNext Ω ∧ ContDiffOn ℝ 2 BHatNext Ω ∧
  DifferentiableOn ℝ pHatNext Ω ∧ DifferentiableOn ℝ lamHatNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uHatNext ∧ IsClassicalDivergenceFreeOn Ω BHatNext ∧
  (∀ x ∈ Ω, (3 / (2 * dt)) • uHatNext x - νBar • Δ uHatNext x + ∇ pHatNext x =
    fNext x + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x + νPrime • Δ uTilde x) ∧
  (∀ x ∈ Ω, (3 / (2 * dt)) • BHatNext x - γBar • Δ BHatNext x + ∇ lamHatNext x =
    gCurlNext x + (2 / dt) • BCurr x - (1 / (2 * dt)) • BPrev x + γPrime • Δ BTilde x)

@[grind =]
theorem isEffAlgoBDF2Subproblem1_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEffAlgoBDF2Subproblem1 Ω dt νBar νPrime γBar γPrime fNext gCurlNext
        uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext pHatNext lamHatNext ↔
      ContDiffOn ℝ 2 uHatNext Ω ∧ ContDiffOn ℝ 2 BHatNext Ω ∧
      DifferentiableOn ℝ pHatNext Ω ∧ DifferentiableOn ℝ lamHatNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uHatNext ∧ IsClassicalDivergenceFreeOn Ω BHatNext ∧
      (∀ x ∈ Ω, (3 / (2 * dt)) • uHatNext x - νBar • Δ uHatNext x + ∇ pHatNext x =
        fNext x + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x + νPrime • Δ uTilde x) ∧
      (∀ x ∈ Ω, (3 / (2 * dt)) • BHatNext x - γBar • Δ BHatNext x + ∇ lamHatNext x =
        gCurlNext x + (2 / dt) • BCurr x - (1 / (2 * dt)) • BPrev x + γPrime • Δ BTilde x) := by
  rfl

/-- Strong-form Sub-problem 2 of the efficient BDF2 GPAV splitting (`Algorithm 6`,
`\eqref{sbp2BDF2}`, `MHD_submit.tex`, lines 724–731), normalizing `\nabla \cdot \hat{u}` /
`\nabla \cdot \hat{B}` to `\breve{u}` / `\breve{B}`. -/
def IsEffAlgoBDF2Subproblem2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 uBreveNext Ω ∧ ContDiffOn ℝ 2 BBreveNext Ω ∧
  DifferentiableOn ℝ pBreveNext Ω ∧ DifferentiableOn ℝ lamBreveNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uBreveNext ∧ IsClassicalDivergenceFreeOn Ω BBreveNext ∧
  (∀ x ∈ Ω, (3 / (2 * dt)) • uBreveNext x - νBar • Δ uBreveNext x + ∇ pBreveNext x =
    s • directionalConvection BTilde BTilde x - directionalConvection uTilde uTilde x) ∧
  (∀ x ∈ Ω, (3 / (2 * dt)) • BBreveNext x - γBar • Δ BBreveNext x + ∇ lamBreveNext x =
    directionalConvection BTilde uTilde x - directionalConvection uTilde BTilde x)

@[grind =]
theorem isEffAlgoBDF2Subproblem2_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEffAlgoBDF2Subproblem2 Ω s dt νBar γBar uTilde BTilde
        uBreveNext BBreveNext pBreveNext lamBreveNext ↔
      ContDiffOn ℝ 2 uBreveNext Ω ∧ ContDiffOn ℝ 2 BBreveNext Ω ∧
      DifferentiableOn ℝ pBreveNext Ω ∧ DifferentiableOn ℝ lamBreveNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uBreveNext ∧ IsClassicalDivergenceFreeOn Ω BBreveNext ∧
      (∀ x ∈ Ω, (3 / (2 * dt)) • uBreveNext x - νBar • Δ uBreveNext x + ∇ pBreveNext x =
        s • directionalConvection BTilde BTilde x - directionalConvection uTilde uTilde x) ∧
      (∀ x ∈ Ω, (3 / (2 * dt)) • BBreveNext x - γBar • Δ BBreveNext x + ∇ lamBreveNext x =
        directionalConvection BTilde uTilde x - directionalConvection uTilde BTilde x) := by
  rfl

private lemma isClassicalDivergenceFreeOn_add_smul_bdf2 {d : ℕ}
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

private lemma effAlgBDF2_pointwise_superposition_iff {d : ℕ}
    {uPrev uCurr uNext uBreve : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pNext pBreve : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {dt μBar : ℝ} (xi : ℝ)
    {g rhsBreve : EuclideanSpace ℝ (Fin d)}
    (huNext : ContDiffAt ℝ 2 uNext x) (huBreve : ContDiffAt ℝ 2 uBreve x)
    (hpNext : DifferentiableAt ℝ pNext x) (hpBreve : DifferentiableAt ℝ pBreve x)
    (h2 : (3 / (2 * dt)) • uBreve x - μBar • Δ uBreve x + ∇ pBreve x = rhsBreve) :
    (3 / (2 * dt)) • (uNext - xi • uBreve) x - μBar • Δ (uNext - xi • uBreve) x +
        ∇ (pNext - xi • pBreve) x =
      g + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x ↔
      bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
        xi • rhsBreve + μBar • Δ uNext x - ∇ pNext x + g := by
  have hS : ContDiffAt ℝ 2 (xi • uBreve) x := huBreve.const_smul xi
  have hlapH : Δ (uNext - xi • uBreve) x = Δ uNext x - xi • Δ uBreve x := by
    rw [ContDiffAt.laplacian_sub huNext hS, InnerProductSpace.laplacian_smul xi huBreve]
  have hgradH : ∇ (pNext - xi • pBreve) x = ∇ pNext x - xi • ∇ pBreve x := by
    rw [TauCeti.gradient_sub hpNext (hpBreve.const_smul xi), TauCeti.gradient_const_smul,
      starRingEnd_apply, star_trivial]
  rw [hlapH, hgradH, bdf2Diff_def]
  have h2x := congrArg (xi • ·) h2
  have h3c : (3 : ℝ) / (2 * dt) = (1 / (2 * dt)) * 3 := by ring
  have h2c : (2 : ℝ) / dt = (1 / (2 * dt)) * 4 := by ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_add, smul_sub, smul_smul, h3c, h2c] at h2x ⊢
  constructor <;> intro h <;> ext i <;>
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h <;>
    have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h2x <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h' h2i ⊢ <;>
    linarith

/-- Exact equivalence between BDF2 Sub-problem 1 (`\eqref{sbp1BDF2}`) evaluated at
`(uNext - xi • uBreveNext, ...)` and the strong-form momentum, induction, divergence-free,
and regularity conditions of `IsAlgoBDF2Step` (`MHD_submit.tex`, lines 711–732). -/
theorem effAlgBDF2_superposition_equiv {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (s dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext lamNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) (xi : ℝ)
    (h2 : IsEffAlgoBDF2Subproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext) :
    IsEffAlgoBDF2Subproblem1 Ω dt νBar νPrime γBar γPrime fNext gCurlNext
        uPrev uCurr BPrev BCurr uTilde BTilde
        (uNext - xi • uBreveNext) (BNext - xi • BBreveNext)
        (pNext - xi • pBreveNext) (lamNext - xi • lamBreveNext) ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
      (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
      (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) := by
  rcases h2 with ⟨hu2, hB2, hp2, hlam2, hu2Div, hB2Div, hm2, hi2⟩
  have hmom (huN : ContDiffOn ℝ 2 uNext Ω) (hpN : DifferentiableOn ℝ pNext Ω) {x} (hx : x ∈ Ω) :
      ((3 / (2 * dt)) • (uNext - xi • uBreveNext) x - νBar • Δ (uNext - xi • uBreveNext) x +
          ∇ (pNext - xi • pBreveNext) x =
        fNext x + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x + νPrime • Δ uTilde x) ↔
      (bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) := by
    have hnh := hΩ.mem_nhds hx
    have hiff := effAlgBDF2_pointwise_superposition_iff xi
      (uPrev := uPrev) (uCurr := uCurr) (g := fNext x + νPrime • Δ uTilde x)
      (huN.contDiffAt hnh) (hu2.contDiffAt hnh)
      (hpN.differentiableAt hnh) (hp2.differentiableAt hnh) (hm2 x hx)
    simp only [smul_sub, smul_smul, mul_comm xi s] at hiff
    rw [show fNext x + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x + νPrime • Δ uTilde x =
        (fNext x + νPrime • Δ uTilde x) + (2 / dt) • uCurr x - (1 / (2 * dt)) • uPrev x by abel,
      hiff]
    exact ⟨fun h ↦ by simp only [neg_smul] at h ⊢; rw [h]; abel,
      fun h ↦ by simp only [neg_smul] at h ⊢; rw [h]; abel⟩
  have hind (hBN : ContDiffOn ℝ 2 BNext Ω) (hlamN : DifferentiableOn ℝ lamNext Ω)
      {x} (hx : x ∈ Ω) :
      ((3 / (2 * dt)) • (BNext - xi • BBreveNext) x - γBar • Δ (BNext - xi • BBreveNext) x +
          ∇ (lamNext - xi • lamBreveNext) x =
        gCurlNext x + (2 / dt) • BCurr x - (1 / (2 * dt)) • BPrev x + γPrime • Δ BTilde x) ↔
      (bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) := by
    have hnh := hΩ.mem_nhds hx
    have hiff := effAlgBDF2_pointwise_superposition_iff xi
      (uPrev := BPrev) (uCurr := BCurr) (g := gCurlNext x + γPrime • Δ BTilde x)
      (hBN.contDiffAt hnh) (hB2.contDiffAt hnh)
      (hlamN.differentiableAt hnh) (hlam2.differentiableAt hnh) (hi2 x hx)
    simp only [smul_sub] at hiff
    rw [show gCurlNext x + (2 / dt) • BCurr x - (1 / (2 * dt)) • BPrev x +
        γPrime • Δ BTilde x =
        (gCurlNext x + γPrime • Δ BTilde x) + (2 / dt) • BCurr x - (1 / (2 * dt)) • BPrev x by
          abel,
      hiff]
    exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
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
    refine ⟨huN, hBN, hpN, hlamN, ?_, ?_,
      fun x hx ↦ (hmom huN hpN hx).mp (hm1 x hx),
      fun x hx ↦ (hind hBN hlamN hx).mp (hi1 x hx)⟩
    · simpa only [sub_add_cancel] using
        isClassicalDivergenceFreeOn_add_smul_bdf2 hΩ xi hu1Div hu2Div
    · simpa only [sub_add_cancel] using
        isClassicalDivergenceFreeOn_add_smul_bdf2 hΩ xi hB1Div hB2Div
  · rintro ⟨huN, hBN, hpN, hlamN, huDiv, hBDiv, hm, hi⟩
    refine ⟨huN.sub (hu2.const_smul xi), hBN.sub (hB2.const_smul xi),
      hpN.sub (hp2.const_smul xi), hlamN.sub (hlam2.const_smul xi), ?_, ?_,
      fun x hx ↦ (hmom huN hpN hx).mpr (hm x hx),
      fun x hx ↦ (hind hBN hlamN hx).mpr (hi x hx)⟩
    · simpa only [sub_eq_add_neg, neg_smul] using
        isClassicalDivergenceFreeOn_add_smul_bdf2 hΩ (-xi) huDiv hu2Div
    · simpa only [sub_eq_add_neg, neg_smul] using
        isClassicalDivergenceFreeOn_add_smul_bdf2 hΩ (-xi) hBDiv hB2Div

/-- Forward strong-form superposition for `Algorithm 6` (`\ref{effAlgBDF2}`): combining solutions
of Sub-problems 1 and 2 with scalar `xi` yields the strong-form PDE and regularity conditions of
`IsAlgoBDF2Step`. -/
theorem effAlgBDF2_superposition_forward {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (s dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext uPrev uCurr BPrev BCurr uTilde BTilde
      uHatNext BHatNext uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ) (xi : ℝ)
    (h1 : IsEffAlgoBDF2Subproblem1 Ω dt νBar νPrime γBar γPrime fNext gCurlNext
      uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsEffAlgoBDF2Subproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext) :
    let uNext := uHatNext + xi • uBreveNext; let BNext := BHatNext + xi • BBreveNext
    let pNext := pHatNext + xi • pBreveNext; let lamNext := lamHatNext + xi • lamBreveNext
    ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
    DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
    IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
    (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
      -xi • directionalConvection uTilde uTilde x +
        (s * xi) • directionalConvection BTilde BTilde x +
        νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
    (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
      xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
        γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) := by
  intro uNext BNext pNext lamNext
  refine (effAlgBDF2_superposition_equiv hΩ s dt νBar νPrime γBar γPrime fNext gCurlNext
    uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde uBreveNext BBreveNext pNext lamNext
    pBreveNext lamBreveNext xi h2).mp ?_
  simpa only [uNext, BNext, pNext, lamNext, add_sub_cancel_right] using h1

/-- Full strong-form implication from BDF2 Sub-problems 1 & 2 and the scalar update to
`IsAlgoBDF2Step` when `uTilde, BTilde` are `C²` on `Ω`. -/
theorem isAlgoBDF2Step_of_effAlgBDF2 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (gp : GPAVPair) (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uPrev uCurr BPrev BCurr uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext uHatNext BHatNext uBreveNext BBreveNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pHatNext lamHatNext pBreveNext lamBreveNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (rStarCurr rStarNext xi : ℝ)
    (huTilde : ContDiffOn ℝ 2 uTilde Ω) (hBTilde : ContDiffOn ℝ 2 BTilde Ω)
    (h1 : IsEffAlgoBDF2Subproblem1 Ω dt νBar νPrime γBar γPrime fNext gCurlNext
      uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsEffAlgoBDF2Subproblem2 Ω s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext)
    (hxi : xi = gp.F rStarNext / strongShiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext)
    (hscalar :
      let uNext := uHatNext + xi • uBreveNext; let BNext := BHatNext + xi • BBreveNext
      let pNext := pHatNext + xi • pBreveNext; let lamNext := lamHatNext + xi • lamBreveNext
      let s0 := (∫ x in Ω, ⟪fNext x, uBarNext x⟫_ℝ) +
        (∫ x in Ω, s * ⟪gCurlNext x, BBarNext x⟫_ℝ) + bs
      (gp.F rStarNext - gp.F rStarCurr) / dt =
        (∫ x in Ω, ⟪uNext x, bdf2Diff dt (uPrev x) (uCurr x) (uNext x)⟫_ℝ) +
          (∫ x in Ω, s * ⟪BNext x, bdf2Diff dt (BPrev x) (BCurr x) (BNext x)⟫_ℝ) -
          (∫ x in Ω, ⟪uNext x, -xi • directionalConvection uTilde uTilde x +
            (s * xi) • directionalConvection BTilde BTilde x +
            νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x⟫_ℝ) -
          (∫ x in Ω, s * ⟪BNext x, xi • directionalConvection BTilde uTilde x -
            xi • directionalConvection uTilde BTilde x +
            γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x⟫_ℝ) +
          xi * (-(∫ x in Ω,
              (νj * ∑ i : Fin d, ‖fderiv ℝ uBarNext x (EuclideanSpace.single i 1)‖ ^ 2 +
               s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarNext x (EuclideanSpace.single i 1)‖ ^ 2)) + s0) +
          (1 - xi) * |s0|) :
    IsAlgoBDF2Step Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNext gCurlNext bs
      uPrev uCurr (uHatNext + xi • uBreveNext) BPrev BCurr (BHatNext + xi • BBreveNext)
      uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext
      (pHatNext + xi • pBreveNext) (lamHatNext + xi • lamBreveNext) rStarCurr rStarNext xi := by
  obtain ⟨huN, hBN, hpN, hlamN, huD, hBD, hm, hi⟩ :=
    effAlgBDF2_superposition_forward hΩ s dt νBar νPrime γBar γPrime fNext gCurlNext
      uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext uBreveNext BBreveNext
      pHatNext lamHatNext pBreveNext lamBreveNext xi h1 h2
  rw [isAlgoBDF2Step_iff]
  exact ⟨huN, hBN, huTilde, hBTilde, hpN, hlamN, huD, hBD, hm, hi, hxi, hscalar⟩

end StrongEffAlgBDF2

section ScalarPositivityBDF2

/-- Second-order BDF2 auxiliary bar sum `vBar^{n+1} = vHat^{n+1} + vBreve^{n+1}`
(`MHD_submit.tex`, line 735). -/
def effBDF2BarNext {E : Type*} [Add E] (vHat vBreve : E) : E := vHat + vBreve

theorem effBDF2BarNext_def {E : Type*} [Add E] (vHat vBreve : E) :
    effBDF2BarNext vHat vBreve = vHat + vBreve := by rfl

@[simp, grind =]
theorem effBDF2BarNext_apply {E : Type*} [Add E] (vHat vBreve : E) :
    effBDF2BarNext vHat vBreve = vHat + vBreve := by rfl

/-- Second-order BDF2 auxiliary half-step extrapolation
`vBar^{n+3/2} = (3/2) vBar^{n+1} - (1/2) v^n` (`MHD_submit.tex`, line 736). -/
def effBDF2BarHalfNext {E : Type*} [AddCommGroup E] [Module ℝ E] (vCurr vBarNext : E) : E :=
  bdf2ExtrapHalf vCurr vBarNext

theorem effBDF2BarHalfNext_def {E : Type*} [AddCommGroup E] [Module ℝ E] (vCurr vBarNext : E) :
    effBDF2BarHalfNext vCurr vBarNext = bdf2ExtrapHalf vCurr vBarNext := by rfl

@[simp, grind =]
theorem effBDF2BarHalfNext_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (vCurr vBarNext : E) :
    effBDF2BarHalfNext vCurr vBarNext = (3 / 2 : ℝ) • vBarNext - (1 / 2 : ℝ) • vCurr := by
  rw [effBDF2BarHalfNext_def, bdf2ExtrapHalf_def]

/-- Explicit linear update `\eqref{scalarBDF}` for the BDF2 GPAV ratio `ξ_j`
(`MHD_submit.tex`, lines 739–745). -/
def effBDF2ScalarXi {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr : ℝ) : ℝ :=
  let D := discreteDissipation Ω s νj γj uBarNext BBarNext
  let S₀ := weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs
  let uBarHalfNext := effBDF2BarHalfNext uCurr uBarNext
  let BBarHalfNext := effBDF2BarHalfNext BCurr BBarNext
  (gp.F rStarCurr + |S₀| * dt) /
    (shiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext + dt * D + dt * (|S₀| - S₀))

theorem effBDF2ScalarXi_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr : ℝ) :
    effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr =
      (gp.F rStarCurr + |weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| * dt) /
        (shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
            (effBDF2BarHalfNext BCurr BBarNext) +
          dt * discreteDissipation Ω s νj γj uBarNext BBarNext +
          dt * (|weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| -
            weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs)) := by rfl

/-- Half-step auxiliary variable update `\eqref{compRBDF1}`:
`\overstar{R}^{n+3/2} = G(ξ_j E(\bar{u}^{n+3/2}, \bar{B}^{n+3/2}))`
(`MHD_submit.tex`, line 748). -/
def effBDF2UpdateRStar {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr : ℝ) : ℝ :=
  gp.G (effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
      rStarCurr *
    shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
      (effBDF2BarHalfNext BCurr BBarNext))

theorem effBDF2UpdateRStar_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr : ℝ) :
    effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr =
      gp.G (effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
          rStarCurr *
        shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
          (effBDF2BarHalfNext BCurr BBarNext)) := by rfl

/-- Full-step auxiliary variable recovery `\eqref{compRBDF2}`:
`R^{n+1} = (2/3) \overstar{R}^{n+3/2} + (1/3) R^n` (`MHD_submit.tex`, line 749). -/
def effBDF2UpdateR {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr rCurr : ℝ) : ℝ :=
  bdf2RecoverR
    (effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
      rStarCurr)
    rCurr

theorem effBDF2UpdateR_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr rCurr : ℝ) :
    effBDF2UpdateR Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr rCurr =
      bdf2RecoverR
        (effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
          rStarCurr)
        rCurr := by rfl

/-- Consistency of `\eqref{compRBDF2}` with the half-step extrapolation `bdf2ExtrapHalf`. -/
theorem effBDF2_recoverR_extrapHalf {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νj γj : ℝ) (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω) (rStarCurr rCurr : ℝ) :
    bdf2ExtrapHalf rCurr
        (effBDF2UpdateR Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
          rStarCurr rCurr) =
      effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr :=
  bdf2ExtrapHalf_bdf2RecoverR _ _

section SingleStepPosBDF2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {gp : GPAVPair} {s C₀ dt νj γj : ℝ} {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
  {uCurr uBarNext BCurr BBarNext : SobolevH10Vec Ω} {rStarCurr rCurr : ℝ}

private lemma effBDF2ScalarXi_den_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) :
    0 < shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
          (effBDF2BarHalfNext BCurr BBarNext) +
        dt * discreteDissipation Ω s νj γj uBarNext BBarNext +
        dt * (|weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| -
          weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs) := by
  have hE := shiftedEnergy_pos Ω hs hC₀
    (effBDF2BarHalfNext uCurr uBarNext) (effBDF2BarHalfNext BCurr BBarNext)
  have hD := discreteDissipation_nonneg Ω hs hν hγ uBarNext BBarNext
  have hS : 0 ≤ |weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| -
      weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs := sub_nonneg.mpr (le_abs_self _)
  positivity

/-- Single-step positivity of `effBDF2ScalarXi`, `effBDF2UpdateRStar`, and `effBDF2UpdateR`
assuming `0 < gp.F rStarCurr` and `0 < rCurr`. -/
theorem effBDF2_step_pos_of_F_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rStarCurr) (hr : 0 < rCurr) :
    let xi := effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
      rStarCurr
    let rStarNext := effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr
    let rNext := effBDF2UpdateR Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr rCurr
    0 < xi ∧ 0 < rStarNext ∧ 0 < rNext ∧ 0 < gp.F rStarNext := by
  intro xi rStarNext rNext
  have hnum : 0 < gp.F rStarCurr +
      |weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| * dt := by positivity
  have hxi : 0 < xi := div_pos hnum (effBDF2ScalarXi_den_pos hdt hs hC₀ hν hγ)
  have hrStarNext : 0 < rStarNext := gp.G_pos (mul_pos hxi (shiftedEnergy_pos Ω hs hC₀
    (effBDF2BarHalfNext uCurr uBarNext) (effBDF2BarHalfNext BCurr BBarNext)))
  have hrNext : 0 < rNext := by
    rw [show rNext = effBDF2UpdateR Ω gp s C₀ dt νj γj fNext gCurlNext bs
        uCurr uBarNext BCurr BBarNext rStarCurr rCurr from rfl,
      effBDF2UpdateR_def, bdf2RecoverR_def]
    linarith
  exact ⟨hxi, hrStarNext, hrNext, gp.F_pos hrStarNext⟩

/-- Single-step positivity of `effBDF2ScalarXi`, `effBDF2UpdateRStar`, and `effBDF2UpdateR`
assuming `0 < rStarCurr` and `0 < rCurr`. -/
theorem effBDF2_step_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hrStar : 0 < rStarCurr) (hr : 0 < rCurr) :
    let xi := effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
      rStarCurr
    let rStarNext := effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr
    let rNext := effBDF2UpdateR Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr rCurr
    0 < xi ∧ 0 < rStarNext ∧ 0 < rNext ∧ 0 < gp.F rStarNext :=
  effBDF2_step_pos_of_F_pos hdt hs hC₀ hν hγ (gp.F_pos hrStar) hr

/-- Ratio consistency: `effBDF2ScalarXi` equals `gp.F (effBDF2UpdateRStar ...) / E` when
`0 < gp.F rStarCurr`. -/
theorem effBDF2_xi_eq_ratio_of_F_pos (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rStarCurr) :
    effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr =
      gp.F (effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
          uCurr uBarNext BCurr BBarNext rStarCurr) /
        shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
          (effBDF2BarHalfNext BCurr BBarNext) := by
  have hnum : 0 < gp.F rStarCurr +
      |weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs| * dt := by positivity
  have hxi : 0 < effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr :=
    div_pos hnum (effBDF2ScalarXi_den_pos hdt hs hC₀ hν hγ)
  have hE := shiftedEnergy_pos Ω hs hC₀
    (effBDF2BarHalfNext uCurr uBarNext) (effBDF2BarHalfNext BCurr BBarNext)
  rw [effBDF2UpdateRStar_def, gp.F_G_id (mul_pos hxi hE), mul_div_cancel_right₀ _ hE.ne']

/-- Ratio consistency assuming `0 < rStarCurr`. -/
theorem effBDF2_xi_eq_ratio (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hrStar : 0 < rStarCurr) :
    effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
        rStarCurr =
      gp.F (effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
          uCurr uBarNext BCurr BBarNext rStarCurr) /
        shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
          (effBDF2BarHalfNext BCurr BBarNext) :=
  effBDF2_xi_eq_ratio_of_F_pos hdt hs hC₀ hν hγ (gp.F_pos hrStar)

/-- Exact scalar evolution identity solved by `effBDF2ScalarXi` and `effBDF2UpdateRStar`
(`\eqref{scalarBDF}`):
`(gp.F rStarNext - gp.F rStarCurr) / dt = xi * (-D + S₀) + (1 - xi) * |S₀|`. -/
theorem effBDF2_scalarEq_of_F_pos (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj)
    (hγ : 0 ≤ γj) (hF : 0 < gp.F rStarCurr) :
    let xi := effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs uCurr uBarNext BCurr BBarNext
      rStarCurr
    let rStarNext := effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr uBarNext BCurr BBarNext rStarCurr
    let D := discreteDissipation Ω s νj γj uBarNext BBarNext
    let S₀ := weakForcingPairing Ω s fNext gCurlNext uBarNext BBarNext bs
    (gp.F rStarNext - gp.F rStarCurr) / dt = xi * (-D + S₀) + (1 - xi) * |S₀| := by
  intro xi rStarNext D S₀
  have hnum : 0 < gp.F rStarCurr + |S₀| * dt := by positivity
  have hden := effBDF2ScalarXi_den_pos (fNext := fNext) (gCurlNext := gCurlNext) (bs := bs)
    (uCurr := uCurr) (uBarNext := uBarNext) (BCurr := BCurr) (BBarNext := BBarNext)
    hdt.le hs hC₀ hν hγ
  have hxi : 0 < xi := div_pos hnum hden
  have hE := shiftedEnergy_pos Ω hs hC₀
    (effBDF2BarHalfNext uCurr uBarNext) (effBDF2BarHalfNext BCurr BBarNext)
  have hFr : gp.F rStarNext = xi * shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
      (effBDF2BarHalfNext BCurr BBarNext) := by
    rw [show rStarNext = effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
        uCurr uBarNext BCurr BBarNext rStarCurr from rfl,
      effBDF2UpdateRStar_def, gp.F_G_id (mul_pos hxi hE)]
  have hmul : xi * (shiftedEnergy Ω s C₀ (effBDF2BarHalfNext uCurr uBarNext)
      (effBDF2BarHalfNext BCurr BBarNext) + dt * D + dt * (|S₀| - S₀)) =
      gp.F rStarCurr + |S₀| * dt := div_mul_cancel₀ _ hden.ne'
  have hdiff : gp.F rStarNext - gp.F rStarCurr = dt * (xi * (-D + S₀) + (1 - xi) * |S₀|) := by
    linear_combination hFr + hmul
  rw [hdiff, mul_div_cancel_left₀ _ hdt.ne']

end SingleStepPosBDF2

section MultiStepPosBDF2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {gp : GPAVPair} {s C₀ dt νj γj : ℝ} {fNext gCurlNext : ℕ → L2Vec Ω}
  {bs : ℕ → ℝ} {u B uBar BBar : ℕ → SobolevH10Vec Ω} {rStar r xi : ℕ → ℝ}

/-- Multi-step positivity (`Theorem 4.2`, `MHD_submit.tex`, lines 753–760) under
`0 < gp.F (rStar 0)` and `0 < r 0` with arbitrary forcing `(fNext, gCurlNext, bs)`. -/
theorem theorem_4_2_posInBDF2_of_F_pos
    (hxi : ∀ n : ℕ, xi n = effBDF2ScalarXi Ω gp s C₀ dt νj γj (fNext n) (gCurlNext n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStarStep : ∀ n : ℕ, rStar (n + 1) = effBDF2UpdateRStar Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effBDF2UpdateR Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hF0 : 0 < gp.F (rStar 0)) (hr0 : 0 < r 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < rStar (n + 1) ∧ 0 < r n ∧ 0 < r (n + 1) ∧
      0 < gp.F (rStar n) ∧ 0 < gp.F (rStar (n + 1)) := by
  have hall : ∀ n : ℕ, 0 < r n ∧ 0 < gp.F (rStar n) := fun n ↦ by
    induction n with
    | zero => exact ⟨hr0, hF0⟩
    | succ n ih =>
      have hs_n := effBDF2_step_pos_of_F_pos (gp := gp) (fNext := fNext n)
        (gCurlNext := gCurlNext n) (bs := bs n) (uCurr := u n) (uBarNext := uBar n)
        (BCurr := B n) (BBarNext := BBar n) (rStarCurr := rStar n) (rCurr := r n)
        hdt hs hC₀ hν hγ ih.2 ih.1
      exact ⟨by rw [hrStep n]; exact hs_n.2.2.1, by rw [hrStarStep n]; exact hs_n.2.2.2⟩
  intro n
  have hcur := hall n
  have hs_n := effBDF2_step_pos_of_F_pos (gp := gp) (fNext := fNext n)
    (gCurlNext := gCurlNext n) (bs := bs n) (uCurr := u n) (uBarNext := uBar n)
    (BCurr := B n) (BBarNext := BBar n) (rStarCurr := rStar n) (rCurr := r n)
    hdt hs hC₀ hν hγ hcur.2 hcur.1
  exact ⟨by rw [hxi n]; exact hs_n.1, by rw [hrStarStep n]; exact hs_n.2.1,
    hcur.1, by rw [hrStep n]; exact hs_n.2.2.1, hcur.2, by rw [hrStarStep n]; exact hs_n.2.2.2⟩

/-- `Theorem 4.2` (`MHD_submit.tex`, lines 753–760): The BDF2 scalar `ξ_j` (`\eqref{scalarBDF}`)
and auxiliary variables `\overstar{R}^{n+3/2}` (`\eqref{compRBDF1}`) and `R^{n+1}`
(`\eqref{compRBDF2}`) remain strictly positive at all timesteps whenever `0 < rStar 0` and
`0 < r 0`, even with general forcing and boundary terms. -/
theorem theorem_4_2_posInBDF2
    (hxi : ∀ n : ℕ, xi n = effBDF2ScalarXi Ω gp s C₀ dt νj γj (fNext n) (gCurlNext n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStarStep : ∀ n : ℕ, rStar (n + 1) = effBDF2UpdateRStar Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effBDF2UpdateR Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hrStar0 : 0 < rStar 0) (hr0 : 0 < r 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < rStar n ∧ 0 < rStar (n + 1) ∧ 0 < r n ∧ 0 < r (n + 1) ∧
      0 < gp.F (rStar n) ∧ 0 < gp.F (rStar (n + 1)) := by
  have hall := theorem_4_2_posInBDF2_of_F_pos hxi hrStarStep hrStep hdt hs hC₀ hν hγ
    (gp.F_pos hrStar0) hr0
  intro n
  have hrSn : 0 < rStar n := match n with | 0 => hrStar0 | k + 1 => (hall k).2.1
  exact ⟨(hall n).1, hrSn, (hall n).2.1, (hall n).2.2.1, (hall n).2.2.2.1,
    (hall n).2.2.2.2.1, (hall n).2.2.2.2.2⟩

/-- `Theorem 4.2` (`MHD_submit.tex`, lines 753–760), initialized from
`r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0) (B 0))` and `0 < rStar 0`. -/
theorem theorem_4_2_posInBDF2_init
    (hxi : ∀ n : ℕ, xi n = effBDF2ScalarXi Ω gp s C₀ dt νj γj (fNext n) (gCurlNext n)
      (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStarStep : ∀ n : ℕ, rStar (n + 1) = effBDF2UpdateRStar Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n))
    (hrStep : ∀ n : ℕ, r (n + 1) = effBDF2UpdateR Ω gp s C₀ dt νj γj
      (fNext n) (gCurlNext n) (bs n) (u n) (uBar n) (B n) (BBar n) (rStar n) (r n))
    (hdt : 0 ≤ dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hrStar0 : 0 < rStar 0) (hr0 : r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0) (B 0))) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < rStar n ∧ 0 < rStar (n + 1) ∧ 0 < r n ∧ 0 < r (n + 1) ∧
      0 < gp.F (rStar n) ∧ 0 < gp.F (rStar (n + 1)) :=
  theorem_4_2_posInBDF2 hxi hrStarStep hrStep hdt hs hC₀ hν hγ hrStar0
    (hr0 ▸ gp.G_pos (shiftedEnergy_pos Ω hs hC₀ (u 0) (B 0)))

end MultiStepPosBDF2

end ScalarPositivityBDF2

section WeakAndPositivityBDF2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Shared BDF2 velocity bilinear operator `(3 / (2 dt)) (u, v) + νBar (∇ u, ∇ v)` used by
both Sub-problem 1 and Sub-problem 2 (`\eqref{sbp1BDF2}`–`\eqref{sbp2BDF2}`). -/
def effBDF2VelocityBilin (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  (3 / (2 * dt)) • galerkinL2BilinL Ω Xh + νBar • galerkinGradBilinL Ω Xh

theorem effBDF2VelocityBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) :
    effBDF2VelocityBilin Ω Xh dt νBar =
      (3 / (2 * dt)) • galerkinL2BilinL Ω Xh + νBar • galerkinGradBilinL Ω Xh := by rfl

@[simp, grind =]
theorem effBDF2VelocityBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt νBar : ℝ) (u v : Xh) :
    effBDF2VelocityBilin Ω Xh dt νBar u v =
      (3 / (2 * dt)) * galerkinL2Form Xh u v + νBar * galerkinGradForm Xh u v := by
  simp only [effBDF2VelocityBilin_def, add_apply,
    smul_apply, smul_eq_mul, galerkinL2BilinL_apply, galerkinGradBilinL_apply]

/-- Shared BDF2 magnetic bilinear operator `(3 / (2 dt)) (B, χ) + γBar (∇ B, ∇ χ)` used by
both Sub-problem 1 and Sub-problem 2 (`\eqref{sbp1BDF2}`–`\eqref{sbp2BDF2}`). -/
def effBDF2MagneticBilin (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) : Xh →L[ℝ] Xh →L[ℝ] ℝ :=
  (3 / (2 * dt)) • galerkinL2BilinL Ω Xh + γBar • galerkinGradBilinL Ω Xh

theorem effBDF2MagneticBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) :
    effBDF2MagneticBilin Ω Xh dt γBar =
      (3 / (2 * dt)) • galerkinL2BilinL Ω Xh + γBar • galerkinGradBilinL Ω Xh := by rfl

@[simp, grind =]
theorem effBDF2MagneticBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (dt γBar : ℝ) (B χ : Xh) :
    effBDF2MagneticBilin Ω Xh dt γBar B χ =
      (3 / (2 * dt)) * galerkinL2Form Xh B χ + γBar * galerkinGradForm Xh B χ := by
  simp only [effBDF2MagneticBilin_def, add_apply,
    smul_apply, smul_eq_mul, galerkinL2BilinL_apply, galerkinGradBilinL_apply]

/-- Coercivity of `effBDF2VelocityBilin` on `Xh` whenever `0 < dt` and `0 < νBar`. -/
theorem effBDF2VelocityBilin_coercive (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {dt νBar : ℝ} (hdt : 0 < dt) (hν : 0 < νBar) :
    IsCoercive (effBDF2VelocityBilin Ω Xh dt νBar) :=
  isCoercive_galerkinL2Grad Ω Xh (div_pos (by norm_num) (by positivity)) hν

/-- Coercivity of `effBDF2MagneticBilin` on `Xh` whenever `0 < dt` and `0 < γBar`. -/
theorem effBDF2MagneticBilin_coercive (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {dt γBar : ℝ} (hdt : 0 < dt) (hγ : 0 < γBar) :
    IsCoercive (effBDF2MagneticBilin Ω Xh dt γBar) :=
  isCoercive_galerkinL2Grad Ω Xh (div_pos (by norm_num) (by positivity)) hγ

/-- Weak Galerkin mixed formulation of BDF2 Sub-problem 1 (`Algorithm 6`, `\eqref{sbp1BDF2}`). -/
def IsWeakEffAlgoBDF2Subproblem1 (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext : L2Vec Ω) (uPrev uCurr BPrev BCurr uTilde BTilde : Xh)
    (uHatNext BHatNext : Xh) (pHatNext lamHatNext : Qh) : Prop :=
  (∀ vh : Xh, effBDF2VelocityBilin Ω Xh dt νBar uHatNext vh +
      galerkinDivPressureBilin Ω Xh Qh vh pHatNext =
    ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ + (2 / dt) * galerkinL2Form Xh uCurr vh -
      (1 / (2 * dt)) * galerkinL2Form Xh uPrev vh - νPrime * galerkinGradForm Xh uTilde vh) ∧
  uHatNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh, effBDF2MagneticBilin Ω Xh dt γBar BHatNext χh +
      galerkinDivPressureBilin Ω Xh Qh χh lamHatNext =
    ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ + (2 / dt) * galerkinL2Form Xh BCurr χh -
      (1 / (2 * dt)) * galerkinL2Form Xh BPrev χh - γPrime * galerkinGradForm Xh BTilde χh) ∧
  BHatNext ∈ discretelyDivFreeSubmodule Xh Qh

@[grind =]
theorem isWeakEffAlgoBDF2Subproblem1_iff (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (dt νBar νPrime γBar γPrime : ℝ)
    (fNext gCurlNext : L2Vec Ω) (uPrev uCurr BPrev BCurr uTilde BTilde : Xh)
    (uHatNext BHatNext : Xh) (pHatNext lamHatNext : Qh) :
    IsWeakEffAlgoBDF2Subproblem1 Xh Qh dt νBar νPrime γBar γPrime fNext gCurlNext
        uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext pHatNext lamHatNext ↔
      (∀ vh : Xh, effBDF2VelocityBilin Ω Xh dt νBar uHatNext vh +
          galerkinDivPressureBilin Ω Xh Qh vh pHatNext =
        ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ + (2 / dt) * galerkinL2Form Xh uCurr vh -
          (1 / (2 * dt)) * galerkinL2Form Xh uPrev vh - νPrime * galerkinGradForm Xh uTilde vh) ∧
      uHatNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh, effBDF2MagneticBilin Ω Xh dt γBar BHatNext χh +
          galerkinDivPressureBilin Ω Xh Qh χh lamHatNext =
        ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ + (2 / dt) * galerkinL2Form Xh BCurr χh -
          (1 / (2 * dt)) * galerkinL2Form Xh BPrev χh - γPrime * galerkinGradForm Xh BTilde χh) ∧
      BHatNext ∈ discretelyDivFreeSubmodule Xh Qh := by rfl

/-- Weak Galerkin mixed formulation of BDF2 Sub-problem 2 (`Algorithm 6`, `\eqref{sbp2BDF2}`). -/
def IsWeakEffAlgoBDF2Subproblem2 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) (s dt νBar γBar : ℝ)
    (uTilde BTilde uBreveNext BBreveNext : Xh) (pBreveNext lamBreveNext : Qh) : Prop :=
  (∀ vh : Xh, effBDF2VelocityBilin Ω Xh dt νBar uBreveNext vh +
      galerkinDivPressureBilin Ω Xh Qh vh pBreveNext =
    s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh) ∧
  uBreveNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh, effBDF2MagneticBilin Ω Xh dt γBar BBreveNext χh +
      galerkinDivPressureBilin Ω Xh Qh χh lamBreveNext =
    galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh) ∧
  BBreveNext ∈ discretelyDivFreeSubmodule Xh Qh

@[grind =]
theorem isWeakEffAlgoBDF2Subproblem2_iff
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (s dt νBar γBar : ℝ) (uTilde BTilde uBreveNext BBreveNext : Xh)
    (pBreveNext lamBreveNext : Qh) :
    IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
        uBreveNext BBreveNext pBreveNext lamBreveNext ↔
      (∀ vh : Xh, effBDF2VelocityBilin Ω Xh dt νBar uBreveNext vh +
          galerkinDivPressureBilin Ω Xh Qh vh pBreveNext =
        s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh) ∧
      uBreveNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh, effBDF2MagneticBilin Ω Xh dt γBar BBreveNext χh +
          galerkinDivPressureBilin Ω Xh Qh χh lamBreveNext =
        galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh) ∧
      BBreveNext ∈ discretelyDivFreeSubmodule Xh Qh := by rfl

/-- Unique solvability of weak BDF2 Sub-problem 1 (`Algorithm 6`, `\eqref{sbp1BDF2}`) on complete
Hilbert subspaces `(Xh, Qh)` satisfying `IsGradBabuskaBrezziWith Xh Qh β`, using the shared Brezzi
operators `effBDF2VelocityBilin` and `effBDF2MagneticBilin`. -/
theorem existsUnique_weakEffAlgoBDF2Subproblem1
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {β dt νBar γBar : ℝ}
    (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hdt : 0 < dt) (hν : 0 < νBar) (hγ : 0 < γBar)
    (νPrime γPrime : ℝ) (fNext gCurlNext : L2Vec Ω)
    (uPrev uCurr BPrev BCurr uTilde BTilde : Xh) :
    ∃! sol : (Xh × Xh) × (Qh × Qh),
      IsWeakEffAlgoBDF2Subproblem1 Xh Qh dt νBar νPrime γBar γPrime fNext gCurlNext
        uPrev uCurr BPrev BCurr uTilde BTilde sol.1.1 sol.1.2 sol.2.1 sol.2.2 := by
  let ℓ₁ : StrongDual ℝ Xh :=
    (innerSL ℝ fNext).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
    (2 / dt) • galerkinL2BilinL Ω Xh uCurr - (1 / (2 * dt)) • galerkinL2BilinL Ω Xh uPrev -
    νPrime • galerkinGradBilinL Ω Xh uTilde
  let ℓ₂ : StrongDual ℝ Xh :=
    (innerSL ℝ gCurlNext).comp (sobolevH10VecValueL.comp Xh.subtypeL) +
    (2 / dt) • galerkinL2BilinL Ω Xh BCurr - (1 / (2 * dt)) • galerkinL2BilinL Ω Xh BPrev -
    γPrime • galerkinGradBilinL Ω Xh BTilde
  have hℓ₁ (vh : Xh) : ℓ₁ vh = ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ +
      (2 / dt) * galerkinL2Form Xh uCurr vh - (1 / (2 * dt)) * galerkinL2Form Xh uPrev vh -
      νPrime * galerkinGradForm Xh uTilde vh := by
    simp only [ℓ₁, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, galerkinL2BilinL_apply,
      galerkinGradBilinL_apply, smul_eq_mul]
  have hℓ₂ (χh : Xh) : ℓ₂ χh = ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ +
      (2 / dt) * galerkinL2Form Xh BCurr χh - (1 / (2 * dt)) * galerkinL2Form Xh BPrev χh -
      γPrime * galerkinGradForm Xh BTilde χh := by
    simp only [ℓ₂, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, galerkinL2BilinL_apply,
      galerkinGradBilinL_apply, smul_eq_mul]
  simpa only [isWeakEffAlgoBDF2Subproblem1_iff, one_smul, hℓ₁, hℓ₂] using
    existsUnique_galerkinSaddlePair hb Xh Qh (effBDF2VelocityBilin_coercive Ω Xh hdt hν)
      (effBDF2MagneticBilin_coercive Ω Xh hdt hγ) hBB one_ne_zero ℓ₁ ℓ₂

/-- Unique solvability of weak BDF2 Sub-problem 2 (`Algorithm 6`, `\eqref{sbp2BDF2}`) on complete
Hilbert subspaces `(Xh, Qh)` satisfying `IsGradBabuskaBrezziWith Xh Qh β`, using the exact same
shared Brezzi operators `effBDF2VelocityBilin` and `effBDF2MagneticBilin`. -/
theorem existsUnique_weakEffAlgoBDF2Subproblem2
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {β s dt νBar γBar : ℝ}
    (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hdt : 0 < dt) (hν : 0 < νBar) (hγ : 0 < γBar)
    (uTilde BTilde : Xh) :
    ∃! sol : (Xh × Xh) × (Qh × Qh),
      IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
        sol.1.1 sol.1.2 sol.2.1 sol.2.2 := by
  let ℓ₁ : StrongDual ℝ Xh := s • galerkinTemamDualL hb hd1 hd3 Xh BTilde BTilde -
    galerkinTemamDualL hb hd1 hd3 Xh uTilde uTilde
  let ℓ₂ : StrongDual ℝ Xh := galerkinTemamDualL hb hd1 hd3 Xh BTilde uTilde -
    galerkinTemamDualL hb hd1 hd3 Xh uTilde BTilde
  have hℓ₁ (vh : Xh) : ℓ₁ vh = s * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh := by
    simp only [ℓ₁, sub_apply, smul_apply,
      galerkinTemamDualL_apply, smul_eq_mul]
  have hℓ₂ (χh : Xh) : ℓ₂ χh = galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
      galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh := by
    simp only [ℓ₂, sub_apply, galerkinTemamDualL_apply]
  simpa only [isWeakEffAlgoBDF2Subproblem2_iff, one_smul, hℓ₁, hℓ₂] using
    existsUnique_galerkinSaddlePair hb Xh Qh (effBDF2VelocityBilin_coercive Ω Xh hdt hν)
      (effBDF2MagneticBilin_coercive Ω Xh hdt hγ) hBB one_ne_zero ℓ₁ ℓ₂

end WeakAndPositivityBDF2

section WeakSuperpositionBDF2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abstract_bdf2_combine_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L2 Gr : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Div : E → F → ℝ)
    (hDiv_add : ∀ v q1 q2, Div v (q1 + q2) = Div v q1 + Div v q2)
    (hDiv_smul : ∀ v (c : ℝ) q, Div v (c • q) = c * Div v q)
    {dt μBar μPrime rhs2 fTerm : ℝ} (xi : ℝ)
    {wPrev wCurr wTilde wHatNext wBreveNext vh : E} {qHatNext qBreveNext : F}
    (eq1 : (3 / (2 * dt)) * L2 wHatNext vh + μBar * Gr wHatNext vh + Div vh qHatNext =
      fTerm + (2 / dt) * L2 wCurr vh - (1 / (2 * dt)) * L2 wPrev vh - μPrime * Gr wTilde vh)
    (eq2 : (3 / (2 * dt)) * L2 wBreveNext vh + μBar * Gr wBreveNext vh + Div vh qBreveNext =
      rhs2) :
    L2 (bdf2Diff dt wPrev wCurr (wHatNext + xi • wBreveNext)) vh =
      xi * rhs2 - μBar * Gr (wHatNext + xi • wBreveNext) vh - μPrime * Gr wTilde vh -
        Div vh (qHatNext + xi • qBreveNext) + fTerm := by
  have hL2 : L2 (bdf2Diff dt wPrev wCurr (wHatNext + xi • wBreveNext)) vh =
      (3 / (2 * dt)) * L2 wHatNext vh + xi * ((3 / (2 * dt)) * L2 wBreveNext vh) -
        (2 / dt) * L2 wCurr vh + (1 / (2 * dt)) * L2 wPrev vh := by
    simp only [bdf2Diff_def, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul]
    ring
  have hGr : Gr (wHatNext + xi • wBreveNext) vh = Gr wHatNext vh + xi * Gr wBreveNext vh := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hDiv : Div vh (qHatNext + xi • qBreveNext) = Div vh qHatNext + xi * Div vh qBreveNext := by
    rw [hDiv_add, hDiv_smul]
  rw [hL2, hGr, hDiv]
  linear_combination eq1 + xi * eq2

private lemma weak_effAlgBDF2_combine_eq (Xh : Submodule ℝ (SobolevH10Vec Ω))
    (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)) {dt μBar μPrime rhs2 fTerm : ℝ} (xi : ℝ)
    {wPrev wCurr wTilde wHatNext wBreveNext vh : Xh} {qHatNext qBreveNext : Qh}
    (eq1 : (3 / (2 * dt)) * galerkinL2Form Xh wHatNext vh + μBar * galerkinGradForm Xh wHatNext vh +
        divPressureBilin Ω vh.1 qHatNext.1 =
      fTerm + (2 / dt) * galerkinL2Form Xh wCurr vh - (1 / (2 * dt)) * galerkinL2Form Xh wPrev vh -
        μPrime * galerkinGradForm Xh wTilde vh)
    (eq2 : (3 / (2 * dt)) * galerkinL2Form Xh wBreveNext vh +
        μBar * galerkinGradForm Xh wBreveNext vh + divPressureBilin Ω vh.1 qBreveNext.1 = rhs2) :
    galerkinL2Form Xh (bdf2Diff dt wPrev wCurr (wHatNext + xi • wBreveNext)) vh =
      xi * rhs2 - μBar * galerkinGradForm Xh (wHatNext + xi • wBreveNext) vh -
        μPrime * galerkinGradForm Xh wTilde vh -
        divPressureBilin Ω vh.1 (qHatNext + xi • qBreveNext).1 + fTerm :=
  abstract_bdf2_combine_eq (galerkinL2Form Xh) (galerkinGradForm Xh)
    (fun (v : Xh) (q : Qh) ↦ divPressureBilin Ω v.1 q.1)
    (fun v q1 q2 ↦ by simp only [Submodule.coe_add, map_add])
    (fun v c q ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]) xi eq1 eq2

private lemma abstract_bdf2_scalar_combine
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

/-- Weak Galerkin superposition theorem for BDF2 (`Algorithm 6`, `\ref{effAlgBDF2}`): combining
solutions of weak BDF2 Sub-problem 1, weak BDF2 Sub-problem 2, `effBDF2BarNext`,
`effBDF2BarHalfNext`, `effBDF2ScalarXi`, and `effBDF2UpdateRStar` yields a full 6-conjunct
`IsAlgoBDFDStep` (with `α = 0`, `αM = 0`). -/
theorem weak_effAlgBDF2_superposition
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (gp : GPAVPair) (s C₀ dt h νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext uBreveNext BBreveNext : Xh)
    (pHatNext lamHatNext pBreveNext lamBreveNext : Qh) (rStarCurr : ℝ)
    (h1 : IsWeakEffAlgoBDF2Subproblem1 Xh Qh dt νBar νPrime γBar γPrime fNext gCurlNext
      uPrev uCurr BPrev BCurr uTilde BTilde uHatNext BHatNext pHatNext lamHatNext)
    (h2 : IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh s dt νBar γBar uTilde BTilde
      uBreveNext BBreveNext pBreveNext lamBreveNext)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hrStarCurr : 0 < rStarCurr) :
    let uBarNext := effBDF2BarNext uHatNext uBreveNext
    let BBarNext := effBDF2BarNext BHatNext BBreveNext
    let uBarHalfNext := effBDF2BarHalfNext uCurr uBarNext
    let BBarHalfNext := effBDF2BarHalfNext BCurr BBarNext
    let xi := effBDF2ScalarXi Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr.1 uBarNext.1 BCurr.1 BBarNext.1 rStarCurr
    let rStarNext := effBDF2UpdateRStar Ω gp s C₀ dt νj γj fNext gCurlNext bs
      uCurr.1 uBarNext.1 BCurr.1 BBarNext.1 rStarCurr
    IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt 0 0 h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr (uHatNext + xi • uBreveNext)
      BPrev BCurr (BHatNext + xi • BBreveNext) uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext
      (pHatNext + xi • pBreveNext) (lamHatNext + xi • lamBreveNext) rStarCurr rStarNext xi := by
  intro uBarNext BBarNext uBarHalfNext BBarHalfNext xi rStarNext
  rcases h1 with ⟨hm1, hu1, hi1, hB1⟩
  rcases h2 with ⟨hm2, hu2, hi2, hB2⟩
  let uNext := uHatNext + xi • uBreveNext
  let BNext := BHatNext + xi • BBreveNext
  have halgp1 : ∀ vh : Xh,
      galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) vh =
        -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          νBar * galerkinGradForm Xh uNext vh -
          νPrime * galerkinGradForm Xh uTilde vh -
          divPressureBilin Ω vh.1 (pHatNext + xi • pBreveNext).1 -
          0 * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) vh +
          ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ := fun vh ↦ by
    have eq1 := hm1 vh
    have eq2 := hm2 vh
    simp only [effBDF2VelocityBilin_apply, galerkinDivPressureBilin_apply] at eq1 eq2
    have hc := weak_effAlgBDF2_combine_eq Xh Qh xi eq1 eq2
    simp only [zero_mul, sub_zero]
    dsimp only [uNext]
    refine hc.trans (by ring)
  have halgp2 : ∀ χh : Xh,
      galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) χh =
        xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
          γBar * galerkinGradForm Xh BNext χh -
          γPrime * galerkinGradForm Xh BTilde χh -
          divPressureBilin Ω χh.1 (lamHatNext + xi • lamBreveNext).1 -
          0 * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) χh +
          ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ := fun χh ↦ by
    have eq1 := hi1 χh
    have eq2 := hi2 χh
    simp only [effBDF2MagneticBilin_apply, galerkinDivPressureBilin_apply] at eq1 eq2
    have hc := weak_effAlgBDF2_combine_eq Xh Qh xi eq1 eq2
    simp only [zero_mul, sub_zero]
    dsimp only [BNext]
    refine hc.trans (by ring)
  have hcoeU : uBarHalfNext.1 = effBDF2BarHalfNext uCurr.1 uBarNext.1 := by
    simp only [uBarHalfNext, effBDF2BarHalfNext_apply, Submodule.coe_sub, Submodule.coe_smul]
  have hcoeB : BBarHalfNext.1 = effBDF2BarHalfNext BCurr.1 BBarNext.1 := by
    simp only [BBarHalfNext, effBDF2BarHalfNext_apply, Submodule.coe_sub, Submodule.coe_smul]
  have hxi_eq : xi = gp.F rStarNext / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1 := by
    rw [hcoeU, hcoeB]
    exact effBDF2_xi_eq_ratio hdt.le hs hC₀ hν hγ hrStarCurr
  rw [isAlgoBDFDStep_iff]
  refine ⟨halgp1, Submodule.add_mem _ hu1 (Submodule.smul_mem _ xi hu2),
    halgp2, Submodule.add_mem _ hB1 (Submodule.smul_mem _ xi hB2), hxi_eq, ?_⟩
  have hsc0 := effBDF2_scalarEq_of_F_pos (gp := gp) (fNext := fNext)
    (gCurlNext := gCurlNext) (bs := bs) (uCurr := uCurr.1) (uBarNext := uBarNext.1)
    (BCurr := BCurr.1) (BBarNext := BBarNext.1) (rStarCurr := rStarCurr)
    hdt hs hC₀ hν hγ (gp.F_pos hrStarCurr)
  have hu_c := halgp1 uNext
  have hB_c := halgp2 BNext
  have hg1 := galerkinGradForm_self_eq_formNorm_sq Xh uNext
  have hg2 := galerkinGradForm_self_eq_formNorm_sq Xh BNext
  dsimp only [uNext, BNext, xi, rStarNext] at hu_c hB_c hg1 hg2 ⊢
  exact abstract_bdf2_scalar_combine hsc0 hu_c hB_c hg1 hg2

end WeakSuperpositionBDF2

end Papers.arxiv_2209_02853

end
