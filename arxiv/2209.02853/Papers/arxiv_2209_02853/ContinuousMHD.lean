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

public import Papers.arxiv_2209_02853.ContinuousIBP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous MHD Equations, Strong Algorithms, and Analytical Tests

This module formalizes the strong-form continuous PDE systems, strong-form algorithms, and
Section 5 analytical benchmark fields of John Carter, Daozhi Han, and Nan Jiang, *"Second Order,
Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics Equations"*
(`arXiv:2209.02853`) under standard Lean axioms. The continuous GPAV chain rule and repaired
integration-by-parts energy identities live in `Papers.arxiv_2209_02853.ContinuousIBP` and are
re-exported here.

## Main declarations
- Strong MHD systems: `IsStrongMHDSolution`, `IsStrongMHD3DSolution`,
  `IsStrongModifiedMHDSolution`, and `modifiedKineticEnergy`.
- Strong-form time-stepping algorithms: `IsAlgoCNStep` (Algorithm 1) and `IsAlgoBDF2Step`
  (Algorithm 2).
- Section 5 analytical test solutions: `convTestU`, `convTestP`, `convTestB`, `stabTestU0`,
  `stabTestP0`, and `stabTestB0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Topology

section StrongMHD

/-- Strong-form solution `(u, B, p, lam)` to the incompressible MHD system (`eq:MHD`)
on `Ω × (0, T)` in arbitrary spatial dimension `d`, with initial data `(u₀, B₀)` at `t = 0`
(Section 1, lines 248–263). -/
def IsStrongMHDSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s ν γ : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
      deriv (fun τ ↦ u (τ, x)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
        s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
        ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
      deriv (fun τ ↦ B (τ, x)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
        directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
        γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
  (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x)

@[grind =]
theorem isStrongMHDSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s ν γ : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongMHDSolution Ω T s ν γ f gCurl u₀ B₀ u B p lam ↔
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧ IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
          deriv (fun τ ↦ u (τ, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
            ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
          deriv (fun τ ↦ B (τ, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
            directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
            γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
      (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x) := by
  rfl

/-- Three-dimensional strong-form MHD solution (`eq:MHD`) with magnetic forcing
`MeasureTheory.curlReal (g (t, ·))` on `Euclid3` (Section 1, line 257). -/
def IsStrongMHD3DSolution (Ω : Set Euclid3) (T s ν γ : ℝ) (f g : ℝ × Euclid3 → Euclid3)
    (u₀ B₀ : Euclid3 → Euclid3) (u B : ℝ × Euclid3 → Euclid3) (p lam : ℝ × Euclid3 → ℝ) : Prop :=
  IsStrongMHDSolution Ω T s ν γ f
    (fun q ↦ MeasureTheory.curlReal (fun y ↦ g (q.1, y)) q.2) u₀ B₀ u B p lam

@[grind =]
theorem isStrongMHD3DSolution_iff (Ω : Set Euclid3) (T s ν γ : ℝ)
    (f g : ℝ × Euclid3 → Euclid3) (u₀ B₀ : Euclid3 → Euclid3) (u B : ℝ × Euclid3 → Euclid3)
    (p lam : ℝ × Euclid3 → ℝ) :
    IsStrongMHD3DSolution Ω T s ν γ f g u₀ B₀ u B p lam ↔
      IsStrongMHDSolution Ω T s ν γ f
        (fun q ↦ MeasureTheory.curlReal (fun y ↦ g (q.1, y)) q.2) u₀ B₀ u B p lam := by
  rfl

/-- Strong-form solution to the artificially regularized modified MHD equations
(`eq:MHDmod`) with velocity stabilization `-α h k Δ u_t` and magnetic stabilization
`-s αM h k Δ B_t` (Section 2, lines 566–581). -/
def IsStrongModifiedMHDSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T s ν γ α αM h k : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧
    ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
      (deriv (fun τ ↦ u (τ, x)) t - (α * h * k) • Δ (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) x) +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
        s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
        ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
      (deriv (fun τ ↦ B (τ, x)) t -
          (s * αM * h * k) • Δ (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) x) +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
        directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
        γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
  (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x)

@[grind =]
theorem isStrongModifiedMHDSolution_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T s ν γ α αM h k : ℝ)
    (f gCurl : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStrongModifiedMHDSolution Ω T s ν γ α αM h k f gCurl u₀ B₀ u B p lam ↔
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        ContDiffOn ℝ 2 (fun x ↦ B (t, x)) Ω ∧
        ContDiffOn ℝ 2 (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ B (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ lam (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t ∧
          DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t ∧
          (deriv (fun τ ↦ u (τ, x)) t -
              (α * h * k) • Δ (fun y ↦ deriv (fun τ ↦ u (τ, y)) t) x) +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            s • directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x -
            ν • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ p (t, y)) x = f (t, x) ∧
          (deriv (fun τ ↦ B (τ, x)) t -
              (s * αM * h * k) • Δ (fun y ↦ deriv (fun τ ↦ B (τ, y)) t) x) +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x -
            directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x -
            γ • Δ (fun y ↦ B (t, y)) x + ∇ (fun y ↦ lam (t, y)) x = gCurl (t, x)) ∧
      (∀ x ∈ Ω, u (0, x) = u₀ x ∧ B (0, x) = B₀ x) := by
  rfl

theorem IsStrongModifiedMHDSolution.toStrongMHDSolution_of_alpha_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T s ν γ α αM h k : ℝ}
    {f gCurl u B : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u₀ B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hmod : IsStrongModifiedMHDSolution Ω T s ν γ α αM h k f gCurl u₀ B₀ u B p lam)
    (hα : α = 0) (hαM : αM = 0) :
    IsStrongMHDSolution Ω T s ν γ f gCurl u₀ B₀ u B p lam := by
  refine ⟨fun t ht ↦ ?_, hmod.2⟩
  obtain ⟨hu2, _, huDiv, hB2, _, hBDiv, hp, hlam, hpt⟩ := hmod.1 t ht
  refine ⟨hu2, huDiv, hB2, hBDiv, hp, hlam, fun x hx ↦ ?_⟩
  obtain ⟨hut, hBt, hm1, hm2⟩ := hpt x hx
  exact ⟨hut, hBt, by simpa [hα] using hm1, by simpa [hαM] using hm2⟩

/-- Modified kinetic energy `‖u‖² + α h k ‖∇ u‖² + s ‖B‖² + s α_M h k ‖∇ B‖²`
corresponding to `eq:MHDmod` (Section 2, line 584). -/
def modifiedKineticEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s α αM h k : ℝ) (u B : SobolevH10Vec Ω) : ℝ :=
  formNorm (velocityL2Form Ω) u ^ 2 + α * h * k * formNorm (velocityGradForm Ω) u ^ 2 +
    s * formNorm (velocityL2Form Ω) B ^ 2 + s * αM * h * k * formNorm (velocityGradForm Ω) B ^ 2

theorem modifiedKineticEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s α αM h k : ℝ) (u B : SobolevH10Vec Ω) :
    modifiedKineticEnergy Ω s α αM h k u B =
      formNorm (velocityL2Form Ω) u ^ 2 + α * h * k * formNorm (velocityGradForm Ω) u ^ 2 +
        s * formNorm (velocityL2Form Ω) B ^ 2 +
        s * αM * h * k * formNorm (velocityGradForm Ω) B ^ 2 := by
  rfl

theorem modifiedKineticEnergy_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s α αM h k : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) (hαM : 0 ≤ αM) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (u B : SobolevH10Vec Ω) : 0 ≤ modifiedKineticEnergy Ω s α αM h k u B := by
  rw [modifiedKineticEnergy_def]; positivity

end StrongMHD

section StrongAlgorithms

/-- Strong-form Crank–Nicolson GPAV ensemble step (Algorithm 1, `AlgoCN`,
`MHD_submit.tex`, lines 356–387). -/
def IsAlgoCNStep {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr pNext lamCurr lamNext : EuclideanSpace ℝ (Fin d) → ℝ)
    (rCurr rNext xi : ℝ) : Prop :=
  ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
  ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
  ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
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
      ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) ∧
  xi = gp.F rNext / strongShiftedEnergy Ω s C₀ uBarNext BBarNext ∧
  (let uHalf := cnAvg uCurr uNext; let BHalf := cnAvg BCurr BNext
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
       (1 - xi) * |s0|)

@[grind =]
theorem isAlgoCNStep_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pCurr pNext lamCurr lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rCurr rNext xi : ℝ) :
    IsAlgoCNStep Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNextHalf gCurlNextHalf bs
        uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext pCurr pNext lamCurr lamNext
        rCurr rNext xi ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      ContDiffOn ℝ 2 (cnAvg uCurr uNext) Ω ∧ ContDiffOn ℝ 2 (cnAvg BCurr BNext) Ω ∧
      ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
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
          ∇ (cnAvg lamCurr lamNext) x + gCurlNextHalf x) ∧
      xi = gp.F rNext / strongShiftedEnergy Ω s C₀ uBarNext BBarNext ∧
      (let uHalf := cnAvg uCurr uNext; let BHalf := cnAvg BCurr BNext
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
              s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarHalf x (EuclideanSpace.single i 1)‖ ^ 2)) +
             s0) + (1 - xi) * |s0|) := by
  rfl

/-- Strong-form BDF2 GPAV ensemble step (Algorithm 2, `AlgoBDF2`,
`MHD_submit.tex`, lines 390–424). -/
def IsAlgoBDF2Step {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rStarCurr rStarNext xi : ℝ) : Prop :=
  ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
  ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
  DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
  IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
  (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
    -xi • directionalConvection uTilde uTilde x +
      (s * xi) • directionalConvection BTilde BTilde x +
      νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
  (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
    xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
      γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) ∧
  xi = gp.F rStarNext / strongShiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext ∧
  (let s0 := (∫ x in Ω, ⟪fNext x, uBarNext x⟫_ℝ) +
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
       (1 - xi) * |s0|)

@[grind =]
theorem isAlgoBDF2Step_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (gp : GPAVPair)
    (s C₀ dt νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pNext lamNext : EuclideanSpace ℝ (Fin d) → ℝ) (rStarCurr rStarNext xi : ℝ) :
    IsAlgoBDF2Step Ω gp s C₀ dt νBar νPrime γBar γPrime νj γj fNext gCurlNext bs
        uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi ↔
      ContDiffOn ℝ 2 uNext Ω ∧ ContDiffOn ℝ 2 BNext Ω ∧
      ContDiffOn ℝ 2 uTilde Ω ∧ ContDiffOn ℝ 2 BTilde Ω ∧
      DifferentiableOn ℝ pNext Ω ∧ DifferentiableOn ℝ lamNext Ω ∧
      IsClassicalDivergenceFreeOn Ω uNext ∧ IsClassicalDivergenceFreeOn Ω BNext ∧
      (∀ x ∈ Ω, bdf2Diff dt (uPrev x) (uCurr x) (uNext x) =
        -xi • directionalConvection uTilde uTilde x +
          (s * xi) • directionalConvection BTilde BTilde x +
          νBar • Δ uNext x + νPrime • Δ uTilde x - ∇ pNext x + fNext x) ∧
      (∀ x ∈ Ω, bdf2Diff dt (BPrev x) (BCurr x) (BNext x) =
        xi • directionalConvection BTilde uTilde x - xi • directionalConvection uTilde BTilde x +
          γBar • Δ BNext x + γPrime • Δ BTilde x - ∇ lamNext x + gCurlNext x) ∧
      xi = gp.F rStarNext / strongShiftedEnergy Ω s C₀ uBarHalfNext BBarHalfNext ∧
      (let s0 := (∫ x in Ω, ⟪fNext x, uBarNext x⟫_ℝ) +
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
              s * γj * ∑ i : Fin d, ‖fderiv ℝ BBarNext x (EuclideanSpace.single i 1)‖ ^ 2)) +
             s0) + (1 - xi) * |s0|) := by
  rfl

end StrongAlgorithms

section AnalyticalTestSolutions

private lemma hasFDerivAt_proj_comp {k : Fin 2} {φ : ℝ → ℝ} {φ' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : HasDerivAt φ φ' (x k)) :
    HasFDerivAt (fun y ↦ φ (y k)) (φ' • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
  hφ.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma pointwiseDiv_fin2_basis {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Lf Lg : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f Lf x) (hg : HasFDerivAt g Lg x) :
    pointwiseDiv (fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x =
      Lf (EuclideanSpace.single (0 : Fin 2) 1) + Lg (EuclideanSpace.single (1 : Fin 2) 1) := by
  have hd : HasFDerivAt (fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (Lf.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        Lg.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x :=
    (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]; rfl

/-- Exact velocity `u_ε(x, y, t) = ((y⁵ + t²)(1 + ε), (x⁵ + t²)(1 + ε))` for the Section 5.1
convergence test (`MHD_submit.tex`, line 769). -/
def convTestU (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((x 1 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single 0 1 +
    ((x 0 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single 1 1

@[simp] theorem convTestU_apply_zero (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestU ε t x 0 = (x 1 ^ 5 + t ^ 2) * (1 + ε) := by simp [convTestU]

@[simp] theorem convTestU_apply_one (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestU ε t x 1 = (x 0 ^ 5 + t ^ 2) * (1 + ε) := by simp [convTestU]

/-- Exact pressure `p_ε(x, y, t) = 10 (2x - 1)(2y - 1)(1 + t²)(1 + ε)` for the Section 5.1
convergence test (`MHD_submit.tex`, line 770). -/
def convTestP (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * (2 * x 0 - 1) * (2 * x 1 - 1) * (1 + t ^ 2) * (1 + ε)

@[simp] theorem convTestP_apply (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestP ε t x = 10 * (2 * x 0 - 1) * (2 * x 1 - 1) * (1 + t ^ 2) * (1 + ε) := by rfl

/-- Exact magnetic field `B_ε(x, y, t) = ((sin(π y) + t²)(1 + ε), (sin(π x) + t²)(1 + ε))` for
the Section 5.1 convergence test (`MHD_submit.tex`, line 771). -/
def convTestB (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((Real.sin (Real.pi * x 1) + t ^ 2) * (1 + ε)) • EuclideanSpace.single 0 1 +
    ((Real.sin (Real.pi * x 0) + t ^ 2) * (1 + ε)) • EuclideanSpace.single 1 1

@[simp] theorem convTestB_apply_zero (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestB ε t x 0 = (Real.sin (Real.pi * x 1) + t ^ 2) * (1 + ε) := by simp [convTestB]

@[simp] theorem convTestB_apply_one (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    convTestB ε t x 1 = (Real.sin (Real.pi * x 0) + t ^ 2) * (1 + ε) := by simp [convTestB]

theorem isClassicalDivergenceFreeOn_convTestU (ε t : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (convTestU ε t) := by
  let φ : ℝ → ℝ := fun z ↦ (z ^ 5 + t ^ 2) * (1 + ε)
  have hφ : ∀ z, HasDerivAt φ (5 * z ^ 4 * (1 + ε)) z := fun z ↦
    (((hasDerivAt_pow 5 z).add_const (t ^ 2)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : convTestU ε t = fun y ↦ φ (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      φ (y 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (convTestU ε t) x := fun x ↦
    (((hasFDerivAt_proj_comp (hφ (x 1))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      |>.add ((hasFDerivAt_proj_comp (hφ (x 0))).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ congrFun heq y)).differentiableAt
  refine ⟨fun x _ ↦ (hdiff x).differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hasFDerivAt_proj_comp (hφ (x 1)))
    (hasFDerivAt_proj_comp (hφ (x 0)))]
  simp [PiLp.proj_apply]

theorem isClassicalDivergenceFreeOn_convTestB (ε t : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (convTestB ε t) := by
  let ψ : ℝ → ℝ := fun z ↦ (Real.sin (Real.pi * z) + t ^ 2) * (1 + ε)
  have hψ : ∀ z, HasDerivAt ψ (Real.cos (Real.pi * z) * Real.pi * (1 + ε)) z := fun z ↦
    ((((Real.hasDerivAt_sin (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).add_const
      (t ^ 2)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : convTestB ε t = fun y ↦ ψ (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ψ (y 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (convTestB ε t) x := fun x ↦
    (((hasFDerivAt_proj_comp (hψ (x 1))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      |>.add ((hasFDerivAt_proj_comp (hψ (x 0))).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ congrFun heq y)).differentiableAt
  refine ⟨fun x _ ↦ (hdiff x).differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hasFDerivAt_proj_comp (hψ (x 1)))
    (hasFDerivAt_proj_comp (hψ (x 0)))]
  simp [PiLp.proj_apply]

theorem integral_convTestP_unitSquare_eq_zero (ε t : ℝ) :
    ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, convTestP ε t x = 0 := by
  let eL := EuclideanSpace.equiv (Fin 2) ℝ
  have hmp1 : MeasurePreserving (⇑eL.symm) volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hemb1 : MeasurableEmbedding (⇑eL.symm) := eL.symm.toHomeomorph.measurableEmbedding
  have hpre1 : (⇑eL.symm) ⁻¹' boxIcc (0 : Fin 2 → ℝ) 1 = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    rw [boxIcc_eq_preimage]; ext y; simp [eL]
  rw [← hmp1.setIntegral_preimage_emb hemb1 (convTestP ε t) (boxIcc 0 1), hpre1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume volume := volume_preserving_finTwoArrow ℝ
  have hemb2 := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre2 : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y; simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
  let g : ℝ × ℝ → ℝ := fun z ↦ 10 * (2 * z.1 - 1) * (2 * z.2 - 1) * (1 + t ^ 2) * (1 + ε)
  have hfun : (fun y : Fin 2 → ℝ ↦ convTestP ε t (eL.symm y)) =
      fun y ↦ g (MeasurableEquiv.finTwoArrow y) := by
    ext y; simp [convTestP, g, eL]
  rw [hfun, ← hpre2, hmp2.setIntegral_preimage_emb hemb2 g (Set.Icc 0 1 ×ˢ Set.Icc 0 1)]
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod ℝ ℝ] at hg_int ⊢
  rw [setIntegral_prod g hg_int]
  have hy_zero : ∫ y in Set.Icc (0 : ℝ) 1, (2 * y - 1) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ z ^ 2 - z)
        (fun y _ ↦ ((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).congr_deriv (by ring))
        ((by fun_prop : Continuous (fun y : ℝ ↦ 2 * y - 1)).intervalIntegrable 0 1)]
    norm_num
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  rw [show (fun y : ℝ ↦ g (x, y)) =
      fun y ↦ (10 * (2 * x - 1) * (1 + t ^ 2) * (1 + ε)) * (2 * y - 1) from
      funext fun y ↦ by dsimp [g]; ring, integral_const_mul, hy_zero, mul_zero]

/-- Initial velocity `u_ε^0` for the Section 5.2 stability test (`MHD_submit.tex`, line 1000). -/
def stabTestU0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + ε)) •
      EuclideanSpace.single 0 1 -
    (x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + ε)) •
      EuclideanSpace.single 1 1

@[simp] theorem stabTestU0_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestU0 ε x 0 =
      x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + ε) := by
  simp [stabTestU0]

@[simp] theorem stabTestU0_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestU0 ε x 1 =
      -(x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + ε)) := by
  simp [stabTestU0]

/-- Initial pressure `p_ε^0 = 0` for the Section 5.2 stability test
(`MHD_submit.tex`, line 1001). -/
def stabTestP0 (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

@[simp] theorem stabTestP0_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestP0 ε x = 0 := by rfl

/-- Initial magnetic field `B_ε^0(x, y) = (sin(π x) cos(π y)(1 + ε), -sin(π y) cos(π x))` for
the Section 5.2 stability test (`MHD_submit.tex`, line 1002). -/
def stabTestB0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * (1 + ε)) • EuclideanSpace.single 0 1 -
    (Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 0)) • EuclideanSpace.single 1 1

@[simp] theorem stabTestB0_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestB0 ε x 0 = Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * (1 + ε) := by
  simp [stabTestB0]

@[simp] theorem stabTestB0_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabTestB0 ε x 1 = -(Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 0)) := by
  simp [stabTestB0]

theorem isClassicalDivergenceFreeOn_stabTestU0 (ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (stabTestU0 ε) := by
  let φ : ℝ → ℝ := fun z ↦ z ^ 2 * (z - 1) ^ 2
  let φ' : ℝ → ℝ := fun z ↦ 2 * z * (z - 1) * (2 * z - 1)
  let ψ : ℝ → ℝ := fun z ↦ z * (z - 1) * (2 * z - 1) * (1 + ε)
  have hφ : ∀ z, HasDerivAt φ (φ' z) z := fun z ↦
    ((hasDerivAt_pow 2 z).mul ((hasDerivAt_id z |>.sub_const 1).pow 2)).congr_deriv
      (by dsimp [φ']; ring)
  have hψ : ∀ z, HasDerivAt ψ ((6 * z ^ 2 - 6 * z + 1) * (1 + ε)) z := fun z ↦ by
    have heqψ : ψ = fun y ↦ (2 * y ^ 3 - 3 * y ^ 2 + y) * (1 + ε) :=
      funext fun y ↦ by dsimp [ψ]; ring
    rw [heqψ]
    exact (((((hasDerivAt_pow 3 z).const_mul 2).sub ((hasDerivAt_pow 2 z).const_mul 3)).add
      (hasDerivAt_id z)).mul_const (1 + ε)).congr_deriv (by ring)
  have heq : stabTestU0 ε = fun y ↦ (φ (y 0) * ψ (y 1)) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-(φ (y 1) * ψ (y 0))) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext y; simp [stabTestU0, φ, ψ, sub_eq_add_neg]; ring
  have hd0 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0) * ψ (y 1)) _ x :=
    fun x ↦ (hasFDerivAt_proj_comp (hφ (x 0))).mul (hasFDerivAt_proj_comp (hψ (x 1)))
  have hd1 : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(φ (y 1) * ψ (y 0))) _ x :=
    fun x ↦ ((hasFDerivAt_proj_comp (hφ (x 1))).mul (hasFDerivAt_proj_comp (hψ (x 0)))).neg
  have hd : ∀ x, HasFDerivAt (stabTestU0 ε) _ x := fun x ↦
    ((hd0 x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |>.add
      ((hd1 x).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrFun heq y)
  refine ⟨fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt, fun x _ ↦ ?_⟩
  rw [heq, pointwiseDiv_fin2_basis (hd0 x) (hd1 x)]
  simp [PiLp.proj_apply, φ', ψ]; ring

theorem stabTestU0_eq_zero_on_frontier_unitSquare (ε : ℝ) :
    ∀ x ∈ frontier (boxIcc (0 : Fin 2 → ℝ) 1), stabTestU0 ε x = 0 := by
  intro x hx
  rcases mem_frontier_boxIcc_iff.mp hx with ⟨_, i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases hi with h | h <;>
    simp only [Pi.zero_apply, Pi.one_apply] at h <;>
    ext j <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [h]

theorem pointwiseDiv_stabTestB0 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv (stabTestB0 ε) x =
      ε * Real.pi * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  let s := fun z ↦ Real.sin (Real.pi * z)
  let c := fun z ↦ Real.cos (Real.pi * z)
  have hs : ∀ z, HasDerivAt s (Real.pi * c z) z := fun z ↦
    ((Real.hasDerivAt_sin (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).congr_deriv
      (by dsimp [c]; ring)
  have hc : ∀ z, HasDerivAt c (-Real.pi * s z) z := fun z ↦
    ((Real.hasDerivAt_cos (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul Real.pi)).congr_deriv
      (by dsimp [s]; ring)
  have heq : stabTestB0 ε = fun y ↦ (s (y 0) * c (y 1) * (1 + ε)) • EuclideanSpace.single 0 1 +
      (-(s (y 1) * c (y 0))) • EuclideanSpace.single 1 1 := by
    ext y; simp [stabTestB0, s, c, sub_eq_add_neg]
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ s (y 0) * c (y 1) * (1 + ε)) _ x :=
    ((hasFDerivAt_proj_comp (hs (x 0))).mul (hasFDerivAt_proj_comp (hc (x 1)))).mul_const (1 + ε)
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(s (y 1) * c (y 0))) _ x :=
    ((hasFDerivAt_proj_comp (hs (x 1))).mul (hasFDerivAt_proj_comp (hc (x 0)))).neg
  rw [heq, pointwiseDiv_fin2_basis hd0 hd1]
  simp [PiLp.proj_apply, c, s]; ring

theorem isClassicalDivergenceFreeOn_stabTestB0_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (stabTestB0 0) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hdiff : Differentiable ℝ (stabTestB0 0) := by
    change Differentiable ℝ fun x ↦
      (Real.sin (Real.pi * p0 x) * Real.cos (Real.pi * p1 x) * (1 + (0 : ℝ))) •
        EuclideanSpace.single 0 1 -
      (Real.sin (Real.pi * p1 x) * Real.cos (Real.pi * p0 x)) • EuclideanSpace.single 1 1
    fun_prop
  refine ⟨hdiff.differentiableOn, fun x _ ↦ by rw [pointwiseDiv_stabTestB0 0 x]; simp⟩

end AnalyticalTestSolutions

end Papers.arxiv_2209_02853

end
