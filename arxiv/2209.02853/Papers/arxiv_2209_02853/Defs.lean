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

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Core Definitions for GPAV Ensemble MHD Algorithms

Core definitions for John Carter, Daozhi Han, and Nan Jiang, *"Second Order, Unconditionally
Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics Equations"* (`arXiv:2209.02853`).

## Main definitions
- Ensemble statistics: `ensembleMean`, `ensembleFluctuation`, `ensembleMaxFluctuation`,
  and spatial variants `ensembleMeanFn`, `ensembleFluctuationFn`, `ensembleMaxFluctuationOn`.
- Crank–Nicolson and BDF2 time averages, extrapolations, and scalar recovery:
  `cnAvg`, `cnExtrap`, `bdf2ExtrapHalf`, `bdf2ExtrapNext`, `bdf2Diff`, `bdf2RecoverR`.
- Shifted energy and GPAV auxiliary variable pairs: `shiftedEnergy`, `strongShiftedEnergy`,
  `GPAVPair`, `quadraticGPAVPair`.
- Weak/FEM MHD pairings on canonical `TauCeti.PDE` Sobolev carriers (`SobolevH10Vec`,
  `l2ZeroMeanSubmodule`, `solenoidalH10Submodule`, `divPressureBilin`,
  `IsGradBabuskaBrezziWith`) and the boundary forcing integral `boundaryForcingTerm` (`B_S`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped InnerProductSpace

section EnsembleStats

/-- Ensemble mean of a real-valued parameter across `J` realizations (`mean`, p. 4). -/
def ensembleMean (J : ℕ) (p : Fin J → ℝ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, p j

theorem ensembleMean_def (J : ℕ) (p : Fin J → ℝ) :
    ensembleMean J p = (1 / (J : ℝ)) * ∑ j : Fin J, p j := by
  rfl

/-- Ensemble fluctuation `p_j - mean(p)` for realization `j` (`fluctuation`, p. 4). -/
def ensembleFluctuation (J : ℕ) (p : Fin J → ℝ) (j : Fin J) : ℝ :=
  p j - ensembleMean J p

theorem ensembleFluctuation_def (J : ℕ) (p : Fin J → ℝ) (j : Fin J) :
    ensembleFluctuation J p j = p j - ensembleMean J p := by
  rfl

@[simp]
theorem ensembleMean_add_fluctuation (J : ℕ) (p : Fin J → ℝ) (j : Fin J) :
    ensembleMean J p + ensembleFluctuation J p j = p j := by
  simp [ensembleFluctuation]

theorem sum_ensembleFluctuation_eq_zero {J : ℕ} (hJ : 0 < J) (p : Fin J → ℝ) :
    ∑ j : Fin J, ensembleFluctuation J p j = 0 := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp only [ensembleFluctuation, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ensembleMean]
  field_simp [hJne]
  ring

theorem ensembleMean_nonneg {J : ℕ} (p : Fin J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    0 ≤ ensembleMean J p := by
  unfold ensembleMean
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ ↦ hp j))

theorem ensembleMean_pos {J : ℕ} (hJ : 0 < J) (p : Fin J → ℝ) (hp : ∀ j, 0 < p j) :
    0 < ensembleMean J p := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  unfold ensembleMean
  refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr hJ)) ?_
  exact Finset.sum_pos (fun j _ ↦ hp j) Finset.univ_nonempty

/-- Maximum magnitude of ensemble fluctuation across realizations (`ν'_max`, `γ'_max`, p. 4). -/
def ensembleMaxFluctuation (J : ℕ) [NeZero J] (p : Fin J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |ensembleFluctuation J p j|)

theorem ensembleMaxFluctuation_def (J : ℕ) [NeZero J] (p : Fin J → ℝ) :
    ensembleMaxFluctuation J p =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |ensembleFluctuation J p j|) := by
  rfl

theorem abs_ensembleFluctuation_le_max (J : ℕ) [NeZero J] (p : Fin J → ℝ) (j : Fin J) :
    |ensembleFluctuation J p j| ≤ ensembleMaxFluctuation J p :=
  Finset.le_sup' (fun k ↦ |ensembleFluctuation J p k|) (Finset.mem_univ j)

theorem ensembleMaxFluctuation_nonneg (J : ℕ) [NeZero J] (p : Fin J → ℝ) :
    0 ≤ ensembleMaxFluctuation J p := by
  obtain ⟨j⟩ := (inferInstance : Nonempty (Fin J))
  exact (abs_nonneg _).trans (abs_ensembleFluctuation_le_max J p j)

/-- Pointwise ensemble mean of spatially varying parameters on a domain `E`. -/
def ensembleMeanFn {E : Type*} (J : ℕ) (p : Fin J → E → ℝ) (x : E) : ℝ :=
  ensembleMean J (fun j ↦ p j x)

/-- Pointwise ensemble fluctuation of spatially varying parameters on `E`. -/
def ensembleFluctuationFn {E : Type*} (J : ℕ) (p : Fin J → E → ℝ) (j : Fin J) (x : E) : ℝ :=
  ensembleFluctuation J (fun k ↦ p k x) j

/-- Supremum of `|ensembleFluctuationFn|` over realizations `j` and domain points `x ∈ Ω`
(`max_j max_{x ∈ Ω} |ν'_j^n(x)|`, Sec. 1). -/
def ensembleMaxFluctuationOn {E : Type*} (J : ℕ) (Ω : Set E) (p : Fin J → E → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (j : Fin J) (x : E), x ∈ Ω ∧ r = |ensembleFluctuationFn J p j x|}

theorem ensembleMaxFluctuationOn_def {E : Type*} (J : ℕ) (Ω : Set E) (p : Fin J → E → ℝ) :
    ensembleMaxFluctuationOn J Ω p =
      sSup {r : ℝ | ∃ (j : Fin J) (x : E), x ∈ Ω ∧ r = |ensembleFluctuationFn J p j x|} := by
  rfl

@[simp]
theorem ensembleMeanFn_add_fluctuation {E : Type*} (J : ℕ)
    (p : Fin J → E → ℝ) (j : Fin J) (x : E) :
    ensembleMeanFn J p x + ensembleFluctuationFn J p j x = p j x :=
  ensembleMean_add_fluctuation J (fun k ↦ p k x) j

end EnsembleStats

section TimeDiscretization

/-- Crank–Nicolson midpoint time average `(1 / 2) • (vₙ + vₙ₁)`, via `thetaWeight 0`. -/
def cnAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (vₙ vₙ₁ : E) : E :=
  thetaWeight 0 vₙ vₙ₁

theorem cnAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (vₙ vₙ₁ : E) :
    cnAvg vₙ vₙ₁ = thetaWeight 0 vₙ vₙ₁ := by
  rfl

@[simp]
theorem cnAvg_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (vₙ vₙ₁ : E) :
    cnAvg vₙ vₙ₁ = (1 / 2 : ℝ) • (vₙ + vₙ₁) :=
  thetaWeight_zero vₙ vₙ₁

theorem cnAvg_real (a b : ℝ) : cnAvg a b = (a + b) / 2 := by
  simp only [cnAvg_apply, smul_eq_mul]
  ring

theorem cnAvg_add {E : Type*} [AddCommMonoid E] [Module ℝ E] (a₁ a₂ b₁ b₂ : E) :
    cnAvg (a₁ + a₂) (b₁ + b₂) = cnAvg a₁ b₁ + cnAvg a₂ b₂ :=
  thetaWeight_add 0 a₁ a₂ b₁ b₂

theorem cnAvg_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ) (a b : E) :
    cnAvg (c • a) (c • b) = c • cnAvg a b :=
  thetaWeight_smul 0 c a b

theorem map_cnAvg {E E' F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (a b : E) : f (cnAvg a b) = cnAvg (f a) (f b) :=
  map_thetaWeight f 0 a b

/-- Second-order Crank–Nicolson midpoint extrapolation `2 v^{n-1/2} - v^{n-3/2}` (Sec. 1). -/
def cnExtrap {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev₂ vPrev₁ : E) : E :=
  (2 : ℝ) • vPrev₁ - vPrev₂

theorem cnExtrap_def {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev₂ vPrev₁ : E) :
    cnExtrap vPrev₂ vPrev₁ = (2 : ℝ) • vPrev₁ - vPrev₂ := by
  rfl

@[simp]
theorem cnExtrap_real (a b : ℝ) : cnExtrap a b = 2 * b - a := by
  simp [cnExtrap]

/-- BDF2 half-step linear combination `(3 / 2) • v_curr - (1 / 2) • v_prev`, i.e.,
`\overstar{v}^{n+1/2} = (3/2) v^n - (1/2) v^{n-1}` (Sec. 1). -/
def bdf2ExtrapHalf {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev vCurr : E) : E :=
  (3 / 2 : ℝ) • vCurr - (1 / 2 : ℝ) • vPrev

theorem bdf2ExtrapHalf_def {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev vCurr : E) :
    bdf2ExtrapHalf vPrev vCurr = (3 / 2 : ℝ) • vCurr - (1 / 2 : ℝ) • vPrev := by
  rfl

@[simp]
theorem bdf2ExtrapHalf_real (a b : ℝ) : bdf2ExtrapHalf a b = (3 / 2 : ℝ) * b - (1 / 2 : ℝ) * a := by
  simp [bdf2ExtrapHalf]

theorem map_bdf2ExtrapHalf {E E' F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (a b : E) : f (bdf2ExtrapHalf a b) = bdf2ExtrapHalf (f a) (f b) := by
  simp [bdf2ExtrapHalf, map_sub, map_smul]

/-- Second-order BDF2 full-step extrapolation `2 v^n - v^{n-1}` (`\tilde{v}^{n+1}`, Sec. 1). -/
def bdf2ExtrapNext {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev vCurr : E) : E :=
  (2 : ℝ) • vCurr - vPrev

theorem bdf2ExtrapNext_def {E : Type*} [AddCommGroup E] [Module ℝ E] (vPrev vCurr : E) :
    bdf2ExtrapNext vPrev vCurr = (2 : ℝ) • vCurr - vPrev := by
  rfl

@[simp]
theorem bdf2ExtrapNext_real (a b : ℝ) : bdf2ExtrapNext a b = 2 * b - a := by
  simp [bdf2ExtrapNext]

/-- BDF2 time difference quotient `(3 v_{n+1} - 4 v_n + v_{n-1}) / (2 Δt)`. -/
def bdf2Diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (vPrev vCurr vNext : E) : E :=
  (1 / (2 * dt)) • ((3 : ℝ) • vNext - (4 : ℝ) • vCurr + vPrev)

theorem bdf2Diff_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (vPrev vCurr vNext : E) :
    bdf2Diff dt vPrev vCurr vNext =
      (1 / (2 * dt)) • ((3 : ℝ) • vNext - (4 : ℝ) • vCurr + vPrev) := by
  rfl

theorem bdf2Diff_eq_inv_dt_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (vPrev vCurr vNext : E) :
    bdf2Diff dt vPrev vCurr vNext =
      (1 / dt) • ((3 / 2 : ℝ) • vNext - (2 : ℝ) • vCurr + (1 / 2 : ℝ) • vPrev) := by
  rw [bdf2Diff, smul_add, smul_sub, smul_smul, smul_smul, smul_add, smul_sub, smul_smul, smul_smul,
    smul_smul]
  have h1 : (1 / (2 * dt)) * (3 : ℝ) = (1 / dt) * (3 / 2 : ℝ) := by ring
  have h2 : (1 / (2 * dt)) * (4 : ℝ) = (1 / dt) * (2 : ℝ) := by ring
  have h3 : (1 / (2 * dt)) = (1 / dt) * (1 / 2 : ℝ) := by ring
  rw [h1, h2, ← h3]

theorem map_bdf2Diff {E E' F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [FunLike F E E'] [LinearMapClass F ℝ E E']
    (f : F) (dt : ℝ) (vPrev vCurr vNext : E) :
    f (bdf2Diff dt vPrev vCurr vNext) = bdf2Diff dt (f vPrev) (f vCurr) (f vNext) := by
  simp [bdf2Diff, map_add, map_sub, map_smul]

/-- BDF2 auxiliary variable recovery `R^{n+1} = (2/3) \overstar{R}^{n+3/2} + (1/3) R^n`
(`(compRBDF2)`, Sec. 4.2). -/
def bdf2RecoverR (rStarNext rCurr : ℝ) : ℝ :=
  (2 / 3 : ℝ) * rStarNext + (1 / 3 : ℝ) * rCurr

theorem bdf2RecoverR_def (rStarNext rCurr : ℝ) :
    bdf2RecoverR rStarNext rCurr = (2 / 3 : ℝ) * rStarNext + (1 / 3 : ℝ) * rCurr := by
  rfl

theorem bdf2ExtrapHalf_bdf2RecoverR (rStarNext rCurr : ℝ) :
    bdf2ExtrapHalf rCurr (bdf2RecoverR rStarNext rCurr) = rStarNext := by
  simp only [bdf2ExtrapHalf_real, bdf2RecoverR]
  ring

end TimeDiscretization

section EnergyAndGPAV

/-- Shifted energy `E[u, B] = (1/2) ‖u‖_{L²}² + (s/2) ‖B‖_{L²}² + C₀` on `SobolevH10Vec Ω`
(`shiftEner`, Sec. 1). -/
def shiftedEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s C₀ : ℝ) (u B : SobolevH10Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * formNorm (velocityL2Form Ω) u ^ 2 +
    (s / 2 : ℝ) * formNorm (velocityL2Form Ω) B ^ 2 + C₀

theorem shiftedEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s C₀ : ℝ) (u B : SobolevH10Vec Ω) :
    shiftedEnergy Ω s C₀ u B =
      (1 / 2 : ℝ) * formNorm (velocityL2Form Ω) u ^ 2 +
        (s / 2 : ℝ) * formNorm (velocityL2Form Ω) B ^ 2 + C₀ := by
  rfl

theorem shiftedEnergy_ge {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s : ℝ} (hs : 0 ≤ s) (C₀ : ℝ) (u B : SobolevH10Vec Ω) :
    C₀ ≤ shiftedEnergy Ω s C₀ u B := by
  unfold shiftedEnergy
  have h1 : 0 ≤ (1 / 2 : ℝ) * formNorm (velocityL2Form Ω) u ^ 2 := by positivity
  have h2 : 0 ≤ (s / 2 : ℝ) * formNorm (velocityL2Form Ω) B ^ 2 := by positivity
  linarith

theorem shiftedEnergy_pos {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s C₀ : ℝ} (hs : 0 ≤ s) (hC₀ : 0 < C₀) (u B : SobolevH10Vec Ω) :
    0 < shiftedEnergy Ω s C₀ u B :=
  lt_of_lt_of_le hC₀ (shiftedEnergy_ge Ω hs C₀ u B)

/-- Shifted kinetic-magnetic energy on `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
using the Bochner integral over `Ω` (`shiftEner`, Sec. 1). -/
def strongShiftedEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s C₀ : ℝ) (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x in Ω, (1 / 2 : ℝ) * ‖u x‖ ^ 2) + (∫ x in Ω, (s / 2 : ℝ) * ‖B x‖ ^ 2) + C₀

theorem strongShiftedEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s C₀ : ℝ) (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    strongShiftedEnergy Ω s C₀ u B =
      (∫ x in Ω, (1 / 2 : ℝ) * ‖u x‖ ^ 2) + (∫ x in Ω, (s / 2 : ℝ) * ‖B x‖ ^ 2) + C₀ := by
  rfl

theorem strongShiftedEnergy_ge {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {s : ℝ} (hs : 0 ≤ s) (C₀ : ℝ)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    C₀ ≤ strongShiftedEnergy Ω s C₀ u B := by
  unfold strongShiftedEnergy
  have h1 : 0 ≤ ∫ x in Ω, (1 / 2 : ℝ) * ‖u x‖ ^ 2 :=
    integral_nonneg (fun _ ↦ by positivity)
  have h2 : 0 ≤ ∫ x in Ω, (s / 2 : ℝ) * ‖B x‖ ^ 2 :=
    integral_nonneg (fun _ ↦ by positivity)
  linarith

theorem strongShiftedEnergy_pos {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {s C₀ : ℝ} (hs : 0 ≤ s) (hC₀ : 0 < C₀)
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 < strongShiftedEnergy Ω s C₀ u B :=
  lt_of_lt_of_le hC₀ (strongShiftedEnergy_ge Ω hs C₀ u B)

/-- Generalized Positive Auxiliary Variable (GPAV) pair `(F, G)` on `(0, ∞)` satisfying
`(incFuncF)`–`(incFuncG)` (Sec. 1, lines 297–306): `F` and `G` are strictly increasing,
mutually inverse, positive on `(0, ∞)`, with `F` differentiable on `(0, ∞)`. -/
structure GPAVPair where
  /-- Modified-energy transformation `F`. -/
  F : ℝ → ℝ
  /-- Inverse auxiliary-variable map `G = F⁻¹`. -/
  G : ℝ → ℝ
  /-- `F` is strictly increasing on `(0, ∞)`. -/
  strictMonoOn_F : StrictMonoOn F (Set.Ioi 0)
  /-- `F` is differentiable on `(0, ∞)`. -/
  differentiableOn_F : DifferentiableOn ℝ F (Set.Ioi 0)
  /-- Positivity of `F` on `(0, ∞)` (`(incFuncF)`). -/
  F_pos : ∀ {χ : ℝ}, 0 < χ → 0 < F χ
  /-- Positivity of `G` on `(0, ∞)` (`(incFuncG)`). -/
  G_pos : ∀ {χ : ℝ}, 0 < χ → 0 < G χ
  /-- `F (G χ) = χ` on `(0, ∞)`. -/
  F_G_id : ∀ {χ : ℝ}, 0 < χ → F (G χ) = χ
  /-- `G (F χ) = χ` on `(0, ∞)`. -/
  G_F_id : ∀ {χ : ℝ}, 0 < χ → G (F χ) = χ

theorem GPAVPair.strictMonoOn_G (gp : GPAVPair) : StrictMonoOn gp.G (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  rw [not_lt] at hle
  have hxG : 0 < gp.G x := gp.G_pos hx
  have hyG : 0 < gp.G y := gp.G_pos hy
  have hF : gp.F (gp.G y) ≤ gp.F (gp.G x) := gp.strictMonoOn_F.monotoneOn hyG hxG hle
  rw [gp.F_G_id hy, gp.F_G_id hx] at hF
  exact not_lt_of_ge hF hxy

/-- Canonical quadratic GPAV pair `F(χ) = χ²` and `G(χ) = √χ` used in Section 5 (`numTestSec`)
and in the remark following Theorem 6 (Sec. 3.2, line 643). -/
def quadraticGPAVPair : GPAVPair where
  F χ := χ ^ 2
  G χ := Real.sqrt χ
  strictMonoOn_F x hx y _ hxy := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hx]) hxy
  differentiableOn_F := (differentiable_pow 2).differentiableOn
  F_pos h := sq_pos_of_pos h
  G_pos h := Real.sqrt_pos.mpr h
  F_G_id h := Real.sq_sqrt h.le
  G_F_id h := Real.sqrt_sq h.le

@[simp]
theorem quadraticGPAVPair_F (χ : ℝ) : quadraticGPAVPair.F χ = χ ^ 2 := by
  rfl

@[simp]
theorem quadraticGPAVPair_G (χ : ℝ) : quadraticGPAVPair.G χ = Real.sqrt χ := by
  rfl

end EnergyAndGPAV

section WeakAndBoundarySpaces

/-- `L²(Ω; ℝ^d)` carrier matching `sobolevH10VecValueL` in `TauCeti.PDE`. -/
abbrev L2Vec {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- LBB equivalence on bounded open sets: `v ∈ solenoidalH10Submodule Ω` iff
`divPressureBilin Ω v q = 0` for all `q ∈ l2ZeroMeanSubmodule Ω` (`V`, Sec. 2, line 444). -/
theorem mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : SobolevH10Vec Ω) :
    v ∈ solenoidalH10Submodule Ω ↔
      ∀ q : l2ZeroMeanSubmodule Ω, divPressureBilin Ω v q = 0 := by
  rw [mem_solenoidalH10Submodule_iff]
  constructor
  · intro hv q
    rw [divPressureBilin_apply, hv, inner_zero_left, neg_zero]
  · intro h
    have hmem := sobolevDivH10L_mem_l2ZeroMeanSubmodule hb v
    have hself := h ⟨sobolevDivH10L v, hmem⟩
    rw [divPressureBilin_apply, neg_eq_zero, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero] at hself
    exact hself

/-- Combined viscous and magnetic dissipation rate `∫_Ω (ν_j |∇u|² + s γ_j |∇B|²) dΩ`
expressed via `formNorm (velocityGradForm Ω)` on `SobolevH10Vec Ω`. -/
def discreteDissipation {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s ν γ : ℝ) (u B : SobolevH10Vec Ω) : ℝ :=
  ν * formNorm (velocityGradForm Ω) u ^ 2 + s * γ * formNorm (velocityGradForm Ω) B ^ 2

theorem discreteDissipation_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s ν γ : ℝ) (u B : SobolevH10Vec Ω) :
    discreteDissipation Ω s ν γ u B =
      ν * formNorm (velocityGradForm Ω) u ^ 2 + s * γ * formNorm (velocityGradForm Ω) B ^ 2 := by
  rfl

theorem discreteDissipation_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {s ν γ : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (u B : SobolevH10Vec Ω) :
    0 ≤ discreteDissipation Ω s ν γ u B := by
  unfold discreteDissipation
  positivity

/-- Weak forcing pairing `S₀ = (f, u) + s (gCurl, B) + bs` in `AlgoCND`, `AlgoBDFD`,
Theorem 5 (Sec. 3.1), Theorem 6 (Sec. 3.2), and Section 4. -/
def weakForcingPairing {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (f gCurl : L2Vec Ω) (u B : SobolevH10Vec Ω) (bs : ℝ := 0) : ℝ :=
  ⟪f, sobolevH10VecValueL u⟫_ℝ + s * ⟪gCurl, sobolevH10VecValueL B⟫_ℝ + bs

theorem weakForcingPairing_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (f gCurl : L2Vec Ω) (u B : SobolevH10Vec Ω) (bs : ℝ) :
    weakForcingPairing Ω s f gCurl u B bs =
      ⟪f, sobolevH10VecValueL u⟫_ℝ + s * ⟪gCurl, sobolevH10VecValueL B⟫_ℝ + bs := by
  rfl

@[simp]
theorem weakForcingPairing_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (u B : SobolevH10Vec Ω) :
    weakForcingPairing Ω s 0 0 u B 0 = 0 := by
  simp [weakForcingPairing]

/-- Boundary forcing integral `B_S(u, B)` over `Γ = frontier Ω` using
`euclideanSurfaceMeasure Ω` (`B_S`, Sec. 1, lines 335–337). -/
def boundaryForcingTerm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s ν γ : ℝ) (nHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in frontier Ω,
    (-(1 / 2 : ℝ) * ‖u x‖ ^ 2 * ⟪u x, nHat x⟫_ℝ -
      (s / 2 : ℝ) * ‖B x‖ ^ 2 * ⟪u x, nHat x⟫_ℝ +
      ν * ⟪u x, fderiv ℝ u x (nHat x)⟫_ℝ -
      p x * ⟪u x, nHat x⟫_ℝ +
      s * ⟪B x, u x⟫_ℝ * ⟪B x, nHat x⟫_ℝ +
      s * γ * ⟪B x, fderiv ℝ B x (nHat x)⟫_ℝ -
      s * lam x * ⟪B x, nHat x⟫_ℝ) ∂euclideanSurfaceMeasure Ω

theorem boundaryForcingTerm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s ν γ : ℝ) (nHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryForcingTerm Ω s ν γ nHat u B p lam =
      ∫ x in frontier Ω,
        (-(1 / 2 : ℝ) * ‖u x‖ ^ 2 * ⟪u x, nHat x⟫_ℝ -
          (s / 2 : ℝ) * ‖B x‖ ^ 2 * ⟪u x, nHat x⟫_ℝ +
          ν * ⟪u x, fderiv ℝ u x (nHat x)⟫_ℝ -
          p x * ⟪u x, nHat x⟫_ℝ +
          s * ⟪B x, u x⟫_ℝ * ⟪B x, nHat x⟫_ℝ +
          s * γ * ⟪B x, fderiv ℝ B x (nHat x)⟫_ℝ -
          s * lam x * ⟪B x, nHat x⟫_ℝ) ∂euclideanSurfaceMeasure Ω := by
  rfl

theorem boundaryForcingTerm_eq_zero_of_zero_on_frontier {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (s ν γ : ℝ)
    (nHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (p lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ x ∈ frontier Ω, u x = 0) (hB : ∀ x ∈ frontier Ω, B x = 0) :
    boundaryForcingTerm Ω s ν γ nHat u B p lam = 0 := by
  unfold boundaryForcingTerm
  refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ ?_)
  rw [hu x hx, hB x hx]
  simp

end WeakAndBoundarySpaces

namespace SobolevVec

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

-- Shared scoped shortcuts matching `TauCeti.PDE` (`TemamForm`, `StokesAgmon`, `SaddlePoint`) so
-- `Submodule ℝ (SobolevH10Vec Ω)` agrees syntactically across all modules in this paper without
-- unfolding `W1p0` through `WithLp`.
/-- Scoped `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω` matching `TauCeti.PDE`. -/
scoped instance (priority := high) instNormedAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) :=
  inferInstance

/-- Scoped `InnerProductSpace` shortcut on `SobolevH10Vec Ω` matching `TauCeti.PDE`. -/
scoped instance (priority := high) instInnerProductSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (SobolevH10Vec Ω) :=
  inferInstance

/-- Scoped `NormedSpace` shortcut on `SobolevH10Vec Ω` matching `TauCeti.PDE`. -/
scoped instance (priority := high) instNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) :=
  inferInstance

/-- Scoped `AddCommGroup` shortcut on `SobolevH10Vec Ω` matching `TauCeti.PDE`. -/
scoped instance (priority := high) instAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) :=
  inferInstance

/-- Scoped `Module ℝ` shortcut on `SobolevH10Vec Ω` matching `TauCeti.PDE`. -/
scoped instance (priority := high) instModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) :=
  inferInstance

end SobolevVec

end Papers.arxiv_2209_02853

end
