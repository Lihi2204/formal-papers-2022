module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Papers.arxiv_2207_07261.LowOrder
public import Papers.arxiv_2207_07261.WettingDrying
public import Papers.arxiv_2207_07261.EntropyStability
public import Papers.arxiv_2207_07261.MonolithicLimiting
public import Papers.arxiv_2207_07261.MomentumLimiting
public import Papers.arxiv_2207_07261.EntropyFix
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2207_07261.EntropyFixAndProperties
import Papers.arxiv_2207_07261.EntropyLimitedStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Benchmarks, Thacker's Parabolic Lake, and Conforming Simplicial Witnesses

Formalizes Section 5 (`\label{sec:swe-num}`, `L1012–1446`) of `arXiv:2207.07261v1`
(`iccfd11-3003.tex`) under standard Lean axioms: dry-island lake at rest (`L1012–1013`),
Thacker's parabolic lake (`L1395–1412`), 1D moving-water witness, and conforming simplicial
Theorem 9(iv) witness on `(0, 1)²` (adaptive SSP-RK CFL rules live in `AdaptiveCfl.lean`).

## Source correspondence
- `iccfd11-3003.tex`, Section 5 (`L1012–1446`).

## Formalization notes
None for the declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Dry-Island Lake at Rest (`L1012–1013`) -/

section DryIslandLakeAtRest

/-- Bottom bathymetry `b(x) = max(0, 0.25 - 5 (x - 0.5)²)` for Section 5.1.1 (`L1012`). -/
def lakeAtRestIslandB (x : Euc[1]) : ℝ := max 0 (0.25 - 5 * (x.ofLp 0 - 0.5) ^ 2)
@[grind =] theorem lakeAtRestIslandB_apply (x : Euc[1]) : lakeAtRestIslandB x =
    max 0 (0.25 - 5 * (x.ofLp 0 - 0.5) ^ 2) := by unfold lakeAtRestIslandB; rfl

/-- Initial free-surface elevation `H₀(x)` separating two unequal pools across the island. -/
def lakeAtRestIslandSurface (x : Euc[1]) : ℝ :=
  max (if x.ofLp 0 < 0.5 then 0.2 else 0.1) (lakeAtRestIslandB x)
@[grind =] theorem lakeAtRestIslandSurface_apply (x : Euc[1]) :
    lakeAtRestIslandSurface x = max (if x.ofLp 0 < 0.5 then 0.2 else 0.1)
      (lakeAtRestIslandB x) := by unfold lakeAtRestIslandSurface; rfl

/-- Initial water depth `h₀(x) = H₀(x) - b(x)` for the dry-island lake at rest. -/
def lakeAtRestIslandDepth (x : Euc[1]) : ℝ := lakeAtRestIslandSurface x - lakeAtRestIslandB x
@[grind =] theorem lakeAtRestIslandDepth_apply (x : Euc[1]) : lakeAtRestIslandDepth x =
    lakeAtRestIslandSurface x - lakeAtRestIslandB x := by unfold lakeAtRestIslandDepth; rfl

/-- Nonnegativity of `lakeAtRestIslandDepth`. -/
theorem lakeAtRestIslandDepth_nonneg (x : Euc[1]) : 0 ≤ lakeAtRestIslandDepth x :=
  sub_nonneg.mpr (le_max_right _ _)

private lemma single0_apply (r : ℝ) : (EuclideanSpace.single (0 : Fin 1) r).ofLp 0 = r := by simp

/-- Exact profile evaluations at `x ∈ {0.1, 0.4, 0.5, 0.5 + √0.03, 0.7, 0.9}`. -/
theorem lakeAtRestIsland_evals :
    (lakeAtRestIslandB (EuclideanSpace.single 0 0.1) = 0 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 0.1) = 0.2 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 0.1) = 0.2) ∧
    (lakeAtRestIslandB (EuclideanSpace.single 0 0.4) = 0.2 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 0.4) = 0.2 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 0.4) = 0) ∧
    (lakeAtRestIslandB (EuclideanSpace.single 0 0.5) = 0.25 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 0.5) = 0.25 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 0.5) = 0) ∧
    (lakeAtRestIslandB (EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)) = 0.1 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)) = 0.1 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)) = 0) ∧
    (lakeAtRestIslandB (EuclideanSpace.single 0 0.7) = 0.05 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 0.7) = 0.1 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 0.7) = 0.05) ∧
    (lakeAtRestIslandB (EuclideanSpace.single 0 0.9) = 0 ∧
      lakeAtRestIslandSurface (EuclideanSpace.single 0 0.9) = 0.1 ∧
      lakeAtRestIslandDepth (EuclideanSpace.single 0 0.9) = 0.1) := by
  have hsq : Real.sqrt 0.03 ^ 2 = 0.03 := Real.sq_sqrt (by norm_num)
  have hb3 : lakeAtRestIslandB (EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)) = 0.1 := by
    simp only [lakeAtRestIslandB_apply, single0_apply, add_sub_cancel_left, hsq]; norm_num
  have hs3 : lakeAtRestIslandSurface (EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)) = 0.1 := by
    rw [lakeAtRestIslandSurface_apply, single0_apply, hb3,
      ite_eq_right (by linarith [Real.sqrt_nonneg (0.03 : ℝ)])]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨hb3, hs3, by rw [lakeAtRestIslandDepth_apply, hs3, hb3]; norm_num⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩ <;>
  · simp only [lakeAtRestIslandDepth_apply, lakeAtRestIslandSurface_apply,
      lakeAtRestIslandB_apply, single0_apply]; norm_num

/-- Six-node shoreline-aligned mesh coordinates `{0.1, 0.4, 0.5, 0.5 + √0.03, 0.7, 0.9}`. -/
def islandWitnessNodes : Fin 6 → Euc[1]
  | 0 => EuclideanSpace.single 0 0.1 | 1 => EuclideanSpace.single 0 0.4
  | 2 => EuclideanSpace.single 0 0.5 | 3 => EuclideanSpace.single 0 (0.5 + Real.sqrt 0.03)
  | 4 => EuclideanSpace.single 0 0.7 | 5 => EuclideanSpace.single 0 0.9

/-- Symmetric nearest-neighbor 1D mesh stencil on `Fin 6`. -/
def islandWitnessStencil : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1} | 1 => {0, 1, 2} | 2 => {1, 2, 3}
  | 3 => {2, 3, 4} | 4 => {3, 4, 5} | 5 => {4, 5}

/-- Exact 1D $P_1$ nodal gradient matrix `c_{ij} = ∫ φ_i φ_j' dx` on the 6-node mesh. -/
def islandWitnessC (i j : Fin 6) : Euc[1] :=
  let e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  if i = j then if i = 0 then (-1 / 2 : ℝ) • e else if i = 5 then (1 / 2 : ℝ) • e else 0
  else if j.val = i.val + 1 then (1 / 2 : ℝ) • e
  else if i.val = j.val + 1 then (-1 / 2 : ℝ) • e else 0

/-- **Dry-island lake-at-rest witness (`L1012–1013`, `L1053–1055`)**: the 6-node shoreline-aligned
discretization satisfies `IsDiscreteLakeAtRest`, separates unequal pools (`H₀ = 0.2 ≠ 0.1 = H₅`),
has a dry crest (`h₂ = 0`) and shorelines (`h₁ = h₃ = 0`), and zeros discrete operators. -/
theorem dryIslandLakeAtRest_witness (g σ δ : ℝ) (m d_coeff : Fin 6 → Fin 6 → ℝ)
    (mLump : Fin 6 → ℝ) (β : Fin 6 → Fin 6 → ℝ) (hσ : 0 < σ) (hδ : 0 < δ)
    (hm : ∀ i, 0 < mLump i) (hd_nn : ∀ i j, 0 ≤ d_coeff i j)
    (hd_pos : ∀ i, ∀ j ∈ (islandWitnessStencil i).erase i, 0 < d_coeff i j) :
    let h := fun i ↦ lakeAtRestIslandDepth (islandWitnessNodes i)
    let b := fun i ↦ lakeAtRestIslandB (islandWitnessNodes i)
    IsDiscreteLakeAtRest islandWitnessStencil h b (0 : Fin 6 → Euc[1]) 0 ∧
      h 0 + b 0 ≠ h 5 + b 5 ∧ (h 1 = 0 ∧ h 2 = 0 ∧ h 3 = 0) ∧
      (∀ i, ∑ j ∈ islandWitnessStencil i, islandWitnessC i j = 0) ∧
      (∀ i, sweTargetMassRhs islandWitnessStencil islandWitnessC 0 i = 0 ∧
        sweTargetMomRhs g islandWitnessStencil islandWitnessC h b 0 i = 0) ∧
      (∀ i, lowOrderMassRhs islandWitnessStencil d_coeff islandWitnessC h b 0 i = 0 ∧
        lowOrderMomRhs g islandWitnessStencil d_coeff islandWitnessC h b 0 0 i = 0) ∧
      (∀ i,
        let hdot := fun k ↦ (mLump k)⁻¹ *
          lowOrderMassRhs islandWitnessStencil d_coeff islandWitnessC h b 0 k
        let hvdot := fun k ↦ (mLump k)⁻¹ •
          lowOrderMomRhs g islandWitnessStencil d_coeff islandWitnessC h b 0 0 k
        let fStar_h := limitedMassFlux islandWitnessStencil d_coeff islandWitnessC h b 0
          (rawMassFlux m d_coeff islandWitnessC h b hdot 0)
        let fStar_hv := limitedMomFlux g d_coeff islandWitnessC h b 0 0
          (localVelMin g islandWitnessStencil d_coeff islandWitnessC h b 0 0)
          (localVelMax g islandWitnessStencil d_coeff islandWitnessC h b 0 0)
          fStar_h (rawMomFlux m d_coeff islandWitnessC h b 0 0 hvdot)
        lowOrderMassRhs islandWitnessStencil d_coeff islandWitnessC h b 0 i +
          ∑ j ∈ (islandWitnessStencil i).erase i, entropyLimitedMassFlux β fStar_h i j = 0 ∧
        lowOrderMomRhs g islandWitnessStencil d_coeff islandWitnessC h b 0 0 i +
          ∑ j ∈ (islandWitnessStencil i).erase i, entropyLimitedMomFlux β fStar_hv i j = 0) ∧
      (∀ i, blFrictionVelocity g σ mLump islandWitnessStencil islandWitnessC h b i = 0 ∧
        blVelocityFix δ (h i) 0
          (blFrictionVelocity g σ mLump islandWitnessStencil islandWitnessC h b i) = 0 ∧
        blDischargeUpdate δ (h i) 0
          (blFrictionVelocity g σ mLump islandWitnessStencil islandWitnessC h b i) = 0) ∧
      (∀ i, 0 < ∑ j ∈ (islandWitnessStencil i).erase i, 2 * d_coeff i j) := by
  intro h b
  obtain ⟨⟨hb0, _, hd0⟩, ⟨hb1, _, hd1⟩, ⟨hb2, _, hd2⟩, ⟨hb3, _, hd3⟩,
    ⟨hb4, _, hd4⟩, ⟨hb5, _, hd5⟩⟩ := lakeAtRestIsland_evals
  have hH (i : Fin 6) : h i + b i =
      if i.val ≤ 1 then 0.2 else if i.val = 2 then 0.25 else 0.1 := by
    fin_cases i <;> simp only [h, b, islandWitnessNodes, hd0, hb0, hd1, hb1, hd2, hb2,
      hd3, hb3, hd4, hb4, hd5, hb5] <;> norm_num
  have hLAR : IsDiscreteLakeAtRest islandWitnessStencil h b (0 : Fin 6 → Euc[1]) 0 := by
    rw [isDiscreteLakeAtRest_iff]
    refine ⟨fun i ↦ lakeAtRestIslandDepth_nonneg _, fun _ ↦ rfl, fun _ ↦ rfl, fun i j hj ↦ ?_⟩
    rw [hH i, hH j]; fin_cases i <;> fin_cases j <;> simp [islandWitnessStencil] at hj <;>
      first | exact Or.inl ⟨by assumption, by assumption⟩ | exact Or.inr (by norm_num)
  have hsymm a c : c ∈ islandWitnessStencil a ↔ a ∈ islandWitnessStencil c := by
    fin_cases a <;> fin_cases c <;> simp [islandWitnessStencil]
  have hc_sum i : ∑ j ∈ islandWitnessStencil i, islandWitnessC i j = 0 := by
    fin_cases i <;> simp [islandWitnessStencil, islandWitnessC] <;> module
  have hne (i : Fin 6) : ((islandWitnessStencil i).erase i).Nonempty := by
    fin_cases i
    · exact ⟨1, by simp only [islandWitnessStencil]; decide⟩
    · exact ⟨0, by simp only [islandWitnessStencil]; decide⟩
    · exact ⟨1, by simp only [islandWitnessStencil]; decide⟩
    · exact ⟨2, by simp only [islandWitnessStencil]; decide⟩
    · exact ⟨3, by simp only [islandWitnessStencil]; decide⟩
    · exact ⟨4, by simp only [islandWitnessStencil]; decide⟩
  refine ⟨hLAR, by rw [hH 0, hH 5]; norm_num, ⟨hd1, hd2, hd3⟩, hc_sum,
    sweTarget_wellBalanced_of_isDiscreteLakeAtRest hLAR,
    fun i ↦ ⟨lowOrderMassRhs_eq_zero_of_isDiscreteLakeAtRest d_coeff islandWitnessC hLAR i,
      lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest g d_coeff islandWitnessC hLAR i⟩,
    entropyLimited_wellBalanced_of_lowOrderDeriv g m d_coeff mLump islandWitnessC β
      hLAR hsymm hd_nn,
    (fun i ↦
      let hbl := blVelocityFix_eq_zero_of_isDiscreteLakeAtRest hLAR hc_sum i hσ hδ (hm i)
      ⟨hbl.1, hbl.2.1, hbl.2.2.1⟩),
    fun i ↦ Finset.sum_pos (fun j hj ↦ mul_pos two_pos (hd_pos i j hj)) (hne i)⟩

end DryIslandLakeAtRest

/-! ### 2. Thacker's Oscillating Parabolic Lake (`L1395–1412`) -/

section ThackerParabolicLake

/-- Thacker oscillation frequency $\omega = \frac{\sqrt{2 g h_0}}{a}$ (`L1401`). -/
def thackerOmega (g h₀ a : ℝ) : ℝ := Real.sqrt (2 * g * h₀) / a
@[grind =] theorem thackerOmega_apply (g h₀ a : ℝ) :
    thackerOmega g h₀ a = Real.sqrt (2 * g * h₀) / a := by unfold thackerOmega; rfl

/-- Parabolic basin bottom bathymetry $b(x) = h_0 (x / a)^2$ (`L1398`). -/
def thackerBathymetry (h₀ a : ℝ) (x : Euc[1]) : ℝ := h₀ * (x.ofLp 0 / a) ^ 2
@[grind =] theorem thackerBathymetry_apply (h₀ a : ℝ) (x : Euc[1]) :
    thackerBathymetry h₀ a x = h₀ * (x.ofLp 0 / a) ^ 2 := by unfold thackerBathymetry; rfl

/-- Left shoreline trajectory $x_-(t) = -\frac{B}{\omega}\cos(\omega t) - a$ (`L1401`). -/
def thackerXMinus (g h₀ a B t : ℝ) : ℝ :=
  -(B / thackerOmega g h₀ a) * Real.cos (thackerOmega g h₀ a * t) - a
@[grind =] theorem thackerXMinus_apply (g h₀ a B t : ℝ) : thackerXMinus g h₀ a B t =
    -(B / thackerOmega g h₀ a) * Real.cos (thackerOmega g h₀ a * t) - a := by
  unfold thackerXMinus; rfl

/-- Right shoreline trajectory $x_+(t) = -\frac{B}{\omega}\cos(\omega t) + a$ (`L1401`). -/
def thackerXPlus (g h₀ a B t : ℝ) : ℝ :=
  -(B / thackerOmega g h₀ a) * Real.cos (thackerOmega g h₀ a * t) + a
@[grind =] theorem thackerXPlus_apply (g h₀ a B t : ℝ) : thackerXPlus g h₀ a B t =
    -(B / thackerOmega g h₀ a) * Real.cos (thackerOmega g h₀ a * t) + a := by
  unfold thackerXPlus; rfl

/-- Exact free surface elevation $H(x, t)$ for Thacker's oscillating lake (`L1402–1406`). -/
def thackerSurface (g h₀ a B t : ℝ) (x : Euc[1]) : ℝ :=
  if thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t then
    h₀ - B ^ 2 / (4 * g) * (1 + Real.cos (2 * thackerOmega g h₀ a * t)) -
      B * x.ofLp 0 / a * Real.sqrt (2 * h₀ / g) * Real.cos (thackerOmega g h₀ a * t)
  else thackerBathymetry h₀ a x
@[grind =] theorem thackerSurface_apply (g h₀ a B t : ℝ) (x : Euc[1]) :
    thackerSurface g h₀ a B t x =
      if thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t then
        h₀ - B ^ 2 / (4 * g) * (1 + Real.cos (2 * thackerOmega g h₀ a * t)) -
          B * x.ofLp 0 / a * Real.sqrt (2 * h₀ / g) * Real.cos (thackerOmega g h₀ a * t)
      else thackerBathymetry h₀ a x := by unfold thackerSurface; rfl

/-- Exact water depth $h(x, t) = H(x, t) - b(x)$ for Thacker's oscillating lake. -/
def thackerDepth (g h₀ a B t : ℝ) (x : Euc[1]) : ℝ :=
  thackerSurface g h₀ a B t x - thackerBathymetry h₀ a x
@[grind =] theorem thackerDepth_apply (g h₀ a B t : ℝ) (x : Euc[1]) :
    thackerDepth g h₀ a B t x =
      thackerSurface g h₀ a B t x - thackerBathymetry h₀ a x := by unfold thackerDepth; rfl

/-- Exact scalar velocity $v(x, t)$ for Thacker's oscillating lake (`L1407–1411`). -/
def thackerVelScalar (g h₀ a B t : ℝ) (x : Euc[1]) : ℝ :=
  if thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t then
    B * a * thackerOmega g h₀ a / Real.sqrt (2 * h₀ * g) * Real.sin (thackerOmega g h₀ a * t)
  else 0
@[grind =] theorem thackerVelScalar_apply (g h₀ a B t : ℝ) (x : Euc[1]) :
    thackerVelScalar g h₀ a B t x =
      if thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t then
        B * a * thackerOmega g h₀ a / Real.sqrt (2 * h₀ * g) * Real.sin (thackerOmega g h₀ a * t)
      else 0 := by unfold thackerVelScalar; rfl

/-- Exact velocity vector field $\mathbf{v}(x, t) = v(x, t)\mathbf{e}_0$ for Thacker's lake. -/
def thackerVel (g h₀ a B t : ℝ) (x : Euc[1]) : Euc[1] :=
  thackerVelScalar g h₀ a B t x • EuclideanSpace.single (0 : Fin 1) 1
@[grind =] theorem thackerVel_apply (g h₀ a B t : ℝ) (x : Euc[1]) :
    thackerVel g h₀ a B t x =
      thackerVelScalar g h₀ a B t x • EuclideanSpace.single 0 1 := by unfold thackerVel; rfl

private lemma thackerOmega_pos {g h₀ a : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a) :
    0 < thackerOmega g h₀ a := div_pos (Real.sqrt_pos.mpr (by positivity)) ha
private lemma thackerOmega_sq {g h₀ a : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    thackerOmega g h₀ a ^ 2 = 2 * g * h₀ / a ^ 2 := by
  rw [thackerOmega_apply, div_pow, Real.sq_sqrt (by positivity)]
private lemma thackerSqrt_eq {g h₀ a : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a) :
    Real.sqrt (2 * h₀ / g) = 2 * h₀ / (a * thackerOmega g h₀ a) := by
  rw [thackerOmega_apply, mul_div_cancel₀ _ ha.ne',
    eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
    show (2 * h₀ / g) * (2 * g * h₀) = (2 * h₀) ^ 2 by field_simp [hg.ne'],
    Real.sqrt_sq (by positivity)]
private lemma thackerVelCoef_eq {g h₀ a B : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a) :
    B * a * thackerOmega g h₀ a / Real.sqrt (2 * h₀ * g) = B := by
  rw [thackerOmega_apply, show 2 * h₀ * g = 2 * g * h₀ by ring]
  field_simp [ha.ne', (Real.sqrt_pos.mpr (by positivity)).ne']

/-- On `[x_-(t), x_+(t)]`, `thackerDepth` equals
$h_0\bigl(1 - ((x - x_c(t))/a)^2\bigr)$ with $x_c(t) = -(B/\omega)\cos(\omega t)$. -/
theorem thackerDepth_wet_eq {g h₀ a B t : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a) {x : Euc[1]}
    (hx : thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t) :
    thackerDepth g h₀ a B t x = h₀ * (1 - ((x.ofLp 0 - (-(B / thackerOmega g h₀ a) *
      Real.cos (thackerOmega g h₀ a * t))) / a) ^ 2) := by
  set ω := thackerOmega g h₀ a; have hω_pos : 0 < ω := thackerOmega_pos hg hh₀ ha
  have hcos2 : 1 + Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]; ring
  rw [thackerDepth_apply, thackerSurface_apply, ite_eq_left hx, thackerBathymetry_apply,
    show thackerOmega g h₀ a = ω from rfl, hcos2, thackerSqrt_eq hg hh₀ ha,
    show thackerOmega g h₀ a = ω from rfl,
    show B ^ 2 / (4 * g) = B ^ 2 / (2 * a ^ 2 * ω ^ 2 / h₀) from
      congrArg (B ^ 2 / ·) (by rw [thackerOmega_sq hg hh₀]; field_simp [hh₀.ne']; ring)]
  field_simp [ha.ne', hω_pos.ne', hh₀.ne']; ring

/-- Strict positivity of `thackerDepth` throughout the open wet interval `(x_-(t), x_+(t))`. -/
theorem thackerDepth_pos {g h₀ a B t : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a) {x : Euc[1]}
    (hx : thackerXMinus g h₀ a B t < x.ofLp 0 ∧ x.ofLp 0 < thackerXPlus g h₀ a B t) :
    0 < thackerDepth g h₀ a B t x := by
  rw [thackerDepth_wet_eq hg hh₀ ha ⟨hx.1.le, hx.2.le⟩]
  refine mul_pos hh₀ (sub_pos.mpr <| by
    rw [div_pow, div_lt_one (sq_pos_of_pos ha)]
    nlinarith [hx.1, hx.2, thackerXMinus_apply g h₀ a B t, thackerXPlus_apply g h₀ a B t])

private lemma thackerVel_wet_eq {g h₀ a B t : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (ha : 0 < a)
    {x : Euc[1]} (hx : thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t) :
    thackerVel g h₀ a B t x =
      (B * Real.sin (thackerOmega g h₀ a * t)) • EuclideanSpace.single (0 : Fin 1) 1 := by
  rw [thackerVel_apply, thackerVelScalar_apply, ite_eq_left hx, thackerVelCoef_eq hg hh₀ ha]
private lemma thackerDepth_dry_eq {g h₀ a B t : ℝ} {x : Euc[1]}
    (hx : ¬ (thackerXMinus g h₀ a B t ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B t)) :
    thackerDepth g h₀ a B t x = 0 := by
  rw [thackerDepth_apply, thackerSurface_apply, ite_eq_right hx, sub_self]
private lemma continuous_thackerXMinus (g h₀ a B : ℝ) : Continuous (thackerXMinus g h₀ a B) := by
  rw [funext (thackerXMinus_apply g h₀ a B)]; fun_prop
private lemma continuous_thackerXPlus (g h₀ a B : ℝ) : Continuous (thackerXPlus g h₀ a B) := by
  rw [funext (thackerXPlus_apply g h₀ a B)]; fun_prop
private lemma coord0_eq_innerSL :
    (fun y : Euc[1] ↦ y.ofLp 0) = innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
  funext fun y ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
private lemma diffAt_coord0 (x : Euc[1]) : DifferentiableAt ℝ (fun y : Euc[1] ↦ y.ofLp 0) x := by
  rw [coord0_eq_innerSL]; exact ContinuousLinearMap.differentiableAt _
private lemma fderiv_coord0 (x : Euc[1]) :
    fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by
  rw [coord0_eq_innerSL, ContinuousLinearMap.fderiv]; simp [innerSL_apply_apply]
private lemma gradient_eq_smul_e0 {f : Euc[1] → ℝ} {x : Euc[1]} {c : ℝ}
    (hc : fderiv ℝ f x (EuclideanSpace.single (0 : Fin 1) 1) = c) :
    gradient f x = c • EuclideanSpace.single (0 : Fin 1) 1 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw : w = w.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) := by ext k; fin_cases k; simp
  rw [hw, real_inner_smul_right, inner_gradient_left, hc, real_inner_smul_left,
    real_inner_smul_right]; simp; ring
private lemma sq_sub_div_hasFDerivAt (c a : ℝ) (x : Euc[1]) :
    HasFDerivAt (fun y : Euc[1] ↦ ((y.ofLp 0 - c) / a) ^ 2)
      ((2 * (x.ofLp 0 - c) / a ^ 2) • fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x) x := by
  have hu : HasFDerivAt (fun y : Euc[1] ↦ (y.ofLp 0 - c) / a)
      ((1 / a) • fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x) x := by
    simpa only [div_eq_mul_inv] using (((diffAt_coord0 x).hasFDerivAt.fun_sub
      (hasFDerivAt_const _ x)).mul_const a⁻¹).congr_fderiv (by ext w; simp)
  refine (hu.pow 2).congr_fderiv ?_; ext w; simp; ring
private lemma thackerBathymetry_hasFDerivAt (h₀ a : ℝ) (x : Euc[1]) :
    HasFDerivAt (thackerBathymetry h₀ a)
      ((2 * h₀ * x.ofLp 0 / a ^ 2) • fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x) x := by
  simpa only [funext (thackerBathymetry_apply h₀ a), sub_zero] using
    ((sq_sub_div_hasFDerivAt 0 a x).const_mul h₀).congr_fderiv (by ext w; simp; ring)

/-- On any open `U` and `I` inside the wet region `{(t, x) | x_-(t) < x < x_+(t)}`, Thacker's
depth and velocity satisfy `IsContinuousSWESolution`. -/
theorem thacker_wet_isContinuousSWESolution {g h₀ a B : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀)
    (ha : 0 < a) {U : Set Euc[1]} (hU : IsOpen U) {I : Set ℝ}
    (hwet : ∀ t ∈ I, ∀ x ∈ U,
      thackerXMinus g h₀ a B t < x.ofLp 0 ∧ x.ofLp 0 < thackerXPlus g h₀ a B t) :
    IsContinuousSWESolution g U I (thackerBathymetry h₀ a)
      (thackerDepth g h₀ a B) (thackerVel g h₀ a B) := by
  set ω := thackerOmega g h₀ a; let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hω_pos : 0 < ω := thackerOmega_pos hg hh₀ ha
  let W : ℝ → Euc[1] → ℝ :=
    fun τ y ↦ h₀ * (1 - ((y.ofLp 0 - (-(B / ω) * Real.cos (ω * τ))) / a) ^ 2)
  have hW_eq {τ y} (hτ : thackerXMinus g h₀ a B τ ≤ y.ofLp 0 ∧
      y.ofLp 0 ≤ thackerXPlus g h₀ a B τ) : thackerDepth g h₀ a B τ y = W τ y :=
    thackerDepth_wet_eq hg hh₀ ha hτ
  rw [isContinuousSWESolution_iff]; intro t ht x hx
  set xc : ℝ := -(B / ω) * Real.cos (ω * t); set v₀ : ℝ := B * Real.sin (ω * t)
  have hx_wet := hwet t ht x hx
  have htime_loc : ∀ᶠ τ in nhds t,
      thackerXMinus g h₀ a B τ ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B τ :=
    (((continuous_thackerXMinus g h₀ a B).continuousAt.eventually (Iio_mem_nhds hx_wet.1)).mono
      fun _ h ↦ h.le).and (((continuous_thackerXPlus g h₀ a B).continuousAt.eventually
        (Ioi_mem_nhds hx_wet.2)).mono fun _ h ↦ h.le)
  have hspace_loc : ∀ᶠ y in nhds x,
      thackerXMinus g h₀ a B t ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ thackerXPlus g h₀ a B t :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
      ⟨(hwet t ht y hy).1.le, (hwet t ht y hy).2.le⟩
  have hht_loc : (thackerDepth g h₀ a B · x) =ᶠ[nhds t] (W · x) :=
    htime_loc.mono fun _ hτ ↦ hW_eq hτ
  have hhv_time_loc : (fun τ ↦ thackerDepth g h₀ a B τ x • thackerVel g h₀ a B τ x) =ᶠ[nhds t]
      fun τ ↦ (W τ x * (B * Real.sin (ω * τ))) • e₀ := htime_loc.mono fun τ hτ ↦ by
    dsimp only; rw [hW_eq hτ, thackerVel_wet_eq hg hh₀ ha hτ, smul_smul]
  have hhv_space_loc : (fun y ↦ thackerDepth g h₀ a B t y • thackerVel g h₀ a B t y) =ᶠ[nhds x]
      fun y ↦ (W t y * v₀) • e₀ := hspace_loc.mono fun y hy ↦ by
    dsimp only; rw [hW_eq hy, thackerVel_wet_eq hg hh₀ ha hy, smul_smul]
  have hmom_space_loc : (fun y ↦ sweMomFlux g (thackerDepth g h₀ a B t y)
      (thackerDepth g h₀ a B t y • thackerVel g h₀ a B t y) e₀) =ᶠ[nhds x] fun y ↦
      (W t y * v₀ ^ 2 + g / 2 * W t y ^ 2) • e₀ := hspace_loc.mono fun y hy ↦ by
    dsimp only; rw [sweMomFlux_eq_of_eq_smul rfl e₀, thackerVel_wet_eq hg hh₀ ha hy,
      real_inner_smul_left, show ⟪e₀, e₀⟫ = 1 by simp [e₀], mul_one, smul_smul, ← add_smul,
      hW_eq hy]; dsimp only [v₀, ω]; congr 1; ring
  have hxc_deriv : HasDerivAt (fun τ ↦ -(B / ω) * Real.cos (ω * τ)) v₀ t := by
    convert (((hasDerivAt_id' t).const_mul ω).cos).const_mul (-(B / ω)) using 1
    simp only [v₀]; field_simp [hω_pos.ne']
  have hv_deriv : HasDerivAt (fun τ ↦ B * Real.sin (ω * τ)) (B * ω * Real.cos (ω * t)) t := by
    convert (((hasDerivAt_id' t).const_mul ω).sin).const_mul B using 1; ring
  have hh_deriv_val : HasDerivAt (W · x) ((2 * h₀ * (x.ofLp 0 - xc) / a ^ 2) * v₀) t := by
    have hu := (((hasDerivAt_const t (x.ofLp 0)).fun_sub hxc_deriv).div_const a).congr_deriv
      (show (0 - v₀) / a = -v₀ / a by ring)
    refine (((hasDerivAt_const t (1 : ℝ)).sub (hu.pow 2)).const_mul h₀).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    dsimp only [xc]; field_simp [ha.ne', hω_pos.ne']; ring
  have hhx_hfd : HasFDerivAt (W t)
      ((-h₀ * (2 * (x.ofLp 0 - xc) / a ^ 2)) • fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x) x :=
    (((hasFDerivAt_const (1 : ℝ) x).sub
      (sq_sub_div_hasFDerivAt xc a x)).const_mul h₀).congr_fderiv (by ext w; simp; ring)
  have hhv_t_hd := (hh_deriv_val.fun_mul hv_deriv).smul_const e₀
  have hmom_hfd :=
    ((hhx_hfd.mul_const (v₀ ^ 2)).fun_add ((hhx_hfd.pow 2).const_mul (g / 2))).smul_const e₀
  refine ⟨hh_deriv_val.differentiableAt.congr_of_eventuallyEq hht_loc,
    hhv_t_hd.differentiableAt.congr_of_eventuallyEq hhv_time_loc,
    ((hhx_hfd.differentiableAt.mul_const v₀).smul_const e₀).congr_of_eventuallyEq hhv_space_loc,
    (fun k ↦ by
      rw [Fin.eq_zero k]; exact hmom_hfd.differentiableAt.congr_of_eventuallyEq hmom_space_loc),
    (thackerBathymetry_hasFDerivAt h₀ a x).differentiableAt, ?_, ?_⟩
  · rw [hht_loc.deriv_eq, hh_deriv_val.deriv, EuclideanSpace.divergence_def, Fin.sum_univ_one,
      EuclideanSpace.coordPartialDeriv_def, hhv_space_loc.fderiv_eq,
      ((hhx_hfd.mul_const v₀).smul_const e₀).fderiv]
    simp [e₀, ContinuousLinearMap.smulRight_apply, fderiv_coord0 x]; ring
  · rw [hhv_time_loc.deriv_eq, hhv_t_hd.deriv, matFieldDiv_apply, Fin.sum_univ_one,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = e₀ from rfl, hmom_space_loc.fderiv_eq,
      hmom_hfd.fderiv, gradient_eq_smul_e0 (by rw [(thackerBathymetry_hasFDerivAt h₀ a x).fderiv,
        smul_apply, smul_eq_mul, fderiv_coord0, mul_one]), hW_eq ⟨hx_wet.1.le, hx_wet.2.le⟩]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      show fderiv ℝ (fun y : Euc[1] ↦ y.ofLp 0) x e₀ = 1 from fderiv_coord0 x,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = e₀ from rfl, smul_smul, ← add_smul,
      Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show B * ω * Real.cos (ω * t) = -(2 * g * h₀ / a ^ 2) * xc by
      rw [show xc = -(B / ω) * Real.cos (ω * t) from rfl,
        show 2 * g * h₀ / a ^ 2 = ω ^ 2 from (thackerOmega_sq hg hh₀).symm]
      field_simp [hω_pos.ne'], ← zero_smul ℝ e₀]
    congr 1; dsimp only [v₀]; ring

/-- On any open `U` and `I` inside the dry exterior `{(t, x) | x < x_-(t) ∨ x_+(t) < x}`,
Thacker's depth and velocity vanish locally and satisfy `IsContinuousSWESolution`. -/
theorem thacker_dry_isContinuousSWESolution (g h₀ a B : ℝ) {U : Set Euc[1]} (hU : IsOpen U)
    {I : Set ℝ} (hdry : ∀ t ∈ I, ∀ x ∈ U,
      x.ofLp 0 < thackerXMinus g h₀ a B t ∨ thackerXPlus g h₀ a B t < x.ofLp 0) :
    IsContinuousSWESolution g U I (thackerBathymetry h₀ a)
      (thackerDepth g h₀ a B) (thackerVel g h₀ a B) := by
  rw [isContinuousSWESolution_iff]; intro t ht x hx
  have hnot_time : ∀ᶠ τ in nhds t,
      ¬ (thackerXMinus g h₀ a B τ ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ thackerXPlus g h₀ a B τ) := by
    rcases hdry t ht x hx with hlt | hgt
    · exact ((continuous_thackerXMinus g h₀ a B).continuousAt.eventually
        (Ioi_mem_nhds hlt)).mono fun _ _ ⟨_, _⟩ ↦ by linarith
    · exact ((continuous_thackerXPlus g h₀ a B).continuousAt.eventually
        (Iio_mem_nhds hgt)).mono fun _ _ ⟨_, _⟩ ↦ by linarith
  have hnot_space : ∀ᶠ y in nhds x,
      ¬ (thackerXMinus g h₀ a B t ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ thackerXPlus g h₀ a B t) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ⟨_, _⟩ ↦ by
      rcases hdry t ht y hy with hlt | hgt <;> linarith
  have hht_loc : (thackerDepth g h₀ a B · x) =ᶠ[nhds t] fun _ ↦ 0 :=
    hnot_time.mono fun _ hτ ↦ thackerDepth_dry_eq hτ
  have hhv_t : (fun τ ↦ thackerDepth g h₀ a B τ x • thackerVel g h₀ a B τ x) =ᶠ[nhds t]
      fun _ ↦ 0 :=
    hnot_time.mono fun _ hτ ↦ by dsimp only; rw [thackerDepth_dry_eq hτ, zero_smul]
  have hhv_x : (fun y ↦ thackerDepth g h₀ a B t y • thackerVel g h₀ a B t y) =ᶠ[nhds x]
      fun _ ↦ 0 :=
    hnot_space.mono fun _ hy ↦ by dsimp only; rw [thackerDepth_dry_eq hy, zero_smul]
  have hmom_x : (fun y ↦ sweMomFlux g (thackerDepth g h₀ a B t y)
      (thackerDepth g h₀ a B t y • thackerVel g h₀ a B t y)
      (EuclideanSpace.single (0 : Fin 1) 1)) =ᶠ[nhds x] fun _ ↦ 0 :=
    hnot_space.mono fun _ hy ↦ by
      dsimp only; rw [thackerDepth_dry_eq hy, zero_smul, sweMomFlux_zero_state]; rfl
  refine ⟨(differentiableAt_const _).congr_of_eventuallyEq hht_loc,
    (differentiableAt_const _).congr_of_eventuallyEq hhv_t,
    (differentiableAt_const _).congr_of_eventuallyEq hhv_x,
    fun k ↦ by fin_cases k; exact (differentiableAt_const _).congr_of_eventuallyEq hmom_x,
    (thackerBathymetry_hasFDerivAt h₀ a x).differentiableAt, ?_, ?_⟩
  · rw [hht_loc.deriv_eq, deriv_const', zero_add, EuclideanSpace.divergence_def, Fin.sum_univ_one,
      EuclideanSpace.coordPartialDeriv_def, hhv_x.fderiv_eq, fderiv_const_apply]; rfl
  · rw [hhv_t.deriv_eq, deriv_const', zero_add, matFieldDiv_apply, Fin.sum_univ_one,
      hht_loc.eq_of_nhds, mul_zero, zero_smul, add_zero, hmom_x.fderiv_eq, fderiv_const_apply]
    rfl

/-- Concrete Section 5.3.1 Thacker oscillating lake (`g = 9.81`, `h₀ = 10`, `a = 3000`,
`B = 5`). -/
theorem thacker_paper_params_witness :
    (∀ t : ℝ, thackerXMinus 9.81 10 3000 5 t ∈ Set.Ioo (-5000) 5000 ∧
      thackerXPlus 9.81 10 3000 5 t ∈ Set.Ioo (-5000) 5000) ∧
    IsContinuousSWESolution 9.81 {x : Euc[1] | x.ofLp 0 ∈ Set.Ioo (-100) 100}
      (Set.Ioo (-1 : ℝ) 1) (thackerBathymetry 10 3000)
      (thackerDepth 9.81 10 3000 5) (thackerVel 9.81 10 3000 5) := by
  have hω : 14 / 3000 < thackerOmega 9.81 10 3000 := by
    rw [thackerOmega_apply]
    exact div_lt_div_of_pos_right (Real.lt_sqrt_of_sq_lt (by norm_num)) (by norm_num)
  have hshift t :
      |-(5 / thackerOmega 9.81 10 3000) * Real.cos (thackerOmega 9.81 10 3000 * t)| < 1500 := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) (by linarith))]
    refine (mul_le_of_le_one_right (div_pos (by norm_num) (by linarith)).le
      (Real.abs_cos_le_one _)).trans_lt ?_
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 5) (by norm_num) hω]
  refine ⟨fun t ↦ ?_, thacker_wet_isContinuousSWESolution (by norm_num) (by norm_num)
    (by norm_num) (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)) fun t _ x hx ↦ ?_⟩ <;>
  · obtain ⟨_, _⟩ := abs_lt.mp (hshift t); rw [thackerXMinus_apply, thackerXPlus_apply]
    first | exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          | (obtain ⟨_, _⟩ := Set.mem_Ioo.mp hx; exact ⟨by linarith, by linarith⟩)

end ThackerParabolicLake

/-! ### 3. Concrete Smooth Moving-Water 1D Witness -/

section MovingWaterWitness

/-- Concrete smooth moving-water 1D steady-state witness on `Ω = {x | x₀ ∈ (0, 25)}` at
`g = 9.81` with `h₀(x) = 2 - 0.1 sin(x)`, `v₀(x) = 4.42 / h₀(x)`, and Bernoulli bathymetry. -/
theorem movingWater1D_concrete_witness (T_int : Set ℝ) :
    let Ω : Set (Euc[1]) := {x | x.ofLp 0 ∈ Set.Ioo 0 25}
    let h₀ : Euc[1] → ℝ := fun x ↦ 2 - 0.1 * Real.sin (x.ofLp 0)
    let v₀ : Euc[1] → ℝ := fun x ↦ 4.42 / h₀ x
    let b : Euc[1] → ℝ := fun x ↦
      (4.42 ^ 2 / 2 * (1 / 4 - 1 / h₀ x ^ 2)) / 9.81 + (2 - h₀ x)
    (∀ x, 1.9 ≤ h₀ x) ∧
      b (EuclideanSpace.single 0 0) ≠ b (EuclideanSpace.single 0 (Real.pi / 2)) ∧
      IsContinuousSWESolution 9.81 Ω T_int b (fun _ x ↦ h₀ x)
        (fun _ x ↦ v₀ x • EuclideanSpace.single (0 : Fin 1) 1) := by
  intro Ω h₀ v₀ b
  have hh_ge x : 1.9 ≤ h₀ x := by dsimp only [h₀]; linarith [Real.sin_le_one (x.ofLp 0)]
  have hh_ne x : h₀ x ≠ 0 := by linarith [hh_ge x]
  have hh_diff : Differentiable ℝ h₀ :=
    (differentiable_const 2).sub ((Differentiable.sin fun x ↦ diffAt_coord0 x).const_mul 0.1)
  have hb_diff : Differentiable ℝ b := by
    simpa only [b, div_eq_mul_inv, one_mul] using
      ((((differentiable_const (1 / 4 : ℝ)).fun_sub ((hh_diff.fun_pow 2).fun_inv fun x ↦
        pow_ne_zero 2 (hh_ne x))).const_mul _).mul_const _).fun_add
        ((differentiable_const (2 : ℝ)).fun_sub hh_diff)
  refine ⟨hh_ge, ?_, movingWater1D_steady_pde (C₁ := 4.42) (C₂ := 4.42 ^ 2 / 8 + 9.81 * 2)
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)) hh_diff.differentiableOn
    (show Differentiable ℝ v₀ by
      simpa only [v₀, div_eq_mul_inv] using
        (hh_diff.fun_inv hh_ne).const_mul (4.42 : ℝ)).differentiableOn
    hb_diff.differentiableOn (fun x _ ↦ by dsimp only [v₀]; field_simp [hh_ne x])
    (fun x _ ↦ by dsimp only [v₀, b]; field_simp [hh_ne x]; ring)⟩
  simp only [b, h₀, single0_apply, Real.sin_zero, Real.sin_pi_div_two]; norm_num

end MovingWaterWitness

/-! ### 4. Joint `IsConformingMesh` + `IsTriangulationSimplicialComplex` Witness on `(0, 1)²` -/

section SimplicialWitness

/-- For every `N ≥ 1`, `uniformTriMesh N hN` on `unitSquareOpen` satisfies
`IsTriangulationSimplicialComplex`. -/
theorem isTriangulationSimplicialComplex_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    FiniteElement.IsTriangulationSimplicialComplex
      FiniteElement.TaylorHood.unitSquareOpen (FiniteElement.TaylorHood.uniformTriMesh N hN) := by
  refine FiniteElement.isTriangulationSimplicialComplex_of_inter_subset
    (FiniteElement.isConformingMesh_uniformTriMesh N hN) fun T₁ h₁ T₂ h₂ x ⟨hx₁, hx₂⟩ ↦ ?_
  by_cases hne : T₁ = T₂
  · subst hne; rw [Set.inter_self, T₁.convexHull_eq_closedInterior]; exact hx₁
  · rcases (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).2.2 T₁ h₁
        T₂ h₂ hne with hemp | ⟨i, j, hp, hset⟩ | ⟨i₁, i₂, j₁, j₂, _, _, hp₁, hp₂, hset⟩
    · exact ((hemp ▸ ⟨hx₁, hx₂⟩ : x ∈ (∅ : Set _))).elim
    · rw [Set.mem_singleton_iff.mp (hset ▸ ⟨hx₁, hx₂⟩ : x ∈ ({T₁.points i} : Set Euc[2]))]
      exact subset_convexHull ℝ _ ⟨Set.mem_range_self i, j, hp.symm⟩
    · exact (convex_convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points)).segment_subset
        (subset_convexHull ℝ _ ⟨Set.mem_range_self i₁, j₁, hp₁.symm⟩)
        (subset_convexHull ℝ _ ⟨Set.mem_range_self i₂, j₂, hp₂.symm⟩)
        (hset ▸ ⟨hx₁, hx₂⟩ : x ∈ segment ℝ (T₁.points i₁) (T₁.points i₂))

/-- Joint satisfaction of `IsConformingMesh`, `IsTriangulationSimplicialComplex`, positive
Courant-hat `L²` norm, and the global semi-discrete entropy inequality
(`p1Nodal_entropyLimiterCoeff_global_semidiscrete_entropy_ineq`) on `(unitSquareOpen,
uniformTriMesh 2)` at `g = 9.81` with nonzero state `(h ≡ 1, v ≡ e₀)`. -/
theorem unitSquare_p1Nodal_entropyLimiter_witness :
    let Ω := FiniteElement.TaylorHood.unitSquareOpen
    let mesh := FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num)
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let htri := isTriangulationSimplicialComplex_uniformTriMesh 2 (by norm_num)
    let h : ℝ → Euc[2] → ℝ := fun _ _ ↦ 1
    let v : ℝ → Euc[2] → Euc[2] := fun _ _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    let b : Euc[2] → ℝ := fun _ ↦ 0
    0 < ‖FiniteElement.courantHatVec2Zero 1 le_rfl‖ ∧
      deriv (fun τ ↦ ∫ x in Ω, ∑ P ∈ FiniteElement.meshVertices mesh,
          sweEntropy 9.81 (h τ P) (h τ P • v τ P) (b P) *
            FiniteElement.p1NodalHat hmesh htri P x) 0 +
        ∫ x in frontier Ω, ⟪∑ P ∈ FiniteElement.meshVertices mesh,
            FiniteElement.p1NodalHat hmesh htri P x •
              sweEntropyFlux 9.81 (h 0 P) (v 0 P) (b P),
          boundaryOutwardNormal Ω mesh x⟫ ∂μHE[2 - 1] ≤ 0 := by
  classical
  intro Ω mesh hmesh htri h v b
  let c : Euc[2] → Euc[2] → Euc[2] := fun P R ↦ ∫ x in Ω,
    FiniteElement.p1NodalHat hmesh htri P x • (FiniteElement.p1NodalHat hmesh htri R).grad x
  obtain ⟨d_coeff, hd_symm, _, _, htad_low⟩ :=
    exists_rusanov_tadmor_coeff (by norm_num : (0 : ℝ) ≤ 9.81) c (h := h 0) b
      (hv := fun k ↦ h 0 k • v 0 k) (v := v 0) (fun _ ↦ zero_le_one) (fun _ ↦ rfl)
  refine ⟨FiniteElement.norm_courantHatVec2Zero_pos 1 le_rfl,
    p1Nodal_entropyLimiterCoeff_global_semidiscrete_entropy_ineq hmesh htri 9.81
      (p1NodalStencil mesh) (fun P _ ↦ p1NodalStencil_subset mesh P)
      (fun P hP R hR ↦ p1NodalStencil_symm mesh hP hR)
      (fun P _ R hR hnot ↦ p1Nodal_c_eq_zero_of_notMem_p1NodalStencil hmesh htri hR hnot)
      d_coeff (fun P _ R _ ↦ hd_symm P R) h v b 0 0 0 (fun _ _ _ _ ↦ by simp)
      (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ by simp [h, v, b, lowOrderMassRhs_apply, entropyLimitedMassFlux_apply])
      (fun _ _ ↦ by simp [h, v, b, lowOrderMomRhs_apply, entropyLimitedMomFlux_apply])
      (fun P _ R _ ↦ htad_low P R) (fun _ _ _ _ ↦ bathymetryLimiter_eq_one_of_eq _ _ _ _ _ rfl)
      (fun _ _ _ _ ↦ Or.inr ⟨rfl, rfl⟩)⟩

end SimplicialWitness

end Papers.arxiv_2207_07261

end
