module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v1), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_07029.ThreePopulationModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Population Centroid Approximation, Fréchet Linearisation, and `FP₁` Instability

This module formalizes Section 5.3 of `arXiv:2212.07029v1` and Section 1.3 of its
supplementary material under standard Lean axioms: the repaired three-cluster centroid reduction
(`Proposition 5.1`), the exact first-order Fréchet Taylor linearisation around a three-cluster
state, concrete counterexamples to the printed signs/stress factors in Proposition 5.1 and block
`(1,3)` of Supplement Section 1.3, the 5D reduced system with perpetual instability of the
Blue-victory fixed point `FP₁`, and its concrete Section 5 benchmark witness.

## Main declarations

* **Repaired Proposition 5.1, three-cluster Fréchet linearisation, and Erratum #4**:
  `threeClusterPhase`, `threePopMeanFreq₁`, `threePopMeanFreq₂`, `threePopMeanFreq₃`,
  `threePopFreqDiff₁`, `threePopFreqDiff₂`, `threePopPhaseCentroid₁`, `threePopPhaseCentroid₂`,
  `threePopPhaseCentroid₃`, `threePopCentroidDiff₁`, `threePopCentroidDiff₂`,
  `threePopCentroidDiff₃`, `threePopCentroidDiff₃_eq_sub`, `threeEffCoupling`,
  `threeClusterCentroidDiff₁RHS`, `threeClusterCentroidDiff₂RHS`, `threeClusterOmega`,
  `threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega`, `hasDerivAt_threeCluster_centroidDiff`,
  `threeClusterLinMatrix`, `hasFDerivAt_threePopPhaseRHS_threeCluster`,
  `printedPropThreeClusterDiff₁RHS`, `printedPropThreeClusterDiff₂RHS`,
  `printed_prop_threecluster_discrepancy`, `printedThreeClusterLinMatrix`, and
  `printed_threeClusterLinMatrix_block13_discrepancy`.
* **5D reduced system, `FP₁` perpetual instability, and Section 5 benchmark witness**:
  `threePopReducedVecField`, `threePopFP₁`, `threePopReducedVecField_fp₁_eq_zero`,
  `threePopFP₁Jacobian`, `threePopFP₁Jacobian_two_two_eq`,
  `hasFDerivAt_threePopReducedVecField_fp₁`, `aeval_r2_charpoly_threePopFP₁Jacobian`,
  `aeval_neg_x1_charpoly_threePopFP₁Jacobian`, `not_isHurwitzStable_threePopFP₁Jacobian`,
  `functionalExtinctionThreshold`, and `section5_benchmark_fp₁_witness`.

## Source correspondence

* `main.tex` (arXiv:2212.07029v1):
  * Section 5.3, Proposition 5.1 (`\label{theorem:threecluster}`), `\eqref{eq:fullmodelapprox}`,
    lines 370–412: `threeClusterCentroidDiff₁RHS`, `threeClusterCentroidDiff₂RHS`,
    `hasDerivAt_threeCluster_centroidDiff`, `threePopReducedVecField`, `threePopFP₁`,
    `threePopFP₁Jacobian`, `hasFDerivAt_threePopReducedVecField_fp₁`,
    `not_isHurwitzStable_threePopFP₁Jacobian`, `functionalExtinctionThreshold`,
    `section5_benchmark_fp₁_witness`.
* `supplement.tex` (arXiv:2212.07029v1):
  * Section 1.3 (lines 166–250): `threeClusterOmega`, `threeClusterLinMatrix`,
    `hasFDerivAt_threePopPhaseRHS_threeCluster`, `printed_prop_threecluster_discrepancy`,
    `printed_threeClusterLinMatrix_block13_discrepancy`.

## Formalization notes

* In `arXiv:2212.07029v1`, `main.tex` Section 5.3, Proposition 5.1 (lines 377–380, repeated in
  `supplement.tex` Section 1.3, lines 175–178), the printed centroid-difference equations contain
  sign and stress-factor discrepancies relative to the derivation in `supplement.tex` lines 246–249
  and `main.tex` `\eqref{eq:fullmodelapprox}` (lines 397–400): `dΔ₁/dt` prints
  `- (ξ₁₃ d_T^{(13)} / N₁) sin Δ₂` inside the `H₁` term and `- H₁ (... + ...)` instead of
  `- H₂ (... - ...)` on the second line, while `dΔ₂/dt` prints `- H₂ (... - ...)` instead of
  `- H₁ (... + ...)`. Moreover, in `supplement.tex` Section 1.3, line 222, the `(1,3)` block of
  `ℒ` prints `-ξ₁₃ H₁ cos(Δ₁) A^{(13)}` instead of `-ξ₁₃ H₁ cos(Δ₂) A^{(13)}`. Both discrepancies
  are witnessed unconditionally on the concrete `Fin 21` three-population network in
  `printed_prop_threecluster_discrepancy` and `printed_threeClusterLinMatrix_block13_discrepancy`,
  while `hasDerivAt_threeCluster_centroidDiff` and `hasFDerivAt_threePopPhaseRHS_threeCluster`
  establish the exact repaired formulas.
-/

public section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2212_07029

/-! ### 1. Repaired Proposition 5.1, Three-Cluster Fréchet Linearisation, and Erratum #4 -/

/-- Exact three-cluster phase configuration equal to `θbar₁` on `V₁`, `θbar₂` on `V₂`, and `θbar₃`
on `V₃`. -/
def threeClusterPhase {V₁ V₂ V₃ : Type*} (θbar₁ θbar₂ θbar₃ : ℝ) : V₁ ⊕ V₂ ⊕ V₃ → ℝ :=
  fun k ↦ match k with
  | Sum.inl _ => θbar₁
  | Sum.inr (Sum.inl _) => θbar₂
  | Sum.inr (Sum.inr _) => θbar₃

@[simp, grind =]
theorem threeClusterPhase_inl {V₁ V₂ V₃ : Type*} (θbar₁ θbar₂ θbar₃ : ℝ) (i : V₁) :
    threeClusterPhase (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) θbar₁ θbar₂ θbar₃ (Sum.inl i) =
      θbar₁ := by rfl

@[simp, grind =]
theorem threeClusterPhase_inr_inl {V₁ V₂ V₃ : Type*} (θbar₁ θbar₂ θbar₃ : ℝ) (j : V₂) :
    threeClusterPhase (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) θbar₁ θbar₂ θbar₃
      (Sum.inr (Sum.inl j)) = θbar₂ := by rfl

@[simp, grind =]
theorem threeClusterPhase_inr_inr {V₁ V₂ V₃ : Type*} (θbar₁ θbar₂ θbar₃ : ℝ) (k : V₃) :
    threeClusterPhase (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) θbar₁ θbar₂ θbar₃
      (Sum.inr (Sum.inr k)) = θbar₃ := by rfl

/-- Mean intrinsic frequency $\overline{\omega}_1$ of Blue (`V₁`). -/
noncomputable def threePopMeanFreq₁ {V₁ V₂ V₃ : Type*} [Fintype V₁] (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₁ (fun i ↦ ω (Sum.inl i))

/-- Mean intrinsic frequency $\overline{\omega}_2$ of Red (`V₂`). -/
noncomputable def threePopMeanFreq₂ {V₁ V₂ V₃ : Type*} [Fintype V₂] (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₂ (fun j ↦ ω (Sum.inr (Sum.inl j)))

/-- Mean intrinsic frequency $\overline{\omega}_3$ of Green (`V₃`). -/
noncomputable def threePopMeanFreq₃ {V₁ V₂ V₃ : Type*} [Fintype V₃] (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₃ (fun k ↦ ω (Sum.inr (Sum.inr k)))

/-- Mean frequency difference $\mu = \overline{\omega}_1 - \overline{\omega}_2$. -/
noncomputable def threePopFreqDiff₁ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂]
    (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  threePopMeanFreq₁ ω - threePopMeanFreq₂ ω

/-- Mean frequency difference $\nu = \overline{\omega}_1 - \overline{\omega}_3$. -/
noncomputable def threePopFreqDiff₂ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₃]
    (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  threePopMeanFreq₁ ω - threePopMeanFreq₃ ω

/-- Phase centroid $\overline{\theta}_1$ of Blue (`V₁`). -/
noncomputable def threePopPhaseCentroid₁ {V₁ V₂ V₃ : Type*} [Fintype V₁]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₁ (fun i ↦ θ (Sum.inl i))

/-- Phase centroid $\overline{\theta}_2$ of Red (`V₂`). -/
noncomputable def threePopPhaseCentroid₂ {V₁ V₂ V₃ : Type*} [Fintype V₂]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₂ (fun j ↦ θ (Sum.inr (Sum.inl j)))

/-- Phase centroid $\overline{\theta}_3$ of Green (`V₃`). -/
noncomputable def threePopPhaseCentroid₃ {V₁ V₂ V₃ : Type*} [Fintype V₃]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  avgOver V₃ (fun k ↦ θ (Sum.inr (Sum.inr k)))

/-- Phase-centroid difference $\Delta_1 = \overline{\theta}_1 - \overline{\theta}_2$. -/
noncomputable def threePopCentroidDiff₁ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  threePopPhaseCentroid₁ θ - threePopPhaseCentroid₂ θ

/-- Phase-centroid difference $\Delta_2 = \overline{\theta}_1 - \overline{\theta}_3$. -/
noncomputable def threePopCentroidDiff₂ {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₃]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  threePopPhaseCentroid₁ θ - threePopPhaseCentroid₃ θ

/-- Phase-centroid difference $\Delta_3 = \overline{\theta}_2 - \overline{\theta}_3$. -/
noncomputable def threePopCentroidDiff₃ {V₁ V₂ V₃ : Type*} [Fintype V₂] [Fintype V₃]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : ℝ :=
  threePopPhaseCentroid₂ θ - threePopPhaseCentroid₃ θ

/-- Algebraic identity $\Delta_3 = \Delta_2 - \Delta_1$. -/
theorem threePopCentroidDiff₃_eq_sub {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) :
    threePopCentroidDiff₃ θ = threePopCentroidDiff₂ θ - threePopCentroidDiff₁ θ := by
  simp only [threePopCentroidDiff₁, threePopCentroidDiff₂, threePopCentroidDiff₃]
  ring

/-- Effective inter-population coupling $\gamma_{ab} = \xi_{ab} d_T^{(ab)} / N_a$. -/
noncomputable def threeEffCoupling {V A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph V) (eA : A → V) (eB : B → V) (ξ : ℝ) : ℝ :=
  ξ * threeTotalCrossDeg G eA eB / (Fintype.card A : ℝ)

/-- Repaired first centroid-difference right-hand side $\dot{\Delta}_1$ from
`\eqref{eq:fullmodelapprox}` (`main.tex` lines 397–398, `supplement.tex` lines 246–247). -/
noncomputable def threeClusterCentroidDiff₁RHS
    (μ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ P₁ P₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  μ - (1 - P₂) * (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) -
    (1 - P₁) * (γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁))

/-- Repaired second centroid-difference right-hand side $\dot{\Delta}_2$ from
`\eqref{eq:fullmodelapprox}` (`main.tex` lines 399–400, `supplement.tex` lines 248–249). -/
noncomputable def threeClusterCentroidDiff₂RHS
    (ν φ γ₁₂ γ₁₃ γ₃₁ γ₃₂ P₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  ν - (1 - P₂) * (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) -
    γ₃₁ * Real.sin Δ₂ - γ₃₂ * Real.sin (Δ₂ - Δ₁)

/-- Zeroth-order three-cluster drift vector $\mathbf{\Omega}$ from `supplement.tex` lines 211–215.
-/
noncomputable def threeClusterOmega {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃)) (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ)
    (ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ) (P : Fin 3 → ℝ) (Δ₁ Δ₂ : ℝ) :
    V₁ ⊕ V₂ ⊕ V₃ → ℝ :=
  fun k ↦ match k with
  | Sum.inl i =>
      ω (Sum.inl i) + (1 - P 1) *
        (ξ₁₂ * Real.sin (φ - Δ₁) * threeCrossDeg G threeEmb₁ threeEmb₂ i -
          ξ₁₃ * Real.sin Δ₂ * threeCrossDeg G threeEmb₁ threeEmb₃ i)
  | Sum.inr (Sum.inl j) =>
      ω (Sum.inr (Sum.inl j)) + (1 - P 0) *
        (ξ₂₁ * Real.sin (ψ + Δ₁) * threeCrossDeg G threeEmb₂ threeEmb₁ j -
          ξ₂₃ * Real.sin (Δ₂ - Δ₁) * threeCrossDeg G threeEmb₂ threeEmb₃ j)
  | Sum.inr (Sum.inr m) =>
      ω (Sum.inr (Sum.inr m)) +
        ξ₃₁ * Real.sin Δ₂ * threeCrossDeg G threeEmb₃ threeEmb₁ m +
        ξ₃₂ * Real.sin (Δ₂ - Δ₁) * threeCrossDeg G threeEmb₃ threeEmb₂ m

/-- Evaluating `threePopPhaseRHS` at `threeClusterPhase θbar₁ θbar₂ θbar₃` yields
`threeClusterOmega` at `Δ₁ = θbar₁ - θbar₂`, `Δ₂ = θbar₁ - θbar₃`. -/
theorem threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃))
    (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ) (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (P : Fin 3 → ℝ)
    (θbar₁ θbar₂ θbar₃ : ℝ) (k : V₁ ⊕ V₂ ⊕ V₃) :
    threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω P
        (threeClusterPhase θbar₁ θbar₂ θbar₃) k =
      threeClusterOmega G ω ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ P
        (θbar₁ - θbar₂) (θbar₁ - θbar₃) k := by
  rw [threePopPhaseRHS_def, generalKuramotoRHS_def]
  rcases k with i | j | m
  · simp only [threePopStress_inl, threeClusterOmega, Fintype.sum_sum_type,
      threePopWeightMatrix_def, threePopFrustrationMatrix_def, fromThreeBlocks_apply₁₁,
      fromThreeBlocks_apply₁₂, fromThreeBlocks_apply₁₃, Matrix.smul_apply, Matrix.zero_apply,
      onesBlock_apply, smul_eq_mul, mul_one, threeClusterPhase_inl, threeClusterPhase_inr_inl,
      threeClusterPhase_inr_inr, sub_self, add_zero, Real.sin_zero, mul_zero,
      Finset.sum_const_zero, zero_add, threeCrossDeg_def]
    have h12 : θbar₂ - θbar₁ + φ = φ - (θbar₁ - θbar₂) := by ring
    have h13 : Real.sin (θbar₃ - θbar₁) = -Real.sin (θbar₁ - θbar₃) := by
      rw [← neg_sub θbar₁ θbar₃, Real.sin_neg]
    simp_rw [h12, h13, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp only [threePopStress_inr_inl, threeClusterOmega, Fintype.sum_sum_type,
      threePopWeightMatrix_def, threePopFrustrationMatrix_def, fromThreeBlocks_apply₂₁,
      fromThreeBlocks_apply₂₂, fromThreeBlocks_apply₂₃, Matrix.smul_apply, Matrix.zero_apply,
      onesBlock_apply, smul_eq_mul, mul_one, threeClusterPhase_inl, threeClusterPhase_inr_inl,
      threeClusterPhase_inr_inr, sub_self, add_zero, Real.sin_zero, mul_zero,
      Finset.sum_const_zero, zero_add, threeCrossDeg_def]
    have h21 : θbar₁ - θbar₂ + ψ = ψ + (θbar₁ - θbar₂) := by ring
    have h23 : Real.sin (θbar₃ - θbar₂) = -Real.sin ((θbar₁ - θbar₃) - (θbar₁ - θbar₂)) := by
      rw [show θbar₃ - θbar₂ = -((θbar₁ - θbar₃) - (θbar₁ - θbar₂)) by ring, Real.sin_neg]
    simp_rw [h21, h23, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · simp only [threePopStress_inr_inr, threeClusterOmega, Fintype.sum_sum_type,
      threePopWeightMatrix_def, threePopFrustrationMatrix_def, fromThreeBlocks_apply₃₁,
      fromThreeBlocks_apply₃₂, fromThreeBlocks_apply₃₃, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, threeClusterPhase_inl, threeClusterPhase_inr_inl, threeClusterPhase_inr_inr,
      sub_self, add_zero, Real.sin_zero, mul_zero, Finset.sum_const_zero, one_mul,
      threeCrossDeg_def]
    have h32 : θbar₂ - θbar₃ = (θbar₁ - θbar₃) - (θbar₁ - θbar₂) := by ring
    simp_rw [h32, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

private lemma avgOver_threeCrossDeg {V A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph V) (eA : A → V) (eB : B → V) :
    avgOver A (threeCrossDeg G eA eB) = threeTotalCrossDeg G eA eB / (Fintype.card A : ℝ) := by
  rw [avgOver_def, threeTotalCrossDeg_def, div_eq_mul_inv, mul_comm]

/-- **Repaired Proposition 5.1**: along any differentiable phase trajectory `θ` satisfying
`threePopPhaseRHS` at time `t` and passing through the internally synchronised state
`θ t = threeClusterPhase θbar₁ θbar₂ θbar₃`, the centroid differences `Δ₁ = θ̄₁ - θ̄₂` and
`Δ₂ = θ̄₁ - θ̄₃` have exact derivatives matching `\eqref{eq:fullmodelapprox}` (`main.tex`
lines 397–400, `supplement.tex` lines 246–249). -/
theorem hasDerivAt_threeCluster_centroidDiff {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃)) (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ)
    (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (P : ℝ → Fin 3 → ℝ) (θ : ℝ → V₁ ⊕ V₂ ⊕ V₃ → ℝ)
    (θbar₁ θbar₂ θbar₃ t : ℝ)
    (hderiv : ∀ k : V₁ ⊕ V₂ ⊕ V₃,
      HasDerivAt (fun s ↦ θ s k)
        (threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω (P t) (θ t) k) t)
    (hsync : θ t = threeClusterPhase θbar₁ θbar₂ θbar₃) :
    let Δ₁ := θbar₁ - θbar₂
    let Δ₂ := θbar₁ - θbar₃
    let γ₁₂ := threeEffCoupling G threeEmb₁ threeEmb₂ ξ₁₂
    let γ₁₃ := threeEffCoupling G threeEmb₁ threeEmb₃ ξ₁₃
    let γ₂₁ := threeEffCoupling G threeEmb₂ threeEmb₁ ξ₂₁
    let γ₂₃ := threeEffCoupling G threeEmb₂ threeEmb₃ ξ₂₃
    let γ₃₁ := threeEffCoupling G threeEmb₃ threeEmb₁ ξ₃₁
    let γ₃₂ := threeEffCoupling G threeEmb₃ threeEmb₂ ξ₃₂
    threePopCentroidDiff₁ (θ t) = Δ₁ ∧
      threePopCentroidDiff₂ (θ t) = Δ₂ ∧
      HasDerivAt (fun s ↦ threePopCentroidDiff₁ (θ s))
        (threeClusterCentroidDiff₁RHS (threePopFreqDiff₁ ω) φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃
          (P t 0) (P t 1) Δ₁ Δ₂) t ∧
      HasDerivAt (fun s ↦ threePopCentroidDiff₂ (θ s))
        (threeClusterCentroidDiff₂RHS (threePopFreqDiff₂ ω) φ γ₁₂ γ₁₃ γ₃₁ γ₃₂
          (P t 1) Δ₁ Δ₂) t := by
  intro Δ₁ Δ₂ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂
  have hθ₁ : HasDerivAt (fun s ↦ threePopPhaseCentroid₁ (θ s))
      (threePopMeanFreq₁ ω - (1 - P t 1) * (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂)) t := by
    have hd : HasDerivAt (fun s ↦ avgOver V₁ (fun i ↦ θ s (Sum.inl i)))
        (avgOver V₁ (fun i ↦ threeClusterOmega G ω ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ (P t) Δ₁ Δ₂
          (Sum.inl i))) t := by
      simp only [avgOver_def]
      refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (Fintype.card V₁ : ℝ)⁻¹
      have hi := hderiv (Sum.inl i)
      rwa [hsync, threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega] at hi
    refine hd.congr_deriv ?_
    have hsin : Real.sin (φ - Δ₁) = -Real.sin (Δ₁ - φ) := by
      rw [← neg_sub Δ₁ φ, Real.sin_neg]
    simp only [threeClusterOmega, avgOver_add, avgOver_smul, avgOver_sub, threePopMeanFreq₁, hsin,
      avgOver_threeCrossDeg]
    dsimp only [γ₁₂, γ₁₃, threeEffCoupling]
    ring
  have hθ₂ : HasDerivAt (fun s ↦ threePopPhaseCentroid₂ (θ s))
      (threePopMeanFreq₂ ω +
        (1 - P t 0) * (γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁))) t := by
    have hd : HasDerivAt (fun s ↦ avgOver V₂ (fun j ↦ θ s (Sum.inr (Sum.inl j))))
        (avgOver V₂ (fun j ↦ threeClusterOmega G ω ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ (P t) Δ₁ Δ₂
          (Sum.inr (Sum.inl j)))) t := by
      simp only [avgOver_def]
      refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (Fintype.card V₂ : ℝ)⁻¹
      have hj := hderiv (Sum.inr (Sum.inl j))
      rwa [hsync, threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega] at hj
    refine hd.congr_deriv ?_
    simp only [threeClusterOmega, avgOver_add, avgOver_smul, avgOver_sub, threePopMeanFreq₂,
      avgOver_threeCrossDeg, add_comm ψ Δ₁]
    dsimp only [γ₂₁, γ₂₃, threeEffCoupling]
    ring
  have hθ₃ : HasDerivAt (fun s ↦ threePopPhaseCentroid₃ (θ s))
      (threePopMeanFreq₃ ω + γ₃₁ * Real.sin Δ₂ + γ₃₂ * Real.sin (Δ₂ - Δ₁)) t := by
    have hd : HasDerivAt (fun s ↦ avgOver V₃ (fun m ↦ θ s (Sum.inr (Sum.inr m))))
        (avgOver V₃ (fun m ↦ threeClusterOmega G ω ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ (P t) Δ₁ Δ₂
          (Sum.inr (Sum.inr m)))) t := by
      simp only [avgOver_def]
      refine (HasDerivAt.fun_sum fun m _ ↦ ?_).const_mul (Fintype.card V₃ : ℝ)⁻¹
      have hm := hderiv (Sum.inr (Sum.inr m))
      rwa [hsync, threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega] at hm
    refine hd.congr_deriv ?_
    simp only [threeClusterOmega, avgOver_add, avgOver_smul, threePopMeanFreq₃,
      avgOver_threeCrossDeg]
    dsimp only [γ₃₁, γ₃₂, threeEffCoupling]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hsync, threePopCentroidDiff₁, threePopPhaseCentroid₁, threePopPhaseCentroid₂, Δ₁]
  · simp [hsync, threePopCentroidDiff₂, threePopPhaseCentroid₁, threePopPhaseCentroid₃, Δ₂]
  · refine (hθ₁.fun_sub hθ₂).congr_deriv ?_
    simp only [threeClusterCentroidDiff₁RHS, threePopFreqDiff₁]
    ring
  · refine (hθ₁.fun_sub hθ₃).congr_deriv ?_
    simp only [threeClusterCentroidDiff₂RHS, threePopFreqDiff₂]
    ring

/-- Exact $3 \times 3$ block linearisation matrix $\mathcal{L}$ of `threePopPhaseRHS` around a
three-cluster phase state (`supplement.tex` lines 221–233, with block `(1,3)` repaired from
`cos Δ₁` to `cos Δ₂`). -/
noncomputable def threeClusterLinMatrix {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃)) (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ)
    (P : Fin 3 → ℝ) (Δ₁ Δ₂ : ℝ) :
    Matrix (V₁ ⊕ V₂ ⊕ V₃) (V₁ ⊕ V₂ ⊕ V₃) ℝ :=
  let H₁ := 1 - P 1
  let H₂ := 1 - P 0
  let Δ₃ := Δ₂ - Δ₁
  let D₁₂ := threeDegMatrix G threeEmb₁ threeEmb₂
  let D₁₃ := threeDegMatrix G threeEmb₁ threeEmb₃
  let D₂₁ := threeDegMatrix G threeEmb₂ threeEmb₁
  let D₂₃ := threeDegMatrix G threeEmb₂ threeEmb₃
  let D₃₁ := threeDegMatrix G threeEmb₃ threeEmb₁
  let D₃₂ := threeDegMatrix G threeEmb₃ threeEmb₂
  fromThreeBlocks
    ((σ₁ * H₁) • threeIntraLaplacian G threeEmb₁ +
      (ξ₁₂ * H₁ * Real.cos (φ - Δ₁)) • D₁₂ + (ξ₁₃ * H₁ * Real.cos Δ₂) • D₁₃)
    (-(ξ₁₂ * H₁ * Real.cos (φ - Δ₁)) • threeAdj G threeEmb₁ threeEmb₂)
    (-(ξ₁₃ * H₁ * Real.cos Δ₂) • threeAdj G threeEmb₁ threeEmb₃)
    (-(ξ₂₁ * H₂ * Real.cos (ψ + Δ₁)) • threeAdj G threeEmb₂ threeEmb₁)
    ((σ₂ * H₂) • threeIntraLaplacian G threeEmb₂ +
      (ξ₂₁ * H₂ * Real.cos (ψ + Δ₁)) • D₂₁ + (ξ₂₃ * H₂ * Real.cos Δ₃) • D₂₃)
    (-(ξ₂₃ * H₂ * Real.cos Δ₃) • threeAdj G threeEmb₂ threeEmb₃)
    (-(ξ₃₁ * Real.cos Δ₂) • threeAdj G threeEmb₃ threeEmb₁)
    (-(ξ₃₂ * Real.cos Δ₃) • threeAdj G threeEmb₃ threeEmb₂)
    (σ₃ • threeIntraLaplacian G threeEmb₃ +
      (ξ₃₁ * Real.cos Δ₂) • D₃₁ + (ξ₃₂ * Real.cos Δ₃) • D₃₂)

private lemma fromThreeBlocks_mulVec_inl {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ) (A₁₃ : Matrix V₁ V₃ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) (A₂₃ : Matrix V₂ V₃ ℝ)
    (A₃₁ : Matrix V₃ V₁ ℝ) (A₃₂ : Matrix V₃ V₂ ℝ) (A₃₃ : Matrix V₃ V₃ ℝ)
    (v : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (i : V₁) :
    (fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ v) (Sum.inl i) =
      (A₁₁ *ᵥ fun x ↦ v (Sum.inl x)) i + (A₁₂ *ᵥ fun x ↦ v (Sum.inr (Sum.inl x))) i +
        (A₁₃ *ᵥ fun x ↦ v (Sum.inr (Sum.inr x))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

private lemma fromThreeBlocks_mulVec_inr_inl {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ) (A₁₃ : Matrix V₁ V₃ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) (A₂₃ : Matrix V₂ V₃ ℝ)
    (A₃₁ : Matrix V₃ V₁ ℝ) (A₃₂ : Matrix V₃ V₂ ℝ) (A₃₃ : Matrix V₃ V₃ ℝ)
    (v : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (j : V₂) :
    (fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ v) (Sum.inr (Sum.inl j)) =
      (A₂₁ *ᵥ fun x ↦ v (Sum.inl x)) j + (A₂₂ *ᵥ fun x ↦ v (Sum.inr (Sum.inl x))) j +
        (A₂₃ *ᵥ fun x ↦ v (Sum.inr (Sum.inr x))) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

private lemma fromThreeBlocks_mulVec_inr_inr {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ) (A₁₃ : Matrix V₁ V₃ ℝ)
    (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) (A₂₃ : Matrix V₂ V₃ ℝ)
    (A₃₁ : Matrix V₃ V₁ ℝ) (A₃₂ : Matrix V₃ V₂ ℝ) (A₃₃ : Matrix V₃ V₃ ℝ)
    (v : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (m : V₃) :
    (fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ v) (Sum.inr (Sum.inr m)) =
      (A₃₁ *ᵥ fun x ↦ v (Sum.inl x)) m + (A₃₂ *ᵥ fun x ↦ v (Sum.inr (Sum.inl x))) m +
        (A₃₃ *ᵥ fun x ↦ v (Sum.inr (Sum.inr x))) m := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

private lemma sum_threeAdj_mul_sub {V A B : Type*} [Fintype B]
    (G : SimpleGraph V) (eA : A → V) (eB : B → V) (c v₀ : ℝ) (a : A) (u : B → ℝ) :
    ∑ b : B, c * threeAdj G eA eB a b * (u b - v₀) =
      c * (threeAdj G eA eB *ᵥ u) a - c * threeCrossDeg G eA eB a * v₀ := by
  simp only [Matrix.mulVec, dotProduct, threeCrossDeg_def, Finset.mul_sum]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_threeAdj_mul_const_mul_sub {V A B : Type*} [Fintype B]
    (G : SimpleGraph V) (eA : A → V) (eB : B → V) (c d v₀ : ℝ) (a : A) (u : B → ℝ) :
    ∑ b : B, c * threeAdj G eA eB a b * d * (u b - v₀) =
      c * d * (threeAdj G eA eB *ᵥ u) a - c * d * threeCrossDeg G eA eB a * v₀ := by
  simp only [Matrix.mulVec, dotProduct, threeCrossDeg_def, Finset.mul_sum]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact first-order Fréchet linearisation (`HasFDerivAt`) of `threePopPhaseRHS` around
`threeClusterPhase θbar₁ θbar₂ θbar₃` at fluctuation `v = 0`. -/
theorem hasFDerivAt_threePopPhaseRHS_threeCluster {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃))
    (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ) (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ)
    (P : Fin 3 → ℝ) (θbar₁ θbar₂ θbar₃ : ℝ) :
    let θ₀ := threeClusterPhase (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) θbar₁ θbar₂ θbar₃
    let Δ₁ := θbar₁ - θbar₂
    let Δ₂ := θbar₁ - θbar₃
    threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω P (θ₀ + 0) =
        threeClusterOmega G ω ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ P Δ₁ Δ₂ ∧
      HasFDerivAt
        (fun v : V₁ ⊕ V₂ ⊕ V₃ → ℝ ↦
          threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω P (θ₀ + v))
        (-LinearMap.toContinuousLinearMap
          (threeClusterLinMatrix G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ P Δ₁ Δ₂).mulVecLin)
        0 := by
  intro θ₀ Δ₁ Δ₂
  refine ⟨funext fun k ↦ by
    rw [add_zero]
    exact threePopPhaseRHS_threeClusterPhase_eq_threeClusterOmega G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁
      ξ₃₂ φ ψ ω P θbar₁ θbar₂ θbar₃ k, ?_⟩
  let W := threePopWeightMatrix G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂
  let Φ := threePopFrustrationMatrix V₁ V₂ V₃ φ ψ
  let proj : (V₁ ⊕ V₂ ⊕ V₃) → ((V₁ ⊕ V₂ ⊕ V₃ → ℝ) →L[ℝ] ℝ) := fun l ↦ ContinuousLinearMap.proj l
  let φk : (V₁ ⊕ V₂ ⊕ V₃) → ((V₁ ⊕ V₂ ⊕ V₃ → ℝ) →L[ℝ] ℝ) := fun k ↦
    threePopStress P k • ∑ l : V₁ ⊕ V₂ ⊕ V₃,
      (W k l * Real.cos (θ₀ l - θ₀ k + Φ k l)) • (proj l - proj k)
  have hcoord : ∀ k : V₁ ⊕ V₂ ⊕ V₃,
      HasFDerivAt
        (fun v : V₁ ⊕ V₂ ⊕ V₃ → ℝ ↦
          threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω P (θ₀ + v) k)
        (φk k) 0 := by
    intro k
    have hterm : ∀ l ∈ (Finset.univ : Finset (V₁ ⊕ V₂ ⊕ V₃)),
        HasFDerivAt
          (fun v : V₁ ⊕ V₂ ⊕ V₃ → ℝ ↦ W k l * Real.sin ((θ₀ + v) l - (θ₀ + v) k + Φ k l))
          ((W k l * Real.cos (θ₀ l - θ₀ k + Φ k l)) • (proj l - proj k)) 0 := by
      intro l _
      let c₀ : ℝ := θ₀ l - θ₀ k + Φ k l
      have harg_eq : ∀ v : V₁ ⊕ V₂ ⊕ V₃ → ℝ,
          (θ₀ + v) l - (θ₀ + v) k + Φ k l = c₀ + (proj l - proj k) v := fun v ↦ by
        simp [c₀, proj]
        ring
      simp_rw [harg_eq]
      have hlin : HasFDerivAt (fun v : V₁ ⊕ V₂ ⊕ V₃ → ℝ ↦ c₀ + (proj l - proj k) v)
          (proj l - proj k) 0 := by
        simpa using (hasFDerivAt_const c₀ (0 : V₁ ⊕ V₂ ⊕ V₃ → ℝ)).fun_add
          (proj l - proj k).hasFDerivAt
      have hsin : HasFDerivAt (fun v : V₁ ⊕ V₂ ⊕ V₃ → ℝ ↦ Real.sin (c₀ + (proj l - proj k) v))
          (Real.cos c₀ • (proj l - proj k)) 0 := by
        have hcomp := (Real.hasDerivAt_sin (c₀ + (proj l - proj k) 0)).hasFDerivAt.comp 0 hlin
        refine hcomp.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, sub_apply, smul_eq_mul, map_zero, add_zero]
        ring
      simpa only [smul_smul, mul_assoc] using hsin.const_mul (W k l)
    have hsum := HasFDerivAt.fun_sum hterm
    have hmul := hsum.const_mul (threePopStress P k)
    have hadd := (hasFDerivAt_const (ω k) (0 : V₁ ⊕ V₂ ⊕ V₃ → ℝ)).fun_add hmul
    simpa only [threePopPhaseRHS_def, generalKuramotoRHS_def, W, Φ, φk, zero_add] using hadd
  have hpi := hasFDerivAt_pi.mpr hcoord
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_)
  rcases k with i | j | m
  · simp only [ContinuousLinearMap.pi_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, φk, W, Φ, θ₀,
      threePopStress_inl, smul_apply, add_apply, sum_apply, sub_apply, proj,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, threePopWeightMatrix_def,
      threePopFrustrationMatrix_def, fromThreeBlocks_apply₁₁, fromThreeBlocks_apply₁₂,
      fromThreeBlocks_apply₁₃, Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul,
      mul_one, threeClusterPhase_inl, threeClusterPhase_inr_inl, threeClusterPhase_inr_inr,
      sub_self, add_zero, Real.cos_zero, threeClusterLinMatrix, fromThreeBlocks_mulVec_inl,
      add_mulVec, smul_mulVec, threeIntraLaplacian_def, sub_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, threeDegMatrix_mulVec_apply]
    have harg12 : θbar₂ - θbar₁ + φ = φ - Δ₁ := by dsimp [Δ₁]; ring
    have harg13 : Real.cos (θbar₃ - θbar₁) = Real.cos Δ₂ := by
      rw [show θbar₃ - θbar₁ = -Δ₂ by dsimp [Δ₂]; ring, Real.cos_neg]
    simp only [harg12, harg13, sum_threeAdj_mul_sub, sum_threeAdj_mul_const_mul_sub]
    ring
  · simp only [ContinuousLinearMap.pi_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, φk, W, Φ, θ₀,
      threePopStress_inr_inl, smul_apply, add_apply, sum_apply, sub_apply, proj,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, threePopWeightMatrix_def,
      threePopFrustrationMatrix_def, fromThreeBlocks_apply₂₁, fromThreeBlocks_apply₂₂,
      fromThreeBlocks_apply₂₃, Matrix.smul_apply, Matrix.zero_apply, onesBlock_apply, smul_eq_mul,
      mul_one, threeClusterPhase_inl, threeClusterPhase_inr_inl, threeClusterPhase_inr_inr,
      sub_self, add_zero, Real.cos_zero, threeClusterLinMatrix, fromThreeBlocks_mulVec_inr_inl,
      add_mulVec, smul_mulVec, threeIntraLaplacian_def, sub_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, threeDegMatrix_mulVec_apply]
    have harg21 : θbar₁ - θbar₂ + ψ = ψ + Δ₁ := by dsimp [Δ₁]; ring
    have harg23 : Real.cos (θbar₃ - θbar₂) = Real.cos (Δ₂ - Δ₁) := by
      rw [show θbar₃ - θbar₂ = -(Δ₂ - Δ₁) by dsimp [Δ₁, Δ₂]; ring, Real.cos_neg]
    simp only [harg21, harg23, sum_threeAdj_mul_sub, sum_threeAdj_mul_const_mul_sub]
    ring
  · simp only [ContinuousLinearMap.pi_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, φk, W, Φ, θ₀,
      threePopStress_inr_inr, smul_apply, add_apply, sum_apply, sub_apply, proj,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, threePopWeightMatrix_def,
      threePopFrustrationMatrix_def, fromThreeBlocks_apply₃₁, fromThreeBlocks_apply₃₂,
      fromThreeBlocks_apply₃₃, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, one_mul,
      threeClusterPhase_inl, threeClusterPhase_inr_inl, threeClusterPhase_inr_inr, sub_self,
      add_zero, Real.cos_zero, threeClusterLinMatrix, fromThreeBlocks_mulVec_inr_inr,
      add_mulVec, smul_mulVec, threeIntraLaplacian_def, sub_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, threeDegMatrix_mulVec_apply]
    have harg31 : θbar₁ - θbar₃ = Δ₂ := rfl
    have harg32 : θbar₂ - θbar₃ = Δ₂ - Δ₁ := by dsimp [Δ₁, Δ₂]; ring
    simp only [harg31, harg32, sum_threeAdj_mul_const_mul_sub]
    ring

/-- Literal printed first centroid-difference equation from `main.tex` Proposition 5.1
(lines 377–378) and `supplement.tex` Section 1.3 (lines 175–176). -/
noncomputable def printedPropThreeClusterDiff₁RHS
    (μ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ P₂ Δ₁ Δ₂ : ℝ) : ℝ :=
  μ - (1 - P₂) * (γ₁₂ * Real.sin (Δ₁ - φ) - γ₁₃ * Real.sin Δ₂) -
    (1 - P₂) * (γ₂₁ * Real.sin (Δ₁ + ψ) + γ₂₃ * Real.sin (Δ₂ - Δ₁))

/-- Literal printed second centroid-difference equation from `main.tex` Proposition 5.1
(lines 379–380) and `supplement.tex` Section 1.3 (lines 177–178). -/
noncomputable def printedPropThreeClusterDiff₂RHS
    (ν φ γ₁₂ γ₁₃ γ₃₁ γ₃₂ P₁ Δ₁ Δ₂ : ℝ) : ℝ :=
  ν - (1 - P₁) * (γ₁₂ * Real.sin (Δ₁ - φ) - γ₁₃ * Real.sin Δ₂) -
    γ₃₁ * Real.sin Δ₂ - γ₃₂ * Real.sin (Δ₂ - Δ₁)

/-- **Erratum #4a counterexample**: on the concrete `Fin 21` network
`threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph` with `ξ = 1`, `φ = ψ = 0`,
`P = ![1 / 2, 0, 1 / 2]`, and internally synchronised phases `(θ̄₁, θ̄₂, θ̄₃) = (π / 2, π / 2, 0)`,
the exact centroid-difference derivatives strictly disagree with the printed Proposition 5.1
equations (`main.tex` lines 377–380, `supplement.tex` lines 175–178) in both `Δ₁'` and `Δ₂'`. -/
theorem printed_prop_threecluster_discrepancy :
    let G := threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph
    let γ₁₂ := threeEffCoupling G threeEmb₁ threeEmb₂ 1
    let γ₁₃ := threeEffCoupling G threeEmb₁ threeEmb₃ 1
    let γ₂₁ := threeEffCoupling G threeEmb₂ threeEmb₁ 1
    let γ₂₃ := threeEffCoupling G threeEmb₂ threeEmb₃ 1
    let γ₃₁ := threeEffCoupling G threeEmb₃ threeEmb₁ 1
    let γ₃₂ := threeEffCoupling G threeEmb₃ threeEmb₂ 1
    threeClusterCentroidDiff₁RHS 0 0 0 γ₁₂ γ₁₃ γ₂₁ γ₂₃ (1 / 2) 0 0 (Real.pi / 2) ≠
        printedPropThreeClusterDiff₁RHS 0 0 0 γ₁₂ γ₁₃ γ₂₁ γ₂₃ 0 0 (Real.pi / 2) ∧
      threeClusterCentroidDiff₂RHS 0 0 γ₁₂ γ₁₃ γ₃₁ γ₃₂ 0 0 (Real.pi / 2) ≠
        printedPropThreeClusterDiff₂RHS 0 0 γ₁₂ γ₁₃ γ₃₁ γ₃₂ (1 / 2) 0 (Real.pi / 2) := by
  dsimp only
  have h13 : threeEffCoupling
      (threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph)
      threeEmb₁ threeEmb₃ 1 = 5 / 21 := by
    rw [threeEffCoupling, threePopCombinedGraph_totalCrossDeg₁₃]
    simp
  have h23 : threeEffCoupling
      (threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph)
      threeEmb₂ threeEmb₃ 1 = 16 / 21 := by
    rw [threeEffCoupling, threePopCombinedGraph_totalCrossDeg₂₃]
    simp
  rw [threeClusterCentroidDiff₁RHS, printedPropThreeClusterDiff₁RHS,
    threeClusterCentroidDiff₂RHS, printedPropThreeClusterDiff₂RHS, h13, h23]
  simp only [sub_zero, add_zero, Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one, zero_add,
    zero_sub]
  constructor <;> norm_num

/-- Literal printed $3 \times 3$ block linearisation matrix from `supplement.tex` Section 1.3
(lines 221–225), which has `cos Δ₁` in block `(1,3)` instead of `cos Δ₂`. -/
noncomputable def printedThreeClusterLinMatrix {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃))
    (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ) (P : Fin 3 → ℝ) (Δ₁ Δ₂ : ℝ) :
    Matrix (V₁ ⊕ V₂ ⊕ V₃) (V₁ ⊕ V₂ ⊕ V₃) ℝ :=
  let H₁ := 1 - P 1
  let H₂ := 1 - P 0
  let Δ₃ := Δ₂ - Δ₁
  let D₁₂ := threeDegMatrix G threeEmb₁ threeEmb₂
  let D₁₃ := threeDegMatrix G threeEmb₁ threeEmb₃
  let D₂₁ := threeDegMatrix G threeEmb₂ threeEmb₁
  let D₂₃ := threeDegMatrix G threeEmb₂ threeEmb₃
  let D₃₁ := threeDegMatrix G threeEmb₃ threeEmb₁
  let D₃₂ := threeDegMatrix G threeEmb₃ threeEmb₂
  fromThreeBlocks
    ((σ₁ * H₁) • threeIntraLaplacian G threeEmb₁ +
      (ξ₁₂ * H₁ * Real.cos (φ - Δ₁)) • D₁₂ + (ξ₁₃ * H₁ * Real.cos Δ₂) • D₁₃)
    (-(ξ₁₂ * H₁ * Real.cos (φ - Δ₁)) • threeAdj G threeEmb₁ threeEmb₂)
    (-(ξ₁₃ * H₁ * Real.cos Δ₁) • threeAdj G threeEmb₁ threeEmb₃)
    (-(ξ₂₁ * H₂ * Real.cos (ψ + Δ₁)) • threeAdj G threeEmb₂ threeEmb₁)
    ((σ₂ * H₂) • threeIntraLaplacian G threeEmb₂ +
      (ξ₂₁ * H₂ * Real.cos (ψ + Δ₁)) • D₂₁ + (ξ₂₃ * H₂ * Real.cos Δ₃) • D₂₃)
    (-(ξ₂₃ * H₂ * Real.cos Δ₃) • threeAdj G threeEmb₂ threeEmb₃)
    (-(ξ₃₁ * Real.cos Δ₂) • threeAdj G threeEmb₃ threeEmb₁)
    (-(ξ₃₂ * Real.cos Δ₃) • threeAdj G threeEmb₃ threeEmb₂)
    (σ₃ • threeIntraLaplacian G threeEmb₃ +
      (ξ₃₁ * Real.cos Δ₂) • D₃₁ + (ξ₃₂ * Real.cos Δ₃) • D₃₂)

/-- **Erratum #4b counterexample**: on the concrete `Fin 21` network
`threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph` with `P = ![1 / 2, 0, 1 / 2]`
and `(Δ₁, Δ₂) = (0, π / 2)`, the `(1,3)` block entry at `(Sum.inl 0, Sum.inr (Sum.inr 0))` of the
exact Fréchet linearisation matrix `threeClusterLinMatrix` (`0`) differs from the printed
`supplement.tex` line 222 formula (`-1`). -/
theorem printed_threeClusterLinMatrix_block13_discrepancy :
    let G := threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph
    let P : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    threeClusterLinMatrix G 4 2 2 1 1 1 1 1 1 0 0 P 0 (Real.pi / 2)
        (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 0 ∧
      printedThreeClusterLinMatrix G 4 2 2 1 1 1 1 1 1 0 0 P 0 (Real.pi / 2)
        (Sum.inl 0) (Sum.inr (Sum.inr 0)) = -1 ∧
      threeClusterLinMatrix G 4 2 2 1 1 1 1 1 1 0 0 P 0 (Real.pi / 2) ≠
        printedThreeClusterLinMatrix G 4 2 2 1 1 1 1 1 1 0 0 P 0 (Real.pi / 2) := by
  dsimp only
  have hadj : threeAdj (threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph)
      threeEmb₁ threeEmb₃ 0 0 = 1 := by
    classical
    rw [threeAdj_apply]
    have h0 := threePopCombinedGraph_adj_emb₁_emb₃ blueTreeGraph greenRingGraph greenRingGraph
      (i := 0) (by decide)
    simp [h0]
  have h1 : threeClusterLinMatrix
      (threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph)
      4 2 2 1 1 1 1 1 1 0 0 ![1 / 2, 0, 1 / 2] 0 (Real.pi / 2)
      (Sum.inl 0) (Sum.inr (Sum.inr 0)) = 0 := by
    simp [threeClusterLinMatrix]
  have h2 : printedThreeClusterLinMatrix
      (threePopCombinedGraph blueTreeGraph greenRingGraph greenRingGraph)
      4 2 2 1 1 1 1 1 1 0 0 ![1 / 2, 0, 1 / 2] 0 (Real.pi / 2)
      (Sum.inl 0) (Sum.inr (Sum.inr 0)) = -1 := by
    simp only [printedThreeClusterLinMatrix, fromThreeBlocks_apply₁₃,
      Matrix.smul_apply, smul_eq_mul, hadj, Real.cos_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have h3 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr (Sum.inr 0))
  rw [h1, h2] at h3
  norm_num at h3

/-! ### 2. 5D Reduced System, `FP₁` Perpetual Instability, and Section 5 Benchmark Witness -/

/-- The 5D centroid-reduced three-population ODE vector field `\eqref{eq:fullmodelapprox}`
(`main.tex` lines 394–400) on `x = ![P₁, P₂, P₃, Δ₁, Δ₂] : Fin 5 → ℝ`. -/
noncomputable def threePopReducedVecField
    (r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃ : ℝ)
    (μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![blueAgilityRate r₁ α (x 1) * x 0 * (1 - x 0 / K₁) -
      β₂ * x 0 * x 1 * (Real.sin (-x 3) + 2) / 2 - x₁ * x 0,
    r₂ * x 1 * (1 - x 1 / K₂) -
      hollingResponse (blueTacticalAgility β₁ β₁Min (x 2)) τ (x 1) * x 0 *
        (Real.sin (x 3) + 2) / 2,
    greenGrowthRate r₃ r₃Max (x 0) * x 2 * (1 - x 2 / K₃) -
      greenFatigueRate x₃ x₃Min x₃Max (x 0) (x 1) * x 2,
    threeClusterCentroidDiff₁RHS μ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ (x 0) (x 1) (x 3) (x 4),
    threeClusterCentroidDiff₂RHS ν φ γ₁₂ γ₁₃ γ₃₁ γ₃₂ (x 1) (x 3) (x 4)]

/-- Blue-victory equilibrium point $\text{FP}_1 = (0, 0, K_3 (r_3 - x_3) / r_3, \Delta_1, \Delta_2)$
from `main.tex` line 407. -/
noncomputable def threePopFP₁ (K₃ r₃ x₃ Δ₁ Δ₂ : ℝ) : Fin 5 → ℝ :=
  ![0, 0, K₃ * (r₃ - x₃) / r₃, Δ₁, Δ₂]

/-- `threePopFP₁` is an exact equilibrium of `threePopReducedVecField` whenever `r₃ ≠ 0` and
`(Δ₁, Δ₂)` solves the two centroid-difference equations at `P₁ = P₂ = 0`. -/
theorem threePopReducedVecField_fp₁_eq_zero
    (r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃ : ℝ)
    (μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ) (hr₃ : r₃ ≠ 0)
    (hΔ₁ : threeClusterCentroidDiff₁RHS μ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ 0 0 Δ₁ Δ₂ = 0)
    (hΔ₂ : threeClusterCentroidDiff₂RHS ν φ γ₁₂ γ₁₃ γ₃₁ γ₃₂ 0 Δ₁ Δ₂ = 0) :
    threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
      μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ (threePopFP₁ K₃ r₃ x₃ Δ₁ Δ₂) = 0 := by
  funext i
  fin_cases i
  · simp [threePopReducedVecField, threePopFP₁]
  · simp [threePopReducedVecField, threePopFP₁]
  · simp only [threePopReducedVecField, threePopFP₁, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons, greenGrowthRate_zero, greenFatigueRate_zero, Pi.zero_apply]
    by_cases hK₃ : K₃ = 0
    · simp [hK₃]
    · field_simp [hr₃, hK₃]
      ring
  · simpa [threePopReducedVecField, threePopFP₁] using hΔ₁
  · simpa [threePopReducedVecField, threePopFP₁] using hΔ₂

/-- Exact $5 \times 5$ Jacobian matrix of `threePopReducedVecField` evaluated at
`threePopFP₁ K₃ r₃ x₃ Δ₁ Δ₂`. -/
noncomputable def threePopFP₁Jacobian
    (r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let P₃ := K₃ * (r₃ - x₃) / r₃
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -x₁
    | 1, 1 => r₂
    | 2, 0 => (r₃Max - r₃) * P₃ * (1 - P₃ / K₃) + (x₃ - x₃Min) * P₃
    | 2, 1 => -(x₃Max - x₃) * P₃
    | 2, 2 => r₃ * (1 - 2 * P₃ / K₃) - x₃
    | 3, 0 => γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁)
    | 3, 1 => γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂
    | 3, 3 => -γ₁₂ * Real.cos (Δ₁ - φ) - γ₂₁ * Real.cos (Δ₁ + ψ) - γ₂₃ * Real.cos (Δ₂ - Δ₁)
    | 3, 4 => -γ₁₃ * Real.cos Δ₂ + γ₂₃ * Real.cos (Δ₂ - Δ₁)
    | 4, 1 => γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂
    | 4, 3 => -γ₁₂ * Real.cos (Δ₁ - φ) + γ₃₂ * Real.cos (Δ₂ - Δ₁)
    | 4, 4 => -γ₁₃ * Real.cos Δ₂ - γ₃₁ * Real.cos Δ₂ - γ₃₂ * Real.cos (Δ₂ - Δ₁)
    | _, _ => 0

/-- When `r₃ ≠ 0` and `K₃ ≠ 0`, the `(2, 2)` diagonal entry of `threePopFP₁Jacobian` simplifies to
`-(r₃ - x₃)`. -/
theorem threePopFP₁Jacobian_two_two_eq
    (r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ)
    (hr₃ : r₃ ≠ 0) (hK₃ : K₃ ≠ 0) :
    threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ 2 2 =
      -(r₃ - x₃) := by
  simp only [threePopFP₁Jacobian, Matrix.of_apply]
  field_simp [hr₃, hK₃]
  ring

private lemma hasFDerivAt_mul_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) (hf0 : f x₀ = 0) (hg0 : g x₀ = 0) :
    HasFDerivAt (fun x ↦ f x * g x) (0 : E →L[ℝ] ℝ) x₀ := by
  have hm := hf.fun_mul hg
  refine hm.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, zero_apply, hf0, hg0, smul_eq_mul, zero_mul, add_zero]

private lemma hasFDerivAt_mul_of_fderiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) (hg : HasFDerivAt g g' x₀) (hf0 : f x₀ = 0) :
    HasFDerivAt (fun x ↦ f x * g x) (0 : E →L[ℝ] ℝ) x₀ := by
  have hm := hf.fun_mul hg
  refine hm.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, zero_apply, hf0, smul_eq_mul, zero_mul, mul_zero, add_zero]

private lemma hasDerivAt_linear_div_one_add (a b c : ℝ) (hden : 1 + c ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (a + b * s) / (1 + s)) ((b - a) / (1 + c) ^ 2) c := by
  have hnum : HasDerivAt (fun s : ℝ ↦ a + b * s) b c := by
    simpa [mul_one] using (hasDerivAt_const c a).fun_add ((hasDerivAt_id c).const_mul b)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_add (hasDerivAt_id c)
  refine (hnum.fun_div hd hden).congr_deriv ?_
  field_simp [hden]
  ring

private lemma hasFDerivAt_const_mul_div_one_add_proj (b : ℝ) (i : Fin 5) {x₀ : Fin 5 → ℝ}
    (hxi : x₀ i = 0) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ b * x i / (1 + x i))
      (b • ContinuousLinearMap.proj (R := ℝ) i) x₀ := by
  have h1d : HasDerivAt (fun s : ℝ ↦ (0 + b * s) / (1 + s)) ((b - 0) / (1 + 0) ^ 2) (x₀ i) :=
    hxi ▸ hasDerivAt_linear_div_one_add 0 b 0 (by norm_num)
  have hcomp := h1d.hasFDerivAt.comp x₀ (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  have hfun : (fun x : Fin 5 → ℝ ↦ b * x i / (1 + x i)) =
      (fun s : ℝ ↦ (0 + b * s) / (1 + s)) ∘ (fun x : Fin 5 → ℝ ↦ x i) := by
    funext x
    simp
  rw [hfun]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_sin_affine_fin5 (L : (Fin 5 → ℝ) →L[ℝ] ℝ) (c : ℝ) (x₀ : Fin 5 → ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (L x + c)) (Real.cos (L x₀ + c) • L) x₀ := by
  have harg : HasFDerivAt (fun x : Fin 5 → ℝ ↦ L x + c) L x₀ := by
    simpa using L.hasFDerivAt.fun_add (hasFDerivAt_const c x₀)
  have hcomp := (Real.hasDerivAt_sin (L x₀ + c)).hasFDerivAt.comp x₀ harg
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Exact Fréchet derivative of `threePopReducedVecField` at `threePopFP₁ K₃ r₃ x₃ Δ₁ Δ₂` under
`1 + K₃ * (r₃ - x₃) / r₃ ≠ 0`. -/
theorem hasFDerivAt_threePopReducedVecField_fp₁
    (r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃ : ℝ)
    (μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ)
    (hP₃ : 1 + K₃ * (r₃ - x₃) / r₃ ≠ 0) :
    HasFDerivAt
      (threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
        μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂)
      (LinearMap.toContinuousLinearMap
        (threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ
          γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂).mulVecLin)
      (threePopFP₁ K₃ r₃ x₃ Δ₁ Δ₂) := by
  set x₀ : Fin 5 → ℝ := threePopFP₁ K₃ r₃ x₃ Δ₁ Δ₂
  set P₃ : ℝ := K₃ * (r₃ - x₃) / r₃
  let p : Fin 5 → ((Fin 5 → ℝ) →L[ℝ] ℝ) := fun i ↦ ContinuousLinearMap.proj i
  have hx0 : x₀ 0 = 0 := rfl
  have hx1 : x₀ 1 = 0 := rfl
  have hx2 : x₀ 2 = P₃ := rfl
  have hx3 : x₀ 3 = Δ₁ := rfl
  have hx4 : x₀ 4 = Δ₂ := rfl
  have hp : ∀ i : Fin 5, HasFDerivAt (fun x : Fin 5 → ℝ ↦ x i) (p i) x₀ := fun i ↦
    (p i).hasFDerivAt
  have hrow0 : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
          μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ x 0)
      ((-x₁) • p 0) x₀ := by
    have hag : HasFDerivAt (fun x : Fin 5 → ℝ ↦ blueAgilityRate r₁ α (x 1))
        ((r₁ * α) • p 1) x₀ := by
      have h1d0 : HasDerivAt (fun s : ℝ ↦ r₁ * (α * s / (1 + α * s))) (r₁ * α) 0 := by
        have hnum : HasDerivAt (fun s : ℝ ↦ α * s) α 0 := by
          simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul α
        have hden : HasDerivAt (fun s : ℝ ↦ 1 + α * s) α 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hnum
        have hq := (hnum.fun_div hden (by simp)).const_mul r₁
        refine hq.congr_deriv ?_
        simp
      have h1d : HasDerivAt (fun s : ℝ ↦ r₁ * (α * s / (1 + α * s))) (r₁ * α) (x₀ 1) :=
        hx1 ▸ h1d0
      have hcomp := h1d.hasFDerivAt.comp x₀ (hp 1)
      have heq : (fun x : Fin 5 → ℝ ↦ blueAgilityRate r₁ α (x 1)) =
          (fun s : ℝ ↦ r₁ * (α * s / (1 + α * s))) ∘ (fun x : Fin 5 → ℝ ↦ x 1) := by
        funext x
        rw [Function.comp_apply, blueAgilityRate_def]
      rw [heq]
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      ring
    have hlog : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 * (1 - x 0 / K₁)) (p 0) x₀ := by
      have hsub : HasFDerivAt (fun x : Fin 5 → ℝ ↦ 1 - x 0 / K₁) (-(K₁⁻¹ • p 0)) x₀ := by
        simpa [div_eq_mul_inv] using
          (hasFDerivAt_const (1 : ℝ) x₀).fun_sub ((hp 0).mul_const K₁⁻¹)
      have hm := (hp 0).fun_mul hsub
      refine hm.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, hx0, smul_eq_mul, zero_mul, zero_div, sub_zero,
        one_mul, zero_add]
    have ht1 : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ blueAgilityRate r₁ α (x 1) * x 0 * (1 - x 0 / K₁))
        (0 : (Fin 5 → ℝ) →L[ℝ] ℝ) x₀ := by
      have h := hasFDerivAt_mul_zero_of_eq_zero hag hlog (by simp [hx1]) (by simp [hx0])
      simpa only [mul_assoc] using h
    have ht2 : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ β₂ * x 0 * x 1 * (Real.sin (-x 3) + 2) / 2)
        (0 : (Fin 5 → ℝ) →L[ℝ] ℝ) x₀ := by
      have hprod := hasFDerivAt_mul_zero_of_eq_zero (hp 0) (hp 1) hx0 hx1
      have hprodβ : HasFDerivAt (fun x : Fin 5 → ℝ ↦ β₂ * x 0 * x 1)
          (0 : (Fin 5 → ℝ) →L[ℝ] ℝ) x₀ := by
        have hm := hprod.const_mul β₂
        rw [smul_zero] at hm
        simpa only [mul_assoc] using hm
      have hsin : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (-x 3) + 2)
          (Real.cos (-Δ₁) • (-p 3)) x₀ := by
        have hs := hasFDerivAt_sin_affine_fin5 (-p 3) 0 x₀
        have hs' : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (-x 3))
            (Real.cos (-Δ₁) • (-p 3)) x₀ := by
          simpa [p, hx3] using hs
        simpa using hs'.fun_add (hasFDerivAt_const (2 : ℝ) x₀)
      have hmul := (hasFDerivAt_mul_of_fderiv_zero hprodβ hsin (by simp [hx0])).mul_const (2 : ℝ)⁻¹
      rw [smul_zero] at hmul
      simpa only [div_eq_mul_inv] using hmul
    have ht3 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x₁ * x 0) (x₁ • p 0) x₀ := (hp 0).const_mul x₁
    have hall := (ht1.fun_sub ht2).fun_sub ht3
    refine hall.congr_fderiv ?_
    ext v
    simp
  have hrow1 : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
          μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ x 1)
      (r₂ • p 1) x₀ := by
    have hlog2 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ r₂ * x 1 * (1 - x 1 / K₂)) (r₂ • p 1) x₀ := by
      have hsub : HasFDerivAt (fun x : Fin 5 → ℝ ↦ 1 - x 1 / K₂) (-(K₂⁻¹ • p 1)) x₀ := by
        simpa [div_eq_mul_inv] using
          (hasFDerivAt_const (1 : ℝ) x₀).fun_sub ((hp 1).mul_const K₂⁻¹)
      have hm := ((hp 1).const_mul r₂).fun_mul hsub
      refine hm.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, hx1, smul_eq_mul, mul_zero, zero_mul, zero_div,
        sub_zero, one_mul, zero_add]
    have hβstar : HasFDerivAt (fun x : Fin 5 → ℝ ↦ blueTacticalAgility β₁ β₁Min (x 2))
        (((β₁Min - β₁) / (1 + P₃) ^ 2) • p 2) x₀ := by
      have h1d : HasDerivAt (fun s : ℝ ↦ (β₁ + β₁Min * s) / (1 + s))
          ((β₁Min - β₁) / (1 + P₃) ^ 2) (x₀ 2) :=
        hx2 ▸ hasDerivAt_linear_div_one_add β₁ β₁Min P₃ hP₃
      have hcomp := h1d.hasFDerivAt.comp x₀ (hp 2)
      have heq : (fun x : Fin 5 → ℝ ↦ blueTacticalAgility β₁ β₁Min (x 2)) =
          (fun s : ℝ ↦ (β₁ + β₁Min * s) / (1 + s)) ∘ (fun x : Fin 5 → ℝ ↦ x 2) := by
        funext x
        rw [Function.comp_apply, blueTacticalAgility_def]
      rw [heq]
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      ring
    have hu : HasFDerivAt (fun x : Fin 5 → ℝ ↦ blueTacticalAgility β₁ β₁Min (x 2) * x 1)
        (blueTacticalAgility β₁ β₁Min P₃ • p 1) x₀ := by
      have hm := hβstar.fun_mul (hp 1)
      refine hm.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, hx1, hx2, smul_eq_mul, zero_mul, add_zero]
    have hhol : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ hollingResponse (blueTacticalAgility β₁ β₁Min (x 2)) τ (x 1))
        (blueTacticalAgility β₁ β₁Min P₃ • p 1) x₀ := by
      have h1d0 : HasDerivAt (fun s : ℝ ↦ s / (1 + τ * s)) 1 0 := by
        have hden : HasDerivAt (fun s : ℝ ↦ 1 + τ * s) τ 0 := by
          simpa [mul_one] using
            (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul τ)
        refine ((hasDerivAt_id (0 : ℝ)).fun_div hden (by simp)).congr_deriv ?_
        simp
      have hu0 : blueTacticalAgility β₁ β₁Min (x₀ 2) * x₀ 1 = 0 := by simp [hx1]
      have h1d : HasDerivAt (fun s : ℝ ↦ s / (1 + τ * s)) 1
          (blueTacticalAgility β₁ β₁Min (x₀ 2) * x₀ 1) :=
        hu0 ▸ h1d0
      have hcomp := h1d.hasFDerivAt.comp x₀ hu
      have heq :
          (fun x : Fin 5 → ℝ ↦ hollingResponse (blueTacticalAgility β₁ β₁Min (x 2)) τ (x 1)) =
            (fun s : ℝ ↦ s / (1 + τ * s)) ∘
              (fun x : Fin 5 → ℝ ↦ blueTacticalAgility β₁ β₁Min (x 2) * x 1) := by
        funext x
        simp [hollingResponse_def, mul_assoc]
      rw [heq]
      refine hcomp.congr_fderiv ?_
      ext v
      simp
    have hprod := hasFDerivAt_mul_zero_of_eq_zero hhol (hp 0) (by simp [hx1]) hx0
    have hsin : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 3) + 2)
        (Real.cos Δ₁ • p 3) x₀ := by
      have hs : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 3)) (Real.cos Δ₁ • p 3) x₀ := by
        simpa [p, hx3] using hasFDerivAt_sin_affine_fin5 (p 3) 0 x₀
      simpa using hs.fun_add (hasFDerivAt_const (2 : ℝ) x₀)
    have ht2 : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦
          hollingResponse (blueTacticalAgility β₁ β₁Min (x 2)) τ (x 1) * x 0 *
            (Real.sin (x 3) + 2) / 2) (0 : (Fin 5 → ℝ) →L[ℝ] ℝ) x₀ := by
      have hm := (hasFDerivAt_mul_of_fderiv_zero hprod hsin (by simp [hx0])).mul_const (2 : ℝ)⁻¹
      rw [smul_zero] at hm
      simpa only [div_eq_mul_inv] using hm
    have hall := hlog2.fun_sub ht2
    refine hall.congr_fderiv ?_
    ext v
    simp
  have hrow2 : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
          μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ x 2)
      (((r₃Max - r₃) * P₃ * (1 - P₃ / K₃) + (x₃ - x₃Min) * P₃) • p 0 +
        (-(x₃Max - x₃) * P₃) • p 1 + (r₃ * (1 - 2 * P₃ / K₃) - x₃) • p 2) x₀ := by
    have hr3star : HasFDerivAt (fun x : Fin 5 → ℝ ↦ greenGrowthRate r₃ r₃Max (x 0))
        ((r₃Max - r₃) • p 0) x₀ := by
      have h1d : HasDerivAt (fun s : ℝ ↦ (r₃ + r₃Max * s) / (1 + s))
          ((r₃Max - r₃) / (1 + 0) ^ 2) (x₀ 0) :=
        hx0 ▸ hasDerivAt_linear_div_one_add r₃ r₃Max 0 (by norm_num)
      have hcomp := h1d.hasFDerivAt.comp x₀ (hp 0)
      have heq : (fun x : Fin 5 → ℝ ↦ greenGrowthRate r₃ r₃Max (x 0)) =
          (fun s : ℝ ↦ (r₃ + r₃Max * s) / (1 + s)) ∘ (fun x : Fin 5 → ℝ ↦ x 0) := by
        funext x
        rw [Function.comp_apply, greenGrowthRate_def]
      rw [heq]
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, smul_eq_mul]
      ring
    have hlog3 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 2 * (1 - x 2 / K₃))
        ((1 - 2 * P₃ / K₃) • p 2) x₀ := by
      have hsub : HasFDerivAt (fun x : Fin 5 → ℝ ↦ 1 - x 2 / K₃) (-(K₃⁻¹ • p 2)) x₀ := by
        simpa [div_eq_mul_inv] using
          (hasFDerivAt_const (1 : ℝ) x₀).fun_sub ((hp 2).mul_const K₃⁻¹)
      have hm := (hp 2).fun_mul hsub
      refine hm.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, p, ContinuousLinearMap.proj_apply, hx2,
        smul_eq_mul]
      ring
    have ht1 := hr3star.fun_mul hlog3
    have ht1' : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ greenGrowthRate r₃ r₃Max (x 0) * x 2 * (1 - x 2 / K₃))
        (greenGrowthRate r₃ r₃Max (x₀ 0) • ((1 - 2 * P₃ / K₃) • p 2) +
          (x₀ 2 * (1 - x₀ 2 / K₃)) • ((r₃Max - r₃) • p 0)) x₀ := by
      simpa only [mul_assoc] using ht1
    have hq1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ (x₃ - x₃Min) * x 0 / (1 + x 0))
        ((x₃ - x₃Min) • p 0) x₀ :=
      hasFDerivAt_const_mul_div_one_add_proj (x₃ - x₃Min) 0 hx0
    have hq2 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ (x₃Max - x₃) * x 1 / (1 + x 1))
        ((x₃Max - x₃) • p 1) x₀ :=
      hasFDerivAt_const_mul_div_one_add_proj (x₃Max - x₃) 1 hx1
    have hx3star : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ greenFatigueRate x₃ x₃Min x₃Max (x 0) (x 1))
        (-((x₃ - x₃Min) • p 0) + (x₃Max - x₃) • p 1) x₀ := by
      have h := ((hasFDerivAt_const x₃ x₀).fun_sub hq1).fun_add hq2
      simpa [greenFatigueRate_def] using h
    have ht2 := hx3star.fun_mul (hp 2)
    have hall := ht1'.fun_sub ht2
    refine hall.congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, neg_apply, p, ContinuousLinearMap.proj_apply,
      hx0, hx1, hx2, greenGrowthRate_zero, greenFatigueRate_zero, smul_eq_mul]
    ring
  have hsin12 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 3 - φ))
      (Real.cos (Δ₁ - φ) • p 3) x₀ := by
    simpa [p, hx3, sub_eq_add_neg] using hasFDerivAt_sin_affine_fin5 (p 3) (-φ) x₀
  have hsin13 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 4))
      (Real.cos Δ₂ • p 4) x₀ := by
    simpa [p, hx4] using hasFDerivAt_sin_affine_fin5 (p 4) 0 x₀
  have hsin21 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 3 + ψ))
      (Real.cos (Δ₁ + ψ) • p 3) x₀ := by
    simpa [p, hx3] using hasFDerivAt_sin_affine_fin5 (p 3) ψ x₀
  have hsin23 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ Real.sin (x 4 - x 3))
      (Real.cos (Δ₂ - Δ₁) • (p 4 - p 3)) x₀ := by
    simpa [p, hx3, hx4] using hasFDerivAt_sin_affine_fin5 (p 4 - p 3) 0 x₀
  have hA : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦ (1 - x 1) * (γ₁₂ * Real.sin (x 3 - φ) + γ₁₃ * Real.sin (x 4)))
      (-(γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) • p 1 +
        (γ₁₂ * Real.cos (Δ₁ - φ)) • p 3 + (γ₁₃ * Real.cos Δ₂) • p 4) x₀ := by
    have h1 := (hasFDerivAt_const (1 : ℝ) x₀).fun_sub (hp 1)
    have h2 := (hsin12.const_mul γ₁₂).fun_add (hsin13.const_mul γ₁₃)
    refine (h1.fun_mul h2).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, p, ContinuousLinearMap.proj_apply,
      hx1, hx3, hx4, smul_eq_mul]
    ring
  have hB : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦ (1 - x 0) * (γ₂₁ * Real.sin (x 3 + ψ) - γ₂₃ * Real.sin (x 4 - x 3)))
      (-(γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁)) • p 0 +
        (γ₂₁ * Real.cos (Δ₁ + ψ) + γ₂₃ * Real.cos (Δ₂ - Δ₁)) • p 3 +
        (-(γ₂₃ * Real.cos (Δ₂ - Δ₁))) • p 4) x₀ := by
    have h1 := (hasFDerivAt_const (1 : ℝ) x₀).fun_sub (hp 0)
    have h2 := (hsin21.const_mul γ₂₁).fun_sub (hsin23.const_mul γ₂₃)
    refine (h1.fun_mul h2).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, p, ContinuousLinearMap.proj_apply,
      hx0, hx3, hx4, smul_eq_mul]
    ring
  have hrow3 : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
          μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ x 3)
      ((γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁)) • p 0 +
        (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) • p 1 +
        (-γ₁₂ * Real.cos (Δ₁ - φ) - γ₂₁ * Real.cos (Δ₁ + ψ) - γ₂₃ * Real.cos (Δ₂ - Δ₁)) • p 3 +
        (-γ₁₃ * Real.cos Δ₂ + γ₂₃ * Real.cos (Δ₂ - Δ₁)) • p 4) x₀ := by
    change HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        μ - (1 - x 1) * (γ₁₂ * Real.sin (x 3 - φ) + γ₁₃ * Real.sin (x 4)) -
          (1 - x 0) * (γ₂₁ * Real.sin (x 3 + ψ) - γ₂₃ * Real.sin (x 4 - x 3))) _ x₀
    refine (((hasFDerivAt_const μ x₀).fun_sub hA).fun_sub hB).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, p,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hrow4 : HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
          μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ x 4)
      ((γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) • p 1 +
        (-γ₁₂ * Real.cos (Δ₁ - φ) + γ₃₂ * Real.cos (Δ₂ - Δ₁)) • p 3 +
        (-γ₁₃ * Real.cos Δ₂ - γ₃₁ * Real.cos Δ₂ - γ₃₂ * Real.cos (Δ₂ - Δ₁)) • p 4) x₀ := by
    change HasFDerivAt
      (fun x : Fin 5 → ℝ ↦
        ν - (1 - x 1) * (γ₁₂ * Real.sin (x 3 - φ) + γ₁₃ * Real.sin (x 4)) -
          γ₃₁ * Real.sin (x 4) - γ₃₂ * Real.sin (x 4 - x 3)) _ x₀
    refine ((((hasFDerivAt_const ν x₀).fun_sub hA).fun_sub (hsin13.const_mul γ₃₁)).fun_sub
      (hsin23.const_mul γ₃₂)).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, p,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  let φrow : Fin 5 → ((Fin 5 → ℝ) →L[ℝ] ℝ) :=
    ![(-x₁) • p 0,
      r₂ • p 1,
      ((r₃Max - r₃) * P₃ * (1 - P₃ / K₃) + (x₃ - x₃Min) * P₃) • p 0 +
        (-(x₃Max - x₃) * P₃) • p 1 + (r₃ * (1 - 2 * P₃ / K₃) - x₃) • p 2,
      (γ₂₁ * Real.sin (Δ₁ + ψ) - γ₂₃ * Real.sin (Δ₂ - Δ₁)) • p 0 +
        (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) • p 1 +
        (-γ₁₂ * Real.cos (Δ₁ - φ) - γ₂₁ * Real.cos (Δ₁ + ψ) - γ₂₃ * Real.cos (Δ₂ - Δ₁)) • p 3 +
        (-γ₁₃ * Real.cos Δ₂ + γ₂₃ * Real.cos (Δ₂ - Δ₁)) • p 4,
      (γ₁₂ * Real.sin (Δ₁ - φ) + γ₁₃ * Real.sin Δ₂) • p 1 +
        (-γ₁₂ * Real.cos (Δ₁ - φ) + γ₃₂ * Real.cos (Δ₂ - Δ₁)) • p 3 +
        (-γ₁₃ * Real.cos Δ₂ - γ₃₁ * Real.cos Δ₂ - γ₃₂ * Real.cos (Δ₂ - Δ₁)) • p 4]
  have hpi : HasFDerivAt
      (threePopReducedVecField r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
        μ ν φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂)
      (ContinuousLinearMap.pi φrow) x₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hrow0
    · exact hrow1
    · exact hrow2
    · exact hrow3
    · exact hrow4
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_)
  fin_cases i <;>
    simp [φrow, threePopFP₁Jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five, p, P₃]

private lemma aeval_charpoly_eq_zero_of_row_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ι) (c : ℝ) (hrow : ∀ j, M k j = if j = k then c else 0) :
    aeval (c : ℂ) M.charpoly = 0 := by
  let e : ι → ℂ := Pi.single k (1 : ℂ)
  have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h0 k)
  have hmv : ((Mᵀ).map (algebraMap ℝ ℂ)) *ᵥ e = (c : ℂ) • e := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, hrow i,
      e, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hik : i = k
    · subst hik
      simp
    · simp [hik]
  have hzero : (Matrix.scalar ι (c : ℂ) - (Mᵀ).map (algebraMap ℝ ℂ)) *ᵥ e = 0 := by
    rw [Matrix.sub_mulVec, hmv]
    ext i
    simp [Matrix.scalar_apply]
  have hdet : (Matrix.scalar ι (c : ℂ) - (Mᵀ).map (algebraMap ℝ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, hzero⟩
  have hchar : aeval (c : ℂ) (Mᵀ).charpoly = 0 := by
    have hmap :
        aeval (c : ℂ) (Mᵀ).charpoly = ((Mᵀ).map (algebraMap ℝ ℂ)).charpoly.eval (c : ℂ) := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [hmap, Matrix.eval_charpoly]
    exact hdet
  rwa [Matrix.charpoly_transpose] at hchar

/-- Red's intrinsic growth rate `r₂` is always an eigenvalue of `threePopFP₁Jacobian`
(`main.tex` line 407). -/
theorem aeval_r2_charpoly_threePopFP₁Jacobian
    (r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ) :
    aeval (r₂ : ℂ)
      (threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ
        γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂).charpoly = 0 := by
  refine aeval_charpoly_eq_zero_of_row_eq_single _ (1 : Fin 5) r₂ fun j ↦ ?_
  fin_cases j <;> simp [threePopFP₁Jacobian]

/-- Blue's withdrawal rate `-x₁` is always an eigenvalue of `threePopFP₁Jacobian`. -/
theorem aeval_neg_x1_charpoly_threePopFP₁Jacobian
    (r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ) :
    aeval (-x₁ : ℂ)
      (threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ
        γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂).charpoly = 0 := by
  rw [← Complex.ofReal_neg]
  refine aeval_charpoly_eq_zero_of_row_eq_single _ (0 : Fin 5) (-x₁) fun j ↦ ?_
  fin_cases j <;> simp [threePopFP₁Jacobian]

/-- **Perpetual instability of Blue victory `FP₁`** (`main.tex` line 407): for every positive Red
growth rate `r₂ > 0`, `threePopFP₁Jacobian` fails to be Hurwitz stable. -/
theorem not_isHurwitzStable_threePopFP₁Jacobian
    {r₂ : ℝ} (hr₂ : 0 < r₂)
    (r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂ : ℝ) :
    ¬ (threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ
        γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂).IsHurwitzStable := by
  intro hstab
  have hre : ((r₂ : ℂ)).re < 0 :=
    Matrix.isHurwitzStable_iff.mp hstab (r₂ : ℂ)
      (aeval_r2_charpoly_threePopFP₁Jacobian r₂ r₃ r₃Max x₁ x₃ x₃Min x₃Max K₃ φ ψ
        γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ Δ₁ Δ₂)
  simp only [Complex.ofReal_re] at hre
  linarith

/-- Functional extinction threshold $P_D = 10^{-4}$ below which a depleted population is treated as
defeated (`main.tex` line 411). -/
noncomputable def functionalExtinctionThreshold : ℝ := 1 / 10000

/-- **Section 5 benchmark witness** (`main.tex` lines 363–364, 405–411): on the concrete `Fin 21`
three-population network `threePopCombinedGraph blueTreeGraph G₂ greenRingGraph` with exact
cross-coupling normalisation $\xi_{ab} = N_a / d_T^{(ab)}$ (so every $\gamma_{ab} = 1$) and the
exact Section 5 parameters (`r₁ = 3, r₂ = 2.5, r₃ = 1, α = 2, τ = 1, x₁ = 0.25, x₃ = 0.25,
β₁Min = 0.1, x₃Min = 0.125, x₃Max = 0.5, r₃Max = 1.5, K₁ = K₂ = K₃ = 10, β₂ = 0.2, ψ = 0,
ν = -0.25`, with `β₁ = 7.5, φ = 0, μ = 0`), Green is non-competing, `FP₁` has `P₃* = 7.5`,
`Δ₁* = 0`, `Δ₂* = Real.arcsin (-1 / 12)`, satisfies the exact equilibrium and `HasFDerivAt`
equations, has positive eigenvalue `5 / 2`, and is not Hurwitz stable. -/
theorem section5_benchmark_fp₁_witness (G₂ : SimpleGraph (Fin 21)) :
    let G := threePopCombinedGraph blueTreeGraph G₂ greenRingGraph
    let γ₁₂ := threeEffCoupling G threeEmb₁ threeEmb₂ (21 / 16)
    let γ₁₃ := threeEffCoupling G threeEmb₁ threeEmb₃ (21 / 5)
    let γ₂₁ := threeEffCoupling G threeEmb₂ threeEmb₁ (21 / 16)
    let γ₂₃ := threeEffCoupling G threeEmb₂ threeEmb₃ (21 / 16)
    let γ₃₁ := threeEffCoupling G threeEmb₃ threeEmb₁ (21 / 5)
    let γ₃₂ := threeEffCoupling G threeEmb₃ threeEmb₂ (21 / 16)
    let Δ₂ := Real.arcsin (-1 / 12)
    let fp₁ := threePopFP₁ 10 1 (1 / 4) 0 Δ₂
    let J := threePopFP₁Jacobian (5 / 2) 1 (3 / 2) (1 / 4) (1 / 4) (1 / 8) (1 / 2) 10
      0 0 γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ 0 Δ₂
    blueTreeGraph.IsTree ∧
      (∀ v : Fin 21, greenRingGraph.degree v = 6) ∧
      γ₁₂ = 1 ∧ γ₁₃ = 1 ∧ γ₂₁ = 1 ∧ γ₂₃ = 1 ∧ γ₃₁ = 1 ∧ γ₃₂ = 1 ∧
      fp₁ 2 = 15 / 2 ∧
      (0 : ℝ) < functionalExtinctionThreshold ∧
      IsNonCompetingPop (threePopCompetitionFn (15 / 2) (1 / 10) (1 / 5) 1)
        ![fp₁ 0, fp₁ 1, fp₁ 2] 2 ∧
      threePopReducedVecField 3 (5 / 2) 1 (3 / 2) 2 (15 / 2) (1 / 10) (1 / 5) 1
        (1 / 4) (1 / 4) (1 / 8) (1 / 2) 10 10 10 0 (-1 / 4) 0 0
        γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂ fp₁ = 0 ∧
      HasFDerivAt
        (threePopReducedVecField 3 (5 / 2) 1 (3 / 2) 2 (15 / 2) (1 / 10) (1 / 5) 1
          (1 / 4) (1 / 4) (1 / 8) (1 / 2) 10 10 10 0 (-1 / 4) 0 0
          γ₁₂ γ₁₃ γ₂₁ γ₂₃ γ₃₁ γ₃₂)
        (LinearMap.toContinuousLinearMap J.mulVecLin) fp₁ ∧
      aeval (5 / 2 : ℂ) J.charpoly = 0 ∧
      ¬ J.IsHurwitzStable := by
  dsimp only
  have h12 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₁ threeEmb₂ (21 / 16) = 1 := by
    rw [threeEffCoupling, threePopCombinedGraph_totalCrossDeg₁₂]
    norm_num
  have h13 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₁ threeEmb₃ (21 / 5) = 1 := by
    rw [threeEffCoupling, threePopCombinedGraph_totalCrossDeg₁₃]
    norm_num
  have h21 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₂ threeEmb₁ (21 / 16) = 1 := by
    rw [threeEffCoupling, threeTotalCrossDeg_symm, threePopCombinedGraph_totalCrossDeg₁₂]
    norm_num
  have h23 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₂ threeEmb₃ (21 / 16) = 1 := by
    rw [threeEffCoupling, threePopCombinedGraph_totalCrossDeg₂₃]
    norm_num
  have h31 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₃ threeEmb₁ (21 / 5) = 1 := by
    rw [threeEffCoupling, threeTotalCrossDeg_symm, threePopCombinedGraph_totalCrossDeg₁₃]
    norm_num
  have h32 : threeEffCoupling (threePopCombinedGraph blueTreeGraph G₂ greenRingGraph)
      threeEmb₃ threeEmb₂ (21 / 16) = 1 := by
    rw [threeEffCoupling, threeTotalCrossDeg_symm, threePopCombinedGraph_totalCrossDeg₂₃]
    norm_num
  have hsin : Real.sin (Real.arcsin (-1 / 12)) = -1 / 12 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hΔ₁ : threeClusterCentroidDiff₁RHS 0 0 0 1 1 1 1 0 0 0 (Real.arcsin (-1 / 12)) = 0 := by
    simp [threeClusterCentroidDiff₁RHS, hsin]
  have hΔ₂ : threeClusterCentroidDiff₂RHS (-1 / 4) 0 1 1 1 1 0 0 (Real.arcsin (-1 / 12)) = 0 := by
    simp only [threeClusterCentroidDiff₂RHS, sub_zero, Real.sin_zero, hsin]
    norm_num
  refine ⟨blueTreeGraph_isTree, greenRingGraph_isRegular, h12, h13, h21, h23, h31, h32,
    by simp [threePopFP₁]; norm_num, by norm_num [functionalExtinctionThreshold],
    threePopCompetitionFn_isNonCompetingPop_green _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [h12, h13, h21, h23, h31, h32]
    exact threePopReducedVecField_fp₁_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ one_ne_zero hΔ₁ hΔ₂
  · exact hasFDerivAt_threePopReducedVecField_fp₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ (by norm_num)
  · rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact aeval_r2_charpoly_threePopFP₁Jacobian _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact not_isHurwitzStable_threePopFP₁Jacobian (by norm_num) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Papers.arxiv_2212_07029
