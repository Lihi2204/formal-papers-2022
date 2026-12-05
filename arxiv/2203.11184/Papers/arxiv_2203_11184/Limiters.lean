module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.DGSEMOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7: A Posteriori Positivity and Maximum-Principle Limiters

Formalization of Section 7 (`sec: chap 5 a posterioiri limiters`, eqs. (90)–(93)) of Abgrall, Rai,
Renac (`arXiv:2203.11184`) under standard Lean axioms:
- Linear nodal scaling operator around cell averages (`scaleLimitNodal`, `scaleLimitScalar`),
  cell-average conservation (`cellAverage_scaleLimitNodal`, `cellAverage_scaleLimitScalar`), and
  convex-combination form (`scaleLimitNodal_eq_convexComb`).
- Stage 1: Mixture density positivity limiter (`rhoMin`, `thetaDensity`, `limitDensity`,
  eq. `eqn: chap 5 limiter_density`), proving `0 ≤ θ^ρ ≤ 1` and `ε ≤ ρ̃^{ij}` for both
  density-only and full-state scaling (`limitDensity_ge_eps`, `scaleLimitNodal_density_ge_eps`).
- Stage 2: EOS parameter `(Γ, Π)` discrete maximum principle limiters (`thetaScalarBounds`,
  `mixtureGammaBounds`, `mixturePiBounds`, `limitEOSParams`, eq. `eqn: chap 5 limiter_gamma`),
  proving `m_Γ ≤ Γ̃^{ij} ≤ M_Γ`, `m_Π ≤ Π̃^{ij} ≤ M_Π`, and inclusion of pure-phase convex
  combinations (`mixtureEOSParams_mem_bounds`).
- Stage 3: Mixture internal energy positivity limiter (`thetaInternalEnergy`,
  `limitInternalEnergy`, eqs. `eqn: chap 5 limiter_internal_nrj`–`eqn: chap 5 internal_nrj_theta`),
  proving `p_∞(Ũ^{ij}) + ε ≤ ρe(Ũ^{ij})` via concavity of `ρe` (`concaveOn_internalEnergyDensity`).
- Combined 3-stage limiter (`applyAllLimiters`), proving preservation of cell averages,
  invariance of `Ω_GM` (`Admissible`), and discrete maximum principles for `(Γ, Π)`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

/-! ### Section 7.1: Linear Scaling Operator and Cell-Average Conservation -/

/-- Linear nodal scaling of vector-valued DOFs around the element cell average
(Section 7, `main.tex:1644`). -/
def scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  θ • (U i j - cellAverage w jac U) + cellAverage w jac U

lemma scaleLimitNodal_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    scaleLimitNodal w jac θ U =
      fun i j => θ • (U i j - cellAverage w jac U) + cellAverage w jac U := by rfl

lemma scaleLimitNodal_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    scaleLimitNodal w jac θ U i j =
      θ • (U i j - cellAverage w jac U) + cellAverage w jac U := by rfl

/-- Linear nodal scaling of a scalar field around its cell average. -/
def scaleLimitScalar {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (Y : Fin (P + 1) → Fin (P + 1) → ℝ) (i j : Fin (P + 1)) : ℝ :=
  θ * (Y i j - cellAverage w jac Y) + cellAverage w jac Y

lemma scaleLimitScalar_def {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ) (Y : Fin (P + 1) → Fin (P + 1) → ℝ) :
    scaleLimitScalar w jac θ Y =
      fun i j => θ * (Y i j - cellAverage w jac Y) + cellAverage w jac Y := by rfl

@[simp]
lemma scaleLimitScalar_apply {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (Y : Fin (P + 1) → Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    scaleLimitScalar w jac θ Y i j =
      θ * (Y i j - cellAverage w jac Y) + cellAverage w jac Y := by rfl

lemma cellAverage_add {P : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U V : Fin (P + 1) → Fin (P + 1) → E) :
    cellAverage w jac (fun i j => U i j + V i j) = cellAverage w jac U + cellAverage w jac V := by
  simp only [cellAverage_apply, smul_add, Finset.sum_add_distrib]

lemma cellAverage_sub {P : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U V : Fin (P + 1) → Fin (P + 1) → E) :
    cellAverage w jac (fun i j => U i j - V i j) = cellAverage w jac U - cellAverage w jac V := by
  simp only [cellAverage_apply, smul_sub, Finset.sum_sub_distrib]

lemma cellAverage_smul {P : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (c : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → E) :
    cellAverage w jac (fun i j => c • U i j) = c • cellAverage w jac U := by
  simp only [cellAverage_apply, smul_comm _ c, ← Finset.smul_sum]

lemma density_cellAverage {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    density (cellAverage w jac U) = cellAverage w jac (fun i j => density (U i j)) := by
  simp only [cellAverage_apply, density_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma momentum_cellAverage {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (k : Fin d) :
    momentum (cellAverage w jac U) k = cellAverage w jac (fun i j => momentum (U i j) k) := by
  simp only [cellAverage_apply, momentum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma totalEnergy_cellAverage {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    totalEnergy (cellAverage w jac U) = cellAverage w jac (fun i j => totalEnergy (U i j)) := by
  simp only [cellAverage_apply, totalEnergy_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma gammaParam_cellAverage {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    gammaParam (cellAverage w jac U) = cellAverage w jac (fun i j => gammaParam (U i j)) := by
  simp only [cellAverage_apply, gammaParam_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma piParam_cellAverage {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    piParam (cellAverage w jac U) = cellAverage w jac (fun i j => piParam (U i j)) := by
  simp only [cellAverage_apply, piParam_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Linear scaling around `cellAverage w jac U` preserves the cell average for every `θ : ℝ`
whenever `elementVolume w jac ≠ 0`. -/
theorem cellAverage_scaleLimitNodal {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    cellAverage w jac (scaleLimitNodal w jac θ U) = cellAverage w jac U := by
  simp only [scaleLimitNodal_def]
  rw [cellAverage_add, cellAverage_smul, cellAverage_sub, cellAverage_const hVol, sub_self,
    smul_zero, zero_add]

/-- Scalar linear scaling preserves the scalar cell average whenever `elementVolume w jac ≠ 0`. -/
theorem cellAverage_scaleLimitScalar {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0) (θ : ℝ)
    (Y : Fin (P + 1) → Fin (P + 1) → ℝ) :
    cellAverage w jac (scaleLimitScalar w jac θ Y) = cellAverage w jac Y := by
  simp only [scaleLimitScalar_def]
  have hsmul : cellAverage w jac (fun i j => θ * (Y i j - cellAverage w jac Y)) =
      θ • cellAverage w jac (fun i j => Y i j - cellAverage w jac Y) := by
    simpa only [smul_eq_mul] using
      cellAverage_smul w jac θ (fun i j => Y i j - cellAverage w jac Y)
  rw [cellAverage_add, hsmul, cellAverage_sub, cellAverage_const hVol, sub_self, smul_zero,
    zero_add]

/-- Convex-combination representation `θ • U^{ij} + (1 - θ) • ⟨U⟩_κ` of linear nodal scaling. -/
theorem scaleLimitNodal_eq_convexComb {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    scaleLimitNodal w jac θ U i j = θ • U i j + (1 - θ) • cellAverage w jac U := by
  rw [scaleLimitNodal_apply, smul_sub, sub_smul, one_smul]
  abel

theorem scaleLimitScalar_eq_convexComb {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (Y : Fin (P + 1) → Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    scaleLimitScalar w jac θ Y i j = θ * Y i j + (1 - θ) * cellAverage w jac Y := by
  rw [scaleLimitScalar_apply]
  ring

@[simp]
lemma density_scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    density (scaleLimitNodal w jac θ U i j) =
      θ * (density (U i j) - density (cellAverage w jac U)) + density (cellAverage w jac U) := by
  simp [scaleLimitNodal_apply]

@[simp]
lemma momentum_scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) (k : Fin d) :
    momentum (scaleLimitNodal w jac θ U i j) k =
      θ * (momentum (U i j) k - momentum (cellAverage w jac U) k) +
        momentum (cellAverage w jac U) k := by
  simp [scaleLimitNodal_apply]

@[simp]
lemma totalEnergy_scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    totalEnergy (scaleLimitNodal w jac θ U i j) =
      θ * (totalEnergy (U i j) - totalEnergy (cellAverage w jac U)) +
        totalEnergy (cellAverage w jac U) := by
  simp [scaleLimitNodal_apply]

@[simp]
lemma gammaParam_scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    gammaParam (scaleLimitNodal w jac θ U i j) =
      θ * (gammaParam (U i j) - gammaParam (cellAverage w jac U)) +
        gammaParam (cellAverage w jac U) := by
  simp [scaleLimitNodal_apply]

@[simp]
lemma piParam_scaleLimitNodal {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (θ : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    piParam (scaleLimitNodal w jac θ U i j) =
      θ * (piParam (U i j) - piParam (cellAverage w jac U)) +
        piParam (cellAverage w jac U) := by
  simp [scaleLimitNodal_apply]

/-! ### Section 7.2: Stage 1 — Mixture Density Positivity Limiter -/

/-- Element-wise minimum nodal density `ρ^{min}_κ = min_{0 ≤ i, j ≤ P} ρ^{ij}_κ`
(eq. `eqn: chap 5 limiter_density`). -/
def rhoMin {P d : ℕ} (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun ij : Fin (P + 1) × Fin (P + 1) => density (U ij.1 ij.2))

lemma rhoMin_def {P d : ℕ} (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    rhoMin U = Finset.univ.inf' Finset.univ_nonempty
      (fun ij : Fin (P + 1) × Fin (P + 1) => density (U ij.1 ij.2)) := by rfl

lemma rhoMin_le {P d : ℕ} (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : rhoMin U ≤ density (U i j) :=
  Finset.inf'_le (fun ij : Fin (P + 1) × Fin (P + 1) => density (U ij.1 ij.2))
    (Finset.mem_univ (i, j))

/-- Density positivity scaling factor `θ^ρ_κ = min((⟨ρ⟩_κ - ε) / (⟨ρ⟩_κ - ρ^{min}_κ), 1)`
with unit fallback when `⟨ρ⟩_κ ≤ ρ^{min}_κ` (eq. `eqn: chap 5 limiter_density`). -/
def thetaDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) : ℝ :=
  if density (cellAverage w jac U) ≤ rhoMin U then 1
  else min ((density (cellAverage w jac U) - ε) / (density (cellAverage w jac U) - rhoMin U)) 1

lemma thetaDensity_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    thetaDensity w jac ε U =
      if density (cellAverage w jac U) ≤ rhoMin U then 1
      else min ((density (cellAverage w jac U) - ε) /
        (density (cellAverage w jac U) - rhoMin U)) 1 := by rfl

/-- Stage 1 density positivity limiter updating `ρ^{ij}` via `θ^ρ_κ` while leaving
`(ρv, ρE, Γ, Π)` invariant (eq. `eqn: chap 5 limiter_density`). -/
def limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  let θ := thetaDensity w jac ε U
  let ρAvg := density (cellAverage w jac U)
  mkState (θ * (density (U i j) - ρAvg) + ρAvg)
    (momentum (U i j)) (totalEnergy (U i j)) (gammaParam (U i j)) (piParam (U i j))

lemma limitDensity_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    limitDensity w jac ε U = fun i j =>
      mkState (thetaDensity w jac ε U * (density (U i j) - density (cellAverage w jac U)) +
          density (cellAverage w jac U))
        (momentum (U i j)) (totalEnergy (U i j)) (gammaParam (U i j)) (piParam (U i j)) := by rfl

lemma limitDensity_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    limitDensity w jac ε U i j =
      mkState (thetaDensity w jac ε U * (density (U i j) - density (cellAverage w jac U)) +
          density (cellAverage w jac U))
        (momentum (U i j)) (totalEnergy (U i j)) (gammaParam (U i j)) (piParam (U i j)) := by rfl

@[simp]
lemma density_limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    density (limitDensity w jac ε U i j) =
      thetaDensity w jac ε U * (density (U i j) - density (cellAverage w jac U)) +
        density (cellAverage w jac U) := by simp [limitDensity_apply]

@[simp]
lemma momentum_limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) (k : Fin d) :
    momentum (limitDensity w jac ε U i j) k = momentum (U i j) k := by simp [limitDensity_apply]

@[simp]
lemma totalEnergy_limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    totalEnergy (limitDensity w jac ε U i j) = totalEnergy (U i j) := by simp [limitDensity_apply]

@[simp]
lemma gammaParam_limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    gammaParam (limitDensity w jac ε U i j) = gammaParam (U i j) := by simp [limitDensity_apply]

@[simp]
lemma piParam_limitDensity {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    piParam (limitDensity w jac ε U i j) = piParam (U i j) := by simp [limitDensity_apply]

/-- Whenever `ε ≤ ⟨ρ⟩_κ`, the density limiter coefficient satisfies `0 ≤ θ^ρ_κ ≤ 1`. -/
theorem thetaDensity_nonneg_le_one {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hAvg : ε ≤ density (cellAverage w jac U)) :
    0 ≤ thetaDensity w jac ε U ∧ thetaDensity w jac ε U ≤ 1 := by
  rw [thetaDensity_def]
  split_ifs with hle
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at hle
    exact ⟨le_min (div_nonneg (sub_nonneg.mpr hAvg) (sub_pos.mpr hle).le) zero_le_one,
      min_le_right _ _⟩

/-- Stage 1 guarantees `ε ≤ ρ̃^{ij}` at every quadrature node whenever `ε ≤ ⟨ρ⟩_κ`. -/
theorem limitDensity_ge_eps {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hAvg : ε ≤ density (cellAverage w jac U)) (i j : Fin (P + 1)) :
    ε ≤ density (limitDensity w jac ε U i j) := by
  rw [density_limitDensity, thetaDensity_def]
  have hmin : rhoMin U ≤ density (U i j) := rhoMin_le U i j
  split_ifs with hle
  · linarith
  · push Not at hle
    have hden : 0 < density (cellAverage w jac U) - rhoMin U := sub_pos.mpr hle
    set r := min ((density (cellAverage w jac U) - ε) /
      (density (cellAverage w jac U) - rhoMin U)) 1
    have hr0 : 0 ≤ r := le_min (div_nonneg (sub_nonneg.mpr hAvg) hden.le) zero_le_one
    have hp1 : r * (density (cellAverage w jac U) - density (U i j)) ≤
        r * (density (cellAverage w jac U) - rhoMin U) :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    have hp2 : r * (density (cellAverage w jac U) - rhoMin U) ≤ density (cellAverage w jac U) - ε :=
      (le_div_iff₀ hden).mp (min_le_left _ _)
    linarith

/-- Full-state linear scaling with `thetaDensity` also achieves `ε ≤ ρ̃^{ij}` at every node. -/
theorem scaleLimitNodal_density_ge_eps {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hAvg : ε ≤ density (cellAverage w jac U)) (i j : Fin (P + 1)) :
    ε ≤ density (scaleLimitNodal w jac (thetaDensity w jac ε U) U i j) := by
  rw [density_scaleLimitNodal, ← density_limitDensity]
  exact limitDensity_ge_eps hAvg i j

/-- `limitDensity` conserves the full state cell average when `elementVolume w jac ≠ 0`. -/
theorem cellAverage_limitDensity {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    cellAverage w jac (limitDensity w jac ε U) = cellAverage w jac U := by
  apply state_ext
  · rw [density_cellAverage, density_cellAverage]
    have hscale : (fun i j => density (limitDensity w jac ε U i j)) =
        scaleLimitScalar w jac (thetaDensity w jac ε U) (fun i j => density (U i j)) := by
      ext i j
      rw [density_limitDensity, scaleLimitScalar_apply, density_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]
  · ext k; simp [momentum_cellAverage]
  · simp [totalEnergy_cellAverage]
  · simp [gammaParam_cellAverage]
  · simp [piParam_cellAverage]

/-! ### Section 7.3: Stage 2 — EOS Parameter `(Γ, Π)` Maximum-Principle Limiters -/

/-- Element-wise minimum of a scalar nodal field `Y^{min}_κ = min_{0 ≤ i, j ≤ P} Y^{ij}_κ`. -/
def scalarMin {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2)

/-- Element-wise maximum of a scalar nodal field `Y^{max}_κ = max_{0 ≤ i, j ≤ P} Y^{ij}_κ`. -/
def scalarMax {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2)

lemma scalarMin_def {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) :
    scalarMin Y = Finset.univ.inf' Finset.univ_nonempty
      (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2) := by rfl

lemma scalarMax_def {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) :
    scalarMax Y = Finset.univ.sup' Finset.univ_nonempty
      (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2) := by rfl

lemma scalarMin_le {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    scalarMin Y ≤ Y i j :=
  Finset.inf'_le (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2) (Finset.mem_univ (i, j))

lemma le_scalarMax {P : ℕ} (Y : Fin (P + 1) → Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    Y i j ≤ scalarMax Y :=
  Finset.le_sup' (fun ij : Fin (P + 1) × Fin (P + 1) => Y ij.1 ij.2) (Finset.mem_univ (i, j))

/-- Discrete maximum-principle scaling factor
`θ^Y_κ = min((⟨Y⟩_κ - m_Y) / (⟨Y⟩_κ - Y^{min}_κ), (M_Y - ⟨Y⟩_κ) / (Y^{max}_κ - ⟨Y⟩_κ), 1)`
with safe `1` fallbacks when `⟨Y⟩_κ ≤ Y^{min}_κ` or `Y^{max}_κ ≤ ⟨Y⟩_κ`
(eq. `eqn: chap 5 limiter_gamma`). -/
def thetaScalarBounds (yAvg yMin yMax mY MY : ℝ) : ℝ :=
  min (if yAvg ≤ yMin then 1 else (yAvg - mY) / (yAvg - yMin))
    (min (if yMax ≤ yAvg then 1 else (MY - yAvg) / (yMax - yAvg)) 1)

lemma thetaScalarBounds_def (yAvg yMin yMax mY MY : ℝ) :
    thetaScalarBounds yAvg yMin yMax mY MY =
      min (if yAvg ≤ yMin then 1 else (yAvg - mY) / (yAvg - yMin))
        (min (if yMax ≤ yAvg then 1 else (MY - yAvg) / (yMax - yAvg)) 1) := by rfl

/-- Pure-phase bounds `(m_Γ, M_Γ)` for `Γ = 1 / (γ - 1)` (`main.tex:1662`). -/
def mixtureGammaBounds {n_s : ℕ} (hn : 0 < n_s) (γ : Fin n_s → ℝ) : ℝ × ℝ :=
  have : Nonempty (Fin n_s) := Fin.pos_iff_nonempty.mp hn
  (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n_s => 1 / (γ i - 1)),
   Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n_s => 1 / (γ i - 1)))

/-- Pure-phase bounds `(m_Π, M_Π)` for `Π = γ p_∞ / (γ - 1)` (`main.tex:1663`). -/
def mixturePiBounds {n_s : ℕ} (hn : 0 < n_s) (γ pInfi : Fin n_s → ℝ) : ℝ × ℝ :=
  have : Nonempty (Fin n_s) := Fin.pos_iff_nonempty.mp hn
  (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n_s => γ i * pInfi i / (γ i - 1)),
   Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n_s => γ i * pInfi i / (γ i - 1)))

lemma mixtureGammaBounds_def {n_s : ℕ} (hn : 0 < n_s) (γ : Fin n_s → ℝ) :
    mixtureGammaBounds hn γ =
      have : Nonempty (Fin n_s) := Fin.pos_iff_nonempty.mp hn
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n_s => 1 / (γ i - 1)),
       Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n_s => 1 / (γ i - 1))) := by rfl

lemma mixturePiBounds_def {n_s : ℕ} (hn : 0 < n_s) (γ pInfi : Fin n_s → ℝ) :
    mixturePiBounds hn γ pInfi =
      have : Nonempty (Fin n_s) := Fin.pos_iff_nonempty.mp hn
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n_s => γ i * pInfi i / (γ i - 1)),
       Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n_s => γ i * pInfi i / (γ i - 1))) := by
         rfl

/-- Stage 2 EOS parameter limiter scaling `Γ` and `Π` into `[m_Γ, M_Γ]` and `[m_Π, M_Π]` while
keeping `(ρ, ρv, ρE)` unchanged (eq. `eqn: chap 5 limiter_gamma`). -/
def limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  let ΓField : Fin (P + 1) → Fin (P + 1) → ℝ := fun a b => gammaParam (U a b)
  let piField : Fin (P + 1) → Fin (P + 1) → ℝ := fun a b => piParam (U a b)
  let ΓAvg := gammaParam (cellAverage w jac U)
  let piAvg := piParam (cellAverage w jac U)
  let θΓ := thetaScalarBounds ΓAvg (scalarMin ΓField) (scalarMax ΓField) mΓ MΓ
  let θPi := thetaScalarBounds piAvg (scalarMin piField) (scalarMax piField) mPi MPi
  mkState (density (U i j)) (momentum (U i j)) (totalEnergy (U i j))
    (θΓ * (gammaParam (U i j) - ΓAvg) + ΓAvg)
    (θPi * (piParam (U i j) - piAvg) + piAvg)

lemma limitEOSParams_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    limitEOSParams w jac mΓ MΓ mPi MPi U = fun i j =>
      let ΓField : Fin (P + 1) → Fin (P + 1) → ℝ := fun a b => gammaParam (U a b)
      let piField : Fin (P + 1) → Fin (P + 1) → ℝ := fun a b => piParam (U a b)
      let ΓAvg := gammaParam (cellAverage w jac U)
      let piAvg := piParam (cellAverage w jac U)
      let θΓ := thetaScalarBounds ΓAvg (scalarMin ΓField) (scalarMax ΓField) mΓ MΓ
      let θPi := thetaScalarBounds piAvg (scalarMin piField) (scalarMax piField) mPi MPi
      mkState (density (U i j)) (momentum (U i j)) (totalEnergy (U i j))
        (θΓ * (gammaParam (U i j) - ΓAvg) + ΓAvg)
        (θPi * (piParam (U i j) - piAvg) + piAvg) := by rfl

lemma limitEOSParams_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    limitEOSParams w jac mΓ MΓ mPi MPi U i j =
      mkState (density (U i j)) (momentum (U i j)) (totalEnergy (U i j))
        (thetaScalarBounds (gammaParam (cellAverage w jac U))
            (scalarMin (fun a b => gammaParam (U a b)))
            (scalarMax (fun a b => gammaParam (U a b))) mΓ MΓ *
          (gammaParam (U i j) - gammaParam (cellAverage w jac U)) +
          gammaParam (cellAverage w jac U))
        (thetaScalarBounds (piParam (cellAverage w jac U))
            (scalarMin (fun a b => piParam (U a b)))
            (scalarMax (fun a b => piParam (U a b))) mPi MPi *
          (piParam (U i j) - piParam (cellAverage w jac U)) +
          piParam (cellAverage w jac U)) := by rfl

@[simp]
lemma density_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    density (limitEOSParams w jac mΓ MΓ mPi MPi U i j) = density (U i j) := by
  simp [limitEOSParams_apply]

@[simp]
lemma momentum_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) (k : Fin d) :
    momentum (limitEOSParams w jac mΓ MΓ mPi MPi U i j) k = momentum (U i j) k := by
  simp [limitEOSParams_apply]

@[simp]
lemma totalEnergy_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    totalEnergy (limitEOSParams w jac mΓ MΓ mPi MPi U i j) = totalEnergy (U i j) := by
  simp [limitEOSParams_apply]

@[simp]
lemma gammaParam_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    gammaParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) =
      thetaScalarBounds (gammaParam (cellAverage w jac U))
        (scalarMin (fun a b => gammaParam (U a b)))
        (scalarMax (fun a b => gammaParam (U a b))) mΓ MΓ *
        (gammaParam (U i j) - gammaParam (cellAverage w jac U)) +
        gammaParam (cellAverage w jac U) := by
  simp [limitEOSParams_apply]

@[simp]
lemma piParam_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    piParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) =
      thetaScalarBounds (piParam (cellAverage w jac U))
        (scalarMin (fun a b => piParam (U a b)))
        (scalarMax (fun a b => piParam (U a b))) mPi MPi *
        (piParam (U i j) - piParam (cellAverage w jac U)) +
        piParam (cellAverage w jac U) := by
  simp [limitEOSParams_apply]

@[simp]
lemma internalEnergyDensity_limitEOSParams {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    internalEnergyDensity (limitEOSParams w jac mΓ MΓ mPi MPi U i j) =
      internalEnergyDensity (U i j) := by
  simp only [internalEnergyDensity_def, density_limitEOSParams, momentum_limitEOSParams,
    totalEnergy_limitEOSParams]

/-- Whenever `mY ≤ yAvg ≤ MY`, the discrete maximum-principle coefficient satisfies
`0 ≤ thetaScalarBounds yAvg yMin yMax mY MY ≤ 1`. -/
theorem thetaScalarBounds_nonneg_le_one {yAvg yMin yMax mY MY : ℝ}
    (hm : mY ≤ yAvg) (hM : yAvg ≤ MY) :
    0 ≤ thetaScalarBounds yAvg yMin yMax mY MY ∧
      thetaScalarBounds yAvg yMin yMax mY MY ≤ 1 := by
  rw [thetaScalarBounds_def]
  have h1 : 0 ≤ if yAvg ≤ yMin then 1 else (yAvg - mY) / (yAvg - yMin) := by
    split_ifs with hle
    · exact zero_le_one
    · push Not at hle
      exact div_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr hle).le
  have h2 : 0 ≤ if yMax ≤ yAvg then 1 else (MY - yAvg) / (yMax - yAvg) := by
    split_ifs with hle
    · exact zero_le_one
    · push Not at hle
      exact div_nonneg (sub_nonneg.mpr hM) (sub_pos.mpr hle).le
  exact ⟨le_min h1 (le_min h2 zero_le_one), le_trans (min_le_right _ _) (min_le_right _ _)⟩

/-- Any value `y ∈ [yMin, yMax]` scaled around `yAvg ∈ [mY, MY]` by `thetaScalarBounds` lands in
`[mY, MY]`. -/
theorem scalar_scale_mem_bounds {y yAvg yMin yMax mY MY : ℝ}
    (hm : mY ≤ yAvg) (hM : yAvg ≤ MY) (hyMin : yMin ≤ y) (hyMax : y ≤ yMax) :
    let θ := thetaScalarBounds yAvg yMin yMax mY MY
    mY ≤ θ * (y - yAvg) + yAvg ∧ θ * (y - yAvg) + yAvg ≤ MY := by
  dsimp only
  have ⟨hθ0, _⟩ := thetaScalarBounds_nonneg_le_one (yMin := yMin) (yMax := yMax) hm hM
  set θ := thetaScalarBounds yAvg yMin yMax mY MY
  constructor
  · have hθLow : θ ≤ if yAvg ≤ yMin then 1 else (yAvg - mY) / (yAvg - yMin) := min_le_left _ _
    split_ifs at hθLow with hle
    · have : 0 ≤ θ * (y - yAvg) := mul_nonneg hθ0 (by linarith)
      linarith
    · push Not at hle
      have hden : 0 < yAvg - yMin := sub_pos.mpr hle
      have hp1 : θ * (yAvg - y) ≤ θ * (yAvg - yMin) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ0
      have hp2 : θ * (yAvg - yMin) ≤ yAvg - mY := (le_div_iff₀ hden).mp hθLow
      linarith
  · have hθHigh : θ ≤ if yMax ≤ yAvg then 1 else (MY - yAvg) / (yMax - yAvg) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    split_ifs at hθHigh with hle
    · have : θ * (y - yAvg) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith)
      linarith
    · push Not at hle
      have hden : 0 < yMax - yAvg := sub_pos.mpr hle
      have hp1 : θ * (y - yAvg) ≤ θ * (yMax - yAvg) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ0
      have hp2 : θ * (yMax - yAvg) ≤ MY - yAvg := (le_div_iff₀ hden).mp hθHigh
      linarith

/-- Stage 2 enforces `m_Γ ≤ Γ̃^{ij} ≤ M_Γ` at every quadrature node (`main.tex:1679`). -/
theorem limitEOSParams_gamma_bounds {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (mΓ MΓ mPi MPi : ℝ)
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hmΓ : mΓ ≤ gammaParam (cellAverage w jac U))
    (hMΓ : gammaParam (cellAverage w jac U) ≤ MΓ) (i j : Fin (P + 1)) :
    mΓ ≤ gammaParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) ∧
      gammaParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) ≤ MΓ := by
  rw [gammaParam_limitEOSParams]
  exact scalar_scale_mem_bounds hmΓ hMΓ
    (scalarMin_le (fun a b => gammaParam (U a b)) i j)
    (le_scalarMax (fun a b => gammaParam (U a b)) i j)

/-- Stage 2 enforces `m_Π ≤ Π̃^{ij} ≤ M_Π` at every quadrature node (`main.tex:1679`). -/
theorem limitEOSParams_pi_bounds {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (mΓ MΓ mPi MPi : ℝ)
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hmPi : mPi ≤ piParam (cellAverage w jac U))
    (hMPi : piParam (cellAverage w jac U) ≤ MPi) (i j : Fin (P + 1)) :
    mPi ≤ piParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) ∧
      piParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j) ≤ MPi := by
  rw [piParam_limitEOSParams]
  exact scalar_scale_mem_bounds hmPi hMPi
    (scalarMin_le (fun a b => piParam (U a b)) i j)
    (le_scalarMax (fun a b => piParam (U a b)) i j)

/-- `limitEOSParams` conserves the full state cell average when `elementVolume w jac ≠ 0`. -/
theorem cellAverage_limitEOSParams {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0)
    (mΓ MΓ mPi MPi : ℝ) (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    cellAverage w jac (limitEOSParams w jac mΓ MΓ mPi MPi U) = cellAverage w jac U := by
  apply state_ext
  · simp [density_cellAverage]
  · ext k; simp [momentum_cellAverage]
  · simp [totalEnergy_cellAverage]
  · rw [gammaParam_cellAverage, gammaParam_cellAverage]
    have hscale : (fun i j => gammaParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j)) =
        scaleLimitScalar w jac
          (thetaScalarBounds (gammaParam (cellAverage w jac U))
            (scalarMin (fun a b => gammaParam (U a b)))
            (scalarMax (fun a b => gammaParam (U a b))) mΓ MΓ)
          (fun i j => gammaParam (U i j)) := by
      ext i j; rw [gammaParam_limitEOSParams, scaleLimitScalar_apply, gammaParam_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]
  · rw [piParam_cellAverage, piParam_cellAverage]
    have hscale : (fun i j => piParam (limitEOSParams w jac mΓ MΓ mPi MPi U i j)) =
        scaleLimitScalar w jac
          (thetaScalarBounds (piParam (cellAverage w jac U))
            (scalarMin (fun a b => piParam (U a b)))
            (scalarMax (fun a b => piParam (U a b))) mPi MPi)
          (fun i j => piParam (U i j)) := by
      ext i j; rw [piParam_limitEOSParams, scaleLimitScalar_apply, piParam_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]

/-- Any convex combination of pure-phase stiffened-gas parameters lies inside
`[m_Γ, M_Γ] × [m_Π, M_Π]` (`main.tex:1677`). -/
theorem mixtureEOSParams_mem_bounds {n_s : ℕ} (hn : 0 < n_s)
    {α γ pInfi : Fin n_s → ℝ} (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin n_s, α i = 1) :
    (mixtureGammaBounds hn γ).1 ≤ (mixtureEOSParams α γ pInfi).1 ∧
      (mixtureEOSParams α γ pInfi).1 ≤ (mixtureGammaBounds hn γ).2 ∧
      (mixturePiBounds hn γ pInfi).1 ≤ (mixtureEOSParams α γ pInfi).2 ∧
      (mixtureEOSParams α γ pInfi).2 ≤ (mixturePiBounds hn γ pInfi).2 := by
  have : Nonempty (Fin n_s) := Fin.pos_iff_nonempty.mp hn
  rw [mixtureGammaBounds_def, mixturePiBounds_def, mixtureEOSParams_def]
  dsimp only
  set fΓ : Fin n_s → ℝ := fun i => 1 / (γ i - 1)
  set fPi : Fin n_s → ℝ := fun i => γ i * pInfi i / (γ i - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le fΓ (Finset.mem_univ i)) (hα i)
    have h1 : ∑ i : Fin n_s, α i * Finset.univ.inf' Finset.univ_nonempty fΓ =
        Finset.univ.inf' Finset.univ_nonempty fΓ := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [h1] at h
    simpa only [fΓ, mul_one_div] using h
  · have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' fΓ (Finset.mem_univ i)) (hα i)
    have h1 : ∑ i : Fin n_s, α i * Finset.univ.sup' Finset.univ_nonempty fΓ =
        Finset.univ.sup' Finset.univ_nonempty fΓ := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [h1] at h
    simpa only [fΓ, mul_one_div] using h
  · have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le fPi (Finset.mem_univ i)) (hα i)
    have h1 : ∑ i : Fin n_s, α i * Finset.univ.inf' Finset.univ_nonempty fPi =
        Finset.univ.inf' Finset.univ_nonempty fPi := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [h1] at h
    simpa only [fPi, ← mul_div_assoc, mul_assoc] using h
  · have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' fPi (Finset.mem_univ i)) (hα i)
    have h1 : ∑ i : Fin n_s, α i * Finset.univ.sup' Finset.univ_nonempty fPi =
        Finset.univ.sup' Finset.univ_nonempty fPi := by rw [← Finset.sum_mul, hsum, one_mul]
    rw [h1] at h
    simpa only [fPi, ← mul_div_assoc, mul_assoc] using h

/-- Bounds `0 < m_Γ ≤ Γ` and `0 ≤ m_Π ≤ Π ≤ M_Π` imply `p_∞(u) ≤ M_Π / (m_Γ + 1)`. -/
theorem pInf_le_div_of_bounds {d : ℕ} {u : Fin (d + 4) → ℝ} {mΓ mPi MPi : ℝ}
    (hmΓ : 0 < mΓ) (hΓ : mΓ ≤ gammaParam u) (hmPi : 0 ≤ mPi) (hPi : mPi ≤ piParam u)
    (hMPi : piParam u ≤ MPi) : pInf u ≤ MPi / (mΓ + 1) := by
  rw [pInf_def, pInfOfParams_def]
  exact div_le_div₀ (le_trans (le_trans hmPi hPi) hMPi) hMPi (by linarith) (by linarith)

/-! ### Section 7.4: Stage 3 — Mixture Internal Energy Positivity Limiter -/

/-- Node-wise internal energy scaling ratio
`(ρe(⟨u⟩_κ) - p̃^{ij}_∞ - ε) / (ρe(⟨u⟩_κ) - ρe^{ij})` with safe `1` fallback when
`ρe(⟨u⟩_κ) ≤ ρe^{ij}` (eq. `eqn: chap 5 internal_nrj_theta`). -/
def thetaInternalEnergyNode {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) : ℝ :=
  let uAvg := cellAverage w jac U
  if internalEnergyDensity uAvg ≤ internalEnergyDensity (U i j) then 1
  else (internalEnergyDensity uAvg - pInf (U i j) - ε) /
    (internalEnergyDensity uAvg - internalEnergyDensity (U i j))

lemma thetaInternalEnergyNode_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    thetaInternalEnergyNode w jac ε U i j =
      let uAvg := cellAverage w jac U
      if internalEnergyDensity uAvg ≤ internalEnergyDensity (U i j) then 1
      else (internalEnergyDensity uAvg - pInf (U i j) - ε) /
        (internalEnergyDensity uAvg - internalEnergyDensity (U i j)) := by rfl

/-- Element-wide internal energy positivity coefficient `θ^{ρe}_κ`
(eq. `eqn: chap 5 internal_nrj_theta`). -/
def thetaInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) : ℝ :=
  min (Finset.univ.inf' Finset.univ_nonempty
    (fun ij : Fin (P + 1) × Fin (P + 1) => thetaInternalEnergyNode w jac ε U ij.1 ij.2)) 1

lemma thetaInternalEnergy_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    thetaInternalEnergy w jac ε U =
      min (Finset.univ.inf' Finset.univ_nonempty
        (fun ij : Fin (P + 1) × Fin (P + 1) => thetaInternalEnergyNode w jac ε U ij.1 ij.2)) 1 := by
  rfl

/-- Stage 3 internal energy positivity limiter scaling `(ρ, ρv, ρE)` around `⟨u⟩_κ` via
`θ^{ρe}_κ` while preserving `(Γ, Π)` (eq. `eqn: chap 5 limiter_internal_nrj`). -/
def limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  let θ := thetaInternalEnergy w jac ε U
  let uAvg := cellAverage w jac U
  mkState
    (θ * (density (U i j) - density uAvg) + density uAvg)
    (fun k => θ * (momentum (U i j) k - momentum uAvg k) + momentum uAvg k)
    (θ * (totalEnergy (U i j) - totalEnergy uAvg) + totalEnergy uAvg)
    (gammaParam (U i j)) (piParam (U i j))

lemma limitInternalEnergy_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    limitInternalEnergy w jac ε U = fun i j =>
      let θ := thetaInternalEnergy w jac ε U
      let uAvg := cellAverage w jac U
      mkState
        (θ * (density (U i j) - density uAvg) + density uAvg)
        (fun k => θ * (momentum (U i j) k - momentum uAvg k) + momentum uAvg k)
        (θ * (totalEnergy (U i j) - totalEnergy uAvg) + totalEnergy uAvg)
        (gammaParam (U i j)) (piParam (U i j)) := by rfl

lemma limitInternalEnergy_apply {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    limitInternalEnergy w jac ε U i j =
      mkState
        (thetaInternalEnergy w jac ε U * (density (U i j) - density (cellAverage w jac U)) +
          density (cellAverage w jac U))
        (fun k => thetaInternalEnergy w jac ε U *
          (momentum (U i j) k - momentum (cellAverage w jac U) k) +
          momentum (cellAverage w jac U) k)
        (thetaInternalEnergy w jac ε U *
          (totalEnergy (U i j) - totalEnergy (cellAverage w jac U)) +
          totalEnergy (cellAverage w jac U))
        (gammaParam (U i j)) (piParam (U i j)) := by rfl

@[simp]
lemma density_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    density (limitInternalEnergy w jac ε U i j) =
      thetaInternalEnergy w jac ε U * (density (U i j) - density (cellAverage w jac U)) +
        density (cellAverage w jac U) := by simp [limitInternalEnergy_apply]

@[simp]
lemma momentum_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) (k : Fin d) :
    momentum (limitInternalEnergy w jac ε U i j) k =
      thetaInternalEnergy w jac ε U * (momentum (U i j) k - momentum (cellAverage w jac U) k) +
        momentum (cellAverage w jac U) k := by simp [limitInternalEnergy_apply]

@[simp]
lemma totalEnergy_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    totalEnergy (limitInternalEnergy w jac ε U i j) =
      thetaInternalEnergy w jac ε U * (totalEnergy (U i j) - totalEnergy (cellAverage w jac U)) +
        totalEnergy (cellAverage w jac U) := by simp [limitInternalEnergy_apply]

@[simp]
lemma gammaParam_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    gammaParam (limitInternalEnergy w jac ε U i j) = gammaParam (U i j) := by
  simp [limitInternalEnergy_apply]

@[simp]
lemma piParam_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    piParam (limitInternalEnergy w jac ε U i j) = piParam (U i j) := by
  simp [limitInternalEnergy_apply]

@[simp]
lemma pInf_limitInternalEnergy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    pInf (limitInternalEnergy w jac ε U i j) = pInf (U i j) := by simp [pInf_def]

lemma internalEnergyDensity_limitInternalEnergy_eq {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (i j : Fin (P + 1)) :
    internalEnergyDensity (limitInternalEnergy w jac ε U i j) =
      internalEnergyDensity (scaleLimitNodal w jac (thetaInternalEnergy w jac ε U) U i j) := by
  simp only [internalEnergyDensity_def, density_limitInternalEnergy, momentum_limitInternalEnergy,
    totalEnergy_limitInternalEnergy, density_scaleLimitNodal, totalEnergy_scaleLimitNodal,
    momentum_scaleLimitNodal]

/-- Whenever `p_∞(U^{ij}) + ε ≤ ρe(⟨u⟩_κ)` at all nodes, `0 ≤ θ^{ρe}_κ ≤ 1`. -/
theorem thetaInternalEnergy_nonneg_le_one {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hAvg : ∀ i j, pInf (U i j) + ε ≤ internalEnergyDensity (cellAverage w jac U)) :
    0 ≤ thetaInternalEnergy w jac ε U ∧ thetaInternalEnergy w jac ε U ≤ 1 := by
  rw [thetaInternalEnergy_def]
  refine ⟨le_min ?_ zero_le_one, min_le_right _ _⟩
  rw [Finset.le_inf'_iff]
  intro ij _
  rw [thetaInternalEnergyNode_def]
  dsimp only
  split_ifs with hle
  · exact zero_le_one
  · push Not at hle
    exact div_nonneg (by linarith [hAvg ij.1 ij.2]) (sub_pos.mpr hle).le

/-- Jensen's inequality for internal energy density along a convex combination of positive-density
states (`concaveOn_internalEnergyDensity`). -/
theorem internalEnergyDensity_convexComb_ge {d : ℕ} {u₁ u₂ : Fin (d + 4) → ℝ}
    (hρ₁ : 0 < density u₁) (hρ₂ : 0 < density u₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * internalEnergyDensity u₁ + (1 - θ) * internalEnergyDensity u₂ ≤
      internalEnergyDensity (θ • u₁ + (1 - θ) • u₂) := by
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ hθ0 (sub_nonneg.mpr hθ1)
    (add_sub_cancel θ 1)
  simpa only [smul_eq_mul] using hconc

/-- Stage 3 guarantees `p_∞(Ũ^{ij}) + ε ≤ ρe(Ũ^{ij})` at every quadrature node (`main.tex:1677`). -/
theorem limitInternalEnergy_ge_pInf_add_eps {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hρNode : ∀ i j, 0 < density (U i j))
    (hρAvg : 0 < density (cellAverage w jac U))
    (hAvg : ∀ i j, pInf (U i j) + ε ≤ internalEnergyDensity (cellAverage w jac U))
    (i j : Fin (P + 1)) :
    pInf (limitInternalEnergy w jac ε U i j) + ε ≤
      internalEnergyDensity (limitInternalEnergy w jac ε U i j) := by
  rw [pInf_limitInternalEnergy, internalEnergyDensity_limitInternalEnergy_eq,
    scaleLimitNodal_eq_convexComb]
  have ⟨hθ0, hθ1⟩ := thetaInternalEnergy_nonneg_le_one hAvg
  have hjensen := internalEnergyDensity_convexComb_ge (hρNode i j) hρAvg hθ0 hθ1
  have hθNode : thetaInternalEnergy w jac ε U ≤ thetaInternalEnergyNode w jac ε U i j := by
    rw [thetaInternalEnergy_def]
    exact le_trans (min_le_left _ _)
      (Finset.inf'_le (fun ij : Fin (P + 1) × Fin (P + 1) =>
        thetaInternalEnergyNode w jac ε U ij.1 ij.2) (Finset.mem_univ (i, j)))
  rw [thetaInternalEnergyNode_def] at hθNode
  dsimp only at hθNode
  set θ := thetaInternalEnergy w jac ε U
  split_ifs at hθNode with hle
  · have : 0 ≤ θ * (internalEnergyDensity (U i j) - internalEnergyDensity (cellAverage w jac U)) :=
      mul_nonneg hθ0 (sub_nonneg.mpr hle)
    linarith [hAvg i j]
  · push Not at hle
    have hden : 0 < internalEnergyDensity (cellAverage w jac U) -
        internalEnergyDensity (U i j) := sub_pos.mpr hle
    have hprod : θ * (internalEnergyDensity (cellAverage w jac U) -
        internalEnergyDensity (U i j)) ≤
        internalEnergyDensity (cellAverage w jac U) - pInf (U i j) - ε :=
      (le_div_iff₀ hden).mp hθNode
    linarith

/-- Stage 3 preserves the lower density bound `ε ≤ ρ̃^{ij}` whenever `ε ≤ ρ^{ij}` and
`ε ≤ ⟨ρ⟩_κ`. -/
theorem limitInternalEnergy_density_ge_eps {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} {ε : ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hρNode : ∀ i j, ε ≤ density (U i j))
    (hρAvg : ε ≤ density (cellAverage w jac U))
    (hAvg : ∀ i j, pInf (U i j) + ε ≤ internalEnergyDensity (cellAverage w jac U))
    (i j : Fin (P + 1)) :
    ε ≤ density (limitInternalEnergy w jac ε U i j) := by
  rw [density_limitInternalEnergy]
  have ⟨hθ0, hθ1⟩ := thetaInternalEnergy_nonneg_le_one hAvg
  have h1 : thetaInternalEnergy w jac ε U * ε ≤
      thetaInternalEnergy w jac ε U * density (U i j) :=
    mul_le_mul_of_nonneg_left (hρNode i j) hθ0
  have h2 : (1 - thetaInternalEnergy w jac ε U) * ε ≤
      (1 - thetaInternalEnergy w jac ε U) * density (cellAverage w jac U) :=
    mul_le_mul_of_nonneg_left hρAvg (sub_nonneg.mpr hθ1)
  linarith

/-- `limitInternalEnergy` conserves the full state cell average when `elementVolume w jac ≠ 0`. -/
theorem cellAverage_limitInternalEnergy {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0) (ε : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    cellAverage w jac (limitInternalEnergy w jac ε U) = cellAverage w jac U := by
  set θ := thetaInternalEnergy w jac ε U
  apply state_ext
  · rw [density_cellAverage, density_cellAverage]
    have hscale : (fun i j => density (limitInternalEnergy w jac ε U i j)) =
        scaleLimitScalar w jac θ (fun i j => density (U i j)) := by
      ext i j; rw [density_limitInternalEnergy, scaleLimitScalar_apply, density_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]
  · ext k
    rw [momentum_cellAverage, momentum_cellAverage]
    have hscale : (fun i j => momentum (limitInternalEnergy w jac ε U i j) k) =
        scaleLimitScalar w jac θ (fun i j => momentum (U i j) k) := by
      ext i j; rw [momentum_limitInternalEnergy, scaleLimitScalar_apply, momentum_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]
  · rw [totalEnergy_cellAverage, totalEnergy_cellAverage]
    have hscale : (fun i j => totalEnergy (limitInternalEnergy w jac ε U i j)) =
        scaleLimitScalar w jac θ (fun i j => totalEnergy (U i j)) := by
      ext i j; rw [totalEnergy_limitInternalEnergy, scaleLimitScalar_apply, totalEnergy_cellAverage]
    rw [hscale, cellAverage_scaleLimitScalar hVol]
  · simp [gammaParam_cellAverage]
  · simp [piParam_cellAverage]

/-! ### Section 7.5: Combined Three-Stage Positivity and Admissibility Preservation -/

/-- Successive composition of the three Section 7 a posteriori limiters:
Stage 1 (`limitDensity`), Stage 2 (`limitEOSParams`), and Stage 3 (`limitInternalEnergy`)
(`main.tex:1647`). -/
def applyAllLimiters {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ) :=
  limitInternalEnergy w jac ε
    (limitEOSParams w jac mΓ MΓ mPi MPi (limitDensity w jac ε U))

lemma applyAllLimiters_def {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (ε mΓ MΓ mPi MPi : ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    applyAllLimiters w jac ε mΓ MΓ mPi MPi U =
      limitInternalEnergy w jac ε
        (limitEOSParams w jac mΓ MΓ mPi MPi (limitDensity w jac ε U)) := by rfl

/-- The combined three-stage limiter conserves the cell average when `elementVolume w jac ≠ 0`. -/
theorem cellAverage_applyAllLimiters {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0)
    (ε mΓ MΓ mPi MPi : ℝ) (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) :
    cellAverage w jac (applyAllLimiters w jac ε mΓ MΓ mPi MPi U) = cellAverage w jac U := by
  rw [applyAllLimiters_def, cellAverage_limitInternalEnergy hVol,
    cellAverage_limitEOSParams hVol, cellAverage_limitDensity hVol]

/-- Main Section 7 admissibility and maximum-principle theorem (`main.tex:1677–1680`):
if the cell average satisfies `ε ≤ ⟨ρ⟩_κ`, `m_Γ ≤ ⟨Γ⟩_κ ≤ M_Γ` (`0 < m_Γ`),
`m_Π ≤ ⟨Π⟩_κ ≤ M_Π` (`0 ≤ m_Π`), and `p̃^{ij}_∞ + ε ≤ ρe(⟨u⟩_κ)` after Stage 2, then
every limited nodal state `Ũ^{ij}` lies in `Ω_GM` (`Admissible`) and satisfies
`ε ≤ ρ̃^{ij}`, `p_∞(Ũ^{ij}) + ε ≤ ρe(Ũ^{ij})`, `m_Γ ≤ Γ̃^{ij} ≤ M_Γ`, and
`m_Π ≤ Π̃^{ij} ≤ M_Π`. -/
theorem applyAllLimiters_admissible_and_bounds {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0)
    {ε mΓ MΓ mPi MPi : ℝ} (hε : 0 < ε) (hmΓ : 0 < mΓ) (hmPi : 0 ≤ mPi)
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hρAvg : ε ≤ density (cellAverage w jac U))
    (hmΓAvg : mΓ ≤ gammaParam (cellAverage w jac U))
    (hMΓAvg : gammaParam (cellAverage w jac U) ≤ MΓ)
    (hmPiAvg : mPi ≤ piParam (cellAverage w jac U))
    (hMPiAvg : piParam (cellAverage w jac U) ≤ MPi)
    (heAvg : ∀ i j,
      pInf (limitEOSParams w jac mΓ MΓ mPi MPi (limitDensity w jac ε U) i j) + ε ≤
        internalEnergyDensity (cellAverage w jac U))
    (i j : Fin (P + 1)) :
    let Utilde := applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j
    Admissible Utilde ∧
      ε ≤ density Utilde ∧
      pInf Utilde + ε ≤ internalEnergyDensity Utilde ∧
      mΓ ≤ gammaParam Utilde ∧ gammaParam Utilde ≤ MΓ ∧
      mPi ≤ piParam Utilde ∧ piParam Utilde ≤ MPi := by
  dsimp only
  set U₁ := limitDensity w jac ε U
  set U₂ := limitEOSParams w jac mΓ MΓ mPi MPi U₁
  have hAvg₁ : cellAverage w jac U₁ = cellAverage w jac U := cellAverage_limitDensity hVol ε U
  have hAvg₂ : cellAverage w jac U₂ = cellAverage w jac U := by
    rw [cellAverage_limitEOSParams hVol, hAvg₁]
  have hρ₂ : ∀ a b, ε ≤ density (U₂ a b) := fun a b => by
    rw [density_limitEOSParams]; exact limitDensity_ge_eps hρAvg a b
  have hρ₂Pos : ∀ a b, 0 < density (U₂ a b) := fun a b => lt_of_lt_of_le hε (hρ₂ a b)
  have hρAvg₂ : ε ≤ density (cellAverage w jac U₂) := by rw [hAvg₂]; exact hρAvg
  have heAvg₂ : ∀ a b, pInf (U₂ a b) + ε ≤ internalEnergyDensity (cellAverage w jac U₂) :=
    fun a b => by rw [hAvg₂]; exact heAvg a b
  have hρFinal : ε ≤ density (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) := by
    rw [applyAllLimiters_def]; exact limitInternalEnergy_density_ge_eps hρ₂ hρAvg₂ heAvg₂ i j
  have heFinal :
      pInf (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) + ε ≤
        internalEnergyDensity (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) := by
    rw [applyAllLimiters_def]
    exact limitInternalEnergy_ge_pInf_add_eps hρ₂Pos (lt_of_lt_of_le hε hρAvg₂) heAvg₂ i j
  have hΓBounds := limitEOSParams_gamma_bounds mΓ MΓ mPi MPi
    (by rw [hAvg₁]; exact hmΓAvg) (by rw [hAvg₁]; exact hMΓAvg) i j
  have hPiBounds := limitEOSParams_pi_bounds mΓ MΓ mPi MPi
    (by rw [hAvg₁]; exact hmPiAvg) (by rw [hAvg₁]; exact hMPiAvg) i j
  have hmΓFinal : mΓ ≤ gammaParam (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) := by
    rw [applyAllLimiters_def, gammaParam_limitInternalEnergy]; exact hΓBounds.1
  have hMΓFinal : gammaParam (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) ≤ MΓ := by
    rw [applyAllLimiters_def, gammaParam_limitInternalEnergy]; exact hΓBounds.2
  have hmPiFinal : mPi ≤ piParam (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) := by
    rw [applyAllLimiters_def, piParam_limitInternalEnergy]; exact hPiBounds.1
  have hMPiFinal : piParam (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) ≤ MPi := by
    rw [applyAllLimiters_def, piParam_limitInternalEnergy]; exact hPiBounds.2
  rw [admissible_iff]
  exact ⟨⟨lt_of_lt_of_le hε hρFinal, by linarith, lt_of_lt_of_le hmΓ hmΓFinal,
    le_trans hmPi hmPiFinal⟩, hρFinal, heFinal, hmΓFinal, hMΓFinal, hmPiFinal, hMPiFinal⟩

/-- Corollary when the cell-average internal energy satisfies the uniform bound
`M_Π / (m_Γ + 1) + ε ≤ ρe(⟨u⟩_κ)`: the nodal condition `p̃^{ij}_∞ + ε ≤ ρe(⟨u⟩_κ)` holds
automatically after Stage 2, so `applyAllLimiters` preserves `Ω_GM` (`Admissible`). -/
theorem applyAllLimiters_admissible_of_upper_pInf {P d : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0)
    {ε mΓ MΓ mPi MPi : ℝ} (hε : 0 < ε) (hmΓ : 0 < mΓ) (hmPi : 0 ≤ mPi)
    {U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)}
    (hρAvg : ε ≤ density (cellAverage w jac U))
    (hmΓAvg : mΓ ≤ gammaParam (cellAverage w jac U))
    (hMΓAvg : gammaParam (cellAverage w jac U) ≤ MΓ)
    (hmPiAvg : mPi ≤ piParam (cellAverage w jac U))
    (hMPiAvg : piParam (cellAverage w jac U) ≤ MPi)
    (heUpper : MPi / (mΓ + 1) + ε ≤ internalEnergyDensity (cellAverage w jac U))
    (i j : Fin (P + 1)) :
    Admissible (applyAllLimiters w jac ε mΓ MΓ mPi MPi U i j) := by
  have hAvg₁ : cellAverage w jac (limitDensity w jac ε U) = cellAverage w jac U :=
    cellAverage_limitDensity hVol ε U
  have heAvg : ∀ a b,
      pInf (limitEOSParams w jac mΓ MΓ mPi MPi (limitDensity w jac ε U) a b) + ε ≤
        internalEnergyDensity (cellAverage w jac U) := by
    intro a b
    have hΓ := limitEOSParams_gamma_bounds mΓ MΓ mPi MPi
      (by rw [hAvg₁]; exact hmΓAvg) (by rw [hAvg₁]; exact hMΓAvg) a b
    have hPi := limitEOSParams_pi_bounds mΓ MΓ mPi MPi
      (by rw [hAvg₁]; exact hmPiAvg) (by rw [hAvg₁]; exact hMPiAvg) a b
    have hp := pInf_le_div_of_bounds hmΓ hΓ.1 hmPi hPi.1 hPi.2
    linarith
  exact (applyAllLimiters_admissible_and_bounds hVol hε hmΓ hmPi
    hρAvg hmΓAvg hMΓAvg hmPiAvg hMPiAvg heAvg i j).1

end

end Papers.arxiv_2203_11184
