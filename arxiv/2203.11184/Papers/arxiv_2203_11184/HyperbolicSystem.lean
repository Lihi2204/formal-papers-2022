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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2203_11184.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 (Hyperbolic System): Fluxes, Nonconservative Tensor, and Jacobian

Formalization of the hyperbolic conservation / nonconservative balance system from Section 2.1 of
Abgrall, Rai, Renac (`arXiv:2203.11184`, eqs. (1)–(2), (5)):
- Wave speeds `minWaveSpeed`, `contactWaveSpeed`, `maxWaveSpeed`, and `eigenvalues` (eq. (5)).
- Directional and normal physical fluxes (`physFlux`, `physFluxDot`) and nonconservative matrices
  (`nonconsTensorDir`, `nonconsMatrix`).
- Fréchet Jacobian `physFluxDotFDeriv` and `physFluxDotJacobian` of `u ↦ f(u) · n` via
  `HasFDerivAt`, together with the combined hyperbolic matrix
  `hyperbolicMatrix u n = f'(u)·n + c(u) n`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix Topology

/-! ### Eigenvalues, Physical Fluxes, and Nonconservative Tensor -/

/-- Minimal wave speed `λ_1 = v · n - c` (eq. (5)). -/
def minWaveSpeed {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  (velocity u ⬝ᵥ n) - soundSpeed u

/-- Contact wave speed `λ_2 = … = λ_{d+3} = v · n` (eq. (5)). -/
def contactWaveSpeed {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  velocity u ⬝ᵥ n

/-- Maximal wave speed `λ_{d+4} = v · n + c` (eq. (5)). -/
def maxWaveSpeed {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  (velocity u ⬝ᵥ n) + soundSpeed u

/-- Complete ordered list of eigenvalues `λ_1, ..., λ_{d+4}` in direction `n` (eq. (5)). -/
def eigenvalues {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ
  | ⟨0, _⟩ => minWaveSpeed u n
  | ⟨k + 1, _⟩ =>
      if k < d + 2 then contactWaveSpeed u n else maxWaveSpeed u n

lemma minWaveSpeed_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    minWaveSpeed u n = (velocity u ⬝ᵥ n) - soundSpeed u := by rfl

lemma contactWaveSpeed_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    contactWaveSpeed u n = velocity u ⬝ᵥ n := by rfl

lemma maxWaveSpeed_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    maxWaveSpeed u n = (velocity u ⬝ᵥ n) + soundSpeed u := by rfl

lemma eigenvalues_zero {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    eigenvalues u n ⟨0, Nat.zero_lt_succ (d + 3)⟩ = minWaveSpeed u n := by rfl

lemma eigenvalues_interior {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d + 2) :
    eigenvalues u n ⟨k, by omega⟩ = contactWaveSpeed u n := by
  rcases k with _ | k
  · omega
  · simp [eigenvalues, show k < d + 2 by omega]

lemma eigenvalues_last {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    eigenvalues u n ⟨d + 3, by omega⟩ = maxWaveSpeed u n := by
  simp [eigenvalues]

lemma minWaveSpeed_lt_contact_lt_maxWaveSpeed {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) (n : Fin d → ℝ) :
    minWaveSpeed u n < contactWaveSpeed u n ∧ contactWaveSpeed u n < maxWaveSpeed u n := by
  have hc := hu.soundSpeed_pos
  exact ⟨by dsimp [minWaveSpeed, contactWaveSpeed]; linarith,
    by dsimp [contactWaveSpeed, maxWaveSpeed]; linarith⟩

/-- Directional physical flux `f_{dir}(u)` (eq. (2)). -/
def physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) : Fin (d + 4) → ℝ :=
  mkState
    (momentum u dir)
    (fun i => momentum u i * velocity u dir + if i = dir then pressure u else 0)
    ((totalEnergy u + pressure u) * velocity u dir)
    0
    0

/-- Normal physical flux `f(u) · n = ∑ dir, n_{dir} f_{dir}(u)`. -/
def physFluxDot {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  ∑ dir : Fin d, n dir • physFlux dir u

lemma physFlux_def {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    physFlux dir u =
      mkState (momentum u dir)
        (fun i => momentum u i * velocity u dir + if i = dir then pressure u else 0)
        ((totalEnergy u + pressure u) * velocity u dir) 0 0 := by rfl

@[simp]
lemma density_physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    density (physFlux dir u) = momentum u dir := by
  rw [physFlux_def, density_mkState]

@[simp]
lemma momentum_physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) (i : Fin d) :
    momentum (physFlux dir u) i =
      momentum u i * velocity u dir + if i = dir then pressure u else 0 := by
  rw [physFlux_def, momentum_mkState]

@[simp]
lemma totalEnergy_physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    totalEnergy (physFlux dir u) = (totalEnergy u + pressure u) * velocity u dir := by
  rw [physFlux_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    gammaParam (physFlux dir u) = 0 := by
  rw [physFlux_def, gammaParam_mkState]

@[simp]
lemma piParam_physFlux {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    piParam (physFlux dir u) = 0 := by
  rw [physFlux_def, piParam_mkState]

lemma physFluxDot_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    physFluxDot u n = ∑ dir : Fin d, n dir • physFlux dir u := by rfl

lemma physFluxDot_apply {d : ℕ} {u : Fin (d + 4) → ℝ} (hρ : density u ≠ 0) (n : Fin d → ℝ) :
    physFluxDot u n =
      mkState
        (density u * (velocity u ⬝ᵥ n))
        (fun i => momentum u i * (velocity u ⬝ᵥ n) + pressure u * n i)
        ((totalEnergy u + pressure u) * (velocity u ⬝ᵥ n))
        0
        0 := by
  apply state_ext
  · rw [physFluxDot, density_def, density_mkState]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hd : ∀ dir : Fin d,
        physFlux dir u ⟨0, Nat.zero_lt_succ (d + 3)⟩ = density u * velocity u dir := by
      intro dir
      rw [← density_def (physFlux dir u), density_physFlux, momentum_eq_density_mul_velocity hρ]
    simp_rw [hd]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dir _ => by ring
  · ext i
    rw [physFluxDot, momentum_def, momentum_mkState]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hm : ∀ dir : Fin d,
        physFlux dir u ⟨i.1 + 1, by omega⟩ =
          momentum u i * velocity u dir + if i = dir then pressure u else 0 := by
      intro dir
      rw [← momentum_def (physFlux dir u) i, momentum_physFlux]
    simp_rw [hm, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [dotProduct]
      simp_rw [mul_comm (velocity u _) (n _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun dir _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm]
  · rw [physFluxDot, totalEnergy_def, totalEnergy_mkState]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have he : ∀ dir : Fin d,
        physFlux dir u ⟨d + 1, by omega⟩ = (totalEnergy u + pressure u) * velocity u dir := by
      intro dir
      rw [← totalEnergy_def (physFlux dir u), totalEnergy_physFlux]
    simp_rw [he, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dir _ => by ring
  · rw [physFluxDot, gammaParam_def, gammaParam_mkState]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun dir _ => ?_
    rw [← gammaParam_def (physFlux dir u), gammaParam_physFlux, mul_zero]
  · rw [physFluxDot, piParam_def, piParam_mkState]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun dir _ => ?_
    rw [← piParam_def (physFlux dir u), piParam_physFlux, mul_zero]

@[simp]
lemma gammaParam_physFluxDot {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (physFluxDot u n) = 0 := by
  rw [physFluxDot, gammaParam_def, Finset.sum_apply]
  refine Finset.sum_eq_zero fun dir _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← gammaParam_def (physFlux dir u), gammaParam_physFlux, mul_zero]

@[simp]
lemma piParam_physFluxDot {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (physFluxDot u n) = 0 := by
  rw [physFluxDot, piParam_def, Finset.sum_apply]
  refine Finset.sum_eq_zero fun dir _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← piParam_def (physFlux dir u), piParam_physFlux, mul_zero]

/-- Directional nonconservative matrix `c_{dir}(u) ∈ ℝ^{(d+4)×(d+4)}` with diagonal entries
`v_{dir}` in the `Γ` and `Π` rows (eq. (2), footnote 1). -/
def nonconsTensorDir {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  Matrix.of fun i j =>
    if i = j ∧ (i.1 = d + 2 ∨ i.1 = d + 3) then velocity u dir else 0

/-- Normal nonconservative matrix `c(u) n = ∑ dir, n_{dir} c_{dir}(u)`. -/
def nonconsMatrix {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  ∑ dir : Fin d, n dir • nonconsTensorDir dir u

lemma nonconsTensorDir_def {d : ℕ} (dir : Fin d) (u : Fin (d + 4) → ℝ) :
    nonconsTensorDir dir u = Matrix.of fun i j =>
      if i = j ∧ (i.1 = d + 2 ∨ i.1 = d + 3) then velocity u dir else 0 := by rfl

lemma nonconsMatrix_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsMatrix u n = ∑ dir : Fin d, n dir • nonconsTensorDir dir u := by rfl

private lemma nonconsMatrix_apply {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (i j : Fin (d + 4)) :
    nonconsMatrix u n i j =
      if i = j ∧ (i.1 = d + 2 ∨ i.1 = d + 3) then velocity u ⬝ᵥ n else 0 := by
  have hsum : nonconsMatrix u n i j = ∑ dir : Fin d, (n dir • nonconsTensorDir dir u) i j :=
    map_sum (Matrix.entryAddMonoidHom ℝ i j)
      (fun dir : Fin d => n dir • nonconsTensorDir dir u) Finset.univ
  rw [hsum]
  simp only [Matrix.smul_apply, nonconsTensorDir, Matrix.of_apply, smul_eq_mul]
  by_cases h : i = j ∧ (i.1 = d + 2 ∨ i.1 = d + 3)
  · rcases h with ⟨rfl, hi⟩
    simp only [hi, dotProduct]
    refine Finset.sum_congr rfl fun dir _ => mul_comm _ _
  · simp [h]

@[simp]
lemma nonconsMatrix_mulVec {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (w : Fin (d + 4) → ℝ) :
    nonconsMatrix u n *ᵥ w =
      mkState 0 0 0 ((velocity u ⬝ᵥ n) * gammaParam w) ((velocity u ⬝ᵥ n) * piParam w) := by
  apply state_ext
  · rw [density_mkState, density_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [nonconsMatrix_apply]
  · ext i
    rw [momentum_mkState, momentum_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi : ¬ (i.1 = d + 1 ∨ i.1 = d + 2) := by omega
    simp [nonconsMatrix_apply, hi]
  · rw [totalEnergy_mkState, totalEnergy_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [nonconsMatrix_apply]
  · rw [gammaParam_mkState, gammaParam_def, Matrix.mulVec, dotProduct]
    simp_rw [nonconsMatrix_apply]
    rw [Finset.sum_eq_single ⟨d + 2, by omega⟩]
    · simp [gammaParam_def]
    · intro j _ hj
      simp [hj.symm]
    · simp
  · rw [piParam_mkState, piParam_def, Matrix.mulVec, dotProduct]
    simp_rw [nonconsMatrix_apply]
    rw [Finset.sum_eq_single ⟨d + 3, by omega⟩]
    · simp [piParam_def]
    · intro j _ hj
      simp [hj.symm]
    · simp

/-! ### Fréchet Derivative of the Normal Physical Flux and Hyperbolic Matrix -/

private def dInternalEnergyLinear {d : ℕ} (u : Fin (d + 4) → ℝ) :
    (Fin (d + 4) → ℝ) →ₗ[ℝ] ℝ where
  toFun w := totalEnergy w - (velocity u ⬝ᵥ momentum w) +
    (1 / 2 : ℝ) * (velocity u ⬝ᵥ velocity u) * density w
  map_add' w₁ w₂ := by
    simp only [totalEnergy_add, density_add]
    have hm : momentum (w₁ + w₂) = momentum w₁ + momentum w₂ := by ext i; simp
    rw [hm, dotProduct_add]
    ring
  map_smul' c w := by
    simp only [totalEnergy_smul, density_smul, RingHom.id_apply, smul_eq_mul]
    have hm : momentum (c • w) = c • momentum w := by ext i; simp
    rw [hm, dotProduct_smul, smul_eq_mul]
    ring

private def dPressureLinear {d : ℕ} (u : Fin (d + 4) → ℝ) :
    (Fin (d + 4) → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (dInternalEnergyLinear u w - pressure u * gammaParam w - piParam w) / gammaParam u
  map_add' w₁ w₂ := by
    simp only [map_add, gammaParam_add, piParam_add]
    ring
  map_smul' c w := by
    simp only [map_smul, gammaParam_smul, piParam_smul, smul_eq_mul, RingHom.id_apply]
    ring

private def physFluxDotLinear {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    (Fin (d + 4) → ℝ) →ₗ[ℝ] (Fin (d + 4) → ℝ) where
  toFun w :=
    let un := velocity u ⬝ᵥ n
    let H := (totalEnergy u + pressure u) / density u
    let dwMom := momentum w ⬝ᵥ n
    let dp := dPressureLinear u w
    mkState
      dwMom
      (fun i => un * momentum w i + velocity u i * dwMom - velocity u i * un * density w +
        dp * n i)
      (un * (totalEnergy w + dp) + H * (dwMom - un * density w))
      0
      0
  map_add' w₁ w₂ := by
    apply state_ext
    · simp only [density_add, density_mkState]
      have hm : momentum (w₁ + w₂) = momentum w₁ + momentum w₂ := by ext i; simp
      rw [hm, add_dotProduct]
    · ext i
      simp only [momentum_add, momentum_mkState, density_add, map_add]
      have hm : momentum (w₁ + w₂) = momentum w₁ + momentum w₂ := by ext j; simp
      rw [hm, add_dotProduct]
      ring
    · simp only [totalEnergy_add, totalEnergy_mkState, density_add, map_add]
      have hm : momentum (w₁ + w₂) = momentum w₁ + momentum w₂ := by ext i; simp
      rw [hm, add_dotProduct]
      ring
    · simp
    · simp
  map_smul' c w := by
    apply state_ext
    · simp only [density_smul, density_mkState, RingHom.id_apply]
      have hm : momentum (c • w) = c • momentum w := by ext i; simp
      rw [hm, smul_dotProduct, smul_eq_mul]
    · ext i
      simp only [momentum_smul, momentum_mkState, density_smul, map_smul, smul_eq_mul,
        RingHom.id_apply]
      have hm : momentum (c • w) = c • momentum w := by ext j; simp
      rw [hm, smul_dotProduct, smul_eq_mul]
      ring
    · simp only [totalEnergy_smul, totalEnergy_mkState, density_smul, map_smul, smul_eq_mul,
        RingHom.id_apply]
      have hm : momentum (c • w) = c • momentum w := by ext i; simp
      rw [hm, smul_dotProduct, smul_eq_mul]
      ring
    · simp
    · simp

/-- Fréchet derivative of `x ↦ physFluxDot x n` at `u` as a continuous linear map
`(Fin (d + 4) → ℝ) →L[ℝ] (Fin (d + 4) → ℝ)`. -/
def physFluxDotFDeriv {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    (Fin (d + 4) → ℝ) →L[ℝ] (Fin (d + 4) → ℝ) :=
  (physFluxDotLinear u n).toContinuousLinearMap

/-- Matrix representation of the normal flux Jacobian `∑ dir, n_dir f_dir'(u)`. -/
def physFluxDotJacobian {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  LinearMap.toMatrix' (physFluxDotLinear u n)

/-- Combined hyperbolic matrix `∑ dir, n_dir (f_dir'(u) + c_dir(u))` in `ℝ^{(d+4)×(d+4)}`
(Section 2.1, eq. (5)). -/
def hyperbolicMatrix {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  physFluxDotJacobian u n + nonconsMatrix u n

lemma physFluxDotFDeriv_apply {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (w : Fin (d + 4) → ℝ) :
    physFluxDotFDeriv u n w =
      let un := velocity u ⬝ᵥ n
      let H := (totalEnergy u + pressure u) / density u
      let dwMom := momentum w ⬝ᵥ n
      let dRhoE := totalEnergy w - (velocity u ⬝ᵥ momentum w) +
        (1 / 2 : ℝ) * (velocity u ⬝ᵥ velocity u) * density w
      let dp := (dRhoE - pressure u * gammaParam w - piParam w) / gammaParam u
      mkState
        dwMom
        (fun i => un * momentum w i + velocity u i * dwMom - velocity u i * un * density w +
          dp * n i)
        (un * (totalEnergy w + dp) + H * (dwMom - un * density w))
        0
        0 := by
  rfl

lemma physFluxDotJacobian_mulVec {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (w : Fin (d + 4) → ℝ) :
    physFluxDotJacobian u n *ᵥ w = physFluxDotFDeriv u n w := by
  rw [physFluxDotJacobian]
  change (Matrix.toLin' (LinearMap.toMatrix' (physFluxDotLinear u n))) w = physFluxDotFDeriv u n w
  rw [Matrix.toLin'_toMatrix']
  rfl

lemma hyperbolicMatrix_mulVec {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (w : Fin (d + 4) → ℝ) :
    hyperbolicMatrix u n *ᵥ w = physFluxDotFDeriv u n w + nonconsMatrix u n *ᵥ w := by
  rw [hyperbolicMatrix, Matrix.add_mulVec, physFluxDotJacobian_mulVec]

private lemma hasFDerivAt_density {d : ℕ} (u : Fin (d + 4) → ℝ) :
    HasFDerivAt density
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
        ⟨0, Nat.zero_lt_succ (d + 3)⟩) u := by
  have heq : (density : (Fin (d + 4) → ℝ) → ℝ) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
        ⟨0, Nat.zero_lt_succ (d + 3)⟩ := by
    ext x; exact density_def x
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
    ⟨0, Nat.zero_lt_succ (d + 3)⟩).hasFDerivAt

private lemma hasFDerivAt_momentum {d : ℕ} (u : Fin (d + 4) → ℝ) (i : Fin d) :
    HasFDerivAt (fun x => momentum x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
        ⟨i.1 + 1, by omega⟩) u := by
  have heq : (fun x : Fin (d + 4) → ℝ => momentum x i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
        ⟨i.1 + 1, by omega⟩ := by
    ext x; exact momentum_def x i
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
    ⟨i.1 + 1, by omega⟩).hasFDerivAt

private lemma hasFDerivAt_totalEnergy {d : ℕ} (u : Fin (d + 4) → ℝ) :
    HasFDerivAt totalEnergy
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 1, by omega⟩) u := by
  have heq : (totalEnergy : (Fin (d + 4) → ℝ) → ℝ) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 1, by omega⟩ := by
    ext x; exact totalEnergy_def x
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
    ⟨d + 1, by omega⟩).hasFDerivAt

private lemma hasFDerivAt_gammaParam {d : ℕ} (u : Fin (d + 4) → ℝ) :
    HasFDerivAt gammaParam
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 2, by omega⟩) u := by
  have heq : (gammaParam : (Fin (d + 4) → ℝ) → ℝ) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 2, by omega⟩ := by
    ext x; exact gammaParam_def x
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
    ⟨d + 2, by omega⟩).hasFDerivAt

private lemma hasFDerivAt_piParam {d : ℕ} (u : Fin (d + 4) → ℝ) :
    HasFDerivAt piParam
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 3, by omega⟩) u := by
  have heq : (piParam : (Fin (d + 4) → ℝ) → ℝ) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) ⟨d + 3, by omega⟩ := by
    ext x; exact piParam_def x
  rw [heq]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
    ⟨d + 3, by omega⟩).hasFDerivAt

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c g : E → ℝ} {c' g' : E →L[ℝ] ℝ} {x : E}
    (hc : HasFDerivAt c c' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => c y / g y)
      ((g x)⁻¹ • c' - (c x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  have hmul := hc.fun_mul hinv
  have heq : (fun y => c y / g y) = fun y => c y * (g y)⁻¹ := by
    ext y; exact div_eq_mul_inv (c y) (g y)
  rw [heq]
  convert hmul using 1
  ext w
  simp [smul_eq_mul]
  ring

private lemma hasFDerivAt_velocity_dot {d : ℕ} {u : Fin (d + 4) → ℝ} (hρ : density u ≠ 0)
    (n : Fin d → ℝ) :
    HasFDerivAt (fun x => velocity x ⬝ᵥ n)
      ((density u)⁻¹ • (∑ dir : Fin d, n dir • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (d + 4) => ℝ) ⟨dir.1 + 1, by omega⟩) -
        ((velocity u ⬝ᵥ n) / density u) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (d + 4) => ℝ) ⟨0, Nat.zero_lt_succ (d + 3)⟩) u := by
  have heq : (fun x : Fin (d + 4) → ℝ => velocity x ⬝ᵥ n) =
      fun x => (∑ dir : Fin d, n dir * momentum x dir) / density x := by
    ext x
    rw [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun dir _ => ?_
    rw [velocity_def]
    ring
  have hnum : HasFDerivAt (fun x : Fin (d + 4) → ℝ => ∑ dir : Fin d, n dir * momentum x dir)
      (∑ dir : Fin d, n dir • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (d + 4) => ℝ) ⟨dir.1 + 1, by omega⟩) u := by
    refine HasFDerivAt.fun_sum fun dir _ => ?_
    exact (hasFDerivAt_momentum u dir).const_mul (n dir)
  have hdiv := hasFDerivAt_fun_div hnum (hasFDerivAt_density u) hρ
  rw [heq]
  convert hdiv using 1
  ext w
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ← density_def w]
  have hdot : (∑ dir : Fin d, n dir * momentum u dir) / density u ^ 2 =
      (velocity u ⬝ᵥ n) / density u := by
    have hsum : (∑ dir : Fin d, n dir * momentum u dir) = density u * (velocity u ⬝ᵥ n) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dir _ => ?_
      rw [momentum_eq_density_mul_velocity hρ]
      ring
    rw [hsum]
    field_simp [hρ]
  rw [hdot]

private lemma hasFDerivAt_internalEnergyDensity {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hρ : density u ≠ 0) :
    HasFDerivAt internalEnergyDensity (dInternalEnergyLinear u).toContinuousLinearMap u := by
  have hsum : HasFDerivAt (fun x : Fin (d + 4) → ℝ => ∑ i : Fin d, (momentum x i) ^ 2)
      (∑ i : Fin d, (2 * momentum u i) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (d + 4) => ℝ) ⟨i.1 + 1, by omega⟩) u := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hsq : (fun x : Fin (d + 4) → ℝ => (momentum x i) ^ 2) =
        fun x => momentum x i * momentum x i := by
      ext x; exact sq (momentum x i)
    rw [hsq]
    have hp := (hasFDerivAt_momentum u i).fun_mul (hasFDerivAt_momentum u i)
    convert hp using 1
    ext w
    simp [smul_eq_mul, two_mul, add_mul]
  have hden : HasFDerivAt (fun x : Fin (d + 4) → ℝ => 2 * density x)
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ)
        ⟨0, Nat.zero_lt_succ (d + 3)⟩) u :=
    (hasFDerivAt_density u).const_mul 2
  have hdiv := hasFDerivAt_fun_div hsum hden (mul_ne_zero two_ne_zero hρ)
  have hsub := (hasFDerivAt_totalEnergy u).fun_sub hdiv
  have heq : internalEnergyDensity =
      fun x : Fin (d + 4) → ℝ => totalEnergy x - (∑ i : Fin d, (momentum x i) ^ 2) /
        (2 * density x) := by
    ext x; exact internalEnergyDensity_def x
  rw [heq]
  convert hsub using 1
  ext w
  simp only [LinearMap.coe_toContinuousLinearMap', dInternalEnergyLinear, LinearMap.coe_mk,
    AddHom.coe_mk, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ← totalEnergy_def w, ← density_def w]
  have hrhs : (∑ i : Fin d, 2 * momentum u i * w ⟨i.1 + 1, by omega⟩) =
      ∑ i : Fin d, 2 * momentum u i * momentum w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← momentum_def w i]
  have hv_mom : velocity u ⬝ᵥ momentum w =
      (2 * density u)⁻¹ * ∑ i : Fin d, 2 * momentum u i * momentum w i := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [velocity_def]
    field_simp [hρ]
  have hvv : (1 / 2 : ℝ) * (velocity u ⬝ᵥ velocity u) =
      (∑ i : Fin d, momentum u i ^ 2) / (2 * density u) ^ 2 * 2 := by
    rw [dotProduct, Finset.mul_sum]
    have hs : (∑ i : Fin d, momentum u i ^ 2) / (2 * density u) ^ 2 * 2 =
        ∑ i : Fin d, momentum u i ^ 2 / (2 * density u) ^ 2 * 2 := by
      rw [Finset.sum_div, Finset.sum_mul]
    rw [hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [velocity_def]
    field_simp [hρ]
  rw [hrhs, hv_mom, hvv]
  ring

private lemma hasFDerivAt_pressure {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hρ : density u ≠ 0) (hΓ : gammaParam u ≠ 0) :
    HasFDerivAt pressure (dPressureLinear u).toContinuousLinearMap u := by
  have heq : (pressure : (Fin (d + 4) → ℝ) → ℝ) =
      fun x => (internalEnergyDensity x - piParam x) / gammaParam x := by
    ext x; exact pressure_def x
  have hnum := (hasFDerivAt_internalEnergyDensity hρ).fun_sub (hasFDerivAt_piParam u)
  have hdiv := hasFDerivAt_fun_div hnum (hasFDerivAt_gammaParam u) hΓ
  rw [heq]
  convert hdiv using 1
  ext w
  simp only [LinearMap.coe_toContinuousLinearMap', dPressureLinear, LinearMap.coe_mk,
    AddHom.coe_mk, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ← piParam_def w, ← gammaParam_def w]
  rw [pressure_def]
  field_simp [hΓ]
  ring

/-- Fréchet differentiability of `x ↦ physFluxDot x n` with derivative `physFluxDotFDeriv u n`
at any state with `density u ≠ 0` and `gammaParam u ≠ 0` (Section 2.1, eq. (5)). -/
theorem hasFDerivAt_physFluxDot {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hρ : density u ≠ 0) (hΓ : gammaParam u ≠ 0) (n : Fin d → ℝ) :
    HasFDerivAt (fun x => physFluxDot x n) (physFluxDotFDeriv u n) u := by
  have hcont : ContinuousAt density u := by
    have heq : (density : (Fin (d + 4) → ℝ) → ℝ) =
        fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := by
      ext x; exact density_def x
    rw [heq]
    exact (continuous_apply _).continuousAt
  have hev : ∀ᶠ x in 𝓝 u, density x ≠ 0 := hcont.eventually_ne hρ
  have hf_ev : (fun x => physFluxDot x n) =ᶠ[𝓝 u]
      fun x => mkState
        (momentum x ⬝ᵥ n)
        (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
        ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n))
        0
        0 := by
    refine hev.mono fun x hx => ?_
    dsimp only
    rw [physFluxDot_apply hx]
    congr 1
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, momentum_eq_density_mul_velocity hx i]
  have hpi : HasFDerivAt (fun x => physFluxDot x n)
      (ContinuousLinearMap.pi fun j =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) j).comp
          (physFluxDotFDeriv u n)) u := by
    rw [hasFDerivAt_pi]
    intro j
    refine (HasFDerivAt.congr_of_eventuallyEq ?_ (hf_ev.mono fun x hx => congrFun hx j))
    refine forall_fin_add_four (d := d)
      (P := fun k => HasFDerivAt
        (fun x : Fin (d + 4) → ℝ =>
          mkState (momentum x ⬝ᵥ n)
            (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
            ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0 k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 4) => ℝ) k).comp
          (physFluxDotFDeriv u n)) u)
      ?_ ?_ ?_ ?_ ?_ j
    · have hmass : HasFDerivAt
          (fun x : Fin (d + 4) → ℝ =>
            mkState (momentum x ⬝ᵥ n)
              (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
              ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0
              ⟨0, Nat.zero_lt_succ (d + 3)⟩)
          (∑ dir : Fin d, n dir • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (d + 4) => ℝ) ⟨dir.1 + 1, by omega⟩) u := by
        have heq : (fun x : Fin (d + 4) → ℝ =>
            mkState (momentum x ⬝ᵥ n)
              (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
              ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0
              ⟨0, Nat.zero_lt_succ (d + 3)⟩) =
            fun x => ∑ dir : Fin d, momentum x dir * n dir := by
          ext x
          rw [← density_def (mkState _ _ _ 0 0), density_mkState, dotProduct]
        rw [heq]
        refine HasFDerivAt.fun_sum fun dir _ => ?_
        convert (hasFDerivAt_momentum u dir).mul_const (n dir) using 1
      convert hmass using 1
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, ← momentum_def w]
      rw [← density_def (physFluxDotFDeriv u n w), physFluxDotFDeriv_apply, density_mkState,
        dotProduct]
      refine Finset.sum_congr rfl fun dir _ => mul_comm _ _
    · intro i
      have hvn := hasFDerivAt_velocity_dot hρ n
      have hp := hasFDerivAt_pressure hρ hΓ
      have hprod := (hasFDerivAt_momentum u i).fun_mul hvn
      have hadd := hprod.fun_add (hp.mul_const (n i))
      have heq : (fun x : Fin (d + 4) → ℝ =>
          mkState (momentum x ⬝ᵥ n)
            (fun k => momentum x k * (velocity x ⬝ᵥ n) + pressure x * n k)
            ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0 ⟨i.1 + 1, by omega⟩) =
          fun x => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i := by
        ext x
        rw [← momentum_def (mkState _ _ _ 0 0) i, momentum_mkState]
      rw [heq]
      convert hadd using 1
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', dPressureLinear, dInternalEnergyLinear,
        LinearMap.coe_mk, AddHom.coe_mk, ← density_def w]
      rw [← momentum_def (physFluxDotFDeriv u n w) i, physFluxDotFDeriv_apply, momentum_mkState]
      have hdotw : (∑ dir : Fin d, n dir * w ⟨dir.1 + 1, by omega⟩) = momentum w ⬝ᵥ n := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun dir _ => ?_
        rw [← momentum_def w dir, mul_comm]
      have hmi : w ⟨i.1 + 1, by omega⟩ = momentum w i := (momentum_def w i).symm
      rw [hdotw, hmi, velocity_def]
      field_simp [hρ, hΓ]
      ring
    · have hvn := hasFDerivAt_velocity_dot hρ n
      have hp := hasFDerivAt_pressure hρ hΓ
      have hsum := (hasFDerivAt_totalEnergy u).fun_add hp
      have hprod := hsum.fun_mul hvn
      have heq : (fun x : Fin (d + 4) → ℝ =>
          mkState (momentum x ⬝ᵥ n)
            (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
            ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0 ⟨d + 1, by omega⟩) =
          fun x => (totalEnergy x + pressure x) * (velocity x ⬝ᵥ n) := by
        ext x
        rw [← totalEnergy_def (mkState _ _ _ 0 0), totalEnergy_mkState]
      rw [heq]
      convert hprod using 1
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', dPressureLinear, dInternalEnergyLinear,
        LinearMap.coe_mk, AddHom.coe_mk, ← density_def w]
      rw [← totalEnergy_def (physFluxDotFDeriv u n w), physFluxDotFDeriv_apply, totalEnergy_mkState]
      have hdotw : (∑ dir : Fin d, n dir * w ⟨dir.1 + 1, by omega⟩) = momentum w ⬝ᵥ n := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun dir _ => ?_
        rw [← momentum_def w dir, mul_comm]
      have hwE : w ⟨d + 1, by omega⟩ = totalEnergy w := (totalEnergy_def w).symm
      rw [hdotw, hwE]
      field_simp [hρ, hΓ]
      ring
    · have hzero : (fun x : Fin (d + 4) → ℝ =>
          mkState (momentum x ⬝ᵥ n)
            (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
            ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0 ⟨d + 2, by omega⟩) =
          fun _ => 0 := by
        ext x
        rw [← gammaParam_def (mkState _ _ _ 0 0), gammaParam_mkState]
      rw [hzero]
      convert hasFDerivAt_const (0 : ℝ) u using 1
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_apply]
      rw [← gammaParam_def (physFluxDotFDeriv u n w), physFluxDotFDeriv_apply, gammaParam_mkState]
    · have hzero : (fun x : Fin (d + 4) → ℝ =>
          mkState (momentum x ⬝ᵥ n)
            (fun i => momentum x i * (velocity x ⬝ᵥ n) + pressure x * n i)
            ((totalEnergy x + pressure x) * (velocity x ⬝ᵥ n)) 0 0 ⟨d + 3, by omega⟩) =
          fun _ => 0 := by
        ext x
        rw [← piParam_def (mkState _ _ _ 0 0), piParam_mkState]
      rw [hzero]
      convert hasFDerivAt_const (0 : ℝ) u using 1
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_apply]
      rw [← piParam_def (physFluxDotFDeriv u n w), physFluxDotFDeriv_apply, piParam_mkState]
  convert hpi using 1
  ext w j
  simp

end

end Papers.arxiv_2203_11184
