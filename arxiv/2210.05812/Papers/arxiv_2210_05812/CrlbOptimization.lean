module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Kumar Vijay Mishra,
   Arian Eamaz, Mojtaba Soltanalian, "Cramer-Rao Lower Bound Optimization for Hidden Moving
   Target Sensing via Multi-IRS-Aided Radar", arXiv:2210.05812 (v1),
   https://arxiv.org/abs/2210.05812, DOI: https://doi.org/10.1109/LSP.2022.3224681. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05812.WhiteNoiseFim
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Doppler-Aware IRS Phase-Shift Design via Alternating Optimization

This module formalizes the second half of Section IV (lines 381–454) of
Esmaeilbeig, Mishra, Eamaz, and Soltanalian (`arXiv:2210.05812v1`), covering the A-optimality
CRLB approximation objective `f(\mathbf{h})`, unit-modulus IRS phase-shift vectors `\mathbf{v}_k`,
the augmented Lagrangian formulation (Eq. (24), line 405), and Algorithm 1 alternating
optimization (lines 414–454) with step and trajectory existence
(`exists_isAoStep`, `exists_isAoTrajectory`), monotone descent (`aoTrajectory_antitone`),
objective convergence (`aoTrajectory_tendsto`, `aoTrajectory_tendsto_of_posSemidef`), and
termination threshold bounds (`aoThreshold_bounds`).

## Main declarations

- `Papers.arxiv_2210_05812.IsNonsingularChannel`: domain predicate asserting strict positive
  definiteness (hence invertibility) of both white-noise FIM blocks.
- `Papers.arxiv_2210_05812.aOptimalityObjective`,
  `Papers.arxiv_2210_05812.aOptimalityObjective_nonneg`,
  `Papers.arxiv_2210_05812.aOptimalityObjective_pos`,
  `Papers.arxiv_2210_05812.aOptimalityObjective_le_fullFim_inv_trace`: scalar A-optimality CRLB
  approximation `f(\mathbf{h})`, positivity on the nonsingular domain, and trace lower bound
  against `fullFim⁻¹`.
- `Papers.arxiv_2210_05812.irsPhaseVec`,
  `Papers.arxiv_2210_05812.norm_irsPhaseVec_apply`,
  `Papers.arxiv_2210_05812.diagonal_irsPhaseVec_eq_unitModulusIrsPhaseMatrix`,
  `Papers.arxiv_2210_05812.nlosQuadForm_irsPhaseVec_eq_nlosChannelGain`: unit-modulus IRS
  phase-shift vector `\mathbf{v}_k` and its bridge to `unitModulusIrsPhaseMatrix` and
  `nlosChannelGain`.
- `Papers.arxiv_2210_05812.lagrangianObjective`,
  `Papers.arxiv_2210_05812.lagrangianObjective_nonneg`: augmented Lagrangian objective
  `g(\mathbf{h}, \boldsymbol{\phi})` (Eq. (24)).
- `Papers.arxiv_2210_05812.IsAoStep`,
  `Papers.arxiv_2210_05812.isAoStep_pos_multipliers`,
  `Papers.arxiv_2210_05812.IsAoTrajectory`,
  `Papers.arxiv_2210_05812.isAoTrajectory_pos_multipliers`,
  `Papers.arxiv_2210_05812.isAoTrajectory_nonsingular`,
  `Papers.arxiv_2210_05812.isAoTrajectory_los_eq`,
  `Papers.arxiv_2210_05812.aoTrajectory_antitone`,
  `Papers.arxiv_2210_05812.aoTrajectory_tendsto`,
  `Papers.arxiv_2210_05812.aoTrajectory_tendsto_of_posSemidef`,
  `Papers.arxiv_2210_05812.exists_isAoStep`,
  `Papers.arxiv_2210_05812.exists_isAoTrajectory`,
  `Papers.arxiv_2210_05812.aoThreshold_bounds`: Algorithm 1 alternating optimization,
  non-vacuity existence of AO steps and trajectories, and monotone convergence guarantees.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (Section IV, lines 381–454):
- Lines 371, 383–387, 399–406 (Eqs. (20)–(21), (24)):
  `IsNonsingularChannel`, `aOptimalityObjective`, `aOptimalityObjective_le_fullFim_inv_trace`,
  `irsPhaseVec`, `lagrangianObjective`.
- Lines 414–454 (Algorithm 1): `IsAoStep`, `IsAoTrajectory`, `exists_isAoStep`,
  `exists_isAoTrajectory`, `aoTrajectory_antitone`, `aoTrajectory_tendsto`,
  `aoTrajectory_tendsto_of_posSemidef`, `aoThreshold_bounds`.
-/

public section

open Complex Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2210_05812

/-- Nonsingular (strictly positive-definite) channel domain ensuring both white-noise FIM blocks
`\mathbf{F}_{\tilde{\boldsymbol{\alpha}},\tilde{\boldsymbol{\alpha}}}(\mathbf{h})` and
`\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}(\mathbf{h})` are invertible (Section IV,
line 421). -/
def IsNonsingularChannel {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (h : Fin (K + 1) → ℂ) : Prop :=
  (whiteNoiseFimAlphaAlpha σ x h ν).PosDef ∧ (whiteNoiseFimNuNu σ x h α ν).PosDef

/-- Definitional expansion of `IsNonsingularChannel`. -/
lemma isNonsingularChannel_def {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (h : Fin (K + 1) → ℂ) :
    IsNonsingularChannel σ x α ν h ↔
      (whiteNoiseFimAlphaAlpha σ x h ν).PosDef ∧ (whiteNoiseFimNuNu σ x h α ν).PosDef := by
  unfold IsNonsingularChannel; rfl

/-- A-optimality CRLB approximation objective
`f(\mathbf{h}) =
\mathrm{Tr}(\mathbf{F}_{\tilde{\boldsymbol{\alpha}},\tilde{\boldsymbol{\alpha}}}(\mathbf{h})^{-1})
+ \mathrm{Tr}(\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}(\mathbf{h})^{-1})`
(Eq. (20), line 375, and line 401). -/
noncomputable def aOptimalityObjective {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (h : Fin (K + 1) → ℂ) : ℝ :=
  (whiteNoiseFimAlphaAlpha σ x h ν)⁻¹.trace + (whiteNoiseFimNuNu σ x h α ν)⁻¹.trace

/-- Definitional expansion of `aOptimalityObjective`. -/
lemma aOptimalityObjective_def {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (h : Fin (K + 1) → ℂ) :
    aOptimalityObjective σ x α ν h =
      (whiteNoiseFimAlphaAlpha σ x h ν)⁻¹.trace + (whiteNoiseFimNuNu σ x h α ν)⁻¹.trace := by
  unfold aOptimalityObjective; rfl

/-- Nonnegativity of `aOptimalityObjective`. -/
theorem aOptimalityObjective_nonneg {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (h : Fin (K + 1) → ℂ) :
    0 ≤ aOptimalityObjective σ x α ν h := by
  rw [aOptimalityObjective_def]
  exact add_nonneg (whiteNoiseFimAlphaAlpha_posSemidef σ x h ν).inv.trace_nonneg
    (whiteNoiseFimNuNu_posSemidef σ x h α ν).inv.trace_nonneg

private lemma trace_pos_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < A.trace := by
  classical
  have hdiag : ∀ i : ι, 0 < A i i := fun i ↦ by
    have hne : (Pi.single (M := fun _ ↦ ℝ) i 1) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    have hpos := hA.dotProduct_mulVec_pos hne
    simpa [dotProduct, mulVec, Pi.single_apply] using hpos
  exact Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty

/-- Strict positivity of `aOptimalityObjective` on the nonsingular channel domain. -/
theorem aOptimalityObjective_pos {N K : ℕ} {σ : ℝ} {x : Fin N → ℝ}
    {α : Fin (K + 1) → ℂ} {ν : Fin (K + 1) → ℝ} {h : Fin (K + 1) → ℂ}
    (hh : IsNonsingularChannel σ x α ν h) :
    0 < aOptimalityObjective σ x α ν h := by
  rw [aOptimalityObjective_def]
  exact add_pos (trace_pos_of_posDef hh.1.inv) (trace_pos_of_posDef hh.2.inv)

private lemma trace_inv_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℝ) :
    (Matrix.reindex e e A)⁻¹.trace = A⁻¹.trace := by
  have hinv : (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e A⁻¹ := by
    by_cases h : IsUnit A.det
    · apply Matrix.inv_eq_right_inv
      ext i j
      have hmul := congrFun₂ (Matrix.mul_nonsing_inv A h) (e.symm i) (e.symm j)
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply] at hmul ⊢
      rw [Fintype.sum_equiv e.symm _ (fun k ↦ A (e.symm i) k * A⁻¹ k (e.symm j)) (fun _ ↦ rfl)]
      simpa using hmul
    · have h' : ¬ IsUnit (Matrix.reindex e e A).det := by
        simpa [Matrix.det_reindex_self] using h
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h]
      ext i j
      simp [Matrix.reindex_apply]
  rw [hinv]
  simpa [Matrix.trace, Matrix.reindex_apply] using
    Fintype.sum_equiv e.symm (fun i ↦ A⁻¹ (e.symm i) (e.symm i)) (fun i ↦ A⁻¹ i i) (fun _ ↦ rfl)

/-- **White-noise A-optimality CRLB trace lower bound** (Section IV, line 371): whenever the
full `3(K + 1) × 3(K + 1)` white-noise FIM `fullFim` is positive definite (`σ ≠ 0`),
`aOptimalityObjective σ x α ν h ≤ Tr(fullFim⁻¹)`. -/
theorem aOptimalityObjective_le_fullFim_inv_trace {N K : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x : Fin N → ℝ) (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ)
    (hF : (fullFim (fun n ↦ (x n : ℂ)) h α ν
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).PosDef) :
    aOptimalityObjective σ x α ν h ≤
      (fullFim (fun n ↦ (x n : ℂ)) h α ν
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))⁻¹.trace := by
  set R : Matrix (Fin N) (Fin N) ℂ := ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  rw [aOptimalityObjective_def,
    ← trace_inv_reindex (sumFinTwoEquiv (Fin (K + 1))),
    ← trace_inv_reindex (unitProdEquiv (Fin (K + 1))),
    whiteNoiseFimAlphaAlpha_eq_fimAlphaAlpha hσ,
    whiteNoiseFimNuNu_eq_fimNuNu hσ]
  rw [fullFim_def, fimNuAlpha_def] at hF ⊢
  exact trace_inv_fromBlocks_ge _ _ _ hF

/-- Unit-modulus IRS phase-shift vector
`\mathbf{v}_k = [e^{\mathrm{j}\phi_{k,1}}, \ldots, e^{\mathrm{j}\phi_{k,M}}]^{\top}`
(Eq. (21), lines 385–386, and line 399). -/
noncomputable def irsPhaseVec {M : ℕ} (φ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (φ m : ℂ))

/-- Definitional expansion of `irsPhaseVec`. -/
lemma irsPhaseVec_def {M : ℕ} (φ : Fin M → ℝ) :
    irsPhaseVec φ = fun m ↦ Complex.exp (Complex.I * (φ m : ℂ)) := by
  unfold irsPhaseVec; rfl

/-- Entrywise evaluation of `irsPhaseVec`. -/
@[simp, grind =]
lemma irsPhaseVec_apply {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    irsPhaseVec φ m = Complex.exp (Complex.I * (φ m : ℂ)) := by
  unfold irsPhaseVec; rfl

/-- Every entry of `irsPhaseVec` has unit modulus (`|[\mathbf{v}_k]_m| = 1`, line 386). -/
lemma norm_irsPhaseVec_apply {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) :
    ‖irsPhaseVec φ m‖ = 1 := by
  rw [irsPhaseVec_apply, Complex.norm_exp_I_mul_ofReal]

/-- `Matrix.diagonal (irsPhaseVec φ)` equals `unitModulusIrsPhaseMatrix φ` (Step 3 of Algorithm 1,
line 424). -/
lemma diagonal_irsPhaseVec_eq_unitModulusIrsPhaseMatrix {M : ℕ} (φ : Fin M → ℝ) :
    Matrix.diagonal (irsPhaseVec φ) = unitModulusIrsPhaseMatrix φ := by
  ext i j
  simp [Matrix.diagonal_apply, irsPhaseVec_apply, unitModulusIrsPhaseMatrix_def,
    irsPhaseMatrix_apply]

/-- Quadratic constraint form `\mathbf{v}_k^{\top} \mathbf{S}_k \mathbf{v}_k` equals the
double-bounce NLoS channel gain `nlosChannelGain` at `unitModulusIrsPhaseMatrix φ`. -/
theorem nlosQuadForm_irsPhaseVec_eq_nlosChannelGain {M : ℕ} (b_ir b_ti : Fin M → ℂ)
    (φ : Fin M → ℝ) :
    nlosQuadForm (nlosPathKernel b_ir b_ti) (irsPhaseVec φ) =
      nlosChannelGain b_ir b_ti (unitModulusIrsPhaseMatrix φ) := by
  rw [← diagonal_irsPhaseVec_eq_unitModulusIrsPhaseMatrix, nlosChannelGain_eq_quad]

/-- Augmented Lagrangian objective (Eq. (24), line 405, and Step 4 of Algorithm 1,
line 431):
`g(\mathbf{h}, \boldsymbol{\phi}) = f(\mathbf{h}) +
\sum_{k=1}^K \eta_k \lvert h_k - \mathbf{v}_k^{\top} \mathbf{S}_k \mathbf{v}_k \rvert^2`. -/
noncomputable def lagrangianObjective {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (h : Fin (K + 1) → ℂ) (φ : Fin K → Fin M → ℝ) : ℝ :=
  aOptimalityObjective σ x α ν h +
    ∑ k : Fin K, η k * ‖h k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2

/-- Definitional expansion of `lagrangianObjective`. -/
lemma lagrangianObjective_def {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (h : Fin (K + 1) → ℂ) (φ : Fin K → Fin M → ℝ) :
    lagrangianObjective σ x α ν S η h φ =
      aOptimalityObjective σ x α ν h +
        ∑ k : Fin K, η k * ‖h k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2 := by
  unfold lagrangianObjective; rfl

/-- When all Lagrange multipliers `η_k` are nonnegative, `lagrangianObjective` is nonnegative. -/
theorem lagrangianObjective_nonneg {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ) (hη : ∀ k, 0 ≤ η k)
    (h : Fin (K + 1) → ℂ) (φ : Fin K → Fin M → ℝ) :
    0 ≤ lagrangianObjective σ x α ν S η h φ := by
  rw [lagrangianObjective_def]
  exact add_nonneg (aOptimalityObjective_nonneg σ x α ν h)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (sq_nonneg _))

/-- One cyclic alternating-optimization (AO) step `(h, φ) ↦ (h', φ')` (Steps 6–7 of Algorithm 1,
lines 437–440) over the nonsingular FIM domain with positive penalty
multipliers `η_k > 0` (Eq. (24)) and fixed LoS channel `h' 0 = h 0`:
1. Every penalty multiplier satisfies `0 < η k`.
2. `h'` is nonsingular (`IsNonsingularChannel`) and preserves `h' 0 = h 0`.
3. `h'` minimizes `h_cand ↦ g(h_cand, φ)` over nonsingular channel vectors with `h_cand 0 = h 0`.
4. `φ'` minimizes `φ_cand ↦ g(h', φ_cand)` over all IRS phase vectors. -/
def IsAoStep {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (h h' : Fin (K + 1) → ℂ) (φ φ' : Fin K → Fin M → ℝ) : Prop :=
  (∀ k, 0 < η k) ∧
  IsNonsingularChannel σ x α ν h' ∧
  h' 0 = h 0 ∧
  (∀ h_cand : Fin (K + 1) → ℂ, IsNonsingularChannel σ x α ν h_cand → h_cand 0 = h 0 →
    lagrangianObjective σ x α ν S η h' φ ≤ lagrangianObjective σ x α ν S η h_cand φ) ∧
  (∀ φ_cand : Fin K → Fin M → ℝ,
    lagrangianObjective σ x α ν S η h' φ' ≤ lagrangianObjective σ x α ν S η h' φ_cand)

/-- Definitional expansion of `IsAoStep`. -/
lemma isAoStep_def {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (h h' : Fin (K + 1) → ℂ) (φ φ' : Fin K → Fin M → ℝ) :
    IsAoStep σ x α ν S η h h' φ φ' ↔
      (∀ k, 0 < η k) ∧
      IsNonsingularChannel σ x α ν h' ∧
      h' 0 = h 0 ∧
      (∀ h_cand : Fin (K + 1) → ℂ, IsNonsingularChannel σ x α ν h_cand → h_cand 0 = h 0 →
        lagrangianObjective σ x α ν S η h' φ ≤ lagrangianObjective σ x α ν S η h_cand φ) ∧
      (∀ φ_cand : Fin K → Fin M → ℝ,
        lagrangianObjective σ x α ν S η h' φ' ≤ lagrangianObjective σ x α ν S η h' φ_cand) := by
  unfold IsAoStep; rfl

/-- Every AO step enforces strictly positive penalty multipliers `η_k > 0`. -/
lemma isAoStep_pos_multipliers {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {h h' : Fin (K + 1) → ℂ} {φ φ' : Fin K → Fin M → ℝ}
    (hstep : IsAoStep σ x α ν S η h h' φ φ') :
    ∀ k, 0 < η k :=
  hstep.1

/-- Each AO step from a nonsingular channel `h` decreases or preserves the Lagrangian objective:
`g(h', φ') ≤ g(h, φ)`. -/
theorem isAoStep_le {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {h h' : Fin (K + 1) → ℂ} {φ φ' : Fin K → Fin M → ℝ}
    (hh : IsNonsingularChannel σ x α ν h)
    (hstep : IsAoStep σ x α ν S η h h' φ φ') :
    lagrangianObjective σ x α ν S η h' φ' ≤ lagrangianObjective σ x α ν S η h φ :=
  (hstep.2.2.2.2 φ).trans (hstep.2.2.2.1 h hh rfl)

/-- An infinite alternating-optimization trajectory `(hSeq, φSeq)` generated by Algorithm 1
(lines 434–442) with positive penalty multipliers `η_k > 0` starting from
a nonsingular initial channel `hSeq 0`. -/
def IsAoTrajectory {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (hSeq : ℕ → Fin (K + 1) → ℂ) (φSeq : ℕ → Fin K → Fin M → ℝ) : Prop :=
  (∀ k, 0 < η k) ∧
  IsNonsingularChannel σ x α ν (hSeq 0) ∧
  ∀ i : ℕ, IsAoStep σ x α ν S η (hSeq i) (hSeq (i + 1)) (φSeq i) (φSeq (i + 1))

/-- Definitional expansion of `IsAoTrajectory`. -/
lemma isAoTrajectory_def {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (hSeq : ℕ → Fin (K + 1) → ℂ) (φSeq : ℕ → Fin K → Fin M → ℝ) :
    IsAoTrajectory σ x α ν S η hSeq φSeq ↔
      (∀ k, 0 < η k) ∧
      IsNonsingularChannel σ x α ν (hSeq 0) ∧
      ∀ i : ℕ, IsAoStep σ x α ν S η (hSeq i) (hSeq (i + 1)) (φSeq i) (φSeq (i + 1)) := by
  unfold IsAoTrajectory; rfl

/-- Every AO trajectory enforces strictly positive penalty multipliers `η_k > 0`. -/
lemma isAoTrajectory_pos_multipliers {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ}
    {α : Fin (K + 1) → ℂ} {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {η : Fin K → ℝ} {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq) :
    ∀ k, 0 < η k :=
  htraj.1

/-- Every iterate along an AO trajectory remains in the nonsingular FIM domain. -/
theorem isAoTrajectory_nonsingular {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq) (i : ℕ) :
    IsNonsingularChannel σ x α ν (hSeq i) := by
  cases i with
  | zero => exact htraj.2.1
  | succ k => exact (htraj.2.2 k).2.1

/-- Every iterate along an AO trajectory preserves the physical LoS channel gain `hSeq 0 0`. -/
theorem isAoTrajectory_los_eq {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq) (i : ℕ) :
    hSeq i 0 = hSeq 0 0 := by
  induction i with
  | zero => rfl
  | succ k ih => exact (htraj.2.2 k).2.2.1.trans ih

/-- **Monotone descent of Algorithm 1** (Section IV, line 453): along any AO trajectory, the
Lagrangian objective sequence `i ↦ g(h^{(i)}, φ^{(i)})` is antitone. -/
theorem aoTrajectory_antitone {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq) :
    Antitone (fun i ↦ lagrangianObjective σ x α ν S η (hSeq i) (φSeq i)) :=
  antitone_nat_of_succ_le fun i ↦ isAoStep_le (isAoTrajectory_nonsingular htraj i) (htraj.2.2 i)

/-- **Objective value convergence of Algorithm 1** (Section IV, line 453): if the Lagrangian
values along an AO trajectory are bounded below, they converge to their infimum. -/
theorem aoTrajectory_tendsto {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq)
    (hbdd : BddBelow (Set.range (fun i ↦ lagrangianObjective σ x α ν S η (hSeq i) (φSeq i)))) :
    Filter.Tendsto (fun i ↦ lagrangianObjective σ x α ν S η (hSeq i) (φSeq i)) Filter.atTop
      (nhds (⨅ i, lagrangianObjective σ x α ν S η (hSeq i) (φSeq i))) :=
  tendsto_atTop_ciInf (aoTrajectory_antitone htraj) hbdd

/-- **Unconditional objective value convergence**: since the inverse white-noise FIM blocks are
positive semidefinite (hence have nonnegative trace) and any AO trajectory enforces strictly
positive multipliers `η_k > 0`, the Lagrangian objective sequence converges to its infimum. -/
theorem aoTrajectory_tendsto_of_posSemidef {N K M : ℕ} {σ : ℝ} {x : Fin N → ℝ}
    {α : Fin (K + 1) → ℂ} {ν : Fin (K + 1) → ℝ}
    {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    {hSeq : ℕ → Fin (K + 1) → ℂ} {φSeq : ℕ → Fin K → Fin M → ℝ}
    (htraj : IsAoTrajectory σ x α ν S η hSeq φSeq) :
    Filter.Tendsto (fun i ↦ lagrangianObjective σ x α ν S η (hSeq i) (φSeq i)) Filter.atTop
      (nhds (⨅ i, lagrangianObjective σ x α ν S η (hSeq i) (φSeq i))) := by
  refine aoTrajectory_tendsto htraj ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact lagrangianObjective_nonneg σ x α ν S η (fun k ↦ (htraj.1 k).le) (hSeq i) (φSeq i)

private lemma dotProduct_mulVec_le_dotProduct_self_mul_trace {ι : Type*} [Fintype ι]
    {N : Matrix ι ι ℝ} (hN : N.PosSemidef) (u : ι → ℝ) :
    u ⬝ᵥ (N *ᵥ u) ≤ (u ⬝ᵥ u) * N.trace := by
  classical
  have he : ∀ a b : ι,
      (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) ⬝ᵥ
        (N *ᵥ Pi.single (M := fun _ ↦ ℝ) b (1 : ℝ)) = N a b := by
    intro a b
    simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsym : ∀ a b : ι, N b a = N a b := fun a b ↦ by
    simpa [conjTranspose_apply] using congrFun₂ hN.isHermitian.eq a b
  have hnonneg :
      0 ≤ ∑ i : ι, ∑ j : ι,
        (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
          u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) ⬝ᵥ
          (N *ᵥ (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
            u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg
      (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
        u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))
  have hexpand :
      (∑ i : ι, ∑ j : ι,
        (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
          u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) ⬝ᵥ
          (N *ᵥ (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
            u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)))) =
        2 * ((u ⬝ᵥ u) * N.trace - u ⬝ᵥ (N *ᵥ u)) := by
    have hterm : ∀ i j : ι,
        (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
          u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) ⬝ᵥ
          (N *ᵥ (u i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) -
            u j • Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ))) =
          u i * u i * N j j - 2 * (u i * (N i j * u j)) + u j * u j * N i i := by
      intro i j
      simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hsym]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ i : ι, ∑ j : ι, u i * u i * N j j) = (u ⬝ᵥ u) * N.trace := by
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      rfl
    have hs2 : (∑ i : ι, ∑ j : ι, 2 * (u i * (N i j * u j))) = 2 * (u ⬝ᵥ (N *ᵥ u)) := by
      simp_rw [← Finset.mul_sum]
      rfl
    have hs3 : (∑ i : ι, ∑ j : ι, u j * u j * N i i) = (u ⬝ᵥ u) * N.trace := by
      rw [Finset.sum_comm]
      exact hs1
    rw [hs1, hs2, hs3]
    ring
  linarith

private lemma dotProduct_self_le_dotProduct_mulVec_mul_trace_inv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) (u : ι → ℝ) :
    u ⬝ᵥ u ≤ (u ⬝ᵥ (M *ᵥ u)) * M⁻¹.trace := by
  by_cases hu : u = 0
  · simp [hu]
  · have ha : 0 < u ⬝ᵥ (M *ᵥ u) := by simpa using hM.dotProduct_mulVec_pos hu
    have hb : 0 < u ⬝ᵥ (M⁻¹ *ᵥ u) := by simpa using hM.inv.dotProduct_mulVec_pos hu
    have hc_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hc : 0 < u ⬝ᵥ u := lt_of_le_of_ne hc_nonneg fun h0 ↦ hu <|
      dotProduct_star_self_eq_zero.mp (by simpa using h0.symm)
    set t : ℝ := (u ⬝ᵥ u) / (u ⬝ᵥ (M⁻¹ *ᵥ u))
    let _ : Invertible M := hM.isUnit.invertible
    have hMinv : M *ᵥ (M⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hinvM : (M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u := by
      rw [dotProduct_mulVec, ← Matrix.vecMul_transpose,
        show M⁻¹ᵀ = M⁻¹ from by simpa [conjTranspose_eq_transpose_of_trivial] using
          hM.inv.isHermitian.eq,
        Matrix.vecMul_vecMul, Matrix.inv_mul_of_invertible, Matrix.vecMul_one]
    have hquad : 0 ≤ (u - t • (M⁻¹ *ᵥ u)) ⬝ᵥ (M *ᵥ (u - t • (M⁻¹ *ᵥ u))) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (u - t • (M⁻¹ *ᵥ u))
    have hexp :
        (u - t • (M⁻¹ *ᵥ u)) ⬝ᵥ (M *ᵥ (u - t • (M⁻¹ *ᵥ u))) =
          u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMinv, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hinvM, dotProduct_comm (M⁻¹ *ᵥ u) u]
      ring
    rw [hexp] at hquad
    have hcs : (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
      have ht : u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ (M⁻¹ *ᵥ u)) =
          u ⬝ᵥ (M *ᵥ u) - (u ⬝ᵥ u) ^ 2 / (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
        dsimp [t]
        field_simp [hb.ne']
        ring
      have hle : (u ⬝ᵥ u) ^ 2 / (u ⬝ᵥ (M⁻¹ *ᵥ u)) ≤ u ⬝ᵥ (M *ᵥ u) := sub_nonneg.mp (ht ▸ hquad)
      exact (div_le_iff₀ hb).mp hle
    have htr := dotProduct_mulVec_le_dotProduct_self_mul_trace hM.inv.posSemidef u
    have hprod : (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * ((u ⬝ᵥ u) * M⁻¹.trace) :=
      hcs.trans (mul_le_mul_of_nonneg_left htr ha.le)
    have hfinal : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ ((u ⬝ᵥ (M *ᵥ u)) * M⁻¹.trace) * (u ⬝ᵥ u) := by
      linarith [sq (u ⬝ᵥ u)]
    exact le_of_mul_le_mul_right hfinal hc

open scoped Kronecker in
private lemma continuous_whiteNoiseFimAlphaAlpha {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (ν : Fin (K + 1) → ℝ) :
    Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ whiteNoiseFimAlphaAlpha σ x h_cand ν) := by
  simp_rw [whiteNoiseFimAlphaAlpha_def]
  have hmat : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦
      (rowOneIKroneckerSq ⊗ₖ
        Matrix.hadamard (channelOuterTranspose h_cand)
          (dopplerGramMatrix x ν)).map Complex.re) := by
    refine Continuous.matrix_map ?_ Complex.continuous_re
    refine continuous_matrix fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
    simp only [Matrix.kronecker_apply, Matrix.hadamard_apply, channelOuterTranspose_apply]
    have h1 : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ h_cand j) := continuous_apply j
    have h2 : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ star (h_cand i)) :=
      continuous_star.comp (continuous_apply i)
    exact continuous_const.mul ((h1.mul h2).mul continuous_const)
  exact hmat.const_smul (2 / σ ^ 2)

open scoped Kronecker in
private lemma continuous_whiteNoiseFimNuNu {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ whiteNoiseFimNuNu σ x h_cand α ν) := by
  simp_rw [whiteNoiseFimNuNu_def]
  have hhad : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦
      Matrix.hadamard (channelOuterTranspose h_cand) (dopplerDerivGramMatrix x ν)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.hadamard_apply, channelOuterTranspose_apply]
    have h1 : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ h_cand j) := continuous_apply j
    have h2 : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦ star (h_cand i)) :=
      continuous_star.comp (continuous_apply i)
    exact (h1.mul h2).mul continuous_const
  have hmat : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦
      ((Matrix.replicateCol (Fin 1) α ⊗ₖ
          (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
        (selectionBlockMatrix K)ᴴ *
        Matrix.hadamard (channelOuterTranspose h_cand) (dopplerDerivGramMatrix x ν) *
        selectionBlockMatrix K *
        (Matrix.replicateCol (Fin 1) α ⊗ₖ
          (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))).map Complex.re) :=
    Continuous.matrix_map
      (((continuous_const.matrix_mul hhad).matrix_mul continuous_const).matrix_mul
        continuous_const)
      Complex.continuous_re
  exact hmat.const_smul (2 / σ ^ 2)

private lemma continuousOn_trace_inv_of_posDef {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace β] {A : β → Matrix ι ι ℝ} {s : Set β}
    (hA : Continuous A) (hPos : ∀ c ∈ s, (A c).PosDef) :
    ContinuousOn (fun c ↦ (A c)⁻¹.trace) s := by
  have hinv_det : ContinuousOn (fun c ↦ (A c).det⁻¹) s :=
    hA.matrix_det.continuousOn.inv₀ fun c hc ↦ (hPos c hc).det_pos.ne'
  have hadj_tr : Continuous (fun c ↦ (A c).adjugate.trace) := hA.matrix_adjugate.matrix_trace
  have hmul : ContinuousOn (fun c ↦ (A c).det⁻¹ * (A c).adjugate.trace) s :=
    hinv_det.mul hadj_tr.continuousOn
  simpa [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.trace_smul, smul_eq_mul] using hmul

private lemma irsPhaseVec_shift_two_pi {M : ℕ} (φ : Fin M → ℝ) (m : Fin M) (z : ℤ) :
    irsPhaseVec (fun j ↦ φ j - 2 * Real.pi * (z : ℝ)) m = irsPhaseVec φ m := by
  simp only [irsPhaseVec_apply]
  have hexp : Complex.I * ((φ m - 2 * Real.pi * (z : ℝ) : ℝ) : ℂ) =
      Complex.I * (φ m : ℂ) + ((-z : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_nlosQuadForm_irsPhaseVec {M : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) :
    Continuous (fun ψ : Fin M → ℝ ↦ nlosQuadForm S (irsPhaseVec ψ)) := by
  simp_rw [nlosQuadForm_eq_sum]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hi : Continuous (fun ψ : Fin M → ℝ ↦ irsPhaseVec ψ i) := by
    simp_rw [irsPhaseVec_apply]
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))
  have hj : Continuous (fun ψ : Fin M → ℝ ↦ irsPhaseVec ψ j) := by
    simp_rw [irsPhaseVec_apply]
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
  exact (hi.mul continuous_const).mul hj

/-- **Existence of an alternating-optimization step** (Algorithm 1,
lines 437–440): from any nonsingular channel vector `h`, phase vector `φ`, and positive penalty
multipliers `η_k > 0`, there exists a cyclic AO update `(h', φ')` satisfying `IsAoStep`. -/
theorem exists_isAoStep {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (hη : ∀ k, 0 < η k) (h : Fin (K + 1) → ℂ) (hh : IsNonsingularChannel σ x α ν h)
    (φ : Fin K → Fin M → ℝ) :
    ∃ h' φ', IsAoStep σ x α ν S η h h' φ φ' := by
  set g₀ : ℝ := lagrangianObjective σ x α ν S η h φ
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]
    rw [lagrangianObjective_def]
    exact add_pos_of_pos_of_nonneg (aOptimalityObjective_pos hh)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _))
  let K_box : Set (Fin (K + 1) → ℂ) :=
    { h_cand | h_cand 0 = h 0 ∧
      (∀ k : Fin K, η k * ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2 ≤ g₀) ∧
      (∀ u : Fin 2 × Fin (K + 1) → ℝ,
        u ⬝ᵥ u ≤ (u ⬝ᵥ (whiteNoiseFimAlphaAlpha σ x h_cand ν *ᵥ u)) * g₀) ∧
      (∀ v : Fin 1 × Fin (K + 1) → ℝ,
        v ⬝ᵥ v ≤ (v ⬝ᵥ (whiteNoiseFimNuNu σ x h_cand α ν *ᵥ v)) * g₀) }
  have hmem_of_le : ∀ h_cand : Fin (K + 1) → ℂ, IsNonsingularChannel σ x α ν h_cand →
      h_cand 0 = h 0 → lagrangianObjective σ x α ν S η h_cand φ ≤ g₀ → h_cand ∈ K_box := by
    intro h_cand hh_cand h0 hg
    refine ⟨h0, fun k ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · have hk_sum : η k * ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2 ≤
          ∑ j : Fin K, η j * ‖h_cand j.succ - nlosQuadForm (S j) (irsPhaseVec (φ j))‖ ^ 2 := by
        refine Finset.single_le_sum
          (f := fun j : Fin K ↦ η j * ‖h_cand j.succ - nlosQuadForm (S j) (irsPhaseVec (φ j))‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _)) (Finset.mem_univ k)
      have h_obj : ∑ j : Fin K, η j * ‖h_cand j.succ - nlosQuadForm (S j) (irsPhaseVec (φ j))‖ ^ 2 ≤
          lagrangianObjective σ x α ν S η h_cand φ := by
        rw [lagrangianObjective_def]
        exact le_add_of_nonneg_left (aOptimalityObjective_nonneg σ x α ν h_cand)
      exact (hk_sum.trans h_obj).trans hg
    · have htr_le : (whiteNoiseFimAlphaAlpha σ x h_cand ν)⁻¹.trace ≤ g₀ := by
        have h1 : (whiteNoiseFimAlphaAlpha σ x h_cand ν)⁻¹.trace ≤
            aOptimalityObjective σ x α ν h_cand := by
          rw [aOptimalityObjective_def]
          exact le_add_of_nonneg_right
            (whiteNoiseFimNuNu_posSemidef σ x h_cand α ν).inv.trace_nonneg
        have h2 : aOptimalityObjective σ x α ν h_cand ≤
            lagrangianObjective σ x α ν S η h_cand φ := by
          rw [lagrangianObjective_def]
          exact le_add_of_nonneg_right
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _))
        exact (h1.trans h2).trans hg
      have hquad_nonneg : 0 ≤ u ⬝ᵥ (whiteNoiseFimAlphaAlpha σ x h_cand ν *ᵥ u) := by
        simpa using hh_cand.1.posSemidef.dotProduct_mulVec_nonneg u
      exact (dotProduct_self_le_dotProduct_mulVec_mul_trace_inv hh_cand.1 u).trans
        (mul_le_mul_of_nonneg_left htr_le hquad_nonneg)
    · have htr_le : (whiteNoiseFimNuNu σ x h_cand α ν)⁻¹.trace ≤ g₀ := by
        have h1 : (whiteNoiseFimNuNu σ x h_cand α ν)⁻¹.trace ≤
            aOptimalityObjective σ x α ν h_cand := by
          rw [aOptimalityObjective_def]
          exact le_add_of_nonneg_left
            (whiteNoiseFimAlphaAlpha_posSemidef σ x h_cand ν).inv.trace_nonneg
        have h2 : aOptimalityObjective σ x α ν h_cand ≤
            lagrangianObjective σ x α ν S η h_cand φ := by
          rw [lagrangianObjective_def]
          exact le_add_of_nonneg_right
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _))
        exact (h1.trans h2).trans hg
      have hquad_nonneg : 0 ≤ v ⬝ᵥ (whiteNoiseFimNuNu σ x h_cand α ν *ᵥ v) := by
        simpa using hh_cand.2.posSemidef.dotProduct_mulVec_nonneg v
      exact (dotProduct_self_le_dotProduct_mulVec_mul_trace_inv hh_cand.2 v).trans
        (mul_le_mul_of_nonneg_left htr_le hquad_nonneg)
  have hh_mem : h ∈ K_box := hmem_of_le h hh rfl le_rfl
  have hns_box : ∀ h_cand ∈ K_box, IsNonsingularChannel σ x α ν h_cand := by
    intro h_cand hc
    rw [isNonsingularChannel_def]
    refine ⟨?_, ?_⟩
    · refine PosDef.of_dotProduct_mulVec_pos
        (whiteNoiseFimAlphaAlpha_posSemidef σ x h_cand ν).isHermitian fun u hu ↦ ?_
      have hpos_uu : 0 < u ⬝ᵥ u := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)) fun h0 ↦ hu <|
        dotProduct_star_self_eq_zero.mp (by simpa using h0.symm)
      have hle := hc.2.2.1 u
      by_contra hnot
      have hnonpos : u ⬝ᵥ (whiteNoiseFimAlphaAlpha σ x h_cand ν *ᵥ u) ≤ 0 := le_of_not_gt hnot
      have : u ⬝ᵥ u ≤ 0 := hle.trans (mul_nonpos_of_nonpos_of_nonneg hnonpos hg₀_pos.le)
      linarith
    · refine PosDef.of_dotProduct_mulVec_pos
        (whiteNoiseFimNuNu_posSemidef σ x h_cand α ν).isHermitian fun v hv ↦ ?_
      have hpos_vv : 0 < v ⬝ᵥ v := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) fun h0 ↦ hv <|
        dotProduct_star_self_eq_zero.mp (by simpa using h0.symm)
      have hle := hc.2.2.2 v
      by_contra hnot
      have hnonpos : v ⬝ᵥ (whiteNoiseFimNuNu σ x h_cand α ν *ᵥ v) ≤ 0 := le_of_not_gt hnot
      have : v ⬝ᵥ v ≤ 0 := hle.trans (mul_nonpos_of_nonpos_of_nonneg hnonpos hg₀_pos.le)
      linarith
  have hclosed : IsClosed K_box := by
    have h0_cl : IsClosed { h_cand : Fin (K + 1) → ℂ | h_cand 0 = h 0 } :=
      isClosed_singleton.preimage (continuous_apply 0)
    have hk_cl : IsClosed { h_cand : Fin (K + 1) → ℂ | ∀ k : Fin K,
        η k * ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2 ≤ g₀ } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
      exact continuous_const.mul
        ((((continuous_apply k.succ).sub continuous_const).norm).pow 2)
    have hA_cont := continuous_whiteNoiseFimAlphaAlpha σ x ν
    have hu_cl : IsClosed { h_cand : Fin (K + 1) → ℂ | ∀ u : Fin 2 × Fin (K + 1) → ℝ,
        u ⬝ᵥ u ≤ (u ⬝ᵥ (whiteNoiseFimAlphaAlpha σ x h_cand ν *ᵥ u)) * g₀ } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun u ↦ isClosed_le continuous_const ?_
      exact (continuous_const.dotProduct
        (hA_cont.matrix_mulVec continuous_const)).mul continuous_const
    have hN_cont := continuous_whiteNoiseFimNuNu σ x α ν
    have hv_cl : IsClosed { h_cand : Fin (K + 1) → ℂ | ∀ v : Fin 1 × Fin (K + 1) → ℝ,
        v ⬝ᵥ v ≤ (v ⬝ᵥ (whiteNoiseFimNuNu σ x h_cand α ν *ᵥ v)) * g₀ } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
      exact (continuous_const.dotProduct
        (hN_cont.matrix_mulVec continuous_const)).mul continuous_const
    exact h0_cl.inter (hk_cl.inter (hu_cl.inter hv_cl))
  let R : Fin (K + 1) → ℝ := Fin.cases ‖h 0‖ fun k ↦
    Real.sqrt (g₀ / η k) + ‖nlosQuadForm (S k) (irsPhaseVec (φ k))‖
  have hsub_pi : K_box ⊆ Set.pi Set.univ fun j ↦ Metric.closedBall (0 : ℂ) (R j) := by
    intro h_cand hc j _
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [R, hc.1]
    · have hsq : ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2 ≤ g₀ / η k :=
        (le_div_iff₀ (hη k)).mpr (by simpa [mul_comm] using hc.2.1 k)
      have hdiff : ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ≤
          Real.sqrt (g₀ / η k) := Real.le_sqrt_of_sq_le hsq
      have htri : ‖h_cand k.succ‖ ≤
          ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ +
            ‖nlosQuadForm (S k) (irsPhaseVec (φ k))‖ := by
        simpa using norm_add_le (h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k)))
          (nlosQuadForm (S k) (irsPhaseVec (φ k)))
      simpa [R] using htri.trans (add_le_add hdiff le_rfl)
  have hcompact_K : IsCompact K_box :=
    (isCompact_univ_pi fun j ↦ isCompact_closedBall (0 : ℂ) (R j)).of_isClosed_subset hclosed
      hsub_pi
  have hcont_h : ContinuousOn (fun h_cand ↦ lagrangianObjective σ x α ν S η h_cand φ) K_box := by
    simp_rw [lagrangianObjective_def, aOptimalityObjective_def]
    have h1 := continuousOn_trace_inv_of_posDef (continuous_whiteNoiseFimAlphaAlpha σ x ν)
      fun c hc ↦ (hns_box c hc).1
    have h2 := continuousOn_trace_inv_of_posDef (continuous_whiteNoiseFimNuNu σ x α ν)
      fun c hc ↦ (hns_box c hc).2
    have h3 : Continuous (fun h_cand : Fin (K + 1) → ℂ ↦
        ∑ k : Fin K, η k * ‖h_cand k.succ - nlosQuadForm (S k) (irsPhaseVec (φ k))‖ ^ 2) :=
      continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((((continuous_apply k.succ).sub continuous_const).norm).pow 2)
    exact (h1.add h2).add h3.continuousOn
  obtain ⟨h', hh'_mem, hh'_min⟩ := hcompact_K.exists_isMinOn ⟨h, hh_mem⟩ hcont_h
  have hh'_ns : IsNonsingularChannel σ x α ν h' := hns_box h' hh'_mem
  have hh'_0 : h' 0 = h 0 := hh'_mem.1
  have hh'_global : ∀ h_cand : Fin (K + 1) → ℂ, IsNonsingularChannel σ x α ν h_cand →
      h_cand 0 = h 0 →
      lagrangianObjective σ x α ν S η h' φ ≤ lagrangianObjective σ x α ν S η h_cand φ := by
    intro h_cand hh_cand h0
    by_cases hle : lagrangianObjective σ x α ν S η h_cand φ ≤ g₀
    · exact hh'_min (hmem_of_le h_cand hh_cand h0 hle)
    · have hh'_le_g0 : lagrangianObjective σ x α ν S η h' φ ≤ g₀ := hh'_min hh_mem
      exact hh'_le_g0.trans (le_of_not_ge hle)
  let B_φ : Set (Fin K → Fin M → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hcompact_B : IsCompact B_φ :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne_B : (0 : Fin K → Fin M → ℝ) ∈ B_φ := fun _ _ _ _ ↦
    ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  have hcont_φ : ContinuousOn (fun φ_cand ↦ lagrangianObjective σ x α ν S η h' φ_cand) B_φ := by
    simp_rw [lagrangianObjective_def]
    refine continuous_const.continuousOn.add (Continuous.continuousOn ?_)
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hq : Continuous (fun φ_cand : Fin K → Fin M → ℝ ↦
        nlosQuadForm (S k) (irsPhaseVec (φ_cand k))) :=
      (continuous_nlosQuadForm_irsPhaseVec (S k)).comp (continuous_apply k)
    exact continuous_const.mul (((continuous_const.sub hq).norm).pow 2)
  obtain ⟨φ', _, hφ'_min⟩ := hcompact_B.exists_isMinOn ⟨0, hne_B⟩ hcont_φ
  have hφ'_global : ∀ φ_cand : Fin K → Fin M → ℝ,
      lagrangianObjective σ x α ν S η h' φ' ≤ lagrangianObjective σ x α ν S η h' φ_cand := by
    intro φ_cand
    let φ_shift : Fin K → Fin M → ℝ :=
      fun k m ↦ φ_cand k m - 2 * Real.pi * (⌊φ_cand k m / (2 * Real.pi)⌋ : ℝ)
    have hmem_shift : φ_shift ∈ B_φ := by
      intro k _ m _
      have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
      have hfl := Int.floor_le (φ_cand k m / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (φ_cand k m / (2 * Real.pi))
      have h1 : 2 * Real.pi * (⌊φ_cand k m / (2 * Real.pi)⌋ : ℝ) ≤ φ_cand k m := by
        have := mul_le_mul_of_nonneg_left hfl h2pi.le
        rwa [mul_div_cancel₀ _ h2pi.ne'] at this
      have h2 : φ_cand k m < 2 * Real.pi * ((⌊φ_cand k m / (2 * Real.pi)⌋ : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hlt h2pi
        rwa [mul_div_cancel₀ _ h2pi.ne'] at this
      exact ⟨sub_nonneg.mpr h1, by linarith⟩
    have heq_shift :
        lagrangianObjective σ x α ν S η h' φ_shift =
          lagrangianObjective σ x α ν S η h' φ_cand := by
      simp only [lagrangianObjective_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv : irsPhaseVec (φ_shift k) = irsPhaseVec (φ_cand k) := by
        ext m
        exact irsPhaseVec_shift_two_pi (φ_cand k) m ⌊φ_cand k m / (2 * Real.pi)⌋
      rw [hv]
    exact (hφ'_min hmem_shift).trans_eq heq_shift
  exact ⟨h', φ', hη, hh'_ns, hh'_0, hh'_global, hφ'_global⟩

/-- **Existence of an infinite alternating-optimization trajectory** (Algorithm 1,
lines 434–442): from any nonsingular initial channel `h₀`, initial phase
vector `φ₀`, and positive penalty multipliers `η_k > 0`, there exists a sequence `(hSeq, φSeq)`
starting at `(h₀, φ₀)` and satisfying `IsAoTrajectory`. -/
theorem exists_isAoTrajectory {N K M : ℕ} (σ : ℝ) (x : Fin N → ℝ) (α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (S : Fin K → Matrix (Fin M) (Fin M) ℂ) (η : Fin K → ℝ)
    (hη : ∀ k, 0 < η k) (h₀ : Fin (K + 1) → ℂ) (hh₀ : IsNonsingularChannel σ x α ν h₀)
    (φ₀ : Fin K → Fin M → ℝ) :
    ∃ hSeq φSeq, hSeq 0 = h₀ ∧ φSeq 0 = φ₀ ∧ IsAoTrajectory σ x α ν S η hSeq φSeq := by
  let State :=
    { p : (Fin (K + 1) → ℂ) × (Fin K → Fin M → ℝ) // IsNonsingularChannel σ x α ν p.1 }
  let step : State → State := fun s ↦
    let ex := exists_isAoStep σ x α ν S η hη s.1.1 s.2 s.1.2
    let h' := Classical.choose ex
    let φ' := Classical.choose (Classical.choose_spec ex)
    have hstep : IsAoStep σ x α ν S η s.1.1 h' s.1.2 φ' :=
      Classical.choose_spec (Classical.choose_spec ex)
    ⟨(h', φ'), hstep.2.1⟩
  let seq : ℕ → State := Nat.rec ⟨(h₀, φ₀), hh₀⟩ fun _ s ↦ step s
  refine ⟨fun i ↦ (seq i).1.1, fun i ↦ (seq i).1.2, rfl, rfl, hη, hh₀, fun i ↦ ?_⟩
  exact Classical.choose_spec (Classical.choose_spec
    (exists_isAoStep σ x α ν S η hη (seq i).1.1 (seq i).2 (seq i).1.2))

/-- **Termination threshold bounds** (Step 9 of Algorithm 1, line 443, and line 454): if
`g(h_end, φ_end) ≤ ε` with `η_k ≥ 0`, then both the A-optimality objective `f(h_end)` and the
weighted quadratic constraint penalty are bounded above by `ε`. -/
theorem aoThreshold_bounds {N K M : ℕ} {σ ε : ℝ} {x : Fin N → ℝ} {α : Fin (K + 1) → ℂ}
    {ν : Fin (K + 1) → ℝ} {S : Fin K → Matrix (Fin M) (Fin M) ℂ} {η : Fin K → ℝ}
    (hη : ∀ k, 0 ≤ η k) {h_end : Fin (K + 1) → ℂ} {φ_end : Fin K → Fin M → ℝ}
    (hε : lagrangianObjective σ x α ν S η h_end φ_end ≤ ε) :
    aOptimalityObjective σ x α ν h_end ≤ ε ∧
      ∑ k : Fin K, η k * ‖h_end k.succ - nlosQuadForm (S k) (irsPhaseVec (φ_end k))‖ ^ 2 ≤ ε := by
  rw [lagrangianObjective_def] at hε
  have hf : 0 ≤ aOptimalityObjective σ x α ν h_end := aOptimalityObjective_nonneg σ x α ν h_end
  have hpen :
      0 ≤ ∑ k : Fin K, η k * ‖h_end k.succ - nlosQuadForm (S k) (irsPhaseVec (φ_end k))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2210_05812
