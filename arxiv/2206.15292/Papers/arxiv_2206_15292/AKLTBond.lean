module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.AKLTDesign
public import Papers.arxiv_2206_15292.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# AKLT Bond Verification Operators, Overlap Traces, and Isotropic Spectral Gap

This module formalizes Section 5 and Appendix C of Zhu, Li, and Chen (`arXiv:2206.15292v1`)
under standard
Lean axioms.

## Main declarations

- `BondSpace`, `bondCoherentPlus`, `bondCoherentMinus`, `bondMaxSpinProj`, `bondLowSpinProj`,
  `bondTestProj`: two-spin bond space, maximum-spin projector `P_e`, low-spin projector
  `Q_e = 1 - P_e`, and bond test projector `R_{e, r}`.
- `bondTestProj_sub_overlap_trace`, `bondTestProj_sub_overlap_trace_eq_even_sum`: closed-form and
  even-binomial overlap trace formulas for `tr[(R_{e, r} - Q_e)(R_{e, s} - Q_e)]`.
- `bondVerificationOp`, `isSubspaceTest_bondVerificationOp`, `trace_bondVerificationOp`,
  `subspaceSpectralGap_bondVerificationOp_concave`,
  `subspaceSpectralGap_bondVerificationOp_map_orth`: bond verification operator `Ω_e(μ)`,
  concavity in `μ`, and orthogonal invariance on `S²`.
- `bondVerificationOp_sub_sq_trace_ge`, `bondVerificationOp_sub_sq_trace_eq_iff`: sharp lower
  bound on `tr[(Ω_e(μ) - Q_e)²]` and equality iff `symmetrizeSphereMeasure μ` is a
  `(d₁ + d₂)`-design.
- `bondVerificationOp_isotropic`, `subspaceSpectralGap_bondVerificationOp_isotropic`,
  `subspaceSpectralGap_bondVerificationOp_le_isotropic`: isotropic bond operator, exact spectral gap
  `2 / (d₁ + d₂ + 1)`, and optimality over all sphere distributions.

## Source correspondence

- `\label{sec:AKLT}`,
  `\label{eq:OmegaemuTr}` (`EVGS.tex`): `BondSpace`,
  `bondCoherentPlus`, `bondCoherentMinus`, `bondMaxSpinProj`, `bondLowSpinProj`, `bondTestProj`,
  `trace_bondTestProj`, `bondVerificationOp`, `trace_bondVerificationOp`.
- `\label{pro:numu}` (`EVGS.tex`):
  `subspaceSpectralGap_bondVerificationOp_concave`,
  `subspaceSpectralGap_bondVerificationOp_map_orth`.
- `\label{eq:Omegaiso}` (`EVGS.tex`):
  `bondVerificationOp_isotropic`, `subspaceSpectralGap_bondVerificationOp_isotropic`,
  `subspaceSpectralGap_bondVerificationOp_le_isotropic`.
- `\label{lem:trOmegamu2LB}`,
  `\label{eq:trOmegamu2LBProof}` (`EVGS.tex`):
  `trace_bondVerificationOp_sub_sq_eq_framePotential`, `bondVerificationOp_sub_sq_trace_ge`,
  `bondVerificationOp_sub_sq_trace_eq_iff`.
- `\label{lem:ErEsOverlap}`,
  `\label{eq:ErEsOverlapProof2}` (`EVGS.tex`):
  `norm_inner_bondCoherentPlus_sq`, `norm_inner_bondCoherentPlus_bondCoherentMinus_sq`,
  `bondTestProj_sub_bondLowSpinProj`, `bondTestProj_sub_overlap_trace`,
  `bondTestProj_sub_overlap_trace_eq_even_sum`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex InnerProductSpace
open scoped ENNReal BigOperators

namespace Papers.arxiv_2206_15292

/-- Two-spin bond Hilbert space `ℂ^(d₁ + 1) ⊗ ℂ^(d₂ + 1)` with spin values `S₁ = d₁ / 2`,
`S₂ = d₂ / 2`, and maximum total spin `S_e = (d₁ + d₂) / 2`. -/
abbrev BondSpace (d₁ d₂ : ℕ) : Type :=
  EuclideanSpace ℂ (Fin (d₁ + 1) × Fin (d₂ + 1))

/-- Product state `ψ₁ ⊗ ψ₂` in `BondSpace d₁ d₂`. -/
noncomputable def bondTensorVec {d₁ d₂ : ℕ} (ψ₁ : EuclideanSpace ℂ (Fin (d₁ + 1)))
    (ψ₂ : EuclideanSpace ℂ (Fin (d₂ + 1))) : BondSpace d₁ d₂ :=
  WithLp.toLp 2 fun p ↦ ψ₁ p.1 * ψ₂ p.2

/-- Entrywise evaluation of `bondTensorVec`. -/
@[simp] theorem bondTensorVec_apply {d₁ d₂ : ℕ} (ψ₁ : EuclideanSpace ℂ (Fin (d₁ + 1)))
    (ψ₂ : EuclideanSpace ℂ (Fin (d₂ + 1))) (p : Fin (d₁ + 1) × Fin (d₂ + 1)) :
    bondTensorVec ψ₁ ψ₂ p = ψ₁ p.1 * ψ₂ p.2 := by
  rfl

private lemma inner_bondTensorVec {d₁ d₂ : ℕ} (ψ₁ φ₁ : EuclideanSpace ℂ (Fin (d₁ + 1)))
    (ψ₂ φ₂ : EuclideanSpace ℂ (Fin (d₂ + 1))) :
    inner ℂ (bondTensorVec ψ₁ ψ₂) (bondTensorVec φ₁ φ₂) =
      inner ℂ ψ₁ φ₁ * inner ℂ ψ₂ φ₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bondTensorVec_apply, RCLike.inner_apply, map_mul]; ring

/-- Product spin coherent state `|+⟩_{e, r} = |+⟩_{d₁, r} ⊗ |+⟩_{d₂, r}`. -/
noncomputable def bondCoherentPlus (d₁ d₂ : ℕ) (r : Sphere3) : BondSpace d₁ d₂ :=
  bondTensorVec (spinCoherentPlus d₁ r) (spinCoherentPlus d₂ r)

/-- Definitional unfolding of `bondCoherentPlus`. -/
theorem bondCoherentPlus_def (d₁ d₂ : ℕ) (r : Sphere3) :
    bondCoherentPlus d₁ d₂ r =
      bondTensorVec (spinCoherentPlus d₁ r) (spinCoherentPlus d₂ r) := by
  rfl

/-- Product spin coherent state `|-⟩_{e, r} = |-⟩_{d₁, r} ⊗ |-⟩_{d₂, r}`. -/
noncomputable def bondCoherentMinus (d₁ d₂ : ℕ) (r : Sphere3) : BondSpace d₁ d₂ :=
  bondTensorVec (spinCoherentMinus d₁ r) (spinCoherentMinus d₂ r)

/-- Definitional unfolding of `bondCoherentMinus`. -/
theorem bondCoherentMinus_def (d₁ d₂ : ℕ) (r : Sphere3) :
    bondCoherentMinus d₁ d₂ r =
      bondTensorVec (spinCoherentMinus d₁ r) (spinCoherentMinus d₂ r) := by
  rfl

/-- Antipodal relation `bondCoherentPlus d₁ d₂ (-r) = bondCoherentMinus d₁ d₂ r`. -/
@[simp] theorem bondCoherentPlus_neg (d₁ d₂ : ℕ) (r : Sphere3) :
    bondCoherentPlus d₁ d₂ (-r) = bondCoherentMinus d₁ d₂ r := by
  rw [bondCoherentPlus_def, spinCoherentPlus_neg, spinCoherentPlus_neg, bondCoherentMinus_def]

/-- Antipodal relation `bondCoherentMinus d₁ d₂ (-r) = bondCoherentPlus d₁ d₂ r`. -/
@[simp]
theorem bondCoherentMinus_neg (d₁ d₂ : ℕ) (r : Sphere3) :
    bondCoherentMinus d₁ d₂ (-r) = bondCoherentPlus d₁ d₂ r := by
  rw [bondCoherentMinus_def, spinCoherentMinus_neg, spinCoherentMinus_neg, bondCoherentPlus_def]

/-- Coupled Dicke basis vector `Φ_{d₁, d₂}(M)` (`0 ≤ M ≤ d₁ + d₂`) spanning the maximum total spin
`S_e = (d₁ + d₂) / 2` subspace of `BondSpace d₁ d₂`. -/
noncomputable def bondMaxSpinBasisVec (d₁ d₂ : ℕ) (M : Fin (d₁ + d₂ + 1)) : BondSpace d₁ d₂ :=
  WithLp.toLp 2 fun p ↦
    if p.1.1 + p.2.1 = M.1 then
      ((((d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) /
        ((d₁ + d₂).choose M.1 : ℝ)).sqrt : ℝ) : ℂ)
    else 0

/-- Entrywise evaluation of `bondMaxSpinBasisVec`. -/
@[simp] theorem bondMaxSpinBasisVec_apply (d₁ d₂ : ℕ) (M : Fin (d₁ + d₂ + 1))
    (p : Fin (d₁ + 1) × Fin (d₂ + 1)) :
    bondMaxSpinBasisVec d₁ d₂ M p =
      if p.1.1 + p.2.1 = M.1 then
        ((((d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) /
          ((d₁ + d₂).choose M.1 : ℝ)).sqrt : ℝ) : ℂ)
      else 0 := by
  rfl

private lemma vandermonde_fin_sum (d₁ d₂ : ℕ) (M : Fin (d₁ + d₂ + 1)) :
    (∑ p : Fin (d₁ + 1) × Fin (d₂ + 1),
      if p.1.1 + p.2.1 = M.1 then d₁.choose p.1.1 * d₂.choose p.2.1 else 0) =
      (d₁ + d₂).choose M.1 := by
  rw [Nat.add_choose_eq d₁ d₂ M.1, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ hne ↦
    (⟨ij.1, Nat.lt_succ_of_le (le_of_not_gt fun hgt ↦
        hne (by simp [Nat.choose_eq_zero_of_lt hgt]))⟩,
     ⟨ij.2, Nat.lt_succ_of_le (le_of_not_gt fun hgt ↦
        hne (by simp [Nat.choose_eq_zero_of_lt hgt]))⟩)) ?_ ?_ ?_ ?_
  · intro ij hij _; simp only [Finset.mem_antidiagonal] at hij; simp [hij]
  · intro a₁ _ _ a₂ _ _ h
    exact Prod.ext (congrArg (fun p : Fin (d₁ + 1) × Fin (d₂ + 1) ↦ p.1.1) h)
      (congrArg (fun p : Fin (d₁ + 1) × Fin (d₂ + 1) ↦ p.2.1) h)
  · intro p hp hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p.1.1, p.2.1), Finset.mem_antidiagonal.mpr hp, hne, rfl⟩
  · intro _ _ _; rfl

private lemma inner_bondMaxSpinBasisVec (d₁ d₂ : ℕ) (M N : Fin (d₁ + d₂ + 1)) :
    inner ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ N) =
      if M = N then 1 else 0 := by
  rw [PiLp.inner_apply]
  split_ifs with hMN
  · subst hMN
    have hden_pos : (0 : ℝ) < (d₁ + d₂).choose M.1 :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp M.2))
    have hterm : ∀ p : Fin (d₁ + 1) × Fin (d₂ + 1),
        inner ℂ (bondMaxSpinBasisVec d₁ d₂ M p) (bondMaxSpinBasisVec d₁ d₂ M p) =
          (((if p.1.1 + p.2.1 = M.1 then
            (d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) / ((d₁ + d₂).choose M.1 : ℝ)
          else 0) : ℝ) : ℂ) := by
      intro p; simp only [bondMaxSpinBasisVec_apply]
      split_ifs with hp
      · simp only [RCLike.inner_apply, conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt (by positivity)
      · simp
    simp_rw [hterm]
    have hsum_real : (∑ p : Fin (d₁ + 1) × Fin (d₂ + 1),
        if p.1.1 + p.2.1 = M.1 then
          (d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) / ((d₁ + d₂).choose M.1 : ℝ)
        else 0) = 1 := by
      have h1 : (∑ p : Fin (d₁ + 1) × Fin (d₂ + 1),
          if p.1.1 + p.2.1 = M.1 then
            (d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) / ((d₁ + d₂).choose M.1 : ℝ)
          else 0) =
          (∑ p : Fin (d₁ + 1) × Fin (d₂ + 1),
            if p.1.1 + p.2.1 = M.1 then (d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) else 0) /
          ((d₁ + d₂).choose M.1 : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      have hcast : (∑ p : Fin (d₁ + 1) × Fin (d₂ + 1),
          if p.1.1 + p.2.1 = M.1 then (d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) else 0) =
          ((d₁ + d₂).choose M.1 : ℝ) := by exact_mod_cast vandermonde_fin_sum d₁ d₂ M
      rw [h1, hcast, div_self hden_pos.ne']
    rw [← Complex.ofReal_sum, hsum_real, Complex.ofReal_one]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [bondMaxSpinBasisVec_apply]
    split_ifs with hp hpN
    · exact absurd (Fin.ext (hp.symm.trans hpN)) hMN
    · simp
    · simp
    · simp

private lemma bondTensorVec_spinCoherentVec_eq_sum (d₁ d₂ : ℕ) (u₁ u₂ : ℂ) :
    bondTensorVec (spinCoherentVec d₁ u₁ u₂) (spinCoherentVec d₂ u₁ u₂) =
      ∑ M : Fin (d₁ + d₂ + 1),
        (spinCoherentVec (d₁ + d₂) u₁ u₂ M) • bondMaxSpinBasisVec d₁ d₂ M := by
  ext p
  simp only [bondTensorVec_apply, spinCoherentVec_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bondMaxSpinBasisVec_apply]
  have hp1 : p.1.1 ≤ d₁ := Nat.lt_succ_iff.mp p.1.2
  have hp2 : p.2.1 ≤ d₂ := Nat.lt_succ_iff.mp p.2.2
  let M₀ : Fin (d₁ + d₂ + 1) := ⟨p.1.1 + p.2.1, by omega⟩
  rw [Finset.sum_eq_single M₀]
  · have hM₀ : p.1.1 + p.2.1 = M₀.1 := rfl
    simp only [hM₀, ↓reduceIte]
    have hden_pos : (0 : ℝ) < (d₁ + d₂).choose M₀.1 :=
      Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [M₀]; omega))
    have hsqrt_prod : (((d₁ + d₂).choose M₀.1 : ℝ).sqrt : ℂ) *
        ((((d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) /
          ((d₁ + d₂).choose M₀.1 : ℝ)).sqrt : ℝ) : ℂ) =
        ((d₁.choose p.1.1 : ℝ).sqrt : ℂ) * ((d₂.choose p.2.1 : ℝ).sqrt : ℂ) := by
      have hr : ((d₁ + d₂).choose M₀.1 : ℝ).sqrt *
          ((d₁.choose p.1.1 * d₂.choose p.2.1 : ℝ) / ((d₁ + d₂).choose M₀.1 : ℝ)).sqrt =
          (d₁.choose p.1.1 : ℝ).sqrt * (d₂.choose p.2.1 : ℝ).sqrt := by
        rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ hden_pos.ne',
          Real.sqrt_mul (by positivity)]
      exact_mod_cast hr
    have hsub : d₁ + d₂ - M₀.1 = (d₁ - p.1.1) + (d₂ - p.2.1) := by dsimp [M₀]; omega
    rw [hsub, ← hM₀, pow_add, pow_add]
    linear_combination u₁ ^ p.1.1 * u₁ ^ p.2.1 * u₂ ^ (d₁ - p.1.1) * u₂ ^ (d₂ - p.2.1) *
      hsqrt_prod.symm
  · intro M _ hMM₀
    have hne : p.1.1 + p.2.1 ≠ M.1 := fun heq ↦ hMM₀ (Fin.ext heq.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · intro hM₀; exact absurd (Finset.mem_univ M₀) hM₀

/-- Orthogonal projector `P_e` onto the maximum total spin `S_e = (d₁ + d₂) / 2` subspace of
`BondSpace d₁ d₂`. -/
noncomputable def bondMaxSpinProj (d₁ d₂ : ℕ) : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂ :=
  ∑ M : Fin (d₁ + d₂ + 1), rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M)

/-- Definitional unfolding of `bondMaxSpinProj`. -/
theorem bondMaxSpinProj_def (d₁ d₂ : ℕ) :
    bondMaxSpinProj d₁ d₂ =
      ∑ M : Fin (d₁ + d₂ + 1),
        rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M) := by
  rfl

/-- Orthogonal projector `Q_e = 1 - P_e` onto the low-spin subspace (local AKLT ground space on
bond `e`). -/
noncomputable def bondLowSpinProj (d₁ d₂ : ℕ) : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂ :=
  1 - bondMaxSpinProj d₁ d₂

/-- Definitional unfolding of `bondLowSpinProj`. -/
theorem bondLowSpinProj_def (d₁ d₂ : ℕ) :
    bondLowSpinProj d₁ d₂ = 1 - bondMaxSpinProj d₁ d₂ := by
  rfl

private lemma bondMaxSpinProj_apply_basis (d₁ d₂ : ℕ) (M : Fin (d₁ + d₂ + 1)) :
    bondMaxSpinProj d₁ d₂ (bondMaxSpinBasisVec d₁ d₂ M) = bondMaxSpinBasisVec d₁ d₂ M := by
  rw [bondMaxSpinProj_def, sum_apply, Finset.sum_eq_single M]
  · rw [InnerProductSpace.rankOne_apply, inner_bondMaxSpinBasisVec]; simp
  · intro N _ hNM
    rw [InnerProductSpace.rankOne_apply, inner_bondMaxSpinBasisVec,
      ite_eq_right_iff.mpr fun h ↦ absurd h hNM, zero_smul]
  · intro hM; exact absurd (Finset.mem_univ M) hM

/-- `bondMaxSpinProj d₁ d₂` (`P_e`) is an orthogonal projector. -/
theorem isOrthProj_bondMaxSpinProj (d₁ d₂ : ℕ) : IsOrthProj (bondMaxSpinProj d₁ d₂) := by
  rw [isOrthProj_def]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', bondMaxSpinProj_def, map_sum]
    exact Finset.sum_congr rfl fun M _ ↦ InnerProductSpace.adjoint_rankOne _ _
  · ext ψ p
    have hmul : bondMaxSpinProj d₁ d₂ (bondMaxSpinProj d₁ d₂ ψ) = bondMaxSpinProj d₁ d₂ ψ := by
      conv_lhs => arg 2; rw [bondMaxSpinProj_def]
      rw [sum_apply, map_sum]
      conv_rhs => rw [bondMaxSpinProj_def, sum_apply]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [InnerProductSpace.rankOne_apply, map_smul, bondMaxSpinProj_apply_basis]
    exact congrArg (fun v : BondSpace d₁ d₂ ↦ v p) hmul

/-- `bondLowSpinProj d₁ d₂` (`Q_e`) is an orthogonal projector. -/
theorem isOrthProj_bondLowSpinProj (d₁ d₂ : ℕ) : IsOrthProj (bondLowSpinProj d₁ d₂) := by
  rw [bondLowSpinProj_def]; exact (isOrthProj_bondMaxSpinProj d₁ d₂).one_sub

/-- The trace of `bondMaxSpinProj d₁ d₂` (`P_e`) is `d₁ + d₂ + 1` (`2 S_e + 1`). -/
theorem trace_bondMaxSpinProj (d₁ d₂ : ℕ) :
    LinearMap.trace ℂ (BondSpace d₁ d₂) (bondMaxSpinProj d₁ d₂).toLinearMap =
      (d₁ + d₂ + 1 : ℂ) := by
  rw [bondMaxSpinProj_def, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hterm : ∀ M : Fin (d₁ + d₂ + 1),
      LinearMap.trace ℂ (BondSpace d₁ d₂)
        (rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M)).toLinearMap = 1 :=
    fun M ↦ by rw [InnerProductSpace.trace_rankOne, inner_bondMaxSpinBasisVec]; simp
  simp_rw [hterm]; simp [Nat.cast_add]

/-- `bondMaxSpinProj d₁ d₂` is nonzero, so `bondLowSpinProj d₁ d₂ ≠ 1`. -/
theorem bondLowSpinProj_ne_one (d₁ d₂ : ℕ) : bondLowSpinProj d₁ d₂ ≠ 1 := by
  intro h
  have hP0 : bondMaxSpinProj d₁ d₂ = 0 := sub_eq_self.mp (by rw [← bondLowSpinProj_def, h])
  have htr := trace_bondMaxSpinProj d₁ d₂
  rw [hP0, ContinuousLinearMap.toLinearMap_zero, map_zero] at htr
  have hzero : (d₁ : ℝ) + (d₂ : ℝ) + 1 = 0 := by exact_mod_cast htr.symm
  linarith [show (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 1 by positivity]

/-- `bondCoherentPlus d₁ d₂ r` lies in the `+1`-eigenspace of `bondMaxSpinProj d₁ d₂`. -/
theorem bondMaxSpinProj_bondCoherentPlus (d₁ d₂ : ℕ) (r : Sphere3) :
    bondMaxSpinProj d₁ d₂ (bondCoherentPlus d₁ d₂ r) = bondCoherentPlus d₁ d₂ r := by
  rw [bondCoherentPlus_def, spinCoherentPlus_def, spinCoherentPlus_def,
    bondTensorVec_spinCoherentVec_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ by rw [map_smul, bondMaxSpinProj_apply_basis]

/-- `bondCoherentMinus d₁ d₂ r` lies in the `+1`-eigenspace of `bondMaxSpinProj d₁ d₂`. -/
theorem bondMaxSpinProj_bondCoherentMinus (d₁ d₂ : ℕ) (r : Sphere3) :
    bondMaxSpinProj d₁ d₂ (bondCoherentMinus d₁ d₂ r) = bondCoherentMinus d₁ d₂ r := by
  rw [← bondCoherentPlus_neg, bondMaxSpinProj_bondCoherentPlus]

/-- Squared overlap `|⟨+_{e,r}|+_{e,s}⟩|² = ((1 + r · s) / 2)^(d₁ + d₂)`. -/
theorem norm_inner_bondCoherentPlus_sq (d₁ d₂ : ℕ) (r s : Sphere3) :
    ‖inner ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ s)‖ ^ 2 =
      ((1 + inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) := by
  rw [bondCoherentPlus_def, bondCoherentPlus_def, inner_bondTensorVec, norm_mul, mul_pow,
    norm_inner_spinCoherentPlus_sq, norm_inner_spinCoherentPlus_sq, ← pow_add]

/-- Squared overlap `|⟨+_{e,r}|-_{e,s}⟩|² = ((1 - r · s) / 2)^(d₁ + d₂)`. -/
theorem norm_inner_bondCoherentPlus_bondCoherentMinus_sq (d₁ d₂ : ℕ) (r s : Sphere3) :
    ‖inner ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentMinus d₁ d₂ s)‖ ^ 2 =
      ((1 - inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) := by
  rw [← bondCoherentPlus_neg, norm_inner_bondCoherentPlus_sq]
  change ((1 + inner ℝ r.1 (-s.1)) / 2) ^ (d₁ + d₂) = ((1 - inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂)
  rw [inner_neg_right]; ring_nf

/-- Every `bondCoherentPlus d₁ d₂ r` is normalized (`‖bondCoherentPlus d₁ d₂ r‖ = 1`). -/
@[simp]
theorem norm_bondCoherentPlus (d₁ d₂ : ℕ) (r : Sphere3) : ‖bondCoherentPlus d₁ d₂ r‖ = 1 := by
  have h1 := norm_inner_bondCoherentPlus_sq d₁ d₂ r r
  have hr : inner ℝ r.1 r.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]; have hn : ‖r.1‖ = 1 := by simp
    rw [hn, one_pow]
  rw [inner_self_eq_norm_sq_to_K, hr, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  have h1' : (‖bondCoherentPlus d₁ d₂ r‖ ^ 2) ^ 2 = 1 := by
    have hone : ((1 + 1 : ℝ) / 2) ^ (d₁ + d₂) = 1 := by norm_num
    linarith
  have h2 : ‖bondCoherentPlus d₁ d₂ r‖ ^ 2 = 1 := by
    nlinarith [sq_nonneg (‖bondCoherentPlus d₁ d₂ r‖ ^ 2)]
  nlinarith [norm_nonneg (bondCoherentPlus d₁ d₂ r)]

/-- Every `bondCoherentMinus d₁ d₂ r` is normalized (`‖bondCoherentMinus d₁ d₂ r‖ = 1`). -/
@[simp]
theorem norm_bondCoherentMinus (d₁ d₂ : ℕ) (r : Sphere3) : ‖bondCoherentMinus d₁ d₂ r‖ = 1 := by
  rw [← bondCoherentPlus_neg, norm_bondCoherentPlus]

/-- For `1 ≤ d₁ + d₂` (`S_e ≥ 1/2`), `bondCoherentPlus d₁ d₂ r` and `bondCoherentMinus d₁ d₂ r`
are orthogonal. -/
theorem inner_bondCoherentPlus_bondCoherentMinus_of_pos {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (r : Sphere3) :
    inner ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentMinus d₁ d₂ r) = 0 := by
  have h1 := norm_inner_bondCoherentPlus_bondCoherentMinus_sq d₁ d₂ r r
  have hr : inner ℝ r.1 r.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]; have hn : ‖r.1‖ = 1 := by simp
    rw [hn, one_pow]
  rw [hr, sub_self, zero_div, zero_pow (Nat.one_le_iff_ne_zero.mp hd), sq_eq_zero_iff,
    norm_eq_zero] at h1
  exact h1

/-- AKLT bond test projector `R_{e, r} = 1 - |+⟩_{e,r}⟨+| - |-⟩_{e,r}⟨-|`. -/
noncomputable def bondTestProj (d₁ d₂ : ℕ) (r : Sphere3) :
    BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂ :=
  1 - rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r) -
    rankOne ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentMinus d₁ d₂ r)

/-- Definitional unfolding of `bondTestProj`. -/
theorem bondTestProj_def (d₁ d₂ : ℕ) (r : Sphere3) :
    bondTestProj d₁ d₂ r =
      1 - rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r) -
        rankOne ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentMinus d₁ d₂ r) := by
  rfl

/-- Antipodal invariance `R_{e, -r} = R_{e, r}`. -/
@[simp]
theorem bondTestProj_neg (d₁ d₂ : ℕ) (r : Sphere3) :
    bondTestProj d₁ d₂ (-r) = bondTestProj d₁ d₂ r := by
  rw [bondTestProj_def, bondTestProj_def, bondCoherentPlus_neg, bondCoherentMinus_neg]; abel

/-- Trace of the bond test projector `tr(R_{e, r}) = (d₁ + 1)(d₂ + 1) - 2`. -/
theorem trace_bondTestProj (d₁ d₂ : ℕ) (r : Sphere3) :
    LinearMap.trace ℂ (BondSpace d₁ d₂) (bondTestProj d₁ d₂ r).toLinearMap =
      ((d₁ + 1 : ℂ) * (d₂ + 1 : ℂ) - 2) := by
  rw [bondTestProj_def, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_one, map_sub, map_sub, LinearMap.trace_one,
    finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    InnerProductSpace.trace_rankOne, InnerProductSpace.trace_rankOne,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_bondCoherentPlus, norm_bondCoherentMinus]
  push_cast; ring

/-- `bondTestProj d₁ d₂ r` (`R_{e, r}`) is self-adjoint for all `d₁, d₂`. -/
theorem isSelfAdjoint_bondTestProj (d₁ d₂ : ℕ) (r : Sphere3) :
    IsSelfAdjoint (bondTestProj d₁ d₂ r) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', bondTestProj_def, map_sub, map_sub,
    ContinuousLinearMap.adjoint_one, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.adjoint_rankOne]

private lemma one_sub_two_rankOne_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H}
    (hu : inner ℂ u u = 1) (hv : inner ℂ v v = 1) (huv : inner ℂ u v = 0) :
    (1 - rankOne ℂ u u - rankOne ℂ v v) * (1 - rankOne ℂ u u - rankOne ℂ v v) =
      1 - rankOne ℂ u u - rankOne ℂ v v := by
  have hvu : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hmul : ∀ a b : H, rankOne ℂ a a * rankOne ℂ b b = inner ℂ a b • rankOne ℂ a b :=
    fun a b ↦ by rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hmul, hu, hv, huv, hvu, one_smul, zero_smul]
  abel

/-- For `1 ≤ d₁ + d₂` (`S_e ≥ 1/2`), `bondTestProj d₁ d₂ r` (`R_{e, r}`) is an orthogonal
projector. -/
theorem isOrthProj_bondTestProj {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂) (r : Sphere3) :
    IsOrthProj (bondTestProj d₁ d₂ r) := by
  refine ⟨isSelfAdjoint_bondTestProj d₁ d₂ r, ?_⟩
  rw [bondTestProj_def]
  exact one_sub_two_rankOne_mul_self
    (by rw [inner_self_eq_norm_sq_to_K, norm_bondCoherentPlus]; norm_num)
    (by rw [inner_self_eq_norm_sq_to_K, norm_bondCoherentMinus]; norm_num)
    (inner_bondCoherentPlus_bondCoherentMinus_of_pos hd r)

/-- Decomposition `R_{e, r} - Q_e = P_e - |+⟩_{e,r}⟨+| - |-⟩_{e,r}⟨-|`. -/
theorem bondTestProj_sub_bondLowSpinProj (d₁ d₂ : ℕ) (r : Sphere3) :
    bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂ =
      bondMaxSpinProj d₁ d₂ -
        rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r) -
        rankOne ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentMinus d₁ d₂ r) := by
  rw [bondTestProj_def, bondLowSpinProj_def]; abel

private lemma rankOne_mul_eq_of_selfAdjoint_fix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} {w : H}
    (hP : P.adjoint = P) (hw : P w = w) :
    rankOne ℂ w w * P = rankOne ℂ w w := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp, hP, hw]

private lemma mul_rankOne_eq_of_fix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →L[ℂ] H} {w : H} (hw : P w = w) :
    P * rankOne ℂ w w = rankOne ℂ w w := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hw]

/-- Every bond test projector leaves the low-spin target subspace invariant:
`R_{e, r} Q_e = Q_e`. -/
theorem bondTestProj_mul_bondLowSpinProj (d₁ d₂ : ℕ) (r : Sphere3) :
    bondTestProj d₁ d₂ r * bondLowSpinProj d₁ d₂ = bondLowSpinProj d₁ d₂ := by
  have hPQ : bondMaxSpinProj d₁ d₂ * bondLowSpinProj d₁ d₂ = 0 := by
    rw [bondLowSpinProj_def, mul_sub, mul_one, (isOrthProj_bondMaxSpinProj d₁ d₂).2, sub_self]
  have hadjP : (bondMaxSpinProj d₁ d₂).adjoint = bondMaxSpinProj d₁ d₂ :=
    (isOrthProj_bondMaxSpinProj d₁ d₂).1.adjoint_eq
  have hplusQ : rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r) *
      bondLowSpinProj d₁ d₂ = 0 := by
    rw [← rankOne_mul_eq_of_selfAdjoint_fix hadjP (bondMaxSpinProj_bondCoherentPlus d₁ d₂ r),
      mul_assoc, hPQ, mul_zero]
  have hminusQ : rankOne ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentMinus d₁ d₂ r) *
      bondLowSpinProj d₁ d₂ = 0 := by
    rw [← rankOne_mul_eq_of_selfAdjoint_fix hadjP (bondMaxSpinProj_bondCoherentMinus d₁ d₂ r),
      mul_assoc, hPQ, mul_zero]
  rw [bondTestProj_def, sub_mul, sub_mul, one_mul, hplusQ, hminusQ, sub_zero, sub_zero]

/-! ### Overlap Trace Identities -/

private lemma pow_add_pow_sub_even_sum (x : ℝ) (d : ℕ) :
    (1 + x) ^ d + (1 - x) ^ d =
      2 * ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * x ^ (2 * j) := by
  have h1 : (1 + x) ^ d = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * x ^ k := by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (1 - x) ^ d = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (-x) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hparity : ∀ k : ℕ,
      (d.choose k : ℝ) * x ^ k + (d.choose k : ℝ) * (-x) ^ k =
        if Even k then 2 * ((d.choose k : ℝ) * x ^ k) else 0 := by
    intro k; split_ifs with hk
    · rw [hk.neg_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp hk).neg_pow]; ring
  simp_rw [hparity]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun k ↦ k / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro k hk; simp only [Finset.mem_filter] at hk; obtain ⟨m, rfl⟩ := hk.2; omega
  · intro _ _; omega
  · intro k hk; simp only [Finset.mem_filter] at hk; obtain ⟨m, rfl⟩ := hk.2
    rw [show 2 * ((m + m) / 2) = m + m by omega]

private lemma proj_sub_two_rankOne_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} {ur vr us vs : H}
    (hPP : P * P = P) (hP : P.adjoint = P)
    (hur : P ur = ur) (hvr : P vr = vr) (hus : P us = us) (hvs : P vs = vs) :
    (P - rankOne ℂ ur ur - rankOne ℂ vr vr) * (P - rankOne ℂ us us - rankOne ℂ vs vs) =
      P - rankOne ℂ ur ur - rankOne ℂ vr vr - rankOne ℂ us us - rankOne ℂ vs vs +
        rankOne ℂ ur ur * rankOne ℂ us us + rankOne ℂ ur ur * rankOne ℂ vs vs +
        rankOne ℂ vr vr * rankOne ℂ us us + rankOne ℂ vr vr * rankOne ℂ vs vs := by
  simp only [sub_mul, mul_sub]
  rw [hPP, mul_rankOne_eq_of_fix hus, mul_rankOne_eq_of_fix hvs,
    rankOne_mul_eq_of_selfAdjoint_fix hP hur, rankOne_mul_eq_of_selfAdjoint_fix hP hvr]
  abel

private lemma trace_rankOne_mul_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (a b : H) :
    LinearMap.trace ℂ H (rankOne ℂ a a * rankOne ℂ b b).toLinearMap =
      ((‖inner ℂ a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
    ContinuousLinearMap.toLinearMap_smul, map_smul, InnerProductSpace.trace_rankOne, smul_eq_mul,
    ← inner_conj_symm a b, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.norm_conj]

/-- Closed-form overlap trace `tr[(R_{e, r} - Q_e)(R_{e, s} - Q_e)]` in terms of
`((1 ± r · s) / 2)^(d₁ + d₂)`. -/
theorem bondTestProj_sub_overlap_trace (d₁ d₂ : ℕ) (r s : Sphere3) :
    LinearMap.trace ℂ (BondSpace d₁ d₂)
      ((bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂) *
        (bondTestProj d₁ d₂ s - bondLowSpinProj d₁ d₂)).toLinearMap =
      (((d₁ + d₂ : ℝ) - 3 +
        2 * ((1 + inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) +
        2 * ((1 - inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) : ℝ) : ℂ) := by
  rw [bondTestProj_sub_bondLowSpinProj, bondTestProj_sub_bondLowSpinProj,
    proj_sub_two_rankOne_mul (isOrthProj_bondMaxSpinProj d₁ d₂).2
      (isOrthProj_bondMaxSpinProj d₁ d₂).1.adjoint_eq
      (bondMaxSpinProj_bondCoherentPlus d₁ d₂ r) (bondMaxSpinProj_bondCoherentMinus d₁ d₂ r)
      (bondMaxSpinProj_bondCoherentPlus d₁ d₂ s) (bondMaxSpinProj_bondCoherentMinus d₁ d₂ s)]
  have htr_self : ∀ a : BondSpace d₁ d₂, ‖a‖ = 1 →
      LinearMap.trace ℂ (BondSpace d₁ d₂) (rankOne ℂ a a).toLinearMap = 1 :=
    fun a ha ↦ by rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, ha]; norm_num
  have hvr_vs : ‖inner ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentMinus d₁ d₂ s)‖ ^ 2 =
      ((1 + inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) := by
    have h1 := norm_inner_bondCoherentPlus_sq d₁ d₂ (-r) (-s)
    rw [bondCoherentPlus_neg, bondCoherentPlus_neg] at h1
    simpa [inner_neg_left, inner_neg_right] using h1
  have hvr_us : ‖inner ℂ (bondCoherentMinus d₁ d₂ r) (bondCoherentPlus d₁ d₂ s)‖ ^ 2 =
      ((1 - inner ℝ r.1 s.1) / 2) ^ (d₁ + d₂) := by
    have h1 := norm_inner_bondCoherentPlus_bondCoherentMinus_sq d₁ d₂ (-r) (-s)
    rw [bondCoherentPlus_neg, bondCoherentMinus_neg] at h1
    simpa [inner_neg_left, inner_neg_right] using h1
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    map_add, map_sub]
  rw [trace_bondMaxSpinProj,
    htr_self _ (norm_bondCoherentPlus d₁ d₂ r), htr_self _ (norm_bondCoherentMinus d₁ d₂ r),
    htr_self _ (norm_bondCoherentPlus d₁ d₂ s), htr_self _ (norm_bondCoherentMinus d₁ d₂ s),
    trace_rankOne_mul_rankOne, trace_rankOne_mul_rankOne,
    trace_rankOne_mul_rankOne, trace_rankOne_mul_rankOne,
    norm_inner_bondCoherentPlus_sq, norm_inner_bondCoherentPlus_bondCoherentMinus_sq,
    hvr_us, hvr_vs]
  push_cast; ring

/-- Even-binomial expansion
`tr[(R_{e,r}-Q_e)(R_{e,s}-Q_e)] = (d₁+d₂)-3 + 2^(2-(d₁+d₂)) ∑_j C(d₁+d₂, 2j) (r·s)^(2j)`. -/
theorem bondTestProj_sub_overlap_trace_eq_even_sum (d₁ d₂ : ℕ) (r s : Sphere3) :
    LinearMap.trace ℂ (BondSpace d₁ d₂)
      ((bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂) *
        (bondTestProj d₁ d₂ s - bondLowSpinProj d₁ d₂)).toLinearMap =
      (((d₁ + d₂ : ℝ) - 3 +
        (2 : ℝ) ^ (2 - ((d₁ + d₂ : ℕ) : ℤ)) *
          ∑ j ∈ Finset.range ((d₁ + d₂) / 2 + 1),
            ((d₁ + d₂).choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j) : ℝ) : ℂ) := by
  rw [bondTestProj_sub_overlap_trace]
  congr 1
  set d := d₁ + d₂
  set x := inner ℝ r.1 s.1
  have hd_cast : ((d : ℕ) : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := Nat.cast_add d₁ d₂
  have hzpow : (2 : ℝ) ^ (2 - (d : ℤ)) = 4 / (2 : ℝ) ^ d := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_two, zpow_natCast]; norm_num
  have hsum := pow_add_pow_sub_even_sum x d
  rw [hzpow, div_pow, div_pow, ← hd_cast]
  calc
    (d : ℝ) - 3 + 2 * ((1 + x) ^ d / 2 ^ d) + 2 * ((1 - x) ^ d / 2 ^ d)
        = (d : ℝ) - 3 + 2 / 2 ^ d * ((1 + x) ^ d + (1 - x) ^ d) := by ring
    _ = (d : ℝ) - 3 + 4 / 2 ^ d *
          ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * x ^ (2 * j) := by
      rw [hsum]; ring

/-! ### Bond Verification Operator `Ω_e(μ)`, Continuity, and Concavity -/

private lemma continuous_finsetSum {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_rankOne_bondCoherentPlus (d₁ d₂ : ℕ) :
    Continuous (fun r : Sphere3 ↦
      rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r)) := by
  have hbasis_cont : ∀ p q : Fin (d₁ + 1) × Fin (d₂ + 1),
      Continuous (fun r : Sphere3 ↦
        (bondCoherentPlus d₁ d₂ r p * star (bondCoherentPlus d₁ d₂ r q)) •
          rankOne ℂ (EuclideanSpace.single p (1 : ℂ)) (EuclideanSpace.single q (1 : ℂ))) := by
    intro p q
    have hc : Continuous (fun r : Sphere3 ↦
        bondCoherentPlus d₁ d₂ r p * star (bondCoherentPlus d₁ d₂ r q)) := by
      have heq : (fun r : Sphere3 ↦
          bondCoherentPlus d₁ d₂ r p * star (bondCoherentPlus d₁ d₂ r q)) =
          fun r : Sphere3 ↦
            (spinCoherentPlus d₁ r p.1 * star (spinCoherentPlus d₁ r q.1)) *
            (spinCoherentPlus d₂ r p.2 * star (spinCoherentPlus d₂ r q.2)) := by
        ext r; simp only [bondCoherentPlus_def, bondTensorVec_apply, star_mul]; ring
      rw [heq]
      exact (continuous_spinCoherentPlus_entry_mul_conj d₁ p.1 q.1).mul
        (continuous_spinCoherentPlus_entry_mul_conj d₂ p.2 q.2)
    exact hc.smul continuous_const
  have hdecomp : (fun r : Sphere3 ↦
      rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r)) =
      fun r : Sphere3 ↦
        ∑ p : Fin (d₁ + 1) × Fin (d₂ + 1), ∑ q : Fin (d₁ + 1) × Fin (d₂ + 1),
          (bondCoherentPlus d₁ d₂ r p * star (bondCoherentPlus d₁ d₂ r q)) •
            rankOne ℂ (EuclideanSpace.single p (1 : ℂ)) (EuclideanSpace.single q (1 : ℂ)) := by
    ext r ψ i
    simp only [InnerProductSpace.rankOne_apply, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, smul_apply,
      EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, PiLp.inner_apply, Finset.sum_mul, RCLike.inner_apply,
        Complex.star_def, map_one, one_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    · intro p _ hpi
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpi, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdecomp]
  exact continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦ hbasis_cont p q

/-- The bond test projector `r ↦ bondTestProj d₁ d₂ r` is continuous on `Sphere3`. -/
theorem continuous_bondTestProj (d₁ d₂ : ℕ) : Continuous (bondTestProj d₁ d₂) := by
  have heq : bondTestProj d₁ d₂ = fun r : Sphere3 ↦
      (1 : BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) -
        rankOne ℂ (bondCoherentPlus d₁ d₂ r) (bondCoherentPlus d₁ d₂ r) -
        rankOne ℂ (bondCoherentPlus d₁ d₂ (-r)) (bondCoherentPlus d₁ d₂ (-r)) := by
    ext r ψ i; simp [bondTestProj_def]
  rw [heq]
  exact (continuous_const.sub (continuous_rankOne_bondCoherentPlus d₁ d₂)).sub
    ((continuous_rankOne_bondCoherentPlus d₁ d₂).comp continuous_neg)

/-- Bond verification operator `Ω_e(μ) = ∫_{S²} R_{e, r} dμ(r)`. -/
noncomputable def bondVerificationOp (d₁ d₂ : ℕ) (μ : Measure Sphere3) :
    BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂ :=
  ∫ r, bondTestProj d₁ d₂ r ∂μ

/-- Definitional unfolding of `bondVerificationOp`. -/
theorem bondVerificationOp_def (d₁ d₂ : ℕ) (μ : Measure Sphere3) :
    bondVerificationOp d₁ d₂ μ = ∫ r, bondTestProj d₁ d₂ r ∂μ := by
  rfl

private lemma integrable_bondTestProj (d₁ d₂ : ℕ) (μ : Measure Sphere3) [IsFiniteMeasure μ] :
    Integrable (bondTestProj d₁ d₂) μ :=
  (continuous_bondTestProj d₁ d₂).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private noncomputable def traceCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : (H →L[ℂ] H) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℂ H A.toLinearMap
      map_add' := fun A B ↦ by rw [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c A ↦ by
        change LinearMap.trace ℂ H ((c : ℂ) • A).toLinearMap = (c : ℂ) * _
        rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul] }

private noncomputable def adjointRCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B ↦ map_add _ A B
      map_smul' := fun c A ↦ by
        change ContinuousLinearMap.adjoint ((c : ℂ) • A) = (c : ℂ) • _
        rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] }

/-- `bondVerificationOp d₁ d₂ μ` is self-adjoint for every finite measure `μ` on `Sphere3`. -/
theorem isSelfAdjoint_bondVerificationOp (d₁ d₂ : ℕ) (μ : Measure Sphere3) [IsFiniteMeasure μ] :
    IsSelfAdjoint (bondVerificationOp d₁ d₂ μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', bondVerificationOp_def]
  change adjointRCLM (BondSpace d₁ d₂) (∫ r, bondTestProj d₁ d₂ r ∂μ) = ∫ r, bondTestProj d₁ d₂ r ∂μ
  rw [← (adjointRCLM (BondSpace d₁ d₂)).integral_comp_comm (integrable_bondTestProj d₁ d₂ μ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦
    (isSelfAdjoint_bondTestProj d₁ d₂ r).adjoint_eq)

/-- Every probability measure `μ` on `Sphere3` yields a valid subspace test operator
`IsSubspaceTest (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ)` when `1 ≤ d₁ + d₂`. -/
theorem isSubspaceTest_bondVerificationOp {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    IsSubspaceTest (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) := by
  have hint := integrable_bondTestProj d₁ d₂ μ
  let evalRe : BondSpace d₁ d₂ → (BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) →L[ℝ] ℝ := fun x ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Complex.re (inner ℂ x (A x))
        map_add' := fun A B ↦ by simp [inner_add_right]
        map_smul' := fun c A ↦ by
          change Complex.re (inner ℂ x (((c : ℂ) • A) x)) = c * _
          rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul] }
  refine ⟨isSelfAdjoint_bondVerificationOp d₁ d₂ μ, ?_, ?_, ?_⟩
  · intro x
    rw [sub_zero, bondVerificationOp_def]
    change 0 ≤ evalRe x (∫ r, bondTestProj d₁ d₂ r ∂μ)
    rw [← (evalRe x).integral_comp_comm hint]
    refine integral_nonneg fun r ↦ ?_
    simpa [evalRe] using (isOrthProj_bondTestProj hd r).loewnerLE_zero_and_one.1 x
  · intro x
    have h1 : Complex.re (inner ℂ x ((1 - bondVerificationOp d₁ d₂ μ) x)) =
        evalRe x 1 - evalRe x (bondVerificationOp d₁ d₂ μ) := by
      simp [evalRe, inner_sub_right]
    rw [h1, bondVerificationOp_def, ← (evalRe x).integral_comp_comm hint]
    have hconst : evalRe x 1 = ∫ _r : Sphere3, evalRe x 1 ∂μ := by simp
    rw [hconst, ← integral_sub (integrable_const _) ((evalRe x).integrable_comp hint)]
    refine integral_nonneg fun r ↦ ?_
    simpa [evalRe, inner_sub_right] using (isOrthProj_bondTestProj hd r).loewnerLE_zero_and_one.2 x
  · rw [bondVerificationOp_def, ← integral_mul_const_of_integrable hint]
    simp_rw [bondTestProj_mul_bondLowSpinProj]; simp

/-- Trace of the bond verification operator `tr[Ω_e(μ)] = (d₁ + 1)(d₂ + 1) - 2`. -/
theorem trace_bondVerificationOp (d₁ d₂ : ℕ) (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    LinearMap.trace ℂ (BondSpace d₁ d₂) (bondVerificationOp d₁ d₂ μ).toLinearMap =
      ((d₁ + 1 : ℂ) * (d₂ + 1 : ℂ) - 2) := by
  rw [bondVerificationOp_def]
  change traceCLM (BondSpace d₁ d₂) (∫ r, bondTestProj d₁ d₂ r ∂μ) = _
  rw [← (traceCLM (BondSpace d₁ d₂)).integral_comp_comm (integrable_bondTestProj d₁ d₂ μ)]
  simp_rw [show ∀ r, traceCLM (BondSpace d₁ d₂) (bondTestProj d₁ d₂ r) =
      ((d₁ + 1 : ℂ) * (d₂ + 1 : ℂ) - 2) from fun r ↦ trace_bondTestProj d₁ d₂ r]
  simp

/-- Trace of the shifted bond verification operator `tr[Ω_e(μ) - Q_e] = d₁ + d₂ - 1`. -/
theorem trace_bondVerificationOp_sub_bondLowSpinProj (d₁ d₂ : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    LinearMap.trace ℂ (BondSpace d₁ d₂)
      (bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂).toLinearMap =
      ((d₁ + d₂ : ℂ) - 1) := by
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub, trace_bondVerificationOp,
    bondLowSpinProj_def, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
    map_sub, LinearMap.trace_one, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, trace_bondMaxSpinProj]
  push_cast; ring

/-- The spectral gap `ν(Ω_e(μ))` is concave in convex mixtures `p • μ₁ + (1 - p) • μ₂`. -/
theorem subspaceSpectralGap_bondVerificationOp_concave (d₁ d₂ : ℕ)
    (μ₁ μ₂ : Measure Sphere3) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ₁) +
      (1 - p) * subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ₂) ≤
      subspaceSpectralGap (bondLowSpinProj d₁ d₂)
        (bondVerificationOp d₁ d₂ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂)) := by
  have hint1 := integrable_bondTestProj d₁ d₂ μ₁
  have hint2 := integrable_bondTestProj d₁ d₂ μ₂
  have hmix : bondVerificationOp d₁ d₂ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) =
      p • bondVerificationOp d₁ d₂ μ₁ + (1 - p) • bondVerificationOp d₁ d₂ μ₂ := by
    rw [bondVerificationOp_def,
      integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
        (hint2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    rfl
  set Q := bondLowSpinProj d₁ d₂
  set A₁ := bondVerificationOp d₁ d₂ μ₁ - Q
  set A₂ := bondVerificationOp d₁ d₂ μ₂ - Q
  have hsub : bondVerificationOp d₁ d₂ (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) - Q =
      p • A₁ + (1 - p) • A₂ := by
    have hQ : p • Q + (1 - p) • Q = Q := by rw [← add_smul, add_sub_cancel, one_smul]
    rw [hmix]; dsimp only [A₁, A₂]; rw [smul_sub, smul_sub]
    calc
      p • bondVerificationOp d₁ d₂ μ₁ + (1 - p) • bondVerificationOp d₁ d₂ μ₂ - Q
          = p • bondVerificationOp d₁ d₂ μ₁ + (1 - p) • bondVerificationOp d₁ d₂ μ₂ -
            (p • Q + (1 - p) • Q) := by rw [hQ]
      _ = p • bondVerificationOp d₁ d₂ μ₁ - p • Q +
            ((1 - p) • bondVerificationOp d₁ d₂ μ₂ - (1 - p) • Q) := by abel
  have hnorm : ‖p • A₁ + (1 - p) • A₂‖ ≤ p * ‖A₁‖ + (1 - p) * ‖A₂‖ :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp0, Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
  rw [subspaceSpectralGap_def, subspaceSpectralGap_def, subspaceSpectralGap_def,
    subspaceBeta_def, subspaceBeta_def, subspaceBeta_def, hsub]
  linarith

/-! ### Orthogonal Invariance of `ν(Ω_e(μ))` -/

private noncomputable def bondMaxSpinIso (d₁ d₂ : ℕ) :
    EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →ₗᵢ[ℂ] BondSpace d₁ d₂ :=
  let L : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →ₗ[ℂ] BondSpace d₁ d₂ :=
    { toFun := fun ψ ↦ ∑ M : Fin (d₁ + d₂ + 1), ψ M • bondMaxSpinBasisVec d₁ d₂ M
      map_add' := fun ψ φ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s ψ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, ← smul_smul] }
  { L with
    norm_map' := fun ψ ↦ by
      have hinner : inner ℂ (∑ M : Fin (d₁ + d₂ + 1), ψ M • bondMaxSpinBasisVec d₁ d₂ M)
          (∑ M : Fin (d₁ + d₂ + 1), ψ M • bondMaxSpinBasisVec d₁ d₂ M) = inner ℂ ψ ψ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single M]
        · rw [inner_smul_left, inner_smul_right, inner_bondMaxSpinBasisVec]
          simp only [↓reduceIte, RCLike.inner_apply]; ring
        · intro N _ hNM
          rw [inner_smul_left, inner_smul_right, inner_bondMaxSpinBasisVec,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hNM, mul_zero, mul_zero]
        · intro hM; exact absurd (Finset.mem_univ M) hM
      have h1 : inner ℂ (L ψ) (L ψ) = inner ℂ ψ ψ := hinner
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖L ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h1
      nlinarith [norm_nonneg (L ψ), norm_nonneg ψ] }

private lemma bondMaxSpinIso_comp_adjoint (d₁ d₂ : ℕ) :
    (bondMaxSpinIso d₁ d₂).toContinuousLinearMap.comp
      (bondMaxSpinIso d₁ d₂).toContinuousLinearMap.adjoint = bondMaxSpinProj d₁ d₂ := by
  set V := (bondMaxSpinIso d₁ d₂).toContinuousLinearMap
  have hV_adj : ∀ (φ : BondSpace d₁ d₂) (M : Fin (d₁ + d₂ + 1)),
      V.adjoint φ M = inner ℂ (bondMaxSpinBasisVec d₁ d₂ M) φ := by
    intro φ M
    have h1 : V.adjoint φ M = inner ℂ (EuclideanSpace.single M 1) (V.adjoint φ) := by
      simp [EuclideanSpace.inner_single_left]
    rw [h1, ContinuousLinearMap.adjoint_inner_right]
    have hVM : V (EuclideanSpace.single M 1) = bondMaxSpinBasisVec d₁ d₂ M := by
      change ∑ N : Fin (d₁ + d₂ + 1),
        (EuclideanSpace.single M (1 : ℂ) : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) N •
          bondMaxSpinBasisVec d₁ d₂ N = bondMaxSpinBasisVec d₁ d₂ M
      rw [Finset.sum_eq_single M]
      · simp
      · intro N _ hNM
        have h0 : (EuclideanSpace.single M (1 : ℂ)).ofLp N = 0 := by
          rw [PiLp.ofLp_single, Pi.single_eq_of_ne hNM]
        rw [h0, zero_smul]
      · intro hM; exact absurd (Finset.mem_univ M) hM
    rw [hVM]
  apply ContinuousLinearMap.ext; intro φ
  change ∑ M : Fin (d₁ + d₂ + 1), V.adjoint φ M • bondMaxSpinBasisVec d₁ d₂ M =
    bondMaxSpinProj d₁ d₂ φ
  simp_rw [hV_adj]
  rw [bondMaxSpinProj_def, sum_apply]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply]

private lemma bondMaxSpinIso_conj_norm {d₁ d₂ : ℕ}
    (A : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) :
    ‖((bondMaxSpinIso d₁ d₂).toContinuousLinearMap.comp A).comp
        (bondMaxSpinIso d₁ d₂).toContinuousLinearMap.adjoint‖ = ‖A‖ := by
  set V := (bondMaxSpinIso d₁ d₂).toContinuousLinearMap
  have hV_norm : ∀ ψ, ‖V ψ‖ = ‖ψ‖ := (bondMaxSpinIso d₁ d₂).norm_map
  have hV_adj_V : ∀ ψ, V.adjoint (V ψ) = ψ := fun ψ ↦ by
    apply ext_inner_left ℂ; intro φ
    rw [ContinuousLinearMap.adjoint_inner_right]; exact (bondMaxSpinIso d₁ d₂).inner_map_map φ ψ
  have hV_adj_norm : ∀ φ, ‖V.adjoint φ‖ ≤ ‖φ‖ := fun φ ↦ by
    have hnorm : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
      rw [one_mul]; exact (hV_norm ψ).le
    rw [← ContinuousLinearMap.adjoint.norm_map V] at hnorm
    exact (V.adjoint.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg φ) hnorm)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun φ ↦ ?_
    change ‖V (A (V.adjoint φ))‖ ≤ ‖A‖ * ‖φ‖
    rw [hV_norm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV_adj_norm φ) (norm_nonneg A))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
    have hle := ((V.comp A).comp V.adjoint).le_opNorm (V ψ)
    change ‖V (A (V.adjoint (V ψ)))‖ ≤ _ at hle
    rwa [hV_adj_V, hV_norm, hV_norm] at hle

private lemma subspaceSpectralGap_bondVerificationOp_householder (d₁ d₂ : ℕ)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] (n : Sphere3) :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂)
      (bondVerificationOp d₁ d₂
        (μ.map (Subtype.map (householderEquiv n) fun x hx ↦ by simpa using hx))) =
      subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) := by
  let hfn : Sphere3 → Sphere3 := Subtype.map (householderEquiv n) fun x hx ↦ by simpa using hx
  have hmeas : Measurable hfn :=
    ((householderEquiv n).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  set V := (bondMaxSpinIso d₁ d₂).toContinuousLinearMap
  let conjV : (EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)))
      →L[ℝ] (BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (V.comp A).comp V.adjoint
        map_add' := fun A B ↦ by ext ψ p; simp
        map_smul' := fun c A ↦ by ext ψ p; simp }
  let E : Sphere3 →
      (EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) :=
    fun r ↦ 1 - rankOne ℂ (spinCoherentPlus (d₁ + d₂) r) (spinCoherentPlus (d₁ + d₂) r) -
      rankOne ℂ (spinCoherentMinus (d₁ + d₂) r) (spinCoherentMinus (d₁ + d₂) r)
  have hV_plus : ∀ r : Sphere3, V (spinCoherentPlus (d₁ + d₂) r) = bondCoherentPlus d₁ d₂ r :=
    fun r ↦ by
      rw [bondCoherentPlus_def, spinCoherentPlus_def, spinCoherentPlus_def,
        spinCoherentPlus_def, bondTensorVec_spinCoherentVec_eq_sum]; rfl
  have hV_minus : ∀ r : Sphere3, V (spinCoherentMinus (d₁ + d₂) r) = bondCoherentMinus d₁ d₂ r :=
    fun r ↦ by rw [← spinCoherentPlus_neg, ← bondCoherentPlus_neg]; exact hV_plus (-r)
  have hV_E : ∀ r : Sphere3,
      conjV (E r) = bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂ := by
    intro r
    have hconj : ∀ u : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)),
        conjV (rankOne ℂ u u) = rankOne ℂ (V u) (V u) := by
      intro u; ext ψ p
      change (V (rankOne ℂ u u (V.adjoint ψ))) p = (rankOne ℂ (V u) (V u) ψ) p
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul,
        ContinuousLinearMap.adjoint_inner_right]
    have hconj1 : conjV 1 = bondMaxSpinProj d₁ d₂ := by
      have hid : V.comp (1 : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] _) = V := by ext x p; simp
      change (V.comp 1).comp V.adjoint = _
      rw [hid, bondMaxSpinIso_comp_adjoint]
    rw [bondTestProj_sub_bondLowSpinProj]
    dsimp only [E]
    rw [map_sub, map_sub, hconj1, hconj, hconj, hV_plus, hV_minus]
  obtain ⟨L, hL⟩ := spinSymLift_exists (d₁ + d₂) (pauliSpinHalfEquiv n)
  let conjL : (EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)))
      →L[ℝ] (EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (L.toContinuousLinearMap.comp A).comp L.symm.toContinuousLinearMap
        map_add' := fun A B ↦ by ext ψ i; simp
        map_smul' := fun c A ↦ by ext ψ i; simp }
  have hL_E : ∀ r : Sphere3, conjL (E r) = E (hfn r) := by
    intro r
    have hconj_r1 : ∀ (u v : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) (φ : ℂ),
        ‖φ‖ = 1 → L u = φ • v → conjL (rankOne ℂ u u) = rankOne ℂ v v := by
      intro u v φ hφ hLu; ext ψ i
      have hinner : inner ℂ u (L.symm ψ) = star φ * inner ℂ v ψ := by
        rw [← L.inner_map_map, L.apply_symm_apply, hLu, inner_smul_left]; rfl
      have hmul : φ * star φ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; norm_num
      change (L (rankOne ℂ u u (L.symm ψ))) i = (rankOne ℂ v v ψ) i
      rw [InnerProductSpace.rankOne_apply, map_smul, hLu, hinner, smul_smul,
        InnerProductSpace.rankOne_apply]
      rw [show star φ * inner ℂ v ψ * φ = inner ℂ v ψ by linear_combination inner ℂ v ψ * hmul]
    have hL_plus : ∃ φ : ℂ, ‖φ‖ = 1 ∧
        L (spinCoherentPlus (d₁ + d₂) r) = φ • spinCoherentMinus (d₁ + d₂) (hfn r) := by
      obtain ⟨c, hc, hceq⟩ := pauliSpinHalfEquiv_rankOne n r
      have hr'_eq : (⟨householderEquiv n r.1, by simp⟩ : Sphere3) = hfn r := rfl
      rw [hr'_eq] at hceq
      refine ⟨c ^ (d₁ + d₂), by rw [norm_pow, hc, one_pow], ?_⟩
      rw [spinCoherentPlus_def, hL, hceq]
      ext m
      simp only [spinCoherentMinus_def, spinCoherentVec_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (c • spinHalfMinus (hfn r)).ofLp.1 = c * (spinHalfMinus (hfn r)).ofLp.1 := rfl
      have h2 : (c • spinHalfMinus (hfn r)).ofLp.2 = c * (spinHalfMinus (hfn r)).ofLp.2 := rfl
      rw [h1, h2, mul_pow, mul_pow]
      have hmd : m.1 + (d₁ + d₂ - m.1) = d₁ + d₂ := Nat.add_sub_of_le (Nat.lt_succ_iff.mp m.2)
      calc
        (((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) * (c ^ m.1 * (spinHalfMinus (hfn r)).ofLp.1 ^ m.1) *
            (c ^ (d₁ + d₂ - m.1) * (spinHalfMinus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1))
            = (c ^ m.1 * c ^ (d₁ + d₂ - m.1)) * ((((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) *
              (spinHalfMinus (hfn r)).ofLp.1 ^ m.1 *
              (spinHalfMinus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1)) := by ring
        _ = c ^ (d₁ + d₂) * ((((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) *
              (spinHalfMinus (hfn r)).ofLp.1 ^ m.1 *
              (spinHalfMinus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1)) := by rw [← pow_add, hmd]
    have hL_minus : ∃ φ : ℂ, ‖φ‖ = 1 ∧
        L (spinCoherentMinus (d₁ + d₂) r) = φ • spinCoherentPlus (d₁ + d₂) (hfn r) := by
      obtain ⟨c, hc, hceq⟩ := pauliSpinHalfEquiv_rankOne n (-r)
      have hneg_r' : (⟨householderEquiv n (-r).1, by simp⟩ : Sphere3) = -(hfn r) := by
        ext i; change (householderEquiv n (-r.1)) i = -((householderEquiv n r.1) i)
        rw [map_neg]; rfl
      refine ⟨c ^ (d₁ + d₂), by rw [norm_pow, hc, one_pow], ?_⟩
      rw [← spinCoherentPlus_neg, spinCoherentPlus_def, hL, hceq, hneg_r', spinHalfMinus_neg]
      ext m
      simp only [spinCoherentPlus_def, spinCoherentVec_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (c • spinHalfPlus (hfn r)).ofLp.1 = c * (spinHalfPlus (hfn r)).ofLp.1 := rfl
      have h2 : (c • spinHalfPlus (hfn r)).ofLp.2 = c * (spinHalfPlus (hfn r)).ofLp.2 := rfl
      rw [h1, h2, mul_pow, mul_pow]
      have hmd : m.1 + (d₁ + d₂ - m.1) = d₁ + d₂ := Nat.add_sub_of_le (Nat.lt_succ_iff.mp m.2)
      calc
        (((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) * (c ^ m.1 * (spinHalfPlus (hfn r)).ofLp.1 ^ m.1) *
            (c ^ (d₁ + d₂ - m.1) * (spinHalfPlus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1))
            = (c ^ m.1 * c ^ (d₁ + d₂ - m.1)) * ((((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) *
              (spinHalfPlus (hfn r)).ofLp.1 ^ m.1 *
              (spinHalfPlus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1)) := by ring
        _ = c ^ (d₁ + d₂) * ((((d₁ + d₂).choose m.1 : ℝ).sqrt : ℂ) *
              (spinHalfPlus (hfn r)).ofLp.1 ^ m.1 *
              (spinHalfPlus (hfn r)).ofLp.2 ^ (d₁ + d₂ - m.1)) := by rw [← pow_add, hmd]
    obtain ⟨φ₁, hφ₁, hLp⟩ := hL_plus
    obtain ⟨φ₂, hφ₂, hLm⟩ := hL_minus
    have hL1 : conjL 1 = 1 := by ext ψ i; simp [conjL]
    dsimp only [E]
    rw [map_sub, map_sub, hL1, hconj_r1 _ _ _ hφ₁ hLp, hconj_r1 _ _ _ hφ₂ hLm]
    abel
  have hE_cont : Continuous E := by
    let unConjV : (BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) →L[ℝ]
        (EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1))) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ (V.adjoint.comp B).comp V
          map_add' := fun A B ↦ by ext ψ i; simp
          map_smul' := fun c A ↦ by ext ψ i; simp }
    have hVV : ∀ φ, V.adjoint (V φ) = φ := fun φ ↦ by
      apply ext_inner_left ℂ; intro χ
      rw [ContinuousLinearMap.adjoint_inner_right]; exact (bondMaxSpinIso d₁ d₂).inner_map_map χ φ
    have hV_adj_V : E = fun r ↦ unConjV (bondTestProj d₁ d₂ r - bondLowSpinProj d₁ d₂) := by
      ext r ψ i
      rw [← hV_E r]
      change (E r ψ) i = (V.adjoint (V (E r (V.adjoint (V ψ))))) i
      rw [hVV, hVV]
    rw [hV_adj_V]
    exact unConjV.continuous.comp ((continuous_bondTestProj d₁ d₂).sub continuous_const)
  have hnorm_sub : ∀ ν : Measure Sphere3, [IsProbabilityMeasure ν] →
      ‖bondVerificationOp d₁ d₂ ν - bondLowSpinProj d₁ d₂‖ = ‖∫ r, E r ∂ν‖ := by
    intro ν hν
    have hint_E : Integrable E ν :=
      hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconj : conjV (∫ r, E r ∂ν) = bondVerificationOp d₁ d₂ ν - bondLowSpinProj d₁ d₂ := by
      rw [← conjV.integral_comp_comm hint_E]
      simp_rw [hV_E]
      rw [integral_sub (integrable_bondTestProj d₁ d₂ ν) (integrable_const _),
        bondVerificationOp_def, integral_const, show ν.real Set.univ = 1 by simp [Measure.real],
        one_smul]
    rw [← hconj]
    exact bondMaxSpinIso_conj_norm (∫ r, E r ∂ν)
  have hprob_map : IsProbabilityMeasure (μ.map hfn) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_E : Integrable E μ :=
    hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE_conj : conjL (∫ r, E r ∂μ) = ∫ r, E r ∂μ.map hfn := by
    rw [integral_map hmeas.aemeasurable hE_cont.aestronglyMeasurable,
      ← conjL.integral_comp_comm hint_E]
    exact integral_congr_ae (Filter.Eventually.of_forall hL_E)
  have hL_norm :
      ∀ A : EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d₁ + d₂ + 1)),
        ‖conjL A‖ = ‖A‖ := by
    intro A; apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ ↦ ?_
      change ‖L (A (L.symm ψ))‖ ≤ ‖A‖ * ‖ψ‖
      rw [L.norm_map]; simpa [L.symm.norm_map] using A.le_opNorm (L.symm ψ)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
      have hle := (conjL A).le_opNorm (L ψ)
      change ‖L (A (L.symm (L ψ)))‖ ≤ _ at hle
      simpa [L.norm_map] using hle
  rw [subspaceSpectralGap_def, subspaceSpectralGap_def, subspaceBeta_def, subspaceBeta_def,
    hnorm_sub (μ.map hfn), hnorm_sub μ, ← hE_conj, hL_norm]

/-- For any orthogonal transformation `O` of `ℝ³`, the spectral gap `ν(Ω_e(O_* μ))` equals
`ν(Ω_e(μ))`. -/
theorem subspaceSpectralGap_bondVerificationOp_map_orth (d₁ d₂ : ℕ)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂)
      (bondVerificationOp d₁ d₂ (μ.map (Subtype.map O fun x hx ↦ by simpa using hx))) =
      subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) := by
  obtain ⟨l, rfl⟩ := isHouseholderGenerated_all O
  induction l generalizing μ with
  | nil =>
    have hfun : (Subtype.map (([] : List Sphere3).map householderEquiv).prod
        (fun x (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ by simpa using hx) :
        Sphere3 → Sphere3) = id := by ext x i; rfl
    rw [hfun, Measure.map_id]
  | cons n l ih =>
    let fn : Sphere3 → Sphere3 :=
      Subtype.map (householderEquiv n) fun x hx ↦ by simpa using hx
    let fl : Sphere3 → Sphere3 :=
      Subtype.map (l.map householderEquiv).prod fun x hx ↦ by simpa using hx
    have hcomp : (Subtype.map (((n :: l).map householderEquiv).prod)
        (fun x (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ by simpa using hx) :
        Sphere3 → Sphere3) = fn ∘ fl := by
      ext x i; rfl
    have hm1 : Measurable fn :=
      ((householderEquiv n).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
    have hm2 : Measurable fl :=
      ((l.map householderEquiv).prod.continuous.comp continuous_subtype_val).subtype_mk _
        |>.measurable
    have hprob : IsProbabilityMeasure (μ.map fl) :=
      ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [hcomp, ← Measure.map_map hm1 hm2,
      subspaceSpectralGap_bondVerificationOp_householder d₁ d₂ (μ.map fl) n, ih μ]

/-! ### Quadratic Trace Lower Bound and the Isotropic Protocol -/

private lemma odd_choose_sum_eq_pow (d : ℕ) :
    (∑ j ∈ Finset.range (d / 2 + 1), ((d + 1).choose (2 * j + 1) : ℝ)) = (2 : ℝ) ^ d := by
  have h1 : (2 : ℝ) ^ (d + 1) = ∑ k ∈ Finset.range (d + 2), ((d + 1).choose k : ℝ) := by
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using add_pow (1 : ℝ) 1 (d + 1)
  have h2 : (0 : ℝ) = ∑ k ∈ Finset.range (d + 2), ((d + 1).choose k : ℝ) * (-1 : ℝ) ^ k := by
    simpa [mul_comm] using add_pow (-1 : ℝ) 1 (d + 1)
  have hsub : (2 : ℝ) ^ (d + 1) =
      ∑ k ∈ Finset.range (d + 2), ((d + 1).choose k : ℝ) * (1 - (-1 : ℝ) ^ k) := by
    calc
      (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d + 1) - 0 := (sub_zero _).symm
      _ = ∑ k ∈ Finset.range (d + 2),
            (((d + 1).choose k : ℝ) - ((d + 1).choose k : ℝ) * (-1 : ℝ) ^ k) := by
        rw [h1, h2, ← Finset.sum_sub_distrib]
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hparity : ∀ k : ℕ, ((d + 1).choose k : ℝ) * (1 - (-1 : ℝ) ^ k) =
      if Odd k then 2 * ((d + 1).choose k : ℝ) else 0 := fun k ↦ by
    split_ifs with hk
    · rw [hk.neg_one_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp hk).neg_one_pow]; ring
  simp_rw [hparity] at hsub
  rw [← Finset.sum_filter, ← Finset.mul_sum, pow_succ'] at hsub
  have hbij : (∑ k ∈ (Finset.range (d + 2)).filter Odd, ((d + 1).choose k : ℝ)) =
      ∑ j ∈ Finset.range (d / 2 + 1), ((d + 1).choose (2 * j + 1) : ℝ) := by
    refine Finset.sum_nbij' (fun k ↦ k / 2) (fun j ↦ 2 * j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨m, rfl⟩ := hk.2; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      exact ⟨by omega, odd_two_mul_add_one j⟩
    · intro k hk; simp only [Finset.mem_filter] at hk; obtain ⟨m, rfl⟩ := hk.2; omega
    · intro _ _; omega
    · intro k hk; simp only [Finset.mem_filter] at hk; obtain ⟨m, rfl⟩ := hk.2
      rw [show 2 * ((2 * m + 1) / 2) + 1 = 2 * m + 1 by omega]
  rw [hbij] at hsub; linarith

/-- Exact frame-potential expansion of `tr[(Ω_e(μ) - Q_e)²]`. -/
theorem trace_bondVerificationOp_sub_sq_eq_framePotential (d₁ d₂ : ℕ)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    LinearMap.trace ℂ (BondSpace d₁ d₂)
      ((bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂) ^ 2).toLinearMap =
      (((d₁ + d₂ : ℝ) - 3 +
        (2 : ℝ) ^ (2 - ((d₁ + d₂ : ℕ) : ℤ)) *
          ∑ j ∈ Finset.range ((d₁ + d₂) / 2 + 1),
            ((d₁ + d₂).choose (2 * j) : ℝ) * sphereFramePotential (2 * j) μ : ℝ) : ℂ) := by
  set Q := bondLowSpinProj d₁ d₂
  let f : Sphere3 → (BondSpace d₁ d₂ →L[ℂ] BondSpace d₁ d₂) := fun r ↦ bondTestProj d₁ d₂ r - Q
  have hf_cont : Continuous f := (continuous_bondTestProj d₁ d₂).sub continuous_const
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hO : bondVerificationOp d₁ d₂ μ - Q = ∫ r, f r ∂μ := by
    rw [bondVerificationOp_def, show Q = ∫ _r : Sphere3, Q ∂μ by simp,
      ← integral_sub (integrable_bondTestProj d₁ d₂ μ) (integrable_const Q)]
  have hOsq : (bondVerificationOp d₁ d₂ μ - Q) ^ 2 = ∫ r, (∫ s, f r * f s ∂μ) ∂μ := by
    rw [sq, hO, ← integral_mul_const_of_integrable hf_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    exact (integral_const_mul_of_integrable (c := f r) hf_int).symm
  have hinner_cont : Continuous (fun r : Sphere3 ↦ ∫ s, f r * f s ∂μ) := by
    have heq : (fun r : Sphere3 ↦ ∫ s, f r * f s ∂μ) = fun r ↦ f r * (∫ s, f s ∂μ) :=
      funext fun r ↦ integral_const_mul_of_integrable (c := f r) hf_int
    rw [heq]; exact hf_cont.mul continuous_const
  have htr1 : LinearMap.trace ℂ (BondSpace d₁ d₂)
      ((bondVerificationOp d₁ d₂ μ - Q) ^ 2).toLinearMap =
      ∫ r, (∫ s, LinearMap.trace ℂ (BondSpace d₁ d₂) (f r * f s).toLinearMap ∂μ) ∂μ := by
    rw [hOsq]
    change traceCLM (BondSpace d₁ d₂) (∫ r, (∫ s, f r * f s ∂μ) ∂μ) = _
    rw [← (traceCLM (BondSpace d₁ d₂)).integral_comp_comm
      (hinner_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    exact ((traceCLM (BondSpace d₁ d₂)).integral_comp_comm
      ((continuous_const.mul hf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  rw [htr1]
  simp_rw [show ∀ r s, LinearMap.trace ℂ (BondSpace d₁ d₂) (f r * f s).toLinearMap =
      (((d₁ + d₂ : ℝ) - 3 + (2 : ℝ) ^ (2 - ((d₁ + d₂ : ℕ) : ℤ)) *
        ∑ j ∈ Finset.range ((d₁ + d₂) / 2 + 1),
          ((d₁ + d₂).choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j) : ℝ) : ℂ) from
    fun r s ↦ bondTestProj_sub_overlap_trace_eq_even_sum d₁ d₂ r s]
  have hofReal : ∀ g : Sphere3 → ℝ, (∫ u, (g u : ℂ) ∂μ) = ((∫ u, g u ∂μ : ℝ) : ℂ) :=
    fun g ↦ integral_ofReal
  simp_rw [hofReal]
  congr 1
  set d := d₁ + d₂
  have hc_inner : ∀ (r : Sphere3) (j : ℕ),
      Continuous (fun s : Sphere3 ↦ (d.choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j)) :=
    fun r j ↦ continuous_const.mul
      (((innerSL ℝ r.1).continuous.comp continuous_subtype_val).pow (2 * j))
  have hinner_eval : ∀ r : Sphere3,
      (∫ s, ((d₁ + d₂ : ℝ) - 3 + (2 : ℝ) ^ (2 - (d : ℤ)) *
        ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j)) ∂μ) =
      (d₁ + d₂ : ℝ) - 3 + (2 : ℝ) ^ (2 - (d : ℤ)) *
        ∑ j ∈ Finset.range (d / 2 + 1),
          (d.choose (2 * j) : ℝ) * (∫ s, (inner ℝ r.1 s.1) ^ (2 * j) ∂μ) := by
    intro r
    have hsum_cont : Continuous (fun s : Sphere3 ↦
        ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j)) :=
      continuous_finsetSum _ fun j _ ↦ hc_inner r j
    have hsum_int : Integrable (fun s : Sphere3 ↦
        ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * (inner ℝ r.1 s.1) ^ (2 * j)) μ :=
      hsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const _) (hsum_int.const_mul _), integral_const,
      show μ.real Set.univ = 1 by simp [Measure.real], one_smul, integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun j _ ↦
        (hc_inner r j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp_rw [hinner_eval]
  have houter_cont : ∀ j : ℕ, Continuous (fun r : Sphere3 ↦
      (d.choose (2 * j) : ℝ) * (∫ s, (inner ℝ r.1 s.1) ^ (2 * j) ∂μ)) :=
    fun j ↦ continuous_const.mul (continuous_inner_pow_integral (2 * j) μ)
  have houter_int : Integrable (fun r : Sphere3 ↦
      ∑ j ∈ Finset.range (d / 2 + 1),
        (d.choose (2 * j) : ℝ) * (∫ s, (inner ℝ r.1 s.1) ^ (2 * j) ∂μ)) μ :=
    (continuous_finsetSum _ fun j _ ↦ houter_cont j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) (houter_int.const_mul _), integral_const,
    show μ.real Set.univ = 1 by simp [Measure.real], one_smul, integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun j _ ↦
      (houter_cont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← sphereFramePotential_def]

private lemma choose_div_odd_sum (d : ℕ) :
    (d : ℝ) - 3 + (2 : ℝ) ^ (2 - (d : ℤ)) *
        ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * (1 / (2 * (j : ℝ) + 1)) =
      ((d : ℝ) - 1) ^ 2 / ((d : ℝ) + 1) := by
  have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Finset.range (d / 2 + 1),
      (d.choose (2 * j) : ℝ) * (1 / (2 * (j : ℝ) + 1)) =
        ((d + 1).choose (2 * j + 1) : ℝ) / ((d : ℝ) + 1) := by
    intro j hj
    have hle : 2 * j ≤ d := by have := Finset.mem_range.mp hj; omega
    have hnat : (d + 1) * d.choose (2 * j) = (d + 1).choose (2 * j + 1) * (2 * j + 1) := by
      have hA := Nat.choose_mul_factorial_mul_factorial hle
      have hB := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 1 ≤ d + 1 by omega)
      have hsub : d + 1 - (2 * j + 1) = d - 2 * j := by omega
      rw [hsub, Nat.factorial_succ d, Nat.factorial_succ (2 * j)] at hB
      have hfac : (d + 1) * d.choose (2 * j) * ((2 * j).factorial * (d - 2 * j).factorial) =
          (d + 1).choose (2 * j + 1) * (2 * j + 1) *
            ((2 * j).factorial * (d - 2 * j).factorial) := by
        calc
          _ = (d + 1) * (d.choose (2 * j) * (2 * j).factorial * (d - 2 * j).factorial) := by ring
          _ = (d + 1) * d.factorial := by rw [hA]
          _ = (d + 1).choose (2 * j + 1) * ((2 * j + 1) * (2 * j).factorial) *
                (d - 2 * j).factorial := hB.symm
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hfac
    have hreal : ((d : ℝ) + 1) * (d.choose (2 * j) : ℝ) =
        ((d + 1).choose (2 * j + 1) : ℝ) * (2 * (j : ℝ) + 1) := by exact_mod_cast hnat
    have hj_ne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, odd_choose_sum_eq_pow d]
  have hzpow : (2 : ℝ) ^ (2 - (d : ℤ)) = 4 / (2 : ℝ) ^ d := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_two, zpow_natCast]; norm_num
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [hzpow]; field_simp; ring

/-- Sharp lower bound `((d₁ + d₂) - 1)² / ((d₁ + d₂) + 1) ≤ Re tr[(Ω_e(μ) - Q_e)²]`. -/
theorem bondVerificationOp_sub_sq_trace_ge (d₁ d₂ : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    ((d₁ + d₂ : ℝ) - 1) ^ 2 / ((d₁ + d₂ : ℝ) + 1) ≤
      Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂)
        ((bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂) ^ 2).toLinearMap) := by
  rw [trace_bondVerificationOp_sub_sq_eq_framePotential, Complex.ofReal_re]
  set d := d₁ + d₂
  have hd_cast : ((d : ℕ) : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := Nat.cast_add d₁ d₂
  rw [← hd_cast, ← choose_div_odd_sum d]
  have hpow_pos : 0 ≤ (2 : ℝ) ^ (2 - (d : ℤ)) := by positivity
  have hsum_le : ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * (1 / (2 * (j : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (d / 2 + 1), (d.choose (2 * j) : ℝ) * sphereFramePotential (2 * j) μ :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (sphereFramePotential_even_ge j μ) (Nat.cast_nonneg _)
  nlinarith

/-- Saturation equivalence:
`Re tr[(Ω_e(μ) - Q_e)²] = ((d₁ + d₂) - 1)² / ((d₁ + d₂) + 1)` iff `symmetrizeSphereMeasure μ` is a
spherical `(d₁ + d₂)`-design. -/
theorem bondVerificationOp_sub_sq_trace_eq_iff (d₁ d₂ : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂)
        ((bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂) ^ 2).toLinearMap) =
        ((d₁ + d₂ : ℝ) - 1) ^ 2 / ((d₁ + d₂ : ℝ) + 1) ↔
      IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ) := by
  rw [trace_bondVerificationOp_sub_sq_eq_framePotential, Complex.ofReal_re,
    isSphericalDesign_symmetrize_iff_even_framePotential]
  set d := d₁ + d₂
  have hd_cast : ((d : ℕ) : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := Nat.cast_add d₁ d₂
  rw [← hd_cast, ← choose_div_odd_sum d]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 - (d : ℤ)) := by positivity
  constructor
  · intro heq j hj
    have hsum_eq : ∑ i ∈ Finset.range (d / 2 + 1),
        (d.choose (2 * i) : ℝ) * (sphereFramePotential (2 * i) μ - 1 / (2 * (i : ℝ) + 1)) = 0 := by
      have h1 : ∑ i ∈ Finset.range (d / 2 + 1),
          (d.choose (2 * i) : ℝ) * sphereFramePotential (2 * i) μ =
          ∑ i ∈ Finset.range (d / 2 + 1),
            (d.choose (2 * i) : ℝ) * (1 / (2 * (i : ℝ) + 1)) := by nlinarith
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (sphereFramePotential_even_ge i μ))).mp hsum_eq
    have hj_mem : j ∈ Finset.range (d / 2 + 1) := Finset.mem_range.mpr (by omega)
    have hch_pos : (0 : ℝ) < d.choose (2 * j) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hall j hj_mem)).resolve_left hch_pos.ne')
  · intro hdes
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hdes j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma selfAdjoint_eq_zero_of_trace_sq_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {D : H →L[ℂ] H}
    (hD_sa : IsSelfAdjoint D) (htr : LinearMap.trace ℂ H (D ^ 2).toLinearMap = 0) : D = 0 := by
  have hsym : (D : H →ₗ[ℂ] H).IsSymmetric := hD_sa.isSymmetric
  set n := Module.finrank ℂ H
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have heig : ∀ i : Fin n, D (b i) = (lam i : ℂ) • b i := fun i ↦
    hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have htr_lam : LinearMap.trace ℂ H (D ^ 2).toLinearMap = ∑ i : Fin n, ((lam i ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : ∀ y : H, b.toBasis.repr y i = inner ℂ (b i) y := fun y ↦ by
      have h2 := congrArg (inner ℂ (b i)) (b.toBasis.sum_repr y)
      simp only [OrthonormalBasis.coe_toBasis, inner_sum, inner_smul_right] at h2
      rw [Finset.sum_eq_single i] at h2
      · rwa [b.inner_eq_one, mul_one] at h2
      · intro j _ hji; rw [b.inner_eq_zero hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hrepr]
    change inner ℂ (b i) (D (D (b i))) = ((lam i ^ 2 : ℝ) : ℂ)
    rw [heig, map_smul, heig, smul_smul, inner_smul_right, b.inner_eq_one, mul_one]
    push_cast; ring
  have hre : ∑ i : Fin n, lam i ^ 2 = 0 := by
    have h1 := congrArg Complex.re (htr_lam.symm.trans htr)
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at h1
    exact h1
  have hlam0 : ∀ i : Fin n, lam i = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre i
      (Finset.mem_univ i))
  ext x
  rw [← b.toBasis.sum_repr x, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, OrthonormalBasis.coe_toBasis, heig i, hlam0 i, Complex.ofReal_zero, zero_smul,
    smul_zero]

private lemma sub_smul_proj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {O P : H →L[ℂ] H} {c : ℝ}
    (hPP : P * P = P) (hOP : O * P = O) (hPO : P * O = O) :
    (O - (c : ℂ) • P) ^ 2 = O ^ 2 - (2 * c : ℂ) • O + ((c ^ 2 : ℝ) : ℂ) • P := by
  have h2c : (2 * c : ℂ) • O = (c : ℂ) • O + (c : ℂ) • O := by
    rw [← add_smul]; congr 1; ring
  have hc2 : ((c : ℂ) * (c : ℂ)) • P = ((c ^ 2 : ℝ) : ℂ) • P := by
    congr 1; push_cast; ring
  rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
    hOP, hPO, hPP, ← sq, hc2, h2c]
  abel

/-- Any distribution `μ` whose center symmetrization is a spherical `(d₁ + d₂)`-design yields
the homogeneous bond verification operator `Ω_e(μ) = Q_e + ((d₁ + d₂ - 1) / (d₁ + d₂ + 1)) P_e`. -/
theorem bondVerificationOp_eq_homogeneous_of_isSphericalDesign {d₁ d₂ : ℕ}
    (μ : Measure Sphere3) [IsProbabilityMeasure μ]
    (hdes : IsSphericalDesign (d₁ + d₂) (symmetrizeSphereMeasure μ)) :
    bondVerificationOp d₁ d₂ μ =
      bondLowSpinProj d₁ d₂ +
        ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ := by
  set P := bondMaxSpinProj d₁ d₂
  set Q := bondLowSpinProj d₁ d₂
  set O := bondVerificationOp d₁ d₂ μ - Q
  set c : ℝ := ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1)
  have hP := isOrthProj_bondMaxSpinProj d₁ d₂
  have hO_sa : IsSelfAdjoint O :=
    (isSelfAdjoint_bondVerificationOp d₁ d₂ μ).sub (isOrthProj_bondLowSpinProj d₁ d₂).1
  have hΩQ : bondVerificationOp d₁ d₂ μ * Q = Q := by
    rw [bondVerificationOp_def,
      ← integral_mul_const_of_integrable (integrable_bondTestProj d₁ d₂ μ)]
    have hconst : (fun x : Sphere3 ↦ bondTestProj d₁ d₂ x * Q) = fun _ ↦ Q :=
      funext fun x ↦ bondTestProj_mul_bondLowSpinProj d₁ d₂ x
    rw [hconst, integral_const, show μ.real Set.univ = 1 by simp [Measure.real], one_smul]
  have hOP : O * P = O := by
    have hQ := isOrthProj_bondLowSpinProj d₁ d₂
    calc
      O * P = (bondVerificationOp d₁ d₂ μ - Q) * (1 - Q) := by
        dsimp only [O, Q, P]; rw [bondLowSpinProj_def]; congr 1; abel
      _ = bondVerificationOp d₁ d₂ μ - bondVerificationOp d₁ d₂ μ * Q - Q + Q * Q := by
        simp only [sub_mul, mul_sub, mul_one]; abel
      _ = O := by rw [hΩQ, hQ.2]; dsimp only [O]; abel
  have hPO : P * O = O := by
    calc
      P * O = star P * star O := by rw [hP.1.star_eq, hO_sa.star_eq]
      _ = star (O * P) := (star_mul O P).symm
      _ = O := by rw [hOP, hO_sa.star_eq]
  have htr_Osq : LinearMap.trace ℂ (BondSpace d₁ d₂) (O ^ 2).toLinearMap =
      ((((d₁ + d₂ : ℝ) - 1) ^ 2 / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) := by
    have hre := (bondVerificationOp_sub_sq_trace_eq_iff d₁ d₂ μ).mpr hdes
    have hreal := trace_bondVerificationOp_sub_sq_eq_framePotential d₁ d₂ μ
    rw [hreal] at hre ⊢; rw [Complex.ofReal_re] at hre; exact congrArg Complex.ofReal hre
  have htr_Dsq : LinearMap.trace ℂ (BondSpace d₁ d₂) ((O - (c : ℂ) • P) ^ 2).toLinearMap = 0 := by
    rw [sub_smul_proj_sq hP.2 hOP hPO, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_sub, map_smul, map_smul, htr_Osq,
      trace_bondVerificationOp_sub_bondLowSpinProj, trace_bondMaxSpinProj]
    simp only [smul_eq_mul]
    have hd1 : ((d₁ + d₂ : ℝ) + 1 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 1).ne'
    dsimp only [c]; push_cast; field_simp; ring
  have hD_sa : IsSelfAdjoint (O - (c : ℂ) • P) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, map_smulₛₗ, hO_sa.adjoint_eq,
      hP.1.adjoint_eq, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  exact eq_add_of_sub_eq' (sub_eq_zero.mp (selfAdjoint_eq_zero_of_trace_sq_eq_zero hD_sa htr_Dsq))

/-- Explicit homogeneous decomposition of the isotropic bond verification operator:
`Ω_e(μ_iso) = Q_e + ((d₁ + d₂ - 1) / (d₁ + d₂ + 1)) P_e`. -/
theorem bondVerificationOp_isotropic (d₁ d₂ : ℕ) :
    bondVerificationOp d₁ d₂ isotropicSphereMeasure =
      bondLowSpinProj d₁ d₂ +
        ((((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) : ℝ) : ℂ) • bondMaxSpinProj d₁ d₂ := by
  have hsym : symmetrizeSphereMeasure isotropicSphereMeasure = isotropicSphereMeasure := by
    have h_iso_neg : isotropicSphereMeasure.map (-·) = isotropicSphereMeasure := by
      have hfun : Subtype.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))
          (fun x hx ↦ by simpa using hx) = (fun x : Sphere3 ↦ -x) := by ext x i; rfl
      rw [← hfun]; exact LinearIsometryEquiv.map_uniformSphereMeasure _
    rw [symmetrizeSphereMeasure_def, h_iso_neg, ← add_smul]
    have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hhalf, one_smul]
  refine bondVerificationOp_eq_homogeneous_of_isSphericalDesign isotropicSphereMeasure ?_
  rw [hsym]; exact isSphericalDesign_isotropic (d₁ + d₂)

/-- Spectral gap of the isotropic bond verification protocol:
`ν(Ω_e(μ_iso)) = 2 / (d₁ + d₂ + 1)`. -/
theorem subspaceSpectralGap_bondVerificationOp_isotropic {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂) :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂)
      (bondVerificationOp d₁ d₂ isotropicSphereMeasure) =
      2 / ((d₁ + d₂ : ℝ) + 1) := by
  have hd_real : (1 : ℝ) ≤ (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 1 := by linarith
  have hhom : isHomogeneousVerificationOp (bondLowSpinProj d₁ d₂)
      (bondVerificationOp d₁ d₂ isotropicSphereMeasure)
      (((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1)) := by
    refine ⟨?_, div_nonneg (by linarith) hden_pos.le, (div_lt_one hden_pos).mpr (by linarith)⟩
    have h1Q : 1 - bondLowSpinProj d₁ d₂ = bondMaxSpinProj d₁ d₂ := by
      rw [bondLowSpinProj_def]; abel
    rw [h1Q]; exact bondVerificationOp_isotropic d₁ d₂
  have hgap := (subspaceSpectralGap_of_isHomogeneous (isOrthProj_bondLowSpinProj d₁ d₂)
    (bondLowSpinProj_ne_one d₁ d₂) hhom).2
  rw [hgap]; field_simp; ring

/-- Upper bound on the spectral gap of any spin-measurement bond verification protocol:
`ν(Ω_e(μ)) ≤ 2 / (d₁ + d₂ + 1)`. -/
theorem subspaceSpectralGap_bondVerificationOp_le_isotropic {d₁ d₂ : ℕ} (hd : 1 ≤ d₁ + d₂)
    (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    subspaceSpectralGap (bondLowSpinProj d₁ d₂) (bondVerificationOp d₁ d₂ μ) ≤
      2 / ((d₁ + d₂ : ℝ) + 1) := by
  set O := bondVerificationOp d₁ d₂ μ - bondLowSpinProj d₁ d₂
  have hOP : O * bondMaxSpinProj d₁ d₂ = O := by
    have hcomp := sub_proj_eq_comp_one_sub (isOrthProj_bondLowSpinProj d₁ d₂)
      (isSubspaceTest_bondVerificationOp hd μ)
    have h1Q : 1 - bondLowSpinProj d₁ d₂ = bondMaxSpinProj d₁ d₂ := by
      rw [bondLowSpinProj_def]; abel
    rw [h1Q] at hcomp
    calc
      O * bondMaxSpinProj d₁ d₂ =
          (bondMaxSpinProj d₁ d₂ * bondVerificationOp d₁ d₂ μ * bondMaxSpinProj d₁ d₂) *
            bondMaxSpinProj d₁ d₂ := by rw [← hcomp]
      _ = bondMaxSpinProj d₁ d₂ * bondVerificationOp d₁ d₂ μ *
            (bondMaxSpinProj d₁ d₂ * bondMaxSpinProj d₁ d₂) := by simp only [mul_assoc]
      _ = O := by rw [(isOrthProj_bondMaxSpinProj d₁ d₂).2, ← hcomp]
  have htr_le : ((d₁ + d₂ : ℝ) - 1) ≤ ((d₁ + d₂ : ℝ) + 1) * ‖O‖ := by
    have htrO : Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂) O.toLinearMap) =
        (d₁ + d₂ : ℝ) - 1 := by
      rw [trace_bondVerificationOp_sub_bondLowSpinProj]; simp
    have htr_sum : Complex.re (LinearMap.trace ℂ (BondSpace d₁ d₂) O.toLinearMap) =
        ∑ M : Fin (d₁ + d₂ + 1),
          Complex.re (inner ℂ (bondMaxSpinBasisVec d₁ d₂ M) (O (bondMaxSpinBasisVec d₁ d₂ M))) := by
      have hmul : O = ∑ M : Fin (d₁ + d₂ + 1),
          O * rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M) :=
        calc
          O = O * bondMaxSpinProj d₁ d₂ := hOP.symm
          _ = O * ∑ M : Fin (d₁ + d₂ + 1),
                rankOne ℂ (bondMaxSpinBasisVec d₁ d₂ M) (bondMaxSpinBasisVec d₁ d₂ M) := by
            rw [bondMaxSpinProj_def]
          _ = _ := Finset.mul_sum _ _ _
      conv_lhs => rw [hmul]
      rw [ContinuousLinearMap.toLinearMap_sum, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne,
        InnerProductSpace.trace_rankOne]
    rw [← htrO, htr_sum]
    have hcard : (((Finset.univ : Finset (Fin (d₁ + d₂ + 1))).card : ℝ)) = (d₁ + d₂ : ℝ) + 1 := by
      simp [Nat.cast_add, add_assoc]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    set vM := bondMaxSpinBasisVec d₁ d₂ M
    have hnormM : ‖vM‖ = 1 := by
      have h1 := inner_bondMaxSpinBasisVec d₁ d₂ M M
      simp only [↓reduceIte] at h1
      rw [inner_self_eq_norm_sq_to_K] at h1
      have h2 : (((‖vM‖ : ℝ) : ℂ) ^ 2) = 1 := h1
      rw [← Complex.ofReal_pow] at h2
      have h3 : ‖vM‖ ^ 2 = 1 := Complex.ofReal_injective h2
      nlinarith [norm_nonneg vM]
    calc
      Complex.re (inner ℂ vM (O vM)) ≤ ‖inner ℂ vM (O vM)‖ := Complex.re_le_norm _
      _ ≤ ‖vM‖ * ‖O vM‖ := norm_inner_le_norm _ _
      _ ≤ ‖vM‖ * (‖O‖ * ‖vM‖) := mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg _)
      _ = ‖O‖ := by rw [hnormM]; ring
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) + (d₂ : ℝ) + 1 := by positivity
  have hbeta_ge : ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) ≤ ‖O‖ :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  rw [subspaceSpectralGap_def, subspaceBeta_def]
  have h1 : 1 - ((d₁ + d₂ : ℝ) - 1) / ((d₁ + d₂ : ℝ) + 1) = 2 / ((d₁ + d₂ : ℝ) + 1) := by
    field_simp; ring
  linarith

end Papers.arxiv_2206_15292
