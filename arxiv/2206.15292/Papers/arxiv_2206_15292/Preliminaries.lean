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

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Preliminaries: Subspace Verification, Hypergraph Matchings, and Frustration-Free Hamiltonians

This module formalizes Section 2 of Zhu, Li, and Chen
(`arXiv:2206.15292v3`): quantum state and subspace verification operators, spectral gaps,
worst-case pass probability attainment, sample complexity bounds, hypergraph matching covers and
edge colorings, Vizing's bounds, and frustration-free local Hamiltonians.

## Main declarations

- `IsOrthProj`, `loewnerLE`: orthogonal projectors and the Loewner partial order on bounded
  operators on a complex Hilbert space.
- `IsSubspaceTest`, `pureStateProj`, `verificationOp`, `subspaceBeta`, `subspaceSpectralGap`,
  `isHomogeneousVerificationOp`, `infidelity_passProb_le`, `exists_state_infidelity_passProb_eq`,
  `minSampleCount`, `minSampleCount_le_div`: subspace and pure-state verification protocols, sharp
  worst-case passing probability `1 - ν(Ω) ε` under infidelity `ε`, and sample complexity upper
  bound.
- `IsHypergraphMatching`, `IsHypergraphMatchingCover`, `chromaticIndex_le_of_matchingCover`,
  `exists_pairwiseDisjoint_matchingCover_of_isProperEdgeColoring`, `hypergraphOfSimpleGraph`,
  `exists_matchingCover_simpleGraph_le_maxDegree_add_one`,
  `exists_pairwiseDisjoint_matchingCover_chromaticIndex`, `chromaticIndex_eq_sInf_matchingCover`,
  `vizing_chromaticIndex_bounds`: hypergraph matchings, matching covers, chromatic index
  characterization, and Vizing's two-sided bounds on simple graphs.
- `FrustrationFreeHam`, `FrustrationFreeHam.spectralGap`, `FrustrationFreeHam.nonCommuteIndex`:
  frustration-free projector Hamiltonians, ground-space projector commutation, spectral gap, and
  non-commutation index `g(H)`.

## Source correspondence

- Section 2 (`EVGS.tex:518-573`): `pureStateProj`,
  `isSubspaceTest_pureStateProj_iff`, `IsSubspaceTest`, `verificationOp`, `subspaceBeta`,
  `subspaceSpectralGap`, `isHomogeneousVerificationOp`, `infidelity_passProb_le`,
  `exists_state_infidelity_passProb_eq`, `minSampleCount`, `minSampleCount_le_div`.
- Section 2 (`EVGS.tex:574-599`, Hypergraphs & Vizing bounds): `IsHypergraphMatching`,
  `IsHypergraphMatchingCover`, `chromaticIndex_le_of_matchingCover`,
  `exists_pairwiseDisjoint_matchingCover_of_isProperEdgeColoring`,
  `hypergraphOfSimpleGraph`, `exists_matchingCover_simpleGraph_le_maxDegree_add_one`,
  `exists_pairwiseDisjoint_matchingCover_chromaticIndex`, `chromaticIndex_eq_sInf_matchingCover`,
  `vizing_chromaticIndex_bounds`.
- Section 2 (`EVGS.tex:600-613`): `FrustrationFreeHam`,
  `FrustrationFreeHam.op`, `FrustrationFreeHam.groundSpace`,
  `FrustrationFreeHam.groundProjector`, `FrustrationFreeHam.spectralGap`,
  `FrustrationFreeHam.nonCommuteIndex`.

## Formalization Notes

None.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2206_15292

section OperatorOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Loewner partial order `A ≤ B` on bounded operators on a complex Hilbert space:
`0 ≤ Re (inner ℂ x ((B - A) x))` for all `x : H`. -/
@[expose]
def loewnerLE (A B : H →L[ℂ] H) : Prop :=
  ∀ x : H, 0 ≤ Complex.re (inner ℂ x ((B - A) x))

/-- Definitional unfolding of `loewnerLE`. -/
lemma loewnerLE_def (A B : H →L[ℂ] H) :
    loewnerLE A B ↔ ∀ x : H, 0 ≤ Complex.re (inner ℂ x ((B - A) x)) := Iff.rfl

/-- `loewnerLE` is reflexive. -/
theorem loewnerLE_refl (A : H →L[ℂ] H) : loewnerLE A A := by
  intro x
  simp

/-- `loewnerLE` is transitive. -/
theorem loewnerLE_trans {A B C : H →L[ℂ] H} (hAB : loewnerLE A B) (hBC : loewnerLE B C) :
    loewnerLE A C := by
  intro x
  have h1 := hAB x
  have h2 := hBC x
  have hdecomp : C - A = (C - B) + (B - A) := by abel
  rw [hdecomp, add_apply, inner_add_right, Complex.add_re]
  linarith

/-- Adding two Loewner inequalities preserves `loewnerLE`. -/
theorem loewnerLE_add {A₁ B₁ A₂ B₂ : H →L[ℂ] H} (h₁ : loewnerLE A₁ B₁) (h₂ : loewnerLE A₂ B₂) :
    loewnerLE (A₁ + A₂) (B₁ + B₂) := by
  intro x
  have hdecomp : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [hdecomp, add_apply, inner_add_right, Complex.add_re]
  linarith [h₁ x, h₂ x]

/-- Scaling by a nonnegative real number preserves `loewnerLE`. -/
theorem loewnerLE_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {A B : H →L[ℂ] H} (hAB : loewnerLE A B) :
    loewnerLE ((c : ℂ) • A) ((c : ℂ) • B) := by
  intro x
  have hdecomp : (c : ℂ) • B - (c : ℂ) • A = (c : ℂ) • (B - A) := by simp [smul_sub]
  rw [hdecomp, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  exact mul_nonneg hc (hAB x)

section Complete

variable [CompleteSpace H]

/-- An orthogonal projector on a complex Hilbert space `H`: a self-adjoint idempotent bounded
linear operator `P : H →L[ℂ] H`. -/
@[expose]
def IsOrthProj (P : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint P ∧ P * P = P

/-- Definitional unfolding of `IsOrthProj`. -/
lemma isOrthProj_def (P : H →L[ℂ] H) : IsOrthProj P ↔ IsSelfAdjoint P ∧ P * P = P := Iff.rfl

/-- Every submodule orthogonal projection `U.starProjection` satisfies `IsOrthProj`. -/
theorem isOrthProj_starProjection (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    IsOrthProj U.starProjection :=
  ⟨isSelfAdjoint_starProjection U, U.isIdempotentElem_starProjection⟩

/-- The identity operator `1 : H →L[ℂ] H` is an orthogonal projector. -/
@[simp]
theorem isOrthProj_one : IsOrthProj (1 : H →L[ℂ] H) :=
  ⟨IsSelfAdjoint.one _, mul_one _⟩

/-- The zero operator `0 : H →L[ℂ] H` is an orthogonal projector. -/
@[simp]
theorem isOrthProj_zero : IsOrthProj (0 : H →L[ℂ] H) :=
  ⟨IsSelfAdjoint.zero _, mul_zero _⟩

/-- If `P` is an orthogonal projector, then `1 - P` is also an orthogonal projector. -/
theorem IsOrthProj.one_sub {P : H →L[ℂ] H} (hP : IsOrthProj P) : IsOrthProj (1 - P) := by
  refine ⟨IsSelfAdjoint.sub (IsSelfAdjoint.one (H →L[ℂ] H)) hP.1, ?_⟩
  calc
    (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP.2]; abel

/-- The product of two commuting orthogonal projectors is an orthogonal projector. -/
theorem IsOrthProj.mul_of_commute {P Q : H →L[ℂ] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hcomm : Commute P Q) : IsOrthProj (P * Q) := by
  refine ⟨?_, ?_⟩
  · change star (P * Q) = P * Q
    rw [star_mul, hP.1.star_eq, hQ.1.star_eq, hcomm.eq]
  · calc
      (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [hcomm.eq]
      _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
      _ = P * Q := by rw [hP.2, hQ.2]

/-- For an orthogonal projector `P`, `‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem IsOrthProj.norm_sq_add_norm_sq_one_sub {P : H →L[ℂ] H} (hP : IsOrthProj P) (x : H) :
    ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hortho : inner ℂ (P x) ((1 - P) x) = 0 := by
    calc
      inner ℂ (P x) ((1 - P) x) = inner ℂ x (P.adjoint ((1 - P) x)) :=
        (ContinuousLinearMap.adjoint_inner_right P x ((1 - P) x)).symm
      _ = inner ℂ x ((P * (1 - P)) x) := by rw [hP.1.adjoint_eq]; rfl
      _ = 0 := by
        have hzero : P * (1 - P) = 0 := by
          calc
            P * (1 - P) = P - P * P := by noncomm_ring
            _ = 0 := by rw [hP.2, sub_self]
        rw [hzero]
        simp
  have hortho' : inner ℂ ((1 - P) x) (P x) = 0 := by
    rw [← inner_conj_symm, hortho, map_zero]
  have hsum : P x + (1 - P) x = x := by simp
  have hexp : inner ℂ x x = inner ℂ (P x) (P x) + inner ℂ ((1 - P) x) ((1 - P) x) := by
    conv_lhs => rw [← hsum]
    rw [inner_add_left, inner_add_right, inner_add_right, hortho, hortho']
    ring
  have h1 : Complex.re (inner ℂ x x) = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : Complex.re (inner ℂ (P x) (P x)) = ‖P x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : Complex.re (inner ℂ ((1 - P) x) ((1 - P) x)) = ‖(1 - P) x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hre := congrArg Complex.re hexp
  rw [Complex.add_re, h1, h2, h3] at hre
  exact hre.symm

/-- For an orthogonal projector `P`, `‖P x‖ ^ 2 = Complex.re (inner ℂ x (P x))`. -/
theorem IsOrthProj.norm_sq_eq_re_inner {P : H →L[ℂ] H} (hP : IsOrthProj P) (x : H) :
    ‖P x‖ ^ 2 = Complex.re (inner ℂ x (P x)) := by
  have h1 : inner ℂ (P x) (P x) = inner ℂ x (P x) := by
    calc
      inner ℂ (P x) (P x) = inner ℂ x (P.adjoint (P x)) :=
        (ContinuousLinearMap.adjoint_inner_right P x (P x)).symm
      _ = inner ℂ x ((P * P) x) := by rw [hP.1.adjoint_eq]; rfl
      _ = inner ℂ x (P x) := by rw [hP.2]
  have h2 : Complex.re (inner ℂ (P x) (P x)) = ‖P x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  linarith [congrArg Complex.re h1]

/-- For an orthogonal projector `P`, `‖P x‖ ≤ ‖x‖`. -/
theorem IsOrthProj.norm_apply_le {P : H →L[ℂ] H} (hP : IsOrthProj P) (x : H) :
    ‖P x‖ ≤ ‖x‖ := by
  have h1 := hP.norm_sq_add_norm_sq_one_sub x
  have h2 : 0 ≤ ‖(1 - P) x‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (P x), norm_nonneg x]

/-- The operator norm of an orthogonal projector is at most `1`. -/
theorem IsOrthProj.norm_le_one {P : H →L[ℂ] H} (hP : IsOrthProj P) :
    ‖P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ by simpa using hP.norm_apply_le x

/-- Every orthogonal projector satisfies `0 ≤ P` and `P ≤ 1` in the Loewner order. -/
theorem IsOrthProj.loewnerLE_zero_and_one {P : H →L[ℂ] H} (hP : IsOrthProj P) :
    loewnerLE 0 P ∧ loewnerLE P 1 := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [sub_zero]
    rw [← hP.norm_sq_eq_re_inner]
    exact sq_nonneg _
  · rw [← hP.one_sub.norm_sq_eq_re_inner]
    exact sq_nonneg _

/-- For a self-adjoint operator `A` satisfying `0 ≤ A ≤ 1`, its operator norm is at most `1`. -/
theorem norm_le_one_of_loewnerLE_one {A : H →L[ℂ] H} (hsa : IsSelfAdjoint A)
    (h0 : loewnerLE 0 A) (h1 : loewnerLE A 1) : ‖A‖ ≤ 1 := by
  rw [A.norm_eq_iSup_rayleighQuotient hsa.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst hx; simp [ContinuousLinearMap.rayleighQuotient]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlo : 0 ≤ Complex.re (inner ℂ x (A x)) := by simpa using h0 x
    have hhi : Complex.re (inner ℂ x (A x)) ≤ ‖x‖ ^ 2 := by
      have h1x := h1 x
      simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re] at h1x
      have hxx : Complex.re (inner ℂ x x) = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    have hsym_x : Complex.re (inner ℂ (A x) x) = Complex.re (inner ℂ x (A x)) := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    change |Complex.re (inner ℂ (A x) x) / ‖x‖ ^ 2| ≤ 1
    rw [hsym_x, abs_of_nonneg (div_nonneg hlo hpos.le)]
    exact (div_le_one hpos).mpr hhi

end Complete

end OperatorOrder

section SubspaceVerification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The verification operator `Ω = ∑ l, p_l T_l` built from tests `T_l` and weights `p_l`. -/
@[expose]
def verificationOp {ι : Type*} [Fintype ι] (p : ι → ℝ) (T : ι → (H →L[ℂ] H)) :
    H →L[ℂ] H :=
  ∑ l : ι, (p l : ℂ) • T l

/-- Definitional unfolding of `verificationOp`. -/
lemma verificationOp_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (T : ι → (H →L[ℂ] H)) :
    verificationOp p T = ∑ l : ι, (p l : ℂ) • T l := by rfl

/-- For a subspace verification operator `Ω` and target projector `Q`, `β(Ω) = ‖Ω - Q‖`. -/
@[expose]
noncomputable def subspaceBeta (Q Ω : H →L[ℂ] H) : ℝ :=
  ‖Ω - Q‖

/-- Definitional unfolding of `subspaceBeta`. -/
lemma subspaceBeta_def (Q Ω : H →L[ℂ] H) : subspaceBeta Q Ω = ‖Ω - Q‖ := by rfl

/-- The spectral gap `ν(Ω) = 1 - β(Ω) = 1 - ‖Ω - Q‖`. -/
@[expose]
noncomputable def subspaceSpectralGap (Q Ω : H →L[ℂ] H) : ℝ :=
  1 - subspaceBeta Q Ω

/-- Definitional unfolding of `subspaceSpectralGap`. -/
lemma subspaceSpectralGap_def (Q Ω : H →L[ℂ] H) :
    subspaceSpectralGap Q Ω = 1 - subspaceBeta Q Ω := by rfl

/-- A verification operator `Ω` is homogeneous if `Ω = Q + λ (1 - Q)` for some `0 ≤ λ < 1`. -/
@[expose]
def isHomogeneousVerificationOp (Q Ω : H →L[ℂ] H) (lam : ℝ) : Prop :=
  Ω = Q + (lam : ℂ) • (1 - Q) ∧ 0 ≤ lam ∧ lam < 1

/-- Definitional unfolding of `isHomogeneousVerificationOp`. -/
lemma isHomogeneousVerificationOp_def (Q Ω : H →L[ℂ] H) (lam : ℝ) :
    isHomogeneousVerificationOp Q Ω lam ↔ Ω = Q + (lam : ℂ) • (1 - Q) ∧ 0 ≤ lam ∧ lam < 1 :=
  Iff.rfl

/-- Rank-one projector `|ψ⟩⟨ψ|` associated with a vector `ψ : H` for pure-state verification. -/
@[expose]
noncomputable def pureStateProj (ψ : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ψ ψ

/-- Definitional unfolding of `pureStateProj`. -/
lemma pureStateProj_def (ψ : H) : pureStateProj ψ = InnerProductSpace.rankOne ℂ ψ ψ := by rfl

/-- On a finite-dimensional Hilbert space, `tr(|ψ⟩⟨ψ| σ) = ⟨ψ, σ ψ⟩`. -/
theorem trace_pureStateProj_mul [FiniteDimensional ℂ H] (ψ : H) (σ : H →L[ℂ] H) :
    LinearMap.trace ℂ H (pureStateProj ψ * σ).toLinearMap = inner ℂ ψ (σ ψ) := by
  have hcomm :=
    LinearMap.trace_mul_comm (R := ℂ) (M := H) (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap
      σ.toLinearMap
  have hcomp :
      σ.toLinearMap * (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap =
        (σ.comp (InnerProductSpace.rankOne ℂ ψ ψ)).toLinearMap := rfl
  rw [pureStateProj_def, ContinuousLinearMap.toLinearMap_mul, hcomm, hcomp,
    InnerProductSpace.comp_rankOne, InnerProductSpace.trace_rankOne]

section CompleteVerification

variable [CompleteSpace H]

/-- For any unit vector `ψ`, `pureStateProj ψ` is an orthogonal projector. -/
theorem isOrthProj_pureStateProj {ψ : H} (hψ : ‖ψ‖ = 1) : IsOrthProj (pureStateProj ψ) := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', pureStateProj_def,
      InnerProductSpace.adjoint_rankOne]
  · rw [pureStateProj_def, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, hψ]
    simp

/-- A subspace test operator `T` for a target projector `Q` satisfies `0 ≤ T ≤ 1` and
`T * Q = Q`. -/
@[expose]
def IsSubspaceTest (Q T : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint T ∧ loewnerLE 0 T ∧ loewnerLE T 1 ∧ T * Q = Q

/-- Definitional unfolding of `IsSubspaceTest`. -/
lemma isSubspaceTest_def (Q T : H →L[ℂ] H) :
    IsSubspaceTest Q T ↔ IsSelfAdjoint T ∧ loewnerLE 0 T ∧ loewnerLE T 1 ∧ T * Q = Q := Iff.rfl

/-- For a unit target state `ψ`, `T` is a subspace test for `pureStateProj ψ` iff `0 ≤ T ≤ 1` and
`T ψ = ψ`. -/
theorem isSubspaceTest_pureStateProj_iff {ψ : H} (hψ : ‖ψ‖ = 1) (T : H →L[ℂ] H) :
    IsSubspaceTest (pureStateProj ψ) T ↔
      IsSelfAdjoint T ∧ loewnerLE 0 T ∧ loewnerLE T 1 ∧ T ψ = ψ := by
  rw [isSubspaceTest_def, pureStateProj_def, ContinuousLinearMap.mul_def,
    InnerProductSpace.comp_rankOne]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · have h1 := DFunLike.congr_fun h ψ
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hψ] at h1
    norm_num at h1
    exact h1
  · intro hTψ
    rw [hTψ]

/-- Any probability-weighted combination of subspace tests is itself a subspace test. -/
theorem isSubspaceTest_verificationOp {ι : Type*} [Fintype ι] {Q : H →L[ℂ] H}
    {p : ι → ℝ} (hp0 : ∀ l, 0 ≤ p l) (hpsum : ∑ l, p l = 1)
    {T : ι → (H →L[ℂ] H)} (hT : ∀ l, IsSubspaceTest Q (T l)) :
    IsSubspaceTest Q (verificationOp p T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change star (verificationOp p T) = verificationOp p T
    rw [verificationOp, star_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hT l).1.star_eq]
  · intro x
    simp only [sub_zero, verificationOp, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, inner_sum, inner_smul_right, Complex.re_sum,
      Complex.re_ofReal_mul]
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp0 l) ?_
    simpa using (hT l).2.1 x
  · intro x
    have h1x : Complex.re (inner ℂ x x) = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [sub_apply, one_apply_eq_self, verificationOp,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      inner_sub_right, inner_sum, inner_smul_right, Complex.sub_re, Complex.re_sum,
      Complex.re_ofReal_mul]
    have hbound : ∑ l : ι, p l * Complex.re (inner ℂ x (T l x)) ≤ ∑ l : ι, p l * ‖x‖ ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 l)
      have htl := (hT l).2.2.1 x
      simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re] at htl
      linarith
    rw [← Finset.sum_mul, hpsum, one_mul] at hbound
    linarith
  · rw [verificationOp, Finset.sum_mul]
    calc
      ∑ l : ι, ((p l : ℂ) • T l) * Q = ∑ l : ι, (p l : ℂ) • (T l * Q) := by
        refine Finset.sum_congr rfl fun l _ ↦ smul_mul_assoc _ _ _
      _ = ∑ l : ι, (p l : ℂ) • Q := by
        refine Finset.sum_congr rfl fun l _ ↦ by rw [(hT l).2.2.2]
      _ = (∑ l : ι, (p l : ℂ)) • Q := (Finset.sum_smul ..).symm
      _ = Q := by
        have hsumC : (∑ l : ι, (p l : ℂ)) = 1 := by exact_mod_cast hpsum
        rw [hsumC, one_smul]

/-- If `Q` is an orthogonal projector with `Q ≠ 1` and `Ω = Q + λ (1 - Q)` (`0 ≤ λ < 1`), then
`β(Ω) = λ` and `ν(Ω) = 1 - λ`. -/
theorem subspaceSpectralGap_of_isHomogeneous {Q Ω : H →L[ℂ] H}
    (hQ : IsOrthProj Q) (hQne : Q ≠ 1) {lam : ℝ}
    (hhom : isHomogeneousVerificationOp Q Ω lam) :
    subspaceBeta Q Ω = lam ∧ subspaceSpectralGap Q Ω = 1 - lam := by
  rcases hhom with ⟨hΩ, hlam0, _⟩
  have h1Q : IsOrthProj (1 - Q) := hQ.one_sub
  have h1Qne : 1 - Q ≠ 0 := sub_ne_zero.mpr hQne.symm
  have hnorm1Q : ‖1 - Q‖ = 1 := by
    apply le_antisymm h1Q.norm_le_one
    obtain ⟨v, hv⟩ : ∃ v : H, (1 - Q) v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h1Qne (ContinuousLinearMap.ext hall)
    have hidem : (1 - Q) ((1 - Q) v) = (1 - Q) v := by
      calc
        (1 - Q) ((1 - Q) v) = ((1 - Q) * (1 - Q)) v := rfl
        _ = (1 - Q) v := by rw [h1Q.2]
    have hle := (1 - Q).le_opNorm ((1 - Q) v)
    rw [hidem] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv)
  have hbeta : subspaceBeta Q Ω = lam := by
    rw [subspaceBeta_def, hΩ, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hlam0, hnorm1Q, mul_one]
  exact ⟨hbeta, by rw [subspaceSpectralGap_def, hbeta]⟩

/-- For any subspace test `Ω` (`IsSubspaceTest Q Ω`) where `Q` is an orthogonal projector,
`Ω - Q = (1 - Q) * Ω * (1 - Q)`. -/
theorem sub_proj_eq_comp_one_sub {Q Ω : H →L[ℂ] H} (hQ : IsOrthProj Q)
    (hΩ : IsSubspaceTest Q Ω) :
    Ω - Q = (1 - Q) * Ω * (1 - Q) := by
  have hΩQ : Ω * Q = Q := hΩ.2.2.2
  have hQΩ : Q * Ω = Q := by
    calc
      Q * Ω = star Q * star Ω := by rw [hQ.1.star_eq, hΩ.1.star_eq]
      _ = star (Ω * Q) := (star_mul Ω Q).symm
      _ = star Q := by rw [hΩQ]
      _ = Q := hQ.1.star_eq
  calc
    Ω - Q = Ω - Q - Q + Q * Q := by rw [hQ.2]; abel
    _ = Ω - Q * Ω - Ω * Q + Q * Ω * Q := by rw [hQΩ, hΩQ]
    _ = (1 - Q) * Ω * (1 - Q) := by noncomm_ring

/-- Worst-case passing probability bound under infidelity `ε`:
for any state `σ` (`0 ≤ σ`, `tr σ = 1`) with `Re tr(Q σ) ≤ 1 - ε`,
`Re tr(Ω σ) ≤ 1 - ν(Ω) ε`. -/
theorem infidelity_passProb_le [FiniteDimensional ℂ H] {Q Ω σ : H →L[ℂ] H}
    (hQ : IsOrthProj Q) (hΩ : IsSubspaceTest Q Ω)
    (hσ_sa : IsSelfAdjoint σ) (hσ_pos : ∀ x : H, 0 ≤ Complex.re (inner ℂ x (σ x)))
    (hσ_tr : LinearMap.trace ℂ H σ.toLinearMap = 1)
    {ε : ℝ} (hε : Complex.re (LinearMap.trace ℂ H (Q * σ).toLinearMap) ≤ 1 - ε) :
    Complex.re (LinearMap.trace ℂ H (Ω * σ).toLinearMap) ≤
      1 - subspaceSpectralGap Q Ω * ε := by
  set n := Module.finrank ℂ H
  have hsym_σ : (σ : H →ₗ[ℂ] H).IsSymmetric := hσ_sa.isSymmetric
  let b := hsym_σ.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym_σ.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ by
    have heig := hsym_σ.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i
    exact _root_.eigenvalue_nonneg_of_nonneg heig (fun u ↦ by simpa using hσ_pos u)
  have hσ_mul : ∀ i, σ (b i) = (lam i : ℂ) • b i := fun i ↦
    hsym_σ.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
  have htr_eq : ∀ A : H →L[ℂ] H,
      Complex.re (LinearMap.trace ℂ H (A * σ).toLinearMap) =
        ∑ i : Fin n, lam i * Complex.re (inner ℂ (b i) (A (b i))) := by
    intro A
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    simp only [ContinuousLinearMap.toLinearMap_mul, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : ∀ y : H, b.toBasis.repr y i = inner ℂ (b i) y := by
      intro y
      have h2 := congrArg (inner ℂ (b i)) (b.toBasis.sum_repr y)
      simp only [OrthonormalBasis.coe_toBasis, inner_sum, inner_smul_right] at h2
      rw [Finset.sum_eq_single i] at h2
      · rw [b.inner_eq_one, mul_one] at h2; exact h2
      · intro j _ hji; rw [b.inner_eq_zero hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [LinearMap.toMatrix_apply, mul_apply_eq_comp]
    simp only [ContinuousLinearMap.coe_coe, hσ_mul, map_smul, OrthonormalBasis.coe_toBasis,
      Finsupp.smul_apply, smul_eq_mul, hrepr, Complex.re_ofReal_mul]
  have hsum_lam : ∑ i : Fin n, lam i = 1 := by
    have htr1 := htr_eq 1
    simp only [one_mul, hσ_tr, Complex.one_re, one_apply_eq_self,
      OrthonormalBasis.inner_eq_one, mul_one] at htr1
    exact htr1.symm
  have hbeta_nn : 0 ≤ subspaceBeta Q Ω := norm_nonneg _
  have hadj1Q : (1 - Q).adjoint = 1 - Q := hQ.one_sub.1.adjoint_eq
  have hinner_one_sub : ∀ (A : H →L[ℂ] H) (u : H),
      inner ℂ u (((1 - Q) * A * (1 - Q)) u) = inner ℂ ((1 - Q) u) (A ((1 - Q) u)) := by
    intro A u
    calc
      inner ℂ u (((1 - Q) * A * (1 - Q)) u) =
          inner ℂ u ((1 - Q) (A ((1 - Q) u))) := rfl
      _ = inner ℂ u ((1 - Q).adjoint (A ((1 - Q) u))) := by rw [hadj1Q]
      _ = inner ℂ ((1 - Q) u) (A ((1 - Q) u)) :=
        ContinuousLinearMap.adjoint_inner_right (1 - Q) u (A ((1 - Q) u))
  have hbar_bound : ∀ i : Fin n,
      Complex.re (inner ℂ (b i) ((Ω - Q) (b i))) ≤
        subspaceBeta Q Ω * (1 - Complex.re (inner ℂ (b i) (Q (b i)))) := by
    intro i
    have hcomp := sub_proj_eq_comp_one_sub hQ hΩ
    have hidem : (1 - Q) ((1 - Q) (b i)) = (1 - Q) (b i) := by
      calc
        (1 - Q) ((1 - Q) (b i)) = ((1 - Q) * (1 - Q)) (b i) := rfl
        _ = (1 - Q) (b i) := by rw [hQ.one_sub.2]
    have hinner_eq : inner ℂ (b i) ((Ω - Q) (b i)) =
        inner ℂ ((1 - Q) (b i)) ((Ω - Q) ((1 - Q) (b i))) := by
      calc
        inner ℂ (b i) ((Ω - Q) (b i)) =
            inner ℂ (b i) (((1 - Q) * Ω * (1 - Q)) (b i)) := by rw [hcomp]
        _ = inner ℂ ((1 - Q) (b i)) (Ω ((1 - Q) (b i))) := hinner_one_sub Ω (b i)
        _ = inner ℂ ((1 - Q) ((1 - Q) (b i))) (Ω ((1 - Q) ((1 - Q) (b i)))) := by rw [hidem]
        _ = inner ℂ ((1 - Q) (b i)) (((1 - Q) * Ω * (1 - Q)) ((1 - Q) (b i))) :=
          (hinner_one_sub Ω ((1 - Q) (b i))).symm
        _ = inner ℂ ((1 - Q) (b i)) ((Ω - Q) ((1 - Q) (b i))) := by rw [← hcomp]
    have hcs : Complex.re (inner ℂ ((1 - Q) (b i)) ((Ω - Q) ((1 - Q) (b i)))) ≤
        subspaceBeta Q Ω * ‖(1 - Q) (b i)‖ ^ 2 := by
      calc
        Complex.re (inner ℂ ((1 - Q) (b i)) ((Ω - Q) ((1 - Q) (b i)))) ≤
            ‖inner ℂ ((1 - Q) (b i)) ((Ω - Q) ((1 - Q) (b i)))‖ := Complex.re_le_norm _
        _ ≤ ‖(1 - Q) (b i)‖ * ‖(Ω - Q) ((1 - Q) (b i))‖ := norm_inner_le_norm _ _
        _ ≤ ‖(1 - Q) (b i)‖ * (‖Ω - Q‖ * ‖(1 - Q) (b i)‖) :=
          mul_le_mul_of_nonneg_left ((Ω - Q).le_opNorm _) (norm_nonneg _)
        _ = subspaceBeta Q Ω * ‖(1 - Q) (b i)‖ ^ 2 := by
          rw [subspaceBeta_def]; ring
    have hpyth := hQ.norm_sq_add_norm_sq_one_sub (b i)
    rw [b.norm_eq_one i, one_pow, hQ.norm_sq_eq_re_inner] at hpyth
    rw [hinner_eq]
    nlinarith
  have htr_sub : Complex.re (LinearMap.trace ℂ H ((Ω - Q) * σ).toLinearMap) ≤
      subspaceBeta Q Ω * (1 - Complex.re (LinearMap.trace ℂ H (Q * σ).toLinearMap)) := by
    rw [htr_eq (Ω - Q), htr_eq Q]
    calc
      ∑ i : Fin n, lam i * Complex.re (inner ℂ (b i) ((Ω - Q) (b i))) ≤
          ∑ i : Fin n,
            lam i * (subspaceBeta Q Ω * (1 - Complex.re (inner ℂ (b i) (Q (b i))))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbar_bound i) (hlam_nonneg i)
      _ = subspaceBeta Q Ω *
          (∑ i : Fin n, lam i - ∑ i : Fin n, lam i * Complex.re (inner ℂ (b i) (Q (b i)))) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = subspaceBeta Q Ω *
          (1 - ∑ i : Fin n, lam i * Complex.re (inner ℂ (b i) (Q (b i)))) := by rw [hsum_lam]
  have htr_lin : Complex.re (LinearMap.trace ℂ H (Ω * σ).toLinearMap) =
      Complex.re (LinearMap.trace ℂ H ((Ω - Q) * σ).toLinearMap) +
        Complex.re (LinearMap.trace ℂ H (Q * σ).toLinearMap) := by
    have hsplit : ((Ω * σ).toLinearMap : H →ₗ[ℂ] H) =
        ((Ω - Q) * σ).toLinearMap + (Q * σ).toLinearMap := by
      ext x; simp [sub_mul]
    rw [hsplit, map_add, Complex.add_re]
  have hbeta_le : subspaceBeta Q Ω ≤ 1 := by
    rw [subspaceBeta_def]
    apply norm_le_one_of_loewnerLE_one (hΩ.1.sub hQ.1)
    · intro x
      have hcomp := sub_proj_eq_comp_one_sub hQ hΩ
      simp only [sub_zero, hcomp, hinner_one_sub]
      simpa using hΩ.2.1 ((1 - Q) x)
    · intro x
      have hΩ1 := hΩ.2.2.1 x
      have hQ0 := hQ.loewnerLE_zero_and_one.1 x
      simp only [sub_apply, one_apply_eq_self, sub_zero,
        inner_sub_right, Complex.sub_re] at hΩ1 hQ0 ⊢
      linarith
  rw [htr_lin, subspaceSpectralGap_def]
  nlinarith

/-- Sharpness (attainment of the maximum) in the worst-case passing probability identity: when `Q`
is a nontrivial orthogonal projector (`Q ≠ 0`, `Q ≠ 1`) on a finite-dimensional Hilbert space and
`0 ≤ ε ≤ 1`, there exists a quantum state `σ` (`0 ≤ σ`, `tr σ = 1`) with `Re tr(Q σ) = 1 - ε` and
`Re tr(Ω σ) = 1 - ν(Ω) ε`. -/
theorem exists_state_infidelity_passProb_eq [FiniteDimensional ℂ H] {Q Ω : H →L[ℂ] H}
    (hQ : IsOrthProj Q) (hQ0 : Q ≠ 0) (hQ1 : Q ≠ 1) (hΩ : IsSubspaceTest Q Ω)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ σ : H →L[ℂ] H, IsSelfAdjoint σ ∧ (∀ x : H, 0 ≤ Complex.re (inner ℂ x (σ x))) ∧
      LinearMap.trace ℂ H σ.toLinearMap = 1 ∧
      Complex.re (LinearMap.trace ℂ H (Q * σ).toLinearMap) = 1 - ε ∧
      Complex.re (LinearMap.trace ℂ H (Ω * σ).toLinearMap) =
        1 - subspaceSpectralGap Q Ω * ε := by
  obtain ⟨u₀, hu₀⟩ : ∃ u : H, Q u ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ0 (ContinuousLinearMap.ext hall)
  have hnu₀ : 0 < ‖Q u₀‖ := norm_pos_iff.mpr hu₀
  let v₀ : H := ((‖Q u₀‖⁻¹ : ℝ) : ℂ) • Q u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnu₀.le),
      inv_mul_cancel₀ hnu₀.ne']
  have hQv₀ : Q v₀ = v₀ := by
    simp only [v₀, map_smul]; congr 1; exact DFunLike.congr_fun hQ.2 u₀
  have hΩv₀ : Ω v₀ = v₀ := by
    rw [← hQv₀, ← mul_apply_eq_comp, hΩ.2.2.2, hQv₀]
  obtain ⟨v₁, hv₁_norm, hQv₁, hΩv₁⟩ :
      ∃ v₁ : H, ‖v₁‖ = 1 ∧ Q v₁ = 0 ∧ Ω v₁ = (subspaceBeta Q Ω : ℂ) • v₁ := by
    set A := Ω - Q
    by_cases hA0 : ‖A‖ = 0
    · have hAeq : A = 0 := norm_eq_zero.mp hA0
      have h1Qne : 1 - Q ≠ 0 := sub_ne_zero.mpr hQ1.symm
      obtain ⟨w, hw⟩ : ∃ w : H, (1 - Q) w ≠ 0 := by
        by_contra hall; push Not at hall; exact h1Qne (ContinuousLinearMap.ext hall)
      have hnw : 0 < ‖(1 - Q) w‖ := norm_pos_iff.mpr hw
      let v₁ : H := ((‖(1 - Q) w‖⁻¹ : ℝ) : ℂ) • (1 - Q) w
      have hv₁_n : ‖v₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
          inv_mul_cancel₀ hnw.ne']
      have hQv₁ : Q v₁ = 0 := by
        simp only [v₁, map_smul]
        have hmul : Q ((1 - Q) w) = 0 := by
          change (Q * (1 - Q)) w = 0
          rw [mul_sub, mul_one, hQ.2, sub_self, zero_apply]
        rw [hmul, smul_zero]
      have hΩv₁ : Ω v₁ = (subspaceBeta Q Ω : ℂ) • v₁ := by
        have hΩeq : Ω = Q := sub_eq_zero.mp hAeq
        rw [subspaceBeta_def, hA0, Complex.ofReal_zero, zero_smul, hΩeq, hQv₁]
      exact ⟨v₁, hv₁_n, hQv₁, hΩv₁⟩
    · have hA_pos_norm : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
      have hA_sa : IsSelfAdjoint A := hΩ.1.sub hQ.1
      have hA_pos : ∀ x : H, 0 ≤ Complex.re (inner ℂ x (A x)) := fun x ↦ by
        have hcomp := sub_proj_eq_comp_one_sub hQ hΩ
        have hadj1Q : (1 - Q).adjoint = 1 - Q := hQ.one_sub.1.adjoint_eq
        change 0 ≤ Complex.re (inner ℂ x ((Ω - Q) x))
        rw [hcomp]
        have hin : inner ℂ x (((1 - Q) * Ω * (1 - Q)) x) =
            inner ℂ ((1 - Q) x) (Ω ((1 - Q) x)) := by
          calc
            inner ℂ x (((1 - Q) * Ω * (1 - Q)) x) =
                inner ℂ x ((1 - Q).adjoint (Ω ((1 - Q) x))) := by rw [hadj1Q]; rfl
            _ = _ := ContinuousLinearMap.adjoint_inner_right (1 - Q) x (Ω ((1 - Q) x))
        rw [hin]
        simpa using hΩ.2.1 ((1 - Q) x)
      set n := Module.finrank ℂ H
      have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := hA_sa.isSymmetric
      let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
      let μ := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
      have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i ↦
        _root_.eigenvalue_nonneg_of_nonneg
          (hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i) hA_pos
      have hn_pos : 0 < n := by
        by_contra hn0
        have hzero_n : n = 0 := by omega
        have hu0 : Q u₀ = 0 := by
          rw [← b.sum_repr (Q u₀)]
          exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hzero_n ▸ i)
        exact hu₀ hu0
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne_univ μ
      obtain ⟨i₀, _, hi₀M⟩ := Finset.exists_mem_eq_sup' hne_univ μ
      have hM_nn : 0 ≤ M := by
        have hEq : M = μ i₀ := hi₀M
        rw [hEq]
        exact hμ_nn i₀
      have hμ_le_norm : ∀ i : Fin n, μ i ≤ ‖A‖ := fun i ↦ by
        have heig := hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
        have h1 : ‖A (b i)‖ = μ i := by
          change ‖(A : H →ₗ[ℂ] H) (b i)‖ = μ i
          rw [heig, norm_smul]
          change ‖(μ i : ℂ)‖ * ‖b i‖ = μ i
          rw [Complex.norm_of_nonneg (hμ_nn i), b.norm_eq_one, mul_one]
        simpa [h1, b.norm_eq_one] using A.le_opNorm (b i)
      have hnorm_le_M : ‖A‖ ≤ M := by
        refine ContinuousLinearMap.opNorm_le_bound A hM_nn fun x ↦ ?_
        have hx_exp : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
        have hAx : A x = ∑ i : Fin n, (b.repr x i * (μ i : ℂ)) • b i := by
          conv_lhs => rw [hx_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig : A (b i) = (μ i : ℂ) • b i :=
            hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
          rw [map_smul, heig, smul_smul]
        have hAx_sq : ‖A x‖ ^ 2 = ∑ i : Fin n, (μ i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
          have hreprA : ∀ i : Fin n, b.repr (A x) i = b.repr x i * (μ i : ℂ) := fun i ↦ by
            rw [OrthonormalBasis.repr_apply_apply, hAx, inner_sum, Finset.sum_eq_single i]
            · rw [inner_smul_right, b.inner_eq_one, mul_one, OrthonormalBasis.repr_apply_apply]
            · intro j _ hji
              rw [inner_smul_right, b.inner_eq_zero hji.symm, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have h1 : ‖b.repr (A x)‖ ^ 2 = ‖A x‖ ^ 2 := by rw [b.repr.norm_map]
          rw [PiLp.norm_sq_eq_of_L2] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hreprA i, norm_mul, Complex.norm_of_nonneg (hμ_nn i)]
          ring
        have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
          have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map]
          rw [PiLp.norm_sq_eq_of_L2] at h1
          simpa [Real.norm_eq_abs, sq_abs] using h1.symm
        have hsq_le : ‖A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
          rw [hAx_sq, mul_pow, hx_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (hμ_nn i) (Finset.le_sup' μ (Finset.mem_univ i)) 2
        nlinarith [norm_nonneg (A x), mul_nonneg hM_nn (norm_nonneg x)]
      have hμ_eq : μ i₀ = ‖A‖ := le_antisymm (hμ_le_norm i₀) (hi₀M ▸ hnorm_le_M)
      have hAb : A (b i₀) = (‖A‖ : ℂ) • b i₀ := by
        rw [← hμ_eq]
        exact hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i₀
      have hQΩ : Q * Ω = Q := by
        calc
          Q * Ω = star (Ω * Q) := by rw [star_mul, hQ.1.star_eq, hΩ.1.star_eq]
          _ = Q := by rw [hΩ.2.2.2, hQ.1.star_eq]
      have hQA : Q * A = 0 := by
        change Q * (Ω - Q) = 0
        rw [mul_sub, hQΩ, hQ.2, sub_self]
      have hQb : Q (b i₀) = 0 := by
        have h0 : Q (A (b i₀)) = 0 := by
          change (Q * A) (b i₀) = 0; rw [hQA, zero_apply]
        rw [hAb, map_smul, smul_eq_zero] at h0
        rcases h0 with hnorm0 | hqb0
        · exact absurd (Complex.ofReal_injective hnorm0) hA_pos_norm.ne'
        · exact hqb0
      have hΩb : Ω (b i₀) = (subspaceBeta Q Ω : ℂ) • b i₀ := by
        have hsplit : Ω (b i₀) = Q (b i₀) + A (b i₀) := by simp [A]
        rw [hsplit, hQb, zero_add, hAb, subspaceBeta_def]
      exact ⟨b i₀, b.norm_eq_one i₀, hQb, hΩb⟩
  let P₀ := InnerProductSpace.rankOne ℂ v₀ v₀
  let P₁ := InnerProductSpace.rankOne ℂ v₁ v₁
  let σ : H →L[ℂ] H := ((1 - ε : ℝ) : ℂ) • P₀ + (ε : ℂ) • P₁
  have hP_sa : ∀ v : H, IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) := fun v ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', InnerProductSpace.adjoint_rankOne]
  have hP_tr : ∀ {v : H}, ‖v‖ = 1 →
      LinearMap.trace ℂ H (InnerProductSpace.rankOne ℂ v v).toLinearMap = 1 := fun hv ↦ by
    rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hv]; simp
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsSelfAdjoint.add ?_ ?_
    · change star (((1 - ε : ℝ) : ℂ) • P₀) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hP_sa v₀).star_eq]
    · change star ((ε : ℂ) • P₁) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hP_sa v₁).star_eq]
  · intro x
    simp only [σ, add_apply, smul_apply, P₀, P₁, InnerProductSpace.rankOne_apply,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
    have hnn : ∀ v : H, 0 ≤ Complex.re (inner ℂ v x * inner ℂ x v) := fun v ↦ by
      have hc : inner ℂ x v = starRingEnd ℂ (inner ℂ v x) := (inner_conj_symm (𝕜 := ℂ) x v).symm
      rw [hc, mul_comm, Complex.conj_mul']
      norm_cast
      exact sq_nonneg _
    exact add_nonneg (mul_nonneg (by linarith) (hnn v₀)) (mul_nonneg hε0 (hnn v₁))
  · have htrσ : LinearMap.trace ℂ H σ.toLinearMap =
        ((1 - ε : ℝ) : ℂ) * LinearMap.trace ℂ H P₀.toLinearMap +
          (ε : ℂ) * LinearMap.trace ℂ H P₁.toLinearMap := by
      simp only [σ, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, smul_eq_mul]
    rw [htrσ, hP_tr hv₀_norm, hP_tr hv₁_norm, mul_one, mul_one]
    exact_mod_cast sub_add_cancel 1 ε
  · have hQP₀ : Q * P₀ = P₀ := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hQv₀]
    have hQP₁ : Q * P₁ = 0 := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hQv₁]
      ext x; simp
    have hmul : Q * σ = ((1 - ε : ℝ) : ℂ) • P₀ := by
      simp only [σ, mul_add, mul_smul_comm, hQP₀, hQP₁, smul_zero, add_zero]
    rw [hmul, ContinuousLinearMap.toLinearMap_smul, map_smul, hP_tr hv₀_norm, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  · have hΩP₀ : Ω * P₀ = P₀ := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hΩv₀]
    have hΩP₁ : Ω * P₁ = (subspaceBeta Q Ω : ℂ) • P₁ := by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne, hΩv₁]
      ext x
      change inner ℂ v₁ x • ((subspaceBeta Q Ω : ℂ) • v₁) =
        (subspaceBeta Q Ω : ℂ) • (inner ℂ v₁ x • v₁)
      rw [smul_smul, smul_smul, mul_comm]
    have hmul : Ω * σ = ((1 - ε : ℝ) : ℂ) • P₀ + (ε * subspaceBeta Q Ω : ℂ) • P₁ := by
      simp only [σ, mul_add, mul_smul_comm, hΩP₀, hΩP₁, smul_smul]
    rw [hmul, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, map_smul, hP_tr hv₀_norm,
      hP_tr hv₁_norm]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero, subspaceSpectralGap_def]
    ring

end CompleteVerification

/-- Minimum number of tests `N = ⌈ln δ / ln(1 - ν ε)⌉` required to achieve infidelity `ε` and
significance level `δ`. -/
@[expose]
noncomputable def minSampleCount (ν ε δ : ℝ) : ℕ :=
  Nat.ceil (Real.log δ / Real.log (1 - ν * ε))

/-- Definitional unfolding of `minSampleCount`. -/
lemma minSampleCount_def (ν ε δ : ℝ) :
    minSampleCount ν ε δ = Nat.ceil (Real.log δ / Real.log (1 - ν * ε)) := by rfl

/-- Sample complexity upper bound `N ≤ ⌈ln(δ⁻¹) / (ν ε)⌉`. -/
theorem minSampleCount_le_div {ν ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hνε0 : 0 < ν * ε) (hνε1 : ν * ε < 1) :
    minSampleCount ν ε δ ≤ Nat.ceil (Real.log δ⁻¹ / (ν * ε)) := by
  rw [minSampleCount_def]
  apply Nat.ceil_mono
  have hlog_pos : 0 < 1 - ν * ε := by linarith
  have hlog_neg : Real.log (1 - ν * ε) < 0 := Real.log_neg hlog_pos (by linarith)
  have hlog_le : Real.log (1 - ν * ε) ≤ -(ν * ε) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  rw [Real.log_inv]
  have h1 : Real.log δ / Real.log (1 - ν * ε) = (-Real.log δ) / (-Real.log (1 - ν * ε)) := by
    rw [neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_left (by linarith) hνε0 (by linarith)

end SubspaceVerification

section HypergraphMatchings

variable {V : Type*}

/-- A subset `M` of hyperedges of `G : Hypergraph V` is a matching if no two distinct hyperedges in
`M` intersect (`EVGS.tex:584`). -/
@[expose]
def IsHypergraphMatching (G : Hypergraph V) (M : Set (Set V)) : Prop :=
  M ⊆ E(G) ∧ M.PairwiseDisjoint id

/-- Definitional unfolding of `IsHypergraphMatching`. -/
lemma isHypergraphMatching_def (G : Hypergraph V) (M : Set (Set V)) :
    IsHypergraphMatching G M ↔ M ⊆ E(G) ∧ M.PairwiseDisjoint id := Iff.rfl

/-- A family `M : Fin m → Set (Set V)` is a matching cover of `G` if each `M l` is a matching and
`⋃ l, M l = E(G)` (`EVGS.tex:584-585`). -/
@[expose]
def IsHypergraphMatchingCover (G : Hypergraph V) (m : ℕ) (M : Fin m → Set (Set V)) : Prop :=
  (∀ l : Fin m, IsHypergraphMatching G (M l)) ∧ (⋃ l : Fin m, M l) = E(G)

/-- Definitional unfolding of `IsHypergraphMatchingCover`. -/
lemma isHypergraphMatchingCover_def (G : Hypergraph V) (m : ℕ) (M : Fin m → Set (Set V)) :
    IsHypergraphMatchingCover G m M ↔
      (∀ l : Fin m, IsHypergraphMatching G (M l)) ∧ (⋃ l : Fin m, M l) = E(G) := Iff.rfl

/-- Every matching cover of size `m` determines a proper edge coloring of `G` with `m` colors,
so `G.chromaticIndex ≤ m` when `E(G)` is finite (`EVGS.tex:585-587`). -/
theorem chromaticIndex_le_of_matchingCover (G : Hypergraph V) (hE : E(G).Finite) {m : ℕ}
    {M : Fin m → Set (Set V)} (hcov : IsHypergraphMatchingCover G m M) :
    G.chromaticIndex ≤ m := by
  classical
  have hex : ∀ e : E(G), ∃ l : Fin m, e.1 ∈ M l := by
    intro e
    have he : e.1 ∈ ⋃ l : Fin m, M l := hcov.2.symm ▸ e.2
    simpa using he
  let c : E(G) → Fin m := fun e ↦ Classical.choose (hex e)
  have hc_mem : ∀ e : E(G), e.1 ∈ M (c e) := fun e ↦ Classical.choose_spec (hex e)
  have hprop : G.IsProperEdgeColoring c := by
    intro e₁ e₂ hadj hceq
    have h1 := hc_mem e₁
    have h2 : e₂.1 ∈ M (c e₁) := hceq ▸ hc_mem e₂
    have hdisj_e := (hcov.1 (c e₁)).2 h1 h2 (Subtype.coe_ne_coe.mpr hadj.1)
    exact Set.not_disjoint_iff.mpr hadj.2 hdisj_e
  rw [G.chromaticIndex_le_iff hE]
  exact ⟨c, hprop⟩

/-- Every proper edge coloring `c : E(G) → Fin m` determines a pairwise-disjoint matching cover
of `G` of size `m` (`EVGS.tex:585`). -/
theorem exists_pairwiseDisjoint_matchingCover_of_isProperEdgeColoring (G : Hypergraph V)
    {m : ℕ} {c : E(G) → Fin m} (hc : G.IsProperEdgeColoring c) :
    ∃ M : Fin m → Set (Set V), IsHypergraphMatchingCover G m M ∧
      Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂) := by
  refine ⟨fun l ↦ {e : Set V | ∃ he : e ∈ E(G), c ⟨e, he⟩ = l}, ⟨fun l ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro e ⟨he, _⟩; exact he
  · rintro e₁ ⟨he₁, hc₁⟩ e₂ ⟨he₂, hc₂⟩ hne
    by_contra hndisj
    have hsub_ne : (⟨e₁, he₁⟩ : E(G)) ≠ ⟨e₂, he₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
    have hadj : G.lineGraph.Adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ :=
      ⟨hsub_ne, Set.not_disjoint_iff.mp hndisj⟩
    exact hc hadj (hc₁.trans hc₂.symm)
  · ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c ⟨e, he⟩, he, rfl⟩⟩
  · intro l₁ l₂ hne
    rw [Set.disjoint_left]
    rintro e ⟨he₁, hc₁⟩ ⟨_, hc₂⟩
    exact hne (hc₁.symm.trans hc₂)

/-- The canonical 2-uniform hypergraph associated with a simple graph `G' : SimpleGraph V`. -/
@[expose]
def hypergraphOfSimpleGraph (G' : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ u v : V, G'.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- By Vizing's theorem (`PaperLib.Combinatorics.EdgeColoring.Vizing`), every finite simple
graph admits a pairwise-disjoint matching cover of size at most `G'.maxDegree + 1`
(`EVGS.tex:591-594`). -/
theorem exists_matchingCover_simpleGraph_le_maxDegree_add_one [Fintype V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] :
    ∃ M : Fin (G'.maxDegree + 1) → Set (Set V),
      IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') (G'.maxDegree + 1) M ∧
      Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂) := by
  classical
  obtain ⟨C⟩ := G'.colorable_lineGraph_maxDegree_add_one
  let c := (G'.equivLineGraphColoring (Fin (G'.maxDegree + 1))).symm C
  have hc : G'.IsProperEdgeColoring c.1 := c.2
  let M : Fin (G'.maxDegree + 1) → Set (Set V) :=
    fun l ↦ {e : Set V | ∃ (u v : V) (huv : G'.Adj u v), e = {u, v} ∧ c.1 ⟨s(u, v), huv⟩ = l}
  refine ⟨M, ⟨fun l ↦ ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro e ⟨u, v, huv, rfl, _⟩
    exact ⟨u, v, huv, rfl⟩
  · rintro e₁ ⟨u₁, v₁, huv₁, rfl, hc₁⟩ e₂ ⟨u₂, v₂, huv₂, rfl, hc₂⟩ hne
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro w hw₁ hw₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
    rcases hw₁ with h1 | h1 <;> rcases hw₂ with h2 | h2
    · rw [h1] at h2; subst h2
      have hv : v₁ = v₂ := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc
        u₁ v₁ v₂ huv₁ huv₂ (hc₁.trans hc₂.symm)
      exact hne (by rw [hv])
    · rw [h1] at h2; subst h2
      have hv : v₁ = u₂ := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc
        u₁ v₁ u₂ huv₁ huv₂.symm (by simpa [Sym2.eq_swap] using hc₁.trans hc₂.symm)
      exact hne (by rw [hv, Set.pair_comm])
    · rw [h1] at h2; subst h2
      have hv : u₁ = v₂ := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc
        v₁ u₁ v₂ huv₁.symm huv₂ (by simpa [Sym2.eq_swap] using hc₁.trans hc₂.symm)
      exact hne (by rw [hv, Set.pair_comm])
    · rw [h1] at h2; subst h2
      have hv : u₁ = u₂ := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc
        v₁ u₁ u₂ huv₁.symm huv₂.symm
        (by simpa [Sym2.eq_swap] using hc₁.trans hc₂.symm)
      exact hne (by rw [hv])
  · ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hypergraphOfSimpleGraph, M]
    constructor
    · rintro ⟨_, u, v, huv, rfl, _⟩; exact ⟨u, v, huv, rfl⟩
    · rintro ⟨u, v, huv, rfl⟩; exact ⟨c.1 ⟨s(u, v), huv⟩, u, v, huv, rfl, rfl⟩
  · intro l₁ l₂ hne
    rw [Set.disjoint_left]
    rintro e ⟨u₁, v₁, huv₁, rfl, hc₁⟩ ⟨u₂, v₂, huv₂, hpair, hc₂⟩
    have hsym : (s(u₁, v₁) : Sym2 V) = s(u₂, v₂) := by
      rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have hsub : (⟨s(u₁, v₁), huv₁⟩ : G'.edgeSet) = ⟨s(u₂, v₂), huv₂⟩ := Subtype.ext hsym
    exact hne (hc₁.symm.trans (congrArg c.1 hsub |>.trans hc₂))

/-- Every hypergraph with finite edge set admits a pairwise-disjoint matching cover of size
`G.chromaticIndex` (`EVGS.tex:585-587`). -/
theorem exists_pairwiseDisjoint_matchingCover_chromaticIndex (G : Hypergraph V)
    (hE : E(G).Finite) :
    ∃ M : Fin G.chromaticIndex → Set (Set V),
      IsHypergraphMatchingCover G G.chromaticIndex M ∧
      Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂) := by
  obtain ⟨c, hc⟩ := Hypergraph.isEdgeColorable_iff.mp (G.isEdgeColorable_chromaticIndex hE)
  exact exists_pairwiseDisjoint_matchingCover_of_isProperEdgeColoring G hc

/-- For a hypergraph with finite edge set, the chromatic index `G.chromaticIndex` equals the
minimum size of a matching cover (`EVGS.tex:586`). -/
theorem chromaticIndex_eq_sInf_matchingCover (G : Hypergraph V) (hE : E(G).Finite) :
    G.chromaticIndex =
      sInf {m : ℕ | ∃ M : Fin m → Set (Set V), IsHypergraphMatchingCover G m M} := by
  obtain ⟨M₀, hM₀, _⟩ := exists_pairwiseDisjoint_matchingCover_chromaticIndex G hE
  refine le_antisymm ?_ (Nat.sInf_le ⟨M₀, hM₀⟩)
  refine le_csInf ⟨G.chromaticIndex, M₀, hM₀⟩ ?_
  rintro m ⟨M, hM⟩
  exact chromaticIndex_le_of_matchingCover G hE hM

/-- Vizing's two-sided chromatic-index bounds for any finite simple graph
(`EVGS.tex:593`): `Δ(G') ≤ χ'(G') ≤ Δ(G') + 1`. -/
theorem vizing_chromaticIndex_bounds [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj] :
    G'.maxDegree ≤ (hypergraphOfSimpleGraph G').chromaticIndex ∧
      (hypergraphOfSimpleGraph G').chromaticIndex ≤ G'.maxDegree + 1 := by
  classical
  let G := hypergraphOfSimpleGraph G'
  have hE_fin : E(G).Finite := Set.toFinite E(G)
  have hhi : G.chromaticIndex ≤ G'.maxDegree + 1 := by
    obtain ⟨M, hM, _⟩ := exists_matchingCover_simpleGraph_le_maxDegree_add_one G'
    exact chromaticIndex_le_of_matchingCover G hE_fin hM
  refine ⟨?_, hhi⟩
  by_cases hΔ : G'.maxDegree = 0
  · rw [hΔ]; exact Nat.zero_le _
  · have hV_ne : Nonempty V := by
      by_contra hempty
      exact hΔ (G'.maxDegree_eq_zero_iff.mpr (by ext x; exact False.elim (hempty ⟨x⟩)))
    obtain ⟨u, hu⟩ := G'.exists_maximal_degree_vertex
    obtain ⟨c, hc⟩ := Hypergraph.isEdgeColorable_iff.mp (G.isEdgeColorable_chromaticIndex hE_fin)
    let c_nb : {w : V // w ∈ G'.neighborFinset u} → Fin G.chromaticIndex := fun w ↦
      c ⟨{u, w.1}, ⟨u, w.1, (G'.mem_neighborFinset u w.1).mp w.2, rfl⟩⟩
    have hinj : Function.Injective c_nb := by
      intro w₁ w₂ heq
      by_contra hne
      have hadj₁ : G'.Adj u w₁.1 := (G'.mem_neighborFinset u w₁.1).mp w₁.2
      have hadj₂ : G'.Adj u w₂.1 := (G'.mem_neighborFinset u w₂.1).mp w₂.2
      have hset_ne : ({u, w₁.1} : Set V) ≠ {u, w₂.1} := fun hs ↦ by
        have hw1 : w₁.1 ∈ ({u, w₂.1} : Set V) := hs ▸ Set.mem_insert_of_mem u (Set.mem_singleton _)
        rcases hw1 with h | h
        · exact G'.ne_of_adj hadj₁ h.symm
        · exact hne (Subtype.ext h)
      have hadj_line : G.lineGraph.Adj
          ⟨{u, w₁.1}, ⟨u, w₁.1, hadj₁, rfl⟩⟩ ⟨{u, w₂.1}, ⟨u, w₂.1, hadj₂, rfl⟩⟩ :=
        ⟨Subtype.coe_ne_coe.mp hset_ne, ⟨u, Set.mem_insert u {w₁.1}, Set.mem_insert u {w₂.1}⟩⟩
      exact hc hadj_line heq
    have hcard := Fintype.card_le_of_injective c_nb hinj
    rw [Fintype.card_coe, Fintype.card_fin, G'.card_neighborFinset_eq_degree, ← hu] at hcard
    exact hcard

end HypergraphMatchings

section FrustrationFreeHamiltonians

/-- A frustration-free projector Hamiltonian `H_op = ∑ k, P k` on `H` (`EVGS.tex:600-608`). -/
structure FrustrationFreeHam (ι : Type*) [Fintype ι] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Local projector terms `P_k`. -/
  proj : ι → (H →L[ℂ] H)
  /-- Each local term `P_k` is an orthogonal projector. -/
  isOrthProj_proj : ∀ k : ι, IsOrthProj (proj k)
  /-- Frustration-free condition: the common kernel `⋂ k, ker P_k` is nontrivial. -/
  nontrivial_groundSpace : (⨅ k : ι, (proj k).ker) ≠ ⊥

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Total Hamiltonian operator `H_op = ∑ k, P k` (`EVGS.tex:603`). -/
@[expose]
def FrustrationFreeHam.op {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    H →L[ℂ] H :=
  ∑ k : ι, ham.proj k

/-- Definitional unfolding of `FrustrationFreeHam.op`. -/
lemma FrustrationFreeHam.op_def {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    ham.op = ∑ k : ι, ham.proj k := by rfl

/-- Ground state subspace `⨅ k, ker P_k` of a frustration-free Hamiltonian. -/
@[expose]
def FrustrationFreeHam.groundSpace {ι : Type*} [Fintype ι] (ham : FrustrationFreeHam ι H) :
    Submodule ℂ H :=
  ⨅ k : ι, (ham.proj k).ker

/-- Orthogonal projector `Q₀` onto the ground state space of a frustration-free Hamiltonian
(`EVGS.tex:655`). -/
@[expose]
noncomputable def FrustrationFreeHam.groundProjector {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ H] (ham : FrustrationFreeHam ι H) : H →L[ℂ] H :=
  ham.groundSpace.starProjection

/-- Every local projector `P_k` annihilates the ground state projector `Q₀` on the right:
`P_k * Q₀ = 0`. -/
theorem FrustrationFreeHam.proj_mul_groundProjector {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ H] (ham : FrustrationFreeHam ι H) (k : ι) :
    ham.proj k * ham.groundProjector = 0 := by
  ext x
  have hx : ham.groundProjector x ∈ ham.groundSpace :=
    ham.groundSpace.starProjection_apply_mem x
  have hmem : ham.groundProjector x ∈ (ham.proj k).ker :=
    (Submodule.mem_iInf _).mp hx k
  simpa [FrustrationFreeHam.groundProjector] using hmem

/-- Every local projector `P_k` commutes with the ground state projector `Q₀`. -/
theorem FrustrationFreeHam.commute_proj_groundProjector {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ H] (ham : FrustrationFreeHam ι H) (k : ι) :
    Commute (ham.proj k) ham.groundProjector := by
  have h1 := ham.proj_mul_groundProjector k
  have h2 : ham.groundProjector * ham.proj k = 0 := by
    calc
      ham.groundProjector * ham.proj k =
          star ham.groundProjector * star (ham.proj k) := by
        rw [FrustrationFreeHam.groundProjector,
          (isSelfAdjoint_starProjection ham.groundSpace).star_eq,
          (ham.isOrthProj_proj k).1.star_eq]
      _ = star (ham.proj k * ham.groundProjector) := (star_mul _ _).symm
      _ = 0 := by rw [h1, star_zero]
  exact h1.trans h2.symm

/-- Spectral gap `γ(H)` of a frustration-free Hamiltonian: infimum of positive eigenvalues of `H`
(`EVGS.tex:607`). -/
@[expose]
noncomputable def FrustrationFreeHam.spectralGap {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) : ℝ :=
  sInf {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)}

/-- For any vector `x` orthogonal to the ground space of a frustration-free Hamiltonian on a
finite-dimensional Hilbert space, `γ(H) ‖x‖² ≤ Re (inner ℂ x (H x))` (`EVGS.tex:641`). -/
theorem FrustrationFreeHam.spectralGap_mul_norm_sq_le {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ H] (ham : FrustrationFreeHam ι H) {x : H}
    (hx : x ∈ ham.groundSpaceᗮ) :
    ham.spectralGap * ‖x‖ ^ 2 ≤ Complex.re (inner ℂ x (ham.op x)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set n := Module.finrank ℂ H
  have hsa : IsSelfAdjoint ham.op := by
    change star ham.op = ham.op
    rw [FrustrationFreeHam.op, star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (ham.isOrthProj_proj k).1.star_eq
  have hsym : (ham.op : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
  let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    refine _root_.eigenvalue_nonneg_of_nonneg
      (hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i) fun u ↦ ?_
    change 0 ≤ Complex.re (inner ℂ u (ham.op u))
    simp only [FrustrationFreeHam.op, FunLike.coe_sum, Finset.sum_apply,
      inner_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [← (ham.isOrthProj_proj k).norm_sq_eq_re_inner]
      exact sq_nonneg _
  have hzero_ground : ∀ i : Fin n, lam i = 0 → b i ∈ ham.groundSpace := by
    intro i hli
    have heig : ham.op (b i) = (lam i : ℂ) • b i :=
      hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
    rw [hli, Complex.ofReal_zero, zero_smul] at heig
    have hinner : Complex.re (inner ℂ (b i) (ham.op (b i))) = 0 := by rw [heig]; simp
    simp only [FrustrationFreeHam.op, FunLike.coe_sum, Finset.sum_apply,
      inner_sum, Complex.re_sum] at hinner
    rw [FrustrationFreeHam.groundSpace, Submodule.mem_iInf]
    intro k
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ Complex.re (inner ℂ (b i) (ham.proj j (b i))) := fun j _ ↦ by
      rw [← (ham.isOrthProj_proj j).norm_sq_eq_re_inner]; exact sq_nonneg _
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hinner k (Finset.mem_univ k)
    rw [← (ham.isOrthProj_proj k).norm_sq_eq_re_inner, sq_eq_zero_iff, norm_eq_zero] at hk0
    exact hk0
  have hcoeff_zero : ∀ i : Fin n, lam i = 0 → b.repr x i = 0 := by
    intro i hli
    rw [OrthonormalBasis.repr_apply_apply, hx (b i) (hzero_ground i hli)]
  have hbdd : BddBelow {μ : ℝ | 0 < μ ∧ Module.End.HasEigenvalue ham.op.toLinearMap (μ : ℂ)} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hgap_le : ∀ i : Fin n, lam i ≠ 0 → ham.spectralGap ≤ lam i := by
    intro i hne
    have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hne)
    exact csInf_le hbdd ⟨hpos, hsym.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ H = n) i⟩
  have hx_expand : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
    have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hHx_inner : Complex.re (inner ℂ x (ham.op x)) = ∑ i : Fin n, lam i * ‖b.repr x i‖ ^ 2 := by
    have hop_x : ham.op x = ∑ i : Fin n, (b.repr x i * (lam i : ℂ)) • b i := by
      conv_lhs => rw [hx_expand]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig : ham.op (b i) = (lam i : ℂ) • b i :=
        hsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
      rw [map_smul, heig, smul_smul]
    have hinner_expand : inner ℂ x (ham.op x) =
        inner ℂ (∑ i : Fin n, b.repr x i • b i)
          (∑ i : Fin n, (b.repr x i * (lam i : ℂ)) • b i) := by
      calc
        inner ℂ x (ham.op x) =
            inner ℂ (∑ i : Fin n, b.repr x i • b i) (ham.op x) :=
          congrArg (fun u ↦ inner ℂ u (ham.op x)) hx_expand
        _ = _ := congrArg (inner ℂ _) hop_x
    rw [hinner_expand, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, b.inner_eq_one, mul_one]
      have hconj : starRingEnd ℂ (b.repr x i) * (b.repr x i * (lam i : ℂ)) =
          ((‖b.repr x i‖ ^ 2 : ℝ) : ℂ) * (lam i : ℂ) := by
        rw [← mul_assoc, Complex.conj_mul']
        push_cast
        rfl
      rw [hconj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, b.inner_eq_zero hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hnorm_sq, hHx_inner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hli : lam i = 0
  · rw [hcoeff_zero i hli]; simp
  · exact mul_le_mul_of_nonneg_right (hgap_le i hli) (sq_nonneg _)

/-- Non-commutation index `g(H)` of a projector Hamiltonian `H = ∑ k, P k` (`EVGS.tex:607`):
maximum over `k` of the number of other terms `j ≠ k` that do not commute with `P k`. -/
@[expose]
noncomputable def FrustrationFreeHam.nonCommuteIndex {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) : ℕ := by
  classical
  exact Finset.univ.sup fun k : ι ↦
    #{j ∈ (Finset.univ : Finset ι) | j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j}

/-- Definitional unfolding of `FrustrationFreeHam.nonCommuteIndex`. -/
lemma FrustrationFreeHam.nonCommuteIndex_def {ι : Type*} [Fintype ι]
    (ham : FrustrationFreeHam ι H) :
    ham.nonCommuteIndex = by
      classical
      exact Finset.univ.sup fun k : ι ↦
        #{j ∈ (Finset.univ : Finset ι) |
          j ≠ k ∧ ham.proj j * ham.proj k ≠ ham.proj k * ham.proj j} := by rfl

end FrustrationFreeHamiltonians

end Papers.arxiv_2206_15292
