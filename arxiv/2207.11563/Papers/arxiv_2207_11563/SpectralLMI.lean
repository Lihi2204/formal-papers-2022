/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v2), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2207_11563.BlockMoorePenrose

/-!
# Spectral Extremal Characterizations and Block Linear Matrix Inequalities

This module formalizes the spectral and semidefinite optimization characterizations of Section 2 of
Pavlíková and Ševčovič (`arXiv:2207.11563v2`, `paper-bw.tex`),
expressing the least positive eigenvalue, largest negative eigenvalue, HOMO–LUMO spectral gap, and
HOMO–LUMO index of a real symmetric matrix in terms of its Moore–Penrose pseudoinverse and
Loewner-order linear matrix inequalities (LMIs), together with the Banachiewicz–Schur block LMI
reductions under `(A, B)`-compatibility. All declarations are exported in
`namespace Papers.«arxiv-2207.11563»`.

## Main declarations

* `leastPosEigenvalue`, `largestNegEigenvalue`, and `_def` API: least positive and largest
  negative eigenvalues of a real matrix via `spectrum ℝ M`.
* `leastPosEigenvalue_eq_inv_maxEigenvalue_pinv`, `largestNegEigenvalue_eq_inv_minEigenvalue_pinv`,
  `leastPosEigenvalue_and_largestNegEigenvalue_eq_inv_pinv`: reciprocal extremal eigenvalue formulas
  linking `M` and `M.pinv`.
* `le_smul_one_iff_maxEigenvalue_le`, `smul_one_le_iff_le_minEigenvalue`,
  `isLeast_le_smul_one_maxEigenvalue`, `isGreatest_smul_one_le_minEigenvalue`,
  `loewner_pinv_maxEigenvalue`, `loewner_pinv_minEigenvalue`,
  `isGreatest_smul_pinv_le_one_leastPosEigenvalue`,
  `isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue`: Loewner-order variational
  characterizations of extremal eigenvalues and `λ₊(M)`, `λ₋(M)`.
* `homoLumoGap`, `homoLumoIndex`, `isGreatest_homoLumoGap`, `homoLumoGap_eq_sSup`,
  `isGreatest_homoLumoIndex`, `homoLumoIndex_eq_sSup`: HOMO–LUMO spectral gap and index and their
  nonlinear semidefinite programming formulations.
* `isUnit_and_inv_blockUpperShear`, `blockUpperShear_pinv_fromBlocks_congr`,
  `smul_pinv_fromBlocks_le_one_iff_congr`, `smul_pinv_fromBlocks_le_one_iff_posSemidef`,
  `neg_smul_pinv_fromBlocks_le_one_iff_posSemidef`: congruence identity and block LMI equivalences
  for `(A, B)`-compatible block symmetric matrices `fromBlocks A K Kᵀ B`.
* `exists_fin_two_fromBlocks_spectralLMI_witness`,
  `exists_fin_two_not_isBlockCompatible_ineqmu_fails`: joint non-vacuity witness on
  `Fin 2 ⊕ Fin 2` and compatibility-sharpness counterexample at `μ = 3 / 2`.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563»`:
* `ll. 131–136`, `(\ref{lambdaminmax})`: `leastPosEigenvalue`, `largestNegEigenvalue`,
  `leastPosEigenvalue_pos`, `leastPosEigenvalue_mem_spectrum`, `isLeast_leastPosEigenvalue`,
  `leastPosEigenvalue_eq_inv_maxEigenvalue_pinv`,
  `largestNegEigenvalue_eq_neg_leastPosEigenvalue_neg`, `largestNegEigenvalue_neg`,
  `largestNegEigenvalue_mem_spectrum`, `isGreatest_largestNegEigenvalue`,
  `largestNegEigenvalue_eq_inv_minEigenvalue_pinv`, `maxEigenvalue_pinv_pos`,
  `minEigenvalue_pinv_neg`, `minEigenvalue_pinv_eq_neg`,
  `leastPosEigenvalue_and_largestNegEigenvalue_eq_inv_pinv`.
* `l. 623` and `(\ref{lambdapm})` (`ll. 621–635`): `isLeast_le_smul_one_maxEigenvalue`,
  `sInf_le_smul_one_eq_maxEigenvalue`, `isGreatest_smul_one_le_minEigenvalue`,
  `sSup_smul_one_le_eq_minEigenvalue`, `loewner_pinv_maxEigenvalue`, `loewner_pinv_minEigenvalue`,
  `isGreatest_smul_pinv_le_one_leastPosEigenvalue`,
  `isGreatest_nonneg_smul_pinv_le_one_leastPosEigenvalue`,
  `leastPosEigenvalue_eq_sSup_smul_pinv_le_one`,
  `leastPosEigenvalue_eq_sSup_nonneg_smul_pinv_le_one`,
  `isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue`,
  `isGreatest_nonneg_neg_smul_pinv_le_one_largestNegEigenvalue`,
  `largestNegEigenvalue_eq_neg_sSup_neg_smul_pinv_le_one`,
  `largestNegEigenvalue_eq_neg_sSup_nonneg_neg_smul_pinv_le_one`.
* `(\ref{homolumo})` (`ll. 636–644`): `homoLumoGap`, `homoLumoIndex`, `isGreatest_homoLumoGap`,
  `homoLumoGap_eq_sSup`, `isGreatest_homoLumoIndex`, `homoLumoIndex_eq_sSup`.
* `(\ref{ineqmu})` and `(\ref{ineqeta})` (`ll. 645–681`):
  `blockUpperShear_pinv_fromBlocks_congr`, `smul_pinv_fromBlocks_le_one_iff_congr`,
  `smul_pinv_fromBlocks_le_one_iff_posSemidef`,
  `neg_smul_pinv_fromBlocks_le_one_iff_posSemidef`.
-/

public section

namespace Papers.arxiv_2207_11563

open Matrix
open scoped Matrix MatrixOrder Pointwise Papers.arxiv_2207_11563

/-! ### 1. Least Positive and Largest Negative Eigenvalues -/

section SpectralExtrema

section FintypeOnly

variable {n : Type*} [Fintype n]

private lemma maxEigenvalue_congr {A B : Matrix n n ℝ} (hab : A = B)
    (hA : A.IsSymm) (hB : B.IsSymm) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst hab
  rfl

private lemma maxEigenvalue_eq_zero_of_isEmpty {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hn : IsEmpty n) : hM.maxEigenvalue = 0 := by
  rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]

private lemma minEigenvalue_eq_zero_of_isEmpty {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hn : IsEmpty n) : hM.minEigenvalue = 0 := by
  rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- If `0 < hM.maxEigenvalue` for a real symmetric matrix `M : Matrix n n ℝ`, then the index type
`n` is nonempty. -/
theorem nonempty_of_maxEigenvalue_pos {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) : Nonempty n := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  linarith [maxEigenvalue_eq_zero_of_isEmpty hM hne]

/-- If `hM.minEigenvalue < 0` for a real symmetric matrix `M : Matrix n n ℝ`, then the index type
`n` is nonempty. -/
theorem nonempty_of_minEigenvalue_neg {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) : Nonempty n := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  linarith [minEigenvalue_eq_zero_of_isEmpty hM hne]

/-- Negation reverses extremal eigenvalues: `hM.neg.maxEigenvalue = -hM.minEigenvalue`. -/
theorem maxEigenvalue_neg_eq {M : Matrix n n ℝ} (hM : M.IsSymm) :
    hM.neg.maxEigenvalue = -hM.minEigenvalue := by
  by_cases hn : Nonempty n
  · refine le_antisymm ?_ ?_
    · obtain ⟨w, hw1, heig⟩ := hM.neg.exists_unit_eigenvector_maxEigenvalue
      have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
      have heigM : M *ᵥ w = (-hM.neg.maxEigenvalue) • w := by
        have h := congrArg Neg.neg heig
        simpa [neg_mulVec, neg_smul] using h
      have hIcc := hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hw heigM
      linarith [hIcc.1]
    · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_minEigenvalue
      have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      have heigN : (-M) *ᵥ v = (-hM.minEigenvalue) • v := by
        rw [neg_mulVec, heig, neg_smul]
      have hIcc := hM.neg.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heigN
      exact hIcc.2
  · rw [not_nonempty_iff] at hn
    rw [maxEigenvalue_eq_zero_of_isEmpty hM.neg hn, minEigenvalue_eq_zero_of_isEmpty hM hn,
      neg_zero]

/-- Negation reverses extremal eigenvalues: `hM.neg.minEigenvalue = -hM.maxEigenvalue`. -/
theorem minEigenvalue_neg_eq {M : Matrix n n ℝ} (hM : M.IsSymm) :
    hM.neg.minEigenvalue = -hM.maxEigenvalue := by
  have h := maxEigenvalue_neg_eq hM.neg
  have heq : hM.neg.neg.maxEigenvalue = hM.maxEigenvalue :=
    maxEigenvalue_congr (neg_neg M) hM.neg.neg hM
  linarith

/-- Minimal eigenvalue of `M.pinv` expressed as `-((-M).pinv.maxEigenvalue)`. -/
theorem minEigenvalue_pinv_eq_neg {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (isSymm_pinv hM).minEigenvalue = -(isSymm_pinv hM.neg).maxEigenvalue := by
  have hcongr : (isSymm_pinv hM.neg).maxEigenvalue = (isSymm_pinv hM).neg.maxEigenvalue :=
    maxEigenvalue_congr (pinv_neg M) (isSymm_pinv hM.neg) (isSymm_pinv hM).neg
  rw [hcongr, maxEigenvalue_neg_eq (isSymm_pinv hM), neg_neg]

end FintypeOnly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The least positive real eigenvalue of a square real matrix `M`, defined as the infimum
`sInf {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam}` (defaulting to `0` if `M` has no positive
eigenvalue). -/
noncomputable def leastPosEigenvalue (M : Matrix n n ℝ) : ℝ :=
  sInf {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam}

/-- Definitional unfolding of `leastPosEigenvalue`. -/
theorem leastPosEigenvalue_def (M : Matrix n n ℝ) :
    leastPosEigenvalue M = sInf {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam} := by
  rw [leastPosEigenvalue]

/-- The largest negative real eigenvalue of a square real matrix `M`, defined as the supremum
`sSup {lam : ℝ | lam ∈ spectrum ℝ M ∧ lam < 0}` (defaulting to `0` if `M` has no negative
eigenvalue). -/
noncomputable def largestNegEigenvalue (M : Matrix n n ℝ) : ℝ :=
  sSup {lam : ℝ | lam ∈ spectrum ℝ M ∧ lam < 0}

/-- Definitional unfolding of `largestNegEigenvalue`. -/
theorem largestNegEigenvalue_def (M : Matrix n n ℝ) :
    largestNegEigenvalue M = sSup {lam : ℝ | lam ∈ spectrum ℝ M ∧ lam < 0} := by
  rw [largestNegEigenvalue]

private lemma mem_spectrum_real_of_mulVec_eq_smul {A : Matrix n n ℝ} {lam : ℝ} {v : n → ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = lam • v) : lam ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  intro hunit
  have hker : (lam • (1 : Matrix n n ℝ) - A) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hker)

private lemma mem_spectrum_real_neg_iff (M : Matrix n n ℝ) (lam : ℝ) :
    lam ∈ spectrum ℝ (-M) ↔ -lam ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have heq : -(lam • (1 : Matrix n n ℝ) - -M) = (-lam) • (1 : Matrix n n ℝ) - M := by
    rw [sub_neg_eq_add, neg_add, neg_smul, sub_eq_add_neg]
  rw [← heq]
  exact not_congr ⟨IsUnit.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩

private lemma maxEigenvalue_mem_spectrum [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm) :
    hM.maxEigenvalue ∈ spectrum ℝ M := by
  obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  exact mem_spectrum_real_of_mulVec_eq_smul (fun h0 ↦ by simp [h0] at hv1) heig

private lemma minEigenvalue_mem_spectrum [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue ∈ spectrum ℝ M := by
  obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_minEigenvalue
  exact mem_spectrum_real_of_mulVec_eq_smul (fun h0 ↦ by simp [h0] at hv1) heig

/-- For a real symmetric matrix `M`, `0 < hM.maxEigenvalue` if and only if `M` has a strictly
positive real eigenvalue in `spectrum ℝ M`. -/
theorem maxEigenvalue_pos_iff_exists_pos {M : Matrix n n ℝ} (hM : M.IsSymm) :
    0 < hM.maxEigenvalue ↔ ∃ lam ∈ spectrum ℝ M, 0 < lam := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · have hn : Nonempty n := nonempty_of_maxEigenvalue_pos hM hpos
    exact ⟨hM.maxEigenvalue, maxEigenvalue_mem_spectrum hM, hpos⟩
  · rintro ⟨lam, hmem, hlam⟩
    have hMH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
    rw [hMH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, rfl⟩ := hmem
    have hv : (⇑(hMH.eigenvectorBasis i) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hMH.eigenvectorBasis.orthonormal.ne_zero i)
    have hIcc := hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv (hMH.mulVec_eigenvectorBasis i)
    exact lt_of_lt_of_le hlam hIcc.2

/-- For a real symmetric matrix `M`, `hM.minEigenvalue < 0` if and only if `M` has a strictly
negative real eigenvalue in `spectrum ℝ M`. -/
theorem minEigenvalue_neg_iff_exists_neg {M : Matrix n n ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue < 0 ↔ ∃ lam ∈ spectrum ℝ M, lam < 0 := by
  refine ⟨fun hneg ↦ ?_, ?_⟩
  · have hn : Nonempty n := nonempty_of_minEigenvalue_neg hM hneg
    exact ⟨hM.minEigenvalue, minEigenvalue_mem_spectrum hM, hneg⟩
  · rintro ⟨lam, hmem, hlam⟩
    have hMH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
    rw [hMH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, rfl⟩ := hmem
    have hv : (⇑(hMH.eigenvectorBasis i) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hMH.eigenvectorBasis.orthonormal.ne_zero i)
    have hIcc := hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv (hMH.mulVec_eigenvectorBasis i)
    exact lt_of_le_of_lt hIcc.1 hlam

private lemma spectrum_real_pos_finite (M : Matrix n n ℝ) :
    {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam}.Finite :=
  M.finite_real_spectrum.subset fun _ h ↦ h.1

/-- When a real symmetric matrix `M` satisfies `0 < hM.maxEigenvalue`, `leastPosEigenvalue M` is
the least element of `{lam ∈ spectrum ℝ M | 0 < lam}`. -/
theorem isLeast_leastPosEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) :
    IsLeast {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam} (leastPosEigenvalue M) := by
  have hne : {lam : ℝ | lam ∈ spectrum ℝ M ∧ 0 < lam}.Nonempty :=
    (maxEigenvalue_pos_iff_exists_pos hM).mp hpos
  have hfin := spectrum_real_pos_finite M
  rw [leastPosEigenvalue_def]
  exact ⟨hne.csInf_mem hfin, fun _ hx ↦ csInf_le hfin.bddBelow hx⟩

/-- When a real symmetric matrix `M` satisfies `0 < hM.maxEigenvalue`, `leastPosEigenvalue M` is
strictly positive. -/
theorem leastPosEigenvalue_pos {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) : 0 < leastPosEigenvalue M :=
  (isLeast_leastPosEigenvalue hM hpos).1.2

/-- When a real symmetric matrix `M` satisfies `0 < hM.maxEigenvalue`, `leastPosEigenvalue M` lies
in `spectrum ℝ M`. -/
theorem leastPosEigenvalue_mem_spectrum {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) : leastPosEigenvalue M ∈ spectrum ℝ M :=
  (isLeast_leastPosEigenvalue hM hpos).1.1

/-- Reciprocal formula for the least positive eigenvalue: when `M` is real symmetric with
`0 < hM.maxEigenvalue`, `leastPosEigenvalue M = ((isSymm_pinv hM).maxEigenvalue)⁻¹`. -/
theorem leastPosEigenvalue_eq_inv_maxEigenvalue_pinv {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) :
    leastPosEigenvalue M = ((isSymm_pinv hM).maxEigenvalue)⁻¹ := by
  have hlam_pos := leastPosEigenvalue_pos hM hpos
  have hlam_inv_mem : (leastPosEigenvalue M)⁻¹ ∈ spectrum ℝ M.pinv :=
    (mem_spectrum_real_pinv_iff_of_isSymm hM hlam_pos.ne').mpr
      (leastPosEigenvalue_mem_spectrum hM hpos)
  have hpinv_pos : 0 < (isSymm_pinv hM).maxEigenvalue :=
    (maxEigenvalue_pos_iff_exists_pos (isSymm_pinv hM)).mpr
      ⟨_, hlam_inv_mem, inv_pos.mpr hlam_pos⟩
  have hn : Nonempty n := nonempty_of_maxEigenvalue_pos hM hpos
  have hle1 : (leastPosEigenvalue M)⁻¹ ≤ (isSymm_pinv hM).maxEigenvalue := by
    have hPH : M.pinv.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_pinv hM)
    rw [hPH.spectrum_real_eq_range_eigenvalues] at hlam_inv_mem
    obtain ⟨i, hi⟩ := hlam_inv_mem
    have hv : (⇑(hPH.eigenvectorBasis i) : n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hPH.eigenvectorBasis.orthonormal.ne_zero i)
    have hIcc := (isSymm_pinv hM).eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (hi ▸ hPH.mulVec_eigenvectorBasis i)
    exact hIcc.2
  have hpinv_inv_mem : ((isSymm_pinv hM).maxEigenvalue)⁻¹ ∈ spectrum ℝ M := by
    have hmem_p : (isSymm_pinv hM).maxEigenvalue ∈ spectrum ℝ M.pinv :=
      maxEigenvalue_mem_spectrum (isSymm_pinv hM)
    rw [← inv_inv (isSymm_pinv hM).maxEigenvalue] at hmem_p
    exact (mem_spectrum_real_pinv_iff_of_isSymm hM (inv_ne_zero hpinv_pos.ne')).mp hmem_p
  have hle2 : leastPosEigenvalue M ≤ ((isSymm_pinv hM).maxEigenvalue)⁻¹ :=
    (isLeast_leastPosEigenvalue hM hpos).2 ⟨hpinv_inv_mem, inv_pos.mpr hpinv_pos⟩
  exact le_antisymm hle2 ((inv_le_comm₀ hlam_pos hpinv_pos).mp hle1)

/-- Sign-negation identity linking the largest negative eigenvalue of `M` and the least positive
eigenvalue of `-M`: `largestNegEigenvalue M = -leastPosEigenvalue (-M)`. -/
theorem largestNegEigenvalue_eq_neg_leastPosEigenvalue_neg (M : Matrix n n ℝ) :
    largestNegEigenvalue M = -leastPosEigenvalue (-M) := by
  rw [largestNegEigenvalue_def, leastPosEigenvalue_def]
  have hset : {lam : ℝ | lam ∈ spectrum ℝ (-M) ∧ 0 < lam} =
      -{lam : ℝ | lam ∈ spectrum ℝ M ∧ lam < 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_neg]
    constructor
    · rintro ⟨hx, hxpos⟩
      exact ⟨(mem_spectrum_real_neg_iff M x).mp hx, neg_lt_zero.mpr hxpos⟩
    · rintro ⟨hx, hxneg⟩
      exact ⟨(mem_spectrum_real_neg_iff M x).mpr hx, neg_lt_zero.mp hxneg⟩
  rw [hset, Real.sInf_neg, neg_neg]

/-- When a real symmetric matrix `M` satisfies `hM.minEigenvalue < 0`, `largestNegEigenvalue M`
is the greatest element of `{lam ∈ spectrum ℝ M | lam < 0}`. -/
theorem isGreatest_largestNegEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) :
    IsGreatest {lam : ℝ | lam ∈ spectrum ℝ M ∧ lam < 0} (largestNegEigenvalue M) := by
  have hposN : 0 < hM.neg.maxEigenvalue := by
    rw [maxEigenvalue_neg_eq hM]
    exact neg_pos.mpr hneg
  have hL := isLeast_leastPosEigenvalue hM.neg hposN
  rw [largestNegEigenvalue_eq_neg_leastPosEigenvalue_neg]
  refine ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · have hmem := hL.1.1
    rw [mem_spectrum_real_neg_iff] at hmem
    simpa only [neg_neg] using hmem
  · exact neg_lt_zero.mpr hL.1.2
  · have hxN : -x ∈ {lam : ℝ | lam ∈ spectrum ℝ (-M) ∧ 0 < lam} :=
      ⟨(mem_spectrum_real_neg_iff M (-x)).mpr (by simpa only [neg_neg] using hx.1),
        neg_pos.mpr hx.2⟩
    exact le_neg.mp (hL.2 hxN)

/-- When a real symmetric matrix `M` satisfies `hM.minEigenvalue < 0`, `largestNegEigenvalue M`
is strictly negative. -/
theorem largestNegEigenvalue_neg {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) : largestNegEigenvalue M < 0 :=
  (isGreatest_largestNegEigenvalue hM hneg).1.2

/-- When a real symmetric matrix `M` satisfies `hM.minEigenvalue < 0`, `largestNegEigenvalue M`
lies in `spectrum ℝ M`. -/
theorem largestNegEigenvalue_mem_spectrum {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) : largestNegEigenvalue M ∈ spectrum ℝ M :=
  (isGreatest_largestNegEigenvalue hM hneg).1.1

/-- Reciprocal formula for the largest negative eigenvalue: when `M` is real symmetric with
`hM.minEigenvalue < 0`, `largestNegEigenvalue M = ((isSymm_pinv hM).minEigenvalue)⁻¹`. -/
theorem largestNegEigenvalue_eq_inv_minEigenvalue_pinv {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) :
    largestNegEigenvalue M = ((isSymm_pinv hM).minEigenvalue)⁻¹ := by
  have hposN : 0 < hM.neg.maxEigenvalue := by
    rw [maxEigenvalue_neg_eq hM]; exact neg_pos.mpr hneg
  rw [largestNegEigenvalue_eq_neg_leastPosEigenvalue_neg,
    leastPosEigenvalue_eq_inv_maxEigenvalue_pinv hM.neg hposN,
    minEigenvalue_pinv_eq_neg hM, inv_neg]

end SpectralExtrema

section PinvSignBounds

variable {n : Type*} [Fintype n]

/-- When a real symmetric matrix `M` satisfies `0 < hM.maxEigenvalue`, `M.pinv` has strictly
positive maximal eigenvalue `0 < (isSymm_pinv hM).maxEigenvalue`. -/
theorem maxEigenvalue_pinv_pos {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) : 0 < (isSymm_pinv hM).maxEigenvalue := by
  classical
  have hlam := leastPosEigenvalue_pos hM hpos
  have hmem :=
    (mem_spectrum_real_pinv_iff_of_isSymm hM hlam.ne').mpr
      (leastPosEigenvalue_mem_spectrum hM hpos)
  exact (maxEigenvalue_pos_iff_exists_pos (isSymm_pinv hM)).mpr ⟨_, hmem, inv_pos.mpr hlam⟩

/-- When a real symmetric matrix `M` satisfies `hM.minEigenvalue < 0`, `M.pinv` has strictly
negative minimal eigenvalue `(isSymm_pinv hM).minEigenvalue < 0`. -/
theorem minEigenvalue_pinv_neg {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) : (isSymm_pinv hM).minEigenvalue < 0 := by
  have hposN : 0 < hM.neg.maxEigenvalue := by
    rw [maxEigenvalue_neg_eq hM]; exact neg_pos.mpr hneg
  rw [minEigenvalue_pinv_eq_neg hM, neg_lt_zero]
  exact maxEigenvalue_pinv_pos hM.neg hposN

/-- Combined reciprocal characterization for real symmetric matrices having both positive and
negative eigenvalues: `λ₊(M) = (λ_max(M.pinv))⁻¹` and `λ₋(M) = (λ_min(M.pinv))⁻¹`, with
`0 < λ_max(M.pinv)` and `λ_min(M.pinv) = -λ_max((-M).pinv) < 0`. -/
theorem leastPosEigenvalue_and_largestNegEigenvalue_eq_inv_pinv [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (hspec : hM.minEigenvalue < 0 ∧ 0 < hM.maxEigenvalue) :
    leastPosEigenvalue M = ((isSymm_pinv hM).maxEigenvalue)⁻¹ ∧
      largestNegEigenvalue M = ((isSymm_pinv hM).minEigenvalue)⁻¹ ∧
      0 < (isSymm_pinv hM).maxEigenvalue ∧
      (isSymm_pinv hM).minEigenvalue < 0 ∧
      (isSymm_pinv hM).minEigenvalue = -(isSymm_pinv hM.neg).maxEigenvalue :=
  ⟨leastPosEigenvalue_eq_inv_maxEigenvalue_pinv hM hspec.2,
    largestNegEigenvalue_eq_inv_minEigenvalue_pinv hM hspec.1,
    maxEigenvalue_pinv_pos hM hspec.2,
    minEigenvalue_pinv_neg hM hspec.1,
    minEigenvalue_pinv_eq_neg hM⟩

end PinvSignBounds

/-! ### 2. Loewner Order Extremal Characterizations -/

section LoewnerExtrema

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma le_smul_one_iff_forall_dotProduct {A : Matrix n n ℝ} (hA : A.IsSymm)
    {t : ℝ} :
    A ≤ t • (1 : Matrix n n ℝ) ↔ ∀ c : n → ℝ, dotProduct c (A *ᵥ c) ≤ t * dotProduct c c := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hsym : (t • (1 : Matrix n n ℝ) - A).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_one.smul t).sub hA)
  simp only [hsym, true_and, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]

private lemma smul_one_le_iff_forall_dotProduct {A : Matrix n n ℝ} (hA : A.IsSymm)
    {s : ℝ} :
    s • (1 : Matrix n n ℝ) ≤ A ↔ ∀ c : n → ℝ, s * dotProduct c c ≤ dotProduct c (A *ᵥ c) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hsym : (A - s • (1 : Matrix n n ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (hA.sub (isSymm_one.smul s))
  simp only [hsym, true_and, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]

section NonemptyLoewner

variable [Nonempty n]

/-- Loewner upper-bound characterization of the largest eigenvalue: for a real symmetric matrix `A`
on a nonempty finite index type, `A ≤ t • 1 ↔ hA.maxEigenvalue ≤ t`. -/
theorem le_smul_one_iff_maxEigenvalue_le {A : Matrix n n ℝ} (hA : A.IsSymm) {t : ℝ} :
    A ≤ t • (1 : Matrix n n ℝ) ↔ hA.maxEigenvalue ≤ t := by
  rw [le_smul_one_iff_forall_dotProduct hA]
  refine ⟨fun h ↦ hA.maxEigenvalue_le_of_forall_le_dotProduct h, fun ht c ↦ ?_⟩
  have hpos : 0 ≤ dotProduct c c := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg c
  exact (hA.dotProduct_mulVec_le_maxEigenvalue_mul c).trans (mul_le_mul_of_nonneg_right ht hpos)

/-- Loewner lower-bound characterization of the smallest eigenvalue: for a real symmetric matrix `A`
on a nonempty finite index type, `s • 1 ≤ A ↔ s ≤ hA.minEigenvalue`. -/
theorem smul_one_le_iff_le_minEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) {s : ℝ} :
    s • (1 : Matrix n n ℝ) ≤ A ↔ s ≤ hA.minEigenvalue := by
  rw [smul_one_le_iff_forall_dotProduct hA]
  refine ⟨fun h ↦ hA.le_minEigenvalue_of_forall_dotProduct_le h, fun hs c ↦ ?_⟩
  have hpos : 0 ≤ dotProduct c c := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg c
  exact (mul_le_mul_of_nonneg_right hs hpos).trans (hA.minEigenvalue_mul_dotProduct_le c)

/-- Variational Loewner-order characterization of `λ_max(A)` as the least scalar `t` with
`A ≤ t • 1`. -/
theorem isLeast_le_smul_one_maxEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsLeast {t : ℝ | A ≤ t • (1 : Matrix n n ℝ)} hA.maxEigenvalue :=
  ⟨(le_smul_one_iff_maxEigenvalue_le hA).mpr le_rfl,
    fun _ ht ↦ (le_smul_one_iff_maxEigenvalue_le hA).mp ht⟩

/-- Infimum Loewner-order formula `sInf {t : ℝ | A ≤ t • 1} = hA.maxEigenvalue`. -/
theorem sInf_le_smul_one_eq_maxEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) :
    sInf {t : ℝ | A ≤ t • (1 : Matrix n n ℝ)} = hA.maxEigenvalue :=
  (isLeast_le_smul_one_maxEigenvalue hA).csInf_eq

/-- Variational Loewner-order characterization of `λ_min(A)` as the greatest scalar `s` with
`s • 1 ≤ A`. -/
theorem isGreatest_smul_one_le_minEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsGreatest {s : ℝ | s • (1 : Matrix n n ℝ) ≤ A} hA.minEigenvalue :=
  ⟨(smul_one_le_iff_le_minEigenvalue hA).mpr le_rfl,
    fun _ hs ↦ (smul_one_le_iff_le_minEigenvalue hA).mp hs⟩

/-- Supremum Loewner-order formula `sSup {s : ℝ | s • 1 ≤ A} = hA.minEigenvalue`. -/
theorem sSup_smul_one_le_eq_minEigenvalue {A : Matrix n n ℝ} (hA : A.IsSymm) :
    sSup {s : ℝ | s • (1 : Matrix n n ℝ) ≤ A} = hA.minEigenvalue :=
  (isGreatest_smul_one_le_minEigenvalue hA).csSup_eq

end NonemptyLoewner

/-- Loewner-order characterization of the positive maximal eigenvalue of `M.pinv` when
`0 < hM.maxEigenvalue`. -/
theorem loewner_pinv_maxEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) :
    0 < (isSymm_pinv hM).maxEigenvalue ∧
      IsLeast {t : ℝ | M.pinv ≤ t • (1 : Matrix n n ℝ)} (isSymm_pinv hM).maxEigenvalue ∧
      sInf {t : ℝ | M.pinv ≤ t • (1 : Matrix n n ℝ)} = (isSymm_pinv hM).maxEigenvalue := by
  have : Nonempty n := nonempty_of_maxEigenvalue_pos hM hpos
  exact ⟨maxEigenvalue_pinv_pos hM hpos,
    isLeast_le_smul_one_maxEigenvalue (isSymm_pinv hM),
    sInf_le_smul_one_eq_maxEigenvalue (isSymm_pinv hM)⟩

/-- Loewner-order characterization of the negative minimal eigenvalue of `M.pinv` when
`hM.minEigenvalue < 0`. -/
theorem loewner_pinv_minEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) :
    (isSymm_pinv hM).minEigenvalue < 0 ∧
      IsGreatest {s : ℝ | s • (1 : Matrix n n ℝ) ≤ M.pinv} (isSymm_pinv hM).minEigenvalue ∧
      sSup {s : ℝ | s • (1 : Matrix n n ℝ) ≤ M.pinv} = (isSymm_pinv hM).minEigenvalue := by
  have : Nonempty n := nonempty_of_minEigenvalue_neg hM hneg
  exact ⟨minEigenvalue_pinv_neg hM hneg,
    isGreatest_smul_one_le_minEigenvalue (isSymm_pinv hM),
    sSup_smul_one_le_eq_minEigenvalue (isSymm_pinv hM)⟩

private lemma smul_pinv_le_one_iff_le_leastPosEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) {μ : ℝ} (hμ : 0 < μ) :
    μ • M.pinv ≤ (1 : Matrix n n ℝ) ↔ μ ≤ leastPosEigenvalue M := by
  have : Nonempty n := nonempty_of_maxEigenvalue_pos hM hpos
  have hpinv_pos := maxEigenvalue_pinv_pos hM hpos
  have hscale : μ • M.pinv ≤ (1 : Matrix n n ℝ) ↔ M.pinv ≤ μ⁻¹ • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff, Matrix.le_iff]
    have h1 : (1 : Matrix n n ℝ) - μ • M.pinv = μ • (μ⁻¹ • (1 : Matrix n n ℝ) - M.pinv) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ h.smul hμ.le⟩
    have h2 := h.smul (inv_pos.mpr hμ).le
    rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h2
  rw [hscale, le_smul_one_iff_maxEigenvalue_le (isSymm_pinv hM),
    leastPosEigenvalue_eq_inv_maxEigenvalue_pinv hM hpos, le_inv_comm₀ hpinv_pos hμ]

/-- For a real symmetric matrix `M` with `0 < hM.maxEigenvalue`, `leastPosEigenvalue M` is the
greatest real scalar `μ` satisfying `μ • M.pinv ≤ 1`. -/
theorem isGreatest_smul_pinv_le_one_leastPosEigenvalue {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) :
    IsGreatest {μ : ℝ | μ • M.pinv ≤ (1 : Matrix n n ℝ)} (leastPosEigenvalue M) := by
  have hlam_pos := leastPosEigenvalue_pos hM hpos
  refine ⟨(smul_pinv_le_one_iff_le_leastPosEigenvalue hM hpos hlam_pos).mpr le_rfl, fun μ hμ ↦ ?_⟩
  rcases le_or_gt μ 0 with hle | hgt
  · exact hle.trans hlam_pos.le
  · exact (smul_pinv_le_one_iff_le_leastPosEigenvalue hM hpos hgt).mp hμ

/-- For a real symmetric matrix `M` with `0 < hM.maxEigenvalue`, `leastPosEigenvalue M` is the
greatest nonnegative scalar `μ ≥ 0` satisfying `μ • M.pinv ≤ 1`. -/
theorem isGreatest_nonneg_smul_pinv_le_one_leastPosEigenvalue {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hpos : 0 < hM.maxEigenvalue) :
    IsGreatest {μ : ℝ | 0 ≤ μ ∧ μ • M.pinv ≤ (1 : Matrix n n ℝ)} (leastPosEigenvalue M) :=
  have hG := isGreatest_smul_pinv_le_one_leastPosEigenvalue hM hpos
  ⟨⟨(leastPosEigenvalue_pos hM hpos).le, hG.1⟩, fun _ hμ ↦ hG.2 hμ.2⟩

/-- Supremum formula `leastPosEigenvalue M = sSup {μ : ℝ | μ • M.pinv ≤ 1}`. -/
theorem leastPosEigenvalue_eq_sSup_smul_pinv_le_one {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hpos : 0 < hM.maxEigenvalue) :
    leastPosEigenvalue M = sSup {μ : ℝ | μ • M.pinv ≤ (1 : Matrix n n ℝ)} :=
  (isGreatest_smul_pinv_le_one_leastPosEigenvalue hM hpos).csSup_eq.symm

/-- Supremum formula `leastPosEigenvalue M = sSup {μ : ℝ | 0 ≤ μ ∧ μ • M.pinv ≤ 1}`. -/
theorem leastPosEigenvalue_eq_sSup_nonneg_smul_pinv_le_one {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hpos : 0 < hM.maxEigenvalue) :
    leastPosEigenvalue M = sSup {μ : ℝ | 0 ≤ μ ∧ μ • M.pinv ≤ (1 : Matrix n n ℝ)} :=
  (isGreatest_nonneg_smul_pinv_le_one_leastPosEigenvalue hM hpos).csSup_eq.symm

/-- For a real symmetric matrix `M` with `hM.minEigenvalue < 0`, `-largestNegEigenvalue M` is the
greatest real scalar `η` satisfying `-(η • M.pinv) ≤ 1`. -/
theorem isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hneg : hM.minEigenvalue < 0) :
    IsGreatest {η : ℝ | -(η • M.pinv) ≤ (1 : Matrix n n ℝ)} (-largestNegEigenvalue M) := by
  have hposN : 0 < hM.neg.maxEigenvalue := by
    rw [maxEigenvalue_neg_eq hM]; exact neg_pos.mpr hneg
  have hG := isGreatest_smul_pinv_le_one_leastPosEigenvalue hM.neg hposN
  have hset : {η : ℝ | -(η • M.pinv) ≤ (1 : Matrix n n ℝ)} =
      {η : ℝ | η • (-M).pinv ≤ (1 : Matrix n n ℝ)} := by
    ext η
    simp only [Set.mem_ofPred_eq, pinv_neg, smul_neg]
  rw [hset, largestNegEigenvalue_eq_neg_leastPosEigenvalue_neg, neg_neg]
  exact hG

/-- For a real symmetric matrix `M` with `hM.minEigenvalue < 0`, `-largestNegEigenvalue M` is the
greatest nonnegative scalar `η ≥ 0` satisfying `-(η • M.pinv) ≤ 1`. -/
theorem isGreatest_nonneg_neg_smul_pinv_le_one_largestNegEigenvalue {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hneg : hM.minEigenvalue < 0) :
    IsGreatest {η : ℝ | 0 ≤ η ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ)}
      (-largestNegEigenvalue M) :=
  have hG := isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue hM hneg
  ⟨⟨(neg_pos.mpr (largestNegEigenvalue_neg hM hneg)).le, hG.1⟩, fun _ hη ↦ hG.2 hη.2⟩

/-- Negated supremum formula `largestNegEigenvalue M = -sSup {η : ℝ | -(η • M.pinv) ≤ 1}`. -/
theorem largestNegEigenvalue_eq_neg_sSup_neg_smul_pinv_le_one {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hneg : hM.minEigenvalue < 0) :
    largestNegEigenvalue M = -sSup {η : ℝ | -(η • M.pinv) ≤ (1 : Matrix n n ℝ)} := by
  rw [(isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue hM hneg).csSup_eq, neg_neg]

/-- Negated supremum formula
`largestNegEigenvalue M = -sSup {η : ℝ | 0 ≤ η ∧ -(η • M.pinv) ≤ 1}`. -/
theorem largestNegEigenvalue_eq_neg_sSup_nonneg_neg_smul_pinv_le_one {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hneg : hM.minEigenvalue < 0) :
    largestNegEigenvalue M = -sSup {η : ℝ | 0 ≤ η ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ)} := by
  rw [(isGreatest_nonneg_neg_smul_pinv_le_one_largestNegEigenvalue hM hneg).csSup_eq, neg_neg]

end LoewnerExtrema

/-! ### 3. HOMO–LUMO Spectral Gap and Index -/

section HomoLumo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **HOMO–LUMO spectral gap** `leastPosEigenvalue M - largestNegEigenvalue M` of a real
square matrix `M`. -/
noncomputable def homoLumoGap (M : Matrix n n ℝ) : ℝ :=
  leastPosEigenvalue M - largestNegEigenvalue M

/-- Definitional unfolding of `homoLumoGap`. -/
theorem homoLumoGap_def (M : Matrix n n ℝ) :
    homoLumoGap M = leastPosEigenvalue M - largestNegEigenvalue M := by
  rw [homoLumoGap]

/-- The **HOMO–LUMO spectral index** `max |leastPosEigenvalue M| |largestNegEigenvalue M|` of a
real square matrix `M`. -/
noncomputable def homoLumoIndex (M : Matrix n n ℝ) : ℝ :=
  max |leastPosEigenvalue M| |largestNegEigenvalue M|

/-- Definitional unfolding of `homoLumoIndex`. -/
theorem homoLumoIndex_def (M : Matrix n n ℝ) :
    homoLumoIndex M = max |leastPosEigenvalue M| |largestNegEigenvalue M| := by
  rw [homoLumoIndex]

/-- Nonlinear semidefinite programming attainment for `homoLumoGap`: when `M` is real
symmetric with `hM.minEigenvalue < 0` and `0 < hM.maxEigenvalue`, `homoLumoGap M` is the greatest
value of `μ + η` subject to `0 ≤ μ`, `0 ≤ η`, `μ • M.pinv ≤ 1`, and `-(η • M.pinv) ≤ 1`. -/
theorem isGreatest_homoLumoGap {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) (hpos : 0 < hM.maxEigenvalue) :
    IsGreatest {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
      μ • M.pinv ≤ (1 : Matrix n n ℝ) ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ) ∧ v = μ + η}
      (homoLumoGap M) := by
  have hμ := isGreatest_nonneg_smul_pinv_le_one_leastPosEigenvalue hM hpos
  have hη := isGreatest_nonneg_neg_smul_pinv_le_one_largestNegEigenvalue hM hneg
  refine ⟨⟨leastPosEigenvalue M, -largestNegEigenvalue M, hμ.1.1, hη.1.1, hμ.1.2, hη.1.2, ?_⟩,
    ?_⟩
  · rw [homoLumoGap_def, sub_eq_add_neg]
  · rintro v ⟨μ, η, hμ0, hη0, hμle, hηle, rfl⟩
    have h1 : μ ≤ leastPosEigenvalue M := hμ.2 ⟨hμ0, hμle⟩
    have h2 : η ≤ -largestNegEigenvalue M := hη.2 ⟨hη0, hηle⟩
    rw [homoLumoGap_def, sub_eq_add_neg]
    exact add_le_add h1 h2

/-- Supremum formulation of `homoLumoGap` as a nonlinear semidefinite program. -/
theorem homoLumoGap_eq_sSup {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) (hpos : 0 < hM.maxEigenvalue) :
    homoLumoGap M =
      sSup {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
        μ • M.pinv ≤ (1 : Matrix n n ℝ) ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ) ∧ v = μ + η} :=
  (isGreatest_homoLumoGap hM hneg hpos).csSup_eq.symm

/-- Nonlinear semidefinite programming attainment for `homoLumoIndex`: when `M` is real
symmetric with `hM.minEigenvalue < 0` and `0 < hM.maxEigenvalue`, `homoLumoIndex M` is the greatest
value of `max μ η` subject to `0 ≤ μ`, `0 ≤ η`, `μ • M.pinv ≤ 1`, and `-(η • M.pinv) ≤ 1`. -/
theorem isGreatest_homoLumoIndex {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) (hpos : 0 < hM.maxEigenvalue) :
    IsGreatest {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
      μ • M.pinv ≤ (1 : Matrix n n ℝ) ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ) ∧ v = max μ η}
      (homoLumoIndex M) := by
  have hμ := isGreatest_nonneg_smul_pinv_le_one_leastPosEigenvalue hM hpos
  have hη := isGreatest_nonneg_neg_smul_pinv_le_one_largestNegEigenvalue hM hneg
  have habs_pos : |leastPosEigenvalue M| = leastPosEigenvalue M :=
    abs_of_pos (leastPosEigenvalue_pos hM hpos)
  have habs_neg : |largestNegEigenvalue M| = -largestNegEigenvalue M :=
    abs_of_neg (largestNegEigenvalue_neg hM hneg)
  refine ⟨⟨leastPosEigenvalue M, -largestNegEigenvalue M, hμ.1.1, hη.1.1, hμ.1.2, hη.1.2, ?_⟩,
    ?_⟩
  · rw [homoLumoIndex_def, habs_pos, habs_neg]
  · rintro v ⟨μ, η, hμ0, hη0, hμle, hηle, rfl⟩
    have h1 : μ ≤ leastPosEigenvalue M := hμ.2 ⟨hμ0, hμle⟩
    have h2 : η ≤ -largestNegEigenvalue M := hη.2 ⟨hη0, hηle⟩
    rw [homoLumoIndex_def, habs_pos, habs_neg]
    exact max_le_max h1 h2

/-- Supremum formulation of `homoLumoIndex` as a nonlinear semidefinite program. -/
theorem homoLumoIndex_eq_sSup {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hneg : hM.minEigenvalue < 0) (hpos : 0 < hM.maxEigenvalue) :
    homoLumoIndex M =
      sSup {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
        μ • M.pinv ≤ (1 : Matrix n n ℝ) ∧ -(η • M.pinv) ≤ (1 : Matrix n n ℝ) ∧ v = max μ η} :=
  (isGreatest_homoLumoIndex hM hneg hpos).csSup_eq.symm

end HomoLumo

/-! ### 4. Block LMI Characterizations -/

private lemma fromBlocks_sub_fromBlocks {m n : Type*} (A₁ A₂ : Matrix m m ℝ)
    (B₁ B₂ : Matrix m n ℝ) (C₁ C₂ : Matrix n m ℝ) (D₁ D₂ : Matrix n n ℝ) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

section BlockLMI

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Unitriangular shear `blockUpperShear U` is always invertible with determinant `1` and inverse
`blockUpperShear (-U)`. -/
theorem isUnit_and_inv_blockUpperShear (U : Matrix m n ℝ) :
    IsUnit (blockUpperShear U) ∧ (blockUpperShear U).det = 1 ∧
      (blockUpperShear U)⁻¹ = blockUpperShear (-U) := by
  refine ⟨(blockUpperShearUnit U).isUnit, det_blockUpperShear U, inv_eq_left_inv ?_⟩
  rw [← blockUpperShear_add, neg_add_cancel, blockUpperShear_zero]

/-- Congruence factorization of the Banachiewicz–Schur pseudoinverse by
`Q⁻¹ = blockUpperShear (K * B.pinv)`: `Q⁻¹` is a unit of determinant `1` with inverse
`blockUpperShear (-(K * B.pinv))`, and `(Q⁻¹)ᵀ * (fromBlocks A K Kᵀ B).pinv * Q⁻¹` equals
`fromBlocks S_A.pinv 0 0 B.pinv`. -/
theorem blockUpperShear_pinv_fromBlocks_congr
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) :
    IsUnit (blockUpperShear (K * B.pinv)) ∧
      (blockUpperShear (K * B.pinv)).det = 1 ∧
      (blockUpperShear (K * B.pinv))⁻¹ = blockUpperShear (-(K * B.pinv)) ∧
      (blockUpperShear (K * B.pinv))ᵀ * (fromBlocks A K Kᵀ B).pinv *
          blockUpperShear (K * B.pinv) =
        fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv 0 0 B.pinv := by
  obtain ⟨hu, hdet, hinv⟩ := isUnit_and_inv_blockUpperShear (K * B.pinv)
  refine ⟨hu, hdet, hinv, ?_⟩
  have hQinv : blockUpperShear (-(K * B.pinv)) * blockUpperShear (K * B.pinv) = 1 := by
    rw [← blockUpperShear_add, neg_add_cancel, blockUpperShear_zero]
  have hQT : (blockUpperShear (K * B.pinv))ᵀ * (blockUpperShear (-(K * B.pinv)))ᵀ = 1 := by
    rw [← transpose_mul, hQinv, transpose_one]
  rw [pinv_fromBlocks_of_isBlockCompatible_factored hA hB hcomp]
  calc (blockUpperShear (K * B.pinv))ᵀ *
        ((blockUpperShear (-(K * B.pinv)))ᵀ *
          fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv 0 0 B.pinv *
          blockUpperShear (-(K * B.pinv))) *
        blockUpperShear (K * B.pinv)
      = ((blockUpperShear (K * B.pinv))ᵀ * (blockUpperShear (-(K * B.pinv)))ᵀ) *
          fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv 0 0 B.pinv *
          (blockUpperShear (-(K * B.pinv)) * blockUpperShear (K * B.pinv)) := by
        simp only [Matrix.mul_assoc]
    _ = fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv 0 0 B.pinv := by
        rw [hQT, hQinv, Matrix.one_mul, Matrix.mul_one]

private lemma transpose_blockUpperShear_mul_self {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hB : B.IsSymm) :
    (blockUpperShear (K * B.pinv))ᵀ * blockUpperShear (K * B.pinv) =
      fromBlocks (1 : Matrix m m ℝ) (K * B.pinv) (B.pinv * Kᵀ)
        ((1 : Matrix n n ℝ) + B.pinv * Kᵀ * K * B.pinv) := by
  rw [transpose_blockUpperShear, transpose_mul, (isSymm_pinv hB).eq, blockLowerShear_def,
    blockUpperShear_def, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  congr 1
  rw [add_comm]

/-- Intermediate congruence equivalence: for symmetric `A`, `B`, `(A, B)`-compatible `K`, and any
`μ : ℝ`, `μ • (fromBlocks A K Kᵀ B).pinv ≤ 1` if and only if
`μ • fromBlocks S_A.pinv 0 0 B.pinv ≤ (Q⁻¹)ᵀ * Q⁻¹` where `Q⁻¹ = blockUpperShear (K * B.pinv)`. -/
theorem smul_pinv_fromBlocks_le_one_iff_congr
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) (μ : ℝ) :
    μ • (fromBlocks A K Kᵀ B).pinv ≤ (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) ↔
      μ • fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv (0 : Matrix m n ℝ) 0 B.pinv ≤
        (blockUpperShear (K * B.pinv))ᵀ * blockUpperShear (K * B.pinv) := by
  obtain ⟨hu, _, _, hcongr⟩ := blockUpperShear_pinv_fromBlocks_congr hA hB hcomp
  set Qinv := blockUpperShear (K * B.pinv)
  have hstar : star Qinv = Qinvᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hid :
      Qinvᵀ * ((1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) - μ • (fromBlocks A K Kᵀ B).pinv) * Qinv =
        Qinvᵀ * Qinv -
          μ • fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv (0 : Matrix m n ℝ) 0 B.pinv := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hcongr]
  rw [Matrix.le_iff, Matrix.le_iff, ← hid, ← hstar]
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu).symm

/-- **Block LMI characterization (`μ`)**: for symmetric `A`, `B`, `(A, B)`-compatible `K`, and any
real scalar `μ : ℝ` (including negative `μ`), `μ • (fromBlocks A K Kᵀ B).pinv ≤ 1` holds if and
only if the block matrix `fromBlocks (1 - μ • S_A.pinv) (K * B.pinv) (B.pinv * Kᵀ)
(1 - μ • B.pinv + B.pinv * Kᵀ * K * B.pinv)` is positive semidefinite. -/
theorem smul_pinv_fromBlocks_le_one_iff_posSemidef
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) (μ : ℝ) :
    μ • (fromBlocks A K Kᵀ B).pinv ≤ (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) ↔
      (fromBlocks
          ((1 : Matrix m m ℝ) - μ • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
          (K * B.pinv) (B.pinv * Kᵀ)
          ((1 : Matrix n n ℝ) - μ • B.pinv + B.pinv * Kᵀ * K * B.pinv)).PosSemidef := by
  rw [smul_pinv_fromBlocks_le_one_iff_congr hA hB hcomp μ, Matrix.le_iff,
    transpose_blockUpperShear_mul_self hB, fromBlocks_smul, fromBlocks_sub_fromBlocks]
  simp only [smul_zero, sub_zero, add_sub_right_comm]

/-- **Block LMI characterization (`η`)**: for symmetric `A`, `B`, `(A, B)`-compatible `K`, and any
real scalar `η : ℝ` (including negative `η`), `-(η • (fromBlocks A K Kᵀ B).pinv) ≤ 1` holds if and
only if the block matrix `fromBlocks (1 + η • S_A.pinv) (K * B.pinv) (B.pinv * Kᵀ)
(1 + η • B.pinv + B.pinv * Kᵀ * K * B.pinv)` is positive semidefinite. -/
theorem neg_smul_pinv_fromBlocks_le_one_iff_posSemidef
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) (η : ℝ) :
    -(η • (fromBlocks A K Kᵀ B).pinv) ≤ (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) ↔
      (fromBlocks
          ((1 : Matrix m m ℝ) + η • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
          (K * B.pinv) (B.pinv * Kᵀ)
          ((1 : Matrix n n ℝ) + η • B.pinv + B.pinv * Kᵀ * K * B.pinv)).PosSemidef := by
  have h := smul_pinv_fromBlocks_le_one_iff_posSemidef hA hB hcomp (-η)
  simpa only [neg_smul, sub_neg_eq_add] using h

end BlockLMI

/-! ### 5. Joint Non-Vacuity Witness and Compatibility Sharpness Counterexample -/

section Witnesses

private lemma fin_two_antiDiag_sq :
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) *
      (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma fin_two_diag01_pinv (d : Fin 2 → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    (diagonal d).pinv = diagonal d := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hdd : diagonal d * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    rcases hd i with h | h <;> simp [h]
  rw [isMoorePenroseInverse_iff, hdd, hdd]
  exact ⟨rfl, rfl, isHermitian_iff_isSymm.mpr (isSymm_diagonal _),
    isHermitian_iff_isSymm.mpr (isSymm_diagonal _)⟩

/-- **Joint intended-domain non-vacuity witness on `Fin 2 ⊕ Fin 2`**: for the bridged `{0, 1}`
adjacency matrix `M = fromBlocks J K Kᵀ J` with `J = [[0, 1], [1, 0]]` and `K = [[1, 1], [0, 0]]`,
`J` is symmetric, `K` is `(J, J)`-compatible (`K ≠ 0`), and `M` satisfies
`hM.minEigenvalue < 0 < hM.maxEigenvalue` — simultaneously fulfilling every hypothesis of the
reciprocal eigenvalue formulas, Loewner variational formulas, HOMO–LUMO characterizations, and
block LMI equivalences, verified at both feasible (`1 / 4`) and infeasible (`1`, `2`) points. -/
theorem exists_fin_two_fromBlocks_spectralLMI_witness :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ) (hM : (fromBlocks A K Kᵀ B).IsSymm),
      A.IsSymm ∧
      B.IsSymm ∧
      K ≠ 0 ∧
      IsBlockCompatible A B K ∧
      hM.minEigenvalue < 0 ∧
      0 < hM.maxEigenvalue ∧
      leastPosEigenvalue (fromBlocks A K Kᵀ B) = ((isSymm_pinv hM).maxEigenvalue)⁻¹ ∧
      largestNegEigenvalue (fromBlocks A K Kᵀ B) = ((isSymm_pinv hM).minEigenvalue)⁻¹ ∧
      leastPosEigenvalue (fromBlocks A K Kᵀ B) =
        sSup {μ : ℝ | 0 ≤ μ ∧ μ • (fromBlocks A K Kᵀ B).pinv ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)} ∧
      largestNegEigenvalue (fromBlocks A K Kᵀ B) =
        -sSup {η : ℝ | 0 ≤ η ∧ -(η • (fromBlocks A K Kᵀ B).pinv) ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)} ∧
      homoLumoGap (fromBlocks A K Kᵀ B) =
        sSup {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
          μ • (fromBlocks A K Kᵀ B).pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
          -(η • (fromBlocks A K Kᵀ B).pinv) ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
          v = μ + η} ∧
      homoLumoIndex (fromBlocks A K Kᵀ B) =
        sSup {v : ℝ | ∃ μ η : ℝ, 0 ≤ μ ∧ 0 ≤ η ∧
          μ • (fromBlocks A K Kᵀ B).pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
          -(η • (fromBlocks A K Kᵀ B).pinv) ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
          v = max μ η} ∧
      ((1 / 4 : ℝ) • (fromBlocks A K Kᵀ B).pinv ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
        (fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              (1 / 4 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
            (K * B.pinv) (B.pinv * Kᵀ)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 4 : ℝ) • B.pinv +
              B.pinv * Kᵀ * K * B.pinv)).PosSemidef) ∧
      (¬ ((1 : ℝ) • (fromBlocks A K Kᵀ B).pinv ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
        ¬ (fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              (1 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
            (K * B.pinv) (B.pinv * Kᵀ)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • B.pinv +
              B.pinv * Kᵀ * K * B.pinv)).PosSemidef) ∧
      (-((1 / 4 : ℝ) • (fromBlocks A K Kᵀ B).pinv) ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
        (fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (1 / 4 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
            (K * B.pinv) (B.pinv * Kᵀ)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 4 : ℝ) • B.pinv +
              B.pinv * Kᵀ * K * B.pinv)).PosSemidef) ∧
      (¬ (-((2 : ℝ) • (fromBlocks A K Kᵀ B).pinv) ≤
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
        ¬ (fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (2 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
            (K * B.pinv) (B.pinv * Kᵀ)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 : ℝ) • B.pinv +
              B.pinv * Kᵀ * K * B.pinv)).PosSemidef) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks J K Kᵀ J
  have hJ : J.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  have hM : M.IsSymm := hJ.fromBlocks rfl hJ
  have hK_ne : K ≠ 0 := by
    intro h0
    have h00 := congrFun₂ h0 0 0
    simp [K] at h00
  have hJsq : J * J = 1 := fin_two_antiDiag_sq
  have hJunit : IsUnit J := isUnit_iff_exists_inv.mpr ⟨J, hJsq⟩
  have hJpinv : J.pinv = J := by
    rw [IsUnit.pinv_eq_inv hJunit]
    exact inv_eq_left_inv hJsq
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then 2 else 1
  have hSA : genSchurComplement₂₂ J K Kᵀ J.pinv =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -2 else if i ≠ j then 1 else 0 := by
    rw [genSchurComplement₂₂_def, hJpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, K, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hSASinv : genSchurComplement₂₂ J K Kᵀ J.pinv * Sinv = 1 := by
    rw [hSA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSApinv : (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv = Sinv := by
    have hu : IsUnit (genSchurComplement₂₂ J K Kᵀ J.pinv) :=
      isUnit_iff_exists_inv.mpr ⟨Sinv, hSASinv⟩
    rw [IsUnit.pinv_eq_inv hu]
    exact inv_eq_right_inv hSASinv
  have hcomp : IsBlockCompatible J J K := by
    rw [isBlockCompatible_iff]
    refine ⟨?_, ?_⟩
    · rw [hJpinv, hJsq, sub_self, Matrix.mul_zero]
    · rw [hSApinv, hSASinv, sub_self, Matrix.zero_mul]
  have hmax_pos : 0 < hM.maxEigenvalue := by
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 1] 0
    have hv_dot : dotProduct v v = 2 := by
      simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    have hquad : dotProduct v (M *ᵥ v) = 2 := by
      simp [M, v, dotProduct, mulVec, J, Fin.sum_univ_two]; norm_num
    have hle := hM.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [hquad, hv_dot] at hle
    linarith
  have hmin_neg : hM.minEigenvalue < 0 := by
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -1] 0
    have hv_dot : dotProduct v v = 2 := by
      simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    have hquad : dotProduct v (M *ᵥ v) = -2 := by
      simp [M, v, dotProduct, mulVec, J, Fin.sum_univ_two]; norm_num
    have hle := hM.minEigenvalue_mul_dotProduct_le v
    rw [hquad, hv_dot] at hle
    linarith
  have hspec := leastPosEigenvalue_and_largestNegEigenvalue_eq_inv_pinv hM ⟨hmin_neg, hmax_pos⟩
  have hKTKJ_symm : (J.pinv * Kᵀ * K * J.pinv).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_pinv hJ).eq, Matrix.mul_assoc, Matrix.mul_assoc]
  have hRmu14_psd :
      (fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (1 / 4 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
          (K * J.pinv) (J.pinv * Kᵀ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 4 : ℝ) • J.pinv +
            J.pinv * Kᵀ * K * J.pinv)).PosSemidef := by
    let R := fromBlocks
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 / 4 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
      (K * J.pinv) (J.pinv * Kᵀ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 4 : ℝ) • J.pinv + J.pinv * Kᵀ * K * J.pinv)
    have hRsym : R.IsSymm := by
      have hS := isSymm_genSchurComplement₂₂ K hJ hJ
      refine (isSymm_one.sub ((isSymm_pinv hS).smul _)).fromBlocks ?_
        ((isSymm_one.sub ((isSymm_pinv hJ).smul _)).add hKTKJ_symm)
      rw [transpose_mul, (isSymm_pinv hJ).eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hRsym) fun x ↦ ?_
    rw [star_trivial]
    have hquad : dotProduct x (R *ᵥ x) =
        x (Sum.inl 0) ^ 2 - (1 / 2 : ℝ) * x (Sum.inl 0) * x (Sum.inl 1) +
          (1 / 2 : ℝ) * x (Sum.inl 1) ^ 2 +
          2 * x (Sum.inl 0) * (x (Sum.inr 0) + x (Sum.inr 1)) +
          2 * x (Sum.inr 0) ^ 2 + (3 / 2 : ℝ) * x (Sum.inr 0) * x (Sum.inr 1) +
          2 * x (Sum.inr 1) ^ 2 := by
      dsimp only [R]
      rw [hSApinv, hJpinv]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.mul_apply, transpose_apply, Sinv, J, K]
      norm_num
      ring
    rw [hquad]
    nlinarith [sq_nonneg (x (Sum.inl 0) - x (Sum.inl 1) / 4 + x (Sum.inr 0) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inl 1) + 4 / 7 * (x (Sum.inr 0) + x (Sum.inr 1))),
      sq_nonneg (x (Sum.inr 0) - 11 / 24 * x (Sum.inr 1))]
  have hmu14 : (1 / 4 : ℝ) • M.pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    (smul_pinv_fromBlocks_le_one_iff_posSemidef hJ hJ hcomp (1 / 4)).mpr hRmu14_psd
  have hRmu1_not_psd :
      ¬ (fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (1 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
          (K * J.pinv) (J.pinv * Kᵀ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • J.pinv +
            J.pinv * Kᵀ * K * J.pinv)).PosSemidef := by
    intro hpsd
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] 0
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hnn
    have hval : dotProduct v (fromBlocks
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (1 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
        (K * J.pinv) (J.pinv * Kᵀ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • J.pinv +
          J.pinv * Kᵀ * K * J.pinv) *ᵥ v) = -1 := by
      rw [hSApinv]
      simp [v, Sinv, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.one_apply]
      norm_num
    linarith
  have hmu1_not : ¬ ((1 : ℝ) • M.pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) := by
    rw [smul_pinv_fromBlocks_le_one_iff_posSemidef hJ hJ hcomp 1]
    exact hRmu1_not_psd
  have hReta14_psd :
      (fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (1 / 4 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
          (K * J.pinv) (J.pinv * Kᵀ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 4 : ℝ) • J.pinv +
            J.pinv * Kᵀ * K * J.pinv)).PosSemidef := by
    let R := fromBlocks
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 4 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
      (K * J.pinv) (J.pinv * Kᵀ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 4 : ℝ) • J.pinv + J.pinv * Kᵀ * K * J.pinv)
    have hRsym : R.IsSymm := by
      have hS := isSymm_genSchurComplement₂₂ K hJ hJ
      refine (isSymm_one.add ((isSymm_pinv hS).smul _)).fromBlocks ?_
        ((isSymm_one.add ((isSymm_pinv hJ).smul _)).add hKTKJ_symm)
      rw [transpose_mul, (isSymm_pinv hJ).eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hRsym) fun x ↦ ?_
    rw [star_trivial]
    have hquad : dotProduct x (R *ᵥ x) =
        x (Sum.inl 0) ^ 2 + (1 / 2 : ℝ) * x (Sum.inl 0) * x (Sum.inl 1) +
          (3 / 2 : ℝ) * x (Sum.inl 1) ^ 2 +
          2 * x (Sum.inl 0) * (x (Sum.inr 0) + x (Sum.inr 1)) +
          2 * x (Sum.inr 0) ^ 2 + (5 / 2 : ℝ) * x (Sum.inr 0) * x (Sum.inr 1) +
          2 * x (Sum.inr 1) ^ 2 := by
      dsimp only [R]
      rw [hSApinv, hJpinv]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
        transpose_apply, Sinv, J, K]
      norm_num
      ring
    rw [hquad]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inl 1) / 4 + x (Sum.inr 0) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inl 1) - (x (Sum.inr 0) + x (Sum.inr 1)) / 4),
      sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1) / 2)]
  have heta14 : -((1 / 4 : ℝ) • M.pinv) ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    (neg_smul_pinv_fromBlocks_le_one_iff_posSemidef hJ hJ hcomp (1 / 4)).mpr hReta14_psd
  have heta2_not : ¬ (-((2 : ℝ) • M.pinv) ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) := by
    intro hle
    rw [Matrix.le_iff] at hle
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, -1]
    have hv_eig : M *ᵥ v = (-1 : ℝ) • v := by
      ext i
      rcases i with i | i <;> fin_cases i <;>
        simp [M, v, mulVec, dotProduct, J, K, Fin.sum_univ_two]
    have hv_pinv : M.pinv *ᵥ v = (-1 : ℝ) • v := by
      have hu : IsUnit M := (isUnit_fromBlocks_iff_isUnit_schur_of_isUnit hJunit).mpr (by
        rw [inv_eq_left_inv hJsq]
        have hS : genSchurComplement₂₂ J K Kᵀ J * Sinv = 1 := by
          simpa only [hJpinv] using hSASinv
        exact isUnit_iff_exists_inv.mpr ⟨Sinv, hS⟩)
      have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hu
      have h1 : M *ᵥ (-v) = v := by
        rw [mulVec_neg, hv_eig, neg_smul, neg_neg, one_smul]
      calc M.pinv *ᵥ v = M⁻¹ *ᵥ (M *ᵥ (-v)) := by rw [IsUnit.pinv_eq_inv hu, h1]
        _ = -v := by rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
        _ = (-1 : ℝ) • v := by simp
    have hnn := hle.dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, one_mulVec, neg_mulVec, smul_mulVec, hv_pinv, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnn
    have hv2 : dotProduct v v = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hv2] at hnn
    linarith
  have hReta2_not_psd :
      ¬ (fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (2 : ℝ) • (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv)
          (K * J.pinv) (J.pinv * Kᵀ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 : ℝ) • J.pinv +
            J.pinv * Kᵀ * K * J.pinv)).PosSemidef := by
    rw [← neg_smul_pinv_fromBlocks_le_one_iff_posSemidef hJ hJ hcomp 2]
    exact heta2_not
  exact ⟨J, J, K, hM, hJ, hJ, hK_ne, hcomp, hmin_neg, hmax_pos, hspec.1, hspec.2.1,
    leastPosEigenvalue_eq_sSup_nonneg_smul_pinv_le_one hM hmax_pos,
    largestNegEigenvalue_eq_neg_sSup_nonneg_neg_smul_pinv_le_one hM hmin_neg,
    homoLumoGap_eq_sSup hM hmin_neg hmax_pos, homoLumoIndex_eq_sSup hM hmin_neg hmax_pos,
    ⟨hmu14, hRmu14_psd⟩, ⟨hmu1_not, hRmu1_not_psd⟩, ⟨heta14, hReta14_psd⟩,
    ⟨heta2_not, hReta2_not_psd⟩⟩

/-- **Compatibility sharpness counterexample on `Fin 2 ⊕ Fin 2`**: on the independence witness
`A = diag(1, 0)`, `B = diag(0, 1)`, `K = [[0, 1], [0, 0]]`, the first compatibility condition
`K * (1 - B.pinv * B) = 0` holds while `IsBlockCompatible A B K` fails
(`(1 - S_A * S_A.pinv) * K ≠ 0`), and at `μ = 3 / 2` the Loewner inequality `μ • M.pinv ≤ 1`
holds whereas the block LMI matrix is not positive semidefinite. -/
theorem exists_fin_two_not_isBlockCompatible_ineqmu_fails :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      K * (1 - B.pinv * B) = 0 ∧
      ¬ IsBlockCompatible A B K ∧
      ((3 / 2 : ℝ) • (fromBlocks A K Kᵀ B).pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∧
        ¬ (fromBlocks
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
              (3 / 2 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
            (K * B.pinv) (B.pinv * Kᵀ)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 / 2 : ℝ) • B.pinv +
              B.pinv * Kᵀ * K * B.pinv)).PosSemidef) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks A K Kᵀ B
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := isSymm_diagonal _
  have hM : M.IsSymm := hA.fromBlocks rfl hB
  have hBpinv : B.pinv = B := fin_two_diag01_pinv _ fun i ↦ by fin_cases i <;> simp
  have hKB : K * (1 - B.pinv * B) = 0 := by
    rw [hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, K, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hSA0 : genSchurComplement₂₂ A K Kᵀ B.pinv = 0 := by
    rw [genSchurComplement₂₂_def, hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, K, Matrix.mul_apply]
  have hnot_comp : ¬ IsBlockCompatible A B K := by
    intro hcomp
    have h2 := hcomp.one_sub_schur_mul_pinv_mul
    rw [hSA0, pinv_zero, Matrix.mul_zero, sub_zero, Matrix.one_mul] at h2
    have h01 := congrFun₂ h2 0 1
    simp [K] at h01
  have hMM : M * M = (2 : ℝ) • M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [M, A, B, K, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Function.swap] <;> norm_num
  have hMpinv : M.pinv = (1 / 4 : ℝ) • M := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hMG : M * ((1 / 4 : ℝ) • M) = (1 / 2 : ℝ) • M := by
      rw [Matrix.mul_smul, hMM, smul_smul]
      norm_num
    have hGM : ((1 / 4 : ℝ) • M) * M = (1 / 2 : ℝ) • M := by
      rw [Matrix.smul_mul, hMM, smul_smul]
      norm_num
    rw [isMoorePenroseInverse_iff, hMG]
    refine ⟨?_, ?_, isHermitian_iff_isSymm.mpr (hM.smul _), ?_⟩
    · rw [Matrix.smul_mul, hMM, smul_smul]
      norm_num
    · rw [hGM, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, smul_smul]
      norm_num
    · rw [hGM]
      exact isHermitian_iff_isSymm.mpr (hM.smul _)
  have hLHS : (3 / 2 : ℝ) • M.pinv ≤ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_one.sub ((isSymm_pinv hM).smul _))) fun x ↦ ?_
    rw [star_trivial]
    have hquad : dotProduct x (((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) -
        (3 / 2 : ℝ) • M.pinv) *ᵥ x) =
        x (Sum.inl 1) ^ 2 + x (Sum.inr 0) ^ 2 +
          (1 / 4 : ℝ) * x (Sum.inl 0) ^ 2 + (1 / 4 : ℝ) * x (Sum.inr 1) ^ 2 +
          (3 / 8 : ℝ) * (x (Sum.inl 0) - x (Sum.inr 1)) ^ 2 := by
      simp only [hMpinv, smul_smul, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, M, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, A, B, K, diagonal_apply,
        transpose_apply, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    positivity
  have hRHS_not :
      ¬ (fromBlocks
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (3 / 2 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
          (K * B.pinv) (B.pinv * Kᵀ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 / 2 : ℝ) • B.pinv +
            B.pinv * Kᵀ * K * B.pinv)).PosSemidef := by
    intro hpsd
    let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, -1]
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hnn
    have hval : dotProduct v (fromBlocks
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (3 / 2 : ℝ) • (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv)
        (K * B.pinv) (B.pinv * Kᵀ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 / 2 : ℝ) • B.pinv +
          B.pinv * Kᵀ * K * B.pinv) *ᵥ v) = -(1 / 2 : ℝ) := by
      rw [hSA0, hBpinv, pinv_zero]
      simp [v, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.mul_apply, B, K]
      norm_num
    linarith
  exact ⟨A, B, K, hA, hB, hKB, hnot_comp, hLHS, hRHS_not⟩

end Witnesses

end Papers.arxiv_2207_11563
