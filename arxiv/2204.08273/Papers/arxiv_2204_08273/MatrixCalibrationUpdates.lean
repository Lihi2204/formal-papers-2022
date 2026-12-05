module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Jian, Zhang Bangzhong, Li Jinlin,
   "Iterative Complexity and Its Applications of Linearized Generalized Alternating Direction
   Method of Multipliers with Multi-block Case", arXiv:2204.08273 (v1),
   https://arxiv.org/abs/2204.08273v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08273.MatrixCalibration

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Linearized Generalized ADMM (Multi-Block): Section 5 Projections, Updates, and Example

Formalizes the Frobenius projections onto `S_+^n` and `S_B`, the closed-form subproblem updates
(eqs. (63)–(65)) for scalar proximal weights `Pᵢ = pᵢ I` in Section 5 of He–Zhang–Li
(`arXiv:2204.08273v1`), and a non-degenerate `2 × 2` 3-block instantiation of Algorithm 1 and
Theorems 3.1, 4.1, 4.4, and 4.5.

## Main declarations

* `symPart`, `psdProj`, `psdProj_posSemidef`, `psdProj_isMinOn`, `psdProj_unique_minimizer`:
  spectral Frobenius projection `U Λ⁺ Uᵀ` onto `S_+^n`.
* `boxProj`, `boxProj_mem_boxMatSet`, `boxProj_isMinOn`, `boxProj_unique_minimizer`:
  entrywise Frobenius projection onto `S_B`.
* `calib_subprob1_closedForm`, `calib_subprob2_closedForm`, `calib_subprob3_closedForm`:
  closed-form subproblem updates (63)–(65) for scalar proximal matrices `Pᵢ = pᵢ I` (with `X₁^k`
  in eq. (64) per Algorithm 1).
* `calib_threeBlock_instantiation`: joint non-degenerate `2 × 2` 3-block instantiation of
  Algorithm 1 trajectory existence, Theorem 3.1, Theorem 4.1, Theorem 4.4, and Theorem 4.5.

## Source correspondence

`LGADMM-template.tex`:
- Section 5, eqs. (62)–(65): `psdProj`, `boxProj`, `calib_subprob1_closedForm`,
  `calib_subprob2_closedForm`, `calib_subprob3_closedForm`.

## Formalization Notes

In `LGADMM-template.tex` (Section 5, lines 754–791):
1. Eqs. (63)–(65) write unweighted Frobenius projections `P_{S_+^n}` and `P_{S_B}` for general
   `P₁, P₂, P₃`, which holds only for scalar `Pᵢ = pᵢ I` (`calibP`) and fails for general
   non-scalar SPD `Pᵢ` (`counterexample_section5_nonscalar_P` in `Errata.lean`).
2. Line 785 omits `Hᵀ = H` from `S_B`, and lines 773 and 785 omit symmetrizing non-symmetric
   arguments (handled here via `symPart`).
3. Eq. (62) (line 760) misplaces the superscript `k` from `X₁` onto `X₂` (writing
   `A₁ X₁ + A₂ X₂^k` for `A₁ X₁^k + A₂ X₂`), and lines 758–764 retain `- b` across the
   subproblems and dual update (`b = 0` in (61)); eq. (64) writes `X_1^{k+1}` instead of
   `X_1^k`; eqs. (63)–(65) write `β` for `ρ`.
4. Line 790 takes `P₁ = P₂ = (1 / 2) I`, `β = 1`, violating `G₁ ≻ 0`
   (`calib_paper_params_not_posSemidef`). `calib_threeBlock_instantiation` uses valid
   parameters `p₀ = p₁ = 2`, `p₂ = 1`, `ρ = 1`, `γ = 3 / 2` from arbitrary `(x₀, y₀)`.
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

public section

variable {ι : Type*}

/-! ### Frobenius Projections `psdProj` and `boxProj` -/

/-- Symmetric part `(1 / 2) • (Z + Zᵀ)` of a real square matrix. -/
def symPart (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Z + Zᵀ)

/-- Symmetry of `symPart Z` for any square real matrix `Z`. -/
theorem symPart_isSymm (Z : Matrix ι ι ℝ) : (symPart Z).IsSymm := by
  ext i j
  simp only [symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Self-adjointness (`IsHermitian`) of `symPart Z` over `ℝ`. -/
theorem symPart_isHermitian (Z : Matrix ι ι ℝ) : (symPart Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (symPart_isSymm Z).eq

@[simp]
theorem symPart_of_isSymm {Z : Matrix ι ι ℝ} (hZ : Z.IsSymm) : symPart Z = Z := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hij : Zᵀ i j = Z i j := congr_fun (congr_fun hZ.eq i) j
  rw [hij]
  ring

private lemma frobNormSq_add_symm_skew [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : Bᵀ = -B) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B := by
  have htr : (Aᵀ * B).trace = 0 := by
    rw [hA.eq]
    have h1 : (A * B).trace = -(A * B).trace := by
      calc (A * B).trace = ((A * B)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Bᵀ * Aᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (-B * A).trace := by rw [hB, hA.eq]
        _ = -(B * A).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
        _ = -(A * B).trace := by rw [Matrix.trace_mul_comm]
    linarith
  have hBtA : (Bᵀ * A).trace = 0 := by
    rw [hB, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm, ← hA.eq, htr, neg_zero]
  rw [frobNormSq_eq_trace, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr, hBtA,
    ← frobNormSq_eq_trace, ← frobNormSq_eq_trace]
  ring

private lemma frobNormSq_add_symPart_perp [Fintype ι] {H Z : Matrix ι ι ℝ} (hH : H.IsSymm) :
    frobNormSq (H - Z) = frobNormSq (H - symPart Z) + frobNormSq (symPart Z - Z) := by
  have hsym : (H - symPart Z).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, hH.eq, (symPart_isSymm Z).eq]
  have hskew : (symPart Z - Z)ᵀ = -(symPart Z - Z) := by
    ext i j
    simp [symPart, Matrix.transpose_apply]
    ring
  have hdecomp : H - Z = (H - symPart Z) + (symPart Z - Z) := by abel
  rw [hdecomp]
  exact frobNormSq_add_symm_skew hsym hskew

/-- Euclidean/Frobenius projection `U Λ⁺ Uᵀ` onto `S_+^n`, applied to the symmetric part
`symPart Z` (which coincides with `Z` whenever `Z` is symmetric). -/
def psdProj [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let hZ := symPart_isHermitian Z
  (hZ.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ max (hZ.eigenvalues i) 0) *
    (hZ.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

/-- Positive semidefiniteness of the spectral projection `psdProj Z`. -/
theorem psdProj_posSemidef [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℝ) :
    (psdProj Z).PosSemidef := by
  rw [psdProj]
  have hD : (Matrix.diagonal (fun i ↦ max ((symPart_isHermitian Z).eigenvalues i) 0)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ le_max_right _ _
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same _

/-- Membership of `psdProj Z` in the symmetric positive semidefinite cone `psdConeMat ι`. -/
theorem psdProj_mem_psdConeMat [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℝ) :
    psdProj Z ∈ psdConeMat ι :=
  mem_psdConeMat_iff.mpr ⟨(psdProj_posSemidef Z).isHermitian.isSymm, psdProj_posSemidef Z⟩

private lemma trace_mul_nonneg_of_posSemidef [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  have hspec := hB.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix ι ι ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let d : ι → ℝ := hB.isHermitian.eigenvalues
  have hU : B = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have hassoc : Uᵀ * A * (U * Matrix.diagonal d) = (Uᵀ * A * U) * Matrix.diagonal d := by
    simp only [Matrix.mul_assoc]
  rw [hU, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hassoc, Matrix.trace]
  have hconj : (Uᵀ * A * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  exact mul_nonneg hconj.diag_nonneg (hB.eigenvalues_nonneg i)

private lemma frobNormSq_psdProj_sub_le [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℝ) {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    frobNormSq (psdProj Z - Z) + frobNormSq (H - psdProj Z) ≤ frobNormSq (H - Z) := by
  have hP := psdProj_posSemidef Z
  rw [frobNormSq_add_symPart_perp hH.isHermitian.isSymm (Z := Z),
    frobNormSq_add_symPart_perp hP.isHermitian.isSymm (Z := Z)]
  suffices h : frobNormSq (psdProj Z - symPart Z) + frobNormSq (H - psdProj Z) ≤
      frobNormSq (H - symPart Z) by linarith
  let hZs := symPart_isHermitian Z
  let U : Matrix ι ι ℝ := (hZs.eigenvectorUnitary : Matrix ι ι ℝ)
  let dPos : ι → ℝ := fun i ↦ max (hZs.eigenvalues i) 0
  let dNeg : ι → ℝ := fun i ↦ max (-hZs.eigenvalues i) 0
  let Zm : Matrix ι ι ℝ := U * Matrix.diagonal dNeg * Uᵀ
  have hspec : symPart Z = U * Matrix.diagonal hZs.eigenvalues * Uᵀ := by
    have hs := hZs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hZs.eigenvectorUnitary
  have hZsub : symPart Z - psdProj Z = -Zm := by
    change symPart Z - (U * Matrix.diagonal dPos * Uᵀ) = -(U * Matrix.diagonal dNeg * Uᵀ)
    rw [hspec]
    have hdiag : Matrix.diagonal hZs.eigenvalues - Matrix.diagonal dPos =
        -Matrix.diagonal dNeg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, dPos, dNeg]
        linarith [max_add_min (hZs.eigenvalues i) 0,
          show max (-hZs.eigenvalues i) 0 = -min (hZs.eigenvalues i) 0 by
            rcases le_total (hZs.eigenvalues i) 0 with h | h <;> simp [h]]
      · simp [hij]
    calc U * Matrix.diagonal hZs.eigenvalues * Uᵀ - U * Matrix.diagonal dPos * Uᵀ
      _ = U * (Matrix.diagonal hZs.eigenvalues - Matrix.diagonal dPos) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = -(U * Matrix.diagonal dNeg * Uᵀ) := by
          rw [hdiag, Matrix.mul_neg, Matrix.neg_mul]
  have hPZm : psdProj Z * Zm = 0 := by
    change (U * Matrix.diagonal dPos * Uᵀ) * (U * Matrix.diagonal dNeg * Uᵀ) = 0
    have hdn : Matrix.diagonal dPos * Matrix.diagonal dNeg = 0 := by
      ext i j
      rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, dPos, dNeg]
        rcases le_total (hZs.eigenvalues i) 0 with h | h
        · simp [max_eq_right h]
        · simp [max_eq_right (neg_nonpos.mpr h)]
      · simp [hij]
    calc (U * Matrix.diagonal dPos * Uᵀ) * (U * Matrix.diagonal dNeg * Uᵀ)
      _ = U * (Matrix.diagonal dPos * (Uᵀ * U) * Matrix.diagonal dNeg) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dPos * Matrix.diagonal dNeg) * Uᵀ := by rw [hUtU, Matrix.mul_one]
      _ = 0 := by rw [hdn, Matrix.mul_zero, Matrix.zero_mul]
  have hZm_psd : Zm.PosSemidef := by
    simpa [Zm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal fun i ↦ le_max_right (-hZs.eigenvalues i) 0
        : (Matrix.diagonal dNeg).PosSemidef).mul_mul_conjTranspose_same U
  have hcross : ((H - psdProj Z)ᵀ * (symPart Z - psdProj Z)).trace ≤ 0 := by
    have hsym : (H - psdProj Z).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, hH.isHermitian.isSymm.eq,
        hP.isHermitian.isSymm.eq]
    rw [hsym.eq, hZsub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_neg, hPZm, neg_zero, sub_zero,
      Matrix.trace_neg]
    exact neg_nonpos.mpr (trace_mul_nonneg_of_posSemidef hH hZm_psd)
  have hexp : frobNormSq (H - symPart Z) =
      frobNormSq (H - psdProj Z) + frobNormSq (psdProj Z - symPart Z) -
        2 * ((H - psdProj Z)ᵀ * (symPart Z - psdProj Z)).trace := by
    set A := H - psdProj Z
    set B := symPart Z - psdProj Z
    have hdec : H - symPart Z = A - B := by simp only [A, B]; abel
    have hneg : psdProj Z - symPart Z = -B := by simp only [B]; abel
    have hsym_cross : (Bᵀ * A).trace = (Aᵀ * B).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hdec, hneg, frobNormSq_eq_trace, frobNormSq_eq_trace, frobNormSq_eq_trace,
      Matrix.transpose_sub, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.sub_mul, Matrix.mul_sub Aᵀ A B, Matrix.mul_sub Bᵀ A B,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hsym_cross]
    ring
  linarith

/-- Optimality of `psdProj Z` for minimizing `(1 / 2) * frobNormSq (H - Z)` over `psdConeMat ι`. -/
theorem psdProj_isMinOn [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℝ) :
    IsMinOn (fun H ↦ (1 / 2 : ℝ) * frobNormSq (H - Z)) (psdConeMat ι) (psdProj Z) := by
  intro H hH
  change (1 / 2 : ℝ) * frobNormSq (psdProj Z - Z) ≤ (1 / 2 : ℝ) * frobNormSq (H - Z)
  have hle := frobNormSq_psdProj_sub_le Z (mem_psdConeMat_iff.mp hH).2
  linarith [frobNormSq_nonneg (H - psdProj Z)]

/-- Uniqueness of the Frobenius projection minimizer onto `psdConeMat ι`. -/
theorem psdProj_unique_minimizer [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℝ)
    {H : Matrix ι ι ℝ} (hH : H ∈ psdConeMat ι)
    (hmin : IsMinOn (fun M ↦ (1 / 2 : ℝ) * frobNormSq (M - Z)) (psdConeMat ι) H) :
    H = psdProj Z := by
  have h1 : (1 / 2 : ℝ) * frobNormSq (H - Z) ≤ (1 / 2 : ℝ) * frobNormSq (psdProj Z - Z) :=
    hmin (psdProj_mem_psdConeMat Z)
  have h2 := frobNormSq_psdProj_sub_le Z (mem_psdConeMat_iff.mp hH).2
  have h0 : frobNormSq (H - psdProj Z) ≤ 0 := by linarith
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff (H - psdProj Z)).mp
    (le_antisymm h0 (frobNormSq_nonneg _)))

/-- Euclidean/Frobenius projection onto the symmetric entrywise box `S_B`, applied to
`symPart Z` (which reduces entrywise to `min (max HL Z) HU` whenever `Z` is symmetric). -/
def boxProj (HL HU Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ min (max (HL i j) ((symPart Z) i j)) (HU i j)

@[simp]
theorem boxProj_of_isSymm {HL HU Z : Matrix ι ι ℝ} (hZ : Z.IsSymm) :
    boxProj HL HU Z = Matrix.of fun i j ↦ min (max (HL i j) (Z i j)) (HU i j) := by
  rw [boxProj, symPart_of_isSymm hZ]

/-- Membership of `boxProj HL HU Z` in the symmetric box set `boxMatSet HL HU`. -/
theorem boxProj_mem_boxMatSet {HL HU : Matrix ι ι ℝ}
    (hHL : HL.IsSymm) (hHU : HU.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j) (Z : Matrix ι ι ℝ) :
    boxProj HL HU Z ∈ boxMatSet HL HU := by
  rw [mem_boxMatSet_iff]
  refine ⟨?_, fun i j ↦ ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, boxProj, Matrix.of_apply]
    have h1 : HL j i = HL i j := congr_fun (congr_fun hHL.eq i) j
    have h2 : HU j i = HU i j := congr_fun (congr_fun hHU.eq i) j
    have h3 : (symPart Z) j i = (symPart Z) i j :=
      congr_fun (congr_fun (symPart_isSymm Z).eq i) j
    rw [h1, h2, h3]
  · simp only [boxProj, Matrix.of_apply]
    exact ⟨le_min (le_max_left _ _) (hLU i j), min_le_right _ _⟩

private lemma frobNormSq_boxProj_sub_le [Fintype ι] {HL HU H : Matrix ι ι ℝ}
    (hHL : HL.IsSymm) (hHU : HU.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j)
    (Z : Matrix ι ι ℝ) (hH : H ∈ boxMatSet HL HU) :
    frobNormSq (boxProj HL HU Z - Z) + frobNormSq (H - boxProj HL HU Z) ≤
      frobNormSq (H - Z) := by
  have hB := boxProj_mem_boxMatSet hHL hHU hLU Z
  rw [frobNormSq_add_symPart_perp (mem_boxMatSet_iff.mp hH).1 (Z := Z),
    frobNormSq_add_symPart_perp (mem_boxMatSet_iff.mp hB).1 (Z := Z)]
  suffices h : frobNormSq (boxProj HL HU Z - symPart Z) + frobNormSq (H - boxProj HL HU Z) ≤
      frobNormSq (H - symPart Z) by linarith
  simp only [frobNormSq_def, Matrix.sub_apply, boxProj, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set a := H i j
  set b := (symPart Z) i j
  set l := HL i j
  set u := HU i j
  set p := min (max l b) u
  have ha := (mem_boxMatSet_iff.mp hH).2 i j
  have hlu : l ≤ u := hLU i j
  have hcross : (a - p) * (b - p) ≤ 0 := by
    by_cases hbl : b ≤ l
    · have hp : p = l := by simp [p, max_eq_left hbl, min_eq_left hlu]
      rw [hp]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.1) (sub_nonpos.mpr hbl)
    · push Not at hbl
      by_cases hbu : b ≤ u
      · have hp : p = b := by simp [p, max_eq_right hbl.le, min_eq_left hbu]
        rw [hp, sub_self, mul_zero]
      · push Not at hbu
        have hp : p = u := by simp [p, max_eq_right hbl.le, min_eq_right hbu.le]
        rw [hp]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.2) (sub_nonneg.mpr hbu.le)
  nlinarith

/-- Optimality of `boxProj HL HU Z` for minimizing `(1 / 2) * frobNormSq (H - Z)` over
`boxMatSet HL HU`. -/
theorem boxProj_isMinOn [Fintype ι] {HL HU : Matrix ι ι ℝ}
    (hHL : HL.IsSymm) (hHU : HU.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j) (Z : Matrix ι ι ℝ) :
    IsMinOn (fun H ↦ (1 / 2 : ℝ) * frobNormSq (H - Z)) (boxMatSet HL HU) (boxProj HL HU Z) := by
  intro H hH
  change (1 / 2 : ℝ) * frobNormSq (boxProj HL HU Z - Z) ≤ (1 / 2 : ℝ) * frobNormSq (H - Z)
  have hle := frobNormSq_boxProj_sub_le hHL hHU hLU Z hH
  linarith [frobNormSq_nonneg (H - boxProj HL HU Z)]

/-- Uniqueness of the Frobenius projection minimizer onto `boxMatSet HL HU`. -/
theorem boxProj_unique_minimizer [Fintype ι] {HL HU : Matrix ι ι ℝ}
    (hHL : HL.IsSymm) (hHU : HU.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j) (Z : Matrix ι ι ℝ)
    {H : Matrix ι ι ℝ} (hH : H ∈ boxMatSet HL HU)
    (hmin : IsMinOn (fun M ↦ (1 / 2 : ℝ) * frobNormSq (M - Z)) (boxMatSet HL HU) H) :
    H = boxProj HL HU Z := by
  have h1 : (1 / 2 : ℝ) * frobNormSq (H - Z) ≤
      (1 / 2 : ℝ) * frobNormSq (boxProj HL HU Z - Z) :=
    hmin (boxProj_mem_boxMatSet hHL hHU hLU Z)
  have h2 := frobNormSq_boxProj_sub_le hHL hHU hLU Z hH
  have h0 : frobNormSq (H - boxProj HL HU Z) ≤ 0 := by linarith
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff (H - boxProj HL HU Z)).mp
    (le_antisymm h0 (frobNormSq_nonneg _)))

/-! ### Closed-Form Subproblem Updates (63)–(65) -/

private lemma calib_subprob_sq_diff [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (ρ pᵢ : ℝ) (hden : 0 < pᵢ + 1 + 2 * ρ)
    (Aᵢ : Matrix (Fin 3 × (ι × ι)) (ι × ι) ℝ) (hA : Aᵢᵀ * Aᵢ = (2 : ℝ) • 1)
    (r : (Fin 3 × (ι × ι)) → ℝ) (x₀ x x' : (ι × ι) → ℝ) :
    let z := (pᵢ + 1 + 2 * ρ)⁻¹ • (matToVec C - ρ • (Aᵢᵀ *ᵥ r) + pᵢ • x₀)
    (calibObj C 0 x + (ρ / 2) * ((Aᵢ *ᵥ x + r) ⬝ᵥ (Aᵢ *ᵥ x + r)) +
        (1 / 2 : ℝ) * quadForm (pᵢ • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (x - x₀)) -
      (calibObj C 0 x' + (ρ / 2) * ((Aᵢ *ᵥ x' + r) ⬝ᵥ (Aᵢ *ᵥ x' + r)) +
        (1 / 2 : ℝ) * quadForm (pᵢ • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (x' - x₀)) =
      ((pᵢ + 1 + 2 * ρ) / 2) *
        (frobNormSq (matToVec.symm x - matToVec.symm z) -
          frobNormSq (matToVec.symm x' - matToVec.symm z)) := by
  intro z
  have hA_dot : ∀ u v : (ι × ι) → ℝ, (Aᵢ *ᵥ u) ⬝ᵥ (Aᵢ *ᵥ v) = 2 * (u ⬝ᵥ v) := fun u v ↦ by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hA,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hAr_dot : ∀ u : (ι × ι) → ℝ, (Aᵢ *ᵥ u) ⬝ᵥ r = u ⬝ᵥ (Aᵢᵀ *ᵥ r) := fun u ↦ by
    rw [dotProduct_comm (Aᵢ *ᵥ u) r, ← Matrix.dotProduct_transpose_mulVec]
  have hq : ∀ u : (ι × ι) → ℝ,
      quadForm (pᵢ • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (u - x₀) =
        pᵢ * ((u - x₀) ⬝ᵥ (u - x₀)) := fun u ↦ by
    rw [quadForm_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hf : ∀ u : (ι × ι) → ℝ,
      frobNormSq (matToVec.symm u - matToVec.symm z) = (u - z) ⬝ᵥ (u - z) := fun u ↦ by
    rw [frobNormSq_eq_dotProduct, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [hq x, hq x', hf x, hf x', calibObj_apply, calibObj_apply]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    hA_dot, hAr_dot, dotProduct_comm r (Aᵢ *ᵥ x), dotProduct_comm r (Aᵢ *ᵥ x'),
    dotProduct_comm (matToVec C), dotProduct_comm x₀, dotProduct_comm z]
  have hzx : (pᵢ + 1 + 2 * ρ) * (x ⬝ᵥ z) =
      x ⬝ᵥ (matToVec C - ρ • (Aᵢᵀ *ᵥ r) + pᵢ • x₀) := by
    dsimp only [z]
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
  have hzx' : (pᵢ + 1 + 2 * ρ) * (x' ⬝ᵥ z) =
      x' ⬝ᵥ (matToVec C - ρ • (Aᵢᵀ *ᵥ r) + pᵢ • x₀) := by
    dsimp only [z]
    rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hzx hzx'
  linarith

private lemma isMinOn_psdConeVec_iff_eq_psdProj [Fintype ι] [DecidableEq ι]
    {f : ((ι × ι) → ℝ) → ℝ} (Z : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ u u', f u - f u' =
      c * (frobNormSq (matToVec.symm u - Z) - frobNormSq (matToVec.symm u' - Z)))
    (x : (ι × ι) → ℝ) :
    (x ∈ psdConeVec ι ∧ IsMinOn f (psdConeVec ι) x) ↔ matToVec.symm x = psdProj Z := by
  constructor
  · rintro ⟨hx_mem, hx_min⟩
    refine psdProj_unique_minimizer Z
      (mem_psdConeMat_iff.mpr ⟨(mem_psdConeVec_iff.mp hx_mem).isHermitian.isSymm,
        mem_psdConeVec_iff.mp hx_mem⟩) fun H hH ↦ ?_
    change (1 / 2 : ℝ) * frobNormSq (matToVec.symm x - Z) ≤ (1 / 2 : ℝ) * frobNormSq (H - Z)
    have hHm : matToVec H ∈ psdConeVec ι := by
      rw [mem_psdConeVec_iff, LinearEquiv.symm_apply_apply]
      exact (mem_psdConeMat_iff.mp hH).2
    have hm : f x ≤ f (matToVec H) := hx_min hHm
    have hd := hdiff x (matToVec H)
    rw [LinearEquiv.symm_apply_apply] at hd
    have hle : frobNormSq (matToVec.symm x - Z) - frobNormSq (H - Z) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hc
    linarith
  · intro hx_eq
    have hx_mem : x ∈ psdConeVec ι := by
      rw [mem_psdConeVec_iff, hx_eq]; exact psdProj_posSemidef Z
    refine ⟨hx_mem, fun u hu ↦ ?_⟩
    change f x ≤ f u
    have hm : (1 / 2 : ℝ) * frobNormSq (psdProj Z - Z) ≤
        (1 / 2 : ℝ) * frobNormSq (matToVec.symm u - Z) :=
      psdProj_isMinOn Z (mem_psdConeMat_iff.mpr
        ⟨(mem_psdConeVec_iff.mp hu).isHermitian.isSymm, mem_psdConeVec_iff.mp hu⟩)
    have hd := hdiff x u
    rw [hx_eq] at hd
    have hle := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith :
      frobNormSq (psdProj Z - Z) - frobNormSq (matToVec.symm u - Z) ≤ 0)
    linarith

private lemma mem_boxMatSet_of_mem_boxMatVec {HL HU : Matrix ι ι ℝ} {v : (ι × ι) → ℝ}
    (hv : v ∈ boxMatVec HL HU) : matToVec.symm v ∈ boxMatSet HL HU := by
  obtain ⟨hs, hb⟩ := mem_boxMatVec_iff.mp hv
  exact mem_boxMatSet_iff.mpr ⟨hs, fun i j ↦ by simpa only [matToVec_symm_apply] using hb i j⟩

private lemma mem_boxMatVec_of_mem_boxMatSet {HL HU H : Matrix ι ι ℝ}
    (hH : H ∈ boxMatSet HL HU) : matToVec H ∈ boxMatVec HL HU := by
  obtain ⟨hs, hb⟩ := mem_boxMatSet_iff.mp hH
  rw [mem_boxMatVec_iff, LinearEquiv.symm_apply_apply]
  exact ⟨hs, fun i j ↦ by simpa only [matToVec_apply] using hb i j⟩

private lemma isMinOn_boxMatVec_iff_eq_boxProj [Fintype ι]
    {HL HU : Matrix ι ι ℝ} (hHL : HL.IsSymm) (hHU : HU.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j)
    {f : ((ι × ι) → ℝ) → ℝ} (Z : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ u u', f u - f u' =
      c * (frobNormSq (matToVec.symm u - Z) - frobNormSq (matToVec.symm u' - Z)))
    (x : (ι × ι) → ℝ) :
    (x ∈ boxMatVec HL HU ∧ IsMinOn f (boxMatVec HL HU) x) ↔
      matToVec.symm x = boxProj HL HU Z := by
  constructor
  · rintro ⟨hx_mem, hx_min⟩
    refine boxProj_unique_minimizer hHL hHU hLU Z (mem_boxMatSet_of_mem_boxMatVec hx_mem)
      fun H hH ↦ ?_
    change (1 / 2 : ℝ) * frobNormSq (matToVec.symm x - Z) ≤ (1 / 2 : ℝ) * frobNormSq (H - Z)
    have hm : f x ≤ f (matToVec H) := hx_min (mem_boxMatVec_of_mem_boxMatSet hH)
    have hd := hdiff x (matToVec H)
    rw [LinearEquiv.symm_apply_apply] at hd
    have hle : frobNormSq (matToVec.symm x - Z) - frobNormSq (H - Z) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hc
    linarith
  · intro hx_eq
    have hx_mem : x ∈ boxMatVec HL HU := by
      have hm : matToVec.symm x ∈ boxMatSet HL HU := by
        rw [hx_eq]; exact boxProj_mem_boxMatSet hHL hHU hLU Z
      simpa only [LinearEquiv.apply_symm_apply] using mem_boxMatVec_of_mem_boxMatSet hm
    refine ⟨hx_mem, fun u hu ↦ ?_⟩
    change f x ≤ f u
    have hm : (1 / 2 : ℝ) * frobNormSq (boxProj HL HU Z - Z) ≤
        (1 / 2 : ℝ) * frobNormSq (matToVec.symm u - Z) :=
      boxProj_isMinOn hHL hHU hLU Z (mem_boxMatSet_of_mem_boxMatVec hu)
    have hd := hdiff x u
    rw [hx_eq] at hd
    have hle := mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith :
      frobNormSq (boxProj HL HU Z - Z) - frobNormSq (matToVec.symm u - Z) ≤ 0)
    linarith

/-- Closed-form solution of the first parallel positive-semidefinite calibration subproblem for
scalar proximal weights `calibP ι p` via `psdProj`. -/
theorem calib_subprob1_closedForm [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : Fin 3 → ℝ} (hp0 : 0 ≤ p 0)
    (xk : UVar 2 (fun _ : Fin 3 ↦ ι × ι)) (yk : (Fin 3 × (ι × ι)) → ℝ)
    (x1 : (ι × ι) → ℝ) :
    let Z₁ : Matrix ι ι ℝ :=
      (p 0 + 1 + 2 * ρ)⁻¹ •
        matToVec.symm (-(ρ • (((calibA ι 0)ᵀ * calibA ι 1) *ᵥ xk 1)) -
          ρ • (((calibA ι 0)ᵀ * calibA ι 2) *ᵥ xk 2) +
          (calibA ι 0)ᵀ *ᵥ yk + matToVec C + p 0 • xk 0)
    (x1 ∈ psdConeVec ι ∧
      IsMinOn (subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 0)
        (psdConeVec ι) x1) ↔
      matToVec.symm x1 = psdProj Z₁ := by
  intro Z₁
  have hden : 0 < p 0 + 1 + 2 * ρ := by linarith
  let r₀ := calibA ι 1 *ᵥ xk 1 + calibA ι 2 *ᵥ xk 2 - ρ⁻¹ • yk
  have hz_eq : Z₁ = matToVec.symm
      ((p 0 + 1 + 2 * ρ)⁻¹ • (matToVec C - ρ • ((calibA ι 0)ᵀ *ᵥ r₀) + p 0 • xk 0)) := by
    dsimp only [Z₁]
    rw [← map_smul]
    refine congrArg matToVec.symm (congrArg ((p 0 + 1 + 2 * ρ)⁻¹ • ·) ?_)
    dsimp only [r₀]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_add, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hdiff : ∀ u u' : (ι × ι) → ℝ,
      subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 0 u -
        subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 0 u' =
        ((p 0 + 1 + 2 * ρ) / 2) *
          (frobNormSq (matToVec.symm u - Z₁) - frobNormSq (matToVec.symm u' - Z₁)) := by
    intro u u'
    have hsq := calib_subprob_sq_diff C ρ (p 0) hden (calibA ι 0)
      (by simp [calibA_transpose_mul_calibA]) r₀ (xk 0) u u'
    have her : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by
      ext i; fin_cases i <;> simp
    have hsub : ∀ w : (ι × ι) → ℝ,
        subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 0 w =
          calibObj C 0 w + (ρ / 2) * ((calibA ι 0 *ᵥ w + r₀) ⬝ᵥ (calibA ι 0 *ᵥ w + r₀)) +
            (1 / 2 : ℝ) * quadForm (p 0 • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (w - xk 0) := by
      intro w
      rw [subprobObjPar_def]
      change calibObj C 0 w + (ρ / 2) *
          ((calibA ι 0 *ᵥ w + ∑ i ∈ Finset.univ.erase (0 : Fin 3), calibA ι i *ᵥ xk i -
            0 - ρ⁻¹ • yk) ⬝ᵥ
           (calibA ι 0 *ᵥ w + ∑ i ∈ Finset.univ.erase (0 : Fin 3), calibA ι i *ᵥ xk i -
            0 - ρ⁻¹ • yk)) +
          (1 / 2 : ℝ) * quadForm (calibP ι p 0) (w - xk 0) = _
      have hrw : calibA ι 0 *ᵥ w + ∑ i ∈ Finset.univ.erase (0 : Fin 3), calibA ι i *ᵥ xk i -
          0 - ρ⁻¹ • yk = calibA ι 0 *ᵥ w + r₀ := by
        rw [her, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        dsimp only [r₀]; abel
      rw [hrw, calibP_apply]
    rw [hsub u, hsub u', hsq, hz_eq]
  exact isMinOn_psdConeVec_iff_eq_psdProj Z₁ (by linarith) hdiff x1

/-- Closed-form solution of the second parallel positive-semidefinite calibration subproblem for
scalar proximal weights `calibP ι p` via `psdProj`, using `xk 0` (the previous iterate). -/
theorem calib_subprob2_closedForm [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : Fin 3 → ℝ} (hp1 : 0 ≤ p 1)
    (xk : UVar 2 (fun _ : Fin 3 ↦ ι × ι)) (yk : (Fin 3 × (ι × ι)) → ℝ)
    (x2 : (ι × ι) → ℝ) :
    let Z₂ : Matrix ι ι ℝ :=
      (p 1 + 1 + 2 * ρ)⁻¹ •
        matToVec.symm (-(ρ • (((calibA ι 1)ᵀ * calibA ι 0) *ᵥ xk 0)) -
          ρ • (((calibA ι 1)ᵀ * calibA ι 2) *ᵥ xk 2) +
          (calibA ι 1)ᵀ *ᵥ yk + matToVec C + p 1 • xk 1)
    (x2 ∈ psdConeVec ι ∧
      IsMinOn (subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 1)
        (psdConeVec ι) x2) ↔
      matToVec.symm x2 = psdProj Z₂ := by
  intro Z₂
  have hden : 0 < p 1 + 1 + 2 * ρ := by linarith
  let r₁ := calibA ι 0 *ᵥ xk 0 + calibA ι 2 *ᵥ xk 2 - ρ⁻¹ • yk
  have hz_eq : Z₂ = matToVec.symm
      ((p 1 + 1 + 2 * ρ)⁻¹ • (matToVec C - ρ • ((calibA ι 1)ᵀ *ᵥ r₁) + p 1 • xk 1)) := by
    dsimp only [Z₂]
    rw [← map_smul]
    refine congrArg matToVec.symm (congrArg ((p 1 + 1 + 2 * ρ)⁻¹ • ·) ?_)
    dsimp only [r₁]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_add, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hdiff : ∀ u u' : (ι × ι) → ℝ,
      subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 1 u -
        subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 1 u' =
        ((p 1 + 1 + 2 * ρ) / 2) *
          (frobNormSq (matToVec.symm u - Z₂) - frobNormSq (matToVec.symm u' - Z₂)) := by
    intro u u'
    have hsq := calib_subprob_sq_diff C ρ (p 1) hden (calibA ι 1)
      (by simp [calibA_transpose_mul_calibA]) r₁ (xk 1) u u'
    have her : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by
      ext i; fin_cases i <;> simp
    have hsub : ∀ w : (ι × ι) → ℝ,
        subprobObjPar (calibObj C) (calibA ι) 0 ρ (calibP ι p) xk yk 1 w =
          calibObj C 0 w + (ρ / 2) * ((calibA ι 1 *ᵥ w + r₁) ⬝ᵥ (calibA ι 1 *ᵥ w + r₁)) +
            (1 / 2 : ℝ) * quadForm (p 1 • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (w - xk 1) := by
      intro w
      rw [subprobObjPar_def]
      change calibObj C 1 w + (ρ / 2) *
          ((calibA ι 1 *ᵥ w + ∑ i ∈ Finset.univ.erase (1 : Fin 3), calibA ι i *ᵥ xk i -
            0 - ρ⁻¹ • yk) ⬝ᵥ
           (calibA ι 1 *ᵥ w + ∑ i ∈ Finset.univ.erase (1 : Fin 3), calibA ι i *ᵥ xk i -
            0 - ρ⁻¹ • yk)) +
          (1 / 2 : ℝ) * quadForm (calibP ι p 1) (w - xk 1) = _
      have hrw : calibA ι 1 *ᵥ w + ∑ i ∈ Finset.univ.erase (1 : Fin 3), calibA ι i *ᵥ xk i -
          0 - ρ⁻¹ • yk = calibA ι 1 *ᵥ w + r₁ := by
        rw [her, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        dsimp only [r₁]; abel
      have hc01 : calibObj C 1 w = calibObj C 0 w := by simp only [calibObj_apply]
      rw [hrw, hc01, calibP_apply]
    rw [hsub u, hsub u', hsq, hz_eq]
  exact isMinOn_psdConeVec_iff_eq_psdProj Z₂ (by linarith) hdiff x2

/-- Closed-form solution of the sequential symmetric-box calibration subproblem for scalar
proximal weights `calibP ι p` via `boxProj`. -/
theorem calib_subprob3_closedForm [Fintype ι] [DecidableEq ι]
    (C HL HU : Matrix ι ι ℝ) (hHL : HL.IsSymm) (hHU : HU.IsSymm)
    (hLU : ∀ i j, HL i j ≤ HU i j)
    {ρ γ : ℝ} (hρ : 0 < ρ) {p : Fin 3 → ℝ} (hp2 : 0 ≤ p 2)
    (xk_m : (ι × ι) → ℝ) (xnext_par : Fin 2 → (ι × ι) → ℝ)
    (yk : (Fin 3 × (ι × ι)) → ℝ) (x3 : (ι × ι) → ℝ) :
    let Z₃ : Matrix ι ι ℝ :=
      (p 2 + 1 + 2 * ρ)⁻¹ •
        matToVec.symm (-(ρ * γ) • (((calibA ι 2)ᵀ * calibA ι 0) *ᵥ xnext_par 0 +
            ((calibA ι 2)ᵀ * calibA ι 1) *ᵥ xnext_par 1) +
          (ρ * (1 - γ)) • (((calibA ι 2)ᵀ * calibA ι 2) *ᵥ xk_m) +
          (calibA ι 2)ᵀ *ᵥ yk + matToVec C + p 2 • xk_m)
    (x3 ∈ boxMatVec HL HU ∧
      IsMinOn (subprobObjLast (calibObj C) (calibA ι) 0 ρ γ (calibP ι p) xk_m xnext_par yk)
        (boxMatVec HL HU) x3) ↔
      matToVec.symm x3 = boxProj HL HU Z₃ := by
  intro Z₃
  have hden : 0 < p 2 + 1 + 2 * ρ := by linarith
  let r₂ := γ • (calibA ι 0 *ᵥ xnext_par 0 + calibA ι 1 *ᵥ xnext_par 1) -
    (1 - γ) • (calibA ι 2 *ᵥ xk_m) - ρ⁻¹ • yk
  have hz_eq : Z₃ = matToVec.symm
      ((p 2 + 1 + 2 * ρ)⁻¹ • (matToVec C - ρ • ((calibA ι 2)ᵀ *ᵥ r₂) + p 2 • xk_m)) := by
    dsimp only [Z₃]
    rw [← map_smul]
    refine congrArg matToVec.symm (congrArg ((p 2 + 1 + 2 * ρ)⁻¹ • ·) ?_)
    dsimp only [r₂]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, neg_smul]
    abel
  have hdiff : ∀ u u' : (ι × ι) → ℝ,
      subprobObjLast (calibObj C) (calibA ι) 0 ρ γ (calibP ι p) xk_m xnext_par yk u -
        subprobObjLast (calibObj C) (calibA ι) 0 ρ γ (calibP ι p) xk_m xnext_par yk u' =
        ((p 2 + 1 + 2 * ρ) / 2) *
          (frobNormSq (matToVec.symm u - Z₃) - frobNormSq (matToVec.symm u' - Z₃)) := by
    intro u u'
    have hsq := calib_subprob_sq_diff C ρ (p 2) hden (calibA ι 2)
      (by simp [calibA_transpose_mul_calibA]) r₂ xk_m u u'
    have hsub : ∀ w : (ι × ι) → ℝ,
        subprobObjLast (calibObj C) (calibA ι) 0 ρ γ (calibP ι p) xk_m xnext_par yk w =
          calibObj C 0 w + (ρ / 2) * ((calibA ι 2 *ᵥ w + r₂) ⬝ᵥ (calibA ι 2 *ᵥ w + r₂)) +
            (1 / 2 : ℝ) * quadForm (p 2 • (1 : Matrix (ι × ι) (ι × ι) ℝ)) (w - xk_m) := by
      intro w
      rw [subprobObjLast_def]
      change calibObj C 2 w + (ρ / 2) *
          ((γ • ∑ j : Fin 2, calibA ι j.castSucc *ᵥ xnext_par j +
            (1 - γ) • (0 - calibA ι 2 *ᵥ xk_m) + calibA ι 2 *ᵥ w - 0 - ρ⁻¹ • yk) ⬝ᵥ
           (γ • ∑ j : Fin 2, calibA ι j.castSucc *ᵥ xnext_par j +
            (1 - γ) • (0 - calibA ι 2 *ᵥ xk_m) + calibA ι 2 *ᵥ w - 0 - ρ⁻¹ • yk)) +
          (1 / 2 : ℝ) * quadForm (calibP ι p 2) (w - xk_m) = _
      have hrw : γ • ∑ j : Fin 2, calibA ι j.castSucc *ᵥ xnext_par j +
          (1 - γ) • (0 - calibA ι 2 *ᵥ xk_m) + calibA ι 2 *ᵥ w - 0 - ρ⁻¹ • yk =
          calibA ι 2 *ᵥ w + r₂ := by
        rw [Fin.sum_univ_two]
        dsimp only [r₂]
        simp only [Fin.castSucc_zero, Fin.castSucc_one, zero_sub, smul_neg, sub_zero]
        abel
      have hc02 : calibObj C 2 w = calibObj C 0 w := by simp only [calibObj_apply]
      rw [hrw, hc02, calibP_apply]
    rw [hsub u, hsub u', hsq, hz_eq]
  exact isMinOn_boxMatVec_iff_eq_boxProj hHL hHU hLU Z₃ (by linarith) hdiff x3

/-! ### Non-Degenerate 3-Block Instantiation of Theorems 3.1, 4.1, 4.4, and 4.5 -/

/-- Non-degenerate 3-block matrix calibration instantiation: for `2 × 2` matrices with target
`C = diag(2, 0)`, symmetric box `[-1/10, 1/10]`, proximal weights `p = (2, 2, 1)`, `ρ = 1`,
`γ = 3 / 2`, and an arbitrary initial point `(x₀, y₀)`:
1. A unique L-GADMM trajectory `(x, y)` exists from `(x₀, y₀)`;
2. `H* = diag(1 / 10, 0) ≠ C` and nonzero `y*` give a variational inequality solution `IsVISol`
   and constrained global minimizer `IsProblemMin`;
3. Global iterate convergence (`IsVISol` limit), the ergodic `O(1 / (t + 1))` bound, residual
   monotonicity, and the nonergodic `O(1 / t)` rate all hold jointly. -/
theorem calib_threeBlock_instantiation
    (x₀ : UVar 2 (fun _ : Fin 3 ↦ Fin 2 × Fin 2))
    (y₀ : (Fin 3 × (Fin 2 × Fin 2)) → ℝ) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let HU : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let HL : Matrix (Fin 2) (Fin 2) ℝ := -HU
    let p : Fin 3 → ℝ := ![2, 2, 1]
    let ρ : ℝ := 1
    let γ : ℝ := 3 / 2
    let P := calibP (Fin 2) p
    let A := calibA (Fin 2)
    let X := calibX (Fin 2) HL HU
    let ϑ := calibObj C
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 0]
    let yStar : (Fin 3 × (Fin 2 × Fin 2)) → ℝ := fun (k, q) ↦
      if k = 0 then 0 else (HStar q.1 q.2 - C q.1 q.2)
    let wStar : WVar 2 (fun _ : Fin 3 ↦ Fin 2 × Fin 2) (Fin 3 × (Fin 2 × Fin 2)) :=
      (fun _ ↦ matToVec HStar, yStar)
    HStar ≠ C ∧ yStar ≠ 0 ∧
    IsVISol ϑ X A 0 wStar ∧
    IsProblemMin ϑ X A 0 wStar.1 ∧
    ∃ x : ℕ → UVar 2 (fun _ : Fin 3 ↦ Fin 2 × Fin 2),
      ∃ y : ℕ → (Fin 3 × (Fin 2 × Fin 2)) → ℝ,
        x 0 = x₀ ∧ y 0 = y₀ ∧ IsLGADMMTraj ϑ X A 0 ρ γ P x y ∧
        (∃ wInf, IsVISol ϑ X A 0 wInf ∧ Filter.Tendsto (wSeq x y) Filter.atTop (nhds wInf)) ∧
        (∀ t : ℕ, ∀ w ∈ viConstraintSet X,
          totalObj ϑ (ergodicIter A 0 ρ x y t).1 - totalObj ϑ w.1 +
            wPairing (ergodicIter A 0 ρ x y t - w) (viMap A 0 w) ≤
            (1 / (2 * (t + 1 : ℝ))) *
              quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0))) ∧
        (∀ k : ℕ,
          quadForm (matH A ρ γ P) (toBlockVec (wSeq x y (k + 1) - wSeq x y (k + 2))) ≤
            quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1)))) ∧
        (∀ t : ℕ, 0 < t →
          quadForm (matH A ρ γ P) (toBlockVec (wSeq x y t - wSeq x y (t + 1))) ≤
            (1 / (t : ℝ)) *
              ((1 / sigmaGamma γ) *
                quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wStar)) +
                quadForm (P (Fin.last 2)) (x 0 (Fin.last 2) - x 1 (Fin.last 2)))) := by
  intro C HU HL p ρ γ P A X ϑ HStar yStar wStar
  have hHL_symm : HL.IsSymm := by ext i j; simp [HL, HU]
  have hHU_symm : HU.IsSymm := by ext i j; simp [HU]
  have hLU : ∀ i j, HL i j ≤ HU i j := fun i j ↦ by simp [HL, HU]
  have hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i) := calibObj_convexOn C
  have hX_ne : ∀ i, (X i).Nonempty := fun i ↦ by
    dsimp only [X]
    fin_cases i <;> simp [psdConeVec_nonempty, boxMatVec_nonempty hHL_symm hLU]
  have hX_closed : ∀ i, IsClosed (X i) := fun i ↦ by
    dsimp only [X]
    fin_cases i <;> simp [psdConeVec_isClosed, boxMatVec_isClosed]
  have hX_conv : ∀ i, Convex ℝ (X i) := fun i ↦ by
    dsimp only [X]
    fin_cases i <;> simp [psdConeVec_convex, boxMatVec_convex]
  have hρ : 0 < ρ := by norm_num
  have hγ0 : 0 < γ := by norm_num
  have hγ2 : γ < 2 := by norm_num
  have hG₁ : (matG₁ A ρ P).PosDef :=
    calib_matG₁_posDef (by simp [p]) (by simp [p, ρ]; norm_num)
  have hPm : (P (Fin.last 2)).PosDef := by
    change (calibP (Fin 2) p 2).PosDef
    rw [calibP_apply]
    exact Matrix.PosDef.one.smul (by simp [p])
  have hPm_sub : (P (Fin.last 2) + ρ • ((A (Fin.last 2))ᵀ * A (Fin.last 2))).PosDef :=
    hPm.add_posSemidef
      ((Matrix.posSemidef_conjTranspose_mul_self (A (Fin.last 2))).smul hρ.le)
  have hHStar_psd : HStar.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hHStar_box : HStar ∈ boxMatSet HL HU := by
    rw [mem_boxMatSet_iff]
    refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ rfl)
      |>.isSymm, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [HStar, HL, HU]
  have hne_HC : HStar ≠ C := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [HStar, C] at h00
    norm_num at h00
  have hne_y : yStar ≠ 0 := fun h ↦ by
    have h10 := congr_fun h (1, (0, 0))
    simp [yStar, HStar, C] at h10
    norm_num at h10
  have hwStar_vi : IsVISol ϑ X A 0 wStar := by
    refine isVISol_of_lagrangeMultiplier (u := wStar.1) (y := yStar) ?_ ?_ ?_
    · rw [mem_primalConstraintSet_iff]
      intro i
      fin_cases i
      · simpa [wStar, X, calibX_zero] using hHStar_psd
      · simpa [wStar, X, calibX_one] using hHStar_psd
      · simpa [wStar, X, calibX_two] using hHStar_box
    · exact (calibA_sum_eq_zero_iff wStar.1).mpr ⟨rfl, rfl⟩
    · intro u' hu'
      rw [mem_primalConstraintSet_iff] at hu'
      have hA0y : (A 0)ᵀ *ᵥ yStar = matToVec (HStar - C) := by
        ext ⟨i, j⟩
        rw [(calibA_transpose_mulVec_apply yStar (i, j)).1, matToVec_apply, Matrix.sub_apply]
        simp [yStar]
      have hA1y : (A 1)ᵀ *ᵥ yStar = matToVec (HStar - C) := by
        ext ⟨i, j⟩
        rw [(calibA_transpose_mulVec_apply yStar (i, j)).2.1, matToVec_apply, Matrix.sub_apply]
        simp [yStar]
      have hA2y : (A 2)ᵀ *ᵥ yStar = (-2 : ℝ) • matToVec (HStar - C) := by
        ext ⟨i, j⟩
        rw [(calibA_transpose_mulVec_apply yStar (i, j)).2.2, Pi.smul_apply, smul_eq_mul,
          matToVec_apply, Matrix.sub_apply]
        simp [yStar]
        ring
      have hquad_id : ∀ v : (Fin 2 × Fin 2) → ℝ,
          ϑ 0 v - ϑ 0 (matToVec HStar) - (matToVec (HStar - C)) ⬝ᵥ (v - matToVec HStar) =
            (1 / 2 : ℝ) * ((v - matToVec HStar) ⬝ᵥ (v - matToVec HStar)) := fun v ↦ by
        rw [map_sub]
        simp only [ϑ, calibObj_apply, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      have hcross : yStar ⬝ᵥ (∑ i : Fin 3, A i *ᵥ (u' i - wStar.1 i)) =
          ∑ i : Fin 3, ((A i)ᵀ *ᵥ yStar) ⬝ᵥ (u' i - wStar.1 i) := by
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      have hobj_sub : totalObj ϑ u' - totalObj ϑ wStar.1 =
          ∑ i : Fin 3, (ϑ i (u' i) - ϑ i (wStar.1 i)) := by
        simp only [totalObj_def, Finset.sum_sub_distrib]
      rw [hobj_sub, hcross, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
      have ht0 : 0 ≤ ϑ 0 (u' 0) - ϑ 0 (wStar.1 0) - ((A 0)ᵀ *ᵥ yStar) ⬝ᵥ (u' 0 - wStar.1 0) := by
        rw [hA0y]
        dsimp only [wStar]
        rw [hquad_id]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have ht1 : 0 ≤ ϑ 1 (u' 1) - ϑ 1 (wStar.1 1) - ((A 1)ᵀ *ᵥ yStar) ⬝ᵥ (u' 1 - wStar.1 1) := by
        rw [hA1y]
        dsimp only [wStar]
        have h10 : ϑ 1 (u' 1) - ϑ 1 (matToVec HStar) =
            ϑ 0 (u' 1) - ϑ 0 (matToVec HStar) := by
          simp only [ϑ, calibObj_apply]
        rw [h10, hquad_id]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have ht2 : 0 ≤ ϑ 2 (u' 2) - ϑ 2 (wStar.1 2) - ((A 2)ᵀ *ᵥ yStar) ⬝ᵥ (u' 2 - wStar.1 2) := by
        have hu2 : u' 2 ∈ boxMatVec HL HU := by
          have h := hu' 2
          dsimp only [X] at h
          rwa [calibX_two] at h
        have hbox2 := (mem_boxMatVec_iff.mp hu2).2 0 0
        have hu00 : u' 2 (0, 0) ≤ 1 / 10 := by
          simpa [HU] using hbox2.2
        have h20 : ϑ 2 (u' 2) - ϑ 2 (matToVec HStar) =
            ϑ 0 (u' 2) - ϑ 0 (matToVec HStar) := by
          simp only [ϑ, calibObj_apply]
        have hd : ϑ 2 (u' 2) - ϑ 2 (wStar.1 2) - ((A 2)ᵀ *ᵥ yStar) ⬝ᵥ (u' 2 - wStar.1 2) =
            (1 / 2 : ℝ) * ((u' 2 - matToVec HStar) ⬝ᵥ (u' 2 - matToVec HStar)) +
              3 * (matToVec (HStar - C)) ⬝ᵥ (u' 2 - matToVec HStar) := by
          dsimp only [wStar]
          rw [hA2y, smul_dotProduct, smul_eq_mul, h20]
          linarith [hquad_id (u' 2)]
        have hlin : 0 ≤ (matToVec (HStar - C)) ⬝ᵥ (u' 2 - matToVec HStar) := by
          simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, matToVec_apply,
            Matrix.sub_apply, HStar, C, Pi.sub_apply]
          norm_num
          linarith
        have hsq : 0 ≤ (u' 2 - matToVec HStar) ⬝ᵥ (u' 2 - matToVec HStar) :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        linarith
      linarith
  obtain ⟨x, y, hx0, hy0, htraj, _⟩ :=
    existsUnique_lgadmmTraj (γ := γ) hϑ hX_ne hX_closed hX_conv A 0 hρ hG₁ hPm_sub x₀ y₀
  refine ⟨hne_HC, hne_y, hwStar_vi, hwStar_vi.isProblemMin, x, y, hx0, hy0, htraj,
    theorem_3_1 hϑ hX_conv hX_closed hρ hγ0 hγ2 hG₁ hPm htraj ⟨wStar, hwStar_vi⟩,
    theorem_4_1 hϑ hX_conv hρ hγ0 hγ2 hG₁ hPm htraj,
    theorem_4_4 hϑ hX_conv hρ hγ0 hγ2 hG₁.posSemidef hPm.posSemidef htraj,
    theorem_4_5 hϑ hX_conv hρ hγ0 hγ2 hG₁ hPm htraj hwStar_vi⟩

end

end Papers.arxiv_2204_08273
