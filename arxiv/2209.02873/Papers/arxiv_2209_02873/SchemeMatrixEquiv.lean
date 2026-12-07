module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v3),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2209_02873.Defs

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

/-!
# Compact Stencil-to-Matrix Equivalences and Diagonal Dominance of `X`

Grid vector projections and Dirichlet extensions, the pointwise `θ`-weighted compact scheme
`IsCompactSchemeStep`, boundary forcing vectors, stencil-to-matrix equivalences (`θ`, Backward
Euler, Crank–Nicolson), and strict row diagonal dominance and invertibility of `X`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `interiorGridVec`, `extendDirichletGrid`, `IsCompactSchemeStep`.
* `CompactConvDiffPDE.compactForcingVec`,
  `CompactConvDiffPDE.backwardEulerForcingVec`,
  `CompactConvDiffPDE.crankNicolsonForcingVec`.
* `isCompactSchemeStep_iff_matrix_eq`,
  `isCompactSchemeStep_backwardEuler_iff_matrix_eq`,
  `isCompactSchemeStep_backwardEuler_iff_matW_eq`,
  `isCompactSchemeStep_crankNicolson_iff_matrix_eq`,
  `isCompactSchemeStep_crankNicolson_iff_matWTilde_eq`.
* `offDiagRowSum_tridiagonalMatrix_le`,
  `CompactConvDiffPDE.compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two`,
  `CompactConvDiffPDE.compactMatX_isUnit_of_abs_mul_gamma_lt_two`,
  `CompactConvDiffPDE.compactMatX_det_ne_zero_of_abs_mul_gamma_lt_two`,
  `CompactConvDiffPDE.exists_stepBound_compactMatX_isStrictlyRowDiagDominant`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v3`), Section 2:
  Eq. (11), and diagonal dominance of `X` (line 210).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Matrix

/-! ### 1. Stencil formulation, boundary forcing, and matrix equivalence -/

/-- Interior grid vector `[u 1, u 2, …, u (N - 1)]` extracted from `u : ℕ → ℝ`. -/
def interiorGridVec (N : ℕ) (u : ℕ → ℝ) : Fin (N - 1) → ℝ := fun k ↦ u (k.1 + 1)
theorem interiorGridVec_def (N : ℕ) (u : ℕ → ℝ) :
    interiorGridVec N u = fun k ↦ u (k.1 + 1) := by rfl
@[simp, grind =] theorem interiorGridVec_apply (N : ℕ) (u : ℕ → ℝ) (k : Fin (N - 1)) :
    interiorGridVec N u k = u (k.1 + 1) := by rfl

/-- Grid extension of an interior vector `U : Fin (N - 1) → ℝ` with Dirichlet boundary values
`bL` at `0` and `bR` at `i ≥ N`. -/
def extendDirichletGrid (N : ℕ) (bL bR : ℝ) (U : Fin (N - 1) → ℝ) (i : ℕ) : ℝ :=
  if h0 : i = 0 then bL else if h : i < N then U ⟨i - 1, by omega⟩ else bR
theorem extendDirichletGrid_def (N : ℕ) (bL bR : ℝ) (U : Fin (N - 1) → ℝ) :
    extendDirichletGrid N bL bR U =
      fun i ↦ if h0 : i = 0 then bL else if h : i < N then U ⟨i - 1, by omega⟩ else bR := by rfl
@[simp, grind =] theorem extendDirichletGrid_zero (N : ℕ) (bL bR : ℝ) (U : Fin (N - 1) → ℝ) :
    extendDirichletGrid N bL bR U 0 = bL := by rfl
@[simp, grind =] theorem extendDirichletGrid_last {N : ℕ} (hN : 0 < N) (bL bR : ℝ)
    (U : Fin (N - 1) → ℝ) : extendDirichletGrid N bL bR U N = bR := by
  simp [extendDirichletGrid_def, hN.ne']
@[simp, grind =] theorem interiorGridVec_extendDirichletGrid (N : ℕ) (bL bR : ℝ)
    (U : Fin (N - 1) → ℝ) : interiorGridVec N (extendDirichletGrid N bL bR U) = U := by
  ext k
  have hk : k.1 + 1 < N := by omega
  simp [extendDirichletGrid_def, hk]

/-- Single time step `m → m + 1` of the fully discrete `θ`-weighted compact scheme on `uPrev`,
`uNext : ℕ → ℝ` with Dirichlet boundary data `h1`, `h2`. -/
def IsCompactSchemeStep (P : CompactConvDiffPDE) (N : ℕ) (dv θ : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) (uPrev uNext : ℕ → ℝ) : Prop :=
  uPrev 0 = h1 (m * dv) ∧ uPrev N = h2 (m * dv) ∧
  uNext 0 = h1 ((m + 1) * dv) ∧ uNext N = h2 ((m + 1) * dv) ∧
  ∀ i, 1 ≤ i → i ≤ N - 1 →
    let dU : ℕ → ℝ := fun j ↦ (uNext j - uPrev j) / dv
    dU i - (P.dz N ^ 2 / 12) *
        (P.gammaCoeff N i * centralDiff1 (P.dz N) dU i - centralDiff2 (P.dz N) dU i) +
      (1 - θ) * (P.zetaCoeff N i * centralDiff1 (P.dz N) uPrev i -
        P.alphaCoeff N i * centralDiff2 (P.dz N) uPrev i) +
      θ * (P.zetaCoeff N i * centralDiff1 (P.dz N) uNext i -
        P.alphaCoeff N i * centralDiff2 (P.dz N) uNext i) = 0

theorem isCompactSchemeStep_def (P : CompactConvDiffPDE) (N : ℕ) (dv θ : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) (uPrev uNext : ℕ → ℝ) :
    IsCompactSchemeStep P N dv θ h1 h2 m uPrev uNext =
      (uPrev 0 = h1 (m * dv) ∧ uPrev N = h2 (m * dv) ∧
        uNext 0 = h1 ((m + 1) * dv) ∧ uNext N = h2 ((m + 1) * dv) ∧
        ∀ i, 1 ≤ i → i ≤ N - 1 →
          let dU : ℕ → ℝ := fun j ↦ (uNext j - uPrev j) / dv
          dU i - (P.dz N ^ 2 / 12) *
              (P.gammaCoeff N i * centralDiff1 (P.dz N) dU i - centralDiff2 (P.dz N) dU i) +
            (1 - θ) * (P.zetaCoeff N i * centralDiff1 (P.dz N) uPrev i -
              P.alphaCoeff N i * centralDiff2 (P.dz N) uPrev i) +
            θ * (P.zetaCoeff N i * centralDiff1 (P.dz N) uNext i -
              P.alphaCoeff N i * centralDiff2 (P.dz N) uNext i) = 0) := by rfl

namespace CompactConvDiffPDE

/-- Boundary forcing vector `F^m` of the general `θ`-weighted compact scheme. -/
noncomputable def compactForcingVec (P : CompactConvDiffPDE) (N : ℕ) (dv θ : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) : Fin (N - 1) → ℝ :=
  fun k ↦
    (if k.1 = 0 then
      (P.pCoeff N dv 1 - (1 - θ) * P.lCoeff N 1) * h1 (m * dv) -
        (P.pCoeff N dv 1 + θ * P.lCoeff N 1) * h1 ((m + 1) * dv)
    else 0) +
    (if k.1 + 1 = N - 1 then
      (P.rCoeff N dv (N - 1) - (1 - θ) * P.nCoeff N (N - 1)) * h2 (m * dv) -
        (P.rCoeff N dv (N - 1) + θ * P.nCoeff N (N - 1)) * h2 ((m + 1) * dv)
    else 0)
theorem compactForcingVec_def (P : CompactConvDiffPDE) (N : ℕ) (dv θ : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) :
    P.compactForcingVec N dv θ h1 h2 m = fun k ↦
      (if k.1 = 0 then
        (P.pCoeff N dv 1 - (1 - θ) * P.lCoeff N 1) * h1 (m * dv) -
          (P.pCoeff N dv 1 + θ * P.lCoeff N 1) * h1 ((m + 1) * dv)
      else 0) +
      (if k.1 + 1 = N - 1 then
        (P.rCoeff N dv (N - 1) - (1 - θ) * P.nCoeff N (N - 1)) * h2 (m * dv) -
          (P.rCoeff N dv (N - 1) + θ * P.nCoeff N (N - 1)) * h2 ((m + 1) * dv)
      else 0) := by rfl

/-- Boundary forcing vector `F^m` for the Backward Euler compact scheme (`θ = 1`). -/
noncomputable def backwardEulerForcingVec (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) : Fin (N - 1) → ℝ :=
  fun k ↦
    (if k.1 = 0 then
      P.pCoeff N dv 1 * h1 (m * dv) - (P.pCoeff N dv 1 + P.lCoeff N 1) * h1 ((m + 1) * dv)
    else 0) +
    (if k.1 + 1 = N - 1 then
      P.rCoeff N dv (N - 1) * h2 (m * dv) -
        (P.rCoeff N dv (N - 1) + P.nCoeff N (N - 1)) * h2 ((m + 1) * dv)
    else 0)

/-- Specialization `compactForcingVec` at `θ = 1` coincides with `backwardEulerForcingVec`. -/
theorem backwardEulerForcingVec_eq (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) :
    P.backwardEulerForcingVec N dv h1 h2 m = P.compactForcingVec N dv 1 h1 h2 m := by
  ext k; simp [backwardEulerForcingVec, compactForcingVec_def]

/-- Boundary forcing vector `F̃^m` for the Crank–Nicolson compact scheme (`θ = 1 / 2`). -/
noncomputable def crankNicolsonForcingVec (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) : Fin (N - 1) → ℝ :=
  fun k ↦
    (if k.1 = 0 then
      (P.pCoeff N dv 1 - P.lCoeff N 1 / 2) * h1 (m * dv) -
        (P.pCoeff N dv 1 + P.lCoeff N 1 / 2) * h1 ((m + 1) * dv)
    else 0) +
    (if k.1 + 1 = N - 1 then
      (P.rCoeff N dv (N - 1) - P.nCoeff N (N - 1) / 2) * h2 (m * dv) -
        (P.rCoeff N dv (N - 1) + P.nCoeff N (N - 1) / 2) * h2 ((m + 1) * dv)
    else 0)

/-- Specialization `compactForcingVec` at `θ = 1 / 2` coincides with `crankNicolsonForcingVec`. -/
theorem crankNicolsonForcingVec_eq (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (h1 h2 : ℝ → ℝ) (m : ℕ) :
    P.crankNicolsonForcingVec N dv h1 h2 m = P.compactForcingVec N dv (1 / 2) h1 h2 m := by
  ext k; simp [crankNicolsonForcingVec, compactForcingVec_def]; ring_nf

end CompactConvDiffPDE

private lemma tridiagonalMatrix_mulVec_interiorGridVec_shift
    (f g h : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) (k : Fin (N - 1)) :
    (Matrix.tridiagonalMatrix (fun j ↦ f (j + 2)) (fun j ↦ g (j + 1)) (fun j ↦ h (j + 1))
        (N - 1) *ᵥ interiorGridVec N u) k =
      f (k.1 + 1) * u k.1 + g (k.1 + 1) * u (k.1 + 1) + h (k.1 + 1) * u (k.1 + 2) -
        (if k.1 = 0 then f 1 * u 0 else 0) -
        (if k.1 + 1 = N - 1 then h (N - 1) * u N else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin (N - 1),
      Matrix.tridiagonalMatrix (fun j ↦ f (j + 2)) (fun j ↦ g (j + 1)) (fun j ↦ h (j + 1))
          (N - 1) k j * interiorGridVec N u j =
        (if (j : ℕ) = k.1 then g (k.1 + 1) * u (k.1 + 1) else 0) +
        (if (j : ℕ) = k.1 + 1 then h (k.1 + 1) * u (k.1 + 2) else 0) +
        (if (j : ℕ) + 1 = k.1 then f (k.1 + 1) * u k.1 else 0) := by
    intro j
    rw [Matrix.tridiagonalMatrix_apply, interiorGridVec_apply]
    by_cases h1 : (k : ℕ) = j
    · rw [ite_eq_left h1, ite_eq_left h1.symm, ite_eq_right (by omega), ite_eq_right (by omega), h1]
      ring
    · by_cases h2 : (k : ℕ) + 1 = j
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left h2.symm,
          ite_eq_right (by omega), ← h2]
        ring
      · by_cases h3 : (k : ℕ) = (j : ℕ) + 1
        · have hj2 : j.1 + 2 = k.1 + 1 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left h3.symm, h3, hj2]
          ring
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
            ite_eq_right (fun he ↦ h1 he.symm), ite_eq_right (fun he ↦ h2 he.symm),
            ite_eq_right (fun he ↦ h3 he.symm)]
          ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin (N - 1), if (j : ℕ) = k.1 then g (k.1 + 1) * u (k.1 + 1) else 0) =
      g (k.1 + 1) * u (k.1 + 1) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp only [show (j : ℕ) ≠ k.1 from fun he ↦ hjk (Fin.ext he), ↓reduceIte]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have s2 : (∑ j : Fin (N - 1), if (j : ℕ) = k.1 + 1 then h (k.1 + 1) * u (k.1 + 2) else 0) =
      h (k.1 + 1) * u (k.1 + 2) - if k.1 + 1 = N - 1 then h (N - 1) * u N else 0 := by
    by_cases hkn : k.1 + 1 = N - 1
    · have hN : k.1 + 2 = N := by omega
      simp only [hkn, hN, ↓reduceIte, sub_self]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    · have hlt : k.1 + 1 < N - 1 := by omega
      simp only [hkn, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single ⟨k.1 + 1, hlt⟩]
      · simp
      · intro j _ hjn; exact ite_eq_right (fun he ↦ hjn (Fin.ext he))
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have s3 : (∑ j : Fin (N - 1), if (j : ℕ) + 1 = k.1 then f (k.1 + 1) * u k.1 else 0) =
      f (k.1 + 1) * u k.1 - if k.1 = 0 then f 1 * u 0 else 0 := by
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, sub_self]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    · have hk1 : k.1 - 1 < N - 1 := by omega
      simp only [hk0, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single ⟨k.1 - 1, hk1⟩]
      · simp [show k.1 - 1 + 1 = k.1 by omega]
      · intro j _ hjp; exact ite_eq_right (fun he ↦ hjp (Fin.ext (by dsimp; omega)))
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [s1, s2, s3]; ring

private lemma compactMatX_mulVec_interiorGridVec (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (u : ℕ → ℝ) (k : Fin (N - 1)) :
    (P.compactMatX N dv *ᵥ interiorGridVec N u) k =
      P.pCoeff N dv (k.1 + 1) * u k.1 + P.qCoeff N dv (k.1 + 1) * u (k.1 + 1) +
        P.rCoeff N dv (k.1 + 1) * u (k.1 + 2) -
        (if k.1 = 0 then P.pCoeff N dv 1 * u 0 else 0) -
        (if k.1 + 1 = N - 1 then P.rCoeff N dv (N - 1) * u N else 0) := by
  rw [CompactConvDiffPDE.compactMatX_def]
  exact tridiagonalMatrix_mulVec_interiorGridVec_shift _ _ _ N u k

private lemma compactMatY_mulVec_interiorGridVec (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ)
    (u : ℕ → ℝ) (k : Fin (N - 1)) :
    (P.compactMatY N dv *ᵥ interiorGridVec N u) k =
      P.lCoeff N (k.1 + 1) * u k.1 + P.mCoeff N (k.1 + 1) * u (k.1 + 1) +
        P.nCoeff N (k.1 + 1) * u (k.1 + 2) -
        (if k.1 = 0 then P.lCoeff N 1 * u 0 else 0) -
        (if k.1 + 1 = N - 1 then P.nCoeff N (N - 1) * u N else 0) := by
  rw [CompactConvDiffPDE.compactMatY_def]
  exact tridiagonalMatrix_mulVec_interiorGridVec_shift _ _ _ N u k

private lemma stencil_row_eq_coeffs (P : CompactConvDiffPDE) {N : ℕ} (hN : 0 < N)
    {dv : ℝ} (hdv : dv ≠ 0) (θ : ℝ) (uPrev uNext : ℕ → ℝ) (i : ℕ) :
    let dU : ℕ → ℝ := fun j ↦ (uNext j - uPrev j) / dv
    (dU i - (P.dz N ^ 2 / 12) *
        (P.gammaCoeff N i * centralDiff1 (P.dz N) dU i - centralDiff2 (P.dz N) dU i) +
      (1 - θ) * (P.zetaCoeff N i * centralDiff1 (P.dz N) uPrev i -
        P.alphaCoeff N i * centralDiff2 (P.dz N) uPrev i) +
      θ * (P.zetaCoeff N i * centralDiff1 (P.dz N) uNext i -
        P.alphaCoeff N i * centralDiff2 (P.dz N) uNext i)) =
      P.pCoeff N dv i * (uNext (i - 1) - uPrev (i - 1)) +
        P.qCoeff N dv i * (uNext i - uPrev i) +
        P.rCoeff N dv i * (uNext (i + 1) - uPrev (i + 1)) +
        (1 - θ) * (P.lCoeff N i * uPrev (i - 1) + P.mCoeff N i * uPrev i +
          P.nCoeff N i * uPrev (i + 1)) +
        θ * (P.lCoeff N i * uNext (i - 1) + P.mCoeff N i * uNext i +
          P.nCoeff N i * uNext (i + 1)) := by
  have hdz : P.dz N ≠ 0 := P.dz_ne_zero hN
  dsimp only
  simp only [centralDiff1_apply, centralDiff2_apply, CompactConvDiffPDE.pCoeff_def,
    CompactConvDiffPDE.qCoeff_def, CompactConvDiffPDE.rCoeff_def, CompactConvDiffPDE.lCoeff_def,
    CompactConvDiffPDE.mCoeff_def, CompactConvDiffPDE.nCoeff_def]
  field_simp; ring

/-- Equivalence between the pointwise `θ`-weighted compact stencil `IsCompactSchemeStep` and the
tridiagonal matrix equation `[(1 - θ) X + θ (X + Y)] U^{m+1} = [θ X + (1 - θ) (X - Y)] U^m + F^m`.
-/
theorem isCompactSchemeStep_iff_matrix_eq (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : dv ≠ 0) (θ : ℝ) (h1 h2 : ℝ → ℝ) (m : ℕ) (uPrev uNext : ℕ → ℝ)
    (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    IsCompactSchemeStep P N dv θ h1 h2 m uPrev uNext ↔
      ((1 - θ) • P.compactMatX N dv + θ • (P.compactMatX N dv + P.compactMatY N dv)) *ᵥ
          interiorGridVec N uNext =
        (θ • P.compactMatX N dv + (1 - θ) • (P.compactMatX N dv - P.compactMatY N dv)) *ᵥ
            interiorGridVec N uPrev +
          P.compactForcingVec N dv θ h1 h2 m := by
  have hNpos : 0 < N := by omega
  have hrow : ∀ k : Fin (N - 1),
      (((1 - θ) • P.compactMatX N dv + θ • (P.compactMatX N dv + P.compactMatY N dv)) *ᵥ
          interiorGridVec N uNext) k -
        ((θ • P.compactMatX N dv + (1 - θ) • (P.compactMatX N dv - P.compactMatY N dv)) *ᵥ
            interiorGridVec N uPrev + P.compactForcingVec N dv θ h1 h2 m) k =
        P.pCoeff N dv (k.1 + 1) * (uNext k.1 - uPrev k.1) +
          P.qCoeff N dv (k.1 + 1) * (uNext (k.1 + 1) - uPrev (k.1 + 1)) +
          P.rCoeff N dv (k.1 + 1) * (uNext (k.1 + 2) - uPrev (k.1 + 2)) +
          (1 - θ) * (P.lCoeff N (k.1 + 1) * uPrev k.1 + P.mCoeff N (k.1 + 1) * uPrev (k.1 + 1) +
            P.nCoeff N (k.1 + 1) * uPrev (k.1 + 2)) +
          θ * (P.lCoeff N (k.1 + 1) * uNext k.1 + P.mCoeff N (k.1 + 1) * uNext (k.1 + 1) +
            P.nCoeff N (k.1 + 1) * uNext (k.1 + 2)) := by
    intro k
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, compactMatX_mulVec_interiorGridVec,
      compactMatY_mulVec_interiorGridVec, CompactConvDiffPDE.compactForcingVec_def]
    by_cases hk0 : k.1 = 0 <;> by_cases hkn : k.1 + 1 = N - 1
    · simp only [hkn, ↓reduceIte]
      simp only [hk0, ↓reduceIte]
      have hN1 : N - 1 = 1 := by omega
      have hN2 : (0 : ℕ) + 2 = N := by omega
      rw [hN1, hN2, hb0, hbN, hn0, hnN]; ring
    · simp only [hkn, ↓reduceIte]
      simp only [hk0, ↓reduceIte, show (0 : ℕ) + 1 = 1 from rfl, hb0, hn0]; ring
    · simp only [hkn, ↓reduceIte]
      simp only [hk0, ↓reduceIte, show k.1 + 2 = N by omega, hbN, hnN]; ring
    · simp only [hk0, hkn, ↓reduceIte]; ring
  rw [isCompactSchemeStep_def]
  simp only [hb0, hbN, hn0, hnN, true_and]
  constructor
  · intro hst; ext k
    have hk := hst (k.1 + 1) (by omega) (by omega)
    rw [stencil_row_eq_coeffs P hNpos hdv θ uPrev uNext (k.1 + 1), Nat.add_sub_cancel,
      show k.1 + 1 + 1 = k.1 + 2 by omega] at hk
    exact sub_eq_zero.mp (by rw [hrow k]; exact hk)
  · intro hmat i hi1 hiN
    have hki : (⟨i - 1, by omega⟩ : Fin (N - 1)).1 + 1 = i := by dsimp; omega
    have hki2 : (⟨i - 1, by omega⟩ : Fin (N - 1)).1 + 2 = i + 1 := by dsimp; omega
    have hki0 : (⟨i - 1, by omega⟩ : Fin (N - 1)).1 = i - 1 := rfl
    have hsub := sub_eq_zero.mpr (congr_fun hmat ⟨i - 1, by omega⟩)
    rw [hrow ⟨i - 1, by omega⟩, hki, hki2, hki0] at hsub
    rw [stencil_row_eq_coeffs P hNpos hdv θ uPrev uNext i]; exact hsub

private lemma inv_mulVec_eq_iff {n : ℕ} {X A B : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X) (u v f : Fin n → ℝ) :
    A *ᵥ u = B *ᵥ v + f ↔ (X⁻¹ * A) *ᵥ u = (X⁻¹ * B) *ᵥ v + X⁻¹ *ᵥ f := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  constructor
  · intro h; simpa [Matrix.mulVec_mulVec, Matrix.mulVec_add] using congrArg (X⁻¹ *ᵥ ·) h
  · intro h
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec_add, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul] using congrArg (X *ᵥ ·) h

/-- Backward Euler (`θ = 1`) matrix equivalence `(X + Y) U^{m+1} = X U^m + F^m`. -/
theorem isCompactSchemeStep_backwardEuler_iff_matrix_eq (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : dv ≠ 0) (h1 h2 : ℝ → ℝ) (m : ℕ)
    (uPrev uNext : ℕ → ℝ) (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    IsCompactSchemeStep P N dv 1 h1 h2 m uPrev uNext ↔
      (P.compactMatX N dv + P.compactMatY N dv) *ᵥ interiorGridVec N uNext =
        P.compactMatX N dv *ᵥ interiorGridVec N uPrev +
          P.backwardEulerForcingVec N dv h1 h2 m := by
  rw [isCompactSchemeStep_iff_matrix_eq P hN hdv 1 h1 h2 m uPrev uNext hb0 hbN hn0 hnN,
    P.backwardEulerForcingVec_eq N dv h1 h2 m]
  simp

/-- Backward Euler (`θ = 1`) reduced matrix equivalence `(I + W) U^{m+1} = U^m + X⁻¹ F^m`
when `X` is invertible. -/
theorem isCompactSchemeStep_backwardEuler_iff_matW_eq (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : dv ≠ 0) (hX : IsUnit (P.compactMatX N dv))
    (h1 h2 : ℝ → ℝ) (m : ℕ) (uPrev uNext : ℕ → ℝ)
    (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    IsCompactSchemeStep P N dv 1 h1 h2 m uPrev uNext ↔
      (1 + P.compactMatW N dv) *ᵥ interiorGridVec N uNext =
        interiorGridVec N uPrev + (P.compactMatX N dv)⁻¹ *ᵥ
          P.backwardEulerForcingVec N dv h1 h2 m := by
  rw [isCompactSchemeStep_backwardEuler_iff_matrix_eq P hN hdv h1 h2 m uPrev uNext hb0 hbN hn0 hnN,
    inv_mulVec_eq_iff hX]
  have hdet : IsUnit (P.compactMatX N dv).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hmulX : (P.compactMatX N dv)⁻¹ * P.compactMatX N dv = 1 := Matrix.nonsing_inv_mul _ hdet
  simp [Matrix.mul_add, hmulX, CompactConvDiffPDE.compactMatW_def]

/-- Crank–Nicolson (`θ = 1 / 2`) matrix equivalence
`(X + Ỹ) U^{m+1} = (X - Ỹ) U^m + F̃^m`. -/
theorem isCompactSchemeStep_crankNicolson_iff_matrix_eq (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : dv ≠ 0) (h1 h2 : ℝ → ℝ) (m : ℕ)
    (uPrev uNext : ℕ → ℝ) (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    IsCompactSchemeStep P N dv (1 / 2) h1 h2 m uPrev uNext ↔
      (P.compactMatX N dv + P.compactMatYTilde N dv) *ᵥ interiorGridVec N uNext =
        (P.compactMatX N dv - P.compactMatYTilde N dv) *ᵥ interiorGridVec N uPrev +
          P.crankNicolsonForcingVec N dv h1 h2 m := by
  rw [isCompactSchemeStep_iff_matrix_eq P hN hdv (1 / 2) h1 h2 m uPrev uNext hb0 hbN hn0 hnN,
    P.crankNicolsonForcingVec_eq N dv h1 h2 m]
  have hLHS : (1 - (1 / 2 : ℝ)) • P.compactMatX N dv +
      (1 / 2 : ℝ) • (P.compactMatX N dv + P.compactMatY N dv) =
      P.compactMatX N dv + P.compactMatYTilde N dv := by
    rw [CompactConvDiffPDE.compactMatYTilde_def, smul_add, ← add_assoc, ← add_smul]; norm_num
  have hRHS : (1 / 2 : ℝ) • P.compactMatX N dv +
      (1 - (1 / 2 : ℝ)) • (P.compactMatX N dv - P.compactMatY N dv) =
      P.compactMatX N dv - P.compactMatYTilde N dv := by
    rw [CompactConvDiffPDE.compactMatYTilde_def, smul_sub, ← add_sub_assoc, ← add_smul]; norm_num
  rw [hLHS, hRHS]

/-- Crank–Nicolson (`θ = 1 / 2`) reduced matrix equivalence
`(I + W̃) U^{m+1} = (I - W̃) U^m + X⁻¹ F̃^m` when `X` is invertible. -/
theorem isCompactSchemeStep_crankNicolson_iff_matWTilde_eq (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : dv ≠ 0) (hX : IsUnit (P.compactMatX N dv))
    (h1 h2 : ℝ → ℝ) (m : ℕ) (uPrev uNext : ℕ → ℝ)
    (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    IsCompactSchemeStep P N dv (1 / 2) h1 h2 m uPrev uNext ↔
      (1 + P.compactMatWTilde N dv) *ᵥ interiorGridVec N uNext =
        (1 - P.compactMatWTilde N dv) *ᵥ interiorGridVec N uPrev +
          (P.compactMatX N dv)⁻¹ *ᵥ P.crankNicolsonForcingVec N dv h1 h2 m := by
  rw [isCompactSchemeStep_crankNicolson_iff_matrix_eq
    P hN hdv h1 h2 m uPrev uNext hb0 hbN hn0 hnN, inv_mulVec_eq_iff hX]
  have hdet : IsUnit (P.compactMatX N dv).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hmulX : (P.compactMatX N dv)⁻¹ * P.compactMatX N dv = 1 := Matrix.nonsing_inv_mul _ hdet
  simp [Matrix.mul_add, Matrix.mul_sub, hmulX, CompactConvDiffPDE.compactMatWTilde_def]

/-! ### 2. Diagonal dominance and invertibility of `X` -/

/-- Upper bound on the off-diagonal row sum of a tridiagonal real matrix. -/
theorem offDiagRowSum_tridiagonalMatrix_le (a b c : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    (Matrix.tridiagonalMatrix a b c n).offDiagRowSum k ≤
      (if 0 < k.1 then |a (k.1 - 1)| else 0) + (if k.1 + 1 < n then |c k.1| else 0) := by
  rw [Matrix.offDiagRowSum_def]
  have hrewrite :
      (∑ j ∈ Finset.univ.erase k, ‖Matrix.tridiagonalMatrix a b c n k j‖) =
        ∑ j : Fin n, if j = k then 0 else |Matrix.tridiagonalMatrix a b c n k j| := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if j = k then (0 : ℝ) else |Matrix.tridiagonalMatrix a b c n k j|)
      (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, Real.norm_eq_abs]
  rw [hrewrite]
  have hpt : ∀ j : Fin n,
      (if j = k then (0 : ℝ) else |Matrix.tridiagonalMatrix a b c n k j|) =
        (if (j : ℕ) + 1 = k.1 then |a (k.1 - 1)| else 0) +
          (if (j : ℕ) = k.1 + 1 then |c k.1| else 0) := by
    intro j
    rw [Matrix.tridiagonalMatrix_apply]
    by_cases hjk : j = k
    · rw [ite_eq_left hjk, ite_eq_right (by subst hjk; omega),
        ite_eq_right (by subst hjk; omega), add_zero]
    · have hkj : (k : ℕ) ≠ j := fun h ↦ hjk (Fin.ext h.symm)
      rw [ite_eq_right hjk, ite_eq_right hkj]
      by_cases h1 : (k : ℕ) + 1 = j
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1.symm, zero_add]
      · by_cases h2 : (k : ℕ) = (j : ℕ) + 1
        · have hsub : k.1 - 1 = j.1 := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2.symm, ite_eq_right (by omega),
            hsub, add_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega),
            abs_zero, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · by_cases hk : 0 < k.1
    · rw [ite_eq_left hk]
      have hk1 : k.1 - 1 < n := by omega
      refine le_of_eq (Finset.sum_eq_single ⟨k.1 - 1, hk1⟩ ?_ ?_ |>.trans ?_)
      · intro j _ hjp; exact ite_eq_right (fun he ↦ hjp (Fin.ext (by dsimp; omega)))
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · exact ite_eq_left (by dsimp; omega)
    · rw [ite_eq_right hk]
      exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega))
  · by_cases hk : k.1 + 1 < n
    · rw [ite_eq_left hk]
      refine le_of_eq (Finset.sum_eq_single ⟨k.1 + 1, hk⟩ ?_ ?_ |>.trans ?_)
      · intro j _ hjn; exact ite_eq_right (fun he ↦ hjn (Fin.ext he))
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · exact ite_eq_left rfl
    · rw [ite_eq_right hk]
      exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega))

namespace CompactConvDiffPDE

/-- If `0 < dv` and `|δz * γ_{k+1}| < 2` at every interior node `k`, then `X` is strictly row
diagonally dominant. -/
theorem compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two
    (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| < 2) :
    (P.compactMatX N dv).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro k
  rw [compactMatX_def]
  have hoff := offDiagRowSum_tridiagonalMatrix_le (fun j ↦ P.pCoeff N dv (j + 2))
    (fun j ↦ P.qCoeff N dv (j + 1)) (fun j ↦ P.rCoeff N dv (j + 1)) (N - 1) k
  have hp_pos : 0 < P.pCoeff N dv (k.1 + 1) := P.pCoeff_pos hdv (hγ k)
  have hr_pos : 0 < P.rCoeff N dv (k.1 + 1) := P.rCoeff_pos hdv (hγ k)
  have hp_le : (if 0 < k.1 then |P.pCoeff N dv (k.1 - 1 + 2)| else 0) ≤
      P.pCoeff N dv (k.1 + 1) := by
    split_ifs with hk
    · rw [show k.1 - 1 + 2 = k.1 + 1 by omega, abs_of_pos hp_pos]
    · exact hp_pos.le
  have hr_le : (if k.1 + 1 < N - 1 then |P.rCoeff N dv (k.1 + 1)| else 0) ≤
      P.rCoeff N dv (k.1 + 1) := by
    split_ifs <;> [exact (abs_of_pos hr_pos).le; exact hr_pos.le]
  have hdiag : ‖Matrix.tridiagonalMatrix (fun j ↦ P.pCoeff N dv (j + 2))
      (fun j ↦ P.qCoeff N dv (j + 1)) (fun j ↦ P.rCoeff N dv (j + 1)) (N - 1) k k‖ =
      5 / (6 * dv) := by
    rw [Matrix.tridiagonalMatrix_apply]
    simp only [↓reduceIte, qCoeff_def, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  rw [hdiag]
  linarith [hoff.trans (add_le_add hp_le hr_le), P.pCoeff_add_rCoeff N dv (k.1 + 1),
    show (1 : ℝ) / (6 * dv) < 5 / (6 * dv) from
      div_lt_div_of_pos_right (by norm_num) (by positivity)]

/-- Under `0 < dv` and `∀ k, |δz * γ_{k+1}| < 2`, `compactMatX P N dv` is a unit. -/
theorem compactMatX_isUnit_of_abs_mul_gamma_lt_two
    (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| < 2) :
    IsUnit (P.compactMatX N dv) :=
  (P.compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two hdv hγ).isUnit

/-- Under `0 < dv` and `∀ k, |δz * γ_{k+1}| < 2`, `(compactMatX P N dv).det ≠ 0`. -/
theorem compactMatX_det_ne_zero_of_abs_mul_gamma_lt_two
    (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| < 2) :
    (P.compactMatX N dv).det ≠ 0 :=
  (P.compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two hdv hγ).det_ne_zero

/-- For any `P : CompactConvDiffPDE`, there exists `dz₀ > 0` such that whenever `N ≥ 2` and
`P.dz N ≤ dz₀`, `|δz * γ_{k+1}| ≤ 1` at every interior node `k`, and hence for every `dv > 0`,
`P.compactMatX N dv` is strictly row diagonally dominant and a unit. -/
theorem exists_stepBound_compactMatX_isStrictlyRowDiagDominant (P : CompactConvDiffPDE) :
    ∃ dz₀ > 0, ∀ N : ℕ, 2 ≤ N → P.dz N ≤ dz₀ → ∀ dv : ℝ, 0 < dv →
      (∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1) ∧
        (P.compactMatX N dv).IsStrictlyRowDiagDominant ∧ IsUnit (P.compactMatX N dv) := by
  obtain ⟨M₀, hM₀⟩ := P.bddAbove_abs_a_Icc
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM1_pos : 0 < M + 1 := by linarith
  have heps : 0 < P.eps := P.heps
  have hMa : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.a z| ≤ M := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have huc : UniformContinuousOn P.b (Set.Icc P.zLeft P.zRight) :=
    isCompact_Icc.uniformContinuousOn_of_continuous P.hb_c2.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (P.eps / 2) (by positivity)
  let dz₀ : ℝ := min (P.eps / (2 * (M + 1))) (δ₁ / 3)
  refine ⟨dz₀, lt_min (by positivity) (by positivity), fun N hN hdz_le dv hdv ↦ ?_⟩
  have hNpos : 0 < N := by omega
  have hbound : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1 := by
    intro k
    let i := k.1 + 1
    have hzi : P.gridPoint N i ∈ Set.Icc P.zLeft P.zRight := P.gridPoint_mem_Icc hNpos (by omega)
    have hzim1 : P.gridPoint N (i - 1) ∈ Set.Icc P.zLeft P.zRight :=
      P.gridPoint_mem_Icc hNpos (by omega)
    have hzip1 : P.gridPoint N (i + 1) ∈ Set.Icc P.zLeft P.zRight :=
      P.gridPoint_mem_Icc hNpos (by omega)
    have hbi_pos : P.eps < P.b (P.gridPoint N i) := P.hb_pos _ hzi
    have hbi_nz : P.b (P.gridPoint N i) ≠ 0 := (P.heps.trans hbi_pos).ne'
    have hdist : dist (P.gridPoint N (i + 1)) (P.gridPoint N (i - 1)) < δ₁ := by
      have hi1 : 1 ≤ i := Nat.succ_pos k.1
      have hgrid : P.gridPoint N (i + 1) - P.gridPoint N (i - 1) = 2 * P.dz N := by
        rw [gridPoint_def, gridPoint_def, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi1,
          Nat.cast_one]; ring
      rw [Real.dist_eq, hgrid, abs_of_pos (by linarith [P.dz_pos hNpos])]
      linarith [hdz_le.trans (min_le_right _ _)]
    have hdb_lt : |P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))| < P.eps / 2 := by
      simpa [Real.dist_eq] using hδ₁ _ hzip1 _ hzim1 hdist
    have hdz_M : P.dz N * |P.a (P.gridPoint N i)| ≤ P.eps / 2 := by
      have hdz_a : P.dz N ≤ P.eps / (2 * (M + 1)) := hdz_le.trans (min_le_left _ _)
      have hM_le : M ≤ M + 1 := by linarith
      calc
        P.dz N * |P.a (P.gridPoint N i)| ≤ P.dz N * M :=
          mul_le_mul_of_nonneg_left (hMa _ hzi) (P.dz_nonneg N)
        _ ≤ (P.eps / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hdz_a hM_nonneg
        _ ≤ (P.eps / (2 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = P.eps / 2 := by field_simp
    rw [P.dz_mul_gammaCoeff hNpos i]
    have hnum : |P.dz N * P.a (P.gridPoint N i) +
        (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1)))| ≤ P.eps := by
      calc
        |P.dz N * P.a (P.gridPoint N i) +
            (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1)))| ≤
            |P.dz N * P.a (P.gridPoint N i)| +
              |P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))| := abs_add_le _ _
        _ = P.dz N * |P.a (P.gridPoint N i)| +
              |P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))| := by
          rw [abs_mul, abs_of_nonneg (P.dz_nonneg N)]
        _ ≤ P.eps / 2 + P.eps / 2 := add_le_add hdz_M hdb_lt.le
        _ = P.eps := add_halves P.eps
    have hcomb : P.dz N * (P.a (P.gridPoint N i) / P.b (P.gridPoint N i)) +
        (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))) / P.b (P.gridPoint N i) =
        (P.dz N * P.a (P.gridPoint N i) +
          (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1)))) /
          P.b (P.gridPoint N i) := by field_simp
    rw [hcomb, abs_div, abs_of_pos (P.b_pos_of_mem_Icc hzi)]
    exact (div_le_one (P.b_pos_of_mem_Icc hzi)).mpr (hnum.trans hbi_pos.le)
  have hdom := P.compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two hdv
    fun k ↦ (hbound k).trans_lt (by norm_num)
  exact ⟨hbound, hdom, hdom.isUnit⟩

end CompactConvDiffPDE

end Papers.arxiv_2209_02873
