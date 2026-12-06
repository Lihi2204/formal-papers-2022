module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "On the banded Toeplitz structured distance to symmetric
positive semidefiniteness", arXiv:2204.05812 (https://arxiv.org/abs/2204.05812), Electron. J.
Linear Algebra 38 (2022), pp. 260-273 (DOI: 10.13001/ela.2022.6571). Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.Normal
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Analysis.Toeplitz.Symbol
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite-Difference Neumann Laplacian and SPD Toeplitz Preconditioner

This module formalizes the mathematical assertions in Section 5 of Silvia Noschese
and Lothar Reichel,
*On the banded Toeplitz structured distance to symmetric positive semidefiniteness*
(`arXiv:2204.05812v1`, *Electron. J. Linear Algebra* 38 (2022), pp. 260–273):

- **Dirichlet vs. Neumann 1D finite-difference matrices**:
  On a uniform grid with spacing `h = 1 / (n + 1)` (`1 ≤ n`), the symmetric tridiagonal Toeplitz
  matrix `T_{(1)} = (n; 1; -1, 2, -1)` is symmetric positive definite, while the Neumann
  finite-difference operator `(1 / h²) (T_{(1)} - e₀ e₀ᵀ - e_{n-1} e_{n-1}ᵀ)` coincides with
  `(n + 1)² • Matrix.neumannLaplacian1D n`, which is symmetric positive semidefinite and singular.
- **Unique zero-sum solution for consistent Neumann systems**:
  A linear system `L x = b` with the singular Neumann matrix is consistent if and only if
  `∑ j, b j = 0`, and every consistent system admits a unique solution `x : Fin n → ℝ`
  satisfying `∑ j, x j = 0`.

## Main declarations

- `Papers.arxiv_2204_05812.boundaryProj`, `Papers.arxiv_2204_05812.boundaryProj_def`,
  `Papers.arxiv_2204_05812.neumannFiniteDiffMatrix`,
  `Papers.arxiv_2204_05812.neumannFiniteDiffMatrix_def`,
  `Papers.arxiv_2204_05812.neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D`,
  `Papers.arxiv_2204_05812.posDef_tridiagPreconditioner`,
  `Papers.arxiv_2204_05812.posSemidef_neumannFiniteDiffMatrix`,
  `Papers.arxiv_2204_05812.exists_ne_zero_mulVec_neumannFiniteDiffMatrix_eq_zero`,
  `Papers.arxiv_2204_05812.det_neumannFiniteDiffMatrix_eq_zero`,
  `Papers.arxiv_2204_05812.consistent_neumannFiniteDiffMatrix_iff`,
  `Papers.arxiv_2204_05812.exists_unique_zero_sum_solution_neumannFiniteDiffMatrix`.

## Source correspondence

Corresponds to `paperfinal.tex`, Section 5 (Eqs. (15)–(16) and lines 803–812; uncompiled
draft text at lines 771–796 is excluded).

## Formalization Notes

All Section 5 results explicitly record `1 ≤ n` so the grid step `h = 1 / (n + 1)` and
boundary projections `e₀, e_{n-1}` are well-defined (`paperfinal.tex:804-811`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05812

open Matrix

/-- The rank-one boundary projection `e_r e_rᵀ` at coordinate `r : Fin n`. -/
@[expose] def boundaryProj {n : ℕ} (r : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = r ∧ j = r then 1 else 0

theorem boundaryProj_def {n : ℕ} (r : Fin n) :
    boundaryProj r = Matrix.of fun i j ↦ if i = r ∧ j = r then 1 else 0 := rfl

@[simp] theorem boundaryProj_apply {n : ℕ} (r i j : Fin n) :
    boundaryProj r i j = if i = r ∧ j = r then 1 else 0 := rfl

/-- Scaled 1D finite-difference Neumann Laplacian
`(1 / h²) (T_{(1)} - e₀ e₀ᵀ - e_{n-1} e_{n-1}ᵀ)` with `h = 1 / (n + 1)` and
`T_{(1)} = (n; 1; -1, 2, -1)` (`1 ≤ n`). -/
@[expose] def neumannFiniteDiffMatrix {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  let h : ℝ := 1 / ((n : ℝ) + 1)
  (1 / h ^ 2) •
    (tridiagToeplitz n (-1) 2 (-1) -
      boundaryProj ⟨0, hn⟩ - boundaryProj ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)

theorem neumannFiniteDiffMatrix_def {n : ℕ} (hn : 1 ≤ n) :
    neumannFiniteDiffMatrix hn =
      (1 / (1 / ((n : ℝ) + 1)) ^ 2) •
        (tridiagToeplitz n (-1) 2 (-1) -
          boundaryProj ⟨0, hn⟩ - boundaryProj ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := rfl

/-- Exact identification of `neumannFiniteDiffMatrix hn` with the scaled 1D Neumann Laplacian
`((n + 1)²) • neumannLaplacian1D n` for all `1 ≤ n`. -/
theorem neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D {n : ℕ} (hn : 1 ≤ n) :
    neumannFiniteDiffMatrix hn = ((n : ℝ) + 1) ^ 2 • neumannLaplacian1D n := by
  rw [neumannFiniteDiffMatrix_def]
  have hscale : (1 / (1 / ((n : ℝ) + 1)) ^ 2 : ℝ) = ((n : ℝ) + 1) ^ 2 := by
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hscale]
  congr 1
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, boundaryProj_apply, boundaryProj_apply,
    neumannLaplacian1D_apply]
  by_cases h0 : i = j
  · subst h0
    rw [tridiagToeplitz_apply_self, ite_eq_left rfl]
    by_cases hn1 : n ≤ 1
    · have hn_eq : n = 1 := by omega
      have hi0 : i.1 = 0 := by omega
      simp [Fin.ext_iff, hi0, hn_eq]
      norm_num
    · rw [ite_eq_right hn1]
      by_cases hb0 : i.1 = 0
      · have h1 : i = ⟨0, hn⟩ := Fin.ext hb0
        have h2 : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left ⟨h1, h1⟩, ite_eq_right (fun h ↦ h2 h.1), ite_eq_left (Or.inl hb0)]
        norm_num
      · by_cases hbl : i.1 + 1 = n
        · have h1 : i ≠ ⟨0, hn⟩ := fun h ↦ hb0 (congrArg Fin.val h)
          have h2 : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
          rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h2, h2⟩, ite_eq_left (Or.inr hbl)]
          norm_num
        · have h1 : i ≠ ⟨0, hn⟩ := fun h ↦ hb0 (congrArg Fin.val h)
          have h2 : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hor : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := not_or.mpr ⟨hb0, hbl⟩
          rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h2 h.1), ite_eq_right hor]
          norm_num
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
    have hu1 : ¬ (i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩) := fun h ↦ h0 (h.1.trans h.2.symm)
    have hu2 : ¬ (i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
        j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := fun h ↦ h0 (h.1.trans h.2.symm)
    rw [ite_eq_right hu1, ite_eq_right hu2, sub_zero, sub_zero, ite_eq_right hne]
    by_cases hup : i.1 + 1 = j.1
    · rw [tridiagToeplitz_apply_upper _ _ _ hup, ite_eq_left (Or.inl hup)]
    · by_cases hlo : j.1 + 1 = i.1
      · rw [tridiagToeplitz_apply_lower _ _ _ hlo, ite_eq_left (Or.inr hlo)]
      · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
        have hor : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := not_or.mpr ⟨hup, hlo⟩
        rw [tridiagToeplitz_apply_of_dist_gt _ _ _ hgt, ite_eq_right hor]

/-- The tridiagonal Toeplitz preconditioner `T_{(1)} = (n; 1; -1, 2, -1)` is symmetric positive
definite for every `n : ℕ`. -/
theorem posDef_tridiagPreconditioner (n : ℕ) :
    (tridiagToeplitz n (-1) 2 (-1) : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  have heq : tridiagToeplitz n (-1) 2 (-1) = poissonTridiag n := by
    ext i j
    rw [poissonTridiag_apply]
    by_cases h0 : i = j
    · subst h0; simp
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0
      by_cases hup : i.1 + 1 = j.1
      · rw [tridiagToeplitz_apply_upper _ _ _ hup]; simp [hne, hup]
      · by_cases hlo : j.1 + 1 = i.1
        · rw [tridiagToeplitz_apply_lower _ _ _ hlo]; simp [hne, hup, hlo]
        · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
          rw [tridiagToeplitz_apply_of_dist_gt _ _ _ hgt]; simp [hne, hup, hlo]
  rw [heq]
  exact posDef_poissonTridiag n

/-- The scaled 1D finite-difference Neumann matrix `neumannFiniteDiffMatrix hn` is symmetric
positive semidefinite for `1 ≤ n`. -/
theorem posSemidef_neumannFiniteDiffMatrix {n : ℕ} (hn : 1 ≤ n) :
    (neumannFiniteDiffMatrix hn).PosSemidef := by
  rw [neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D hn]
  exact (posSemidef_neumannLaplacian1D n).smul (by positivity)

/-- Every constant nonzero vector lies in the kernel of `neumannFiniteDiffMatrix hn` (`1 ≤ n`). -/
theorem exists_ne_zero_mulVec_neumannFiniteDiffMatrix_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ neumannFiniteDiffMatrix hn *ᵥ v = 0 := by
  refine ⟨Function.const (Fin n) 1, fun h0 ↦ ?_, ?_⟩
  · have hval := congrFun h0 ⟨0, hn⟩
    simp at hval
  · rw [neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D hn, smul_mulVec,
      neumannLaplacian1D_mulVec_const_eq_zero, smul_zero]

/-- The scaled 1D finite-difference Neumann matrix `neumannFiniteDiffMatrix hn` is singular
(`det = 0`) for `1 ≤ n`. -/
theorem det_neumannFiniteDiffMatrix_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (neumannFiniteDiffMatrix hn).det = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_mulVec_neumannFiniteDiffMatrix_eq_zero hn
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_ker⟩

/-- Consistency characterization for the scaled 1D finite-difference Neumann matrix: when `1 ≤ n`,
a linear system `neumannFiniteDiffMatrix hn *ᵥ x = b` is consistent iff `∑ j, b j = 0`. -/
theorem consistent_neumannFiniteDiffMatrix_iff {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    (∃ x : Fin n → ℝ, neumannFiniteDiffMatrix hn *ᵥ x = b) ↔ ∑ j : Fin n, b j = 0 := by
  rw [neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D hn]
  constructor
  · rintro ⟨x, rfl⟩
    have hdot : ∑ j : Fin n, ((((n : ℝ) + 1) ^ 2 • neumannLaplacian1D n) *ᵥ x) j =
        dotProduct (Function.const (Fin n) 1)
          ((((n : ℝ) + 1) ^ 2 • neumannLaplacian1D n) *ᵥ x) := by
      simp [dotProduct]
    rw [hdot, smul_mulVec, dotProduct_smul, dotProduct_mulVec,
      ← (isSymm_neumannLaplacian1D n).eq, vecMul_transpose,
      neumannLaplacian1D_mulVec_const_eq_zero, zero_dotProduct, smul_zero]
  · intro hb
    have hne0 : NeZero n := ⟨by omega⟩
    let c : Fin n → ℝ := (dctTwoMatrix n)ᵀ *ᵥ b
    have hc0 : c 0 = 0 := by
      have hrow : ∀ j : Fin n, (dctTwoMatrix n)ᵀ 0 j = Real.sqrt (1 / (n : ℝ)) := fun j ↦ by
        rw [transpose_apply, dctTwoMatrix_apply, discreteCosineMode_apply,
          Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
        rfl
      dsimp [c, mulVec, dotProduct]
      calc ∑ j : Fin n, (dctTwoMatrix n)ᵀ 0 j * b j
          = ∑ j : Fin n, Real.sqrt (1 / (n : ℝ)) * b j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
        _ = Real.sqrt (1 / (n : ℝ)) * ∑ j : Fin n, b j := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hb, mul_zero]
    let y : Fin n → ℝ :=
      fun k ↦ if k.1 = 0 then 0 else c k / (((n : ℝ) + 1) ^ 2 * neumannLaplacian1DEig n k)
    refine ⟨dctTwoMatrix n *ᵥ y, ?_⟩
    have hdiag :
        (((n : ℝ) + 1) ^ 2 • diagonal (neumannLaplacian1DEig n)) *ᵥ y = c := by
      ext k
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
      by_cases hk0 : k.1 = 0
      · have hk : k = 0 := Fin.ext hk0
        subst hk
        simp [y, neumannLaplacian1DEig_zero, hc0]
      · have hk_ne : k ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
        have hlam : 0 < neumannLaplacian1DEig n k := neumannLaplacian1DEig_pos_of_ne_zero hk_ne
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hyk : y k = c k / (((n : ℝ) + 1) ^ 2 * neumannLaplacian1DEig n k) := by
          dsimp [y]
          exact ite_eq_right hk0
        rw [hyk]
        field_simp [hn1, hlam.ne']
    calc (((n : ℝ) + 1) ^ 2 • neumannLaplacian1D n) *ᵥ (dctTwoMatrix n *ᵥ y)
        = ((n : ℝ) + 1) ^ 2 •
            ((dctTwoMatrix n * diagonal (neumannLaplacian1DEig n) *
              (dctTwoMatrix n)ᵀ) *ᵥ (dctTwoMatrix n *ᵥ y)) := by
          rw [smul_mulVec, neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal]
      _ = ((n : ℝ) + 1) ^ 2 •
            (dctTwoMatrix n *ᵥ (diagonal (neumannLaplacian1DEig n) *ᵥ
              (((dctTwoMatrix n)ᵀ * dctTwoMatrix n) *ᵥ y))) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ((n : ℝ) + 1) ^ 2 •
            (dctTwoMatrix n *ᵥ (diagonal (neumannLaplacian1DEig n) *ᵥ y)) := by
          rw [dctTwoMatrix_transpose_mul_self, one_mulVec]
      _ = dctTwoMatrix n *ᵥ (((n : ℝ) + 1) ^ 2 • (diagonal (neumannLaplacian1DEig n) *ᵥ y)) := by
          rw [mulVec_smul]
      _ = dctTwoMatrix n *ᵥ c := by rw [← smul_mulVec, hdiag]
      _ = b := by
          dsimp [c]
          rw [mulVec_mulVec, dctTwoMatrix_mul_transpose, one_mulVec]

/-- Unique zero-sum solution theorem for `neumannFiniteDiffMatrix hn`: for `1 ≤ n`, every
consistent linear system `neumannFiniteDiffMatrix hn *ᵥ x = b` admits a unique solution `x`
satisfying `∑ j, x j = 0`. -/
theorem exists_unique_zero_sum_solution_neumannFiniteDiffMatrix {n : ℕ} (hn : 1 ≤ n)
    {b : Fin n → ℝ} (hcons : ∃ y : Fin n → ℝ, neumannFiniteDiffMatrix hn *ᵥ y = b) :
    ∃! x : Fin n → ℝ, neumannFiniteDiffMatrix hn *ᵥ x = b ∧ ∑ j : Fin n, x j = 0 := by
  obtain ⟨y, hy⟩ := hcons
  let avg : ℝ := (∑ r : Fin n, y r) / (n : ℝ)
  let x : Fin n → ℝ := fun j ↦ y j - avg
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hx_eq : neumannFiniteDiffMatrix hn *ᵥ x = b := by
    have hsub : x = y - Function.const (Fin n) avg := by ext j; rfl
    rw [hsub, mulVec_sub, hy, neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D hn, smul_mulVec,
      neumannLaplacian1D_mulVec_const_eq_zero, smul_zero, sub_zero]
  have hx_sum : ∑ j : Fin n, x j = 0 := by
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, avg]
    field_simp [hn_ne]
    ring
  refine ⟨x, ⟨hx_eq, hx_sum⟩, fun x' ⟨hx'_eq, hx'_sum⟩ ↦ ?_⟩
  have hker : neumannFiniteDiffMatrix hn *ᵥ (x' - x) = 0 := by
    rw [mulVec_sub, hx'_eq, hx_eq, sub_self]
  rw [neumannFiniteDiffMatrix_eq_smul_neumannLaplacian1D hn, smul_mulVec] at hker
  have hscale_ne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have hLker : neumannLaplacian1D n *ᵥ (x' - x) = 0 := (smul_eq_zero.mp hker).resolve_left hscale_ne
  obtain ⟨d, hd⟩ := (neumannLaplacian1D_mulVec_eq_zero_iff_const n (x' - x)).mp hLker
  have hsum0 : ∑ j : Fin n, (x' - x) j = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx'_sum, hx_sum, sub_self]
  rw [hd] at hsum0
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum0
  have hd0 : d = 0 := (mul_eq_zero.mp hsum0).resolve_left hn_ne
  rw [hd0] at hd
  exact sub_eq_zero.mp hd

end Papers.arxiv_2204_05812
